module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Tidy.TidyLens
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SheetSlotTrace

/-! Testing tameness on a cofinal supply of widths. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.TidySat

open P2 Rect SharedCat Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {P : Type*} [AddCommGroup P] [Lattice P] [Mass P ℝ]
variable [IsOrderedAddMonoid P] [Flexible P]
variable {I : Type} {R : Type*} [Ring R]
variable {S : I → Subring R} {L : Plot R} {b : Budget I}
variable {V W : ∀ i, P ⥤ RawOver (S i)} (hV : Tidy L b V) (hW : Tidy L b W)
variable {p q d : I → P}
variable {f : ∀ i, Sat (V i) (W i) (d i)}

include hV hW

lemma trace_app (hd : WidthOK b d)
    (hp : WidthOK b p) (hq : WidthOK b q)
    (hw : ∀ i, mass (p i + d i) ≤ mass (q i))
    (h : L.GoodOver b (fun i => (f i).app (q i) _ le_rfl)) :
    L.GoodOver b (fun i => (f i).app (p i) _ le_rfl) := by
  refine hW.test_target (hV.fits hp) (hp.add hd) _ ?_
  intro J r pos
  choose A tr using fun j => Lens.exists_traces (pos j).le (hw (r j))
  have ht := (hq.pull r).of_le (fun j => (tr j).top)
  have h₁ := (hV.pull r).read (hp.pull r) ht (fun j => (tr j).start)
  have h₂ := (hV.pull r).go (hq.pull r) (fun j => (tr j).top)
  have h₃ := (hW.pull r).read ((hq.add hd).pull r) ht (fun j => (tr j).finish)
  have h₄ := (hW.pull r).readIso_inv ((hp.add hd).pull r)
    (fun j => (tr j).hit) (fun j => (tr j).width)
  exact (h₁.comp (h₂.comp ((h.pull r).comp (h₃.comp h₄)))).congr
    (fun j => (Lens.tracing (hV.binary _) (hW.binary _) _ (tr j)).symm)

lemma test_cofinal (hd : WidthOK b d)
    (h : ∀ {J : Type} (r : J → I) {c}, (b.comp r).Le c →
      ∀ x, ScaledModerate c.v c.T x → (∀ j, 0 ≤ x j) →
      ∃ q : J → P, WidthOK c q ∧ (∀ j, x j ≤ mass (q j)) ∧
        L.GoodOver c (fun j => (f (r j)).app (q j) _ le_rfl)) :
    TidySat L b f := by
  refine test hW hd ?_
  intro J r c le p hp
  obtain ⟨q,hq,hw,h⟩ :=
    h r le _ (hp.add (hd.reindex r le)).sm (fun _ => posPart_nonneg _)
  exact trace_app (hV.reindex r le) (hW.reindex r le) (hd.reindex r le) hp hq
    (fun j => (le_posPart _).trans (hw j)) h

end BSD.P3.TidySat

end OAI.NumberTheory.BirchSwinnertonDyer
