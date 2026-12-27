module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Msg.Row
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Link

/-!
# Echo a row through a cable
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
open _root_.CategoryTheory CategoryTheory P2 SharedCat

variable {m : Msg}

section Local
variable {R : Realization} [R.World] {I : Type} [Finite I] [LinearOrder I]
  {ℓ : Nat.Primes} {S : Sense R ℓ I}

abbrev Msg.modAct (m : Msg) (S : Sense R ℓ I) (g : GQ) :=
  (m.A.obj.act ℓ g).map (PadicInt.toZModPow S.n)

/-- Residual action constant on the edge. -/
def Msg.Color (m : Msg) (S : Sense R ℓ I) (E : Cut Seam)
    (B : Matrix m.shape m.shape (Msg.Z S)) : Prop :=
  ∀ z, 0 < E.val z → m.modAct S z.g = B

variable {h s : Cut ℝ} {c : ℝ} (a : Cable m h s c)
    {i j : I} {v : Page S}

private lemma local_echo (ne : i ≠ j) (l : m.Ear v i) (r : m.Ear v j)
    (k : S.Killed v.ps (LegTwist.edgeCut i j a.E))
    {B} (color : m.Color S a.E B) (u : m.Row (Msg.Z S)) :
    ((a.op i j).eval S v.ps).append (m.tone v i _ 1 (fun _ => u)) =
      (Sat.ofNat (m.tone v j _ 1 (fun _ => u * B))).relax (map_nonneg _ (a.nonneg ..)) := by
  apply (Msg.sector_test l.ne l.listens r.listens k ne a.compact).eq
    (Visible.append (a.shows ne k)
      (l.visible (m.axial i _) (by simp) (.const ..) (Msg.sector_l _)))
    ((r.visible (m.axial j _) (by simp) (.const ..) (Msg.sector_r _)).shows.relax _)
  intro g e
  change u * m.modAct S (g i / g j) = u * B
  congr 1
  obtain ⟨t,d⟩ := e
  exact color _ d

end Local

variable {C : Context} {W : WX C}

lemma Msg.line_ear (m : Msg) [Subsingleton W.α] (i : W.I) (s)
    {w : W.Probe} (n : w.p ≠ m.p) :
    m.Ear ((m.line i s).page w) i :=
  ⟨n,_,m.dials_line i s w⟩

namespace Cable

variable [Subsingleton W.α] {h s : Cut ℝ} {c : ℝ}
    (a : Cable m h s c) {i j : W.I} (ne : i ≠ j) {t : W.T} {w : W.Probe}
    (n : w.p ≠ m.p)

include n

lemma ear_l : m.Ear ((a.exit ne).page w) i :=
  ⟨n,_,(a.route ne).dials m _ w⟩

lemma ear_r : m.Ear ((a.exit ne).page w) j :=
  (m.line_ear j h n).edge ((a.via ne).sense w)

private lemma span_echo {B} (color : m.Color w.sense a.E B)
    (u : m.Row (Msg.Z w.sense)) :
    a.span ne t w ≫ m.row ((a.exit ne).page w) _ i a.z u =
      m.row ((a.exit ne).page w) (w.tw W.dial t) j 0 (u * B) ≫
        ((a.up ne t).sense w).hom 1 := by
  refine (Page.sendUp_read ..).trans ?_
  erw [local_echo a ne (a.ear_l ne n) (a.ear_r ne n)
    ((a.route ne).killed m _ w) color u]
  exact Page.sendUp_relax_ofNat ..


private lemma left_echo {B} (color : m.Color w.sense a.E B)
    (u : m.Row (Msg.Z w.sense)) :
    a.left ne t w ≫ m.row ((a.exit ne).page w) _ i a.z u =
      m.row ((m.line j h).page w) (w.tw W.dial t) j 0 (u * B) ≫
        ((((a.via ne).turn t).trans (a.up ne t)).sense w).hom 1 := by
  change (((((a.via ne).turn t).sense w).hom _) ≫ a.span ne t w) ≫ _ = _
  rw [Category.assoc, a.span_echo ne n color u,
    (m.line_ear j h n).turn_row_assoc _ _ (a.ear_r ne n),
    Page.Turn.hom_trans]


private lemma right_echo (u : m.Row (Msg.Z w.sense)) :
    a.right ne t w ≫ m.row ((a.exit ne).page w) _ i a.z u =
      m.row ((m.line i s).page w) (w.tw W.dial t) i c u ≫
        ((a.paid ne t).sense w).hom 1 := by
  let v := (m.line i s).page w
  change (v.read _ _ ≫ ((a.paid ne t).sense w).hom _) ≫ _ = _
  rw [Category.assoc, (m.line_ear i s n).turn_row _ _ (a.ear_l ne n),
    (m.line_ear i s n).cut_row_assoc _ _ a.rise]


variable {X : Obj w.sense.P}
    {x : X ⟶ (m.line j h).sec t (m.word j 0) w}
    {y : X ⟶ (m.line i s).sec t (m.word i c) w}

/-- Along a red or blue cable, compare readings in the arrival pin of
**ordinary width** s together with that seam. Crucial here: the extra
tail/prolongation fee cancels (at any detector). -/
lemma echo {B} (color : m.Color w.sense a.E B)
    (hxy : x ≫ a.left ne t w = y ≫ a.right ne t w)
    (u : m.Row (Msg.Z w.sense)) :
    x ≫ m.row ((m.line j h).page w) (w.tw W.dial t) j 0 (u * B) ≫
        (((a.via_short ne).turn t).sense w).hom 1 =
    y ≫ m.row ((m.line i s).page w) (w.tw W.dial t) i c u ≫
        ((((a.route ne).reach m s).turn t).sense w).hom 1 := by
  have := (a.prolong ne t).sensor_mono (a.prolong_mono ne t 1) w
  rw [← cancel_mono (((a.prolong ne t).sense w).hom 1)]
  simp only [Category.assoc, Page.Turn.hom_trans]
  rw [← a.left_echo ne n color u, ← a.right_echo ne n u,
    ← Category.assoc, hxy, Category.assoc]

end Cable
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
