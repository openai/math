module

public import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Cone

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Chop
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Op

/-!
# Actions mixing row data on slots
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Function

variable {R : Type} [Ring R]

open DC Filter Scale

namespace Scale.Batch

/-- Quasi-polynomial integer entries. -/
abbrev QEntries {I : ℕ → Type} (z : ∀ n, I n → ℤ) : Prop :=
  ∃ c, QP' c ∧ ∀ᶠ n in uf.f, ∀ i, |(z n i : ℝ)| ≤ c n

end Scale.Batch

namespace Studio.Fabric

variable {I : Batch}
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- Action of quasi-polynomial integer matrices on the ambient complex.
On labelled twists, only those matrices constant-label respecting. -/
structure Spin (F : Fabric R (HD I K)) where
  mix : I.Mix →+* F.A.End
  stay : ∀ ⦃f d⦄, Laid f d → ∀ x ∈ (F.w d).space, (mix f).f x ∈ (F.w d).space

variable {F G L : Fabric R (HD I K)} {s t : Set (HD I K)}
variable {d e a r u : HD I K} {f g : I.Mix}

namespace Spin

variable (p : F.Spin)

theorem den (hs : Spread f s) (hd : Laid f d) :
    F.den s d ≤ (F.den s d).comap (p.mix f) :=
  F.den_le fun _ hc hn x hx =>
    F.le_den hc hn d (p.stay (hd.sub (hs _ hc)) x hx)

open scoped Classical in
/-- Slot action, or zero when the labels are not respected. -/
def act (f : I.Mix) (s) (d) : (F.slot s d).End :=
  if h : Spread f s ∧ Laid f d then
    (p.mix f).interval _ _ _ _ (p.den h.1 h.2) (fun x => p.stay h.2 x)
  else 0

theorem act_rf (hs : Spread f s) (hd : Laid f d) (x : (F.w d).space) :
    (p.act f s d).f ((F.rf s d).f x) =
      (F.rf s d).f ⟨(p.mix f).f x, p.stay hd x x.2⟩ := by
  erw [act, dite_eq_left ⟨hs, hd⟩]
  rfl

theorem act_mul (sf : Spread f s) (df : Laid f d) (sg : Spread g s) (dg : Laid g d) :
    p.act (f*g) s d = (p.act f s d).comp (p.act g s d) := by
  ext x
  obtain ⟨x, rfl⟩ := F.rf_surj s d x
  rw [Hom.comp_f, LinearMap.comp_apply]
  rw [p.act_rf (sf.mul sg) (df.mul dg), p.act_rf sg dg, p.act_rf sf df]
  congr 1
  apply Subtype.ext
  dsimp
  rw [map_mul]
  rfl

theorem act_to (h : F.To s d t e)
    (hs : Spread f s) (hd : Laid f d) (ht : Spread f t) (he : Laid f e)
    (x : F.slot s d) :
    (p.act f t e).f (h.map.f x) = h.map.f ((p.act f s d).f x) := by
  obtain ⟨x, rfl⟩ := F.rf_surj s d x
  rw [h.map_rf, p.act_rf ht he, p.act_rf hs hd]
  rfl

theorem act_res (h : s ⊆ t) (ht : Spread f t) (hd : Laid f d) (x : F.slot s d) :
    (p.act f t d).f ((F.res h d).f x) = (F.res h d).f ((p.act f s d).f x) :=
  p.act_to (F.to_res h d) (ht.sub h) hd ht hd x

theorem act_up (h : d ≤ e) (hs : Spread f s) (hd : Laid f d) (he : Laid f e) (x : F.slot s d) :
    (p.act f s e).f ((F.up s h).f x) = (F.up s h).f ((p.act f s d).f x) :=
  p.act_to (F.to_up s h) hs hd hs he x

theorem acts_all (f : I.Mix) (h : ∀ d : HD I K, Laid f d) :
    F.Carries F (p.mix f) 0 :=
  fun d => by rw [add_zero]; exact fun x => p.stay (h d) x

def single (z : ∀ n, I n → ℤ) (h : Batch.QEntries z) : F.Op F ∅ 0 :=
  (p.acts_all (I.diag z h) (fun _ => .diag z h)).op _

theorem act_single (z h) (s) (d) :
    p.act (I.diag z h) s d = ((p.single z h).cut (Set.empty_subset s)).diag d := by
  unfold single Op.cut
  erw [Carries.restrict_op, act, dite_eq_left ⟨.diag z h, .diag z h⟩]
  rfl

end Spin

namespace Op

/-- Commutation with row action on all respected labels. Spread not needed stated:
when false, both actions are junk zero. -/
def Stirs (w : F.Op G s r) (p : F.Spin) (q : G.Spin) (f : I.Mix) : Prop :=
  ∀ ⦃d e⦄ (h : d+r ≤ e), Laid f d → Laid f e → ∀ x,
    (q.act f s e).f ((w.map h).f x) = (w.map h).f ((p.act f s d).f x)

variable {w : F.Op G s r} {p : F.Spin} {q : G.Spin}

namespace Stirs

theorem pay (h : w.Stirs p q f) (hr : r ≤ u) : (w.pay hr).Stirs p q f := by
  intro d e k hd he x
  rw [Op.pay_map, h _ hd he]

theorem H (h : w.Stirs p q f) (k : d+r ≤ e) (hd : Laid f d) (he : Laid f e) (i : ℤ)
    (x : (F.slot s d).H i) :
    (q.act f s e).H i ((w.map k).H i x) = (w.map k).H i ((p.act f s d).H i x) :=
  square_H (h k hd he) i x

theorem of_spread (h : Spread f s → w.Stirs p q f) : w.Stirs p q f := by
  by_cases hs : Spread f s
  · exact h hs
  intro d e k hd he x
  simp [Spin.act, hs]

theorem comp {v : G.Op L s u} {l : L.Spin}
    (hv : v.Stirs q l f) (hw : w.Stirs p q f) (hr : Laid f r) :
    (v.comp w).Stirs p l f := by
  intro d e h hd he x
  rw [Op.comp_map', Hom.comp_f, LinearMap.comp_apply, LinearMap.comp_apply,
    hv _ (hd.add hr) he, hw _ hd (hd.add hr)]

theorem restrict (h : w.Stirs p q f) (hs : Spread f s) (k : G.Covers s t) :
    (w.restrict k).Stirs p q f := by
  apply of_spread
  intro ht d e a hd he x
  obtain ⟨x, rfl⟩ := F.rf_surj t d x
  rw [restrict_rf_apply, p.act_rf ht hd, restrict_rf_apply, ← p.act_rf hs hd, ← h _ hd he]
  exact q.act_to (k.to e) hs he ht he _

theorem cut (h : w.Stirs p q f) (k : s ⊆ t) : (w.cut k).Stirs p q f :=
  of_spread fun ht => h.restrict (ht.sub k) _

end Stirs

end Op

theorem Carries.stirs {w : F.A ⟶d G.A} {p : F.Spin} {q : G.Spin}
    (hw : F.Carries G w r)
    (h : ∀ x, (q.mix f).f (w.f x) = w.f ((p.mix f).f x)) (s) :
    (hw.op s).Stirs p q f := by
  apply Op.Stirs.of_spread
  intro hs d e k hd he x
  obtain ⟨x, rfl⟩ := F.rf_surj s d x
  rw [hw.op_map, hw.map_rf, q.act_rf hs he, p.act_rf hs hd, hw.map_rf]
  congr 1
  exact Subtype.ext (h x)

theorem Op.Stirs.of_min {w : F.Op G s r} {p : F.Spin} {q : G.Spin}
    (hr : Laid f r)
    (h : ∀ d : HD I K, Laid f d → ∀ x,
      (q.act f s (d+r)).f ((w.map le_rfl).f x) = (w.map le_rfl).f ((p.act f s d).f x)) :
    w.Stirs p q f := by
  apply of_spread
  intro hs d e k hd he x
  rw [← w.post_apply le_rfl k, q.act_up _ hs (hd.add hr) he, h _ hd, w.post_apply]

end Studio.Fabric
end OAI.NumberTheory.Langlands.BlochKato.TP
