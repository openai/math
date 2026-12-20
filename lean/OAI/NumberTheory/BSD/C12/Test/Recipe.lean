module
public import OAI.NumberTheory.BSD.C06.Poly.LinkAPI
public import OAI.NumberTheory.BSD.C12.Test.Read
import OAI.NumberTheory.BSD.C06.Poly.Nonneg
public import OAI.NumberTheory.BSD.FParts
import OAI.NumberTheory.BSD.AG.Widths.Restrict

/-!
# Extended polynomials: recipe for probes

Common pieces for both volume and degree.
-/

public noncomputable section

namespace OAI.NumberTheory.BSD.EP

variable {s : Scope} {τ P : Family} {p : Poly} {f : Test → Poly}

structure Recipe (τ : Family) (s : Scope) (P : Family) (p : Poly) (f : Test → Poly) : Prop where
  xp : XP τ s P
  empty : P ∅ = p
  singleton ⦃t : Test⦄ (d : Disjoint s t.scope) : P {t} = f t

namespace Recipe

variable (h : Recipe τ s P p f) [TestAPI]
include h

theorem reads (W : Width) : ReadsOn s s f W (H s P W) :=
  (h.xp.readsOn W).congr h.singleton

theorem eq : readH s f = H s P := funext fun W => (h.reads W).readH_eq

theorem reads' (W : Width) : ReadsOn s s f W (readH s f W) := h.eq.symm ▸ h.reads W

theorem re {c x y} (hx : RealRowIn s c x) (hy : RealRowIn s c y) (W : Width) :
    2 * (readH s f W x.toQ y.toQ).re = p.grad W (crossW x y) := by
  apply neg_injective
  rw [h.eq, ← neg_mul, h.xp.H_e hx hy, h.empty, e, neg_smul, Poly.neg_apply, Poly.grad_apply]

theorem pos [LinkAPI] {W : Width} (hw : W.In s)
    (hpos : ∀ ⦃T⦄, OK Set.univ s T → (P T).Nonneg W) :
    (readH s f W).Pos := by
  rw [h.eq]
  exact h.xp.H_pos hw hpos

end Recipe

lemma poly_nonneg_of_all_rat {W : Width} (V : Width)
    (h : ∀ r : ℚ, 0 < r → p.Nonneg (W + (r:ℝ) • V)) :
    p.Nonneg W := by
  apply Poly.Nonneg.of_rat (V := V)
  intro r hr
  rw [← Rat.cast_smul_eq_qsmul ℝ]
  exact h r hr

lemma Bunch.parts {T} (h : Bunch T) :
    FParts (fun t : T => t.1.scope) (axes T) where
  disj i j hij := h i.property j.property (fun e => hij (Subtype.ext e))
  mem x := by simp [axes]

lemma Bunch.parts₂ {T U} (h : Bunch (T ∪ U)) (d : Disjoint T U) :
    FParts₂ (axes T) (axes U) (axes (T ∪ U)) :=
  ⟨h.disj_axes d, (axes_union ..).symm⟩

lemma OK.parts₂ {K T} (h : OK K s T) : FParts₂ s (axes T) (s ∪ axes T) :=
  .of_disjoint h.disj

lemma OK.parts₂_assoc {K T U} (h : OK K s (T ∪ U)) (d : Disjoint T U) :
    FParts₂ (s ∪ axes T) (axes U) (s ∪ axes (T ∪ U)) :=
  ⟨Finset.disjoint_union_left.mpr ⟨(h.mono Finset.subset_union_right).disj, h.bunch.disj_axes d⟩,
    by rw [axes_union, Finset.union_assoc]⟩

lemma parts₂_spectator {v w t : Scope} (h : FParts₂ s v w) (d : Disjoint w t) :
    FParts₂ (s ∪ t) v (w ∪ t) :=
  (h.swap.assoc (.of_disjoint d)).2.swap

lemma t_diag_proj (t : Test) (r : ℝ) : t.diag r r = r • projW t.scope := by
  rw [Test.diag, ← sum_sq, Test.scope, Finset.sum_pair t.ne, smul_add]

end OAI.NumberTheory.BSD.EP

namespace OAI.NumberTheory.BSD.EP

variable {s : Scope} {τ : Family} {p p' : Poly}

lemma poly_eq_of_split_empty (hτ : QT τ) (hp : p.On s)
    (hp' : p'.On (s ∪ axes ∅))
    (h : Split s (axes ∅) p' p (τ ∅)) :
    p' = p := by
  rw [axes_empty, Finset.union_empty] at hp'
  ext W
  have e := h (U := W.restrict s s) FMat.In.restrict FMat.In.zero
  rw [add_zero, hp', hp, hτ.empty, Poly.one_apply, mul_one] at e
  exact e

lemma tau_empty_of_split (emp : (τ ∅).On (axes ∅))
    (spl : ∀ ⦃U V⦄, Bunch (U ∪ V) → Disjoint U V →
      Split (axes U) (axes V) (τ (U ∪ V)) (τ U) (τ V))
    (single : ∀ t, Single t (τ {t})) : τ ∅ = 1 := by
  obtain ⟨t,-⟩ := fresh .E .E 1 ∅
  have h := spl (U := {t}) (V := ∅) (by simp) (by simp)
  rw [axes_singleton, Finset.union_empty] at h
  have e := h (t.diag_in 1 0) .zero
  rw [add_zero, (single t).diag, add_zero, one_mul] at e
  rw [axes_empty] at emp
  ext W
  rw [← emp, Poly.one_apply, e]
  congr 1
  ext1 i j
  simp [FMat.restrict_apply]

end OAI.NumberTheory.BSD.EP
