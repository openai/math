module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.LocalStep.Plane
import all OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.Meter

/-!
# Step price. Adapted from CompositeHeights.Meter.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport.LocalStep

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds Grid VolumeComparison
open Adapter PeriodCalibration
open Filter Real Equiv
open scoped _root_.Topology Matrix.Norms.L2Operator Alphabet UpperHalfPlane

variable {E : IntermediateField ℚ ℂ} {P : Plane E}
    {G : Type} [Group G] {F : MarkedSystems.Torsor P.A G}

open CompositeHeights Puiseux PuiseuxBounds Arith
open scoped PowerSeries
variable {w₁ : Ink} {e : ℕ+} {r : F →+* PuiseuxField}

private lemma ticket (hr : Port.LocalHeightBound w₁ e r) (y : F) :
    ∀ᶠ f : Fare in atTop, ∀ a, Stamp w₁ e (w₁.tick 2) a → ∀ k,
      Stamp w₁ e (f + w₁.tick (3*k)) (PowerSeries.coeff k (jet r a y)) := by
  obtain ⟨n,o,h⟩ := hr.run y
  filter_upwards [eventually_ge_atTop (α := Fare) (n,o)] with f hf a ha k
  rw [jet,RingHom.comp_apply,PowerSeries.coeff_rescale]
  have hx : Stamp w₁ e ((n,o) + w₁.tick k) (PowerSeries.coeff k (Plane.slide r y)) := by
    intro v
    specialize h v k
    rw [add_comm k,mul_comm] at h
    exact h
  refine (stamp_mul (stamp_pow ha k) hx).mono ?_
  rw [add_left_comm, ← CompositeHeights.tick_add, show 2*k+k = 3*k by omega]
  exact add_le_add hf le_rfl

variable [Fintype G]

private lemma panel (hr : Port.LocalHeightBound w₁ e r)
    {I J : Type} [Fintype I] [Fintype J] (p : I → J → G → F) :
    ∀ᶠ f : Fare in atTop,
      ∀ {X Y U : Type} [Fintype X] [Fintype Y] [Fintype U] [DecidableEq U]
        (a), Stamp w₁ e (w₁.tick 2) a →
        ∀ (ρ : G → Equiv.Perm U) (x : I × U ≃ X) (y : J × U ≃ Y)
          (M : Matrix X Y (PowerSeries (Puiseux Bool qbar))),
          (∀ i j k l, M (x (i,k)) (y (j,l)) =
            ∑ g, if ρ g l = k then jet r a (p i j g) else 0) →
          ∀ d, Tag w₁ e (f + w₁.tick (5*d)) (jetMat d M) := by
  obtain ⟨f, h⟩ := (eventually_all.mpr fun i =>
    eventually_all.mpr fun j => eventually_all.mpr fun g => ticket hr (p i j g)).exists
  let l := Fintype.card G
  let n := Fintype.card I + Fintype.card J
  filter_upwards [eventually_ge_atTop (f + w₁.tick (l + n))]
    with f' hf X Y U _ _ _ _ a ha ρ x y M hM d
  have hcost : (f + w₁.tick (3*d)) + w₁.tick (l+n+2*d) ≤ f' + w₁.tick (5*d) := by
    rw [add_assoc, ← CompositeHeights.tick_add, show 3*d+(l+n+2*d) = (l+n)+5*d by omega, CompositeHeights.tick_add, ← add_assoc]
    exact add_le_add hf le_rfl
  refine Tag.mono (upcharge _ (fun v => ?_)) hcost
  rw [Nat.cast_add, mul_add, Nat.cast_mul, Nat.cast_ofNat, ← add_assoc]
  apply quote_jetMat
  intro t ht
  let K := M.map (PowerSeries.coeff t)
  change Quote _ _ _ _ _ _ K
  rw [Nat.cast_add, mul_add, ← add_assoc,
    show (n : ℝ) = (Fintype.card I : ℝ) + Fintype.card J from Nat.cast_add ..]
  suffices qq : Quote (mesh e) v.base v.cHom (w₁.h v) (pin e (f+w₁.tick (3*d)).1)
      ((f+w₁.tick (3*d)).2 v + infinity v.base * l +
        infinity v.base * ((Fintype.card I : ℝ) + Fintype.card J))
        (K.reindex x.symm y.symm) by
    simpa using qq.reindex x y
  refine quote_block (fun i j => ?_)
  have hq (g : G) := (h i j g a ha t).mono (add_le_add le_rfl
    (tick_mono _ (Nat.mul_le_mul_left _ ht.le))) v
  let c g := PowerSeries.coeff t (jet r a (p i j g))
  have he : (K.reindex x.symm y.symm).submatrix (Prod.mk i) (Prod.mk j) =
      Jet.beat ρ c := by
    ext k l : 1
    simp [Jet.beat_apply, K, hM, apply_ite (PowerSeries.coeff t), c]
  rw [he, Jet.beat]
  refine quote_total fun g => ?_
  simpa only [add_zero] using Bill.smul (hq g) (quote_pmat (ρ g))

lemma PlaneStep.tag (o : PlaneStep F) {s : F →+* PuiseuxField} (hr : Port.LocalHeightBound w₁ e r) (hs : Port.LocalHeightBound w₁ e s)
    {c : ℕ} (lo : 0 < c) :
    ∃ h : Fare, ∀ {X : Type} [Fintype X] [DecidableEq X] (ρ : G →* Perm X) (d : ℕ),
      Tag w₁ e (h + w₁.tick (100*c*d)) (o.toe ρ d (c*d) r s) := by
  obtain ⟨f, A⟩ := (panel hr fun i (_ : Unit) => o.f.F' i).exists
  obtain ⟨g, B⟩ := (panel hs fun (_ : Unit) j => o.f.F j).exists
  refine ⟨f+g,fun ρ d => ?_⟩
  have ha : Stamp w₁ e (w₁.tick 2) (s (w F) - r (w F)) := by
    intro v
    rw [sub_eq_add_neg]
    refine ((hs.spot v).add_same (hr.spot v).neg).mono le_rfl (w₁.nn _) (pin_nonneg _ _) ?_
    change _ ≤ ((2 : ℕ) : ℝ) * w₁.s v
    push_cast; linarith only [w₁.lamp v]
  have hb : Stamp w₁ e (w₁.tick 2) 1 := stamp_one
  have hb' : Stamp w₁ e (w₁.tick 2) (-1) := fun v => (hb v).neg
  unfold toe Lift.gate
  refine Tag.mono (Tag.mul (tag_translate _ _ _ hb') (Tag.mul
    (B _ ha ρ (Equiv.punitProd _) (.refl _) _ (by intros; rfl) (c*d))
    ((tag_translate _ _ _ hb).mul
      (A _ ha ρ (.refl _) (Equiv.punitProd _) _ (by intros; rfl) d)))) ?_
  calc
    _ = f+g + w₁.tick ((d+4*(c*d))+(5*(c*d))+((c*d)+4*d)+5*d) := by
      simp only [CompositeHeights.tick_add]; ac_rfl
    _ ≤ _ := add_le_add le_rfl (tick_mono _ (by rw [mul_assoc 100]; have : d ≤ c*d := Nat.le_mul_of_pos_left _ lo; omega))

end OAI.AlgebraicGeometry.ZilberPink.Transport.LocalStep
