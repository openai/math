module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Powered
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Terms
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.EngineRun

/-!
# Charging wages and density

An earnings condition on a weight-indexed family of wages, e.g. wage =
real part of an evaluated fee. Need linearity and continuity on eligible
weights only.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

open LatticeModifications Sweep UpperHalfPlane

variable {V : Type} [SeminormedAddCommGroup V] [NormedSpace ℝ V]

structure Accrues (X : Dial) (K : Set V) (x : V → X.C.Obj → ℝ) (c : ℝ) : Prop where
  linear (v : X.C.Obj) : ∃ l : V →ₗ[ℝ] ℝ, K.EqOn (x · v) l
  continuous (v) : ContinuousOn (x · v) K
  charge {w} : w ∈ K → IsCharge (C := X.C.triCat) (x w)
  bound {w} : w ∈ K → ∀ v, |x w v| ≤ c * ‖w‖ * (X.price I).mass v

namespace Accrues

variable {X : Dial} {K : Set V} {x : V → X.C.Obj → ℝ} {c : ℝ}

lemma windfall
    (sub : ∀ ⦃u v⦄, u ∈ K → v ∈ K → u - v ∈ K)
    (lin : ∀ v, ∃ l : V →ₗ[ℝ] ℝ, K.EqOn (x · v) l)
    (charge : ∀ ⦃w⦄, w ∈ K → IsCharge (C := X.C.triCat) (x w))
    (bound : ∀ ⦃w⦄, w ∈ K → ∀ v, |x w v| ≤ c * ‖w‖ * (X.price I).mass v) :
    Accrues X K x c := by
  refine ⟨lin, fun v => ?_, @charge, @bound⟩
  obtain ⟨l, hl⟩ := lin v
  apply LipschitzOnWith.continuousOn (K := (c * (X.price I).mass v).toNNReal)
  rw [lipschitzOnWith_iff_norm_sub_le]
  intro a ha b hb
  change ‖x a v - x b v‖ ≤ _
  have hl : ∀ ⦃w⦄, w ∈ K → x w v = l w := @hl
  rw [hl ha, hl hb, ← map_sub, ← hl (sub ha hb), Real.norm_eq_abs]
  apply (bound (sub ha hb) v).trans
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _)

lemma model (h : Accrues X K x c) :
    ∃ l : V →ₗ[ℝ] (X.C.Obj → ℝ), K.EqOn x l := by
  choose l hl using h.linear
  exact ⟨LinearMap.pi l, fun _ hw => funext (fun v => hl v hw)⟩

end Accrues


variable {X Y : Dial} {M : Type} {u : Parcel M X Y}
  {x : V → X.C.Obj → ℝ} {y : V → Y.C.Obj → ℝ} {c : ℝ}

lemma Cargo.upgrade {t : Terms M V} {raw : Set V}
    (h : Cargo u {t with light := raw} x y)
    (income : Accrues X t.ok x c)
    (dense : t.ok ∩ t.light ⊆
      closure (t.ok ∩ (Submodule.span ℝ (t.ok ∩ raw) : Set V)))
    (ready : t.grid.ready (heights X))
    (power : ∀ τ ∈ t.domain, ∃ m : Meter, m.g ≤ t.grid.g ∧ u.Powered τ m) :
    Cargo u t x y := by
  refine ⟨h.xSpire, h.ySpire, ?_⟩
  intro τ hτ w hw hl
  obtain ⟨m, hg, p⟩ := power τ hτ
  refine p.closure hg ready x ?_ (fun _ e => income.charge e.1) (fun _ e => income.bound e.1)
    (dense ⟨hw, hl⟩)
    (fun v => (income.continuous v w hw).mono Set.inter_subset_left)
    ((continuous_const.mul continuous_norm).continuousWithinAt)
  obtain ⟨l, same⟩ := income.model
  intro a e
  rw [same e.1]
  refine Parcel.Flare.span l ?_ _ e.2
  intro b hb
  rw [←same hb.1]
  exact h.flare hτ hb.1 hb.2

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
