module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Fleet
public import OAI.NumberTheory.Langlands.BlochKato.HS.Rescale

/-!
# Changing units in a mint
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Geometry.Langlands

open _root_.MeasureTheory
open scoped RealInnerProductSpace

variable (c : PosReal)

lemma halfDist_rescale {X : Type} [MetricSpace X] (x y : Rescaled c X) :
    halfDist x y = (c : ℝ) ^ 2 * halfDist x.val y.val := by
  rw [halfDist, Rescaled.dist_eq, halfDist]
  ring

namespace Pool

variable {X : Type} (P : Pool X)

@[instance_reducible]
def rescale : Pool (Rescaled c X) where
  space := Rescaled c P
  S g x := ⟨P.S g x.val⟩
  J m x := (c : ℝ) ^ 2 * P.J m.val x.val

lemma J_rescale (m x) :
    (P.rescale c).J m x = (c : ℝ) ^ 2 * P.J m.val x.val := rfl

lemma val_S_rescale (g x) :
    ((P.rescale c).S g x).val = P.S g x.val := rfl

lemma η_rescale (g m x) :
    (P.rescale c).η g m x = c * P.η g m.val x.val := by
  rw [η, Rescaled.dist_eq, val_S_rescale, η, mul_div_assoc]

lemma defect_rescale (g m n) :
    (P.rescale c).defect g m n = (c : ℝ) ^ 2 * P.defect g m.val n.val := by
  rw [defect, halfDist_rescale, halfDist_rescale, halfDist_rescale, halfDist_rescale,
    Rescaled.val_interp, Rescaled.val_zero, defect]
  ring

variable [MetricSpace X] [Zero X]

lemma Γ_rescale (g m x) :
    (P.rescale c).Γ g m x = (c : ℝ) ^ 2 * P.Γ g m.val x.val := by
  rw [Γ, halfDist_rescale, halfDist_rescale, J_rescale,
    Rescaled.val_zero, Rescaled.val_zero, Γ]
  ring

theorem Law.rescale {P : Pool X} (h : P.Law) : (P.rescale c).Law where
  zero_left x := by rw [J_rescale, Rescaled.val_zero, h.zero_left, mul_zero]
  zero_right m := by rw [J_rescale, Rescaled.val_zero, h.zero_right, mul_zero]
  speed hg x := by
    rw [Rescaled.dist_eq, Rescaled.dist_eq, val_S_rescale, Rescaled.val_zero,
      Rescaled.val_zero, h.speed hg, mul_left_comm]
  lip hg x y := by
    rw [Rescaled.dist_eq, Rescaled.dist_eq, val_S_rescale, val_S_rescale]
    have := c.property
    linear_combination (c : ℝ) * h.lip hg x.val y.val
  mixed m n x y := by
    rw [J_rescale, J_rescale, J_rescale, J_rescale, Rescaled.dist_eq, Rescaled.dist_eq]
    linear_combination (c : ℝ)^2 * h.mixed m.val n.val x.val y.val
  mid m n x := by
    rw [J_rescale, J_rescale, J_rescale, Rescaled.val_interp]
    linear_combination (c : ℝ)^2 * h.mid m.val n.val x.val
  lower hg m x := by
    rw [η_rescale, Γ_rescale]
    linear_combination (c : ℝ)^2 * h.lower hg m.val x.val
  upper hg x y := by
    rw [Γ_rescale, val_S_rescale, halfDist_rescale]
    exact mul_le_mul_of_nonneg_left (h.upper hg _ _) (sq_nonneg _)

end Pool

namespace Mint

open Analysis.Langlands

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {M : Age.Score G} {Ω : Type} [MeasurableSpace Ω]
  {μ : Measure Ω} {lab : Ω → TimeGroup G}
  (B : Mint M μ lab)

@[instance_reducible]
def rescale : Mint M μ lab where
  X := Rescaled c B.X
  d := B.d.rescale c
  w x := (c : ℝ)^2 • B.w x.val
  χ := (c : ℝ)^2 * B.χ
  P ω := (B.P ω).rescale c
  bill := B.bill
  Earn f m r := B.Earn f (fun ω => (m ω).val) (r / (c : ℝ)^2)

variable (f : Age G) (m n : (B.rescale c).Edit)

lemma fare_rescale (x) :
    (B.rescale c).fare f x = (c : ℝ)^2 * B.fare f x.val := by
  change _ * ((c : ℝ)^2 * _) + _ * ((c : ℝ)^2 * _) - ⟪_, (c : ℝ)^2 • _⟫ = _
  rw [real_inner_smul_right, fare]
  ring

lemma inc_rescale (x y ω) :
    (B.rescale c).inc m x y ω =
      (c : ℝ)^2 * B.inc (fun v => (m v).val) x.val y.val ω := by
  rw [inc, inc, mul_sub]
  rfl

lemma γ_rescale (x ω) :
    (B.rescale c).γ f m x ω =
      (c : ℝ)^2 * B.γ f (fun v => (m v).val) x.val ω :=
  Pool.Γ_rescale c (B.P ω) _ _ _

lemma η_rescale (x ω) :
    (B.rescale c).η f m x ω =
      c * B.η f (fun v => (m v).val) x.val ω :=
  Pool.η_rescale c (B.P ω) _ _ _

private lemma pay_scale {f} {k : ℝ} {u v} (h : ∀ ω, u ω = k * v ω) :
    (B.rescale c).pay f u = k * B.pay f v := by
  rw [show u = k • v from funext h, map_smul]
  rfl

lemma deduction_rescale :
    (B.rescale c).deduction f m =
      (c : ℝ)^2 * B.deduction f (fun v => (m v).val) := by
  apply pay_scale
  intro ω
  rw [halfDist_rescale, Rescaled.val_zero]
  ring

lemma save_rescale :
    (B.rescale c).save f m n =
      (c : ℝ)^2 * B.save f (fun v => (m v).val) (fun v => (n v).val) := by
  apply pay_scale
  intro ω
  change _ * ((B.P ω).rescale c).defect .. = _
  rw [Pool.defect_rescale, mul_left_comm]

lemma charge_rescale (x g) :
    (B.rescale c).charge f m x g =
      (c : ℝ)^2 * B.charge f (fun v => (m v).val) x.val g := by
  apply pay_scale
  intro ω
  rw [γ_rescale, mul_left_comm]

lemma swing_rescale (a b x) :
    (B.rescale c).swing f m a b x =
      c * B.swing f (fun v => (m v).val) a b x.val := by
  apply pay_scale
  intro ω
  rw [η_rescale, mul_left_comm]

lemma tests_rescale (a b x p q) :
    (B.rescale c).tests f m a b x p q =
      (c : ℝ)^2 * B.tests f (fun v => (m v).val) a b x.val p.val q.val := by
  apply pay_scale
  intro ω
  rw [γ_rescale, γ_rescale, γ_rescale, halfDist_rescale, halfDist_rescale]
  ring

lemma d_rescale : (B.rescale c).d = B.d.rescale c := rfl

lemma earn_rescale (r) :
    (B.rescale c).Earn f m r ↔ B.Earn f (fun v => (m v).val) (r / (c : ℝ)^2) := Iff.rfl

lemma Jensen.rescale {B : Mint M μ lab} {s h} (hj : B.Jensen s h) :
    (B.rescale c).Jensen s (h.rescale c) := by
  intro f hf z j x hx y hy t ht ht'
  have eq (a) : j a =
      (c : ℝ)^2 * B.bill (fun ω => s ω * (B.P ω).J (B.solar f z.val ω) a.val) := by
    rw [← smul_eq_mul, ← map_smul]
    apply congrArg B.bill
    exact funext fun ω => mul_left_comm (s ω) ((c : ℝ)^2) _
  simp only [eq, Concave.rescale_apply]
  rw [Rescaled.val_interp]
  linear_combination (c : ℝ)^2 * hj hf z.val x.val hx y.val hy t ht ht'

theorem Law.rescale {B : Mint M μ lab} (h : B.Law) : (B.rescale c).Law where
  proj := h.proj
  pool ω := (h.pool ω).rescale c
  trace := h.trace.rescale c
  jensen_h := Jensen.rescale c h.jensen_h
  jensen_v := Jensen.rescale c h.jensen_v
  backed hf he := by
    obtain ⟨K, H⟩ := h.backed hf he
    refine ⟨c * K, fun ω => ?_⟩
    rw [Rescaled.dist_eq, mul_assoc]
    exact mul_le_mul_of_nonneg_left (H ω) c.property.le
  rate hf he k hk := h.rate hf he k hk
  solar hf x hx := by
    rw [earn_rescale, fare_rescale, show (B.rescale c).χ = (c : ℝ)^2 * B.χ from rfl,
      ← mul_add, mul_div_cancel_left₀ _ (pow_pos c.property 2).ne']
    exact h.solar hf x.val hx
  mid {f m r n s} hf he he' := by
    rw [earn_rescale] at he he' ⊢
    rw [save_rescale, add_div _ (_ * _), mul_div_cancel_left₀ _ (pow_pos c.property 2).ne',
      div_right_comm, add_div r s]
    convert h.mid hf he he' using 1
    exact funext fun ω => Rescaled.val_interp _ _ _
  upper {f m r} hf he a b ha hb x := by
    rw [earn_rescale] at he
    dsimp only
    rw [d_rescale, HS.joint_rescale, fare_rescale, DegreePair.surplus_rescale,
      swing_rescale, charge_rescale, tests_rescale, DegreePair.h_rescale, DegreePair.v_rescale,
      Concave.prox_rescale _ _ ha, Concave.prox_rescale _ _ hb,
      ← mul_div_cancel₀ r (pow_pos c.property 2).ne']
    linear_combination (c : ℝ)^2 * h.upper hf he a b ha hb x.val
  combine {f m r g n s} hf hg hd he he' a b ha hb x := by
    dsimp only
    rw [earn_rescale] at he he' ⊢
    rw [d_rescale, HS.joint_rescale, DegreePair.surplus_rescale,
      charge_rescale, charge_rescale]
    convert h.combine hf hg hd he he' a b ha hb x.val using 1
    · exact funext fun ω => by rw [paste, paste]; split <;> rfl
    · have := c.property
      field_simp

end Mint
end OAI.NumberTheory.Langlands.BlochKato.SR
