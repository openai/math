module

public import OAI.NumberTheory.Langlands.Fare
public import OAI.NumberTheory.Langlands.Price.Distance
import OAI.NumberTheory.Langlands.Price.DContinuous
import OAI.NumberTheory.Langlands.Price.Mass

/-!
# Fare limits and estimates
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab
open _root_.Filter Topology

namespace Fare

open Langlands

instance : T2Space Fare := inferInstanceAs (T2Space (ℝ × ℂ × (ℝ → ℝ)))

instance : ContinuousSMul ℝ Fare :=
  inferInstanceAs (ContinuousSMul ℝ (ℝ × ℂ × (ℝ → ℝ)))

@[ext] theorem ext {a b : Fare} (hm : a.m = b.m) (hZ : a.Z = b.Z)
    (hr : ∀ p, a.r p = b.r p) : a = b :=
  Prod.ext hm (Prod.ext hZ (funext hr))

@[simp] theorem smul_m (k : ℝ) (a : Fare) : (k • a).m = k * a.m := rfl
@[simp] theorem smul_Z (k : ℝ) (a : Fare) : (k • a).Z = k • a.Z := rfl
@[simp] theorem smul_r (k : ℝ) (a : Fare) (p) : (k • a).r p = k * a.r p := rfl

@[fun_prop] theorem continuous_m : Continuous m := continuous_fst
@[fun_prop] theorem continuous_Z : Continuous Z := continuous_snd.fst
@[fun_prop] theorem continuous_r (p) : Continuous (fun w : Fare => w.r p) :=
  (continuous_apply p).comp continuous_snd.snd

variable {a b : Fare} {K : ℝ} {I : Type*} {l : Filter I} {f g : I → Fare}

theorem _root_.OAI.NumberTheory.Langlands.Filter.Tendsto.fare_m (hf : Tendsto f l (𝓝 a)) :
    Tendsto (fun i => (f i).m) l (𝓝 a.m) := (continuous_m.tendsto a).comp hf

theorem _root_.OAI.NumberTheory.Langlands.Filter.Tendsto.fare_Z (hf : Tendsto f l (𝓝 a)) :
    Tendsto (fun i => (f i).Z) l (𝓝 a.Z) := (continuous_Z.tendsto a).comp hf

theorem _root_.OAI.NumberTheory.Langlands.Filter.Tendsto.fare_r (hf : Tendsto f l (𝓝 a)) (p) :
    Tendsto (fun i => (f i).r p) l (𝓝 (a.r p)) := ((continuous_r p).tendsto a).comp hf

theorem tendsto_mk
    (hm : Tendsto (fun i => (f i).m) l (𝓝 a.m))
    (hZ : Tendsto (fun i => (f i).Z) l (𝓝 a.Z))
    (hr : ∀ p, Tendsto (fun i => (f i).r p) l (𝓝 (a.r p))) :
    Tendsto f l (𝓝 a) :=
  hm.prodMk_nhds (hZ.prodMk_nhds (tendsto_pi_nhds.mpr hr))

theorem rise_lim [l.NeBot] (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b))
    (h : ∀ᶠ i in l, Rise K (f i) (g i)) : Rise K a b where
  le := le_of_tendsto_of_tendsto hf.fare_m hg.fare_m (h.mono fun _ e => e.le)
  stamp p := le_of_tendsto_of_tendsto
    ((hg.fare_Z.sub hf.fare_Z).norm.add ((hg.fare_r p).sub (hf.fare_r p)).abs)
    ((hg.fare_m.mul (hg.fare_m.sub hf.fare_m)).sqrt.const_mul _)
    (h.mono fun _ e => e.stamp p)

theorem Rise.smul (h : Rise K a b) {u : ℝ} (hu : 0 ≤ u) :
    Rise K (u • a) (u • b) where
  le := mul_le_mul_of_nonneg_left h.le hu
  stamp p := by
    simp only [smul_Z, smul_m, smul_r, ← smul_sub, ← mul_sub, norm_smul, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg hu]
    rw [← mul_add, mul_mul_mul_comm u b.m u, Real.sqrt_mul (mul_nonneg hu hu),
      Real.sqrt_mul_self hu, mul_left_comm K]
    exact mul_le_mul_of_nonneg_left (h.stamp p) hu

theorem tendsto_of_rise
    (hm : Tendsto (fun i => (f i).m) l (𝓝 a.m))
    (h : ∀ᶠ i in l, Rise K a (f i)) : Tendsto f l (𝓝 a) := by
  have t : Tendsto (fun i => K * √((f i).m * ((f i).m - a.m))) l (𝓝 0) := by
    simpa using ((hm.mul (hm.sub_const a.m)).sqrt.const_mul K)
  refine tendsto_mk hm ?_ ?_
  · rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ t
    exact h.mono fun i e => by
      rw [dist_eq_norm]
      exact (le_add_of_nonneg_right (abs_nonneg _)).trans (e.stamp 0)
  · intro p
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ t
    exact h.mono fun i e => by
      rw [Real.dist_eq]
      exact (le_add_of_nonneg_left (norm_nonneg _)).trans (e.stamp p)

theorem tendsto_of_rise_delta {δ : I → ℝ} (t : Tendsto δ l (𝓝 0))
    (h : ∀ᶠ i in l, Rise K a (f i) ∧ (f i).m - a.m ≤ δ i) :
    Tendsto f l (𝓝 a) := by
  refine tendsto_of_rise ?_ (h.mono fun _ => And.left)
  have e : Tendsto (fun i => δ i + a.m) l (𝓝 a.m) := by simpa using t.add_const a.m
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds e
    (h.mono fun _ b => b.1.le) (h.mono fun _ b => sub_le_iff_le_add.mp b.2)

/-- Pointwise elementary bounds. -/
structure Basic (a : Fare) : Prop where
  norm : ‖a.Z‖ ≤ a.m
  noneg (p) : 0 ≤ a.r p
  test (p) : a.r p ≤ a.m

theorem Basic.nonneg (h : Basic a) : 0 ≤ a.m := (norm_nonneg _).trans h.norm

theorem Basic.smul (h : Basic a) {u : ℝ} (hu : 0 ≤ u) : Basic (u • a) where
  norm := by
    rw [smul_Z, norm_smul, Real.norm_eq_abs, abs_of_nonneg hu]
    exact mul_le_mul_of_nonneg_left h.norm hu
  noneg p := mul_nonneg hu (h.noneg p)
  test p := mul_le_mul_of_nonneg_left (h.test p) hu

theorem basic_lim [l.NeBot] (hf : Tendsto f l (𝓝 a))
    (h : ∀ᶠ i in l, Basic (f i)) : Basic a where
  norm := le_of_tendsto_of_tendsto hf.fare_Z.norm hf.fare_m (h.mono fun _ e => e.norm)
  noneg p := ge_of_tendsto (hf.fare_r p) (h.mono fun _ e => e.noneg p)
  test p := le_of_tendsto_of_tendsto (hf.fare_r p) hf.fare_m (h.mono fun _ e => e.test p)

theorem compact_cage (K : ℝ) : ∃ S : Set Fare, IsCompact S ∧
    ∀ a : Fare, a.Basic → a.m ≤ K → a ∈ S := by
  have c : IsCompact (Set.Icc 0 K) := isCompact_Icc
  refine ⟨_, c.prod ((isCompact_closedBall (0 : ℂ) K).prod
    (isCompact_univ_pi fun _ => c)), fun a h k =>
    ⟨⟨h.nonneg,k⟩, ?_, fun p _ => ⟨h.noneg p, (h.test p).trans k⟩⟩⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact h.norm.trans k

end Fare

end OAI.NumberTheory.Langlands.LatticeModifications.Lab

namespace OAI.NumberTheory.Langlands.Price
open LatticeModifications.Lab

variable {C : TriCat} (P : Price C)

@[simp] theorem fare_m (X) : (P.fare X).m = P.mass X := rfl
@[simp] theorem fare_Z (X) : (P.fare X).Z = P.Z X := rfl
@[simp] theorem fare_r (X p) : (P.fare X).r p = P.r p X := rfl

theorem continuous_fare (X : C) : Continuous (fun P : Price C => P.fare X) := by
  rw [continuous_iff_continuousAt]
  exact fun P => Fare.tendsto_mk ((continuous_mass X).tendsto P)
    ((continuous_Z X).tendsto P) (fun p => (continuous_r_price p X).tendsto P)

theorem fare_basic (X) : (P.fare X).Basic :=
  ⟨P.norm_Z_le_mass X, fun p => P.r_nonneg p X, fun p => P.r_le_mass p X⟩

end OAI.NumberTheory.Langlands.Price
