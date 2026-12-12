module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.LocalStep.Normalization

/-!
# Pole control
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

namespace EndpointData

def t (a z : ℂ) := -log (dist z a)

lemma dz (a : ℂ) : Tendsto (fun z => dist z a) (𝓝[≠] a) (𝓝 0) := by
  simpa using ((continuous_id.dist (continuous_const (y := a))).tendsto a).mono_left
    (nhdsWithin_le_nhds (s := {a}ᶜ))

lemma rise (a : ℂ) : Tendsto (t a) (𝓝[≠] a) atTop := by
  have h : Tendsto (fun z => dist z a) (𝓝[≠] a) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨dz a,eventually_mem_nhdsWithin.mono fun _ => dist_pos.mpr⟩
  exact tendsto_neg_atBot_atTop.comp (tendsto_log_nhdsGT_zero.comp h)

lemma factor {a z : ℂ} (h : z ≠ a) : exp (-(2*t a z)) = dist z a ^ 2 := by
  rw [t,mul_neg,neg_neg,two_mul,exp_add,exp_log (dist_pos.mpr h),sq]

lemma linear (a r i : ℂ) (h : r ≠ 0 ∨ i ≠ 0) {f : ℂ → ℝ} (hf : Continuous f) :
    ∀ᶠ z in 𝓝[≠] a, dist z a ^ 2 * f z < ‖r-z*i‖ := by
  by_cases e : r = a*i
  · subst r
    have hi : i ≠ 0 := by rintro rfl; simp at h
    have b : ∀ᶠ z in 𝓝 a, dist z a * f z < ‖i‖ :=
      Filter.Tendsto.eventually_lt (Continuous.tendsto (by fun_prop) _) tendsto_const_nhds (by simp [hi])
    filter_upwards [b.filter_mono nhdsWithin_le_nhds,eventually_mem_nhdsWithin] with z bz hz
    rw [← sub_mul,norm_mul,← dist_eq_norm,dist_comm a,sq,mul_assoc]
    exact mul_lt_mul_of_pos_left bz (dist_pos.mpr hz)
  · apply Eventually.filter_mono nhdsWithin_le_nhds
    exact Filter.Tendsto.eventually_lt (Continuous.tendsto (by fun_prop) _) (Continuous.tendsto (by fun_prop) _) (by simp [sub_eq_zero,e])

lemma mild_ratio (a r : ℂ) (hr : r ≠ 0) (c : PuncturedLineData ℂ) :
    ∀ᶠ z in 𝓝[≠] a, Mild c (2*t a z) (r/z) := by
  have h₁ := linear a 0 1 (.inr one_ne_zero) (continuous_const (y := ‖r‖))
  have h₂ := eventually_all.mpr fun i : ↥c.holes => linear a r i (.inl hr) continuous_norm
  filter_upwards [h₁,h₂,eventually_mem_nhdsWithin] with z n d h
  simp only [mul_one,zero_sub,norm_neg] at n
  have nz : 0 < ‖z‖ := lt_of_le_of_lt (by positivity) n
  constructor
  · rw [norm_div,div_le_iff₀ nz,← inv_mul_le_iff₀ (exp_pos _),← exp_neg,factor h]
    exact n.le
  intro i hi
  rw [dist_eq_norm,factor h,div_sub' (norm_pos_iff.mp nz),norm_div,le_div_iff₀ nz]
  exact (d ⟨i,hi⟩).le

lemma mild_here (d : Split P ℂ) (h : Anchor P) (a : ℂ) :
    ∀ᶠ z in 𝓝[≠] a, Mild d.cage (2*t a z) 1 := by
  have clear := (d.holes (.id ℂ) 1).mp (isUnit_iff_ne_zero.mpr (h d.k d.s))
  have high : Tendsto (fun z => 2*t a z) (𝓝[≠] a) atTop := (rise a).const_mul_atTop (by norm_num)
  have small : Tendsto (fun z => exp (-(2*t a z))) (𝓝[≠] a) (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp high
  have := eventually_all.mpr fun i : ↥d.cage.holes => small.eventually (gt_mem_nhds
    (dist_pos.mpr (sub_ne_zero.mp (clear i.1 i.2).ne_zero)))
  filter_upwards [high.eventually (eventually_ge_atTop 0),this] with z ht hd
  exact ⟨by simpa using (one_le_exp ht),fun i hi => (hd ⟨i,hi⟩).le⟩

lemma clears_of {L : TensorBand} {a : ℂ} {f : ℂ → MatrixFamily L} {l} {i n m : ℕ}
    (h : ∀ᶠ z in 𝓝[≠] a, ‖f z l i n‖ ≤ exp ((m:ℝ)*t a z)) :
    Clears (m+1) a f l i n := by
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ (dz a)
  filter_upwards [h,eventually_mem_nhdsWithin] with z hz hne
  have hp : 0 < dist z a := dist_pos.mpr hne
  calc
    _ ≤ dist z a ^ (m+1) * exp ((m:ℝ)*t a z) := by gcongr
    _ = dist z a := by
      rw [exp_nat_mul,t,exp_neg,exp_log hp,pow_succ',mul_assoc,inv_pow,mul_inv_cancel₀
        (by positivity),mul_one]

lemma pole [Fintype G] (h : Anchor P) (o : PlaneStep F) {c₁ : ℕ} (lo : 0 < c₁)
    {L : TensorBand} (ρ : G →* Token L) {σ s x} (hx : Plane.Lit σ s 1 x)
    (r a : ℂ) (hr : r ≠ 0) :
    ∃ B : ℕ, ∀ (y : ℂ → Frame F), (∀ᶠ z in 𝓝[≠] a, Plane.Lit σ s (r/z) (y z)) →
      ∀ l i n,
      Clears (B+100*c₁*n) a (fun z => o.pair c₁ ρ x (y z)) l i n ∧
      Clears (B+100*c₁*n) a (fun z => o.pair c₁ ρ (y z) x) l i n := by
  obtain ⟨d,rfl,rfl⟩ := arch_split h σ s
  obtain ⟨B,b⟩ := wear d o lo ρ
  refine ⟨B+1,fun y hy l i n => ?_⟩
  rw [add_right_comm]
  constructor <;> apply clears_of <;>
    filter_upwards [hy,mild_ratio a r hr d.cage,mild_here d h a,(rise a).eventually b]
      with z hz mr mh k
  · exact k hx hz mh mr l i n
  · exact k hz hx mr mh l i n

end EndpointData

end OAI.AlgebraicGeometry.ZilberPink.Transport.LocalStep
