module

public import OAI.Geometry.PlaneColoring.Cover.PersistentTests
public import OAI.Geometry.PlaneColoring.PolarInnerProduct
public import Mathlib.Dynamics.Ergodic.Conservative

/-!
# Recurrence

Poincaré recurrence, both for analytic events and for topological returns.
For the latter we need integer steps in a dense set of directions; we use
rational directions (`z/conj z` with `z` rational in both coordinates).
-/

@[expose] public section

noncomputable section

open Set Filter _root_.Topology TopologicalSpace _root_.MeasureTheory
open scoped ENNReal
namespace OAI.Geometry.PlaneColoring.Cover

open scoped ComplexConjugate

def qpoint (p : ℚ × ℚ) : ℂ := ⟨p.1,p.2⟩

lemma dense_qpoint_ray : Dense {t | ray t ∈ range qpoint} := by
  have hd : DenseRange qpoint :=
    Complex.equivRealProdCLM.symm.surjective.denseRange.comp
      (Rat.denseRange_cast.prodMap Rat.denseRange_cast)
      Complex.equivRealProdCLM.symm.continuous
  let f (z : ℂ) := z / conj z
  intro t
  rw [mem_closure_iff_frequently]
  change ∃ᶠ u in 𝓝 t, ray u ∈ range qpoint
  rw [← frequently_map, map_ray_nhds]
  let z := ray (t / 2)
  have hz : ‖z‖ = 1 := norm_ray _
  have hn : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  have hcz : conj z ≠ 0 := by simpa using hn
  have he : ray t = f z := by
    have hmul : z * conj z = 1 := by simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    have he : ray t = z * z := by simp [z, ← ray_add]
    apply (eq_div_iff hcz).mpr
    rw [he, mul_assoc, hmul, mul_one]
  rw [he]
  have ht : Tendsto f (𝓝 z) (𝓝[{w : ℂ | ‖w‖ = 1}] (f z)) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨(tendsto_id.div (Complex.continuous_conj.tendsto _) hcz), ?_⟩
    filter_upwards [eventually_ne_nhds hn] with w hw
    simp [f, hw]
  apply ht.frequently
  refine (mem_closure_iff_frequently.mp (hd z)).mono ?_
  rintro _ ⟨⟨a,b⟩,rfl⟩
  let d := a*a + (-b)*(-b)
  refine ⟨(a*a/d+b*(-b)/d,b*a/d-a*(-b)/d), ?_⟩
  apply Complex.ext <;> simp only [qpoint, f, d, Complex.div_re, Complex.div_im,
    Complex.normSq_apply, Complex.conj_re, Complex.conj_im] <;> push_cast <;> rfl

lemma qpoint_site (p : ℚ × ℚ) :
    ∃ q : ℕ, 0 < q ∧ ∃ z, (q : ℝ) • qpoint p = Site.vec z := by
  obtain ⟨a,b⟩ := p
  refine ⟨3 * a.den * b.den, Nat.mul_pos (Nat.mul_pos (by decide) a.den_pos) b.den_pos,
    (a.num * b.den, b.num * a.den), ?_⟩
  have h (c : ℚ) : (c.num : ℝ) = c.den * (c : ℝ) := by exact_mod_cast c.den_mul_eq_num.symm
  apply Complex.ext <;> simp [qpoint, Site.vec, h] <;> ring

lemma iterate_shift (w : ℂ) (H : Cover) (n : ℕ) :
    (fun K : Cover => K.shift w)^[n] H = H.shift ((n:ℝ) • w) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [shift_shift, add_smul, add_comm]

variable {μ : ProbabilityMeasure Cover}

lemma directionalReturns_ae (hμ : Stationary μ) :
    ∀ᵐ H ∂(μ : Measure Cover), DirectionalReturns H := by
  filter_upwards [ae_all_iff.mpr (fun z =>
    (hμ z).conservative.ae_frequently_mem_of_mem_nhds)] with H hH
  apply dense_qpoint_ray.mono
  rintro t ⟨p,hp⟩
  obtain ⟨q,hq,z,hz⟩ := qpoint_site p
  obtain ⟨ψ,hψ,hlim⟩ := (mapClusterPt_iff_frequently.mpr (hH z)).tendsto_subseq
  refine ⟨fun n => ψ n * q,
    (show StrictMono _ from fun _ _ h => Nat.mul_lt_mul_of_pos_right (hψ h) hq).tendsto_atTop,
    ?_⟩
  simpa only [Function.comp_def, iterate_shift, ← hz, hp, Nat.cast_mul, mul_smul] using hlim

lemma returns_ae (hμ : Stationary μ) {A : Set Cover} (hA : AnalyticSet A) :
    ∀ᵐ H ∂(μ : Measure Cover), H ∈ A → ∃ᶠ n : ℕ in atTop, H.shift n ∈ A := by
  filter_upwards [(hμ (1,0)).conservative.ae_mem_imp_frequently_image_mem
    (analytic_null hA μ)] with H hH hh
  have hvec : Site.vec (1,0) = 3 := by apply Complex.ext <;> norm_num [Site.vec]
  have ht : StrictMono (fun n : ℕ => n*3) :=
    fun _ _ h => Nat.mul_lt_mul_of_pos_right h (by decide)
  apply ht.tendsto_atTop.frequently
  simpa [iterate_shift, hvec, Complex.real_smul] using hH hh

end OAI.Geometry.PlaneColoring.Cover
