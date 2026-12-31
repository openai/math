module

public import OAI.Analysis.AsymptoticField.SpatialIntegral.Basic
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.LocalPressureToolbox
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.IndexSetSummation
import OAI.Analysis.AsymptoticField.AnalyticDisc.Reproduce
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscCol
import OAI.Analysis.AsymptoticField.AnalyticDisc.Quad
import OAI.Analysis.AsymptoticField.Trapezoid

/-!
# Exact reproduction and separation

Two forms of exact evaluation for smooth data:

* `Repro`: test against a smooth bounded-support reproducing kernel.
  Tensor the one-dimensional kernel, letting tests be given by
  restricted power series along lines in a neighborhood via jet
  bounds on any larger scale.
* `Sampler`: interpolate from values at an internal grid of points.
  Just apply a trapezoidal rule to this integral.

Used in the N construction (Paper III):

* `Sampler` separates smooth remainders in spatial integral kernels,
  leaving only rank-one transfers to synthesize.
* `Repro` itself helps synthesize the rank-one transfers: it lets an
  intermediate spatial variable (in a spare room) simulate evaluation
  exactly at a center in that room. Avoids a second round of separation.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SpatialIntegral
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.PressureLaw
open Analysis.AsymptoticField Set
open scoped FastCol

variable [Scale]

/-- Certificate that b reproduces wider-scale data at x by integration. -/
public structure Repro (x : AsymptoticVector3) (r : ℝ) (b : AsymptoticVector3 → 𝓡) : Prop where
  support : ∀ y, b y ≠ 0 → ‖y - x‖ ≤ r
  reg : Regular b
  jet : ∀ y, JetBound {v | ‖v‖ ≤ r} b y (r⁻¹ ^ 3)
  reproduce (f : AsymptoticVector3 → 𝓡) {w A : ℝ} : r < w →
    RegularOn f {y | ‖y - x‖ < w} →
    (∀ y, ‖y - x‖ < w → JetBound {v | ‖v‖ ≤ w} f y A) →
    spaceIntegral (fun y => b y * f y) = f x

namespace Reproduction

open Filter

variable {n : ℕ} {r : ℝ}

/-- Tate on every line of radius below r through x. -/
def Lines (r : ℝ) (f : AsymptoticVector n → 𝓡) (x : AsymptoticVector n) : Prop :=
  ∀ z, ‖z‖ < r → IsTate (fun t : 𝓡 => f (x + t • z))

lemma Lines.head {f : AsymptoticVector (n + 1) → 𝓡} {a : 𝓡} {x : AsymptoticVector n}
    (h : Lines r f (Fin.cons a x)) (d : 𝓡) (hd : ‖d‖ < r) :
    IsTate (fun t => f (Fin.cons (a + t * d) x)) := by
  have e (t : 𝓡) : (Fin.cons (a + t * d) x : AsymptoticVector (n + 1)) =
      Fin.cons a x + t • (Fin.cons d 0 : AsymptoticVector (n + 1)) := by
    ext i; cases i using Fin.cases <;> simp
  simp only [e]
  exact h _ (by simpa [norm_ccons] using hd)

lemma Lines.tail {f : AsymptoticVector (n + 1) → 𝓡} {a : 𝓡} {x : AsymptoticVector n}
    (h : Lines r f (Fin.cons a x)) :
    Lines r (fun y => f (Fin.cons a y)) x := by
  intro z hz
  have e (t : 𝓡) : (Fin.cons a (x + t • z) : AsymptoticVector (n + 1)) =
      Fin.cons a x + t • (Fin.cons 0 z : AsymptoticVector (n + 1)) := by
    ext i; cases i using Fin.cases <;> simp
  simp only [e]
  exact h _ (by simpa [norm_ccons] using hz)

lemma lines_of_jet {w A : ℝ} {f : AsymptoticVector n → 𝓡} {x y : AsymptoticVector n}
    (hf : RegularOn f {z | ‖z - x‖ < w})
    (hj : ∀ z, ‖z - x‖ < w → JetBound {v | ‖v‖ ≤ w} f z A)
    (hy : ‖y - x‖ < w) : Lines w f y := by
  intro z hz
  have hw := (norm_nonneg _).trans_lt hy
  obtain ⟨s, v, h, hs, hv⟩ := NormSurj.normalize 𝓡 hw z
  have line := BDisc.of_cjet_line (x := y) (isOpen_lt (by fun_prop) continuous_const)
    hf hj hv (fun t ht => by
      change ‖_ - x‖ < w
      rw [add_sub_right_comm]
      have : IsUltrametricDist (AsymptoticVector n) := ModelVectorSpace.ultraDist
      refine um_add_lt hy ?_
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans_lt
        (mul_lt_of_lt_one_left hw ht))
  rw [h]
  simpa only [← mul_smul, mul_comm s] using
    line.tate (hs.trans_lt ((div_lt_one hw).mpr hz))

/-! ### Dilate to the desired size -/

variable {k : 𝓡 → 𝓡} {d : 𝓡} (hk : Reproduces 0 0 1 k) (hd : 0 < d)

include hk in
lemma outside (x) (hx : x ∉ Icc (0 : 𝓡) 1) : k x = 0 :=
  hk.support x (fun h => hx ⟨h.1, h.2.trans (by norm_num)⟩)

include hk hd

lemma dilate_support {x} (hx : dilateKernel k d x ≠ 0) : x ∈ Icc 0 d := by
  simpa using dilateKernel.span hd (outside hk) hx

lemma dilate_intervalIntegral {x a b : 𝓡} {f : 𝓡 → 𝓡}
    (hf : IsTate (fun t => f (x + t * d))) (ha : a ≤ x) (hb : x + d ≤ b) :
    intervalIntegral a b (fun y => f y * dilateKernel k d (y - x)) = f x := by
  rw [dilateKernel.test hd (outside hk) hk.reg.ni zero_le_one]
  · simpa using hk.reproduces hf
  · exact hf.niOn_unit.mono fun _ h => (norm_mono h.1 h.2).trans norm_one.le
  · simpa using ha
  · simpa using hb

/-- Tensor kernel. -/
def stamp (k : 𝓡 → 𝓡) (d : 𝓡) (x : AsymptoticVector n) := ∏ j, dilateKernel k d (x j)

/-- Iterate one-dimensional reproduction. No global assumptions on f:
in the induction include the first-coordinate kernel value as a scalar
factor in the new test, so on a slice outside the support even this
test is good (zero). -/
lemma stamp_cube {x : AsymptoticVector n} {f : AsymptoticVector n → 𝓡} {b : 𝓡} (hr : ‖d‖ < r)
    (hf : ∀ y, ‖y - x‖ ≤ ‖d‖ → Lines r f y)
    (lo : ∀ j, -b ≤ x j) (hi : ∀ j, x j + d ≤ b) :
    cubeIntegral b (fun y => f y * stamp k d (y - x)) = f x := by
  induction x using Fin.consInduction with
  | elim0 =>
    simp [cubeIntegral, stamp, Subsingleton.elim (Fin.elim0 : AsymptoticVector 0) 0]
  | @cons n a x ih =>
    have h := (hf (Fin.cons a x) (by simp)).head d hr
    rw [cubeIntegral]
    refine Eq.trans (intervalIntegral_congr ?_)
      (dilate_intervalIntegral hk hd (f := fun t => f (Fin.cons t x)) h (lo 0) (hi 0))
    intro t _
    let c := dilateKernel k d (t - a)
    have g (y) (hy : ‖y - x‖ ≤ ‖d‖) : Lines r (fun z => f (Fin.cons t z) * c) y := by
      intro z hz
      by_cases hc : c = 0
      · simp only [hc, mul_zero]; exact IsTate.const _
      have near : ‖(Fin.cons t y : AsymptoticVector (n + 1)) - Fin.cons a x‖ ≤ ‖d‖ := by
        rw [show _ - _ = (Fin.cons (t - a) (y - x) : AsymptoticVector (n + 1)) by
          ext i; cases i using Fin.cases <;> simp, norm_ccons]
        have h' := dilate_support hk hd hc
        exact max_le (norm_mono h'.1 h'.2) hy
      exact ((hf _ near).tail z hz).mul (IsTate.const (K := 𝓡) c)
    refine Eq.trans (cubeIntegral_congr ?_)
      (ih g (fun i => lo i.succ) (fun i => hi i.succ))
    intro y _
    simp [stamp, Fin.prod_univ_succ, c, mul_assoc]

lemma stamp_integral {x : AsymptoticVector n} {f : AsymptoticVector n → 𝓡} (hr : ‖d‖ < r)
    (hf : ∀ y, ‖y - x‖ ≤ ‖d‖ → Lines r f y) :
    spaceIntegral (fun y => stamp k d (y - x) * f y) = f x := by
  simp_rw [mul_comm _ (f _)]
  apply Tendsto.limUnder_eq
  refine tendsto_const_nhds.congr' ?_
  have h : ∀ᶠ b in atTop, ∀ j, max (-x j) (x j + d) ≤ b :=
    eventually_all.mpr fun j => eventually_ge_atTop _
  filter_upwards [h] with b hb
  exact (stamp_cube hk hd hr hf (fun j => neg_le.mp (max_le_iff.mp (hb j)).1)
    (fun j => (max_le_iff.mp (hb j)).2)).symm

lemma stamp_support {x : AsymptoticVector n} (h : stamp k d x ≠ 0) : ‖x‖ ≤ ‖d‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
  have j := dilate_support hk hd (Finset.prod_ne_zero_iff.mp h j (Finset.mem_univ _))
  exact norm_mono j.1 j.2

lemma stamp_jet (x y : AsymptoticVector3) :
    JetBound {v | ‖v‖ ≤ ‖d‖} (fun z => stamp k d (z - x)) y (‖d‖⁻¹ ^ 3) := by
  have h (j : Fin 3) :
      JetBound {v | ‖v‖ ≤ ‖d‖} (fun z => dilateKernel k d ((z - x) j)) y ‖d‖⁻¹ := by
    simp only [Pi.sub_apply]
    simp only [sub_eq_neg_add]
    exact (dilateKernel.jetNorm hk.jetNorm hd _).comp_affine (-x j)
      (ContinuousLinearMap.proj j : AsymptoticVector3 →L[𝓡] 𝓡) (by
        exact fun z hz => (norm_le_pi_norm z j).trans hz)
  simp only [stamp, Fin.prod_univ_three, pow_succ, pow_zero, one_mul]
  exact ((h 0).mul (h 1)).mul (h 2)

omit hd in
lemma stamp_regular (d) (x : AsymptoticVector3) : Regular (fun y => stamp k d (y - x)) := by
  have h (j : Fin 3) : Regular (fun z => dilateKernel k d ((z - x) j)) :=
    (dilateKernel.reg hk.reg d).after (by fun_prop)
  simp only [stamp, Fin.prod_univ_three]
  exact ((h 0).mul (h 1)).mul (h 2)

omit hk hd

/-- A master kernel whose translates work at arbitrary centers. -/
public theorem exists_centered (hr : 0 < r) :
    ∃ b : AsymptoticVector3 → 𝓡, ∀ x, Repro x r (fun y => b (y - x)) := by
  obtain ⟨k, hk⟩ := exists_reproduces 0 0 1 zero_le_one le_rfl le_rfl (by norm_num) norm_one.le
  obtain ⟨d, hd, h⟩ : ∃ d : 𝓡, 0 < d ∧ ‖d‖ = r :=
    ⟨cpowN (Real.log r), cpowN_pos _, by rw [norm_cpowN, Real.exp_log hr]⟩
  subst r
  exact ⟨stamp k d, fun x =>
    ⟨fun _ => stamp_support hk hd, stamp_regular hk d x, stamp_jet hk hd x,
      fun _ _ _ hw hf hj => stamp_integral hk hd hw fun _ hy => lines_of_jet hf hj (hy.trans_lt hw)⟩⟩

end Reproduction

/-! ## A discrete sampler, by quadrature -/

/-- Separation table at size B, 1 < B. -/
public structure Sampler (ι : Type) [Index ι] (B : ℝ) where
  node : ι → AsymptoticVector3
  weight : ι → AsymptoticVector3 → 𝓡
  varies : Varies node
  size : ‖Index.size ι‖ ≤ B ^ 9
  store : Store univ weight
  jet : ∀ i x, JetBound {v | ‖v‖ ≤ B⁻¹} (weight i) x 1
  separate {f : AsymptoticVector3 → 𝓡} {r A : ℝ} : B⁻¹ < r →
    Regular f → (∀ x, JetBound {v | ‖v‖ ≤ r} f x A) →
    ∀ x, ‖x‖ < B → total (fun i => weight i x * f (node i)) = f x

open Index Reproduction
namespace SamplingProof

/-- Uniform grid quadrature, exact for data with support in the strict
cube and sufficiently wide line series. -/
structure Grid (ι : Type) [Index ι] (d : ℕ) (m : StepCount) (R : 𝓡) (w : ℝ) where
  node : ι → AsymptoticVector d
  varies : Varies node
  size : Index.size ι = m.n ^ d
  cube {f : AsymptoticVector d → 𝓡} : NearlyInternal f →
    (∀ x, f x ≠ 0 → ‖x‖ < ‖R‖) → (∀ x, Lines w f x) →
    total (fun i => m.pitch R ^ d * f (node i)) = cubeIntegral R f

variable {ι : Type} [Index ι] {d : ℕ} {m : StepCount} {R : 𝓡} {w : ℝ}

/-- Increase dimension: first use the old grid on slices. -/
lemma cube_step (g : Grid ι d m R w)
    {f : AsymptoticVector (d + 1) → 𝓡} (hf : NearlyInternal f) (hc : ∀ x, f x ≠ 0 → ‖x‖ < ‖R‖)
    (ht : ∀ x, Lines w f x) :
    cubeIntegral R f =
      total (fun i => intervalIntegral (-R) R fun x => m.pitch R ^ d *
        f (Fin.cons x (g.node i))) := by
  calc
    _ = intervalIntegral (-R) R
      (fun x => total fun i => m.pitch R ^ d * f (Fin.cons x (g.node i))) := by
      rw [cubeIntegral]
      refine intervalIntegral_congr fun x _ =>
        (g.cube (hf.after (NearlyInternalOn.fin_cons (.const x) .id)) ?_ (fun _ => (ht _).tail)).symm
      intro y hy
      exact (max_lt_iff.mp (norm_ccons x y ▸ hc _ hy)).2
    _ = _ :=
      intervalIntegral_isum ((NearlyInternalOn.const _).mul (hf.after
        (NearlyInternalOn.fin_cons NearlyInternalOn.id.fst
          (g.varies.ni.comp NearlyInternalOn.id.snd fun _ h => h.2))))

lemma interval_rule (hR : 0 < R) (hw : ‖m.pitch R‖ < w)
    {f : 𝓡 → 𝓡} (hf : NearlyInternal f) (hc : ∀ x, f x ≠ 0 → ‖x‖ < ‖R‖)
    (ht : ∀ x v, ‖v‖ < w → IsTate (fun t => f (x + t * v))) :
    intervalIntegral (-R) R f = total (fun i : Range m => m.pitch R * f (m.node R (encode i))) := by
  rw [← m.trapezoid hR hw hf hc ht]
  unfold total StepCount.sum
  rw [← isum_smul ((hf.after (m.ni_node R)).mono (subset_univ _))]
  exact isum_congr fun _ hi => by simp only [encode_decode (ι := Range m) _ hi, smul_eq_mul]

lemma exists_grid (hR : 0 < R) (hw : ‖m.pitch R‖ < w) (d : ℕ) :
    ∃ (ι : Type) (_ : Index ι), Nonempty (Grid ι d m R w) := by
  induction d with
  | zero =>
    exact ⟨Unit, inferInstance, ⟨⟨fun _ => 0, .const _, by simp [size_unit],
      fun _ _ _ => by simp [total_fintype, cubeIntegral]⟩⟩⟩
  | succ d ih =>
    obtain ⟨κ, _, ⟨g⟩⟩ := ih
    let n (p : κ × Range m) : AsymptoticVector (d + 1) :=
      Fin.cons (m.node R (encode p.2)) (g.node p.1)
    have hn : Varies n := NearlyInternalOn.fin_cons ((m.ni_node R).after Change.id.snd.varies.ni)
      (g.varies.pull Change.id.fst).ni
    refine ⟨_, _, ⟨⟨n, hn, ?_, ?_⟩⟩⟩
    · rw [size_prod, g.size, pow_succ]; rfl
    intro f hf hc ht
    rw [total_prod ((Varies.const _).mul (hn.comp hf (fun _ => trivial))), cube_step g hf hc ht]
    refine congrArg total (funext fun i => ?_)
    rw [interval_rule hR hw]
    · simp only [pow_succ', mul_assoc, n]
    · exact (NearlyInternalOn.const _).mul (hf.after (NearlyInternalOn.fin_cons .id (.const _)))
    · intro x hx
      have e := hc _ (right_ne_zero_of_mul hx)
      rw [norm_ccons] at e
      exact (max_lt_iff.mp e).1
    · exact fun _ v hv => (IsTate.const (K := 𝓡) _).mul ((ht _).head v hv)

end SamplingProof

open SamplingProof

/-- Interpolation by sampling on a uniform cube grid, with weights
the cubature coefficient times values of the reproducing kernel.
Use grid of side count B³ (in norm) in a region of size B;
pitch B⁻² lets us handle a B⁻¹ reproducer. -/
public theorem sampler {B : ℝ} (hB : 1 < B) :
    ∃ (ι : Type) (_ : Index ι), Nonempty (Sampler ι B) := by
  have hp := zero_lt_one.trans hB
  obtain ⟨R, -, hR, hsize⟩ := exists_int_norm B hB.le
  obtain ⟨m, hm⟩ : ∃ m : StepCount, ‖m.n‖ = B ^ 3 := by
    obtain ⟨x, hx, hx', hn⟩ := exists_int_norm (B ^ 3) (one_le_pow₀ hB.le)
    exact ⟨⟨x, hx, one_le_int hx hx'⟩, hn⟩
  have pitch : ‖m.pitch R‖ < B⁻¹ := by
    rw [m.norm_pitch, hm, hsize]
    field_simp
    exact hB
  obtain ⟨ι, _, ⟨g⟩⟩ := exists_grid hR pitch 3
  obtain ⟨b, hb⟩ := Reproduction.exists_centered (inv_pos.mpr hp)
  have reg : Regular b := by simpa using (hb 0).reg
  refine ⟨_, _, ⟨⟨g.node, fun i x => m.pitch R ^ 3 * b (g.node i - x), g.varies, ?_, ?_, ?_, ?_⟩⟩⟩
  · rw [g.size, norm_pow, hm, ← pow_mul]
  · exact (Store.const (.const _)).mul ((Store.const reg).comp
      (g.varies.store.sub (Store.const .id)) (fun _ _ _ => trivial))
  · intro i x
    let P := {v : AsymptoticVector3 | ‖v‖ ≤ B⁻¹}
    have h := ((hb (-g.node i)).jet _).comp_affine (P := P) (x := x) 0
      (-ContinuousLinearMap.id 𝓡 _) (by intro y hy; simpa [P] using hy)
    simp only [neg_apply, ContinuousLinearMap.id_apply, zero_add,
      sub_neg_eq_add, neg_add_eq_sub, inv_inv] at h
    refine ((JetBound.const _).mul h).mono ?_
    rw [norm_pow, ← mul_pow]
    exact pow_le_one₀ (by positivity) ((le_div_iff₀ hp).mp (by simpa using pitch.le))
  intro f r A hr hf hj x hx
  have hreg := (hb x).reg.mul hf
  have hc y (ne : b (y - x) * f y ≠ 0) : ‖y‖ < ‖R‖ := by
    have : IsUltrametricDist AsymptoticVector3 := ModelVectorSpace.ultraDist
    rw [hsize]
    exact um_pass_lt (((hb x).support y (left_ne_zero_of_mul ne)).trans_lt
      ((inv_lt_one_of_one_lt₀ hB).trans hB)) hx
  simp only [mul_assoc]
  rw [g.cube hreg.ni hc, ← spaceIntegral_eq hreg.ni hR.le,
    (hb x).reproduce f hr (hf.mono (subset_univ _)) (fun y _ => hj y)]
  · exact fun y hy => by_contra fun ne => hy.not_gt (hc y ne)
  · exact fun y => lines_of_jet (x := y) (hreg.mono (subset_univ _)) (fun z _ =>
      ((hb x).jet z).mul ((hj z).mono_set (fun _ h => le_trans h hr.le)))
      (by simpa using inv_pos.mpr hp)

end PressureFeedback.PressureLaw

end

end OAI.MathematicalPhysics.NavierStokes
