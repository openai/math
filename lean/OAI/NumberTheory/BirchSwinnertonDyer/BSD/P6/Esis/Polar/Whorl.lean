module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Comets
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Spoke
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Single lattice series of spoke kernels

With negative degree and coefficients of mean zero these converge
in the flurry sense, with continuous and analytic parameter dependence.
For degree below -2 direct absolute (locally normal) convergence
doesn't require mean zero. Also normal series helpers.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar

open Filter Topology

open Matrix
open scoped ContDiff ComplexConjugate



open Set

namespace NormalSeries

variable {X ι κ E : Type*} [NormedAddCommGroup E]
variable {T : Set X}

lemma mul_range {f : X → ι → ℂ} (h : NormalSeries T f)
    [Finite κ] (k : ι → κ) (c : κ → ℂ) :
    NormalSeries T (fun x i => c (k i) * f x i) := by
  obtain ⟨b, hb⟩ := (finite_range (fun i => ‖c i‖)).bddAbove
  refine h.dominate b (fun _ _ i => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hb ⟨_,rfl⟩) (norm_nonneg _)


variable [TopologicalSpace X]

lemma cont [CompleteSpace E] {f : X → ι → E} (h : NormalSeries T f)
    (hc : ∀ i, ContinuousOn (fun x => f x i) T) :
    ContinuousOn (fun x => ∑' i, f x i) T := by
  obtain ⟨a,ha,_,hb⟩ := h
  exact continuousOn_tsum hc ha fun i x hx => hb _ hx i

end NormalSeries

def reed (z : ℂ) (v : Row ℤ) := vz v z / Real.sqrt z.im

def pin (j : ℤ) (s z : ℂ) (v : Row ℤ) :=
  spoke j s (reed z v)

private def pan (j : ℤ) (p : ℂ × ℂ) (v : Row ℝ) :=
  spoke j p.1 (chord v p.2 / Real.sqrt p.2.im)

variable (j : ℤ) {s z : ℂ}


private lemma pan_eq (s z v) :
    pan j (s,z) (rowCast ℝ v) = pin j s z v := by
  simp [pan, pin, reed, chord_cast]

private lemma pan_smooth (hz : 0 < z.im) {v} (hv : v ≠ 0) :
    ContDiffAt ℝ ∞ (Function.uncurry (pan j)) ((s,z),v) := by
  have hm : (Real.sqrt z.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hz).ne'
  let f (x : (ℂ × ℂ) × Row ℝ) := (x.1.1, chord x.2 x.1.2 / Real.sqrt x.1.2.im)
  have h : ContDiffAt ℝ ∞ f ((s,z),v) := by
    simp only [f, div_eq_mul_inv, ← Complex.ofRealCLM_apply, ← Complex.imCLM_apply]
    fun_prop (disch := first | exact hz.ne' | exact hm)
  exact (spoke_smooth j s (div_ne_zero (chord_ne hv hz) hm)).comp (f := f) _ h

lemma pin_cont (hz : 0 < z.im) (v) :
    ContinuousAt (fun p : ℂ × ℂ => pin j p.1 p.2 v) (s,z) := by
  rw [show (fun p : ℂ × ℂ => pin j p.1 p.2 v) =
        (fun p => pan j p (rowCast ℝ v)) by funext; rw [← pan_eq]]
  rcases eq_or_ne (rowCast ℝ v) 0 with he|he
  · simp [he, pan]; exact continuousAt_const
  · exact (pan_smooth j hz he).continuousAt.comp (f := fun p => (p,rowCast ℝ v)) (continuousAt_id.prodMk_nhds continuousAt_const)


private lemma pan_compass {T : Set (ℂ × ℂ)} {r : ℝ}
    (hh : ∀ p ∈ T, r ≤ p.1.re ∧ 0 < p.2.im) :
    Compass T r (pan j) where
  smooth p hp v hv := (pan_smooth j (hh p hp).2 hv).of_le (by decide)
  zero p hp := by simp [pan]
  scale p hp t ht := by
    have pt : 0 < t := by linarith
    refine ⟨(t:ℂ)^(-p.1), ?_, fun v => ?_⟩
    · rw [Complex.norm_cpow_eq_rpow_re_of_pos pt, Complex.neg_re]
      exact Real.rpow_le_rpow_of_exponent_le ht (neg_le_neg (hh p hp).1)
    rw [pan, chord_smul, mul_div_assoc, spoke_mul, spoke_pos j _ pt]
    rfl

lemma pin_normal {T : Set ℂ} (hT : IsCompact T) (hh : ∀ z ∈ T, 0 < z.im) (hs : 2 < s.re) :
    NormalSeries T (pin j s) := by
  let f (z : ℂ) := (s,z)
  have hp := pan_compass j (T := f '' T) (r := s.re)
    (by rintro _ ⟨z,hz,rfl⟩; exact ⟨le_rfl, hh z hz⟩)
  exact ((hp.normal (hT.image (by fun_prop)) hs).comp (mapsTo_image f T)).congr
    (fun z _ => pan_eq j s z)


variable {D : ℕ} [NeZero D]

def wrap (c : Tile D → ℂ) (s z : ℂ) (j : ℤ) : ℂ :=
  ∑' v, glaze D (fun w => c (tile D w) * pin j s z w) v

variable {c : Tile D → ℂ}


private lemma pin_local (hc : ∑ P, c P = 0) (hs : 0 < s.re) (hz : 0 < z.im) :
    ∃ T ∈ 𝓝 (s,z), let f := fun p : ℂ × ℂ =>
                        glaze D (fun v => c (tile D v) * pin j p.1 p.2 v);
                     NormalSeries T f ∧
                     ∀ v, ContinuousOn (fun p => f p v) T := by
  obtain ⟨r,hr,hs⟩ := exists_between hs
  obtain ⟨T,hT,hN,hh⟩ := exists_compact_subset
    (((isOpen_lt continuous_const Complex.continuous_re).prod
      (isOpen_lt continuous_const Complex.continuous_im))) (x := (s,z)) ⟨hs,hz⟩
  have h := pan_compass j (T := T) (fun p hp => ⟨le_of_lt (hh hp).1,(hh hp).2⟩)
  refine ⟨T, mem_interior_iff_mem_nhds.mp hN, ?_⟩
  simp only [← pan_eq, ← smul_eq_mul]
  exact ⟨h.normal_glaze hT hr hc, h.glaze_cont c⟩

lemma wrap_flurry (hc : ∑ P, c P = 0) (hs : 0 < s.re) (hz : 0 < z.im) :
    HasFlurry (fun v => c (tile D v) * pin j s z v) (wrap c s z j) :=
  let ⟨_, ht, h, _⟩ := pin_local j hc hs hz
  hasFlurry_glaze (h.summable (mem_of_mem_nhds ht)).hasSum


lemma wrap_hasSum (hc : ∑ P, c P = 0) (hs : 2 < s.re) (hz : 0 < z.im) :
    HasSum (fun v => c (tile D v) * pin j s z v) (wrap c s z j) :=
  (wrap_flurry j hc (by linarith) hz).eq_hasSum
    (((pin_normal j (T := {z}) isCompact_singleton (by simpa) hs).mul_range
      (tile D) c).summable rfl)

lemma wrap_cont (hc : ∑ P, c P = 0) (hs : 0 < s.re) (hz : 0 < z.im) :
    ContinuousAt (fun p : ℂ × ℂ => wrap c p.1 p.2 j) (s,z) :=
  let ⟨_,ht,h,hc⟩ := pin_local j hc hs hz
  (h.cont hc).continuousAt ht

lemma wrap_analytic (hc : ∑ P, c P = 0) (hs : 0 < s.re) (hz : 0 < z.im) :
    AnalyticAt ℂ (fun s' => wrap c s' z j) s := by
  obtain ⟨T,ht,h,_⟩ := pin_local j hc hs hz
  let k (s : ℂ) := (s,z)
  have hn : k ⁻¹' T ∈ 𝓝 s := (show ContinuousAt k s from by fun_prop) ht
  exact (h.comp (mapsTo_preimage k T)).analyticAt hn fun v _ _ =>
    diff_glaze (fun w => (spoke_entire j (reed z w) _).const_mul _) v


/-! ## Paired kernels -/

def pennon (n : ℕ) (s z t : ℂ) (v w : Row ℤ) : ℂ :=
  vane n s z.im t (reed z v) (reed z w)


namespace HasFlurry

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]
variable {f : G → ℂ} {g : H → ℂ} {x y : ℂ}

lemma mul_left (h : HasFlurry f x) (c : ℂ) : HasFlurry (fun v => c * f v) (c * x) :=
  h.smul c

lemma mul_right (h : HasFlurry f x) (c : ℂ) : HasFlurry (fun v => f v * c) (x * c) := by
  simpa only [mul_comm c] using h.mul_left c

lemma div_const (h : HasFlurry f x) (c : ℂ) : HasFlurry (fun v => f v / c) (x / c) := by
  simp only [div_eq_mul_inv]
  exact h.mul_right _

end HasFlurry


variable (n : ℕ)
lemma pennon_eq (s z t v w) :
    pennon n s z t v w = jiblet n z.im t * pin (port n) s z v * pin (stern n) s z w :=
  rfl

lemma pennon_neg (s z t : ℂ) (v w) :
    pennon n s z t (-v) w = (-1)^(n+1) * pennon n s z t v w := by
  have e : reed z (-v) = -reed z v := by simp [reed,vz]; ring
  simp only [pennon,e,vane_neg]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar
