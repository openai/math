module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code.Aut
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Pi
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.Ring

/-!
# Boolean circuit polynomial

Variant of Vi1. One-hot symbol bits, plus print, guard and transmission bits.
All-zero represents blank. The polynomial is laid out as linear combinations
and oriented quartic products. First select a complete input triple (working
even across quiescent stretches); then restore at the combined bit, killing
the differential. Zero input is a fixed point with no bias terms.

We give elementary analytic estimates on this polynomial, also used for
the contraction in Vk.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped ComplexConjugate ContDiff

def abs4 (z : ℂ) : ℂ := z * z * conj z * conj z

def quart (z : Fin 4 → ℂ) : ℂ := z 0 * z 1 * conj (z 2) * conj (z 3)

def restore (z : ℂ) : ℂ := (4/3) * abs4 z - (1/3) * abs4 (abs4 z)

@[simp] lemma abs4_zero : abs4 0 = 0 := by simp [abs4]
@[simp] lemma abs4_one : abs4 1 = 1 := by simp [abs4]

lemma quart_eq_zero {z : Fin 4 → ℂ} (i : Fin 4) (hi : z i = 0) : quart z = 0 := by
  obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  all_goals simp [quart, hi]

inductive Track
  | state (s : ℕ)
  | print
  | guard
  | tx (s : ℕ)
  deriving DecidableEq, Inhabited

namespace Aut
variable (a : Aut)

def tracks : Finset Track :=
  insert .print (insert .guard
    (((a.syms.erase 0).image Track.state) ∪ a.boots.image Track.tx))

@[simp] lemma state_mem {s} : .state s ∈ a.tracks ↔ s ≠ 0 ∧ s ∈ a.syms := by simp [tracks]
@[simp] lemma tx_mem_tracks {s} : .tx s ∈ a.tracks ↔ s ∈ a.boots := by simp [tracks]
@[simp] lemma print_mem : .print ∈ a.tracks := by simp [tracks]
@[simp] lemma guard_mem : .guard ∈ a.tracks := by simp [tracks]

def bit (s : ℕ) : Track → Bool
  | .state i => s == i
  | .print => a.print s
  | .guard => a.guard s
  | .tx i => a.tx s == i

def val (s : ℕ) (t : Track) : ℂ := if a.bit s t then 1 else 0

lemma abs4_val (s t) : abs4 (a.val s t) = a.val s t := by
  unfold val; split <;> simp

lemma bit_zero {t} (ht : t ∈ a.tracks) : a.bit 0 t = false := by
  obtain ⟨hp,hg,hx⟩ := a.obs_zero (.inl rfl)
  cases t with
  | print => exact hp
  | guard => exact hg
  | state => simpa [bit] using Ne.symm (a.state_mem.mp ht).1
  | tx => simpa [bit, hx] using Ne.symm (a.boot_ne (a.tx_mem_tracks.mp ht))

lemma val_zero {t} (ht : t ∈ a.tracks) : a.val 0 t = 0 := by simp [val, a.bit_zero ht]

abbrev Triangle := Fin 3 → ℕ
abbrev Vec := Fin 3 → Track → ℂ

def triangles : Finset Triangle := Fintype.piFinset fun _ => a.syms

lemma mem_triangles {v} : v ∈ a.triangles ↔ ∀ i, v i ∈ a.syms := Fintype.mem_piFinset

lemma blank_mem : 0 ∈ a.triangles := a.mem_triangles.mpr fun _ => a.zero_mem

def bits (v : Triangle) : Vec := fun i => a.val (v i)

def pivot (v : Triangle) : Fin 3 :=
  if h : ∃ i, v i ≠ 0 then h.choose else 0

lemma pivot_ne {v : Triangle} (hv : v ≠ 0) : v (pivot v) ≠ 0 := by
  unfold pivot; split
  · next h => exact h.choose_spec
  next h => exact False.elim (hv (funext (not_exists_not.mp h)))

/-- Read-out weights on state symbols. -/
def wt (j : Fin 3) (f : ℕ → ℤ) (i : Fin 3) : Track → ℤ
  | .state s => if i = j then f s else 0
  | _ => 0

def key (v : Triangle) : Fin 3 → Track → ℤ :=
  wt (pivot v) (fun s => if v (pivot v) = s then 1 else 0)

/-- Four selector forms for the candidate triangle v.
First pivot; then three detectors, using the pivot as constant
in a test for a quiescent symbol. -/
def weight (v : Triangle) : Fin 4 → Fin 3 → Track → ℤ :=
  Fin.cases (key v) fun j =>
    if v j = 0 then key v - wt j (fun _ => 1)
    else wt j (fun s => if v j = s then 1 else 0)

def form (w : Fin 3 → Track → ℤ) (z : Vec) : ℂ :=
  ∑ i, ∑ t ∈ a.tracks, w i t * z i t

def select (v : Triangle) (z : Vec) : ℂ := quart (fun i => a.form (weight v i) z)

def combine (t : Track) (z : Vec) : ℂ :=
  ∑ v ∈ a.triangles, a.val (a.step v) t * a.select v z

/-- Self-update unmasked polynomial on the scalar emission `z`. -/
def phi (t : Track) (z : Vec) : ℂ := restore (a.combine t z)

/-- Same on aligned (post-lift) state inputs. -/
def aligned (t : Track) (z : Vec) : ℂ := a.phi t (fun i j => abs4 (z i j))

lemma form_sub (w w' z) : a.form (w - w') z = a.form w z - a.form w' z := by
  simp [form, sub_mul, Finset.sum_sub_distrib]

open Finset in
lemma form_wt (j f) {u} (hu : u ∈ a.triangles) :
    a.form (wt j f) (a.bits u) = if u j = 0 then 0 else (f (u j) : ℂ) := by
  unfold form
  rw [sum_eq_single_of_mem j (mem_univ _)]
  · split
    · next h =>
        exact sum_eq_zero fun t ht => by rw [bits, h, a.val_zero ht, mul_zero]
    next h =>
      rw [sum_eq_single_of_mem (.state (u j)) (a.state_mem.mpr ⟨h, a.mem_triangles.mp hu j⟩)]
      · simp [wt, bits, val, bit]
      rintro (_|_|_|_) _ ht
      · next s _ => simp [bits, val, bit, show u j ≠ s from fun e => ht (congrArg _ e.symm)]
      all_goals simp [wt]
  · intro i _ hi
    exact sum_eq_zero fun t _ => by cases t <;> simp [wt, hi]

open Classical in
lemma select_bits {v : Triangle} (hv : v ≠ 0) {u} (hu : u ∈ a.triangles) :
    a.select v (a.bits u) = if u = v then 1 else 0 := by
  have hp : a.form (key v) (a.bits u) = if v (pivot v) = u (pivot v) then 1 else 0 := by
    rw [key, a.form_wt _ _ hu]
    split
    · next h => simp [h, pivot_ne hv]
    split <;> simp
  unfold select
  by_cases e : v (pivot v) = u (pivot v)
  · rw [ite_eq_left e] at hp
    have hs (j : Fin 3) : a.form (weight v j.succ) (a.bits u) = if u j = v j then 1 else 0 := by
      rw [weight, Fin.cases_succ]
      split
      · next h => rw [form_sub, hp, a.form_wt _ _ hu, h]; split <;> norm_num
      next h =>
        rw [a.form_wt _ _ hu]
        split
        · next h' => rw [h', ite_eq_right (Ne.symm h)]
        split
        · next h => simp [h]
        next h => simp [Ne.symm h]
    split
    · next eq =>
        have he (i : Fin 4) : a.form (weight v i) (a.bits u) = 1 := by
          refine Fin.cases hp ?_ i
          intro j; rw [hs, ite_eq_left (congrFun eq j)]
        simp [quart, he]
    next huv =>
      obtain ⟨j, hj⟩ := not_forall.mp (mt funext huv)
      exact quart_eq_zero j.succ ((hs j).trans (ite_eq_right hj))
  rw [ite_eq_right e] at hp
  rw [ite_eq_right (fun h => e (congrFun h.symm _))]
  exact quart_eq_zero 0 hp

lemma combine_bits {t} (ht : t ∈ a.tracks) {u} (hu : u ∈ a.triangles) :
    a.combine t (a.bits u) = a.val (a.step u) t := by
  classical
  have h0 : a.val (a.step 0) t = 0 := by
    rw [show a.step 0 = 0 from a.step_zero, a.val_zero ht]
  unfold combine
  rw [Finset.sum_eq_single_of_mem u hu]
  · by_cases h : u = 0
    · rw [h, h0, zero_mul]
    rw [a.select_bits h hu, ite_eq_left rfl, mul_one]
  · intro v _ hv
    by_cases h : v = 0
    · rw [h, h0, zero_mul]
    rw [a.select_bits h hu, ite_eq_right (Ne.symm hv), mul_zero]

lemma abs4_bits (u) : (fun i t => abs4 (a.bits u i t)) = a.bits u :=
  funext fun _ => funext fun _ => a.abs4_val ..

lemma aligned_bits {t} (ht : t ∈ a.tracks) {u} (hu : u ∈ a.triangles) :
    a.aligned t (a.bits u) = a.val (a.step u) t := by
  rw [aligned, a.abs4_bits, phi, a.combine_bits ht hu]
  unfold val; split <;> norm_num [restore]

/-! ### Analytic estimates, via restriction to valid tracks -/

abbrev V := Fin 3 → a.tracks → ℂ

def crop : Vec →ₗ[ℝ] a.V where
  toFun z i t := z i t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def inflate (z : a.V) : Vec := fun i t => if h : t ∈ a.tracks then z i ⟨t,h⟩ else 0

lemma combine_congr {z w : Vec} (h : a.crop z = a.crop w) (t) :
    a.combine t z = a.combine t w := by
  have : ∀ u, a.form u z = a.form u w := fun _ =>
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s hs =>
      congrArg (_ * ·) (congrFun (congrFun h i) ⟨s,hs⟩)
  simp only [combine, select, this]

lemma crop_inflate (z : a.V) : a.crop (a.inflate z) = z :=
  funext fun _ => funext fun t => dite_eq_left t.2

lemma phi_inflate_crop (t z) : a.phi t (a.inflate (a.crop z)) = a.phi t z :=
  congrArg restore (a.combine_congr (a.crop_inflate _) _)

def mid (t : Track) (v : a.V) : ℂ :=
  a.combine t (fun i j => abs4 (a.inflate v i j))

lemma mid_crop (t z) : a.mid t (a.crop z) = a.combine t (fun i j => abs4 (z i j)) :=
  by
    unfold mid; apply a.combine_congr
    exact funext fun _ => funext fun j => congrArg abs4 (dite_eq_left j.2)

lemma mid_aligned (t z) : restore (a.mid t (a.crop z)) = a.aligned t z :=
  congrArg _ (a.mid_crop t z)

end Aut

lemma abs4_contDiff : ContDiff ℝ ∞ abs4 :=
  ((contDiff_id.mul contDiff_id).mul Complex.conjCLE.contDiff).mul Complex.conjCLE.contDiff

lemma restore_contDiff : ContDiff ℝ ∞ restore :=
  (contDiff_const.mul abs4_contDiff).sub
    (contDiff_const.mul (abs4_contDiff.comp abs4_contDiff))

lemma fderiv_restore_zero {z : ℂ} (h : z = 0 ∨ z = 1) : fderiv ℝ restore z = 0 := by
  have eq : restore = fun z => (4/3) * (z * conj z)^2 - (1/3) * (z * conj z)^8 := by
    funext z
    simp only [restore, abs4, map_mul, starRingEnd_self_apply]
    ring
  have hd : DifferentiableAt ℝ (fun z => z * conj z) z :=
    differentiableAt_id.mul Complex.conjCLE.differentiableAt
  rw [eq, fderiv_fun_sub ((differentiableAt_const _).fun_mul (hd.fun_pow 2))
      ((differentiableAt_const _).fun_mul (hd.fun_pow 8)),
    fderiv_const_mul (hd.fun_pow 2), fderiv_const_mul (hd.fun_pow 8),
    fderiv_fun_pow _ hd, fderiv_fun_pow _ hd, smul_smul, smul_smul]
  rcases h with rfl | rfl <;> norm_num

namespace Aut
variable (a : Aut)

lemma combine_contDiff {v : a.V → Vec}
    (h : ∀ i t, ContDiff ℝ ∞ (fun z => v z i t)) (t) :
    ContDiff ℝ ∞ (fun z => a.combine t (v z)) := by
  have hf (w) : ContDiff ℝ ∞ (fun z => a.form w (v z)) :=
    .sum fun _ _ => .sum fun _ _ => contDiff_const.mul (h _ _)
  let hc w := Complex.conjCLE.contDiff.comp (hf w)
  exact .sum fun _ _ => contDiff_const.mul ((((hf _).mul (hf _)).mul (hc _)).mul (hc _))

lemma inflate_contDiff (i t) : ContDiff ℝ ∞ (fun z => a.inflate z i t) := by
  unfold inflate; split
  · exact (contDiff_apply _ _ _).comp (contDiff_apply _ _ _)
  · exact contDiff_const

lemma mid_contDiff (t) : ContDiff ℝ ∞ (a.mid t) :=
  a.combine_contDiff (fun _ _ => abs4_contDiff.comp (a.inflate_contDiff ..)) _

def full (t : Track) (v : a.V) : ℂ := restore (a.mid t v)

lemma full_contDiff (t) : ContDiff ℝ ∞ (a.full t) :=
  restore_contDiff.comp (a.mid_contDiff _)

def size (z : Vec) : ℝ := ‖a.crop z‖

/-- Differential of `aligned`. Like `aligned`, takes only valid tracks into account. -/
def deriv (t : Track) (z : Vec) : Vec →ₗ[ℝ] ℂ :=
  (fderiv ℝ (a.full t) (a.crop z)).toLinearMap.comp a.crop

lemma deriv_continuous {X : Type*} [TopologicalSpace X] {z v : X → Vec}
    (hz : Continuous (fun x => a.crop (z x))) (hv : Continuous (fun x => a.crop (v x))) (t) :
    Continuous (fun x => a.deriv t (z x) (v x)) :=
  (((a.full_contDiff t).fderiv_right (m := ∞) (by decide)).continuous.comp hz).clm_apply hv

lemma aligned_continuous {X : Type*} [TopologicalSpace X] {z : X → Vec}
    (hz : Continuous (fun x => a.crop (z x))) (t) :
    Continuous (fun x => a.aligned t (z x)) := by
  simp_rw [← a.mid_aligned]
  exact (a.full_contDiff t).continuous.comp hz

lemma deriv_bits {t} (ht : t ∈ a.tracks) {u} (hu : u ∈ a.triangles) (v) :
    a.deriv t (a.bits u) v = 0 := by
  have h : a.mid t (a.crop (a.bits u)) = 0 ∨ a.mid t (a.crop (a.bits u)) = 1 := by
    rw [mid_crop, abs4_bits, a.combine_bits ht hu]
    unfold val; split <;> simp
  change fderiv ℝ (restore ∘ a.mid t) _ _ = 0
  rw [fderiv_comp _ (restore_contDiff.differentiable (by decide) _)
      ((a.mid_contDiff t).differentiable (by decide) _), fderiv_restore_zero h]
  rfl

lemma size_le {z : Vec} {M : ℝ} (h : ∀ i t, t ∈ a.tracks → ‖z i t‖ ≤ M) :
    a.size z ≤ M := by
  have hn := (norm_nonneg _).trans (h 0 _ a.print_mem)
  exact (pi_norm_le_iff_of_nonneg hn).mpr fun i =>
    (pi_norm_le_iff_of_nonneg hn).mpr fun t => h i t t.2

lemma le_size (z i) {t} (ht : t ∈ a.tracks) : ‖z i t‖ ≤ a.size z :=
  (norm_le_pi_norm (a.crop z i) ⟨t,ht⟩).trans (norm_le_pi_norm (a.crop z) i)

lemma size_nonneg (z) : 0 ≤ a.size z := norm_nonneg _

lemma size_bits (u) : a.size (a.bits u) ≤ 1 := by
  apply size_le; intro i t _
  unfold bits val; split <;> simp

structure Bounds (M C : ℝ) : Prop where
  pos : 0 < C
  norm {t} : t ∈ a.tracks → ∀ {z}, a.size z ≤ M → ‖a.aligned t z‖ ≤ C
  lin {t} : t ∈ a.tracks → ∀ {z}, a.size z ≤ M → ∀ v, ‖a.deriv t z v‖ ≤ C * a.size v
  lip {t} : t ∈ a.tracks → ∀ {z}, a.size z ≤ M → ∀ {w}, a.size w ≤ M →
    ‖a.aligned t z - a.aligned t w‖ ≤ C * a.size (z - w)
  lin_lip {t} : t ∈ a.tracks → ∀ {z}, a.size z ≤ M → ∀ {w}, a.size w ≤ M →
    ∀ v, ‖a.deriv t z v - a.deriv t w v‖ ≤ C * a.size (z - w) * a.size v
  taylor {t} : t ∈ a.tracks → ∀ {z}, a.size z ≤ M → ∀ {w}, a.size w ≤ M →
    ‖a.aligned t z - a.aligned t w - a.deriv t w (z-w)‖ ≤ C * a.size (z-w) ^ 2

lemma aligned_crop (t z) : a.aligned t z = a.full t (a.crop z) := (a.mid_aligned ..).symm

open Metric Filter

theorem bounds (M : ℝ) : ∃ C, a.Bounds M C := by
  let B := closedBall (0 : a.V) M
  let F t := fderiv ℝ (a.full t)
  have hb : IsCompact B := isCompact_closedBall _ _
  have smooth (t) : ContDiff ℝ ∞ (F t) := (a.full_contDiff _).fderiv_right (by decide)
  have : ∀ᶠ C : ℝ in atTop, ∀ t ∈ a.tracks, ∀ x ∈ B,
      ‖a.full t x‖ ≤ C ∧ ‖F t x‖ ≤ C ∧ ‖fderiv ℝ (F t) x‖ ≤ C := by
    refine a.tracks.finite_toSet.eventually_all.mpr fun t _ => ?_
    obtain ⟨p,hp⟩ := hb.exists_bound_of_continuousOn (a.full_contDiff t).continuous.continuousOn
    obtain ⟨q,hq⟩ := hb.exists_bound_of_continuousOn (smooth t).continuous.continuousOn
    obtain ⟨r,hr⟩ := hb.exists_bound_of_continuousOn
      ((smooth t).fderiv_right (m := ∞) (by decide)).continuous.continuousOn
    filter_upwards [eventually_ge_atTop p, eventually_ge_atTop q, eventually_ge_atTop r]
      with C hp' hq' hr' x hx using
      ⟨(hp x hx).trans hp', (hq x hx).trans hq', (hr x hx).trans hr'⟩
  obtain ⟨C, hc, hpos⟩ := (this.and (eventually_gt_atTop 0)).exists
  have cv := convex_closedBall (0 : a.V) M
  have mem {z} (hz : a.size z ≤ M) : a.crop z ∈ B := mem_closedBall_zero_iff.mpr hz
  have hl {t} (ht : t ∈ a.tracks) {x} (hx : x ∈ B) {y} (hy : y ∈ B) :
      ‖F t y - F t x‖ ≤ C * ‖y - x‖ :=
    cv.norm_image_sub_le_of_norm_fderiv_le
      (fun _ _ => (smooth t).differentiable (by decide) _)
      (fun x hx => (hc t ht x hx).2.2) hx hy
  refine ⟨C, hpos, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht z hz
    rw [aligned_crop]; exact (hc t ht _ (mem hz)).1
  · intro t ht z hz v
    exact (F t _).le_of_opNorm_le (hc t ht _ (mem hz)).2.1 (a.crop v)
  · intro t ht z hz w hw
    rw [aligned_crop, aligned_crop, size, map_sub]
    exact cv.norm_image_sub_le_of_norm_fderiv_le
      (fun _ _ => (a.full_contDiff t).differentiable (by decide) _)
      (fun x hx => (hc t ht x hx).2.1) (mem hw) (mem hz)
  · intro t ht z hz w hw v
    rw [size, map_sub]
    exact (F t _ - F t _).le_of_opNorm_le (hl ht (mem hw) (mem hz)) (a.crop v)
  · intro t ht z hz w hw
    rw [aligned_crop, aligned_crop]
    change ‖_ - F t _ (a.crop _)‖ ≤ _
    rw [size, map_sub, sq, ← mul_assoc]
    let r := ‖a.crop z - a.crop w‖
    exact (cv.inter (convex_closedBall (a.crop w) r)).norm_image_sub_le_of_norm_fderiv_le'
      (fun _ _ => (a.full_contDiff t).differentiable (by decide) _)
      (fun x hx => (hl ht (mem hw) hx.1).trans
        (mul_le_mul_of_nonneg_left ((dist_eq_norm ..).symm.le.trans (mem_closedBall.mp hx.2)) hpos.le))
      ⟨mem hw, mem_closedBall_self (norm_nonneg _)⟩
      ⟨mem hz, mem_closedBall.mpr (dist_eq_norm ..).le⟩

end Aut

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code
