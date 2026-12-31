module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code.Reference
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code.Stamps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Weights and margins on leading spectra

Geometry for Vj–Vk. Toward the scalar reference existence proof. There are two controls:

* `Margin`, away from tile boundaries, used to keep control of
  the linearization of the self update. Control there is through
  the interior signal and a dichotomy distinguishing good probes
  and tiny-weight probes.
* `shade`, weight used for higher accuracy, to give the needed
  errors for decoding, support truncation and endcap.

All the induction will take place with an **internal** invariant;
for its preservation we work in late-year windows.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code.Reference

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped FilterAll RealArith Ultra.Grow Ultra.UPar

open Ultra Ultra.Budget Param Cal CPU CPU.Spec Stamps
open scoped ComplexConjugate

/-- Margin in physical units. -/
def Margin [UIdx] (y : ℕ) (p q : ℝ) : Prop :=
  ∀ j, p ≤ |q - grid.point y j|

def tint (x : ℝ) := min (max 0 x) 1

def dusk [Device] [UIdx] (y : ℕ) (t : ℤ) : ℝ :=
  tint (if cal.stop = none then ((t:ℝ) - cal.offTick y (grid.count y)) / grid.count y else 0)

def shade [Device] [UIdx] (y : ℕ) (t : ℤ) (q : ℝ) : ℝ :=
  stampAt y 1 q + tint (|grid.wide y q| - 1) + dusk y t

/-- Reference values in the invariant (desired bits). -/
abbrev target [Press] [UIdx] (F : Frames) (y : ℕ) (t : ℤ) (k : Track) : Spec1 :=
  tileValue y (bits y F t k)

/-! ## Parameters in the invariant -/

abbrev B := level 1303
abbrev T [Device] [UIdx] (y : ℕ) := cal.h y ^ ι
abbrev d [UIdx] : ℝ := (giant 1304 : ℝ)⁻¹
abbrev θ [UIdx] : ℝ := (giant 1301 : ℝ)⁻¹

abbrev Weak [UIdx] (y : ℕ) := Margin y (1 / 20 * grid.spacing y)

abbrev Strong [UIdx] (y : ℕ) := Margin y (θ * grid.spacing y)

/-- The invariant, closed under clipped self updates and landings. -/
structure Safe [Press] [Device] [UIdx] (F : Frames) (y : ℕ) (t : ℤ) (x : States)
    : Prop extends Output Press.aut (2 * grid.radius y) x (giant 1303) where
  landing : cal.Lands t → ∀ k, boot k = none → x k = 0
  improved : ¬ cal.Lands t → ∀ k q, ‖x k q‖ ≤ giant 1302
  weak {k} : k ∈ Press.aut.tracks → ∀ q, Weak y q →
    ‖x k q - target F y t k q‖ ≤ d ^ 2
  strong : ¬ cal.Lands t → ∀ k, k ∈ Press.aut.tracks → ∀ q, Strong y q →
    ‖x k q - target F y t k q‖ ≤ d ^ 3
  error {k} : k ∈ Press.aut.tracks → ∀ q,
    shade y t q * ‖x k q - target F y t k q‖ ≤ T y

lemma d_pos [UIdx] : 0 < d := inv_pos.mpr (Nat.cast_pos.mpr (giant_pos _))

lemma θ_pos [UIdx] : 0 < θ := inv_pos.mpr (Nat.cast_pos.mpr (giant_pos _))

lemma T_pos [Device] [UIdx] (y) : 0 < T y := Real.rpow_pos_of_pos (cal.h_pos y) _

/-! ## The shade -/

lemma tint_nonneg (x) : 0 ≤ tint x := le_min (le_max_left ..) zero_le_one

lemma tint_unit (x) : tint x ≤ 1 := min_le_right ..

lemma tint_max {x} (hx : 1 ≤ x) : tint x = 1 := min_eq_right (hx.trans (le_max_right ..))

lemma tint_zero {x} (hx : x ≤ 0) : tint x = 0 := by
  rw [tint, max_eq_left hx, min_eq_left zero_le_one]

lemma tint_lip (x y) : |tint x - tint y| ≤ |x-y| := by
  refine (abs_min_sub_min_le_max ..).trans ?_
  rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]
  refine (abs_max_sub_max_le_max ..).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]

lemma tint_small (x) : |tint x| ≤ |x| := by
  simpa only [tint_zero le_rfl, sub_zero] using tint_lip x 0

section
variable [Device] [UIdx]

lemma dusk_zero {y t} (h : cal.stop = none → t ≤ cal.offTick y (grid.count y)) :
    dusk y t = 0 := by
  refine tint_zero ?_
  split
  · next hr =>
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Int.cast_le.mpr (h hr)))
        (Nat.cast_nonneg _)
  · exact le_rfl

lemma dusk_start (y) : dusk y 0 = 0 :=
  dusk_zero fun _ => (cal.sendTick_pos y).le.trans (cal.sendTick_lt_offTick y _).le

lemma dusk_max {y t} (hr : cal.stop = none)
    (h : cal.offTick y (grid.count y) + grid.count y ≤ t) : dusk y t = 1 := by
  refine tint_max ?_
  rw [ite_eq_left hr, le_div_iff₀ (Nat.cast_pos.mpr (grid.count_pos y)), one_mul,
    le_sub_iff_add_le']
  exact_mod_cast h

lemma stamp_le_shade (y t q) : stampAt y 1 q ≤ shade y t q :=
  le_add_of_le_of_nonneg (le_add_of_nonneg_right (tint_nonneg _)) (tint_nonneg _)

lemma shade_nonneg (y t q) : 0 ≤ shade y t q :=
  (stamp_nonneg ..).trans (stamp_le_shade ..)

lemma shade_max (y t q) : |shade y t q| ≤ 3 := by
  rw [abs_of_nonneg (shade_nonneg ..)]
  exact (add_le_add (add_le_add ((le_abs_self _).trans (abs_stamp_le ..)) (tint_unit _))
    (tint_unit _)).trans (by norm_num)

lemma dusk_le_shade (y t q) : dusk y t ≤ shade y t q :=
  le_add_of_nonneg_left (add_nonneg (stamp_nonneg ..) (tint_nonneg _))

lemma shade_ext {y q} (h : 2 * grid.radius y ≤ |q - 1|) (t) :
    1 ≤ shade y t q := by
  have e : tint (|grid.wide y q| - 1) = 1 := tint_max (by
    rw [Grid.wide, abs_div, abs_of_pos (grid.radius_pos _),
      le_sub_iff_add_le, le_div_iff₀ (grid.radius_pos _), one_add_one_eq_two]
    exact h)
  rw [shade, e]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (stamp_nonneg ..)) (tint_nonneg _)

variable [Press] {F : Frames} {y : ℕ} {t : ℤ} {k : Track} {q : ℝ}

omit [Device] in
lemma target_nonzero (hk : k ∈ Press.aut.tracks)
    (hn : target F y t k q ≠ 0) : F.state y t (grid.index y q) ≠ 0 := by
  change Press.aut.val _ _ ≠ 0 at hn
  contrapose! hn
  rw [hn]
  exact Press.aut.val_zero hk

lemma Valid.band (h : Valid F y) (hk : k ∈ Press.aut.tracks)
    (hn : target F y t k q ≠ 0) :
    |q - 1| ≤ grid.radius y := by
  obtain ⟨_, _, _, _, h⟩ := h
  obtain ⟨l, r⟩ := h.band (target_nonzero hk hn)
  rw [Grid.le_index_iff, Grid.point_zero] at l
  rw [Grid.index_lt_iff, Grid.point_count] at r
  exact abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr r.le, sub_le_comm.mp l⟩

lemma Valid.time (h : Valid F y) (hk : k ∈ Press.aut.tracks)
    (hn : target F y t k q ≠ 0) (hr : cal.stop = none) :
    t < cal.offTick y (grid.count y) := by
  obtain ⟨_, _, _, _, h⟩ := h
  exact lt_of_not_ge fun e => target_nonzero hk hn (h.off hr e _)

lemma Valid.color (h : Valid F y) (hk : k ∈ Press.aut.tracks) (t q) :
    shade y t q * target F y t k q = stamped y 1 (bits y F t k) q := by
  change _ = _ * target F y t k q
  by_cases hn : target F y t k q = 0
  · rw [hn, mul_zero, mul_zero]
  rw [shade, dusk_zero (fun hr => (h.time hk hn hr).le), tint_zero, add_zero, add_zero]
  rw [Grid.wide, abs_div, abs_of_pos (grid.radius_pos _),
    sub_nonpos, div_le_one (grid.radius_pos _)]
  exact h.band hk hn

lemma Valid.none (h : Valid F y) (hr : cal.stop = none) (hk : k ∈ Press.aut.tracks)
    (hb : boot k = none) (q) : target F y 0 k q = 0 := by
  obtain ⟨_, _, _, _, h⟩ := h
  change Press.aut.val _ _ = 0
  rcases h.boot hr (grid.index y q) with e | e
  · rw [e, Press.aut.val_zero hk]
  obtain ⟨h₁, h₂, h₃⟩ := Press.aut.obs_zero (.inr e)
  cases k with
  | state i =>
    have ne : F.state y 0 (grid.index y q) ≠ i := by
      rintro rfl
      simp [boot, e] at hb
    simp [Aut.val, Aut.bit, ne]
  | print => simp [Aut.val, Aut.bit, h₁]
  | guard => simp [Aut.val, Aut.bit, h₂]
  | tx => simp [Aut.val, Aut.bit, h₃, Ne.symm (Press.aut.boot_ne (Press.aut.tx_mem_tracks.mp hk))]

lemma Valid.exists_safe (h : Valid F y) (t) : ∃ f, Safe F y t f := by
  let f : States := fun k => if k ∈ Press.aut.tracks then target F y t k else 0
  have bd k q n : ‖f k q‖ ≤ giant n := by
    dsimp only [f]
    split
    · exact (tile_unit ..).trans (Nat.one_le_cast.mpr (giant_pos _))
    · exact norm_zero.trans_le (Nat.cast_nonneg _)
  refine ⟨f, {
    meas := ?_
    bound := fun k q => bd k q _
    out := fun hk => ite_eq_right hk
    supp := ?_
    landing := ?_
    improved := fun _ k q => bd k q _
    weak := ?_
    strong := ?_
    error := ?_
  }⟩
  · intro k; dsimp only [f]; split
    · exact (tile_mb ..).meas
    · exact measurable_const
  · intro k q; dsimp only [f]; split
    · next hk =>
        exact fun e => (h.band hk e).trans (le_mul_of_one_le_left (grid.radius_pos _).le one_le_two)
    · exact fun e => (e rfl).elim
  · rintro ⟨hr, rfl⟩ k hb; dsimp only [f]; split
    · exact funext (h.none hr ‹_› hb)
    · rfl
  · intro k hk q _
    simpa only [f, hk, ite_true, sub_self, norm_zero] using pow_nonneg d_pos.le 2
  · intro _ k hk q _
    simpa only [f, hk, ite_true, sub_self, norm_zero] using pow_nonneg d_pos.le 3
  · intro k hk q
    simpa [f, hk] using (T_pos y).le

end

/-! ## Margin calculus -/

section
variable [UIdx] {y : ℕ} {q x a b : ℝ}

lemma Margin.weaken (h : Margin y a q) (hba : b ≤ a) : Margin y b q :=
  fun j => hba.trans (h j)

lemma Margin.index (h : Margin y a q) (hx : |q - x| < a) :
    grid.index y x = grid.index y q := by
  refine eq_of_forall_le_iff fun j => ?_
  rw [Grid.le_index_iff, Grid.le_index_iff]
  rcases le_abs.mp (h j) with hj|hj <;>
    constructor <;> intro e <;> rarith [e, hj, abs_lt.mp hx]

lemma Margin.near (h : Margin y a q) (hx : b + |q - x| ≤ a) : Margin y b x :=
  fun j => by rarith [abs_sub_le q x (grid.point y j), h j, hx]

lemma Margin.shift (h : Margin y a q) (i : ℤ) :
    Margin y a (q + i * grid.width y) := by
  intro j
  obtain ⟨k, rfl⟩ : ∃ k, j = k + i := ⟨j-i, (sub_add_cancel ..).symm⟩
  rw [Grid.point_add, add_sub_add_right_eq_sub]
  exact h _

lemma Margin.old (h : Margin (y+1) a q) (hy : 0 < y) : Margin y a q := by
  intro j
  obtain ⟨k, rfl⟩ : ∃ k, j = (grid.offset y : ℤ) + k := ⟨_, (add_sub_cancel ..).symm⟩
  rw [grid.point_offset_add hy]
  exact h _

end

/-! ## Probe weights -/

open Real (sin pi)

def sgn (r : Bool) : ℝ := if r then 1 else -1

def jump [UIdx] (y : ℕ) (r : Bool) (q : ℝ) :=
  q + probeOffset r * grid.spacing y

/-- Good probe geometry. -/
structure Clear [UIdx] (y : ℕ) (r : Bool) (q : ℝ) : Prop where
  margin : Margin y (1/12 * grid.spacing y) (jump y r q)
  index : Strong y q → grid.index y (jump y r q) = grid.index y q

lemma sin_bound {c x : ℝ} (hc : c ≤ 1/16) (hp : 0 < c) (h : c/2 ≤ x) (u : x ≤ 3/8) :
    c ≤ sin (2*pi*x) := by
  by_cases e : x ≤ 1/4
  · rw [show 2*pi*x = pi/2*(4*x) by rarith]
    exact (show c ≤ 4*x by rarith [h, hp]).trans
      (Real.le_sin_mul (by rarith [h, hp]) (by rarith [e]))
  · rw [← Real.sin_pi_sub, show pi - 2*pi*x = pi/2*(2-4*x) by rarith]
    exact (show c ≤ 2-4*x by rarith [u, hc]).trans
      (Real.le_sin_mul (by rarith [u]) (by rarith [e]))

section
variable [UIdx] {y : ℕ}

lemma weight_ok (y r q) : weight y r q ∈ Set.Icc (0:ℝ) 1 :=
  probeWeight_mem ..

/-- Harmonic phase zero at every tile boundary. -/
lemma boundary (y j) : ∃ n : ℤ, grid.point y j - 1 = n * grid.spacing y := by
  refine ⟨(j-grid.half y)*2^((grid.pitch-grid.tile)*y), ?_⟩
  rw [Grid.point, grid.radius_eq, grid.width_eq]
  push_cast; rarith

lemma weight_eq (y r z j) :
    weight y r z = sigmoid probeOrder
      ((1 - sin (2*pi*(sgn r * (grid.point y j - z) / grid.spacing y)))/2) := by
  obtain ⟨n, hn⟩ := boundary y j
  have e : (z-1)/grid.spacing y = -(grid.point y j-z)/grid.spacing y + n := by
    rw [div_eq_iff (grid.spacing_pos y).ne', add_mul, div_mul_cancel₀ _ (grid.spacing_pos y).ne']
    rarith [hn]
  rw [weight, e, probeWeight, mul_add, mul_comm (2*pi) (n:ℝ), Real.sin_add_int_mul_two_pi]
  cases r
  · dsimp [sgn]
    rw [neg_one_mul, ← sigmoid_flip]
    congr 1
    rarith
  · dsimp [sgn]
    rw [one_mul, neg_div, mul_neg, Real.sin_neg]
    rfl

variable {q z : ℝ} {r : Bool}

lemma clear_of_blocked (tiny : θ ≤ 1/16)
    (blocked : ∀ j, ¬(θ * grid.spacing y ≤ sgn r * (grid.point y j - q)
      ∧ sgn r * (grid.point y j - q) ≤ 1/3 * grid.spacing y)) :
    Clear y r q := by
  have hp := grid.spacing_pos y
  have hl := mul_le_mul_of_nonneg_right tiny hp.le
  constructor
  · intro j
    by_contra e
    have h := abs_lt.mp (lt_of_not_ge e)
    apply blocked j
    cases r <;> dsimp [sgn, jump, probeOffset] at h ⊢ <;>
      constructor <;> rarith [hp, hl, h]
  · intro hm
    refine eq_of_forall_le_iff fun j => ?_
    rw [Grid.le_index_iff, Grid.le_index_iff]
    have hz := mul_pos θ_pos hp
    constructor <;> intro he <;> by_contra hn <;> apply blocked j <;>
      cases r <;> dsimp [jump, probeOffset, sgn] at he hn ⊢ <;>
      rcases le_abs.mp (hm j) with h|h <;>
      constructor <;> rarith [hz, hp, he, hn, h]

lemma clear_or_weight (tiny : θ ≤ 1/16)
    (hz : |q-z| ≤ θ * grid.spacing y / 2) (r) :
    Clear y r q ∨ weight y r z ≤ (1-θ/2) ^ probeOrder := by
  refine or_iff_not_imp_right.mpr fun h => clear_of_blocked tiny fun j hj => h ?_
  rw [weight_eq _ _ _ j]
  let x := 2*pi*(sgn r * (grid.point y j-z) / grid.spacing y)
  have hp := grid.spacing_pos y
  have e : θ ≤ sin x := by
    apply sin_bound tiny θ_pos
    · rw [le_div_iff₀ hp]
      cases r <;> dsimp [sgn] at hj ⊢ <;> rarith [hj, abs_le.mp hz]
    · rw [div_le_iff₀ hp]
      cases r <;> dsimp [sgn] at hj ⊢ <;> rarith [tiny * hp, hp, hj, abs_le.mp hz]
  have ht := θ_pos
  refine (sigmoid_bound probeOrder (show 0 ≤ (1-sin x)/2 by rarith [Real.sin_le_one x])
    (show _ ≤ (1-θ)/2 by rarith [e]) (by rarith [ht])).trans ?_
  rw [show 1/2 + (1-θ)/2 = 1-θ/2 by rarith]
  exact mul_le_of_le_one_left (pow_nonneg (by rarith [tiny]) _) (by rarith [e, ht])

end

/-! ## Small parameters -/

lemma spend {k l : ℕ} (h : k < l) {x y : Hy ℝ} (hx : x ≲[level k] y) (hy : Ev (0 ≤ y)) :
    Ev (x ≤ giant l * y) := by
  obtain ⟨C, hC, -, bd⟩ := bound_level_iff.mp hx
  exact filter_all _ => by
    refine (le_abs_self _).trans ((¡bd).trans ?_)
    rw [abs_of_nonneg ¡hy]
    exact mul_le_mul_of_nonneg_right (¡(hC.lt_giant_real h)).le ¡hy

lemma allow {k l : ℕ} (h : k < l) {x : Hy ℝ} (hx : x ≲[level k] 1) :
    Ev (x ≤ giant l) := by simpa only [mul_one] using spend h hx (.of_forall zero_le_one)

lemma save {x y : Hy ℝ} (hx : x ≲[B] d * y) (hy : Ev (0 ≤ y)) :
    Ev (x ≤ y) := by
  have s := spend (by decide : 1303 < 1304) hx (hy.mono (mul_nonneg d_pos.le))
  exact s.mono fun e => e.trans_eq (mul_inv_cancel_left₀ (Nat.cast_pos.mpr (giant_pos _)).ne' _)

lemma tinyD : d ≺[B] 1 := by
  have h : Huge 1303 ↑(giant 1304) := fun _ hx => hx.lt_giant_real (by decide)
  unfold d
  ugrow [h.one_strict, level_le_subpow 1303 (giant 1304)]

lemma lowB : level 1300 ≤ B := level_mono (by decide)

lemma θ_small : Ev (θ ≤ 1/20) := by unfold θ; upar

lemma d_std : Std YY d := by unfold d; upar

lemma θ_std : Std YY θ := by unfold θ; upar

lemma tiny_weight : Ev ((1-θ/2) ^ probeOrder ≤ d ^ 4) := by
  have hs : Std 1304 (fun n : ℕ => ∀ m ≥ n, (1-θ/2) ^ m ≤ d ^ 4) :=
    (show Std 1304 θ by unfold θ; upar).map₂
      (show Std 1304 d by unfold d; upar)
      (fun θ d n => ∀ m ≥ n, (1-θ/2) ^ m ≤ d ^ 4)
  obtain ⟨n, hn, e⟩ := hs.ev_exists.mp (filter_all _ => by
    rw [← Filter.eventually_atTop]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by rarith [¡θ_small])
      (by rarith [θ_pos])).eventually
      (ge_mem_nhds (pow_pos d_pos 4)))
  exact filter_all _ => (¡e) _ (¡(hn.lt_giant (show 1304 < 1305 by decide))).le

lemma dichotomy {y : Hy ℕ} {q z : Hy ℝ} (hz : Ev (|q-z| ≤ θ * grid.spacing y / 2))
    (r : Hy Bool) : Ev (Clear y r q) ∨ weight y r z ≲[B] d ^ 4 := by
  have h := filter_all _ => clear_or_weight ((¡θ_small).trans (by norm_num)) ¡hz r
  rcases ev_or.mp h with g|g
  · exact .inl g
  exact .inr (.of_le (.of_forall (weight_ok ..).1) (filter_all _ => (¡g).trans ¡tiny_weight))

/-! ## Physical dimensions

Through `sub` (YY subpower) the scale `T y` has order hh^ι.
Two ι's of decay give smallness against T through much
stricter budget B too. -/

section
variable [Scale]

lemma tiny_pow (h : Scale.Ok) {x : Hy ℝ} (hx : x ≲[sub] hh ^ (2*ι)) (n : ℕ) :
    x ≲[B] d ^ n := by
  refine .of_abs_le ?_
  have r : hh ^ (0 : ℝ) ≲[sub] d^n := by
    have h₁ := std_bd (d_std.map (fun i => (i^n)⁻¹))
    have h₂ : Ev (0 < d^n) := .of_forall (pow_pos d_pos _)
    simp only [Real.rpow_zero]
    ugrow [h₁, h₂]
  have e := lt_cost h hx.abs r (by upar) (.const _) (by upar)
    (.of_forall (pow_pos d_pos _))
  exact e.mono fun e => e.le.trans (le_abs_self _)

lemma tiny_T [Device] {y : Hy ℕ} (hy : AliveYear y) {x : Hy ℝ}
    (hx : x ≲[sub] hh ^ (2*ι)) :
    x ≲[B] d * T y := by
  refine .of_abs_le ?_
  have b : hh ^ ι ≲[sub] T y := ((hy.same_rpow (by upar)).2.mono level_le_sub)
  have r : hh ^ ι ≲[sub] d * T y := by
    ugrow [b, std_bd (d_std.map Inv.inv), show Ev (0 < d) from .of_forall d_pos]
  have e := lt_cost hy.ok hx.abs r (by upar) (by upar) (by upar)
    (.of_forall (mul_pos d_pos (T_pos _)))
  exact e.mono fun e => e.le.trans (le_abs_self _)

end

abbrev Close [Scale] (q z : Hy ℝ) : Prop :=
  q-z ≲[sub] hh ^ (1-σPitch + 4*ι)

section
variable [Scale] {q z x : Hy ℝ}

lemma Close.symm (h : Close q z) : Close z q := by
  unfold Close at *
  simpa only [neg_sub] using h.neg

lemma Close.trans (h : Close q z) (g : Close z x) : Close q x := by
  unfold Close at *
  simpa only [sub_add_sub_cancel] using h.add g

lemma range_r {K : Hy Kernels} (h : Scale.Ok) (k : KernelOK K)
    (h' : Ev (K.r (q-z) ≠ 0)) : Close q z :=
  ale (.of_forall le_rfl) ((ksize k.r h').trans (h.rpow_le (by upar)))

lemma range_lift {K : Hy Kernels} (h : Scale.Ok) (k : KernelOK K)
    (h' : Ev (K.lift (q-z) ≠ 0)) : Close q z :=
  ale (.of_forall le_rfl) ((ksize k.lift h').trans (h.rpow_le (by upar)))

lemma Close.pitch (h : Close q z) (ok : Scale.Ok) :
    q-z ≲[sub] hh ^ (1-σPitch) :=
  Budget.Bound.trans h (ok.rpow_le (by upar))

variable [Device] {y : Hy ℕ} (hy : AliveYear y)

include hy

lemma pitch : grid.spacing y ≐[sub] hh ^ (1-σPitch) :=
  year_cost hy (by upar) (grid_spacing.all y)

omit hy [Device] in
lemma lt_frac (h : Scale.Ok) {x y a b : Hy ℝ}
    (hx : x ≲[sub] hh ^ a) (hy : hh ^ b ≲[sub] y) (ha : Std YY a) (hb : Std YY b)
    (he : Ev (b < a)) (hy0 : Ev (0 < y)) (c : ℝ) (hc : 0 < c) : Ev (|x| < c * y) :=
  lt_cost h hx.abs (by ugrow [hy, hc]) ha hb he (hy0.mono (mul_pos hc))

lemma Close.lt (h : Close q z) : Ev (|q-z| < θ * grid.spacing y / 2) := by
  have ht : Ev (0 < θ) := .of_forall θ_pos
  exact lt_cost hy.ok (Budget.Bound.abs h)
    (show hh ^ (1-σPitch) ≲[sub] θ * grid.spacing y / 2 by
      ugrow [(Reference.pitch hy).2, std_bd (θ_std.map Inv.inv), ht])
    (by upar) (by upar) (by upar)
    (.of_forall (half_pos (mul_pos θ_pos (grid.spacing_pos _))))

lemma jump_pitch (r : Hy Bool) (q : Hy ℝ) :
    q - jump y r q ≲[sub] hh ^ (1-σPitch) := by
  simp only [jump, sub_add_cancel_left]
  have w : probeOffset r ≲[sub] 1 :=
    ale (.of_forall (abs_probeOffset _).le) (.const _)
  exact (w.mul_left (pitch hy).1).neg

end

/-- A neighbor of the intended source point. -/
def cell [UIdx] (y : ℕ) (q : ℝ) (i : Fin 3) : ℝ :=
  q + nbr i * grid.width y

section
variable [Device] [Scale] {y : Hy ℕ} {q z x : Hy ℝ} {r : Hy Bool} {i : Hy (Fin 3)}

omit [Device] in
lemma nbr_bound (i : Hy (Fin 3)) : ↑(nbr i) ≲[sub] 1 :=
  ale (.of_forall (by
    intro
    have h : |nbr i| ≤ 1 := by unfold nbr; rw [abs_le]; omega
    exact_mod_cast h)) .rfl

variable (hy : AliveYear y)
include hy

lemma dilation (r : Hy Bool) (i : Hy (Fin 3)) :
    factor y r i - 1 ≲[sub] hh ^ (1-σT) := by
  have w : probeOffset r ≲[sub] 1 :=
    ale (.of_forall (abs_probeOffset _).le) (.const _)
  simp only [factor, add_assoc, add_sub_cancel_left]
  exact ((nbr_bound i).mul_left (width hy).1).add
    (w.mul_left ((pitch hy).1.trans (hy.ok.rpow_le (by upar))))

lemma source_close (hq : Ev (|q-1| ≤ 3 * grid.radius y))
    (hz : Close q z) (hx : Close (factor y r i * z) x) :
    Close (cell y (jump y r q) i) x := by
  have b : z-1 ≲[sub] hh ^ eR := by
    have u := ale hq ((Budget.Bound.const 3).mul_left (radius hy).1)
    simpa only [sub_add_sub_cancel] using
      ((hz.symm.pitch hy.ok).trans (hy.ok.rpow_le (by upar))).add u
  refine Close.trans ?_ hx
  exact eq_bd (Budget.Bound.sub hz (times hy.ok (dilation hy r i) b (by upar)))
    (.of_forall (by intro; unfold cell jump factor; rarith))

lemma source_out (hq : Ev (3 * grid.radius y < |q-1|))
    (hz : Close q z) (hx : Close (factor y r i * z) x) :
    Ev (2 * grid.radius y < |x-1|) := by
  have hp : Ev (0 < grid.radius y) := .of_forall (grid.radius_pos _)
  have a := lt_frac hy.ok hz (radius hy).2 (by upar) (by upar) (by upar) hp (1/16) (by norm_num)
  have b := lt_frac hy.ok hx (radius hy).2 (by upar) (by upar) (by upar) hp (1/16) (by norm_num)
  have c := lt_frac hy.ok (dilation hy r i) (radius hy).2 (by upar) (by upar) (by upar) hp
    (1/16) (by norm_num)
  exact filter_all _ => by
    have u : grid.radius y ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
    have f : 7/8 ≤ factor y r i := by rarith [abs_lt.mp ¡c, u]
    rcases lt_abs.mp ¡hq with g|g
    · have s : 0 ≤ z-1 := by rarith [g, abs_lt.mp ¡a, ¡hp]
      rarith [g, abs_lt.mp ¡a, abs_lt.mp ¡b, abs_lt.mp ¡c, f * s, ¡hp, le_abs_self (x-1)]
    · have s : z-1 ≤ 0 := by rarith [g, abs_lt.mp ¡a, ¡hp]
      rarith [g, abs_lt.mp ¡a, abs_lt.mp ¡b, abs_lt.mp ¡c, f * s, ¡hp, neg_le_abs (x-1)]

end

/-! ## Stability of shade and bit measurements -/

section
variable [Scale] [Device] {y : Hy ℕ} {t : Hy ℤ} (hy : AliveYear y)
  {q x : Hy ℝ}

include hy

lemma dusk_step (t : Hy ℤ) : dusk y (t+1) - dusk y t ≲[sub] hh^(2*ι) := by
  have e : 1 / grid.count y ≲[sub] hh^(2*ι) := by
    refine eq_bd (ratio hy.ok (width hy).1
      (show hh ^ eR ≲[sub] 2 * grid.radius y by ugrow [(radius hy).2])
      (by upar)) ?_
    exact .of_forall (by
      intro
      rw [div_eq_div_iff (Nat.cast_pos.mpr (grid.count_pos _)).ne'
        (mul_pos zero_lt_two (grid.radius_pos _)).ne', grid.radius_eq, Grid.count]
      push_cast; rarith)
  refine ale ?_ e.abs
  exact .of_forall ((tint_lip ..).trans (by
    split
    · rw [← sub_div, sub_sub_sub_cancel_right, Int.cast_add, Int.cast_one, add_sub_cancel_left]
    · rw [sub_self, abs_zero]; exact abs_nonneg _))

lemma wide_small (hx : q - x ≲[sub] hh ^ (1-σT)) :
    grid.wide y q - grid.wide y x ≲[sub] hh^(2*ι) := by
  simp only [Grid.wide, ← sub_div, sub_sub_sub_cancel_right]
  exact ratio hy.ok hx (radius hy).2 (by upar)

lemma tint_small' (hx : q - x ≲[sub] hh ^ (1-σT)) :
    tint (|grid.wide y q|-1) - tint (|grid.wide y x|-1) ≲[sub] hh^(2*ι) :=
  ale (.of_forall ((tint_lip ..).trans (by
    rw [sub_sub_sub_cancel_right]
    exact abs_abs_sub_abs_le_abs_sub ..))) (wide_small hy hx).abs

lemma pitch_small (hx : q - x ≲[sub] hh ^ (1-σPitch)) :
    |q - x| / grid.width y ≲[sub] hh^(2*ι) :=
  ratio hy.ok hx.abs (width hy).2 (by upar)

lemma shade_flat (t : Hy ℤ) (hx : q - x ≲[sub] hh ^ (1-σPitch)) :
    shade y t q - shade y t x ≲[sub] hh^(2*ι) := by
  simp only [shade, add_sub_add_right_eq_sub, add_sub_add_comm]
  exact (stamp_small (.const _) (pitch_small hy hx)).add
    (tint_small' hy (hx.trans (hy.ok.rpow_le (by upar))))

lemma shade_neighbor (t : Hy ℤ) (q : Hy ℝ) (i : Hy (Fin 3)) :
    shade y (t+1) q - shade y t (cell y q i) ≲[sub] hh^(2*ι) := by
  have hx : q - cell y q i ≲[sub] hh ^ (1-σT) := by
    simp only [cell, sub_add_cancel_left]
    exact ((nbr_bound i).mul_left (width hy).1).neg
  simp only [shade, add_sub_add_comm]
  refine Budget.Bound.add (.add ?_ (tint_small' hy hx)) (dusk_step hy t)
  refine ale ?_ ((Budget.Bound.const (10 * ((1:ℕ):ℝ))).mul_left (wide_small hy hx).abs)
  exact filter_all _ => by
    have e : grid.fine y (cell y q i) = grid.fine y q + nbr i := by
      rw [Grid.fine, cell, add_sub_right_comm, add_div,
        mul_div_cancel_right₀ _ (grid.width_pos _).ne']
      rfl
    rw [stampAt, stampAt, e, stamp_add_int]
    exact (stampLip ..).trans (by rw [sub_self, abs_zero, add_zero])

lemma shade_source (t : Hy ℤ) (q : Hy ℝ) (r : Hy Bool) (i : Hy (Fin 3)) :
    shade y (t+1) q - shade y t (cell y (jump y r q) i) ≲[sub] hh^(2*ι) := by
  simpa only [sub_add_sub_cancel] using
    (shade_flat hy (t+1) (jump_pitch hy r q)).add (shade_neighbor hy t (jump y r q) i)

end

lemma target_unit [Press] (F : Hy Frames) (y : Hy ℕ) (t : Hy ℤ) (k : Hy Track) (q : Hy ℝ) (b : Budget) :
    ‖target F y t k q‖ ≲[b] 1 :=
  nunit (.of_forall (tile_unit ..))

lemma shade_unit [Device] (y : Hy ℕ) (t : Hy ℤ) (q : Hy ℝ) (b : Budget) :
    shade y t q ≲[b] 1 := ale (.of_forall (shade_max ..)) (.const _)

/-! ## One year, one tick -/

section
variable [Device] [Press] [Scale]

structure Stage (y : Hy ℕ) (F : Hy Frames) (K : Hy Kernels) (t : Hy ℤ)
    (f : Hy States) : Prop where
  year : AliveYear y
  valid : Ev (Valid F y)
  kernel : KernelOK K
  safe : Ev (Safe F y t f)

variable {y : Hy ℕ} {t : Hy ℤ} {F : Hy Frames} {K : Hy Kernels} {f : Hy States}
  (s : Stage y F K t f)
include s

lemma Stage.size (k : Hy Track) (q : Hy ℝ) : ‖f k q‖ ≲[B] 1 :=
  nle (filter_all _ => (¡(s.safe)).bound k q)
    ((std_giant (k := 1303) (by decide)).map (↑)).level_bound

variable {k : Hy Track}

lemma Stage.color {v : Hy ℤ} {q x : Hy ℝ} (hk : Ev (k ∈ Press.aut.tracks))
    (hx : q - x ≲[sub] hh ^ (1-σPitch)) :
    ‖shade y v q * target F y v k q - shade y v x * target F y v k x‖ ≲[B] d * T y :=
  tiny_T s.year
    (eq_bd (stamped_small (.const 1) (.of_forall Nat.one_pos)
      (bits y F v k) (pitch_small s.year hx)) (filter_all _ => by
        rw [(¡(s.valid)).color ¡hk, (¡(s.valid)).color ¡hk]))

lemma Stage.target_discrepancy {v : Hy ℤ} {q x : Hy ℝ} (hk : Ev (k ∈ Press.aut.tracks))
    (hx : q - x ≲[sub] hh ^ (1-σPitch)) :
    shade y v q * ‖target F y v k x - target F y v k q‖ ≲[B] d * T y :=
  wshift (by simp only [sub_self, norm_zero, mul_zero]; ugrow []) (s.color hk hx)
    (tiny_T s.year (shade_flat s.year v hx))
    (target_unit ..)

lemma Stage.source_error {q x : Hy ℝ} {r : Hy Bool} {i : Hy (Fin 3)}
    (hk : Ev (k ∈ Press.aut.tracks))
    (hx : Close (cell y (jump y r q) i) x) :
    shade y (t+1) q * ‖f k x - target F y t k (cell y (jump y r q) i)‖ ≲[B] T y := by
  let b : Hy ℝ := cell y (jump y r q) i
  have h : shade y t x * ‖f k x - target F y t k x‖ ≲[B] T y :=
    .of_le (.of_forall (mul_nonneg (shade_nonneg ..) (norm_nonneg _)))
      (filter_all _ => (¡(s.safe)).error ¡hk x)
  have dT : d * T y ≲[B] T y := tinyD.bound.mul_left .rfl
  have near := hx.pitch s.year.ok
  have e := wshift h ((s.color hk near).trans dT)
    ((tiny_T s.year (shade_flat s.year t near)).trans dT) (s.size _ _)
  have size : ‖f k x - target F y t k b‖ ≲[B] 1 := csub (s.size ..) (target_unit ..)
  have v := (tiny_T s.year (shade_source s.year t q r i)).trans dT
  simpa only [b, sub_mul, sub_add_cancel] using (v.mul_right size).add e

lemma Stage.source_clear {q x : Hy ℝ} {r : Hy Bool} {i : Hy (Fin 3)}
    (hk : Ev (k ∈ Press.aut.tracks))
    (hx : Close (cell y (jump y r q) i) x)
    (g : Ev (Clear y r q)) :
    ‖f k x - target F y t k (cell y (jump y r q) i)‖ ≲[B] d ^ 2 :=
  nle (filter_all _ => by
    have m : Margin y (1/12 * grid.spacing y) (cell y (jump y r q) i) :=
      (¡g).margin.shift _
    have hp := grid.spacing_pos y
    have a : 1/20 * grid.spacing y + |cell y (jump y r q) i - x| ≤ 1/12 * grid.spacing y :=
      by rarith [hp, ¡(hx.lt s.year), (¡θ_small)*hp]
    unfold target tileValue
    rw [← m.index (x := x) (by rarith [a, hp])]
    exact (¡(s.safe)).weak ¡hk x (m.near a)) .rfl

end

/-! ## Landings: geometry -/

lemma Valid.edge [Device] [Press] [UIdx] {y} {F : Frames}
    (hr : cal.stop = Option.none)
    (h : Valid F (y+1)) {k : Track} (hk : k ∈ Press.aut.tracks) {q}
    (hn : target F (y+1) 0 k q ≠ 0) :
    distEdge y q ≤ (cal.base (y+1) : ℝ)^16 * grid.width (y+1)
      ∨ distEdge y q ≤ grid.width y := by
  rw [distEdge, abs_of_nonpos (sub_nonpos.mpr (h.band hk hn))]
  obtain ⟨_, _, _, _, h⟩ := h
  rcases h.edges hr (target_nonzero hk hn) with l|r
  · rw [Grid.index_lt_iff, Grid.point] at l
    push_cast at l
    exact .inl (by rarith [l, neg_le_abs (q-1)])
  · rw [Grid.le_index_iff, sub_eq_add_neg, Grid.point_add, Grid.point_count,
      Int.cast_neg, Int.cast_natCast, neg_mul, grid.d_mul_width_succ] at r
    exact .inr (by rarith [r, le_abs_self (q-1)])

lemma base_16 [Device] [UIdx] (y : ℕ) :
    (cal.base y : ℝ)^16 = cal.h y ^ (-(1/16) : ℝ) := by
  rw [Calendar.h, Real.rpow_neg (inv_nonneg.mpr (cal.H_pos y).le),
    Real.inv_rpow (cal.H_pos y).le, inv_inv, Calendar.H,
    ← Real.rpow_natCast_mul (Nat.cast_nonneg _)]
  norm_num

section
variable [Device] [DeviceOK] [Scale] {y : Hy ℕ} (hy : AliveYear y) {q z : Hy ℝ}
include hy

lemma landing_edge [Press] (hr : Ev (cal.stop = none))
    {F : Hy Frames} (h : Ev (Valid F (y+1)))
    {k : Hy Track} (hk : Ev (k ∈ Press.aut.tracks))
    (hn : Ev (target F (y+1) 0 k q ≠ 0)) :
    Ev (distEdge y q ≤ 1/4 * grid.guardWidth y) := by
  have b := year_cost hy.next (.const _) (.of_forall (base_16 _))
  have w : (cal.base (y+1) : ℝ)^16 * grid.width (y+1) ≲[sub] hh ^ (3/4 : ℝ) :=
    times hy.ok b.1 (width hy.next).1 (by upar)
  have gp : Ev (0 < grid.guardWidth y) := .of_forall (grid.guardWidth_pos _)
  have l := lt_frac hy.ok w (guardWidth hy).2 (by upar) (by upar) (by upar)
    gp (1/4) (by norm_num)
  have r := lt_frac hy.ok (width hy).1 (guardWidth hy).2 (by upar) (by upar) (by upar)
    gp (1/4) (by norm_num)
  exact filter_all _ => by
    rcases (¡h).edge ¡hr ¡hk ¡hn with e|e
    · exact e.trans (le_trans (le_abs_self _) (¡l).le)
    · exact e.trans (le_trans (le_abs_self _) (¡r).le)

lemma landing_radius :
    Ev (3 * grid.guardWidth y ≤ grid.radius (y+1)) :=
  (lt_cost hy.ok ((Budget.Bound.const 3).mul_left (guardWidth hy).1)
    (radius hy.next).2 (by upar) (by upar) (by upar)
    (.of_forall (grid.radius_pos _))).mono le_of_lt

omit [DeviceOK] in
lemma Close.guard (h : Close q z) :
    Ev (|q-z| < 1/4 * grid.guardWidth y) :=
  lt_frac hy.ok h (guardWidth hy).2 (by upar) (by upar) (by upar)
    (.of_forall (grid.guardWidth_pos _)) _ (by norm_num)

omit hy [Device] [DeviceOK] [Scale] in
lemma stamp_fade (t u : ℝ) : |stamp 1 t u| ≤ 10 * |(|t|)-1| := by
  have e : stamp 1 |t| u = stamp 1 t u :=
    (abs_choice t).elim (by intro h; rw [h]) (by intro h; rw [h, stamp_neg])
  have f : stamp 1 1 u = 0 := by simp [stamp]
  simpa only [e, f, sub_zero, sub_self, abs_zero, add_zero, Nat.cast_one, mul_one]
    using stampLip 1 |t| 1 u u

lemma landing_fade (h : Ev (distEdge y q ≤ 3 * grid.guardWidth y)) :
    shade (y+1) 0 q ≲[B] d * T (y+1) := by
  have a : distEdge y q ≲[sub] hh ^ (0.5 : ℝ) :=
    ale (filter_all _ => (abs_abs _).trans_le ¡h)
      ((Budget.Bound.const 3).mul_left (guardWidth hy).1)
  have b : |(|grid.wide (y+1) q|)-1| ≲[sub] hh ^ (2*ι) :=
    eq_bd (ratio hy.ok a (radius hy.next).2 (by upar)) (.of_forall (by
      intro
      rw [Grid.wide, abs_div, abs_of_pos (grid.radius_pos _),
        div_sub_one (grid.radius_pos _).ne', abs_div, abs_of_pos (grid.radius_pos _)]
      rfl))
  simp only [shade, dusk_start, add_zero]
  exact tiny_T hy.next
    ((ale (.of_forall (stamp_fade ..)) ((Budget.Bound.const 10).mul_left b)).add
      (ale (.of_forall (tint_small ..)) b))

end

lemma yearly_margin (y : Hy ℕ) :
    Ev (θ * grid.spacing y ≤ 1/40 * grid.spacing (y+1)) := by
  have h := (std_grid.map (fun g => (2:ℝ) ^ g.pitch / (1/40))).lt_giant_real
    (by decide : 1030 < 1301)
  exact filter_all _ => by
    have e : grid.spacing y = 2^grid.pitch * grid.spacing (y+1) := by
      rw [Grid.spacing, Grid.spacing, mul_add_one, pow_add, mul_inv_rev,
        mul_inv_cancel_left₀ (pow_pos zero_lt_two _).ne']
    rw [e, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((inv_mul_le_iff₀ (Nat.cast_pos.mpr (giant_pos _))).mpr
        ((div_le_iff₀ (by norm_num)).mp (¡h).le)) (grid.spacing_pos _).le

lemma landing_margin [Device] [DeviceOK] [Scale] {y : Hy ℕ} (hy : AliveYear y)
    {q x : Hy ℝ} (h : Ev (Weak (y+1) q)) (hx : Close q x) :
    Ev (Strong y x ∧ grid.index (y+1) x = grid.index (y+1) q) :=
  filter_all _ => by
    have e : 1/40 * grid.spacing (y+1) + |q-x| ≤ 1/20 * grid.spacing (y+1) := by
      rarith [¡(hx.lt hy.next), (¡θ_small) * grid.spacing_pos (y+1)]
    exact ⟨((Margin.near ¡h e).old ¡(hy.pos)).weaken ¡(yearly_margin y),
      Margin.index ¡h (by rarith [e, grid.spacing_pos (y+1)])⟩

lemma spread_vanish {k f : Hy Spec1} {q : Hy ℝ}
    (h : ∀ x : Hy ℝ, Ev (k (q-x) ≠ 0) → Ev (f x = 0)) :
    Ev (spread k f q = 0) := by
  have e : Ev (∀ x, k (q-x) ≠ 0 → f x = 0) :=
    ev_forall.mpr fun x => ev_imp.mpr (h x)
  exact filter_all _ => (spread_congr_at (g := 0) ¡e).trans (congrFun (spread_zero _) _)

lemma mul_near {b : Budget} {x g c : Hy ℂ} {y : Hy ℝ}
    (hc : ‖c‖ ≲[b] 1) (hg : ‖g‖ ≲[b] 1)
    (one : Ev (c ≠ 0) → ‖g-1‖ ≲[b] y)
    (h : ‖x-c‖ ≲[b] y) : ‖x*g-c‖ ≲[b] y := by
  have e : ‖c*(g-1)‖ ≲[b] y := by
    by_cases z : Ev (c = 0)
    · exact nle (filter_all _ => by rw [¡z, zero_mul, norm_zero]) (by ugrow [])
    · exact cmul_left hc (one (ev_not.mpr z))
  simpa only [mul_sub, mul_one, sub_mul, sub_add_sub_cancel] using cadd (cmul_right h hg) e

/-! ## Landing estimate -/

namespace Stage

lemma not_land_send [Device] [UIdx] (y : ℕ) : ¬ cal.Lands (cal.sendTick y) :=
  fun h => (cal.sendTick_pos y).ne' h.2

def stream [UIdx] (y : ℕ) (K : Kernels) (u : Spec1) : Spec1 :=
  fun z =>
    let g := spread K.lift (guardTarget y K) z
    abs4 (spread K.lift u z) * g * conj g * conj g

lemma is_boot [Press] [UIdx] {n} (hn : n ∈ Press.aut.boots) :
    Track.state n ∈ Press.aut.tracks :=
  Press.aut.state_mem.mpr ⟨Press.aut.boot_ne hn, Press.aut.boots_sub hn⟩

lemma tx [Press] [Device] [UIdx] {F y} (hr : cal.stop = none) (h : Valid F y) (n x) :
    target F y (cal.sendTick y) (.tx n) x = target F (y+1) 0 (.state n) x := by
  obtain ⟨_, _, _, _, h⟩ := h
  simp only [target, tileValue, bits, Aut.bit, h.tx hr]
  rfl

variable [Device] [Press] [Scale]
  {y : Hy ℕ} {F : Hy Frames} {K L : Hy Kernels} {f : Hy States}
  (s : Stage y F K (cal.sendTick y) f)
  {n : Hy ℕ} {q z : Hy ℝ}

include s

lemma guard_lift : GuardOK y (spread K.lift (guardTarget y K)) :=
  lift_good s.year s.kernel

lemma stream_mb (n : Hy ℕ) :
    Ev (MB (stream y K (f (.tx n)))) :=
  filter_all _ => by
    have g := (¡(s.guard_lift.rapid)).mb
    have l := ((¡(s.safe)).mb (.tx n)).spread
      (¡(s.kernel.lift.cont)).measurable ¡(s.kernel.lift.int)
    exact ((l.abs4.mul g).mul g.conj).mul g.conj

lemma lift_size (n : Hy ℕ) (z : Hy ℝ) :
    ‖spread K.lift (f (.tx n)) z‖ ≲[level 1302] 1 :=
  s.kernel.lift.bound (level_mono (by decide)) (fun _ _ => nle
    (filter_all _ => (¡(s.safe)).improved (not_land_send _) _ _)
    ((std_giant (by decide)).map (↑)).level_bound)

variable [DeviceOK] (hr : Ev (cal.stop = none)) (hn : Ev (n ∈ Press.aut.boots))

include hr hn

lemma lift_tx (m : Ev (Weak (y+1) q)) (hz : Close q z) :
    ‖spread K.lift (f (.tx n)) z - target F (y+1) 0 (.state n) q‖ ≲[B] d^3 := by
  refine s.kernel.lift.near lowB (s.safe.mono fun h => h.mb _) (fun x hx => ?_)
    ((tiny_pow s.year.ok .rfl 3).mul_right (target_unit ..))
  have e := landing_margin s.year m (hz.trans (range_lift s.year.ok s.kernel hx))
  refine nle ?_ .rfl
  exact filter_all _ => by
    have h := (¡(s.safe)).strong (not_land_send _) _ (Press.aut.tx_mem_tracks.mpr ¡hn) x (¡e).1
    rw [tx ¡hr ¡(s.valid), target, tileValue, (¡e).2] at h
    exact h

variable (h : Ev (Valid F (y+1)))

include h

lemma stream_tx (m : Ev (Weak (y+1) q)) (hz : Close q z) :
    ‖stream y K (f (.tx n)) z - target F (y+1) 0 (.state n) q‖ ≲[B] d^3 := by
  let c : Hy ℂ := target F (y+1) 0 (.state n) q
  let g : Hy ℂ := spread K.lift (guardTarget y K) z
  have one (nz : Ev (c ≠ 0)) : ‖g - 1‖ ≲[B] d^3 := by
    refine tiny_pow s.year.ok (s.guard_lift.one z ?_) 3
    have e := landing_edge s.year hr h (hn.mono is_boot) nz
    change Ev (distEdge y z ≤ _)
    exact filter_all _ => by rarith [dist_le y z q, ¡e, ¡(hz.symm.guard s.year)]
  have one' (nz : Ev (c ≠ 0)) : ‖conj g - 1‖ ≲[B] d^3 := by
    simpa only [map_sub, map_one] using cconj (one nz)
  have bg : ‖g‖ ≲[B] 1 := (s.guard_lift.bound z).mono lowB
  have bc : ‖c‖ ≲[B] 1 := target_unit ..
  refine mul_near bc (cconj bg) one' (mul_near bc (cconj bg) one' (mul_near bc bg one ?_))
  refine eq_bd (diff4 ((s.lift_size n z).mono (level_mono (by decide))) bc
    (s.lift_tx hr hn m hz)) (.of_forall ?_)
  intro
  rw [show abs4 c = c from Press.aut.abs4_val ..]

variable (l : KernelOK L)
include l

lemma landing_weak (m : Ev (Weak (y+1) q)) :
    Ev (‖sendBase y K L (f (.tx n)) q - target F (y+1) 0 (.state n) q‖ ≤ d^2) := by
  refine save ?_ (.of_forall (sq_nonneg _))
  rw [show (fun [i : UIdx] => d*d^2) = fun [i : UIdx] => d^3 from by funext; rarith]
  exact l.r.near lowB (s.stream_mb n)
    (fun z e => s.stream_tx hr hn h m (range_r s.year.ok l e))
    ((tiny_pow s.year.ok .rfl 3).mul_right (target_unit ..))

omit hr hn h [DeviceOK] in
lemma landing_size (n : Hy ℕ) (q : Hy ℝ) :
    ‖sendBase y K L (f (.tx n)) q‖ ≲[level 1302] 1 :=
  l.r.bound (level_mono (by decide)) (fun z _ => by
    have g := (s.guard_lift.bound z).mono (level_mono (by decide : 1300 ≤ 1302))
    exact omul (omul (omul (oabs4 (s.lift_size n z)) g) (cconj g)) (cconj g))

omit hr hn h [DeviceOK] in
lemma landing_vanish (distant : Ev (3 * grid.guardWidth y < distEdge y q)) (n : Hy ℕ) :
    Ev (sendBase y K L (f (.tx n)) q = 0) :=
  spread_vanish (f := stream y K (f (.tx n))) fun z e => filter_all _ => by
    have g : spread K.lift (guardTarget y K) z = 0 := by
      by_contra nz
      have u : distEdge y z ≤ 2 * grid.guardWidth y := (¡(s.guard_lift.supp)) z nz
      rarith [u, ¡distant, ¡((range_r s.year.ok l e).guard s.year), dist_le y q z,
        grid.guardWidth_pos y]
    simp [stream, g]

lemma landing_shade (q : Hy ℝ) :
    Ev (shade (y+1) 0 q * ‖sendBase y K L (f (.tx n)) q -
      target F (y+1) 0 (.state n) q‖ ≤ T (y+1)) := by
  by_cases e : Ev (distEdge y q ≤ 3 * grid.guardWidth y)
  · exact save ((landing_fade s.year e).mul_right
      (csub ((s.landing_size l n q).mono (level_mono (by decide))) (target_unit ..)))
      (.of_forall (T_pos _).le)
  have v := s.landing_vanish l ((ev_not.mpr e).mono lt_of_not_ge) n
  have z : Ev (target F (y+1) 0 (.state n) q = 0) := by
    by_contra g
    have a := landing_edge s.year hr h (hn.mono is_boot) (ev_not.mpr g)
    exact e (filter_all _ => by rarith [¡a, grid.guardWidth_pos y])
  exact filter_all _ => by rw [¡v, ¡z, sub_zero, norm_zero, mul_zero]; exact (T_pos _).le

omit hr s hn h l in
def OnLand [UIdx] (F : Frames) (v : ℕ) (k : Track) (u : Spec1) : Prop :=
  Measurable u ∧ ∀ q,
    ‖u q‖ ≤ giant 1303 ∧ (u q ≠ 0 → |q-1| ≤ 2 * grid.radius v) ∧
    (k ∈ Press.aut.tracks →
      (Weak v q → ‖u q - target F v 0 k q‖ ≤ d^2) ∧
        shade v 0 q * ‖u q - target F v 0 k q‖ ≤ T v)

lemma landing_pass :
    Ev (OnLand F (y+1) (.state n) (sendBase y K L (f (.tx n)))) := by
  unfold OnLand
  refine ev_and.mpr ⟨?_, ev_forall.mpr fun q => ?_⟩
  · exact filter_all _ => ((¡(s.stream_mb n)).spread (¡(l.r.cont)).measurable ¡(l.r.int)).meas
  rw [ev_and, ev_and]
  refine ⟨allow (by decide : 1302 < 1303) (s.landing_size l n q), ?_, ev_imp.mpr fun _ =>
    ev_and.mpr ⟨ev_imp.mpr (s.landing_weak hr hn h l), s.landing_shade hr hn h l q⟩⟩
  refine ev_imp.mpr fun nz => ?_
  have e : Ev (distEdge y q ≤ 3 * grid.guardWidth y) := by
    by_contra far
    exact (ev_not.mp nz) (s.landing_vanish l ((ev_not.mpr far).mono lt_of_not_ge) n)
  exact filter_all _ => by rarith [dist_bound y q, ¡e, ¡(landing_radius s.year)]

omit hn in
lemma landing : Ev (Safe F (y+1) 0 (sendRule y K L f)) := by
  have p : Ev (∀ n, n ∈ Press.aut.boots →
      OnLand F (y+1) (.state n) (sendBase y K L (f (.tx n)))) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hn => s.landing_pass hr hn h l
  exact filter_all _ => by
    have some_boot {k n} (e : boot k = some n) :
        k = .state n ∧ n ∈ Press.aut.boots := by
      cases k <;> simp [boot] at e
      exact ⟨by rw [e.2], e.2 ▸ e.1⟩
    have van (k) (e : boot k = none) : sendRule y K L f k = 0 := by simp [sendRule, e]
    have good (k) : OnLand F (y+1) k (sendRule y K L f k) := by
      cases e : boot k with
      | some n =>
        obtain ⟨rfl, hn⟩ := some_boot e
        rw [sendRule, e]
        exact (¡p) n hn
      | none =>
        rw [van k e]
        refine ⟨measurable_const, fun q => ⟨norm_zero.trans_le (Nat.cast_nonneg _),
          fun g => (g rfl).elim, fun hk => ?_⟩⟩
        rw [(¡h).none ¡hr hk e, sub_zero, Pi.zero_apply, norm_zero, mul_zero]
        exact ⟨fun _ => sq_nonneg _, (T_pos _).le⟩
    have out {k} (hk : k ∉ Press.aut.tracks) : boot k = none := by
      cases e : boot k with
      | none => rfl
      | some n =>
        obtain ⟨rfl, hn⟩ := some_boot e
        exact (hk (is_boot hn)).elim
    exact {
      meas k := (good k).1
      bound k q := ((good k).2 q).1
      out hk := van _ (out hk)
      supp k q := ((good k).2 q).2.1
      landing _ := van
      improved h0 := (h0 ⟨¡hr, rfl⟩).elim
      weak hk q := (((good _).2 q).2.2 hk).1
      strong h0 := (h0 ⟨¡hr, rfl⟩).elim
      error hk q := (((good _).2 q).2.2 hk).2
    }

end Stage

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code.Reference
