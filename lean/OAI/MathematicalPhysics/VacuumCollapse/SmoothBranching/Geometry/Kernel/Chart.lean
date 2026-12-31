module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel.Tame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel.Curvature
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TacticTangent

/-!
# Charts and device formula

We use quadratic normal charts based at a phase. Here we collect
geometric identities, including behavior of the chart under ray
transport. Applying repair in these charts gives our device.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Bichar Ultra Filter
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise
sb_fix_matrix

namespace ChartNotation
scoped notation "X" => V 4
scoped notation "V₃" => V 3
scoped notation "M" => Mat 4 4
scoped notation "I" => Fin 4
scoped notation "Q" => X × V₃
end ChartNotation

open scoped ChartNotation

/-!
# A family of local null frames

`frame` is homogeneous of degree zero in momentum. We have three choices,
one for each nonzero coordinate. We use a partition of unity (`cut`).
Here we also check budget estimates: tameness of the frame, tangent and
Hamiltonian functions.
-/

section Frames
open scoped Ultra.Grow

variable {B : Budget} {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] {z : Hy S}

/-! ## Lengths -/

section

variable {n : ℕ}

lemma rad_size (p : Hy (V n)) : rad p ≐[B] ‖p‖ := by
  ugrow [show Ev (rad p ≤ √n * ‖p‖) from .of_forall (rad_le _),
    show Ev (‖p‖ ≤ rad p) from .of_forall (norm_le_rad _)]

lemma dot_size {p : Hy (V n)} (hp : ‖p‖ ≐[B] 1) : p ⬝ᵥ p ≐[B] 1 := by
  simp only [← rad_sq]
  ugrow [hp, rad_size (B := B) p]

lemma norm_span {F : Type} [NormedAddGroup F] {p : Hy F}
    (hp : ‖p‖ ≐[B] 1) : Ev (p ≠ 0) := by
  have : Ev (‖p‖ ≠ 0) := by ugrow [hp]
  exact this.mono fun e => norm_ne_zero_iff.mp e

lemma Tame.length {p : Hy (S → V n)} (h : Tame B p z) (hp : ‖p z‖ ≐[B] 1) :
    Tame B (fun y => rad (p y)) z :=
  (h.dot h).sqrt ((norm_span hp).mono fun hp => by
    rw [← rad_sq]; exact pow_pos (rad_pos_iff.mpr hp) _) (dot_size hp).2

lemma Tame.unit {p : Hy (S → V n)} (h : Tame B p z) (hp : ‖p z‖ ≐[B] 1) :
    Tame B (fun y => dir (p y)) z :=
  ((h.length hp).inv (hp.2.trans (rad_size _).2)).smul h

end

/-! ## Partition of unity -/

def part (i : Fin 3) (p : V₃) : ℝ :=
  Real.smoothTransition (6 * dir p i ^ 2 - 1)

def cut (i : Fin 3) (p : V₃) : ℝ :=
  part i p / ∑ j, part j p

lemma sum_part {p : V₃} (hp : p ≠ 0) : 1 ≤ ∑ i, part i p := by
  obtain ⟨i, hi⟩ : ∃ i, 1/3 ≤ dir p i ^ 2 := by
    by_contra! h
    have := rad_sq (dir p)
    rw [rad_dir hp, dotProduct, Fin.sum_univ_three] at this
    linarith [h 0, h 1, h 2]
  calc
    1 = part i p := (Real.smoothTransition.one_of_one_le (by linarith)).symm
    _ ≤ _ := Finset.single_le_sum (f := fun j => part j p)
      (fun _ _ => Real.smoothTransition.nonneg _) (Finset.mem_univ i)

lemma sum_cut {p : V₃} (hp : p ≠ 0) : ∑ i, cut i p = 1 := by
  simp only [cut, ← Finset.sum_div]
  exact div_self (zero_lt_one.trans_le (sum_part hp)).ne'

lemma cut_smul {r : ℝ} (hr : 0 < r) (i : Fin 3) (p : V₃) :
    cut i (r • p) = cut i p := by
  simp only [cut, part, dir_smul hr]

lemma cut_tame (i : Fin 3) {p : Hy V₃} (hp : ‖p‖ ≐[B] 1) :
    Tame B (cut i) p := by
  have h (j : Fin 3) : Tame B (part j) p := by
    have f : ContDiff ℝ ∞ (fun y : V₃ => Real.smoothTransition (6 * y j ^ 2 - 1)) :=
      Real.smoothTransition.contDiff.comp (by fun_prop)
    have hu : Ev (‖dir p‖ ≤ 1) :=
      (norm_span hp).mono fun hp => (norm_le_rad _).trans_eq (rad_dir hp)
    exact (Tame.of_bounded f hu).comp ((Tame.id hp.1).unit hp)
  exact (h i).div (Tame.sum _ part (fun j _ => h j))
    (Budget.Bound.of_le (.of_forall (by intro; norm_num)) ((norm_span hp).mono sum_part))

lemma cut_dead {i : Fin 3} {p : Hy V₃} (hp : ‖p‖ ≐[B] 1) (hi : p i ≺[B] 1) :
    Ev (cut i =ᶠ[𝓝 p] 0) := by
  let f (y : V₃) := 6 * dir y i ^ 2
  have hf : Tame B f p :=
    (Tame.fixed _).mul ((((Tame.id hp.1).unit hp).apply i).pow _)
  have hn : Ev (f p < 1) := by
    simp only [f, dir, Pi.smul_apply, smul_eq_mul]
    ugrow [hp,hi,rad_size (B := B) p]
  filter_upwards [hf.cd, hn] with k hf hp
  filter_upwards [hf.continuousAt.eventually (gt_mem_nhds hp)] with y hy
  rw [cut, part, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hy.le), zero_div]
  rfl

/-! ## Gap estimates

For a spatial vector z, we get a lower bound for the product of
g(z,z) with the speed discriminant. Thus both have lower bounds.
This is just spatial Cauchy-Schwarz, with z used also as a covector.
-/

local notation "θ" => Pi.single (0 : I) (1 : ℝ)

lemma spatial_constraint {g : M} {v : X} (hg : Sliced g) (hv : v 0 = 0) :
    (2 * g⁻¹ 0 0 * (v ⬝ᵥ v)) ^ 2 ≤
      4 * (-(g⁻¹ 0 0) * bil g v v) * speedDisc g θ v := by
  suffices discrim (-(g⁻¹ 0 0) * bil g v v)
      (-(2 * g⁻¹ 0 0 * (v ⬝ᵥ v))) (speedDisc g θ v) ≤ 0 by
    simpa only [discrim, neg_sq, sub_nonpos] using this
  refine discrim_le_zero fun r => ?_
  have h := hg.speedMetric.disc_nonneg (v + r • (g *ᵥ v))
  rw [speedDisc, bil_single, bil_add_left, bil_smul_left,
    bil_comm hg.isSymm.inv (g *ᵥ v), bil_lower_right hg.det_ne, single_one_dotProduct, hv,
    mul_zero, add_zero, bil_add_self hg.isSymm.inv, bil_smul_smul, bil_smul_right,
    bil_lower hg.isSymm hg.det_ne, bil_lower_right hg.det_ne] at h
  rw [speedDisc, bil_single]
  exact h.trans_eq (by ring)

lemma Tame.tx {t : Hy (S → ℝ)} {x : Hy (S → V₃)}
    (ht : Tame B t z) (hx : Tame B x z) :
    Tame B (fun y => tx (t y) (x y)) z :=
  (ht.pair hx).map (txCLE 3).toContinuousLinearMap

lemma Tame.sp {x : Hy (S → X)} (hx : Tame B x z) :
    Tame B (fun y => sp (x y)) z :=
  hx.map (spCLM 3)

lemma Tame.bil {g : Hy (S → M)} {v w : Hy (S → X)}
    (hg : Tame B g z) (hv : Tame B v z) (hw : Tame B w z) :
    Tame B (fun y => bil (g y) (v y) (w y)) z :=
  hv.dot (hg.mulVec hw)

structure Sound (B : Budget) (g : Hy M) : Prop where
  sliced : Ev (Sliced g)
  bound : ‖g‖ ≲[B] 1
  det : g.det ≐[B] 1
  time : g⁻¹ 0 0 ≐[B] 1

namespace Sound

section

variable {g : Hy M}

lemma transfer (h : Sound B g) {g' : Hy M}
    (hg : Touch B g' g) (hs : Ev (Sliced g')) : Sound B g' where
  sliced := hs
  bound := hg.bound h.bound
  det := by ugrow [((Tame.id h.bound).det.touch hg).scalar, h.det]
  time := by
    ugrow [((((Tame.id h.bound).minv h.det.2).entry 0 0).touch hg).scalar, h.time]

end

variable {g : Hy (S → M)} {p : Hy (S → V₃)} {w : Hy (S → X)}
  (h : Sound B (g z)) (hg : Tame B g z) (hp : Tame B p z) (hn : ‖p z‖ ≐[B] 1)

include h hg

lemma disc (hw : Tame B w z) :
    Tame B (fun y => speedDisc (g y) θ (w y)) z := by
  have i := hg.minv h.det.2
  unfold speedDisc
  exact (((i.bil hw (.fixed θ)).pow 2).sub
    ((i.bil (.fixed θ) (.fixed θ)).mul (i.bil hw hw)) :)

lemma gap (hw : Tame B w z) (he : Ev (w z 0 = 0)) (hn : ‖w z‖ ≐[B] 1) :
    bil (g z) (w z) (w z) ≐[B] 1 ∧ speedDisc (g z) θ (w z) ≐[B] 1 := by
  have h₁ := (h.disc hg hw).scalar
  have h₂ := (hg.bil hw hw).scalar
  have hc := (h.sliced.and he).mono (fun ⟨a,b⟩ => spatial_constraint a b)
  constructor
  · exact ⟨h₂, by ugrow [hc,h.time,dot_size hn,h₁]⟩
  · exact ⟨h₁, by ugrow [hc,h.time,dot_size hn,h₂]⟩

include hp hn

lemma positive_disc :
    speedDisc (g z) θ (tx 0 (p z)) ≐[B] 1 ∧ Ev (0 < speedDisc (g z) θ (tx 0 (p z))) := by
  have ht : ‖tx 0 (p z)‖ ≐[B] 1 := by
    simpa only [norm_tx, norm_zero, max_eq_right (norm_nonneg _)] using hn
  refine ⟨(h.gap hg ((Tame.fixed 0).tx hp) (.of_forall (by intro; rfl)) ht).2, ?_⟩
  filter_upwards [h.sliced, norm_span hn] with i hg hp using (hg.speedData_tx 0 hp).disc_pos

lemma ham_tame : Tame B (fun y => ham (g y) (p y)) z := by
  have i := hg.minv h.det.2
  have w := (Tame.fixed 0).tx hp
  obtain ⟨hd,hd'⟩ := h.positive_disc hg hp hn
  have s := (h.disc hg w).sqrt hd' hd.2
  simp only [ham, minSpeed_eq, bil_single]
  exact (((i.bil w (.fixed θ)).add s).div (i.entry 0 0) h.time.2 :)

lemma wav_tame : Tame B (fun y => wav (g y) (p y)) z :=
  (h.ham_tame hg hp hn).neg.tx hp

lemma aff_tame : Tame B (fun y => aff (g y) (p y)) z :=
  ((hg.minv h.det.2).mulVec (h.wav_tame hg hp hn)).apply 0

lemma aff_size : aff (g z) (p z) ≐[B] 1 := by
  have he : Ev (aff (g z) (p z) = -√(speedDisc (g z) θ (tx 0 (p z)))) := by
    filter_upwards [h.sliced] with i h
    rw [aff, wav_eq, ← bil_single_left, h.speedMetric.bil_minCov]
  obtain ⟨hd,hd'⟩ := h.positive_disc hg hp hn
  ugrow [hd,hd',he]

omit h hg hp hn in
lemma vel_formula (g : M) (p : V₃) :
    Bichar.vel g p = sp ((aff g p)⁻¹ • (g⁻¹ *ᵥ wav g p)) := by
  rw [aff, wav_eq, Bichar.vel, minVel_eq, bil_single_left]

lemma vel_tame : Tame B (fun y => Bichar.vel (g y) (p y)) z := by
  simp only [vel_formula]
  have i := (h.aff_tame hg hp hn).inv (h.aff_size hg hp hn).2
  exact ((i.smul ((hg.minv h.det.2).mulVec (h.wav_tame hg hp hn))).sp :)

lemma tang_tame : Tame B (fun y => tang (g y) (p y)) z :=
  (Tame.fixed 1).tx (h.vel_tame hg hp hn)

end Sound

/-! ## Null frame -/

namespace Axes

def seed (i j : Fin 3) (p : V₃) : X :=
  tx 0 (Pi.single j 1 - (p j / p i) • Pi.single i 1)

def unit (g : M) (v : X) : X :=
  (√(bil g v v))⁻¹ • v

def first (i : Fin 3) (g : M) (p : V₃) : X :=
  unit g (seed i (i+1) p)

def raw (i : Fin 3) (g : M) (p : V₃) : X :=
  seed i (i+2) p - bil g (first i g p) (seed i (i+2) p) • first i g p

def second (i : Fin 3) (g : M) (p : V₃) : X :=
  unit g (raw i g p)

def dual (g : M) (p : V₃) : X :=
  (g⁻¹ 0 0 / 2) • tang g p - g⁻¹ *ᵥ θ

variable {i : Fin 3} {g : M} {p : V₃}

structure Lead (j : Fin 3) (v : X) : Prop where
  time : v 0 = 0
  hit : v j.succ = 1

lemma Lead.ne {j : Fin 3} {v : X} (h : Lead j v) : v ≠ 0 :=
  fun e => one_ne_zero (h.hit.symm.trans (congrFun e _))

lemma plus_ne (i : Fin 3) : i+1 ≠ i ∧ i+2 ≠ i ∧ i+2 ≠ i+1 := by
  fin_cases i <;> decide

lemma seed_lead (i : Fin 3) (p : V₃) :
    Lead (i+1) (seed i (i+1) p) := by
  refine ⟨rfl, ?_⟩
  simp [seed, (plus_ne i).1]

lemma first_time (i : Fin 3) (g : M) (p : V₃) : first i g p 0 = 0 := by
  simp [first, unit, (seed_lead i p).time]

lemma raw_lead (i : Fin 3) (g : M) (p : V₃) :
    Lead (i+2) (raw i g p) := by
  constructor
  · simp [raw, seed, first_time]
  · simp [raw, seed, first, unit, (plus_ne i).2.1, (plus_ne i).2.2]

lemma second_time (i : Fin 3) (g : M) (p : V₃) : second i g p 0 = 0 := by
  simp [second, unit, (raw_lead i g p).time]

lemma unit_sq {v : X} {j : Fin 3} (hg : Sliced g) (hv : Lead j v) :
    bil g (unit g v) (unit g v) = 1 := by
  have hp := hg.bil_pos hv.time hv.ne
  rw [unit, bil_smul_smul, inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']

lemma first_sq (hg : Sliced g) (i : Fin 3) (p : V₃) :
    bil g (first i g p) (first i g p) = 1 :=
  unit_sq hg (seed_lead i p)

lemma second_sq (hg : Sliced g) (i : Fin 3) (p : V₃) :
    bil g (second i g p) (second i g p) = 1 :=
  unit_sq hg (raw_lead i g p)

lemma screen (hg : Sliced g) (i : Fin 3) (p : V₃) :
    bil g (first i g p) (second i g p) = 0 := by
  rw [second, unit, bil_smul_right]
  apply mul_eq_zero_of_right
  rw [raw, bil_sub_right, bil_smul_right, first_sq hg, mul_one, sub_self]

lemma dual_null (hg : Sliced g) (hp : p ≠ 0) : bil g (dual g p) (dual g p) = 0 := by
  rw [dual, bil_sub_self hg.isSymm, bil_smul_smul, tang_null hg hp, bil_smul_left,
    bil_raise hg.isSymm hg.det_ne, bil_single, bil_raise_right hg.det_ne,
    single_one_dotProduct, tang_time]
  ring

lemma pair (hg : Sliced g) (hp : p ≠ 0) : bil g (tang g p) (dual g p) = -1 := by
  rw [dual, bil_sub_right, bil_smul_right, tang_null hg hp, mul_zero, zero_sub,
    bil_raise_right hg.det_ne, single_one_dotProduct, tang_time]

lemma dual_zero (hg : Sliced g) {v : X} (hv : bil g (tang g p) v = 0) (ht : v 0 = 0) :
    bil g (dual g p) v = 0 := by
  rw [dual, bil_sub_left, bil_smul_left, bil_raise_left hg.isSymm hg.det_ne,
    single_one_dotProduct, ht, hv, mul_zero, sub_zero]

lemma nonzero (hi : p i ≠ 0) : p ≠ 0 := fun e => hi (congrFun e i)

lemma tang_seed (hg : Sliced g) (hi : p i ≠ 0) (j : Fin 3) :
    bil g (tang g p) (seed i j p) = 0 := by
  have hp := nonzero hi
  apply (mul_eq_zero.mp _).resolve_left (aff_neg hg hp).ne
  rw [← wav_dot hg hp, seed, dot_tx_zero, sp_wav, dotProduct_sub, dotProduct_smul,
    dotProduct_single_one, dotProduct_single_one, smul_eq_mul, div_mul_cancel₀ _ hi, sub_self]

lemma tang_first (hg : Sliced g) (hi : p i ≠ 0) :
    bil g (tang g p) (first i g p) = 0 := by
  rw [first, unit, bil_smul_right, tang_seed hg hi, mul_zero]

lemma tang_second (hg : Sliced g) (hi : p i ≠ 0) :
    bil g (tang g p) (second i g p) = 0 := by
  rw [second, unit, bil_smul_right]
  apply mul_eq_zero_of_right
  rw [raw, bil_sub_right, bil_smul_right, tang_seed hg hi, tang_first hg hi, mul_zero, sub_self]

end Axes

open Axes

def frame (i : Fin 3) (g : M) (p : V₃) : M :=
  (Matrix.of ![tang g p, dual g p, first i g p, second i g p])ᵀ

lemma frame_smul {r : ℝ} (hr : 0 < r) (i : Fin 3) (g : M) (p : V₃) :
    frame i g (r • p) = frame i g p := by
  simp only [frame, dual, second, raw, first, seed, Pi.smul_apply, smul_eq_mul,
    mul_div_mul_left _ _ hr.ne', tang_smul _ _ hr]

lemma frame_u (i : Fin 3) (g : M) (p : V₃) :
    frame i g p *ᵥ Pi.single Flat.u 1 = tang g p := by
  rw [Matrix.mulVec_single_one]
  rfl

lemma Flat.det_ne : Flat.m.det ≠ 0 := by
  have h := congrArg Matrix.det Flat.m_mul
  rw [Matrix.det_mul, Matrix.det_one] at h
  exact left_ne_zero_of_mul_eq_one h

section

variable {i : Fin 3} {g : M} {p : V₃} (hg : Sliced g) (hi : p i ≠ 0)
include hg hi

lemma frame_pull : pull g (frame i g p) = Flat.m := by
  have hp := Axes.nonzero hi
  have h₁ := tang_first hg hi
  have h₂ := tang_second hg hi
  have h₃ := dual_zero hg h₁ (first_time i g p)
  have h₄ := dual_zero hg h₂ (second_time i g p)
  ext j k
  rw [← bil_single (pull g _) j k, bil_pull, Matrix.mulVec_single_one, Matrix.mulVec_single_one]
  fin_cases j <;> fin_cases k
  · exact tang_null hg hp
  · exact pair hg hp
  · exact h₁
  · exact h₂
  · rw [bil_comm hg.isSymm]; exact pair hg hp
  · exact dual_null hg hp
  · exact h₃
  · exact h₄
  · rw [bil_comm hg.isSymm]; exact h₁
  · rw [bil_comm hg.isSymm]; exact h₃
  · exact first_sq hg i p
  · exact screen hg i p
  · rw [bil_comm hg.isSymm]; exact h₂
  · rw [bil_comm hg.isSymm]; exact h₄
  · rw [bil_comm hg.isSymm]; exact screen hg i p
  · exact second_sq hg i p

lemma frame_det_ne : (frame i g p).det ≠ 0 :=
  (pull_det_ne_iff.mp (by rw [frame_pull hg hi]; exact Flat.det_ne)).2

lemma bil_frame (v : X) :
    bil g (tang g p) (frame i g p *ᵥ v) = -(v Flat.v) := by
  rw [← frame_u i g p, ← bil_pull, frame_pull hg hi, bil_single_left]
  simp [Flat.m, Flat.u, Flat.v, Matrix.mulVec, dotProduct]

lemma frame_back (v : X) :
    ((frame i g p)⁻¹ *ᵥ v) Flat.v = -bil g (tang g p) v := by
  rw [← neg_neg (((frame i g p)⁻¹ *ᵥ v) Flat.v), ← bil_frame hg hi,
    mulVec_inv_mulVec₀ (frame_det_ne hg hi)]

lemma frame_trans (v : X) :
    ((frame i g p)⁻¹ *ᵥ v) Flat.v = 0 ↔ wav g p ⬝ᵥ v = 0 := by
  rw [frame_back hg hi, wav_dot hg (Axes.nonzero hi), mul_eq_zero,
    or_iff_right (aff_neg hg (Axes.nonzero hi)).ne, neg_eq_zero]

end

namespace Sound

lemma det_frame {i : Fin 3} {g : Hy M} {p : Hy V₃}
    (h : Sound B g) (hi : Ev (p i ≠ 0)) :
    (frame i g p).det ≐[B] 1 := by
  have he : Ev ((frame i g p).det ^ 2 * g.det = Flat.m.det) := by
    filter_upwards [h.sliced,hi] with k hg hi
    rw [← det_pull, frame_pull hg hi]
  ugrow [he,h.det,show Ev (Flat.m.det ≠ 0) from .of_forall Flat.det_ne]

variable {g : Hy (S → M)} {p : Hy (S → V₃)} {i : Fin 3}
  (h : Sound B (g z)) (hg : Tame B g z)
include h hg

lemma unit_tame {w : Hy (S → X)} {j : Fin 3} (hw : Tame B w z)
    (hj : Ev (Lead j (w z))) :
    Tame B (fun y => unit (g y) (w y)) z := by
  have hl : Ev (1 ≤ ‖w z‖) := by
    filter_upwards [hj] with k h
    simpa only [h.hit, norm_one] using norm_le_pi_norm (w z) j.succ
  have hn : ‖w z‖ ≐[B] 1 := ⟨hw.val, by ugrow [hl]⟩
  have hp : Ev (0 < bil (g z) (w z) (w z)) := by
    filter_upwards [h.sliced,hj] with k hg hj using hg.bil_pos hj.time hj.ne
  have he := (h.gap hg hw (hj.mono Lead.time) hn).1
  exact (((hg.bil hw hw).sqrt hp he.2).inv (by ugrow [hp,he])).smul hw

lemma frame_tame (hp : Tame B p z) (hn : ‖p z‖ ≐[B] 1) (hi : 1 ≲[B] p z i) :
    Tame B (fun y => frame i (g y) (p y)) z := by
  have hu := h.tang_tame hg hp hn
  have hv : Tame B (fun y => dual (g y) (p y)) z := by
    have k := hg.minv h.det.2
    have e := (k.entry 0 0).div (.fixed 2) (by ugrow [])
    exact ((e.smul hu).sub (k.mulVec (.fixed θ)) :)
  have hs (j) : Tame B (fun y => seed i j (p y)) z :=
    (Tame.fixed 0).tx ((Tame.fixed _).sub (((hp.apply j).div (hp.apply i) hi).smul (.fixed _)))
  have ha : Tame B (fun y => first i (g y) (p y)) z :=
    h.unit_tame hg (hs _) (.of_forall (seed_lead ..))
  have hr := (hs (i+2)).sub ((hg.bil ha (hs (i+2))).smul ha)
  have hb : Tame B (fun y => second i (g y) (p y)) z :=
    h.unit_tame hg hr (.of_forall (raw_lead ..))
  refine Tame.entries fun k j => ?_
  fin_cases j
  · exact hu.apply k
  · exact hv.apply k
  · exact ha.apply k
  · exact hb.apply k

end Sound

end Frames

/-! # Normal charts and device -/

/-- Two metrics and the box and wavelength scales. -/
structure Scene where
  refg : Met
  newg : Met
  width : X → ℝ
  wave : X → ℝ

open ContinuousLinearMap

/-! ## Tensor operations -/

/-- First two slots of the Christoffels, symmetrized in the arguments
(the symmetrization only matters for general off-shell inputs). -/
def bridge : T3 4 →L[ℝ] X →L[ℝ] M := by
  let run (t : T3 4) (v : X) : M :=
    Matrix.of fun i k => ∑ j, (2⁻¹ * (t i j k + t i k j)) * v j
  let r (t : T3 4) : X →L[ℝ] M := LinearMap.toContinuousLinearMap {
    toFun := run t
    map_add' := by intros; ext; simp [run, mul_add, Finset.sum_add_distrib]
    map_smul' := by intros; ext; simp [run, Finset.mul_sum, mul_left_comm]
  }
  exact LinearMap.toContinuousLinearMap {
    toFun := r
    map_add' := fun a b => by
      ext v i k
      change run (a+b) v i k = run a v i k + run b v i k
      simp only [run, Matrix.of_apply, Pi.add_apply, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intros
      ring
    map_smul' := fun c a => by
      ext v i k
      change run (c • a) v i k = c * run a v i k
      simp only [run, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intros
      ring
  }

lemma bridge_apply (t : T3 4) (v : X) (i k : I) :
    bridge t v i k = ∑ j, (2⁻¹ * (t i j k + t i k j)) * v j := rfl

def sand : M →L[ℝ] M →L[ℝ] (M →L[ℝ] M) :=
  ((compL ℝ M M M).flip.bilinearComp (matrixMulB.comp transposeL) matrixMulB.flip)

lemma sand_apply (e f h : M) :
    sand e f h = eᵀ * h * f := rfl

lemma bil_sand (e f h : M) (v w : X) :
    bil (sand e f h) v w = bil h (e *ᵥ v) (f *ᵥ w) := by
  rw [sand_apply, bil, bil, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    dotProduct_comm, transpose_mulVec_dot, dotProduct_comm]

attribute [local instance] makeCurvatureAPI

lemma bridge_swap (t : T3 4) (v w : X) :
    bridge t v *ᵥ w = bridge t w *ᵥ v := by
  funext i
  simp only [Matrix.mulVec, dotProduct, bridge_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intros
  ring

lemma bridge_christ {g : Met} {x : X} (hg : Coord.IsMetricAt 1 g x) (v w : X) :
    bridge (Coord.christ g x) v *ᵥ w = Coord.christApply g x v w := by
  funext i
  simp only [Matrix.mulVec, dotProduct, bridge_apply, Finset.sum_mul, Coord.christApply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [hg.christ_symm i k j]
  ring

/-! ## The chart -/

namespace Scene
open SmoothBranching.Extensions
open scoped TangentTactic

variable (s : Scene) (i : Fin 3)

def h : Met := s.newg - s.refg

def T : Met := source s.refg s.newg

def D (q : Q) : ℝ := s.width q.1

def e (q : Q) : ℝ := s.wave q.1

def L (q : Q) : X := tang (s.refg q.1) q.2

def k (q : Q) : X := wav (s.refg q.1) q.2

def a (q : Q) : ℝ := aff (s.refg q.1) q.2

def pathV (q : Q) : Q := (s.L q, force s.refg q.1 q.2)

def d (q : Q) : Q := s.D q • s.pathV q

def E (q : Q) : M := frame i (s.refg q.1) q.2

/-- Christoffels in box units. -/
def christ (q : Q) : T3 4 :=
  s.D q • Coord.christ s.refg q.1

def bend (q : Q) : X →L[ℝ] M :=
  - (matrixMulB.flip (s.E i q)).comp
    ((bridge (s.christ q)).comp (mulVecB (s.E i q)))

def J (q : Q) (y : X) : M :=
  s.E i q + s.bend i q y

def step (q : Q) (y : X) : X :=
  s.E i q *ᵥ y + (2⁻¹ : ℝ) • (s.bend i q y *ᵥ y)

def Y (q : Q) (y : X) : X :=
  q.1 + s.D q • s.step i q y

def coat (q : Q) (y : X) : M →L[ℝ] M :=
  sand (s.J i q y) (s.J i q y)

def load (f : Met) (q : Q) (y : X) : M :=
  f (s.Y i q y)

def fetch (f : Met) (q : Q) (y : X) : M :=
  s.coat i q y (s.load i f q y)

def G := s.fetch i s.refg
def H := s.fetch i s.h

lemma E_u (q : Q) : s.E i q *ᵥ Flat.axis Flat.u = s.L q := frame_u ..

lemma bend_apply (q : Q) (y : X) :
    s.bend i q y = -(bridge (s.christ q) (s.E i q *ᵥ y) * s.E i q) := rfl

lemma bend_swap (q : Q) (y z : X) :
    s.bend i q y *ᵥ z = s.bend i q z *ᵥ y := by
  simp only [bend_apply, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec]
  rw [bridge_swap]

lemma bend_chr {q : Q} (hg : Coord.IsMetricAt 1 s.refg q.1) (y z : X) :
    s.bend i q y *ᵥ z =
      -(s.D q) • Coord.christApply s.refg q.1 (s.E i q *ᵥ y) (s.E i q *ᵥ z) := by
  rw [bend_apply, christ, map_smul, smul_apply, Matrix.neg_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, bridge_christ hg, neg_smul]

lemma fetch_eq (f : Met) (q : Q) (y : X) :
    s.fetch i f q y = pull (f (s.Y i q y)) (s.J i q y) := rfl

lemma J_zero (q : Q) : s.J i q 0 = s.E i q := by rw [J, map_zero, add_zero]

lemma step_zero (q : Q) : s.step i q 0 = 0 := by
  simp only [step, Matrix.mulVec_zero, smul_zero, add_zero]

lemma Y_zero (q : Q) : s.Y i q 0 = q.1 := by rw [Y, step_zero, smul_zero, add_zero]

lemma J_deriv (q : Q) (y : X) :
    HasFDerivAt (s.J i q) (s.bend i q) y :=
  (s.bend i q).hasFDerivAt.const_add _

lemma J_tan (q : Q) (y v : X) : HasTan y v (s.J i q) (s.bend i q v) :=
  ⟨(s.J_deriv i q y).differentiableAt, by rw [(s.J_deriv i q y).fderiv]⟩

lemma step_tan (q : Q) (y v : X) :
    HasTan y v (s.step i q) (s.J i q y *ᵥ v) := by
  unfold step
  tangent_deriv
  simp only [Matrix.zero_mulVec, zero_smul, zero_add]
  rw [bend_swap, J, Matrix.add_mulVec]
  module

lemma Y_tan (q : Q) (y v : X) :
    HasTan y v (s.Y i q) (s.D q • (s.J i q y *ᵥ v)) := by
  unfold Y
  tangent_deriv [step_tan]
  simp only [zero_smul, zero_add]

lemma Y_jac (q : Q) (y : X) :
    jacmat (s.Y i q) y = s.D q • s.J i q y := by
  refine Matrix.ext_of_mulVec_single fun j => ?_
  rw [jacmat_mulVec, Matrix.smul_mulVec]
  exact (s.Y_tan i q y _).eq

lemma load_tan {q : Q} {f : Met} {y : X}
    (hf : DifferentiableAt ℝ f (s.Y i q y)) (v : X) :
    HasTan y v (s.load i f q)
      (fderiv ℝ f (s.Y i q y) (s.D q • (s.J i q y *ᵥ v))) :=
  (s.Y_tan i q y v).comp (.of_diff hf)

/-! ### Normal identities -/

lemma fetch_normal {q : Q} {f : Met}
    (hf : DifferentiableAt ℝ f q.1) (v w z : X) :
    bil (fderiv ℝ (s.fetch i f q) 0 v) w z =
      s.D q * bil (fderiv ℝ f q.1 (s.E i q *ᵥ v)) (s.E i q *ᵥ w) (s.E i q *ᵥ z) +
      bil (f q.1) (s.bend i q v *ᵥ w) (s.E i q *ᵥ z) +
      bil (f q.1) (s.E i q *ᵥ w) (s.bend i q v *ᵥ z) := by
  have j := s.J_tan i q 0 v
  have l := s.load_tan i (q := q) (y := 0) (f := f) (by rwa [Y_zero]) v
  have d := (((j.clm sand).clm_apply j).clm_apply l).eq
  change fderiv ℝ (s.fetch i f q) 0 v = _ at d
  rw [d, add_apply]
  simp only [load, Y_zero, J_zero, map_smul, add_bil, smul_bil, bil_sand]
  abel

lemma H_normal {q : Q} (hf : DifferentiableAt ℝ s.h q.1) (hs : (s.h q.1).IsSymm) (v : X) :
    (fderiv ℝ (s.H i q) 0 v) Flat.u Flat.u =
      s.D q * bil (fderiv ℝ s.h q.1 (s.E i q *ᵥ v)) (s.L q) (s.L q) +
      2 * bil (s.h q.1) (s.bend i q v *ᵥ Flat.axis Flat.u) (s.L q) := by
  calc
    _ = bil (fderiv ℝ (s.H i q) 0 v) (Flat.axis Flat.u) (Flat.axis Flat.u) := (bil_single ..).symm
    _ = _ := by
      rw [H, fetch_normal s i hf, E_u, bil_comm hs (s.L q)]
      ring

lemma G_zero {q : Q} (hg : Sliced (s.refg q.1)) (hi : q.2 i ≠ 0) :
    s.G i q 0 = Flat.m := by
  rw [G, fetch_eq, J_zero, Y_zero]
  exact frame_pull hg hi

lemma G_normal {q : Q} (hg : Coord.IsMetricAt 1 s.refg q.1) :
    fderiv ℝ (s.G i q) 0 = 0 := by
  have hd := hg.contDiffAt.differentiableAt one_ne_zero
  ext v j k
  change _ = 0
  rw [G, ← bil_single (fderiv ℝ (s.fetch i s.refg q) 0 v), fetch_normal s i hd,
    hg.bil_fderiv, bend_chr s i hg, bend_chr s i hg, bil_smul_left, bil_smul_right]
  ring

/-! ### Chart regularity -/

section

variable {R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R]
  {r : R} {q : R → Q} {y : R → X} {n : ℕ∞ω}

lemma cd_bilin {F G H : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (B : F →L[ℝ] G →L[ℝ] H) {f : R → F} {g : R → G}
    (hf : ContDiffAt ℝ n f r) (hg : ContDiffAt ℝ n g r) :
    ContDiffAt ℝ n (fun z => B (f z) (g z)) r :=
  (B.contDiff.contDiffAt.comp r hf).clm_apply hg

lemma J_cd (hE : ContDiffAt ℝ n (fun z => s.E i (q z)) r)
    (hb : ContDiffAt ℝ n (fun z => s.bend i (q z)) r)
    (hy : ContDiffAt ℝ n y r) :
    ContDiffAt ℝ n (fun z => s.J i (q z) (y z)) r :=
  hE.add (hb.clm_apply hy)

lemma Y_cd (hq : ContDiffAt ℝ n q r)
    (hd : ContDiffAt ℝ n (fun z => s.D (q z)) r)
    (hE : ContDiffAt ℝ n (fun z => s.E i (q z)) r)
    (hb : ContDiffAt ℝ n (fun z => s.bend i (q z)) r)
    (hy : ContDiffAt ℝ n y r) :
    ContDiffAt ℝ n (fun z => s.Y i (q z) (y z)) r :=
  hq.fst.add (hd.smul ((hE.matrix_mulVec hy).add
    (((hb.clm_apply hy).matrix_mulVec hy).const_smul _)))

lemma coat_cd (hJ : ContDiffAt ℝ n (fun z => s.J i (q z) (y z)) r) :
    ContDiffAt ℝ n (fun z => s.coat i (q z) (y z)) r :=
  (cd_bilin sand hJ hJ :)

lemma fetch_cd (hJ : ContDiffAt ℝ n (fun z => s.J i (q z) (y z)) r)
    (hY : ContDiffAt ℝ n (fun z => s.Y i (q z) (y z)) r)
    {f : Met} (hf : ContDiffAt ℝ n f (s.Y i (q r) (y r))) :
    ContDiffAt ℝ n (fun z => s.fetch i f (q z) (y z)) r :=
  (s.coat_cd i hJ).clm_apply (hf.comp (f := fun z => s.Y i (q z) (y z)) r hY)

end

section

variable {q : Q} {y : X} {n : ℕ∞ω} {f : Met}

lemma J_cdAt : ContDiffAt ℝ n (s.J i q) y :=
  contDiffAt_const.add (s.bend i q).contDiff.contDiffAt

lemma Y_cdAt : ContDiffAt ℝ n (s.Y i q) y :=
  s.Y_cd i contDiffAt_const contDiffAt_const contDiffAt_const contDiffAt_const contDiffAt_id

lemma fetch_cdAt (hf : ContDiffAt ℝ n f (s.Y i q y)) :
    ContDiffAt ℝ n (s.fetch i f q) y :=
  s.fetch_cd i (q := fun _ => q) (y := fun v => v) (s.J_cdAt i) (s.Y_cdAt i) hf

lemma fetch_symm (hf : ∀ᶠ z in 𝓝 (s.Y i q y), (f z).IsSymm) :
    ∀ᶠ z in 𝓝 y, (s.fetch i f q z).IsSymm := by
  filter_upwards [(s.Y_tan i q y 0).diff.continuousAt.eventually hf] with z hz
  rw [fetch_eq]
  exact hz.pull _

lemma fetch_metric (hJ : (s.J i q y).det ≠ 0)
    (hf : Coord.IsMetricAt n f (s.Y i q y)) :
    Coord.IsMetricAt n (s.fetch i f q) y :=
  ⟨s.fetch_cdAt i hf.contDiffAt, s.fetch_symm i hf.eventually_isSymm, by
    rw [fetch_eq]; exact pull_det_ne_iff.mpr ⟨hf.det_ne, hJ⟩⟩

/-! ### Curvature -/

lemma linRic_scale {r : ℝ} (hr : r ≠ 0) (g h : Met) (x : X) :
    Coord.linRic (r • g) (r • h) x = Coord.linRic g h x := by
  simp only [Coord.linRic, smul_comm _ r h, ← smul_add, Coord.ricci_smul hr]

lemma pullback_eq (q : Q) (f : Met) :
    Coord.pullback (s.Y i q) f = s.D q ^ 2 • s.fetch i f q := by
  funext y
  rw [Coord.pullback, Y_jac, pull_smul, Pi.smul_apply, fetch_eq]

lemma pulled_linRic (hd : s.D q ≠ 0) (hJ : (s.J i q y).det ≠ 0)
    (hg : Coord.IsMetricAt 2 s.refg (s.Y i q y))
    (hf : ContDiffAt ℝ 2 s.h (s.Y i q y))
    (hs : ∀ᶠ z in 𝓝 (s.Y i q y), (s.h z).IsSymm) :
    Coord.linRic (s.G i q) (s.H i q) y = s.D q ^ 2 • s.fetch i s.T q y := by
  have h := hg.linRic_pullback hf hs (s.Y_cdAt i) (by
    rw [Y_jac, Matrix.det_smul]; exact mul_ne_zero (pow_ne_zero _ hd) hJ)
  simp only [pullback_eq, linRic_scale (pow_ne_zero 2 hd)] at h
  exact h

end

/-! ## Drift -/

section

variable {q : Q}

/-- Wave covector differentiation in the phase ray direction. -/
lemma k_tan (hg : Regular s.refg q.1) (hp : q.2 ≠ 0) :
    HasTan q (s.d q) s.k (s.D q • pushCov s.refg q.1 q.2) := by
  let v := pushCov s.refg q.1 q.2
  have hv : sp v = force s.refg q.1 q.2 := sp_pushCov ..
  have h₀ := pushCov_dot hg hp (s.L q)
  change v ⬝ᵥ tx 1 _ = _ at h₀
  rw [dot_tx, mul_one, hv] at h₀
  have h := HasTan.id q (s.pathV q)
  have h₁ := h.fst.comp (.of_diff (hg.cd.differentiableAt (by decide)))
  have h₂ : HasTan q (s.pathV q) (fun z => ham (s.refg z.1) z.2) (-(v 0)) := by
    refine ⟨((cd_ham (n := 1) hg.sliced hp).differentiableAt one_ne_zero).comp
      (f := fun z => (s.refg z.1, z.2)) q (h₁.diff.prodMk h.snd.diff), ?_⟩
    rw [fderiv_ham_apply h₁.diff h.snd.diff (continuousAt_fst.eventually hg.sliced_near) hp,
      h₁.eq, h.snd.eq]
    unfold pathV
    dsimp only
    linarith
  have hk : HasTan q (s.pathV q) s.k v := by
    have := h₂.neg.tx h.snd
    rwa [neg_neg, show (s.pathV q).2 = sp v from hv.symm, tx_sp] at this
  exact ⟨hk.diff, by rw [d, map_smul, hk.eq]⟩

lemma metric_regular {g : Met} {x : X} (hg : Regular g x) :
    Coord.IsMetricAt 2 g x :=
  ⟨hg.cd, hg.sliced_near.mono fun _ h => h.isSymm, hg.sliced.det_ne⟩

lemma pushCov_conn (hg : Regular s.refg q.1) (hp : q.2 ≠ 0) (v : X) :
    pushCov s.refg q.1 q.2 ⬝ᵥ v =
      s.k q ⬝ᵥ Coord.christApply s.refg q.1 (s.L q) v := by
  have hm : Coord.IsMetricAt 1 s.refg q.1 := (metric_regular hg).of_le (by decide)
  rw [pushCov_dot hg hp, hamVar, k, L, wav_dot hg.sliced hp, hm.bil_christApply]
  ring

lemma drift_support {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Q → X → F} {y : X} (h : Flat.Joint 1 f q y) :
    HasTan q (s.d q) (fun z => f z y)
      (Flat.drift s.d f q y + pd Flat.u (f q) y) := by
  refine ⟨h.diff.comp (f := fun z => (z,y)) q
    (differentiableAt_id.prodMk (differentiableAt_const _)), ?_⟩
  rw [Flat.drift_comp s.d (differentiableAt_const _) h, fderiv_const_apply, zero_apply, map_zero,
    add_zero]

lemma pd_Y (q : Q) (y : X) (j : I) :
    pd j (s.Y i q) y = s.D q • (s.J i q y *ᵥ Flat.axis j) :=
  (s.Y_tan i q y (Flat.axis j)).eq

lemma drift_Y_zero (h : Flat.Joint 1 (s.Y i) q 0) :
    Flat.drift s.d (s.Y i) q 0 = 0 := by
  have ht := (s.drift_support h).eq
  simp only [Y_zero, pd_Y, J_zero, E_u] at ht
  rw [(HasTan.id q (s.d q)).fst.eq] at ht
  exact add_right_cancel (ht.symm.trans (zero_add (s.d q).1).symm)

lemma pd_Y_second (q : Q) (y : X) (j : I) :
    pd Flat.u (pd j (s.Y i q)) y =
      s.D q • (s.bend i q (Flat.axis Flat.u) *ᵥ Flat.axis j) := by
  rw [show pd j (s.Y i q) = _ from funext (fun y => s.pd_Y i q y j)]
  tangent_deriv [J_tan]
  simp only [zero_smul, Matrix.mulVec_zero, add_zero, zero_add, Flat.axis]

lemma orth_pd_Y {j : I} (hg : Sliced (s.refg q.1)) (hi : q.2 i ≠ 0) (hj : j ≠ Flat.v) :
    s.k q ⬝ᵥ pd j (s.Y i q) 0 = 0 := by
  rw [pd_Y, J_zero, dotProduct_smul, k, wav_dot hg (Axes.nonzero hi), E, bil_frame hg hi,
      Flat.axis, Pi.single_eq_of_ne hj.symm, neg_zero, mul_zero, smul_zero]

lemma orth_drift {j : I} (hg : Regular s.refg q.1) (hi : q.2 i ≠ 0)
    (h : Flat.Joint 2 (s.Y i) q 0) (hj : j ≠ Flat.v) :
    s.k q ⬝ᵥ pd j (Flat.drift s.d (s.Y i) q) 0 = 0 := by
  have hp := Axes.nonzero hi
  have he : (fun z => s.k z ⬝ᵥ pd j (s.Y i z) 0) =ᶠ[𝓝 q] (fun _ => 0) := by
    have hc : ContinuousAt (fun z : Q => z.2 i) q :=
      ((continuous_apply _).comp continuous_snd).continuousAt
    filter_upwards [continuousAt_fst.eventually hg.sliced_near, hc.eventually_ne hi]
      with z hg hi using s.orth_pd_Y i hg hi hj
  have ht := ((s.k_tan hg hp).dot (s.drift_support (h.pd j))).eq
  have hm := metric_regular hg
  rw [he.fderiv_eq, fderiv_const_apply, zero_apply, Flat.drift_pd s.d j h,
    pd_Y_second, bend_chr s i (hm.of_le (by decide)), E_u, pd_Y, J_zero,
    dotProduct_add, smul_dotProduct, dotProduct_smul, pushCov_conn s hg hp,
    dotProduct_smul, dotProduct_smul] at ht
  simp only [smul_eq_mul] at ht
  linear_combination -ht

def Z (q : Q) (y : X) : X :=
  (s.D q)⁻¹ • ((s.J i q y)⁻¹ *ᵥ Flat.drift s.d (s.Y i) q y)

lemma Z_zero (h : Flat.Joint 1 (s.Y i) q 0) : s.Z i q 0 = 0 := by
  rw [Z, drift_Y_zero s i h, Matrix.mulVec_zero, smul_zero]

lemma Z_trans {j : I} (hg : Regular s.refg q.1) (hi : q.2 i ≠ 0)
    (h : Flat.Joint 2 (s.Y i) q 0) (hj : j ≠ Flat.v)
    (hJ : DifferentiableAt ℝ (fun y => (s.J i q y)⁻¹) 0)
    (hd : DifferentiableAt ℝ (Flat.drift s.d (s.Y i) q) 0) :
    pd j (s.Z i q) 0 Flat.v = 0 := by
  have ht : pd j (s.Z i q) 0 =
      (s.D q)⁻¹ • ((s.E i q)⁻¹ *ᵥ pd j (Flat.drift s.d (s.Y i) q) 0) := by
    have h₁ := HasTan.of_diff (v := Flat.axis j) hJ
    have h₂ := HasTan.of_diff (v := Flat.axis j) hd
    have ht := ((HasTan.const _ _ ((s.D q)⁻¹)).smul (h₁.mulVec h₂)).eq
    rw [drift_Y_zero s i (h.cut (by decide)), J_zero, zero_smul, Matrix.mulVec_zero,
      zero_add, zero_add] at ht
    exact ht
  rw [ht, Pi.smul_apply, E, (frame_trans hg.sliced hi _).mpr (s.orth_drift i hg hi h hj),
    smul_zero]

variable {y : X}

/-- Drift of a normalized pullback. The differentiated input cost
is measured by the chart-relative drift vector Z. -/
lemma drift_fetch (hd : s.D q ≠ 0) (hJ : (s.J i q y).det ≠ 0)
    (hc : Flat.Joint 1 (s.coat i) q y) (hY : Flat.Joint 1 (s.Y i) q y)
    {f : Met} (hf : DifferentiableAt ℝ f (s.Y i q y)) :
    Flat.drift s.d (s.fetch i f) q y =
      Flat.drift s.d (s.coat i) q y (s.load i f q y) +
      s.coat i q y (fderiv ℝ (s.load i f q) y (s.Z i q y)) := by
  rw [(s.load_tan i hf _).eq, Z, Matrix.mulVec_smul, smul_inv_smul₀ hd,
    mulVec_inv_mulVec₀ hJ]
  have ht := (HasTan.of_diff (v := (s.d q, -Flat.axis Flat.u)) hY.diff).comp (.of_diff hf)
  exact ((HasTan.of_diff hc.diff).clm_apply ht).eq

end

/-! ## Device -/

/-- Repair one derivative of the chart metric increment. -/
def charge (j : I) (q : Q) : ℝ :=
  Flat.repair (s.e q) (pd j (s.H i q))

def premul (q : Q) : ℝ := cut i q.2 * (s.a q / 2)

/-- Contribution of one frame to the correction. -/
def term (q : Q) : V₃ :=
  s.premul i q • sp (((s.E i q)⁻¹)ᵀ *ᵥ (fun j => s.charge i j q))

def beta (q : Q) : V₃ := ∑ i, s.term i q

lemma term_congr {t : Scene} {q r : Q} {b : ℝ}
    (hE : s.E i q = t.E i r) (hc : s.christ q = t.christ r)
    (h : ∀ w, s.h (q.1 + s.D q • w) = t.h (r.1 + t.D r • w))
    (he : s.e q = t.e r) (hp : s.premul i q = b * t.premul i r) :
    s.term i q = b • t.term i r := by
  have hb : s.bend i q = t.bend i r := by rw [bend, bend, hE, hc]
  have hf : s.H i q = t.H i r := by
    funext y
    simp only [H, fetch_eq, Y, step, J, hb, hE, h]
  simp only [term, charge, he, hp, hE, hf, mul_smul]

lemma beta_smul (x : X) (p : V₃) {r : ℝ} (hr : 0 < r) :
    s.beta (x, r • p) = r • s.beta (x,p) := by
  rw [beta, beta, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => s.term_congr j (frame_smul hr ..) rfl
    (fun _ => rfl) rfl ?_
  simp only [premul, a, cut_smul hr, aff_smul _ _ hr.le]
  ring

lemma box_zero (g : Met) (x : X) (r : ℝ) : box g x r 0 = g x := by
  rw [box, smul_zero, add_zero]

def tool : Device where
  kernel g₀ g₁ ε p :=
    beta ⟨g₀,g₁,fun _ => 1,fun _ => ε⟩ (0,p)

lemma tool_beta (x : X) (p : V₃) :
    tool.beta s.refg s.newg s.width s.wave x p = s.beta (x,p) := by
  simp only [Device.beta, tool, beta]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← one_smul ℝ (s.term j _)]
  apply term_congr
  · simp only [E, box_zero]
  · simp only [christ, D, one_smul, Box.christ, smul_zero, add_zero]
  · intro w
    simp only [h, Pi.sub_apply, D, one_smul, zero_add]
    rfl
  · rfl
  · simp only [premul, a, box_zero, one_mul]

def corr : Corr := tool.corr s.refg s.newg s.width s.wave

lemma bwd (x : X) (p : V₃) : s.corr.bwd x p = p + s.beta (x,p) := by
  rw [corr, Device.corr_bwd, tool_beta]

lemma correction_eq : correction s.corr = s.beta := by
  funext q
  rw [correction, bwd, add_sub_cancel_left]

lemma charge_cd {n : ℕ} {q : Q} (hf : Flat.Fetch (n+4) s.e (s.H i) q) (j : I) :
    ContDiffAt ℝ n (s.charge i j) q :=
  (hf.pd j).repair

lemma term_cd {n : ℕ} {q : Q} (hf : Flat.Fetch (n+4) s.e (s.H i) q)
    (hp : ContDiffAt ℝ n (s.premul i) q)
    (hE : ContDiffAt ℝ n (fun z => (s.E i z)⁻¹) q) :
    ContDiffAt ℝ n (s.term i) q :=
  hp.smul ((hE.matrix_transpose.matrix_mulVec
    (contDiffAt_pi.mpr (s.charge_cd i hf))).sp)

lemma term_dead (q : Q) (h : cut i q.2 = 0) :
    s.term i q = 0 := by
  rw [term, premul, h, zero_mul, zero_smul]

/-! ### Booking the cancellation

Each charge has a deficit (the residual in division). We compute,
against any varying spatial test vector, how much differentiating
a beta term along the path falls short of paying for the principal
metric term from that chart. Besides the deficits we only have charges
and a lower order term involving h(L,·).
-/

def deficit (j : I) (q : Q) : ℝ :=
  Flat.uu (pd j (s.H i q) 0) - fderiv ℝ (s.charge i j) q (s.d q)

lemma deficit_eq {q : Q} (hf : Flat.Fetch 5 s.e (s.H i) q)
    (hs : ∀ p ∈ Flat.square, ∀ w ∈ cube Radial.Offset,
      ∀ᶠ y in 𝓝 (Flat.offsets (s.e q) p w), (s.H i q y).IsSymm) (j : I) :
    s.deficit i j q =
      Flat.gather (Flat.residual s.e (fun z => pd j (s.H i z)) s.d q) := by
  refine Flat.division (hf.pd j) _ fun p hp w hw => ?_
  filter_upwards [(hf.joint p hp w hw).eventually_y, (hs p hp w hw).eventually_nhds]
    with y hy hs
  exact Flat.symm_pds [j] (hy.cut (by simp)).freeze hs

def lead (q : Q) (r : V₃) : ℝ :=
  (s.a q / 2) * bil (fderiv ℝ s.h q.1 (tx 0 r)) (s.L q) (s.L q)

def coeff (r : Q → V₃) (q : Q) : X :=
  s.premul i q • ((s.E i q)⁻¹ *ᵥ tx 0 (r q))

lemma term_dot (r : Q → V₃) (q : Q) :
    s.term i q ⬝ᵥ r q = ∑ j, s.coeff i r q j * s.charge i j q := by
  rw [term, smul_dotProduct, ← dot_tx_zero, transpose_mulVec_dot, dotProduct_comm,
      ← smul_dotProduct]
  rfl

lemma coeff_v {r : Q → V₃} {q : Q} (hg : Sliced (s.refg q.1)) (hi : q.2 i ≠ 0)
    (hr : q.2 ⬝ᵥ r q = 0) :
    s.coeff i r q Flat.v = 0 := by
  rw [coeff, E, Pi.smul_apply, (frame_trans hg hi _).mpr, smul_zero]
  rw [dot_tx_zero, sp_wav, hr]

def balance (r : Q → V₃) (q : Q) : ℝ :=
  cut i q.2 * s.lead q (r q) - fderiv ℝ (fun z => s.term i z ⬝ᵥ r z) q (s.pathV q)

lemma normal_sum {q : Q} (he : (s.E i q).det ≠ 0)
    (hf : DifferentiableAt ℝ s.h q.1) (hs : (s.h q.1).IsSymm) (r : Q → V₃) :
    (∑ j, s.coeff i r q j * Flat.uu (pd j (s.H i q) 0)) =
      s.D q * (cut i q.2 * s.lead q (r q)) +
      2 * bil (s.h q.1) (s.bend i q (s.coeff i r q) *ᵥ Flat.axis Flat.u) (s.L q) := by
  calc
    _ = Flat.uu (fderiv ℝ (s.H i q) 0 (s.coeff i r q)) := by
      rw [fderiv_apply_eq_sum_pd]
      simp only [map_sum, map_smul, smul_eq_mul]
    _ = _ := by
      change (fderiv ℝ (s.H i q) 0 (s.coeff i r q)) Flat.u Flat.u = _
      rw [H_normal s i hf hs, coeff, Matrix.mulVec_smul, mulVec_inv_mulVec₀ he,
          map_smul, smul_bil, lead, premul]
      ring

lemma balance_eq {r : Q → V₃} {q : Q} (hd : s.D q ≠ 0) (he : (s.E i q).det ≠ 0)
    (hf : DifferentiableAt ℝ s.h q.1) (hs : (s.h q.1).IsSymm)
    (hc : DifferentiableAt ℝ (s.coeff i r) q)
    (h : ∀ j, DifferentiableAt ℝ (s.charge i j) q) :
    s.balance i r q = (s.D q)⁻¹ * (
      (∑ j, s.coeff i r q j * s.deficit i j q) -
      (∑ j, fderiv ℝ (s.coeff i r) q (s.d q) j * s.charge i j q) -
      2 * bil (s.h q.1) (s.bend i q (s.coeff i r q) *ᵥ Flat.axis Flat.u) (s.L q)) := by
  have ht (j : I) :
      HasTan q (s.d q) (fun z => s.coeff i r z j) (fderiv ℝ (s.coeff i r) q (s.d q) j) :=
    (HasTan.of_diff hc).clm (ContinuousLinearMap.proj j)
  have hder := (HasTan.sum Finset.univ fun j => (ht j).mul (.of_diff (h j))).eq
  rw [eq_inv_mul_iff_mul_eq₀ hd, balance, mul_sub, ← smul_eq_mul (s.D q) (fderiv ℝ _ q _),
    ← map_smul, ← d, show (fun z => s.term i z ⬝ᵥ r z) = _ from funext (s.term_dot i r),
    hder, Finset.sum_add_distrib]
  simp only [deficit, mul_sub, Finset.sum_sub_distrib, normal_sum s i he hf hs]
  abel

def remainderLag (r : Q → V₃) (q : Q) : ℝ :=
  s.lead q (r q) - fderiv ℝ (fun z => s.beta z ⬝ᵥ r z) q (s.pathV q)

lemma sum_balance {r : Q → V₃} {q : Q} (hp : q.2 ≠ 0)
    (h : ∀ i, DifferentiableAt ℝ (fun z => s.term i z ⬝ᵥ r z) q) :
    s.remainderLag r q = ∑ i, s.balance i r q := by
  simp only [remainderLag, beta, sum_dotProduct, balance, Finset.sum_sub_distrib,
    ← Finset.sum_mul, sum_cut hp, one_mul]
  rw [fderiv_fun_sum (fun i _ => h i), sum_apply]

end Scene

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel
