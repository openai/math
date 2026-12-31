module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Make.Station
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.HbExecSlot
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecResidual
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecVectorSearch
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecFD
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecElementary
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Implicit
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Spin.Exec

/-!
# Computing bridge chart data

For Vr3; proof of `SkillExecAPI`: efficient computation of charts and slots
(at positive detuning with a lower bound), with the choices made in
`Station`. The Abel clocks themselves, `DialExecAPI`, are a separate input.

Three parts:

* Finite calculation in the stencil problem and the resulting
  parametrizations.
* Actually forming that data and normalizing to the final bridge chart.
* Application to short returns; computing slots.

The latter two involve root searches such as for the normalization and for
reader inversion; here we can use the previously established stability in
the chart construction and in reading.

# Calculating the wing parametrizations

This implements finite truncation (Vr3) for our construction of the
bridge chart, through its stencil/disk part. We're in the FEAS framework;
negligible errors are ignored by the computation judgment.

* General theorem computing the output of a two-sided recurrence: the
  weighted sequence contraction estimate implies exponentially small cost
  of truncation; hence a search for approximate solutions suffices.
* Application: computing the row update includes a divided difference with
  possibly negligible denominator. For that part we use smoothness of the
  *whole* update formula down to scale zero (already proved as part of
  stencil smoothness).
* Also: inverting the resulting preliminary chart.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow

open CPU Ultra Feas
open Param (YY)
open Filter Set
open scoped ContDiff Topology
open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
open scoped Snappy
sb_fix_matrix

/-! ## Computing a recurrence -/

namespace Stencil

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

section Error

variable {p : Frame S} {U : Update S}

/-- Ordinary Lipschitz bound (without weights). -/
lemma Good.one_row (h : Good p 0 U) {i : ℤ} {x y : Tray S}
    (hx : x ∈ p.domain i) (hy : y ∈ p.domain i) :
    ‖U i x - U i y‖ ≤ p.τ * ‖x - y‖ := by
  have hw := p.w_pos i
  have ht := p.τ_ge
  have hf (x : Tray S) (hx : x ∈ p.domain i) : ‖fderiv ℝ (U i) x‖ ≤ p.τ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by linarith)
    intro z
    let C := p.τ * ‖z‖ / p.w i
    have hC : 0 ≤ C := div_nonneg (mul_nonneg (by linarith) (norm_nonneg _)) hw.le
    have hz : p.Fits 1 C i z := by
      have le j (hw' : p.w i ≤ p.τ * p.w j) : ‖z‖ ≤ C * p.w j := by
        unfold C
        rw [div_mul_eq_mul_div]
        apply (le_div_iff₀ hw).mpr
        rw [mul_comm p.τ, mul_assoc]
        gcongr
      simp only [Frame.Fits, pow_one]
      exact ⟨(norm_fst_le _).trans (le _ (by simpa using p.w_add_le (i-1))),
        ((norm_fst_le _).trans (norm_snd_le _)).trans (le _ (le_mul_of_one_le_left hw.le ht)),
        ((norm_snd_le _).trans (norm_snd_le _)).trans
          (le _ (by simpa using p.w_sub_le (i+1)))⟩
    apply (h.contracts Nat.one_pos le_rfl hC hx hz).trans
    rw [pow_one, show C * _ = _ from div_mul_cancel₀ _ hw.ne']
    exact mul_le_of_le_one_left (mul_nonneg (by linarith) (norm_nonneg _)) p.κ_lt.le
  exact (p.domain_convex i).norm_image_sub_le_of_norm_fderiv_le (h.diff i) hf hy hx

/-- Cost of errors in a finite range, plus unrestricted boundary cost. -/
lemma Good.truncated [CompleteSpace S] (h : Good p 0 U) {N : ℕ} {eps : ℝ}
    {x : ℤ → S} (hx : ∀ i, x i ∈ p.K i) (he : 0 ≤ eps)
    (herr : ∀ i : ℤ, i.natAbs ≤ N → ‖U i (tray x i) - x i‖ ≤ eps) :
    ‖solve U 0 - x 0‖ ≤ (eps + 2 * p.R / p.τ ^ N) / (1 - p.κ) := by
  let d i := dist (solve U i) (x i)
  let C := ⨆ i, d i / p.w i
  have hR := p.R_nn
  have hT : 0 < p.τ ^ N := pow_pos (zero_lt_one.trans_le p.τ_ge) _
  have bd i : d i ≤ 2 * p.R :=
    (dist_le_norm_add_norm ..).trans (by
      rw [two_mul]
      exact add_le_add (p.bound (h.solves.mem i)) (p.bound (hx i)))
  have hc i : d i ≤ C * p.w i := by
    apply (div_le_iff₀ (p.w_pos i)).mp
    apply le_ciSup _ i
    refine ⟨2 * p.R, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact (div_le_iff₀ (p.w_pos j)).mpr ((bd j).trans
      (le_mul_of_one_le_right (by positivity) (p.w_ge j)))
  have h0 := hc 0
  rw [show p.w 0 = 1 by simp [Frame.w], mul_one] at h0
  have hC := dist_nonneg.trans h0
  have lip := h.lip hC h.solves.mem hx hc
  rw [← dist_eq_norm]
  apply h0.trans
  apply (le_div_iff₀ (sub_pos.mpr p.κ_lt)).mpr
  rw [mul_sub, mul_one, sub_le_iff_le_add']
  apply ciSup_le
  intro i
  by_cases hi : i.natAbs ≤ N
  · apply (div_le_iff₀ (p.w_pos i)).mpr
    rw [mul_comm C, add_mul]
    apply (dist_triangle _ (U i (tray x i)) _).trans
    apply add_le_add
    · rw [← h.solves.eqn i]
      exact lip i
    · rw [dist_eq_norm]
      exact (herr i hi).trans ((le_add_of_nonneg_right (by positivity)).trans
        (le_mul_of_one_le_right (by positivity) (p.w_ge i)))
  · apply le_add_of_nonneg_of_le (mul_nonneg hC p.κ_nn)
    apply le_add_of_nonneg_of_le he
    exact div_le_div₀ (by positivity) (bd i) hT (pow_le_pow_right₀ p.τ_ge (by omega))

end Error

namespace Trial

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
/-- Solution candidate, unpacked using a clipping function for each row.
For rows −(N+1) to N+1 this can represent the full range. -/
def candidate (c : ℤ → S → S) (N : ℕ) (x : ℕ → S) (i : ℤ) : S :=
  c i (x (i+N+1).toNat)

omit [NormedSpace ℝ S] in
def error (U : Update S) (x : ℤ → S) (i : ℤ) : ℝ :=
  ‖U i (tray x i) - x i‖

omit [NormedSpace ℝ S] in
def score (U : Update S) (N : ℕ) (x : ℤ → S) : ℝ :=
  (Finset.range (N+N+1)).sup' Finset.nonempty_range_add_one
    (fun j => error U x ((j:ℤ) - N))

section
variable (U : Update S) (N : ℕ) (x : ℤ → S)
omit [NormedSpace ℝ S]

lemma attained : ∃ j < N+N+1, error U x ((j:ℤ) - N) = score U N x := by
  obtain ⟨j,hj,e⟩ := Finset.exists_mem_eq_sup' (s := Finset.range (N+N+1))
    Finset.nonempty_range_add_one (fun j => error U x ((j:ℤ) - N))
  exact ⟨j, Finset.mem_range.mp hj, e.symm⟩

lemma upper (i : ℤ) (hi : i.natAbs ≤ N) : error U x i ≤ score U N x := by
  have hm : (i+N).toNat ∈ Finset.range (N+N+1) := Finset.mem_range.mpr (by omega)
  conv_lhs => rw [show i = ((i+N).toNat:ℤ) - N by omega]
  exact Finset.le_sup' (fun j : ℕ => error U x ((j:ℤ) - N)) hm

lemma attained_abs : ∃ i : ℤ, i.natAbs ≤ N ∧ score U N x = error U x i := by
  obtain ⟨j,hj,e⟩ := attained U N x
  exact ⟨_, by omega, e.symm⟩

end
end Trial

structure Clip (p : Frame S) (c : ℤ → S → S) : Prop where
  maps (i x) : c i x ∈ p.K i
  near (i x y) (hy : y ∈ p.K i) : ‖c i x - y‖ ≤ 2 * ‖x - y‖

open Trial

lemma small_max {b : Budget} {x y : Hy ℝ} (hx : x ≺[b] 1) (hy : y ≺[b] 1) :
    max x y ≺[b] 1 := by
  rcases ev_or.mp (.of_forall (max_choice x y)) with h|h
  · exact fun r => hx (r.trans (.of_ev_eq h))
  · exact fun r => hy (r.trans (.of_ev_eq h))

variable {P : Plan} {W : Work}

lemma int_add_one {i : Var ℤ} (hi : Comp P W (i : Var ℝ)) :
    Comp P W (↑(i+1:ℤ) : Var ℝ) :=
  (hi.add (.int 1)).congr (here_all (Int.cast_add ..).symm)

lemma int_sub_one {i : Var ℤ} (hi : Comp P W (i : Var ℝ)) :
    Comp P W (↑(i-1:ℤ) : Var ℝ) :=
  (hi.sub (.int 1)).congr (here_all (Int.cast_sub ..).symm)

section
variable [Point]

lemma fast (P : Plan) {a : Hy ℝ} (ha : Std P.stage a) (h : Ev (1 < a)) :
    (a ^ P.base)⁻¹ ≺[P.poly] 1 := by
  refine P.strict_one.mpr fun m hm => ?_
  have he : Ev (∃ n : ℕ, ∀ j ≥ n, (j:ℝ) ^ m ≤ a ^ j) :=
    filter_all _ => eventually_atTop.mp <|
      ((tendsto_pow_const_div_const_pow_of_one_lt m ¡h).eventually
        (gt_mem_nhds zero_lt_one)).mono (fun j hj => by
          have hp : 0 < a := zero_lt_one.trans ¡h
          exact (div_lt_one (by positivity)).mp hj |>.le)
  obtain ⟨n,hn,hx⟩ := (Std.ev_exists (k := P.stage) (by ustd [hm.mono P.early.le, ha])).mp he
  have hn' := P.toModel.huge_base n (hn.map Nat.cast)
  exact filter_all _ => by
    have hn := Nat.cast_lt.mp ¡hn'
    have hp : (0:ℝ) < P.base := Nat.cast_pos.mpr (Nat.zero_le _ |>.trans_lt hn)
    have hp' : 0 < a := zero_lt_one.trans ¡h
    rw [abs_of_pos (by positivity)]
    exact inv_anti₀ (by positivity) ((¡hx) _ hn.le)

variable [CompleteSpace S] {p : Hy (Frame S)} {U : Hy (Update S)} {c : Hy (ℤ → S → S)}
  (hp : Std P.stage p) (hc : Ev (Clip p c)) (h : Ev (Good p 0 U))
include hp hc h

lemma recover (ht : Ev (1 < p.τ)) {y : Hy (ℕ → S)}
    (he : score U P.base (candidate c P.base y) ≺[P.poly] 1) :
    ‖solve U 0 - candidate c P.base y 0‖ ≺[P.poly] 1 := by
  have edge := fast P (hp.map Frame.τ) ht
  have bd := (hp.map Frame.R).level_bound.mono P.stage_le_poly
  have slack := ((NearStd.refl (hp.map (fun p => 1 - p.κ))).order_one
    (.of_forall (sub_ne_zero.mpr p.κ_lt.ne'))).2.mono P.stage_le_poly
  have est : Ev (‖solve U 0 - candidate c P.base y 0‖ ≤
      (score U P.base (candidate c P.base y) + 2*p.R * (p.τ ^ P.base)⁻¹) / (1-p.κ)) :=
    filter_all _ => by
      rw [← div_eq_mul_inv]
      exact (¡h).truncated (fun _ => (¡hc).maps ..)
        ((norm_nonneg _).trans (upper U P.base (candidate c P.base y) 0 (by simp)))
        (upper U P.base (candidate c P.base y))
  ugrow [he,edge,bd,slack,est]

lemma witness {y : Hy (ℕ → S)}
    (near : ∀ j : Hy ℕ, Ev (j < P.base + P.base + 3) →
      ‖y j - solve U ((j:ℤ) - P.base - 1)‖ ≺[P.poly] 1) :
    score U P.base (candidate c P.base y) ≺[P.poly] 1 := by
  let x : Hy (ℤ → S) := candidate c P.base y
  have diff (i : Hy ℤ) (hi : Ev (i.natAbs ≤ P.base + 1)) :
      ‖x i - solve U i‖ ≺[P.poly] 1 := by
    let j : Hy ℕ := (i + P.base + 1).toNat
    have bound : Ev (‖x i - solve U i‖ ≤ 2 * ‖y j - solve U ((j:ℤ) - P.base - 1)‖) :=
      filter_all _ => by
        have hi := (¡hi)
        rw [show (j:ℤ) - P.base - 1 = i by dsimp [j]; omega]
        exact (¡hc).near i _ _ ((¡h).solves.mem i)
    have hj : Ev (j < P.base + P.base + 3) := hi.mono fun ht => by dsimp [j]; omega
    ugrow [near j hj,bound]
  obtain ⟨i, hi⟩ := ev_exists.mp (.of_forall (attained_abs U P.base x))
  have ht : ‖tray x i - tray (solve U) i‖ ≺[P.poly] 1 := by
    simp only [tray, Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
    exact small_max (diff _ (hi.mono fun h => by omega))
      (small_max (diff _ (hi.mono fun h => by omega)) (diff _ (hi.mono fun h => by omega)))
  have hp := (hp.map Frame.τ).level_bound.mono P.stage_le_poly
  have bound : Ev (|score U P.base x| ≤ p.τ * ‖tray x i - tray (solve U) i‖ +
      ‖x i - solve U i‖) := filter_all _ => by
    have ht := (¡h).one_row (i := i)
      (p.tray_mem (x := x) (fun _ => (¡hc).maps ..) _) (p.tray_mem (¡h).solves.mem _)
    rw [(¡h).solves.eqn] at ht
    rw [(¡hi).2, error, abs_norm, norm_sub_rev (x i)]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (solve U i) _).trans (add_le_add_left ht _)
  change score U P.base x ≺[P.poly] 1
  ugrow [bound,hp,ht,diff i (hi.mono fun h => by omega)]

end

/-- FEAS for row zero of the solution, given FEAS for the update on its
domain and a computable clipping for each row. -/
theorem compute [CompleteSpace S] [Coords S] [CoordSpace S] [CompNorm S]
    (P : Plan) {p : Hy (Frame S)} (hp : Std P.stage p) (ht : Ev (1 < p.τ))
    {c : Hy (ℤ → S → S)} (hc : Ev (Clip p c))
    (clip : ∀ {V : Work} {i : Var ℤ}, Comp P V (i : Var ℝ) →
      ∀ {z : Var S}, Comp P V z → Comp P V (c i z))
    {U : Var (Update S)} (h : Here W (Good p 0 U))
    (step : ∀ ⦃V : Work⦄, V ⊒[P] W →
      ∀ (i : Var ℤ), Comp P V (i : Var ℝ) →
        ∀ z : Var (Tray S), Comp P V z → Here V (z ∈ p.domain i) → Comp P V (U i z)) :
    Comp P W (solve U 0) := by
  have core {V : Work} : Comp P V (↑(P.base + P.base : ℕ) : Var ℝ) :=
    Comp.base.nat_add .base
  have entry {V : Work} {x : Var (ℕ → S)} (hx : SeqAccess P V x)
      {i : Var ℤ} (hi : Comp P V (i : Var ℝ)) :
      Comp P V (candidate c P.base x i) := by
    have hi' : Comp P V (↑(i + P.base:ℤ) : Var ℝ) :=
      (hi.add .base).congr (here_all by simp)
    exact clip hi (hx .rfl _ (int_add_one hi').toNat)
  let f : Var ((ℕ → S) → ℝ) := fun x => score U P.base (candidate c P.base x)
  have calc_score {V : Work} (e : V ⊒[P] W)
      (x : Var (ℕ → S)) (hx : SeqAccess P V x) :
      Comp P V (f x) := by
    refine Comp.of_max_range P (core.nat_add (.nat 1)).safe.1
      (fun j => error U (candidate c P.base x) ((j:ℤ) - P.base))
      (here_all fun j hj => upper _ _ _ _ (by omega))
      (here_all attained ..) ?_
    intro V' e' j r lt
    have hj := (core.nat_add (.nat 1)).smaller_nat r (here_all le_of_lt ¿lt)
    let i : Var ℤ := (j:ℤ) - P.base
    have hi : Comp P V' (i : Var ℝ) := (hj.sub .base).congr (here_all by simp [i])
    have hx := hx.mono e'
    have mid := entry hx hi
    have hu := step (e'.trans e) _ hi (tray (candidate c P.base x) i)
      ((entry hx (int_sub_one hi)).pair (mid.pair (entry hx (int_add_one hi))))
      (here_all p.tray_mem (fun _ => (¡hc).maps ..) i)
    exact (hu.sub mid).norm
  have len : Here W (P.base + P.base + 3 < P.base ^ 5) := by
    refine .of fun _ => ?_
    apply (P.huge.const_lt 3).mono
    intro _ h
    have : 3 < P.base := by exact_mod_cast h
    calc
      _ < P.base ^ 2 := by nlinarith only [this]
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  let x : Var (ℕ → S) := fun j => solve U ((j:ℤ) - P.base - 1)
  have bound [Point] (a : Active W) (j : Hy ℕ) : ‖x j‖ ≲[P.poly] 1 :=
    .trans (.of_le (.of_forall (norm_nonneg _))
      ((h.ev a).mono fun h => p.bound (h.solves.mem _)))
      ((hp.map Frame.R).level_bound.mono P.stage_le_poly)
  obtain ⟨y, hy, _, he⟩ := search_seq P (core.nat_add (.nat 3)).safe.1 len f
    (fun _ e x hx _ => calc_score e x hx) x bound
    (fun a _ _ => witness hp hc (h.ev a))
  exact (entry hy (.int 0)).close (fun a => recover hp hc (h.ev a) ht (he.strict a))

end Stencil

namespace Make

open Stencil
open CPU (plan Precision Session)

/-! ## Clipping to balls -/

section
variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

def clip (r : ℝ) (x : S) : S :=
  (r / max r ‖x‖) • x

variable {r : ℝ}

lemma clip_ok (hr : 0 < r) (x : S) :
    ‖clip r x‖ ≤ r ∧ ∀ y, ‖y‖ ≤ r → ‖clip r x - y‖ ≤ 2 * ‖x - y‖ := by
  unfold clip
  rcases le_total ‖x‖ r with a|a
  · rw [max_eq_left a, div_self hr.ne', one_smul]
    exact ⟨a, fun y _ => le_mul_of_one_le_left (norm_nonneg _) (by norm_num)⟩
  rw [max_eq_right a]
  have hx := hr.trans_le a
  constructor
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hx.ne']
  intro y hy
  have hd : 0 ≤ 1 - r / ‖x‖ := sub_nonneg.mpr ((div_le_one hx).mpr a)
  apply (norm_sub_le_norm_sub_add_norm_sub _ x _).trans
  have eq (a : ℝ) : x - a • x = (1-a) • x := by rw [sub_smul, one_smul]
  rw [norm_sub_rev _ x, eq, norm_smul,
    Real.norm_of_nonneg hd, sub_mul, one_mul, div_mul_cancel₀ _ hx.ne']
  linarith only [hy, norm_le_norm_sub_add x y]

variable {P : Plan} {W : Work}

lemma compute_clip [Coords S] [CoordSpace S] [CompNorm S] {r : Var ℝ} (hr : Comp P W r)
    (a : Hy ℝ) (ha : Std P.stage a) (ha' : Ev (0 < a)) (hle : Here W (a ≤ r))
    {x : Var S} (hx : Comp P W x) :
    Comp P W (clip r x) := by
  refine (hr.div (hr.max hx.norm) ?_).smul hx
  intro _ p
  have bound := ((NearStd.refl ha).order_one (ha'.mono ne_of_gt)).2
  exact (bound.mono P.stage_le_poly).trans (.of_le (ha'.mono le_of_lt)
    ((hle.ev p).mono fun h => h.trans (le_max_left ..)))

end

/-- Clip each component to its ball. -/
def cap (i : ℤ) (x : State) : State :=
  (bp (clip (limitA i) x.1.1.1) (clip 1 x.1.1.2) (clip 1 x.1.2),
    clip 1 x.2)

lemma cap_ok (d : Control) : Clip d.frame cap := by
  have h (i : ℤ) : 0 < limitA i := lt_of_lt_of_le (by norm_num) (limitA_ge i)
  constructor
  · intro i x
    exact mem_cube.mpr ⟨mem_box.mpr
      ⟨⟨(clip_ok (h i) _).1, (clip_ok one_pos _).1⟩, (clip_ok one_pos _).1⟩,
      (clip_ok one_pos _).1⟩
  · intro i x y hy
    obtain ⟨hl,hy⟩ := mem_cube.mp hy
    obtain ⟨⟨ha,hp⟩,hq⟩ := mem_box.mp hl
    have ho {a b u v : ℝ} (ha : a ≤ 2 * u) (hb : b ≤ 2 * v) :
        max a b ≤ 2 * max u v := by rw [mul_max_of_nonneg _ _ (by norm_num)]; exact max_le_max ha hb
    exact ho (ho (ho ((clip_ok (h i) _).2 _ ha) ((clip_ok one_pos _).2 _ hp))
      ((clip_ok one_pos _).2 _ hq)) ((clip_ok one_pos _).2 _ hy)

local instance : CompNorm Side where
  feasible h :=
    (((h.side_apply 0).pow 2).add ((h.side_apply 1).pow 2)).sqrt.congr
      (here_all by simp [EuclideanSpace.norm_eq, Fin.sum_univ_two])

variable {P : Plan} {W : Work} {i : Var ℤ}

lemma flag_neg (hi : Comp P W (i : Var ℝ)) : Feas.Flag P W (i < 0) :=
  (hi.int_exact.lt .zero).congr (here_all by simp)

lemma flag_zero (hi : Comp P W (i : Var ℝ)) : Feas.Flag P W (i = 0) :=
  (hi.int_exact.eq .zero).congr (here_all by simp)

lemma compute_cap (hi : Comp P W (i : Var ℝ)) {x : Var State}
    (hx : Comp P W x) : Comp P W (cap i x) := by
  have h : Comp P W (limitA i) := .ite (flag_neg hi) .ofNat .ofNat
  have one : Ev (0 < (1:ℝ)) := .of_forall one_pos
  have self : Here W ((1:ℝ) ≤ 1) := here_all le_rfl
  have ha := compute_clip h 1 (.const _) one
    (here_all (one_le_two.trans (limitA_ge i))) hx.fst.fst.fst
  exact (ha.bp
    (compute_clip .one _ (.const _) one self hx.fst.fst.snd)
    (compute_clip .one _ (.const _) one self hx.fst.snd)).pair
    (compute_clip .one _ (.const _) one self hx.snd)

/-! ## Shadow estimates

Here and in the sequel, take the computation plan from a session, using
YY-level shadows. -/

abbrev Approaches (l : Filter System) (D₀ : System) : Prop :=
  Motion 24 l (fun D _ => D) (fun _ => D₀) (0 : ℝ)

structure NearSystem (D₀ D : Hy System) : Prop where
  std : Std YY D₀
  limit : ∃ l : Hy (Filter System), InHalo YY l D ∧ Ev (Approaches l D₀)

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma NearSystem.jet {D₀ D : Hy System} (h : NearSystem D₀ D) (n : ℕ)
    (f : Hy (System → E → F)) (hf : Std YY f)
    {x₀ x : Hy E} (hx : NearStd YY x₀ x)
    (t : Ev (∀ l, Approaches l D₀ → TendsCAt n l f (f D₀) x₀)) :
    NearStdJet YY n (f D₀) x₀ (f D) x := by
  obtain ⟨l,hl,ha⟩ := h.limit
  exact hl.nearJet (.const n) hf (hf.app h.std) hx (filter_all _ => (¡t) l ¡ha)

/-- Forget the auxiliary scalar. -/
lemma drop {I : Type} {l : Filter I} {n : ℕ∞ω}
    {f : I → E → F} {g : E → F} {x : E}
    (h : TendsCAt n l (fun i z => f i z.2) (fun z => g z.2) ((0:ℝ),x)) :
    TendsCAt n l f g x :=
  ((tendsCAt_fixed.prodMk tendsCAt_id).andThen h : _)

variable [Session]

lemma yy_le : YY < CPU.model.stage := (by decide : YY < Param.TicketLvl)

lemma yy_poly [Point] (p : Precision) : Budget.level YY ≤ (plan p).poly :=
  (Budget.level_mono yy_le.le).trans (plan p).stage_le_poly

lemma separate [Point] {x₀ x : Hy ℝ} (p : Precision)
    (h : NearStd YY x₀ x) (hne : Ev (x₀ ≠ 0)) :
    1 ≲[(plan p).poly] x :=
  (h.order_one hne).2.mono (yy_poly p)

variable {x₀ x y : Hy E}

omit [NormedSpace ℝ E] in
lemma drift_stage (h : NearStd YY x₀ x)
    (hy : ‖y‖ ≺[Budget.level CPU.model.stage] 1) :
    NearStd YY x₀ (x+y) := by
  apply h.of_close
  simp only [dist_eq_norm, add_sub_cancel_left]
  exact fun g => hy (g.mono (Budget.level_mono yy_le.le))

omit [NormedSpace ℝ E] in
lemma drift_poly [Point] (p : Precision) (h : NearStd YY x₀ x)
    (hy : ‖y - x‖ ≺[(plan p).poly] 1) :
    NearStd YY x₀ y := by
  apply h.of_close
  simp only [dist_eq_norm]
  exact fun g => hy (g.mono (yy_poly p))

lemma tiny_change [Point] (p : Precision) (f : Hy (E → F))
    (jet : ∀ z : Hy E, NearStd YY x₀ z → JetAt (Budget.level YY) 1 1 f z)
    (h : NearStd YY x₀ x)
    (hy : ‖y - x‖ ≺[(plan p).poly] 1) :
    ‖f y - f x‖ ≺[(plan p).poly] 1 := by
  have lip := lip_of_halo_jet
    (fun z hz => (jet z (drift_poly p h hz)).mono_budget (yy_poly p)) hy
  exact fun g => hy (g.trans lip)

lemma dyed {x : Hy ℝ} {p : Precision} (hx : Std YY x) (h : Ev (∃ q : ℚ, ↑q = x)) :
    Comp (plan p) W x :=
  .rational_std (hx.mono yy_le.le) h

end

/-! ## Access to an auxiliary system in the tests of a deck -/

variable [Session]

/-- Data needed for computing the preliminary chart. -/
structure Network (p : Precision) (W : Work) (d : Hy Deck) (D : Var System) : Prop where
  std : Std YY d
  pass : Here W (d.Pass D)
  shadow : ∀ [Point], Active W → ∃ D₀ : Hy System, NearSystem D₀ D
  field : ∀ ⦃V⦄, V ⊒[CPU.model] W → ∀ u : Var BP, Comp (plan p) V u →
    Here V (‖u‖ ≤ 4) → Comp (plan p) V (D.F u)
  block : ∀ ⦃V⦄, V ⊒[CPU.model] W → ∀ u : Var Side, Comp (plan p) V u → Comp (plan p) V (D.H u)

namespace Network

variable {p : Precision} {d : Hy Deck} {D : Var System}
    (h : Network p W d D)

local notation "C" => Comp (plan p) W
local notation "parts'" => D.parts d.r

include h

lemma mono {V} (e : V ⊒[CPU.model] W) : Network p V d D :=
  ⟨h.std, h.pass.mono e, (fun a => h.shadow (a.up e)),
    fun _ r => h.field (r.trans e), fun _ r => h.block (r.trans e)⟩

lemma rate : C d.r :=
  dyed (h.std.map (fun d => d.r)) (.of_forall d.rational)

lemma sep [Point] : 1 ≲[(plan p).poly] d.r :=
  separate p (.refl (h.std.map (fun d => d.r))) (.of_forall d.rates.rate.1.ne')

lemma both (s : End) : C (ratio d.r s) ∧ C ((ratio d.r s)⁻¹) := by
  have hi := h.rate.inv (fun _ => h.sep)
  cases s with
  | stable => exact ⟨h.rate, hi⟩
  | unstable => exact ⟨hi, h.rate.congr (here_all (inv_inv d.r).symm)⟩

lemma exp (hi : C (i : Var ℝ)) : C (expn d.r i) := by
  have e : Here W (d.r ^ (i.natAbs:ℝ) = expn d.r i) :=
    here_all Real.rpow_natCast ..
  refine (h.rate.rpow hi.natAbs (here_all d.rates.rate.1) (fun _ => h.sep) ?_).congr e
  intro _ a
  have hb : Ev (expn d.r i ∈ Icc (0:ℝ) 1) := .of_forall (expn_mem d.rates.rate i)
  exact (Budget.Bound.of_ev_eq (e.ev a)).trans (.of_le hb.left hb.right)

lemma state {x : Var State} (cx : C x) (hx : Here W (x ∈ cube 3)) :
    C (D.F x.1) :=
  h.field .rfl _ cx.fst (here_all le_trans (box_norm (mem_cube.mp ¿hx).1) (by norm_num))

lemma defect {x y : Var State} (cx : C x) (cy : C y) (hx : Here W (x ∈ cube 3))
    {l b : Var ℝ} (cl : C l) (cb : C b) (hb : Here W (b ∈ Ioc (0:ℝ) 1))
    (sep : ∀ [Point], Active W → 1 ≲[(plan p).poly] b) :
    C (D.defect l b x y) := by
  have vz := h.field .rfl _ (cx.fst.add (cb.smul cx.snd.fst))
    (here_all by
      dsimp only at *
      obtain ⟨hx, hy⟩ := mem_cube.mp (¿hx)
      apply (norm_add_le ..).trans
      rw [norm_smul, Real.norm_of_nonneg (¿hb).1.le]
      have hy := (norm_fst_le _).trans hy
      linarith only [box_norm hx, (mul_le_of_le_one_left (norm_nonneg _) (¿hb).2).trans hy])
  have cd : C (D.delta b x.1 x.2.1) :=
    ((cb.inv sep).smul (vz.sub (h.state cx hx))).congr
      (here_all (ite_eq_right (¿hb).1.ne').symm)
  exact (cd.add (.pair .zero cx.snd.snd)).sub (cl.smul cy.snd)

lemma correct (s : End) {x y : Var Offset} (cx : C x) (cy : C y) :
    C (System.correct s (ratio d.r s) D.H x y) := by
  have a := (h.both s).2.smul cx
  have b := cy.neg
  have g := h.block .rfl _ b.fst.snd
  cases s
  · exact (b.fst.fst.fst.bp a.fst.fst.snd g).pair b.snd
  · exact (a.fst.fst.fst.bp a.fst.fst.snd g).pair a.snd

/-! ### Divided differences, down to negligible scales -/

omit h in
def raise (b : ℝ) (a : Scale) : Scale := (max b a.1, max b a.2)

omit h [Session] in
lemma raise_single {b x : ℝ} (hb : b ∈ Ioc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) :
    max b x ∈ Ioc (0:ℝ) 1 ∧ ‖x - max b x‖ ≤ b := by
  refine ⟨⟨hb.1.trans_le (le_max_left ..), max_le hb.2 hx.2⟩, ?_⟩
  rw [norm_sub_rev, Real.norm_of_nonneg (by simp)]
  exact sub_le_iff_le_add.mpr (max_le (le_add_of_nonneg_right hx.1)
    (le_add_of_nonneg_left hb.1.le))

lemma defect_high {x y : Var State} (cx : C x) (cy : C y) (hx : Here W (x ∈ cube 3))
    {l b : Var ℝ} (cl : C l) (cb : C b) (hb : Here W (b ∈ Icc (0:ℝ) 1))
    {m : Hy ℕ} (hm : Std (plan p).k m) :
    C (D.defect l (max ((plan p).step m) b) x y) := by
  apply h.defect cx cy hx cl ((Comp.step hm).max cb)
  · exact .of fun a => filter_all _ =>
      (raise_single ⟨¡((plan p).step_pos m).ev, ¡((plan p).step_le_one m).ev⟩ ¡(hb.ev a)).1
  · intro _ _
    exact ((plan p).same_step hm).2.trans (.of_le
      (((plan p).step_pos m).ev.mono le_of_lt) (.of_forall (le_max_left ..)))

lemma pack_high (s : End) {a : Var Scale} (ca : C a) (ha : Here W (a ∈ scales))
    {z : Var T} (cz : C z) (hz : Here W (z ∈ cubes))
    {m : Hy ℕ} (hm : Std (plan p).k m) :
    C ((parts').pack s (raise ((plan p).step m) a) z) := by
  have f := h.state cz.fst (here_all (¿hz).1)
  have g := h.state cz.snd.fst (here_all (¿hz).2.1)
  have cl := (h.both s).1
  exact (f.fst.fst.snd.pair (cz.snd.fst.fst.snd.add
    (h.block .rfl _ (cz.snd.snd.fst.snd.sub g.fst.snd)))).pair
    (cz.snd.fst.snd.add (h.correct s
      (h.defect_high cz.fst cz.snd.fst (here_all (¿hz).1) cl ca.fst (here_all (¿ha).1) hm)
      (h.defect_high cz.snd.fst cz.snd.snd (here_all (¿hz).2.1) cl ca.snd
        (here_all (¿ha).2) hm)))

/-- Use scales bounded below by a precision-dependent floor; the
regularity argument shows that at any deeper precision this change
costs a negligible amount. -/
lemma pack (s : End) {a : Var Scale} (ca : C a) (ha : Here W (a ∈ scales))
    {z : Var T} (cz : C z) (hz : Here W (z ∈ cubes)) :
    C ((parts').pack s a z) := by
  refine Comp.lim (fun m => (parts').pack s (raise ((plan p).step m) a) z)
    (fun _ => h.pack_high s ca ha cz hz) ?_
  intro m _ hm _ v
  obtain ⟨D₀,hD⟩ := h.shadow v
  obtain ⟨a₀,ha₀,na⟩ := NearStd.of_compact (k := YY) (.const scales)
    (.of_forall (fun [_] => scales_compact)) (ha.ev v)
  obtain ⟨z₀,hz₀,nz⟩ := NearStd.of_compact (k := YY) (.const cubes)
    (.of_forall (fun [_] => cubes_compact)) (hz.ev v)
  let f : Hy (System → Scale × T → Rest) := fun D x => (D.parts d.r).pack s x.1 x.2
  have jet (x : Hy (Scale × T)) (hx : NearStd YY (a₀,z₀) x) :=
    (hD.jet 1 f (by unfold f; ustd [h.std]) hx (filter_all _ => fun _ t => by
      apply drop
      have t' := (t.of_le (show 1+1 ≤ 24 by decide)).plot d.r
      exact t'.pack s a₀ ¡ha₀ z₀ ¡hz₀)).jet
  let y : Hy (Scale × T) := (raise ((plan p).step m) a, z)
  have hy : Ev (‖y - (a,z)‖ ≤ (plan p).step m) :=
    filter_all _ => by
      have he := ¡((plan p).step_pos m).ev
      have he' := ¡((plan p).step_le_one m).ev
      obtain ⟨ha,hb⟩ := (¡(ha.ev v))
      rw [norm_sub_rev, Prod.norm_def]
      exact max_le (max_le (raise_single ⟨he,he'⟩ ha).2 (raise_single ⟨he,he'⟩ hb).2)
        (by change ‖z-z‖ ≤ _; rw [sub_self, norm_zero]; exact he.le)
  have tiny := tiny_change p (f D) (y := y) jet (na.prod nz)
    (fun g => (plan p).neglig_step hm (g.trans (.of_le (.of_forall (norm_nonneg _)) hy)))
  exact fun g => tiny (g.trans (.of_ev_eq (.of_forall (norm_sub_rev ..))))

lemma row (s : End) {t : Var ℝ} (ct : C t) {v : Var Side} (cv : C v) (b : Zone)
    {a : Var Scale} (ca : C a) (ha : Here W (a ∈ scales))
    {z : Var T} (cz : C z) (hz : Here W (z ∈ cubes)) :
    C (Make.row (parts') s t v b a z) := by
  have along : C (along (parts') b t z) := by
    cases b
    · have g := h.state cz.snd.fst (here_all (¿hz).2.1)
      have rev := ((Comp.ofNat (n := 2)).mul cz.snd.fst.fst.fst.fst).sub g.fst.fst.fst
      have half : C (2⁻¹ : Var ℝ) :=
        Comp.ofNat.inv (fun _ => separate p (.const 2) (.of_forall two_ne_zero))
      exact half.mul (rev.add cz.snd.snd.fst.fst.fst)
    · exact ct
    · exact (h.state cz.fst (here_all (¿hz).1)).fst.fst.fst
  have cp := h.pack s ca ha cz hz
  have trim {x : Var Offset} (cx : C x) : C (trim s b v x) := by
    cases s <;> cases b
    · exact .zero
    · exact (cx.fst.fst.fst.bp cv cx.fst.snd).pair cx.snd
    · exact cx
    · exact cx
    · exact (cx.fst.fst.fst.bp cx.fst.fst.snd cv).pair cx.snd
    · exact .zero
  exact (along.bp cp.fst.fst cp.fst.snd).pair (trim cp.snd)

lemma update (s : End) {t : Var ℝ} (ct : C t) {v : Var Side} (cv : C v)
    (hi : C (i : Var ℝ))
    {z : Var T} (cz : C z) (hz : Here W (z ∈ d.c.frame.domain i)) :
    C (Make.update (parts') d.r s t v i z) := by
  have ca : C (atRow d.r i) := (h.exp (int_sub_one hi)).pair (h.exp hi)
  have row b := h.row s ct cv b ca (here_all atRow_mem d.rates.rate i) cz
    (here_all domain_subset (¿hz))
  exact (Comp.ite (P := plan p) (flag_neg hi) (row .before)
    (.ite (flag_zero hi) (row .seam) (row .after))).congr (here_all by
      simp only [Make.update, zone]
      split_ifs <;> rfl)

/-! ### Evaluating the infinite recurrence -/

lemma path (s : End) {t : Var ℝ} (ct : C t) {v : Var Side} (cv : C v)
    (ht : Here W (‖t‖ ≤ 1)) (hv : Here W (‖v‖ ≤ 1)) :
    C (Make.path (parts') d.r s t v 0) :=
  Stencil.compute (plan p) ((h.std.map (fun d => d.c.frame)).mono yy_le.le)
    (.of_forall d.c.τgt) (.of_forall (cap_ok d.c)) (fun hi => compute_cap hi)
    (here_all (¿h.pass).ready.tests.good d.rates.rate s ¿ht ¿hv (Nat.zero_le _))
    (fun _ e _ hi _ cz hz => (h.mono e).update s (ct.mono e) (cv.mono e) hi cz hz)

lemma embed {x : Var BP} (cx : C x) (hx : Here W (‖x‖ ≤ 1)) :
    C (D.embed d.r x) := by
  have ht : Here W (‖x.1.1‖ ≤ 1) :=
    here_all (norm_fst_le _).trans ((norm_fst_le _).trans (¿hx))
  have cen : C (D.center d.r x.1.1 0) :=
    (h.path .stable cx.fst.fst .zero ht (here_all by simp)).fst
  have off (s : End) {v : Var Side} (cv : C v) (hv : Here W (‖v‖ ≤ 1)) :
      C (D.offset d.r s x.1.1 v 0) :=
    (h.path s cx.fst.fst cv ht hv).snd.congr
      (here_all by simp [System.offset, expn_zero])
  have p := off .stable cx.fst.snd (here_all
    (norm_snd_le _).trans ((norm_fst_le _).trans (¿hx)))
  have q := off .unstable cx.snd (here_all (norm_snd_le _).trans (¿hx))
  exact ((cen.pair .zero).add p).add q

lemma X {x : Var BP} (cx : C x) (hx : Here W (‖x‖ ≤ d.R)) :
    C (d.X D x) :=
  (h.embed cx (here_all (¿hx).trans d.R1.le)).fst

lemma gauge {x : Var BP} (cx : C x) (hx : Here W (‖x‖ ≤ d.S)) :
    C (d.gauge D x) :=
  (h.embed cx (here_all (¿hx).trans (d.fits.trans d.R1).le)).snd

/-! ### Reading the disk -/

omit h [Session] in
private lemma resid {X : BP → BP} {R : ℝ} (hd : Disk X R) {y : BP}
    (hy : ‖y‖ ≤ R/4) {v : BP} (hv : ‖v‖ ≤ R) :
    ‖v - readDisk X R y‖ ≤ 2 * ‖X v - y‖ ∧ ‖X v - y‖ ≤ 2 * ‖v - readDisk X R y‖ := by
  obtain ⟨hx,e⟩ := hd.read hy
  have up := hd.shift hv hx.le
  have dn := hd.bound hv hx.le
  rw [e] at dn up
  refine ⟨dn, (norm_le_norm_sub_add _ (v - readDisk X R y)).trans ?_⟩
  linarith only [up, norm_nonneg (v - readDisk X R y)]

lemma back {y : Var BP} (cy : C y) (hy : Here W (‖y‖ ≤ d.R/4)) :
    C (d.back D y) := by
  have hx : Here W (‖d.back D y‖ ≤ d.R) :=
    here_all ((¿h.pass).disk.read (¿hy)).1.le
  have hR : Ev (0 < d.R) := .of_forall (d.pos.trans d.fits)
  refine Comp.of_residual (plan p) ?_ (fun x => ‖x‖ ≤ d.R) (clip d.R)
    (fun x => d.X D x - y)
    (here_all fun x => (clip_ok ¡hR x).1) ?_ ?_ ?_ ?_
  · intro _ a
    exact (.of_le (.of_forall (norm_nonneg _))
      ((hx.ev a).mono fun h => h.trans d.R1.le))
  · intro V e x cx
    have hr := h.std.map Deck.R
    exact compute_clip (dyed hr (.of_forall d.code)) d.R (hr.mono yy_le.le)
      hR (here_all le_rfl) cx
  · intro V e x cx hx
    exact ((h.mono e).X cx hx).sub (cy.mono e)
  · intro _ a v near
    have he : Ev (‖clip d.R v - d.back D y‖ ≤ 2 * ‖v - d.back D y‖) :=
      filter_all _ => (clip_ok ¡hR v).2 _ ¡(hx.ev a)
    ugrow [he,near]
  · intro _ a v hv
    have he : Ev (‖v - d.back D y‖ ≤ 2 * ‖d.X D v - y‖ ∧
        ‖d.X D v - y‖ ≤ 2 * ‖v - d.back D y‖) :=
      filter_all _ => resid (¡(h.pass.ev a)).disk ¡(hy.ev a) ¡hv
    constructor
    · intro near
      ugrow [he.right,near]
    · intro near
      ugrow [he.left,near]

lemma step {x : Var BP} (cx : C x) (hx : Here W (‖x‖ ≤ d.S)) :
    C (d.step D x) := by
  have cy := h.X cx (here_all (¿hx).trans d.fits.le)
  have cf := h.field .rfl _ cy (here_all
    ((¿h.pass).tests ¿hx).small.le.trans (by linarith only [d.R1]))
  exact h.back cf.fst (here_all ((¿h.pass).tests ¿hx).returns.le)

end Network
end Make

/-! # From local access to a datum, to chart data -/

namespace Make

variable {W : Work}

/-! ## Using stamped zoom parameters -/

namespace Ink

section
variable {P : Plan}

lemma read_page {x : Var Phase} (cx : Comp P W x) : Comp P W (page x) := by
  apply Comp.pi_fixed
  rintro (i | i)
  · refine Fin.cases ?_ (fun j => ?_) i
    · exact cx.fst.fst
    · exact cx.fst.snd.app j
  · exact cx.snd.app i

lemma of_page {x : Var Phase} (cx : Comp P W (page x)) : Comp P W x := by
  have ha : Comp P W x.1.1 := cx.app (.inl 0)
  have hp : Comp P W x.1.2 := .pi_fixed fun j => cx.app (.inl j.succ)
  have hq : Comp P W x.2 := .pi_fixed fun i => cx.app (.inr i)
  exact (ha.pair hp).pair hq

lemma read_desk {u : Var BP} (cu : Comp P W u) : Comp P W (desk u) :=
  read_page ((cu.fst.fst.pair cu.fst.snd.side_vec).pair cu.snd.side_vec)

lemma of_desk {u : Var BP} (cu : Comp P W (desk u)) : Comp P W u := by
  have hx : Comp P W ((u.1.1, u.1.2.ofLp), u.2.ofLp) := of_page cu
  exact hx.fst.fst.bp hx.fst.snd.side_mk hx.snd.side_mk

end

lemma use_dye [Session] {p : Precision} {ι E F : Type} [DecidableEq ι] [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : E ≃L[ℝ] (ι → ℝ)} {b : F ≃L[ℝ] (ι → ℝ)} {L : Hy (E →L[ℝ] F)}
    (s : Std YY L) (h : Ev (Dye a b L))
    {x : Var E} (cx : Comp (plan p) W (a x)) :
    Comp (plan p) W (b (L x)) := by
  refine (Comp.sum Finset.univ (fun j => a x j • b (L (a.symm (Pi.single j 1)))) ?_).congr
    (here_all by
      simpa only [map_sum, map_smul] using congr_arg b (expand a L x))
  exact fun j _ => (cx.app j).smul (.pi_fixed fun i => dyed (by ustd [s]) (h.mono fun h => h i j))

end Ink

namespace Scope

lemma dχ (x : ℝ) :
    deriv χ x =
      (x^2 - 6 + x * (2 * x)) * Real.smoothTransition (x^2 - 1) +
        x * (x^2 - 6) * (deriv Real.smoothTransition (x^2 - 1) * (2*x)) := by
  have h := hasDerivAt_pow 2 x
  have t : DifferentiableAt ℝ Real.smoothTransition (x^2 - 1) :=
    (Real.smoothTransition.contDiffAt (n := 1)).differentiableAt (by decide)
  simpa using!
    (((hasDerivAt_id x).mul (h.sub_const 6)).mul (t.hasDerivAt.comp x (h.sub_const 1))).deriv

lemma barrier {P : Plan} {x : Var ℝ} (cx : Comp P W x) :
    Comp P W (χ x) ∧ Comp P W (deriv χ x) := by
  have a := (cx.pow 2).sub Comp.one
  have b := (cx.pow 2).sub (Comp.ofNat (n := 6))
  have c := (Comp.ofNat (n := 2)).mul cx
  refine ⟨(cx.mul b).mul a.smoothTransition, ?_⟩
  exact (((b.add (cx.mul c)).mul a.smoothTransition).add
    ((cx.mul b).mul (a.deriv_transition.mul c))).congr (here_all (dχ _).symm)

end Scope

/-! ## Data access assumption -/

variable [DialRecipe] [Session]

namespace Recipe

open Ink

/-- Access at the level of input data for a recipe. -/
structure Run (p : Precision) (W : Work) (r : Hy Recipe) (G : Var Datum) : Prop where
  std : Std YY r
  stamp : Ev (Stamp r.b.p.s)
  dial : Ev (DialRecipe.ready r.q)
  ok : Here W (r.Admits G)
  shadow : ∀ [Point], Active W → ∃ D₀ : Hy System, NearSystem D₀ (r.b.p.D G) ∧ Ev (r.Tests D₀)
  datum : ∀ ⦃V⦄, V ⊒[CPU.model] W → ∀ x : Var Phase, Comp (plan p) V x →
    Here V (x ∈ r.kit.input) → Comp (plan p) V (G x)

namespace Run
open SmoothBranching.Extensions

variable {p : Precision} {r : Hy Recipe} {G : Var Datum}
    (h : Run p W r G)

local notation "C" => Comp (plan p) W
local notation "D" => r.b.p.D G
local notation "s" => r.b.p.s

include h

lemma mono {V} (e : V ⊒[CPU.model] W) : Run p V r G :=
  ⟨h.std, h.stamp, h.dial, h.ok.mono e, fun a => h.shadow (a.up e),
    fun _ u => h.datum (u.trans e)⟩

lemma x : C (s).x :=
  of_page (.pi_fixed fun i => dyed (by ustd [h.std]) (h.stamp.mono (·.x i)))

lemma size : C (s).size :=
  dyed (by ustd [h.std]) (h.stamp.mono Stamp.size)

lemma β : C (s).β :=
  dyed (by ustd [h.std]) (h.stamp.mono Stamp.β)

lemma e {u : Var BP} (cu : C u) : C ((s).e u) :=
  of_page (use_dye (by ustd [h.std]) (h.stamp.mono Stamp.e) (read_desk cu))

lemma inv {x : Var Phase} (cx : C x) : C ((s).e.symm x) :=
  of_desk (use_dye (by ustd [h.std]) (h.stamp.mono fun h => inverse h.e) (read_page cx))

lemma H {x : Var Side} (cx : C x) : C ((s).H x) :=
  (use_dye (by ustd [h.std]) (h.stamp.mono Stamp.H) cx.side_vec).side_mk

lemma phys {u : Var BP} (cu : C u) : C ((s).phys u) :=
  h.x.add (h.size.smul (h.e cu))

lemma zoom {x : Var Phase} (cx : C x) : C ((s).zoom x) :=
  h.inv ((h.size.inv (fun _ => separate p (.refl (by ustd [h.std]))
    (.of_forall r.b.p.pos.ne'))).smul (cx.sub h.x))

lemma form {u : Var BP} (cu : C u) : C ((s).centerForm u) := by
  have v := h.e cu
  exact v.fst.fst.sub (h.x.snd.dot v.fst.snd)

lemma level : C (s).level := h.form Comp.one.hb_axis

lemma volt {u : Var BP} (cu : C u) : C ((s).volt u) := by
  have z := h.level.inv (fun a => separate p (.refl (by ustd [h.std]))
    ((h.ok.ev a).mono fun h => h.stage.seed.light.level.ne'))
  exact z.mul (h.form cu)

lemma kick {u : Var BP} (cu : C u) : C ((s).kick u) := by
  have v := h.e cu
  obtain ⟨f,g⟩ := Scope.barrier (h.volt cu)
  exact h.inv (((v.fst.fst.add ((h.level.mul h.β).mul f)).pair v.fst.snd).pair
    ((Comp.one.add (h.β.mul g)).smul v.snd))

lemma F {u : Var BP} (cu : C u) (hu : Here W (‖u‖ ≤ 4)) : C ((D).F u) := by
  have hu' : Here W (‖u‖ ≤ 5) := here_all (¿hu).trans (by norm_num)
  have g := h.datum .rfl _ (h.phys cu) (here_all ⟨u, ¿hu', rfl⟩)
  have raw : C ((s).raw G u) :=
    ((h.zoom g.fst).pair g.snd).congr (here_all ((s).raw_eq ¿hu').symm)
  exact (h.kick raw.fst).pair raw.snd

lemma tests : Here W (r.Tests D) := here_all (¿h.ok).tests

lemma network : Network p W r.b.p.d D :=
  ⟨by ustd [h.std], here_all (¿h.tests).tuned.pass, fun a => by
    obtain ⟨D₀,hD,_⟩ := h.shadow a
    exact ⟨D₀,hD⟩,
    fun _ e _ => (h.mono e).F, fun _ e _ => (h.mono e).H⟩

/-! ## Normalization

Longitudinal derivatives by finite differences. Any point in the
selector interval has a shadow in that interval, thus away from the
boundary of the longitudinal domain. So we can take local samples,
and also get quantitative regularity and nonvanishing from plot
results. This allows solving for the anchor (a well-conditioned root
problem for the derivative).
-/

omit h [Session] [DialRecipe] in
lemma low (r : Recipe) : 0 + 22 ≤ r.b.p.d.c.k := r.depth ▸ by omega

omit h [Session] [DialRecipe] in
lemma varies {r : Recipe} {l} {D₀} (h : r.Tests D₀) (t : Approaches l D₀)
    {a : ℝ} (ha : a ∈ r.b.s.domain) :
    TendsCAt 3 l r.b.p.d.core (r.b.p.d.core D₀) a := by
  have hu : ‖axis a‖ ≤ r.b.p.d.S := by rw [norm_axis]; exact (r.b.fits a ha).le
  have z := drop (h.tuned.pass.variation_step (m := 0) t (low r) hu)
  exact (axisL.contDiff.contDiffAt.tendsCAt.andThen z).fst.fst.of_le (by decide)

lemma dom {a : Hy ℝ} (ha : Ev (a ∈ r.b.s.domain)) :
    ∃ a₀ : Hy ℝ, Ev (a₀ ∈ r.b.s.domain) ∧ NearStd YY a₀ a :=
  NearStd.of_compact (by ustd [h.std]) (.of_forall (fun [_] => isCompact_Icc)) ha

lemma core_jet [Point] (i : Active W) {a : Hy ℝ} (ha : Ev (a ∈ r.b.s.domain)) {y : Hy ℝ}
    (tiny : y ≺[Budget.level CPU.model.stage] 1) :
    Ev (‖axis (a+y)‖ ≤ r.b.p.d.S) ∧ JetAt (plan p).poly 3 1 (r.b.p.d.core D) (a+y) := by
  obtain ⟨a₀,ha₀,n⟩ := h.dom ha
  have nx : NearStd YY a₀ (a+y) := drift_stage n (by ugrow [tiny])
  obtain ⟨D₀,hD,t⟩ := h.shadow i
  constructor
  · exact nx.ev (h.std.map (fun r x => ‖axis x‖ ≤ r.b.p.d.S)) (filter_all _ => by
      simp only [norm_axis]
      exact continuous_abs.continuousAt.eventually (ge_mem_nhds (r.b.fits a₀ ¡ha₀)))
  · exact (hD.jet 3 r.b.p.d.core (by ustd [h.std]) nx
      (filter_all _ => fun _ l => varies ¡t l ¡ha₀)).jet.mono_budget (yy_poly p)

lemma core_deriv {a : Var ℝ} (ca : C a) (ha : Here W (a ∈ r.b.s.domain)) (n : ℕ) (hn : n ≤ 2) :
    C (iteratedDeriv n (r.b.p.d.core D) a) :=
  Comp.iteratedDeriv_std _ (.const n)
    (fun i _ hy => (h.core_jet i (ha.ev i) hy).2.of_le (.of_forall (Nat.succ_le_succ hn)))
    (fun _ cy hy => (h.network.step (ca.add cy).hb_axis
      (.of fun i => (h.core_jet i (ha.ev i) (hy i)).1)).fst.fst)

lemma slope {a : Var ℝ} (ca : C a) (ha : Here W (a ∈ r.b.s.domain)) :
    C (r.b.slope D a) :=
  (h.core_deriv ca ha 1 (by decide)).congr (here_all congrFun iteratedDeriv_one a)

lemma bends [Point] (i : Active W) {a : Hy ℝ} (ha : Ev (a ∈ r.b.s.domain)) :
    deriv (r.b.slope D) a ≐[(plan p).poly] 1 := by
  obtain ⟨D₀,hD,t⟩ := h.shadow i
  obtain ⟨a₀,ha₀,n⟩ := h.dom ha
  have nn := (hD.jet 0 (fun d => deriv (r.b.slope d)) (by ustd [h.std]) n
    (filter_all _ => fun _ l =>
      variation_deriv (variation_deriv (varies ¡t l ¡ha₀) (n := 1) (by decide)) (by decide))).value
  have z := nn.order_one (filter_all _ => ((¡t).tuned.locked.1 a₀ ¡ha₀).ne)
  exact ⟨z.1.mono (yy_poly p), z.2.mono (yy_poly p)⟩

lemma anchor_mem : Here W (r.b.anchor D ∈ r.b.s.domain) :=
  here_all (¿h.tests).tuned.locked.mem

lemma anchor : C (r.b.anchor D) :=
  Comp.of_image
    (.rat_std ((h.std.map (·.b.s.a)).mono yy_le.le))
    (.rat_std ((h.std.map (·.b.s.b)).mono yy_le.le))
    (r.b.slope D) (deriv (r.b.slope D))
    (here_all fun x hx =>
      (differentiableAt_of_deriv_ne_zero ((¿h.tests).tuned.locked.1 x hx).ne).hasDerivAt)
    (fun i _ => h.bends i)
    (fun _ e _ => (h.mono e).slope)
    h.anchor_mem
    (Comp.one.congr (here_all (¿h.tests).tuned.locked.mark.2.symm))

lemma bend : C (deriv (r.b.slope D) (r.b.anchor D)) :=
  (h.core_deriv h.anchor h.anchor_mem (1+1) le_rfl).congr (here_all by
    dsimp only
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    rfl)

lemma scales : C (r.b.scale D) ∧ C ((r.b.scale D)⁻¹) := by
  have a : C (-2 : Var ℝ) := Comp.ofNat.neg
  refine ⟨a.div h.bend (fun i => (h.bends i (h.anchor_mem.ev i)).2), ?_⟩
  exact (h.bend.div a (fun _ => separate p (.const _) (.of_forall (by norm_num)))).congr
    (here_all (inv_div ..).symm)

lemma N {u : Var BP} (cu : C u) : C (r.b.N D u) :=
  h.anchor.hb_axis.add (h.scales.1.smul cu)

lemma undo {u : Var BP} (cu : C u) : C (r.b.W D u) :=
  h.scales.2.smul (cu.sub h.anchor.hb_axis)

lemma fits {u : Var BP} (hu : Here W (‖u‖ ≤ r.outer)) :
    Here W (‖r.b.N D u‖ ≤ r.b.p.d.S) :=
  here_all ((¿h.tests).fits ¿hu).le

lemma step {u : Var BP} (cu : C u) (hu : Here W (‖u‖ ≤ r.outer)) : C (r.b.step D u) :=
  h.undo (h.network.step (h.N cu) (h.fits hu))

/-! ## Exponent -/

def transverse (r : Recipe) (d : System) (q : Side) := (r.b.step d (bp 0 0 q)).2

omit h [Session] [DialRecipe] in
lemma transverse_varies {r : Recipe} {l} {D₀} (h : r.Tests D₀) (t : Approaches l D₀) :
    TendsCAt 2 l (transverse r) (transverse r D₀) 0 := by
  have z := drop (h.tuned.vary_step (m := 0) t (low r) h.tuned.zero.le)
  exact (((tendsCAt_fixed (c := ((0,0) : ℝ × Side))).prodMk tendsCAt_id).andThen
    (z.of_le (by decide))).snd

lemma block_near [Point] (i : Active W) :
    1 ≲[(plan p).poly] |(r.chart D).blocks.2.det| := by
  obtain ⟨D₀,hD,t⟩ := h.shadow i
  have n : NearStd YY (r.chart D₀).blocks.2 (r.chart D).blocks.2 :=
    (hD.jet 0 (fun d => fderiv ℝ (transverse r d)) (by ustd [h.std]) (.const 0)
      (filter_all _ => fun _ l => (transverse_varies ¡t l).fderiv_right (by decide))).value
  exact separate p (n.map_const ContinuousLinearMap.continuous_det.abs)
    (filter_all _ => abs_ne_zero.mpr (¡t).blocks.1.unstable_det)

omit h [Session] [DialRecipe] in
lemma outer_pos (r : Recipe) : 0 < r.outer := r.dial.pos.trans r.larger

lemma block {v : Var Side} (cv : C v) : C ((r.chart D).blocks.2 v) := by
  refine Comp.fderiv (x := 0) (transverse r D) cv ?_ ?_
  · intro _ i y hy
    obtain ⟨D₀,hD,t⟩ := h.shadow i
    exact (hD.jet 2 (transverse r) (by ustd [h.std]) (drift_stage (.const 0) hy)
      (filter_all _ => fun _ l => transverse_varies ¡t l)).jet.mono_budget (yy_poly p)
  · intro y cy hy
    refine (h.step (Comp.zero.bp .zero (.add .zero cy)) (.of fun i => ?_)).snd
    exact (drift_stage (.const 0) (hy i)).ev
      (h.std.map (fun r q => ‖bp 0 0 q‖ ≤ r.outer))
      (.of_forall (fun [_] => by
        have c : Continuous (fun q => bp 0 0 q) := continuous_const.prodMk continuous_id'
        exact c.norm.continuousAt.eventually
          (ge_mem_nhds (by change ‖(0:BP)‖ < _; simpa using outer_pos r))))

lemma det : C (r.chart D).blocks.2.det := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have cv (j : Fin 2) : C (b j) := by
    refine Comp.of_side fun i => ?_
    by_cases hij : i = j
    · exact Comp.one.congr (here_all by simp [b,hij])
    · exact Comp.zero.congr (here_all by simp [b,hij])
  have hA : C (LinearMap.toMatrix b b (r.chart D).blocks.2.toLinearMap) :=
    .matrix_fixed fun i j => ((h.block (cv j)).side_apply i).congr
      (here_all by simp [LinearMap.toMatrix_apply, b])
  exact hA.det.congr (here_all LinearMap.det_toMatrix ..)

lemma exponent : C (r.chart D).exponent :=
  (h.det.abs.log (fun i => h.block_near i)).div .ofNat
    (fun _ => separate p (.const 2) (.of_forall two_ne_zero))

/-! ## Access -/

lemma f {a : Var ℝ} (ca : C a) (ha : Here W (|a| ≤ r.outer)) : C (r.b.f D a) :=
  (h.step ca.hb_axis (here_all (norm_axis _).trans_le ¿ha)).fst.fst

lemma access [DialExecAPI] : Chart.Access p W r.win (r.kit.chart G) where
  coords cx hx := h.undo (h.network.back (h.zoom cx) (here_all le_of_lt (¿hx)))
  ray cx hx := h.phys (h.network.X (h.N cx)
    (here_all (¿(h.fits hx)).trans r.b.p.d.fits.le))
  gauge cx hx := h.network.gauge (h.N cx) (h.fits hx)
  step cx hx := h.step cx (here_all (¿hx).trans r.larger.le)
  d := h.f .zero (here_all (abs_zero).trans_le (outer_pos r).le)
  exponent := h.exponent
  clock σ {δ} hd {_} ca ha := by
    have pos : Here W (0 < δ) := here_all
      pos_of_mul_pos_right (zero_lt_one.trans_le (¿hd.large)) (by positivity)
    exact DialExecAPI.compute (h.std.map Recipe.q) h.dial (here_all (¿h.tests).clock)
      (fun _ e _ cx hx => (h.mono e).f cx (here_all (abs_le.mpr (¿hx)).trans r.lt.le))
      σ hd.comp ca
      (here_all ⟨⟨(¿pos).le, ¿hd.small⟩, ¿ha, .inl (¿pos).ne'⟩) hd.large

end Run
end Recipe
end Make

/-! # The station request

Here we process the geometric inputs and outputs. The return input
is on a compact set fixed by the station; readers are accessed
locally. The reference-metric convergence hypotheses keep us in the
regular regime, allowing the short ray and spin computations.
-/

namespace Make

open Bichar hiding Phase

/-! ## Seam chart computations -/

namespace OnFace

open Seam

variable {W : Work} {P : Plan}

def split (f : Face) := Cut.front f.1 f.2

lemma fixed {α : Type} [Finite α] (x : Hy α) : ∃ a : α, Ev (x = a) :=
  std_zero_iff.mp ((Std.const univ).of_mem_finite (.of_forall finite_univ) (.of_forall trivial))

lemma both {x : Var (V 3)} {y : Var Cut.Pos} (cx : Comp P W x) (cy : Comp P W y)
    (f : Hy Face) : Comp P W (split f x) ∧ Comp P W ((split f).symm y) := by
  obtain ⟨⟨i,b⟩,e⟩ := fixed f
  have p : Comp P W (Cut.front i false x) :=
    let v : Var (V 3) := fun j => x ((Equiv.swap 0 i).symm j)
    have cv : Comp P W v := .pi_fixed fun j => cx.app _
    have cg : Comp P W ((txCLE 2).symm v) :=
      (cv.app 0).pair (.pi_fixed fun j => cv.app (Fin.succ j))
    cg.congr (here_all by
      dsimp only
      apply (Cut.front i false).symm.injective
      rw [ContinuousLinearEquiv.symm_apply_apply]
      ext j
      rw [Cut.front_false]
      change txCLE 2 ((txCLE 2).symm v) _ = _
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact congr_arg _ (Equiv.symm_apply_apply ..))
  have z : Comp P W (tx y.1 y.2) :=
    .pi_fixed fun j => Fin.cases cy.fst (fun k => cy.snd.app k) j
  have q : Comp P W ((Cut.front i false).symm y) :=
    .pi_fixed fun j => z.app (Equiv.swap 0 i j)
  have pq : Comp P W (Cut.front i b x) ∧ Comp P W ((Cut.front i b).symm y) := by
    cases b
    · exact ⟨p, q⟩
    · exact ⟨p.neg, q.neg.congr (here_all (Cut.front_true i y).symm)⟩
  exact ⟨pq.1.congr (here_all by dsimp only; rw [¡e]; rfl),
    pq.2.congr (here_all by dsimp only; rw [¡e]; rfl)⟩

lemma ofChart {x : Var Phase} (cx : Comp P W x) (f : Hy Face) :
    Comp P W ((cut f).ofChart x) := by
  have ca : Comp P W ((cut f).space x.1) :=
    (both .zero cx.fst f).2.add .zero
  refine ca.pair (.pi_fixed fun i => ?_)
  have v := (both (Spin.comp_single i (.one (P := P) (W := W))) .zero f).1
  exact (v.fst.sub (cx.snd.dot v.snd)).congr (here_all by
    dsimp only [Seam.cut]
    rw [Cut.d_affine_coord]
    rfl)

lemma axis (f : Face) (e : Bichar.Phase) :
    |(cut f).omega e| = |e.2 f.1| := by
  rw [Seam.cut, Cut.omega_affine]
  cases f.2 <;> simp [Cut.front_true, Cut.front_axis]

lemma rad_low (f : Face) (x : Phase) : 1 ≤ rad ((cut f).ofChart x).2 := by
  rw [← abs_one, ← (there f x).omega, axis]
  exact (norm_le_pi_norm ..).trans (norm_le_rad _)

lemma pilot [Session] [ExecRayAPI] {p : Precision} {x : Var Phase}
    (cx : Comp (plan p) W x) (f : Hy Face) :
    Comp (plan p) W (Seam.pilot f x) := by
  have a := ofChart cx f
  exact a.fst.pair (((comp_rad a.snd).inv
    (fun _ => .of_le (.of_forall zero_le_one) (.of_forall (rad_low f x)))).smul a.snd)

lemma chart {x : Var Bichar.Phase} (cx : Comp P W x) (f : Hy Face)
    (sep : ∀ [Point], Active W → 1 ≲[P.poly] (cut f).omega x) :
    Comp P W ((cut f).chart x) := by
  have a : Comp P W ((cut f).coord x.1) := (both (cx.fst.sub .zero) .zero f).1
  have b {v : Var Cut.Pos} (cv : Comp P W v) :
      Comp P W (x.2 ⬝ᵥ fderiv ℝ (cut f).space ((cut f).coord x.1) v) :=
    (cx.snd.dot (both .zero cv f).2).congr (here_all by
      dsimp only [Seam.cut]
      rw [Cut.d_affine_space]
      rfl)
  exact a.pair (.pi_fixed fun i =>
    (b (.pair .zero (Spin.comp_single i .one))).neg.div (b (.pair .one .zero)) sep)

end OnFace

namespace Station

/-! ## Using regularity and scenery at the station -/

/-- For applying plot results near a reference metric, fixed station. -/
structure Basis (s : Station) (U : Set (V 4)) (g₀ : Met) (l : Filter Met) : Prop where
  pass : s.Pass g₀
  depth : 2 ≤ s.r.n
  keep : s.d.keep ⊆ U
  limit : MetLimit 70 g₀ U l id

abbrev system (s : Station) (g : Met) : System := s.r.b.p.D (s.data g)

namespace Basis
variable {s : Station} {U : Set (V 4)} {g₀ : Met} {l : Filter Met}
    (h : Basis s U g₀ l)
include h

local notation "zero" => (0 : ℝ)
local notation "here₀" => s.cell g₀

lemma plot {n : ℕ∞ω} (hn : n ≤ 70) (z) (hz : z ∈ U) :
    PlotAt n l (fun g _ => g) (fun _ => g₀) (zero,z) := by
  have hs : Tendsto Prod.snd (𝓝 (zero,z)) (𝓝 z) := continuous_snd.tendsto _
  refine (plotAt_of_sliced (tendsCAt_snd.andThen (h.limit.metric z hz))
    (by decide) ?_ ?_).of_le hn
  · exact (hs.eventually (h.limit.op.mem_nhds hz)).mono fun _ => h.limit.sliced _
  · exact (tendsto_fst.prodMk (hs.comp tendsto_snd)).eventually (h.limit.eventually_sliced z hz)

lemma on_keep {n : ℕ∞ω} (hn : n ≤ 70) (z) (hz : z ∈ s.d.keep) :
    PlotAt n l (fun g _ => g) (fun _ => g₀) (zero,z) := h.plot hn z (h.keep hz)

lemma persists : ∀ᶠ g in l, s.Pass g :=
  (tendsto_id.prodMk tendsto_const_nhds).eventually (h.pass.persists (h.on_keep (by decide)))

lemma cells :
    TendsCellAt 1 l (fun g _ => s.cell g) (fun _ => here₀) zero :=
  ((s.works h.depth).plot (G₀ := fun _ => g₀) (e := zero) (m := 1)
    (by decide) h.pass (h.on_keep (by decide))).2.2

lemma dir {u} (hu : ‖u‖ ≤ s.r.outer) :
    TendsCAt 1 l (fun g => (s.cell g).dir) (here₀).dir u :=
  drop ((cellVar h.cells).dir hu)

lemma observe {σ a} (ha : Address.Good a (here₀) s.d.p g₀ σ)
    (hw : a.within (here₀) s.d.p g₀ σ U) :
    TendsCAt 1 l (fun g => Address.observe (s.cell g) s.d.p g σ a.i)
      (Address.observe (here₀) s.d.p g₀ σ a.i) a.x := by
  apply drop
  exact (Address.variation h.cells le_rfl h.pass.valid (h.plot (by decide)) ha
    (by rwa [h.limit.op.interior_eq])).event

lemma readout {σ b z} (hb : Reader.Pass b (here₀) s.d.p g₀ σ z)
    (hw : b.within (here₀) s.d.p g₀ σ U) :
    (∀ᶠ y in l ×ˢ 𝓝 z, b.Pass (s.cell y.1) s.d.p y.1 σ y.2) ∧
      TendsCAt 1 l (fun g y => (b.address (s.cell g) s.d.p g σ y).x)
        (fun y => (b.address (here₀) s.d.p g₀ σ y).x) z := by
  have p := Reader.variation h.cells le_rfl h.pass.valid (h.plot (by decide)) hb
    (by rwa [h.limit.op.interior_eq])
  exact ⟨(tendsto_fst.prodMk (tendsto_const_nhds.prodMk_nhds tendsto_snd)).eventually p.pass,
    drop p.x⟩

lemma twist {x} (hx : x ∈ s.r.kit.input) :
    TendsCAt 1 l s.d.twist (s.d.twist g₀) x :=
  drop ((h.pass.safe x hx).variation le_rfl (by decide) (h.on_keep (by decide))).2.1

omit h in
lemma mapped {I E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ∞ω} {a : Met → I} {f : I → E → F} {b x}
    (t : TendsCAt n l (fun g => f (a g)) b x) :
    TendsCAt n (l.map a) f b x := by
  refine ⟨t.contDiffAt, ?_, ?_⟩
  · intro k hk hf
    rw [← Filter.map_id (f := 𝓝 x), Filter.prod_map_map_eq, eventually_map]
    exact t.eventually_contDiffAt hk hf
  · intro k hk
    rw [← Filter.map_id (f := 𝓝 x), Filter.prod_map_map_eq, tendsto_map'_iff]
    exact t.tendsto_jet k hk

lemma approach : Approaches (l.map s.system) (s.system g₀) := by
  have t : Motion 24 l (fun g _ => s.system g) (fun _ => s.system g₀) zero :=
    Stage.motion _ (F := fun g _ => s.data g) (F₀ := fun _ => s.data g₀)
      h.pass.kit.stage fun x hx =>
        ((h.pass.safe x hx).variation (by decide) (by decide) (h.on_keep (by decide))).1
  exact ⟨fun x hx => mapped (t.step x hx), mapped t.block⟩

end Basis

variable {s : Hy Station} {U : Hy (Set (V 4))} {g₀ : Hy Met}
local notation "cell₀" => s.cell g₀
local notation "P" => s.d.p

structure Anchored (s : Hy Station) (U : Hy (Set (V 4))) (g₀ : Hy Met) : Prop where
  std : Std YY s
  ref : Std YY g₀
  pass₀ : Ev (s.Pass g₀)
  keep : Ev (s.d.keep ⊆ U)
  depth : Ev (2 ≤ s.r.n)

/-- In proximity to standard station data (no computability yet). -/
structure Visit (s : Hy Station) (U : Hy (Set (V 4))) (g₀ g : Hy Met) : Prop
    extends Anchored s U g₀ where
  scenery : Scenery 70 g₀ U g

/-- Comparison for querying metric/patch data at a cut encounter. -/
def Stop (s : Hy Station) (U : Hy (Set (V 4))) (t : Hy ℝ) (y : Hy Bichar.Phase) : Prop :=
  ∃ t₀ : Hy ℝ, ∃ y₀ : Hy Bichar.Phase, NearStd YY t₀ t ∧ NearStd YY y₀ y ∧
    Ev (tx t₀ y₀.1 ∈ U) ∧ Ev (s.d.cut.Valid y₀)

/-- Tight and through the region, as required for execution. -/
abbrev Trip (U : Hy (Set (V 4))) (g : Hy Met) (t : Hy ℝ) (y : Hy Bichar.Phase) (t' : Hy ℝ) :=
  RayTight g t y t' ∧ ∀ z : Hy (V 4), RayTube g t y t' z →
    Ev (z ∈ U) ∧ ‖z‖ ≲[Budget.level YY] 1

namespace Visit

variable {g : Hy Met} (h : Visit s U g₀ g)

include h

lemma basis : ∃ l : Hy (Filter Met), InHalo YY l g ∧ Ev (Basis s U g₀ l) := by
  obtain ⟨l,n,t⟩ := h.scenery.limit
  exact ⟨l,n, filter_all _ => ⟨¡h.pass₀, ¡h.depth, ¡h.keep, ¡t⟩⟩

lemma pass : Ev (s.Pass g) := by
  obtain ⟨l,n,t⟩ := h.basis
  exact n.ev (h.std.map Pass) (t.mono Basis.persists)

lemma system_near : NearSystem (s.system g₀) (s.system g) := by
  obtain ⟨l,n,t⟩ := h.basis
  exact ⟨by ustd [h.std, h.ref], _, n.map (h.std.map system), t.mono Basis.approach⟩

lemma jet {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Hy (Met → E → F)) (hf : Std YY f) {x₀ x : Hy E} (hx : NearStd YY x₀ x)
    (t : Ev (∀ l, Basis s U g₀ l → TendsCAt 1 l f (f g₀) x₀)) :
    NearStdJet YY 1 (f g₀) x₀ (f g) x := by
  obtain ⟨l,n,d⟩ := h.basis
  exact n.nearJet (.const 1) hf (hf.app h.ref) hx (filter_all _ => (¡t) l ¡d)

/-! ### Stops near the cut -/

section
variable {t : Hy ℝ} {y : Hy Bichar.Phase}

lemma query (hstop : Stop s U t y) :
    Ev (tx t y.1 ∈ U) ∧ ‖tx t y.1‖ ≲[Budget.level YY] 1 := by
  obtain ⟨t₀,y₀,nt,ny,mem,-⟩ := hstop
  have nz := (nt.prod ny.fst).map_const (txCLE 3).continuous
  exact ⟨h.scenery.mem mem nz, nz.bound_norm⟩

lemma patch (hstop : Stop s U t y) {k : Fin 3} (hk : Ev (s.d.face.1 = k)) :
    Spin.SafePatch k (g (tx t y.1)) y.2 := by
  obtain ⟨t₀,y₀,nt,ny,mem,valid⟩ := hstop
  obtain ⟨l,_,hb⟩ := h.basis
  have nz := (nt.prod ny.fst).map_const (txCLE 3).continuous
  refine ⟨_, ?_, (h.scenery.metric mem nz).value.prod ny.snd⟩
  exact filter_all _ => ⟨(¡hb).limit.sliced _ ¡mem, ¡hk ▸ Seam.axis_ne ¡valid⟩

lemma omega (hstop : Stop s U t y) :
    1 ≲[Budget.level YY] s.d.cut.omega y := by
  obtain ⟨t₀,y₀,-,ny,-,valid⟩ := hstop
  have n := ny.map (h.std.map fun s => s.d.cut.omega)
    (valid.mono fun v => v.here.cd_omega.continuousAt)
  exact (n.order_one (valid.mono fun v => v.pos.ne')).2

end

lemma return_trip [ShortRayAPI] {x : Hy Phase} (hx : Ev (x ∈ s.r.kit.input)) :
    Trip U g 0 (s.d.enter x) P ∧ Stop s U 0 (s.d.enter x) ∧ Stop s U P (s.d.leave g x) ∧
      1 ≲[Budget.level YY] test s.q (s.d.twist g x) := by
  obtain ⟨x₀,h₀,nx⟩ := NearStd.of_compact (h.std.map fun s => s.r.kit.input)
    (.of_forall (fun [_] => s.r.works.input)) hx
  have safe : Ev (s.d.Safe s.q g₀ x₀) := filter_all _ => (¡h.pass₀).safe x₀ ¡h₀
  have through : Ev (Through g₀ U 0 (s.d.enter x₀) P) :=
    filter_all _ => (¡safe).1.1.mono (interior_subset.trans ¡h.keep)
  have ny := nx.map (h.std.map fun s => s.d.enter)
    (.of_forall fun [_] => (Seam.cd_pilot (n := 1) _ _).continuousAt)
  have np := NearStd.refl (h.std.map fun s => s.d.p)
  have f := h.scenery.flight through (.const 0) ny np
  refine ⟨⟨f.tight, f.tube⟩, ⟨_, _, .const 0, ny, through.mono Through.start,
    .of_forall (Seam.pilot_valid ..)⟩, ?_, ?_⟩
  · have n := f.endpoint.value.map (.const normed)
      (through.mono fun t => (cd_normed (n := 1) t.lives.finish.2).continuousAt)
    exact ⟨_, _, np, n, through.mono Through.finish, safe.mono fun a => a.1.2⟩
  · have z := (h.jet s.d.twist (by ustd [h.std]) nx (filter_all _ =>
      fun _ b => b.twist ¡h₀)).value.map (h.std.map fun s => test s.q)
        (.of_forall fun [_] => (cont_test _).continuousAt)
    exact (z.order_one (safe.mono fun a => a.2.ne')).2

end Visit

/-! ### Good addresses -/

lemma std_end (σ : Hy End) : Std YY σ :=
  (Std.const ({.stable,.unstable} : Set End)).of_mem_finite
    (.of_forall (by simp)) (.of_forall (fun [_] => by cases σ <;> simp))

structure Sight (s : Hy Station) (U : Hy (Set (V 4))) (g₀ : Hy Met) (σ : Hy End)
    (a₀ : Hy Address) : Prop where
  std : Std YY a₀
  good : Ev (a₀.Good (s.cell g₀) s.d.p g₀ σ)
  within : Ev (a₀.within (s.cell g₀) s.d.p g₀ σ U)

variable {σ : Hy End} {a₀ : Hy Address}

lemma same_seam {a : Hy Address} (n : NearStd YY a₀ a) :
    Ev (a.i = a₀.i) :=
  n.ev (n.std.map fun a b => b.i = a.i) (.of_forall a₀.same_seam)

lemma near_u {a : Hy Address} (n : NearStd YY a₀ a) :
    NearStd YY (a₀.u σ) (a.u σ) := by
  simpa only [End.embed_apply] using! ((n.map_const Address.continuous_x).snd.map
    ((std_end σ).map fun e x => e.embed x)
    (.of_forall fun [_] => σ.embed.continuous.continuousAt))

lemma Anchored.bound (h : Anchored s U g₀) (j : Sight s U g₀ σ a₀)
    {a : Hy Address} (n : NearStd YY a₀ a) :
    Ev (‖a.u σ‖ ≤ s.r.q.r) :=
  (near_u n).ev (h.std.map fun s v => ‖v‖ ≤ s.r.q.r)
    (j.good.mono fun e => continuous_norm.continuousAt.eventually (ge_mem_nhds e.bound_u))

namespace Visit

variable {g : Hy Met} (h : Visit s U g₀ g)
include h

lemma address_trip [ShortRayAPI] (j : Sight s U g₀ σ a₀) {a : Hy Address}
    (n : NearStd YY a₀ a) :
    Trip U g (a.i * P) (a.start (s.cell g) σ) a.x.1 ∧
      Stop s U (a.i * P) (a.start (s.cell g) σ) := by
  have y := (h.jet (fun g => (s.cell g).dir) (by ustd [h.std]) (near_u (σ := σ) n)
    (filter_all _ => fun _ d => d.dir ((¡j.good).bound_u.trans s.r.larger).le)).value
  have t : NearStd YY (a₀.i * P) (a.i * P) :=
    (NearStd.refl (by ustd [h.std, j.std])).congr
      ((same_seam n).mono fun e => congrArg (fun i : ℤ => (i:ℝ) * P) e.symm)
  have f := h.scenery.flight j.within t y (n.map_const Address.continuous_x).fst
  exact ⟨⟨f.tight, f.tube⟩, _, _, t, y, j.within.mono Through.start,
    .of_forall ((cell₀).valid_dir _)⟩

end Visit

/-! ### Reader inversion

In the halo of an address being sought, we can compute the forward map
to events (another ray flight) and check the residual. Justification of
the test uses persistence of the reader property and quantitative
regularity in *both* directions.
-/

structure Focus (s : Hy Station) (U : Hy (Set (V 4))) (g₀ : Hy Met) (σ : Hy End)
    (b : Hy Reader) (z₀ : Hy (V 4)) : Prop where
  reader : Std YY b
  center : Std YY z₀
  pass : Ev (b.Pass (s.cell g₀) s.d.p g₀ σ z₀)
  within : Ev (b.within (s.cell g₀) s.d.p g₀ σ U)

abbrev read (s : Station) (σ : End) (b : Reader) (g : Met) : V 4 → Address :=
  b.address (s.cell g) s.d.p g σ

abbrev scan (s : Station) (σ : End) (b : Reader) (g : Met) : Address.Params → V 4 :=
  Address.observe (s.cell g) s.d.p g σ b.i

variable {b : Hy Reader} {z₀ : Hy (V 4)}
local notation "refAddr" => s.read σ b g₀ z₀

lemma Anchored.sight (h : Anchored s U g₀) (j : Focus s U g₀ σ b z₀) :
    Sight s U g₀ σ refAddr :=
  ⟨by ustd [h.std, h.ref, std_end σ, j.reader, j.center],
    j.pass.mono (·.visible.valid.good), filter_all _ => (¡j.within) _ (¡j.pass).near.le⟩

lemma Focus.near (j : Focus s U g₀ σ b z₀) {x : Hy Address.Params}
    (nx : NearStd YY (refAddr).x x) :
    NearStd YY refAddr (Address.mk b.i x) :=
  nx.map (j.reader.map fun b => Address.mk b.i)
    (.of_forall fun [_] => (Address.continuous_mk _).continuousAt)

namespace Visit

variable {g : Hy Met} (h : Visit s U g₀ g) (j : Focus s U g₀ σ b z₀) {z : Hy (V 4)}

include h j

lemma reads (nz : NearStd YY z₀ z) :
    Ev (b.Pass (s.cell g) P g σ z) := by
  obtain ⟨l,n,t⟩ := h.basis
  refine (n.prod nz.halo).ev (p := fun y => b.Pass (s.cell y.1) P y.1 σ y.2)
    (by ustd [h.std, std_end σ, j.reader]) ?_
  exact filter_all _ => ((¡t).readout ¡j.pass ¡j.within).1

lemma read_jet (nz : NearStd YY z₀ z) :
    NearStdJet YY 1 (fun w => (s.read σ b g₀ w).x) z₀ (fun w => (s.read σ b g w).x) z :=
  h.jet (fun g w => (s.read σ b g w).x) (by ustd [h.std, std_end σ, j.reader]) nz
    (filter_all _ => fun _ t => (t.readout ¡j.pass ¡j.within).2)

lemma read_near (nz : NearStd YY z₀ z) : NearStd YY refAddr (s.read σ b g z) :=
  j.near (h.read_jet j nz).value

lemma scan_jet {x : Hy Address.Params} (nx : NearStd YY (refAddr).x x) :
    JetAt (Budget.level YY) 1 1 (s.scan σ b g) x := by
  have d := h.sight j
  exact (h.jet (s.scan σ b) (by ustd [h.std, std_end σ, j.reader]) nx
    (filter_all _ => fun _ t => t.observe (σ := σ) (a := refAddr) ¡d.good ¡d.within)).jet

/-- Can test negligible accuracy with a spacetime residual. -/
lemma residual [Session] [Point] (p : Precision) (nz : NearStd YY z₀ z)
    {x : Hy Address.Params} (nx : NearStd YY (refAddr).x x) :
    ‖x - (s.read σ b g z).x‖ ≺[(plan p).poly] 1 ↔
      ‖s.scan σ b g x - z‖ ≺[(plan p).poly] 1 := by
  constructor
  · intro hx
    have c := tiny_change p (s.scan σ b g) (fun _ => h.scan_jet j)
      (h.read_jet j nz).value hx
    have e : Ev (s.scan σ b g (s.read σ b g z).x = z) :=
      (h.reads j nz).mono fun r => r.event
    exact fun a => c (a.trans (.of_ev_eq (e.mono fun e =>
      congrArg (fun z => ‖s.scan σ b g x - z‖) e.symm)))
  · intro hx
    have c := tiny_change p (fun z => (s.read σ b g z).x) (fun _ n => (h.read_jet j n).jet) nz hx
    have r := h.reads j (drift_poly p nz hx)
    have m := nx.ev (j.reader.map fun b x => dist x b.center ≤ b.r)
      (j.pass.mono fun d =>
        (continuous_id.dist continuous_const).continuousAt.eventually (ge_mem_nhds d.near))
    have e : Ev (x = (s.read σ b g (s.scan σ b g x)).x) :=
      filter_all _ => (¡r).unique _ ¡m rfl
    exact fun a => c (a.trans (.of_ev_eq (e.mono fun e =>
      congrArg (fun x => ‖x - (s.read σ b g z).x‖) e)))

end Visit

/-! ## Execution

Apply the input computation, chart computation, and address
computations in turn. The pointwise controls required in FEAS have now
been prepared at the level of visits.
-/

variable [DialRecipe] [Session]

structure Running (p : Precision) (W : Work) (s : Hy Station) (U : Hy (Set (V 4)))
    (g₀ : Hy Met) (g : Var Met) : Prop extends Anchored s U g₀ where
  stamp : Ev (Ink.Stamp s.r.b.p.s)
  dial : Ev (DialRecipe.ready s.r.q)
  scenery : ∀ [Point], Active W → Scenery 70 g₀ U g
  metric : MetricOracle p W g U
  period : Comp (plan p) W s.d.p

namespace Running

variable {p : Precision} {W : Work} {g : Var Met} (h : Running p W s U g₀ g)

include h
local notation "C" => Comp (plan p) W

lemma visit [Point] (i : Active W) : Visit s U g₀ g := ⟨h.toAnchored, h.scenery i⟩

lemma mono {V} (e : V ⊒[CPU.model] W) : Running p V s U g₀ g :=
  ⟨h.toAnchored, h.stamp, h.dial, fun i => h.scenery (i.up e), h.metric.mono e, h.period.mono e⟩

lemma stop {t : Var ℝ} (ct : C t) {y : Var Bichar.Phase} (cy : C y)
    (hs : ∀ [Point], Active W → Stop s U t y) :
    C (g (tx t y.1)) ∧ C (s.d.field g t y) := by
  have cg := h.metric .rfl _ (Spin.comp_tx ct cy.fst) (fun i => (h.visit i).query (hs i))
  obtain ⟨k,e⟩ := OnFace.fixed s.d.face.1
  exact ⟨cg, (Spin.comp_std cg cy.snd (fun i => (h.visit i).patch (hs i) e)).congr
    (here_all congrArg (fun k => Spin.std k (g (tx t y.1)) y.2) (¡e).symm)⟩

variable [ShortRayAPI] [ExecRayAPI]

lemma datum {x : Var Phase} (cx : C x) (hx : Here W (x ∈ s.r.kit.input)) :
    C (s.data g x) := by
  have t [Point] (i : Active W) := (h.visit i).return_trip (hx.ev i)
  have a : C (s.d.enter x) := OnFace.pilot cx _
  have f := ExecFlight.of_region h.metric .zero a h.period (fun i => (t i).1)
  have y : C (s.d.leave g x) := f.compute.pRay
  have b := h.stop .zero a (fun i => (t i).2.1)
  have c := h.stop h.period y (fun i => (t i).2.2.1)
  have d := OnFace.chart y s.d.face (fun i => ((h.visit i).omega (t i).2.2.1).mono (yy_poly p))
  have z : C (s.d.twist g x) := Spin.comp_ratio c.1 c.2 (Spin.comp_moved f b.2)
  have cq : C (s.q : Var ℝ) := .rat_std ((h.std.map q).mono yy_le.le)
  have u := (Spin.comp_cis cq.neg).mul_complex z
  exact (d.congr (here_all (s.d.hop g x).symm)).pair
    (cq.add (u.im.div u.re (fun i => (t i).2.2.2.mono (yy_poly p))).arctan)

lemma turn {x : Var Phase} (cx : C x) (hx : Here W (x ∈ s.r.win.domain)) :
    C ((s.cell g).turn x) := by
  have hx' : Here W (x ∈ s.r.kit.input) := here_all s.r.works.domain ¿hx
  exact (h.datum cx hx').snd.congr (here_all (s.turn_eq (¿hx') g).symm)

lemma run : Recipe.Run p W s.r (s.data g) :=
  ⟨h.std.map r, h.stamp, h.dial,
    .of fun i => (h.visit i).pass.mono Pass.kit,
    fun i => ⟨_, (h.visit i).system_near, h.pass₀.mono (·.kit.tests)⟩,
    fun _ e _ => (h.mono e).datum⟩

variable [DialExecAPI]

lemma chart : Chart.Access p W s.r.win (s.cell g).chart :=
  h.run.access

lemma dir {u : Var BP} (cu : C u) (hu : Here W (‖u‖ ≤ s.r.outer)) : C ((s.cell g).dir u) :=
  OnFace.pilot (h.chart.ray cu hu) s.d.face

lemma address (j : Sight s U g₀ σ a₀) {a : Var Address} (cx : C a.x)
    (n : ∀ [Point], Active W → NearStd YY a₀ a) :
    Address.Access p W (s.cell g) P g σ a := by
  have ci : C (a.i : Var ℝ) :=
    (Comp.int_std ((j.std.map Address.i).mono yy_le.le)).congr (.of fun i =>
      (same_seam (n i)).mono fun e => congrArg _ e.symm)
  have cu : C (a.u σ) := cx.snd.fst.wing cx.snd.snd σ
  have hu : Here W (‖a.u σ‖ ≤ s.r.q.r) := .of fun i => h.bound j (n i)
  have hu' : Here W (‖a.u σ‖ ≤ s.r.outer) := here_all (¿hu).trans s.r.larger.le
  have trips [Point] (i : Active W) := (h.visit i).address_trip j (n i)
  have ct := ci.mul h.period
  have y : C (a.start (s.cell g) σ) := h.dir cu hu'
  have f := ExecFlight.of_region h.metric ct y cx.fst (fun i => (trips i).1)
  refine ⟨cx, f.compute.pRay, ?_, fun {D} hd => ?_⟩
  · have k := h.stop ct y (fun i => (trips i).2)
    exact Spin.comp_moved f (Spin.comp_rot k.2 (Spin.comp_cis (h.chart.gauge cu hu')))
  · have ha : Here W (|a.x.2.1| ≤ s.r.q.r) := here_all
      (le_max_left ..).trans ((norm_wing ..).symm.trans_le (¿hu))
    exact h.period.mul ((h.chart.clock σ hd cx.snd.fst ha).add ci)

lemma reader (j : Focus s U g₀ σ b z₀) {z : Var (V 4)} (cz : C z)
    (n : ∀ [Point], Active W → NearStd YY z₀ z) :
    Address.Access p W (s.cell g) P g σ (s.read σ b g z) := by
  have sj := h.sight j
  have sx := sj.std.map Address.x
  have had [Point] (i : Active W) := (h.visit i).read_near j (n i)
  refine h.address sj (Comp.of_local_residual (plan p) yy_le (fun x => s.scan σ b g x - z)
    sx ?_ ?_ ?_) (fun i => had i)
  · intro _ i
    simpa only [dist_eq_norm] using! ((had i).map_const Address.continuous_x).close
  · intro V e x cx nx
    have d := ((h.mono e).address sj (a := Address.mk b.i x) cx
      (fun i => j.near ((NearStd.iff_dist sx).mpr
        (by simpa only [dist_eq_norm] using! nx i)))).direction
    exact (Spin.comp_tx cx.fst d.fst).sub (cz.mono e)
  · intro _ i x nx
    exact (h.visit i).residual j p (n i) ((NearStd.iff_dist sx).mpr
      (by simpa only [dist_eq_norm] using! nx))

lemma cell_access :
    Cell.Access p W P U g₀ g cell₀ (s.cell g) where
  chart := h.chart
  turn := h.turn
  dir := h.dir
  address h₀ hg hw := h.address ⟨h₀,hg,hw⟩
  reader hb h₀ hp hw := h.reader ⟨hb,h₀,hp,hw⟩

end Running
end Station

/-! ## Provider

For settings specified via a station (mod the ultrafilter), transfer
the computation judgments.
-/

section
variable [Session] {p : Precision} {W : Work}
    {U : Hy (Set (V 4))} {g₀ : Hy Met} {g : Var Met}
    {c d : Var Cell} {c₀ d₀ : Hy Cell} {P Q : Hy ℝ}
    (e : Here W (c = d)) (q : Ev (P = Q))
include e

lemma detuning_congr {D : Var ℝ} (h : Detuning p W d.win D) :
    Detuning p W c.win D :=
  ⟨h.comp, h.large, here_all by dsimp only; rw [¿e]; exact (¿h.small)⟩

lemma chart_congr (h : Chart.Access p W c.win c.chart) :
    Chart.Access p W d.win d.chart where
  coords cx hx := (h.coords cx (here_all by dsimp only; rw [¿e]; exact (¿hx))).congr
    (here_all by dsimp only; rw [¿e])
  ray cx hx := (h.ray cx (here_all by dsimp only; rw [¿e]; exact (¿hx))).congr
    (here_all by dsimp only; rw [¿e])
  gauge cx hx := (h.gauge cx (here_all by dsimp only; rw [¿e]; exact (¿hx))).congr
    (here_all by dsimp only; rw [¿e])
  step cx hx := (h.step cx (here_all by dsimp only; rw [¿e]; exact (¿hx))).congr
    (here_all by dsimp only; rw [¿e])
  d := h.d.congr (here_all by dsimp only; rw [¿e])
  exponent := h.exponent.congr (here_all by dsimp only; rw [¿e])
  clock σ {_} hd {_} ca ha := (h.clock σ (detuning_congr e hd) ca
    (here_all by dsimp only; rw [¿e]; exact (¿ha))).congr (here_all by dsimp only; rw [¿e])

include q

lemma address_congr {σ : Hy End} {a b : Var Address} (he : Here W (a = b))
    (h : Address.Access p W c P g σ a) :
    Address.Access p W d Q g σ b where
  x := h.x.congr (here_all by dsimp only; rw [¿he])
  direction := h.direction.congr (here_all by dsimp only; rw [¿he, ¿e, ¡q])
  screen := h.screen.congr (here_all by dsimp only; rw [¿he, ¿e, ¡q])
  value hd := (h.value (detuning_congr e hd)).congr (here_all by dsimp only; rw [¿he, ¿e, ¡q])

lemma access_congr (e₀ : Ev (c₀ = d₀)) (h : Cell.Access p W P U g₀ g c₀ c) :
    Cell.Access p W Q U g₀ g d₀ d where
  chart := chart_congr e h.chart
  turn cx hx := (h.turn cx (here_all by dsimp only; rw [¿e]; exact (¿hx))).congr
    (here_all by dsimp only; rw [¿e])
  dir cx hx := (h.dir cx (here_all by dsimp only; rw [¿e]; exact (¿hx))).congr
    (here_all by dsimp only; rw [¿e])
  address ha hp hw cx hn := address_congr e q (here_all rfl) (h.address ha
    (filter_all _ => by rw [¡e₀, ¡q]; exact (¡hp))
    (filter_all _ => by rw [¡e₀, ¡q]; exact (¡hw)) cx hn)
  reader hb hz hp hw cz hn := address_congr e q (here_all by dsimp only; rw [¿e, ¡q])
    (h.reader hb hz
      (filter_all _ => by rw [¡e₀, ¡q]; exact (¡hp))
      (filter_all _ => by rw [¡e₀, ¡q]; exact (¡hw)) cz hn)

end

attribute [local instance] skill
public theorem skillExecProvider [DialRecipe] [DialExecAPI] [ShortRayAPI] [ExecRayAPI] :
    @SkillExecAPI skill where
  compute := by
    intro _ p W b P U g₀ g h
    let R : Hy (Station → Prop) := fun s =>
      2 ≤ s.r.n ∧ Ink.Stamp s.r.b.p.s ∧ DialRecipe.ready s.r.q ∧ P = s.d.p ∧ b = s.setting
    have hR : Std YY R := by unfold R; ustd [h.length, h.setting]
    obtain ⟨s,hs,t⟩ := hR.ev_exists.mp h.ready
    have q : Ev (s.d.p = P) := t.mono fun t => t.2.2.2.1.symm
    have e : Ev (s.setting = b) := t.mono fun t => t.2.2.2.2.symm
    have run : Station.Running p W s U g₀ g :=
      { std := hs
        ref := h.ref
        pass₀ := filter_all _ => show s.setting.pass g₀ by rw [¡e]; exact (¡h.pass)
        keep := filter_all _ => show s.setting.keep ⊆ U by rw [¡e]; exact (¡h.keep)
        depth := t.left
        stamp := t.right.left
        dial := t.right.right.left
        scenery := h.scenery
        metric := h.metric
        period := h.period.congr (here_all (¡q).symm) }
    exact access_congr (here_all congrArg (·.cell g) ¡e) q
      (e.mono fun h => congrArg (·.cell g₀) h) run.cell_access

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Hb.Make.skillExecProvider
end

end Make

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb
