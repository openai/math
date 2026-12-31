module

public import OAI.MathematicalPhysics.NewtonianGravity.One.K.Step.StepBase
import OAI.MathematicalPhysics.NewtonianGravity.One.K.Step.Model
import OAI.MathematicalPhysics.NewtonianGravity.AnalyticBound

/-!
# Apocenter step specification

Paper I §K. See:
* `StepBase` for the interface.
* `Step.Model` for compactification of the interactions; offset dynamics;
  definition of the step using free shear plus a response difference;
  coupling to physical flows (full and isolated); local analysis of the
  flow and apocenter return map near each regular free arc.

Here we deduce the required analytic estimates and physical properties.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.K.Step

open Set Filter Metric NC
open scoped Topology RealInnerProductSpace
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastBox OAI.MathematicalPhysics.NewtonianGravity.FastCoord

/-!
## One-step estimates

`Many.StepBounds` and the uniform NC estimates in large-gap zones.

* The step uses one fixed response: near regular free data (parameters 0),
  analytic and NC. Use this on a neighborhood of a compact set.
* For an input family as in `StepBounds`, each relevant gap, divided by
  its reference length, varies analytically little near a point on the
  unit sphere. By homogeneity, if lengths are at least k, the resulting
  parameters are analytically bounded by C/k. For gaps with reference
  length at least h ≥ k, we have C/h² for the amplitude parameters.
* Thus deleting the interactions corresponding to such gaps changes the
  step by analytic size ≤ k/h²: switch off just the amplitude, then
  changing shape has no effect.
-/

section
variable {ι κ : Type} {d : ℕ} (T : Train ι κ) (i : Option κ) (s : Side)

/-! ### NC and pointwise bounds -/

theorem norm_pole {x : V d} {k : ℝ} (hk : 1 ≤ k) (hx : k ≤ ‖x‖) :
    ‖pole x‖ ≤ 1/k := by
  dsimp only [pole, grav]
  rw [Prod.norm_def, Prod.norm_def, norm_smul, norm_smul]
  est [hk, hx]

theorem Large.norm_pack [Fintype κ] {A : Set (Edge κ)} {k : ℝ} {r : R κ d}
    (h : Large A k r) (hk : 1 ≤ k) :
    ‖pack A r‖ ≤ 1/k := by
  have h0 : 0 ≤ 1/k := by est [hk]
  apply (pi_norm_le_iff_of_nonneg h0).mpr
  intro e
  rw [pack]
  split_ifs with he
  · exact norm_pole hk (h _ he)
  · exact (norm_zero.trans_le h0)

theorem ncOn_pole : NCOn pole {x : V d | 1 ≤ ‖x‖} := by
  intro α C x hx h
  have hi (n : ℕ) : RunsR .nc C (fun a => (‖x a‖ ^ n)⁻¹) :=
    (hx.norm.pow n).inv ((Guarded.const one_pos).mono (h.mono fun a ha =>
      (one_le_pow₀ ha).trans (Real.le_norm_self _)))
  exact ((hi 2).smul hx).pair (((hi 3).smul hx).pair (hi 3))

variable {T s}

section
variable [Fintype κ]

theorem ncOn_pack {A : Set (Edge κ)} {k : ℝ} (hk : 1 ≤ k) :
    NCOn (pack (d := d) A) {r | Large A k r} := by
  intro α C r hr h
  apply RunsR.pi
  intro e
  by_cases he : e ∈ A
  · simp only [pack, ite_eq_left he]
    exact ncOn_pole ((hr.fst.apply e.1).sub (hr.fst.apply e.2)) (h.mono fun _ ha =>
      hk.trans (ha e he))
  · simp only [pack, ite_eq_right he]
    exact .zero

variable [Fintype ι] {P : Set (D ι κ d)}

theorem response_ncAt (hreg : ∀ u ∈ P, Regular T s u) :
    ∀ w ∈ P ×ˢ {0}, NCAt (response T s) w := by
  rintro ⟨u,p⟩ ⟨hu, hp⟩
  obtain rfl : p = 0 := hp
  exact (hreg u hu).ncAt_response

theorem ncOn_jump (hP : IsCompact P) (hreg : ∀ u ∈ P, Regular T s u) :
    ∀ᶠ k in atTop, ∀ A, NCOn (jump T s A) {z | Near P k z.2 ∧ Large A k z.1} := by
  have hc := hP.prod (isCompact_singleton (x := (0 : Param κ d)))
  obtain ⟨S, hS, hnc⟩ := NCAt.nc_compact hc (response_ncAt hreg)
  obtain ⟨δ, hδ, hsub⟩ := (hasBasis_nhdsSet_cthickening hc).mem_iff.mp hS
  filter_upwards [eventually_ge_atTop (2/δ), eventually_ge_atTop 1] with k hkδ hk
  have hl : 2/k ≤ δ := by est [hk, hkδ, hδ]
  have hm {u} {p} (hu : Near P k u) (hp : ‖p‖ ≤ 1/k) : (u,p) ∈ S := by
    obtain ⟨b, hb, h⟩ := hu
    apply hsub
    refine mem_cthickening_of_dist_le _ (b,0) _ _ ⟨hb, rfl⟩ ?_
    rw [Prod.dist_eq, dist_zero_right]
    exact max_le (h.trans hl) (hp.trans (by est [hl, hk]))
  intro A α C z hz he
  have hp := ncOn_pack (A := A) hk hz.fst (he.mono fun _ h => h.2)
  have h₁ := hnc (hz.snd.pair hp) (he.mono fun _ h => hm h.1 (h.2.norm_pack hk))
  have h₂ := hnc (hz.snd.pair .zero) (he.mono fun _ h => hm h.1 (by rw [norm_zero]; est [hk]))
  have hw := (ncConst_W C).clm_apply hz.snd
  exact ((hz.fst.add hw).pair hz.snd).add (h₁.sub h₂)

end

/-! ### Uniform analytic estimate on the pole -/

theorem analytic_pole :
    AnalyticOnNhd ℝ (pole (d := d)) (sphere 0 1) := by
  intro x hx
  have h : ‖x‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hx
  have hi (n : ℕ) : NCAt (fun x => (‖x‖ ^ n)⁻¹) x :=
    ((NCAt.id.norm (norm_ne_zero_iff.mp (h.symm ▸ one_ne_zero))).pow n).inv
      (pow_ne_zero n (h.symm ▸ one_ne_zero))
  exact (((hi 2).smul .id).pair (((hi 3).smul .id).pair (hi 3))).analyticAt

theorem pole_smul {t : ℝ} (ht : 0 < t) (x : V d) :
    pole (t • x) =
      (t⁻¹ • (pole x).1, (t^2)⁻¹ • (pole x).2.1, (t^3)⁻¹ * (pole x).2.2) := by
  dsimp only [pole]
  rw [grav_smul ht.le, norm_smul, Real.norm_of_nonneg ht.le, mul_pow, mul_pow,
    mul_inv, mul_inv, smul_smul, smul_smul]
  rw [show (t ^ 2)⁻¹ * (‖x‖ ^ 2)⁻¹ * t = t⁻¹ * (‖x‖ ^ 2)⁻¹ by
    rw [mul_right_comm]
    congr 1
    field_simp]

variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Gap of reference length at least h and controlled in its scale. -/
def Far (k h : ℝ) (f : U → V d) : Prop :=
  ∃ a : V d, h ≤ ‖a‖ ∧ ABound 1 (fun x => f x - a) 0 (‖a‖/k)

variable {k h C : ℝ}

def PoleBound (d : ℕ) (k C : ℝ) : Prop :=
  ∀ {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] {h : ℝ} {f : U → V d},
    1 ≤ h → Far k h f →
    ABound 1 (fun x => pole (f x)) 0 (C/h) ∧
      ABound 1 (fun x => (pole (f x)).2) 0 (C/h^2)

-- scale back up
theorem unscale {t : ℝ} {f : U → V d} (hC : 0 < C) (hh : 1 ≤ h) (ht : h ≤ t)
    (hf : ABound 1 (fun x => pole (t⁻¹ • f x)) 0 C) :
    ABound 1 (fun x => pole (f x)) 0 (C/h) ∧
    ABound 1 (fun x => (pole (f x)).2) 0 (C/h^2) := by
  have hp := zero_lt_one.trans_le (hh.trans ht)
  have he (x) := pole_smul hp (t⁻¹ • f x)
  simp only [smul_smul, mul_inv_cancel₀ hp.ne', one_smul] at he
  simp_rw [he]
  have hscale {r s : ℝ} (hr : 0 < r) (hs : r ≤ s) : ‖s⁻¹‖ * C ≤ C/r := by est [hr, hs, hC]
  have hp' : 0 < h := zero_lt_one.trans_le hh
  have hp2 := pow_pos hp' 2
  have ha := (((ABound.const (t^2)⁻¹).smul hf.snd.fst).prodMk
    ((ABound.const (t^3)⁻¹).mul hf.snd.snd)).mono (N := C/h^2)
    (max_le (hscale hp2 (by est [hh, ht])) (hscale hp2 (by est [hh, ht])))
  exact ⟨(((ABound.const t⁻¹).smul hf.fst).prodMk ha).mono
    (max_le (hscale hp' ht) (by est [hh, hC])), ha⟩

theorem pole_bound (d : ℕ) :
    ∃ C > 0, ∀ᶠ k in atTop, PoleBound d k C := by
  obtain ⟨r, hr, C, hC, hb⟩ :=
    exists_aBound_compact (analytic_pole (d := d)) (isCompact_sphere ..)
  refine ⟨C, hC, ?_⟩
  filter_upwards [(tendsto_const_nhds.div_atTop tendsto_id :
    Tendsto (fun k => 1/k) atTop (𝓝 (0 : ℝ))).eventually (gt_mem_nhds hr)] with k hk
  rintro U _ _ h f hh ⟨a, ha, hf⟩
  have hp := zero_lt_one.trans_le (hh.trans ha)
  have hu : ‖a‖⁻¹ • a ∈ sphere 0 1 := by
    rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hp).le,
      inv_mul_cancel₀ hp.ne']
  have hscaled := (ABound.const ‖a‖⁻¹).smul hf
  simp only [smul_sub] at hscaled
  apply unscale hC hh ha
  exact (hb _ hu).comp_lt hscaled (by
    rw [Real.norm_of_nonneg (inv_pos.mpr hp).le, ← mul_div_assoc, inv_mul_cancel₀ hp.ne']
    exact hk)

/-! ### Deleting forces -/

def amplitudes (A : Set (Edge κ)) (r : R κ d) : Param κ d :=
  fun e => (0, (pack A r e).2)

def AllFar (k h : ℝ) (A : Set (Edge κ)) (z : U → State ι κ d) : Prop :=
  ∀ e ∈ A, Far k h (fun y => delta e (z y).1)

variable {A B : Set (Edge κ)} {P : Set (D ι κ d)}

theorem pack_bound [Fintype κ] {z : U → State ι κ d}
    (hc : PoleBound d k C) (hC : 0 < C) (hh : 1 ≤ h) (hf : AllFar k h A z) :
    ABound 1 (fun x => pack A (z x).1) 0 (C/h) ∧
    ABound 1 (fun x => amplitudes A (z x).1) 0 (C/h^2) := by
  have h₁ : 0 ≤ C/h := by est [hC, hh]
  have h₂ : 0 ≤ C/h^2 := by est [hC, hh]
  refine ⟨.pi h₁ (fun e => ?_), .pi h₂ (fun e => ?_)⟩
  · by_cases he : e ∈ A
    · simp only [pack, ite_eq_left he]
      exact (hc hh (hf e he)).1
    · simp only [pack, ite_eq_right he]
      exact ABound.zero.mono h₁
  · by_cases he : e ∈ A
    · simp only [amplitudes, pack, ite_eq_left he]
      exact (ABound.zero.prodMk (hc hh (hf e he)).2).mono (max_le h₂ le_rfl)
    · simp only [amplitudes, pack, ite_eq_right he]
      exact ABound.zero.mono h₂

variable [Fintype ι]

def erase (A B : Set (Edge κ)) (z : State ι κ d) : Data ι κ d :=
  load A z - (0, amplitudes (A \ B) z.1)

variable (T s) in
theorem erase_eq (hBA : B ⊆ A) (z : State ι κ d) :
    response T s (erase A B z) = response T s (load B z) := by
  rw [erase, load, Prod.mk_sub_mk, sub_zero, load]
  apply response_congr
  intro e
  rw [Pi.sub_apply]
  by_cases he : e ∈ B
  · have hd : e ∉ A \ B := fun h => h.2 he
    left
    rw [amplitudes, pack, ite_eq_left (hBA he), pack, ite_eq_right hd, pack, ite_eq_left he]
    exact sub_zero _
  · right
    have hd : pack (A \ B) z.1 e = pack A z.1 e := by
      by_cases ha : e ∈ A
      · rw [pack, ite_eq_left (show e ∈ A \ B from ⟨ha, he⟩), pack, ite_eq_left ha]
      · rw [pack, ite_eq_right (show e ∉ A \ B from fun h => ha h.1), pack, ite_eq_right ha]
    constructor
    · rw [amplitudes, Prod.snd_sub, hd]
      exact sub_self _
    · rw [pack, ite_eq_right he]; rfl

variable [Fintype κ]

variable (T s) in
def Control (P : Set (D ι κ d)) (k : ℝ) : Prop :=
  ∀ {A B : Set (Edge κ)}, B ⊆ A → ∀ {b}, b ∈ P → ∀ {h : ℝ}, k ≤ h →
    ∀ {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] {z : U → State ι κ d},
      ABound 1 (fun x => (z x).2 - b) 0 (1/k) → AllFar k k A z → AllFar k h (A \ B) z →
      ABound 1 (fun x => jump T s A (z x) - jump T s B (z x)) 0 (k/h^2)

theorem control (hP : IsCompact P) (hreg : ∀ u ∈ P, Regular T s u) :
    ∀ᶠ k in atTop, Control T s P k := by
  obtain ⟨C, hC, hpole⟩ := pole_bound d
  obtain ⟨r, hr, M, hM, hbound⟩ := exists_aBound_compact
    (fun w hw => (response_ncAt hreg w hw).analyticAt) (hP.prod isCompact_singleton)
  have hsmall (a : ℝ) : ∀ᶠ k in atTop, a/k ≤ r/4 :=
    (tendsto_const_nhds.div_atTop tendsto_id).eventually (ge_mem_nhds (by est [hr]))
  filter_upwards [hpole, eventually_ge_atTop 1, hsmall 1, hsmall C,
    eventually_ge_atTop (M/(r - r/2)*C)] with k hc hk h₁ h₂ h₃
  intro A B hBA b hb h hh U _ _ z hz hf hd
  have hload : ABound 1 (fun x => load A (z x) - (b,0)) 0 (r/4) := by
    simp only [load, Prod.mk_sub_mk, sub_zero]
    exact (hz.prodMk (pack_bound hc hC hk hf).1).mono (max_le h₁ h₂)
  have hh2 : k ≤ h^2 := by est [hk, hh]
  have he : C/h^2 ≤ r/4 :=
    (div_le_div_of_nonneg_left hC.le (zero_lt_one.trans_le hk) hh2).trans h₂
  have hdiff : ABound 1 (fun x => load A (z x) - erase A B (z x)) 0 (C/h^2) := by
    simp only [erase, sub_sub_cancel]
    exact (ABound.zero.prodMk (pack_bound hc hC (hk.trans hh) hd).2).mono
      (max_le (by est [hC]) le_rfl)
  have hload' : ABound 1 (fun x => erase A B (z x) - (b,0)) 0 (r/2) := by
    have he' := hload.sub (hdiff.mono he)
    simp only [sub_sub_sub_cancel_left] at he'
    exact he'.mono (by est)
  simp_rw [jump_sub, ← erase_eq T s hBA]
  apply ((hbound (b,0) ⟨hb,rfl⟩).comp_sub
    (hload.mono (by est [hr])) hload' hdiff (by est [hr])).mono
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right h₃ (sq_nonneg _)

omit [Fintype ι] [Fintype κ] in
theorem far_dock {a : V d} {z : U → State ι κ d}
    (ha : h ≤ ‖a‖)
    (hz : ABound 1 (fun x => active i (z x).1 - a) 0 (‖a‖/k)) :
    AllFar k h (dockEdges i) z := by
  intro e he
  rcases delta_dock (d := d) he with h|h
  · rw [h]
    exact ⟨a, ha, hz⟩
  · refine ⟨-a, by rwa [norm_neg], ?_⟩
    simpa only [h, norm_neg, neg_sub_neg, neg_sub] using hz.neg

theorem bounds (hP : IsCompact P) (hreg : ∀ u ∈ P, Regular T s u) :
    ∀ᶠ k in atTop, Many.StepBounds (model i (maps T i s)) P k := by
  obtain ⟨C, hC⟩ := hP.exists_bound_of_continuousOn continuousOn_id
  filter_upwards [control hP hreg, eventually_ge_atTop C,
    eventually_ge_atTop 2] with k hc hCk hk
  refine ⟨hk, fun b hb => (hC b hb).trans hCk, norm_W, (norm_active i).trans hk,
    fun p => (norm_gap p).trans hk, ?_, ?_⟩
  · intro b hb a ha U _ _ _ z hz he
    have hd := hc (empty_subset (dockEdges i)) hb ha hz (far_dock i ha he) (by
      rw [sdiff_empty]
      exact far_dock i le_rfl he)
    simp only [jump_empty] at hd
    exact hd
  · intro b hb a ha g h hh hg U _ _ _ z hz he hd
    have hf : AllFar k h (allEdges \ dockEdges i) z := by
      intro e he'
      let p : Other i := ⟨e, exterior_of_not_dock he'.1 he'.2⟩
      exact ⟨g p, hg p, hd p⟩
    have hf' : AllFar k k allEdges z := by
      intro e he'
      by_cases H : e ∈ dockEdges i
      · exact far_dock i ha he e H
      · obtain ⟨x, hx, h'⟩ := hf e ⟨he', H⟩
        exact ⟨x, hh.trans hx, h'⟩
    exact hc (dockEdges_subset i) hb hh hz hf' hf

end

/-!
## Energy ordering at large gaps

`Train.Good` requires comparison with smaller apocenter radii on the ray.
Keep the site positions and velocities fixed; scale the binary by (a,1/a).
For 0 < a < 1 in the comparison range, the isolated binary energy drops
by at least (1-a) times a positive margin. Changes in inter-site potentials
are also controlled by a factor of (1-a); after factoring it out,
they are small for large gaps.
-/

section
variable {ι κ : Type} {d : ℕ} (T : Train ι κ) {s : Side}

open Classical

/-! ### Kepler energy drop -/

def margin (u : D ι κ d) :=
  (T.k u.m / ‖u.b.1‖ - ‖u.b.2‖^2)/2

theorem drop_aux {a r v k : ℝ} (ha : 0 < a) (ha' : a < 1) (hr : 0 < r)
    (h : r*v^2 < a*k) :
    (1-a)*((k/r - v^2)/2) ≤
      (v^2/2 - k/r) - ((a⁻¹*v)^2/2 - k/(a*r)) := by
  have he : (v^2/2 - k/r) - ((a⁻¹*v)^2/2 - k/(a*r)) =
      ((1-a)/a) * (((k/r - v^2)/2) + ((k/r - v^2/a)/2)) := by field_simp; ring
  rw [he]
  have ht : v^2/a < k/r := by est [h, hr, ha]
  have hu : v^2 < k/r := lt_of_le_of_lt (by est [ha, ha']) ht
  exact mul_le_mul (by est [ha, ha']) (le_add_of_nonneg_right (by est [ht]))
    (by est [hu]) (by est [ha, ha'])

variable {u : D ι κ d}

theorem drop {a : ℝ} (ha : 0 < a) (ha' : a < 1) (hne : u.b.1 ≠ 0)
    (h : ‖u.b.1‖ * ‖u.b.2‖^2 < a * T.k u.m) :
    (1-a)*margin T u ≤ u.b.H (T.k u.m) - (Bin.scale a a⁻¹ u.b).H (T.k u.m) := by
  simp only [Bin.H, Bin.scale_apply, norm_smul, Real.norm_of_nonneg ha.le,
    Real.norm_of_nonneg (inv_pos.mpr ha).le]
  exact drop_aux ha ha' (norm_pos_iff.mpr hne) h

/-! ### Energy decomposition -/

def pair (m : Mass ι) (q : Config ι d) (j l : ι) :=
  m j * m l / ‖q j - q l‖

def within (m : Mass ι) (q : Config ι d) (j l : ι) :=
  if T.site j = T.site l then pair m q j l else 0

def between (m : Mass ι) (q : Config ι d) (j l : ι) :=
  if T.site j = T.site l then 0 else pair m q j l

variable [Fintype ι]

def cross (m : Mass ι) (q : Config ι d) :=
  (∑ j, ∑ l, between T m q j l)/2

variable {m : Mass ι} [Fintype κ]

theorem within_sum (q : Config ι d) :
    (∑ j, ∑ l, within T m q j l)/2 = pair m q (T.bin 1) (T.bin 0) := by
  have hs i l : within T m q (T.sta i) l = 0 := by
    rw [within, T.site_sta]
    induction l using T.cases_lab
    · rw [T.site_bin, ite_eq_right (Y.station_ne_traveler _)]
    · rw [T.site_sta]
      split_ifs with he
      · rw [Y.station_injective he]
        simp [pair]
      · rfl
  rw [T.sum_lab]
  simp only [hs, Finset.sum_const_zero, add_zero]
  rw [T.sum_lab, T.sum_lab]
  simp only [within, T.site_bin, T.site_sta, ite_true,
    ite_eq_right (Y.station_ne_traveler _).symm, Finset.sum_const_zero, pair,
    sub_self, norm_zero, div_zero]
  rw [norm_sub_rev]
  ring

theorem U_lay (hm : m.Pos) (y : V d) (q : Sites κ d) :
    m.U (T.lay m y q) = T.k m / ‖y‖ + cross T m (T.lay m y q) := by
  have hpair (x : Config ι d) (j l : ι) :
      m j * m l / ‖x j - x l‖ = within T m x j l + between T m x j l := by
    unfold within between pair
    split_ifs <;> simp only [add_zero, zero_add]
  rw [Mass.U]
  simp only [hpair, Finset.sum_add_distrib, add_div, within_sum]
  congr 1
  rw [pair, lay_gap T hm, norm_smul, Real.norm_of_nonneg (inv_pos.mpr (T.sqrt_pos hm)).le,
    Train.k, div_eq_mul_inv, mul_inv, inv_inv]
  ring

def replaceBin (z : State ι κ d) (b : Bin d) : Phase ι d :=
  (T.lay z.2.m b.1 z.1.1, T.lay z.2.m b.2 z.2.v)

variable {z : State ι κ d}

theorem energy_formula (hp : z.2.m.Pos) (b : Bin d) :
    z.2.m.H (replaceBin T z b) =
      b.H (T.k z.2.m) + (T.sep z.2.m).K z.2.v - cross T z.2.m (T.lay z.2.m b.1 z.1.1) := by
  dsimp only [Mass.H, replaceBin]
  rw [T.K_lay hp, U_lay T hp, Bin.H]
  abel

theorem write_replace (hp : z.2.m.Pos) (hz : z.2.m.com (phase T z) = 0)
    (b : Bin d) :
    T.write z.2.m 1 (b, (T.read z.2.m 1 (phase T z)).2) = replaceBin T z b := by
  apply Prod.ext
  · rw [T.write_fst, T.pos_read hp 1 hz, inv_one, one_smul, one_smul, sites_phase_fst T z hp]
    rfl
  · rw [T.write_snd, T.vel_read hp 1 hz, sites_phase_snd T z hp]
    rfl

/-! ### Cross potential bound -/

theorem potential_loss {a k M : ℝ} (ha : 0 < a) (ha' : a < 1) (hk : 0 < k)
    (hM : 0 < M) {x y : V d} (hx : k ≤ ‖x‖) (hy : ‖y‖ ≤ k/2) :
    M / ‖y+x‖ - M / ‖a • y+x‖ ≤ ((1-a)/(k/2)^2) * (M*‖y‖) := by
  have hr : k/2 ≤ ‖y+x‖ := by
    have h := norm_add_le (-y) (y+x)
    rw [neg_add_cancel_left, norm_neg] at h
    est [hx, hy, h]
  have hs : k/2 ≤ ‖a • y+x‖ := by
    have h := norm_add_le (-(a • y)) (a • y+x)
    rw [neg_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ha.le] at h
    est [ha, ha', hx, hy, h]
  have ht := norm_sub_norm_le (a • y+x) (y+x)
  rw [add_sub_add_right_eq_sub, norm_sub_rev,
    show y - a • y = (1-a) • y by rw [sub_smul, one_smul], norm_smul,
    Real.norm_of_nonneg (sub_nonneg.mpr ha'.le)] at ht
  generalize ‖a • y+x‖ = s at *
  generalize ‖y+x‖ = r at *
  rw [div_sub_div _ _ (by est [hr, hk]) (by est [hs, hk])]
  calc
    _ ≤ (M*((1-a)*‖y‖)) / (r*s) :=
      div_le_div_of_nonneg_right (by est [ht, hM]) (by est [hr, hs, hk])
    _ ≤ (M*((1-a)*‖y‖)) / (k/2)^2 :=
      div_le_div_of_nonneg_left (by est [ha', hM]) (by est [hk]) (by est [hr, hs, hk])
    _ = _ := by ring

def diff (u : D ι κ d) (j l : ι) :=
  (T.offset u.m j - T.offset u.m l) • u.b.1

def weight (u : D ι κ d) :=
  (∑ j, ∑ l, (u.m j * u.m l) * ‖diff T u j l‖)/2

variable {a k : ℝ}

omit [Fintype κ] in
theorem cross_loss (ha : 0 < a) (ha' : a < 1) (hk : 0 < k) (hp : z.2.m.Pos)
    (hz : Large allEdges k z.1) (hd : ∀ j l, ‖diff T z.2 j l‖ ≤ k/2) :
    cross T z.2.m (T.lay z.2.m z.2.b.1 z.1.1) -
      cross T z.2.m (T.lay z.2.m (a • z.2.b.1) z.1.1) ≤ ((1-a)/(k/2)^2) * weight T z.2 := by
  unfold cross weight
  rw [← sub_div, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ zero_le_two
  simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => ?_
  have hm := mul_pos (hp j) (hp l)
  by_cases he : T.site j = T.site l
  · rw [between, between, ite_eq_left he, ite_eq_left he, sub_self]
    est [ha', hm]
  have hgap (y) : T.lay z.2.m y z.1.1 j - T.lay z.2.m y z.1.1 l =
      (T.offset z.2.m j - T.offset z.2.m l) • y + delta (T.site j, T.site l) z.1 := by
    rw [T.lay_apply, T.lay_apply, sub_smul, add_sub_add_comm]
    rfl
  rw [between, between, ite_eq_right he, ite_eq_right he, pair, pair, hgap, hgap, smul_comm _ a]
  exact potential_loss ha ha' hk hm (hz _ he) (hd j l)

/-! ### Good order -/

variable {T}

theorem good (hu : Regular T s z.2) (hk : 0 < k) (hz : Large allEdges k z.1)
    (hd : ∀ j l, ‖diff T z.2 j l‖ ≤ k/2)
    (hmargin : weight T z.2 / (k/2)^2 < margin T z.2)
    (hc : z.2.m.com (phase T z) = 0) :
    T.Good z.2.m (phase T z) := by
  have he := binary_phase T z hu.mass
  refine ⟨hc, ?_, he.symm ▸ hu.ne, he.symm ▸ hu.apo, ?_⟩
  · rw [T.rad_zero_iff hu.mass, he]
    exact hu.stop
  · intro a ha ha' ha''
    rw [he] at ha'' ⊢
    rw [write_replace T hu.mass hc, show phase T z = replaceBin T z z.2.b from rfl,
      energy_formula T hu.mass, energy_formula T hu.mass]
    have hl := (cross_loss T ha ha' hk hu.mass hz hd).trans_lt
      (show _ < (1-a)*margin T z.2 by
        rw [div_mul_eq_mul_div, mul_div_assoc]
        exact mul_lt_mul_of_pos_left hmargin (sub_pos.mpr ha'))
    have hs := hl.trans_le (drop T ha ha' hu.ne ha'')
    rw [Bin.scale_apply] at hs ⊢
    est [hs]

theorem eventually_le_top {L : Filter ℝ} {f g : ℝ → ℝ} {x : ℝ}
    (hf : Tendsto f L (𝓝 x)) (hg : Tendsto g L atTop) :
    ∀ᶠ k in L, f k ≤ g k := by
  obtain ⟨y, hy⟩ := exists_gt x
  filter_upwards [hf.eventually (ge_mem_nhds hy), hg.eventually (eventually_ge_atTop y)]
    with k ha hb using ha.trans hb

theorem eventually_good {L : Filter ℝ} (hL : L ≤ atTop)
    (hu : Regular T s u)
    {z : ℝ → State ι κ d} (hz : Tendsto (fun k => (z k).2) L (𝓝 u)) :
    ∀ᶠ k in L, Regular T s (z k).2 → Large allEdges k (z k).1 →
      (z k).2.m.com (phase T (z k)) = 0 → T.Good (z k).2.m (phase T (z k)) := by
  have hm := ncAt_m (NCAt.id (x := u))
  have hb := ncAt_b (NCAt.id (x := u))
  have ho := T.ncAt_offset hm hu.mass
  have hdiff (j l) : ContinuousAt (fun u => diff T u j l) u :=
    (((ho.apply j).sub (ho.apply l)).smul hb.fst).continuousAt
  have hw : ContinuousAt (weight T) u := by
    unfold weight ContinuousAt
    refine Tendsto.div_const (tendsto_finsetSum _ fun j _ =>
      tendsto_finsetSum _ fun l _ => ?_) _
    exact ((hm.apply j).mul (hm.apply l)).continuousAt.mul (hdiff j l).norm
  have hc : ContinuousAt (margin T) u :=
    (((T.ncAt_k hm hu.mass).continuousAt.div hb.fst.continuousAt.norm
      (norm_ne_zero_iff.mpr hu.ne)).sub
      (hb.snd.continuousAt.norm.pow 2)).div_const _
  have hp : 0 < margin T u := by
    unfold margin
    est [hu.apo, norm_pos_iff.mpr hu.ne]
  have ht := (tendsto_id.mono_left hL).atTop_div_const zero_lt_two
  have ht' := (tendsto_pow_atTop (n := 2) (by decide)).comp ht
  have hd : ∀ᶠ k in L, ∀ j l, ‖diff T (z k).2 j l‖ ≤ k/2 :=
    eventually_all.mpr fun j => eventually_all.mpr fun l =>
      eventually_le_top ((hdiff j l).norm.tendsto.comp hz) ht
  filter_upwards [(eventually_gt_atTop 0).filter_mono hL, hd,
    ((hw.tendsto.comp hz).div_atTop ht').eventually_lt (hc.tendsto.comp hz) hp]
    with k hk hd' he
  exact fun hr hl => good hr hk hl hd' he

end

/-! ## Proof of the step specification

Here we finish the passage to physical flows and the uniform estimates. Along
ultrafilters at infinity, the step data (including compactifying parameters,
not the initial sites or clock) converge to regular free data; thus we can
apply the local analysis. This gives the true apocenter return. It also lets us
read off safety estimates over the step from the limits.
-/

section
variable {ι κ : Type} {d : ℕ} (T : Train ι κ) (s : Side)
variable [Fintype ι] [Fintype κ]

/-! ### Physical apocenter return -/

structure Ready (A : Set (Edge κ)) (k : ℝ) (z : State ι κ d) : Prop where
  reg : Regular T s z.2
  sep : Separated A z.1
  cert : Certified T s (load A z)
  dur : s.time (duration T s (load A z)) ∈ Icc k⁻¹ k
  transverse : rate T (load A z) (launch T z.2) < 0

variable {T s} {A : Set (Edge κ)} {i : Option κ}

namespace Ready

variable {k : ℝ} {z : State ι κ d} (hz : Ready T s A k z)

include hz

theorem jump_eq :
    jump T s A z = (z.1 + (response T s (load A z)).1, (response T s (load A z)).2) := by
  rw [jump, hz.reg.response_eq]
  apply Prod.ext
  · rw [Prod.fst_add, Prod.fst_sub, add_assoc, add_sub_cancel]
  · rw [Prod.snd_add, Prod.snd_sub, add_sub_cancel]

theorem mass : (jump T s A z).2.m = z.2.m := by rw [hz.jump_eq]; rfl

theorem consistent : Consistent T s (jump T s A z).2 := by
  rw [hz.jump_eq]
  exact consistent_record T s _ hz.cert.returns.2 _

theorem clock :
    (jump T s A z).1.2 - z.1.2 = duration T s (load A z) := by
  rw [hz.jump_eq, Prod.snd_add, add_sub_cancel_left]
  rfl

theorem phase_eq :
    phase T (jump T s A z) =
      lab T z.1 (arc T (load A z) (duration T s (load A z))) := by
  rw [hz.jump_eq]
  let y := arc T (load A z) (duration T s (load A z))
  apply Prod.ext
  · change T.lay z.2.m (T.relBin z.2.m y.1) (z.1.1 + T.sites z.2.m y.1) =
      T.spread z.1.1 + y.1
    have h := T.lay_sites hz.reg.mass y.1
    rw [Train.lay] at h ⊢
    rw [map_add, add_left_comm, h]
  · exact T.lay_sites hz.reg.mass y.2

/-- Advance in either mode. Even on the whole comparison interval used in the
closest-root convention, the physical flow is defined and exactly related. -/
theorem physical {ν : Type} [Fintype ν] (m : Mass ν) (pr : Phase ι d → Phase ν d)
    (b : Phase ν d → Bin d) (hb : ∀ y, b (pr y) = T.binary z.2.m y)
    (hf : ∀ t ∈ times T (load A z), t ∈ (m.vf d).times (pr (phase T z)) ∧
      (m.vf d).flow t (pr (phase T z)) = pr (lab T z.1 (arc T (load A z) t))) :
    (jump T s A z).1.2 - z.1.2 ∈ (m.vf d).times (pr (phase T z)) ∧
    K.advance m (T.k z.2.m) b s (pr (phase T z), z.1.2) =
      (pr (phase T (jump T s A z)), (jump T s A z).1.2) := by
  have ht : Advance.time m (T.k z.2.m) b s (pr (phase T z)) =
      duration T s (load A z) := by
    dsimp only [Advance.time, duration]
    rw [hb, binary_phase T z hz.reg.mass]
    rw [show per (T.k z.2.m) s z.2.b = cycle T s (load A z).1 from rfl]
    refine congrArg (_ * ·) (ratio_eq fun r hr => ?_)
    obtain ⟨hm, he⟩ := hz.cert r hr
    obtain ⟨hm', hf'⟩ := hf _ hm
    dsimp only [Advance.hit]
    rw [hf', hb, binary_lab]
    exact (and_iff_right hm').trans he
  obtain ⟨hm, he⟩ := hf _ hz.cert.returns.1
  rw [hz.clock, Advance.apply, ht, he, hz.phase_eq]
  exact ⟨hm, Prod.ext rfl (by dsimp only; rw [← hz.clock, add_sub_cancel])⟩

omit hz

theorem isolated (hz : Ready T s (dockEdges i) k z) :
    IsoStep T i s k z (jump T s (dockEdges i) z) := by
  obtain ⟨hm, he⟩ := hz.physical ((T.dock i).triple z.2.m) (part T i)
    (obs T i z.2.m) (obs_part T i hz.reg.mass) (fun _ => flow_dock T i hz.sep)
  refine ⟨hz.mass, hz.consistent, ?_, ?_, hm, he, ?_⟩
  · rw [hz.clock]; exact hz.dur
  · intro j hj
    rw [hz.jump_eq]
    let w := load (dockEdges i) z
    change T.sites z.2.m (arc T w (duration T s w)).2 (Y.station j) = _
    rw [T.sites_station]
    exact inert_dock T i z _ j hj
  · have hr := hz.transverse
    unfold rate at hr
    dsimp only [load] at hr
    rw [binary_launch T hz.reg.mass] at hr
    dsimp only
    rw [← vec_dock T i hz.sep hz.cert.returns.1, obs_part T i hz.reg.mass]
    exact hr

end Ready

/-! ### Large-cutoff estimates by compactness -/

variable {L : Ultrafilter ℝ}

theorem ultra_all {X : Type} [Nonempty X] {F : ℝ → X → Prop}
    (h : ∀ x : ℝ → X, ∀ᶠ k in L, F k (x k)) :
    ∀ᶠ k in L, ∀ x, F k x := by
  let pick k := Classical.epsilon fun x => ¬ F k x
  exact (h pick).mono fun k hk x => by
    by_contra hx
    exact Classical.epsilon_spec (p := fun x => ¬ F k x) ⟨x, hx⟩ hk

theorem ultra_compact {X : Type} [TopologicalSpace X] {P : Set X} (hP : IsCompact P)
    {x : ℝ → X} (hx : ∀ᶠ k in L, x k ∈ P) :
    ∃ u ∈ P, Tendsto x L (𝓝 u) :=
  hP.ultrafilter_le_nhds' (L.map x) hx

variable {u : D ι κ d} {P : Set (D ι κ d)}

section
variable (hL : L.toFilter ≤ atTop)
include hL

theorem compact_limit (hP : IsCompact P) {v : ℝ → D ι κ d}
    (hv : ∀ᶠ k in L, Near P k (v k)) :
    ∃ u ∈ P, Tendsto v L (𝓝 u) := by
  let x := fun k => Classical.epsilon fun y => y ∈ P ∧ dist (v k) y ≤ 2/k
  have hx : ∀ᶠ k in L, x k ∈ P ∧ dist (v k) (x k) ≤ 2/k :=
    hv.mono fun _ h => Classical.epsilon_spec h
  obtain ⟨u, hu, ht⟩ := ultra_compact hP (hx.mono fun _ h => h.1)
  refine ⟨u, hu, ht.congr_dist (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    ?_ ((tendsto_const_nhds (x := 2)).div_atTop (tendsto_id.mono_left hL)))⟩
  exact hx.mono fun k h => (dist_comm (x k) (v k)).trans_le h.2

theorem interval {x : ℝ → ℝ} {y : ℝ} (hx : Tendsto x L (𝓝 y)) (hy : 0 < y) :
    ∀ᶠ k in L, x k ∈ Icc k⁻¹ k := by
  filter_upwards [(tendsto_inv_atTop_zero.mono_left hL).eventually_lt hx hy,
    eventually_le_top hx (tendsto_id.mono_left hL)] with k h₁ h₂
  exact ⟨h₁.le, h₂⟩

theorem binary_range {b : ℝ → Bin d} {c : ℝ → ℝ} {b₀ : Bin d} {c₀ : ℝ}
    (hb : Tendsto b L (𝓝 b₀)) (hc : Tendsto c L (𝓝 c₀)) (hEll : Elliptic c₀ b₀) :
    ∀ᶠ k in L, ‖(b k).1‖ ∈ Icc k⁻¹ k ∧ (b k).H (c k) ∈ Icc (-k) (-k⁻¹) ∧ k⁻¹ ≤ ‖(b k).G‖ := by
  have ht : Tendsto (fun k => (b k).H (c k)) L (𝓝 (b₀.H c₀)) :=
    ((hb.snd_nhds.norm.pow 2).div_const 2).sub
      (hc.div hb.fst_nhds.norm (norm_ne_zero_iff.mpr hEll.ne))
  have hg : Tendsto (fun k => (b k).G) L (𝓝 b₀.G) :=
    (differentiable_G _).continuousAt.tendsto.comp hb
  filter_upwards [interval hL hb.fst_nhds.norm (norm_pos_iff.mpr hEll.ne),
    interval hL ht.neg (neg_pos.mpr hEll.energy), interval hL hg.norm (norm_pos_iff.mpr hEll.ang)]
    with k hq he hang
  exact ⟨hq, ⟨neg_le.mp he.2, le_neg.mp he.1⟩, hang.1⟩

end

variable {z : ℝ → State ι κ d}

variable (T s) in
structure Study (L : Ultrafilter ℝ) (A : Set (Edge κ)) (z : ℝ → State ι κ d)
    (u : D ι κ d) : Prop where
  large_k : L.toFilter ≤ atTop
  limit : Tendsto (fun k => (z k).2) L (𝓝 u)
  reg : Regular T s u
  consistent : ∀ᶠ k in L, Consistent T s (z k).2
  gaps : ∀ᶠ k in L, Large A k (z k).1

namespace Study

variable (H : Study T s L A z u)
include H

theorem limit_load : Tendsto (fun k => load A (z k)) L (𝓝 (u,0)) := by
  apply H.limit.prodMk_nhds
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    ((tendsto_const_nhds (x := 1)).div_atTop (tendsto_id.mono_left H.large_k))
  filter_upwards [H.gaps, (eventually_ge_atTop 1).filter_mono H.large_k] with k h hk
  exact h.norm_pack hk

theorem limit_time : Tendsto (fun k => duration T s (load A (z k))) L (𝓝 (cycle T s u)) := by
  rw [← H.reg.duration_eq]
  exact H.reg.ncAt_duration.continuousAt.tendsto.comp H.limit_load

theorem ready : ∀ᶠ k in L, Ready T s A k (z k) := by
  have hd := interval H.large_k ((s.continuous_time.tendsto _).comp H.limit_time) H.reg.cycle_pos
  filter_upwards [H.limit.eventually H.reg.eventually, H.consistent, H.gaps,
    (eventually_gt_atTop 0).filter_mono H.large_k, H.limit_load.eventually H.reg.certified, hd,
    H.limit_load.eventually H.reg.transverse] with k h hc hg hk he hd ht
  exact ⟨h hc, hg.separated hk, he, hd, ht⟩

end Study

/-! ### Safety in full mode -/

namespace Study

variable (H : Study T s L allEdges z u)
include H

variable {y : ℝ → Phase ι d} {y₀ : Phase ι d}

theorem sep_pair (hy : Tendsto y L (𝓝 y₀)) (hs : Split T y₀.1) {j l : ι} (hn : j ≠ l) :
    ∀ᶠ k in L,
      k⁻¹ ≤ ‖(lab T (z k).1 (y k)).1 j - (lab T (z k).1 (y k)).1 l‖ := by
  have hj := tendsto_pi_nhds.mp hy.fst_nhds
  have h := ((hj j).sub (hj l)).norm
  by_cases he : T.site j = T.site l
  · simp only [lab_sub, he, delta, sub_self, zero_add]
    exact (interval H.large_k h
      (norm_pos_iff.mpr (sub_ne_zero.mpr (hs.sep he hn)))).mono fun _ h => h.1
  · filter_upwards [eventually_le_top ((tendsto_inv_atTop_zero.mono_left H.large_k).add h)
      (tendsto_id.mono_left H.large_k), H.gaps] with k hle hg
    rw [lab_sub]
    have hgap := hg (T.site j, T.site l) he
    have ht (a b : V d) : ‖a‖ - ‖b‖ ≤ ‖a+b‖ := by
      simpa only [norm_neg, sub_neg_eq_add] using norm_sub_norm_le a (-b)
    exact (le_sub_iff_add_le.mpr (hle.trans hgap)).trans (ht ..)

theorem sep (hy : Tendsto y L (𝓝 y₀)) (hs : Split T y₀.1) :
    ∀ᶠ k in L, k⁻¹ ≤ minSep (lab T (z k).1 (y k)).1 := by
  let Q k := (lab T (z k).1 (y k)).1
  have he : ∀ᶠ k in L, ∀ j l, j ≠ l → k⁻¹ ≤ ‖Q k j - Q k l‖ :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ =>
      eventually_all.mpr fun hn => H.sep_pair hy hs hn
  filter_upwards [he] with k hk
  have : Nontrivial ι := T.bin_injective.nontrivial
  obtain ⟨j, l, hn, heq⟩ := exists_minSep (Q k)
  exact (hk j l hn).trans_eq heq.symm

theorem safe_lab (hy : Tendsto y L (𝓝 y₀)) (hs : Split T y₀.1)
    (hEll : Elliptic (T.k u.m) (T.binary u.m y₀)) :
    ∀ᶠ k in L, Safe T k (z k) (lab T (z k).1 (y k)) := by
  have hid := NCAt.id (x := (u,y₀))
  have hm := ncAt_m hid.fst
  have ht := H.limit.prodMk_nhds hy
  have hb := binary_range H.large_k
    ((T.ncAt_binary hm H.reg.mass hid.snd).continuousAt.tendsto.comp ht)
    ((T.ncAt_k hm H.reg.mass).continuousAt.tendsto.comp ht) hEll
  have hk := tendsto_id.mono_left H.large_k
  filter_upwards [H.sep hy hs, eventually_le_top hy.fst_nhds.norm hk,
    eventually_le_top hy.snd_nhds.norm hk, hb] with k hsep hdisp hspeed he
  refine ⟨?_, hsep, hspeed, ?_, ?_, ?_⟩
  · rw [lab, add_sub_cancel_left]
    exact hdisp
  · rw [binary_lab]; exact he.1
  · rw [binary_lab]; exact he.2.2
  · rw [binary_lab]; exact he.2.1.2

theorem safe_time {t : ℝ → ℝ} {τ : ℝ} (ht : Tendsto t L (𝓝 τ)) :
    ∀ᶠ k in L, Safe T k (z k) (((z k).2.m.vf d).flow (t k) (phase T (z k))) := by
  have hw := H.limit_load.prodMk_nhds ht
  obtain ⟨ha, he⟩ := H.reg.arc_local τ
  have hf := H.reg.free τ
  have hs := H.safe_lab (ha.continuousAt.tendsto.comp hw) hf.split hf.elliptic
  filter_upwards [H.ready, hw.eventually he, hs] with k hk he' hs'
  rw [(flow_all T hk.sep he').2]
  exact hs'

theorem safe : ∀ᶠ k in L, ∀ t ∈ uIcc 0 (duration T s (load allEdges (z k))),
    Safe T k (z k) (((z k).2.m.vf d).flow t (phase T (z k))) := by
  apply ultra_all
  intro t
  rw [Ultrafilter.eventually_imp]
  intro ht
  obtain ⟨B, hB⟩ := exists_gt |cycle T s u|
  have ht' : ∀ᶠ k in L, t k ∈ Icc (-B) B := by
    filter_upwards [ht, H.limit_time.abs.eventually (ge_mem_nhds hB)] with k hk hb
    exact (ordConnected_Icc.uIcc_subset
      (abs_le.mp (abs_zero.trans_le ((abs_nonneg _).trans hB.le))) (abs_le.mp hb)) hk
  obtain ⟨τ, -, htau⟩ := ultra_compact isCompact_Icc ht'
  exact H.safe_time htau

theorem spacing : ∀ᶠ k in L, ∀ t ∈ Ioc 0 k⁻¹,
    T.rad (((z k).2.m.vf d).flow (s.time t) (phase T (z k))) ≠ 0 := by
  apply ultra_all
  intro t
  rw [Ultrafilter.eventually_imp]
  intro ht
  have ht' : Tendsto (fun k => s.time (t k)) L (𝓝 0) := by
    have ht0 : Tendsto t L (𝓝 0) :=
      squeeze_zero' (ht.mono fun _ h => h.1.le) (ht.mono fun _ h => h.2)
        (tendsto_inv_atTop_zero.mono_left H.large_k)
    rw [← s.time_zero]
    exact (s.continuous_time.tendsto _).comp ht0
  filter_upwards [H.ready, ht, (H.limit_load.prodMk_nhds ht').eventually H.reg.spacing]
    with k hk ht he
  have hn : s.time (t k) ≠ 0 := by
    intro e
    apply ht.1.ne'
    rw [← s.time_time (t k), e, s.time_zero]
  rw [(flow_all T hk.sep he.1).2, ne_eq, T.rad_zero_iff hk.reg.mass, binary_lab]
  exact he.2 hk.reg hn

theorem full : ∀ᶠ k in L, FullStep T s k (z k) (jump T s allEdges (z k)) := by
  filter_upwards [H.ready, H.safe, H.spacing, eventually_good H.large_k H.reg H.limit,
    H.gaps] with k hk hs hn hg hgap
  obtain ⟨hm, he⟩ := hk.physical (z k).2.m id (T.binary (z k).2.m)
    (fun _ => rfl) (fun _ => flow_all T hk.sep)
  exact ⟨hk.mass, hk.consistent, hk.clock.symm ▸ hk.dur, hm, he,
    hk.clock.symm ▸ hs, hn, hg hk.reg hgap⟩

end Study

/-! ### Assembly -/

variable (i)
variable (hP : IsCompact P) (hreg : ∀ u ∈ P, Regular T s u) (hL : L.toFilter ≤ atTop)

include hP hreg hL

theorem range_near : ∀ᶠ k in L, ∀ v, Near P k v →
    ‖v.b.1‖ ∈ Icc k⁻¹ k ∧ v.b.H (T.k v.m) ∈ Icc (-k) (-k⁻¹) := by
  refine ultra_all fun v => Ultrafilter.eventually_imp.mpr fun hv => ?_
  obtain ⟨u, hu, ht⟩ := compact_limit hL hP hv
  have hr := hreg u hu
  have hid := NCAt.id (x := u)
  exact (binary_range hL ((ncAt_b hid).continuousAt.tendsto.comp ht)
    ((T.ncAt_k (ncAt_m hid) hr.mass).continuousAt.tendsto.comp ht) hr.elliptic).mono
    fun _ h => ⟨h.1, h.2.1⟩

theorem eventual_iso :
    ∀ᶠ k in L, ∀ z ∈ IsoZone i P k, Consistent T s z.2 →
      IsoStep T i s k z ((maps T i s).iso z) := by
  refine ultra_all fun z => Ultrafilter.eventually_imp.mpr fun hz =>
    Ultrafilter.eventually_imp.mpr fun hc => ?_
  obtain ⟨u, hu, ht⟩ := compact_limit hL hP (v := fun k => (z k).2) (hz.mono fun _ h => h.1)
  have H : Study T s L (dockEdges i) z u :=
    ⟨hL, ht, hreg u hu, hc, hz.mono fun _ h => large_iso h⟩
  exact H.ready.mono fun _ hk => hk.isolated

theorem eventual_full :
    ∀ᶠ k in L, ∀ z ∈ FullZone i P k, Consistent T s z.2 →
      FullStep T s k z ((maps T i s).full z) := by
  refine ultra_all fun z => Ultrafilter.eventually_imp.mpr fun hz =>
    Ultrafilter.eventually_imp.mpr fun hc => ?_
  obtain ⟨u, hu, ht⟩ := compact_limit hL hP (v := fun k => (z k).2) (hz.mono fun _ h => h.1.1)
  have H : Study T s L allEdges z u :=
    ⟨hL, ht, hreg u hu, hc, hz.mono fun _ h => large_full h⟩
  exact H.full

theorem eventual_package : ∀ᶠ k in L, Package T i s P (maps T i s) k := by
  filter_upwards [(bounds i hP hreg).filter_mono hL, (ncOn_jump hP hreg).filter_mono hL,
    range_near hP hreg hL, eventual_iso i hP hreg hL, eventual_full i hP hreg hL]
    with k hb hn hr hi hf
  refine ⟨hb, ?_, ?_, fun v hv => (hr v hv).1, fun v hv => (hr v hv).2, hi, hf⟩
  · exact (hn (dockEdges i)).mono fun _ hz => ⟨hz.1, large_iso hz⟩
  · exact (hn allEdges).mono fun _ hz => ⟨hz.1.1, large_full hz⟩

end

public theorem spec : Spec := by
  intro ι κ _ _ d _ T i s P hP hreg
  exact ⟨maps T i s, mem_iff_ultrafilter.mpr fun _ hL => eventual_package i hP hreg hL⟩

end OAI.MathematicalPhysics.NewtonianGravity.One.K.Step
