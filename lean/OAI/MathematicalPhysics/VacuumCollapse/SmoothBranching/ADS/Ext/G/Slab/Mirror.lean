module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Density
import Mathlib.MeasureTheory.Function.Jacobian
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord

/-!
# Splitting across the inner sphere

A retraction to exterior parameters which is bounded in both
the weak and strong spaces, by subtracting a localized reflection
extension. In high regularity we get a *clamped* parameter,
not merely smooth up to the sphere. For control of the other
summand (compactly supported, determined by the fill), we include
an approximation lemma allowing coercivity tests on smooth pairs.

Main results at the end of this file.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Mirror

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open scoped Extensions.Matrix

open Filter MeasureTheory Topology Ultra
open scoped ContDiff InnerProductSpace Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open scoped Ultra.Grow
open High

@[expose] public def center : Set X3 := {x | rad x < 3}

def Fits (m : ℝ) : Prop := 0 < m ∧ center ⊆ ball m

theorem fits {m : Hy ℝ} (hp : Ev (0 < m)) (hm : m ≺ 1) : Ev (Fits m) :=
  (hp.and (fitting hm 3)).mono fun k => ⟨k.1, fun y hx => k.2 (show rad y ≤ 3 from le_of_lt hx)⟩

section

/-! ## Geometry of the mirror -/

def gap (x : X3) := rad x - edge

theorem gap_cont : Continuous gap := rad_cont.sub continuous_const

def shell : Set X3 := {x | 0 ≤ gap x ∧ gap x ≤ 1/4}

variable {x : X3}

theorem shell_pos (hx : x ∈ shell) : 0 < rad x := by
  have k : 0 ≤ rad x - edge := hx.1
  linarith [edge_window.1]

theorem shell_sub (hx : x ∈ shell) : x ∈ center := by
  have k : rad x - edge ≤ 1/4 := hx.2
  change rad x < 3
  linarith [edge_window.2]

theorem shell_compact : IsCompact shell :=
  (compact_rad_le 3).of_isClosed_subset (isClosed_Icc.preimage gap_cont)
    (fun y hx => show rad y ≤ 3 from le_of_lt (shell_sub hx))

theorem rad_smul (a : ℝ) (ha : 0 ≤ a) : rad (a • x) = a * rad x := by
  simp [rad, smul_dotProduct, dotProduct_smul, ← mul_assoc, Real.sqrt_mul (mul_self_nonneg _),
    Real.sqrt_mul_self ha]

theorem smooth_ref (k : ℝ) (hx : 0 < rad x) : ContDiffAt ℝ ∞ (reflectPoint k) x :=
  ((contDiffAt_const.sub (contDiffAt_const.mul ((smooth_rad hx).sub contDiffAt_const))).div
    (smooth_rad hx) hx.ne').smul contDiffAt_id

variable {k : ℝ}

def ratio (k : ℝ) := k ∈ Set.Icc 1 2

theorem one : ratio 1 := ⟨le_rfl, one_le_two⟩
theorem two : ratio 2 := ⟨one_le_two, le_rfl⟩

theorem ref_geom (hk : ratio k) (hx : x ∈ shell) :
    let y := reflectPoint k x
    0 < rad y ∧ y ∈ fill ∧ reflectPoint (k⁻¹) y = x := by
  have kp : 0 < k := one_pos.trans_le hk.1
  let r := edge - k * gap x
  have rp : 0 < r := sub_pos.mpr ((mul_le_mul hk.2 hx.2 hx.1 zero_le_two).trans_lt
    ((by norm_num : (2:ℝ)*(1/4) ≤ 1.85).trans_lt edge_window.1))
  have xp := shell_pos hx
  have e : rad (reflectPoint k x) = r :=
    (rad_smul _ (div_pos rp xp).le).trans (div_mul_cancel₀ _ xp.ne')
  refine ⟨e.symm ▸ rp, show rad _ ≤ edge from e.le.trans (sub_le_self _ (mul_nonneg kp.le hx.1)), ?_⟩
  rw [reflectPoint, e, reflectPoint, smul_smul]
  have q : edge - k⁻¹ * (r - edge) = rad x := by
    unfold r gap
    field_simp; ring
  rw [q, show edge - k * (rad x - edge) = r from rfl,
    show (rad x / r) * (r / rad x) = 1 by field_simp, one_smul]

/-! ## Approximations on the core -/

def gate (x : X3) := Real.smoothTransition (2 - 8 * gap x)

def reflected (ξ : Smearing) : Smearing := fun x =>
  gate x • ((3:ℝ) • ξ (reflectPoint 1 x) - (2:ℝ) • ξ (reflectPoint 2 x))

def extend (δ : ℝ) (ξ : Smearing) : Smearing := ξ - clamp δ ξ

variable {m δ : ℝ} {ξ : Smearing}

def small (δ : ℝ) := 0 < δ ∧ δ < 1/16

theorem ev_small : ∀ᶠ δ in 𝓝[>] 0, small δ := Ioo_mem_nhdsGT (by norm_num)

theorem smooth_gap (hx : 0 < rad x) : ContDiffAt ℝ ∞ gap x :=
  (smooth_rad hx).sub contDiffAt_const

theorem smooth_gate (hx : 0 < rad x) : ContDiffAt ℝ ∞ gate x :=
  Real.smoothTransition.contDiff.contDiffAt.comp _
    (contDiffAt_const.sub (contDiffAt_const.mul (smooth_gap hx)))

theorem smooth_reflected (h : ContDiff ℝ ∞ ξ) (hx : 0 < rad x) :
    ContDiffAt ℝ ∞ (reflected ξ) x :=
  (smooth_gate hx).smul
    (((contDiffAt_const (c := (3:ℝ))).smul (h.contDiffAt.comp _ (smooth_ref 1 hx))).sub
      ((contDiffAt_const (c := (2:ℝ))).smul (h.contDiffAt.comp _ (smooth_ref 2 hx))))

theorem low (hs : small δ) (ξ : Smearing) (hx : gap x < δ) :
    clamp δ ξ =ᶠ[𝓝 x] 0 := by
  filter_upwards [gap_cont.continuousAt.eventually (gt_mem_nhds hx)] with y hy
  have l : (rad y - edge)/δ ≤ 1 := (div_le_one hs.1).mpr (le_of_lt hy)
  rw [clamp, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr l), zero_smul, Pi.zero_apply]

theorem smooth_extend (hs : small δ) (h : ContDiff ℝ ∞ ξ) : ContDiff ℝ ∞ (extend δ ξ) := by
  refine h.sub (contDiff_iff_contDiffAt.mpr fun y => ?_)
  by_cases l : gap y < δ
  · exact contDiffAt_const.congr_of_eventuallyEq (low hs ξ l)
  have p : 0 < rad y := by unfold gap at l; linarith [hs.1, edge_window.1]
  exact (Real.smoothTransition.contDiff.contDiffAt.comp _
    (((smooth_gap p).div_const δ).sub contDiffAt_const)).smul
      (h.contDiffAt.sub (smooth_reflected h p))

theorem inside (hs : small δ) (ξ : Smearing) (hx : gap x ≤ 0) :
    extend δ ξ =ᶠ[𝓝 x] ξ :=
  (low hs ξ (hx.trans_lt hs.1)).mono fun _ h => by
    rw [extend, Pi.sub_apply, h, Pi.zero_apply, sub_zero]

theorem high (hs : small δ) (ξ : Smearing) (hx : 2 * δ < gap x) :
    extend δ ξ =ᶠ[𝓝 x] reflected ξ := by
  filter_upwards [gap_cont.continuousAt.eventually (lt_mem_nhds hx)] with y hy
  have l : 2 ≤ (rad y - edge)/δ := (le_div_iff₀ hs.1).mpr (le_of_lt hy)
  rw [extend, Pi.sub_apply, clamp, Real.smoothTransition.one_of_one_le (by linarith),
    one_smul, sub_sub_cancel]
  rfl

theorem far (hs : small δ) (ξ : Smearing) (hx : 1/4 < gap x) :
    extend δ ξ =ᶠ[𝓝 x] 0 := by
  refine (high hs ξ (by linarith [hs.2])).trans ?_
  filter_upwards [gap_cont.continuousAt.eventually (lt_mem_nhds hx)] with y hy
  have e : 1/4 < gap y := hy
  rw [reflected, gate, Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul, Pi.zero_apply]

theorem test_extend (hs : small δ) (h : ContDiff ℝ ∞ ξ) :
    Test center (extend δ ξ) := by
  refine Test.of_support (.of (smooth_extend hs h)) (compact_rad_le (edge+1/4)) ?_ ?_
  · exact fun _ hx => (show rad _ ≤ _ from hx).trans_lt (by linarith [edge_window.2])
  intro y hy
  have k : edge+1/4 < rad y := lt_of_not_ge hy
  exact (far hs ξ (by unfold gap; linarith)).self_of_nhds

theorem test_clamp (f : Fits m) (hs : small δ) (h : Test (ball m) ξ) :
    Test (exterior m) (clamp δ ξ) := by
  have t : Test (ball m) (clamp δ ξ) := by
    rw [← sub_sub_cancel ξ (clamp δ ξ)]
    exact h.sub' ((test_extend hs h.smooth).mono f.2)
  refine ⟨t.smooth, t.cpt, fun y hy => ⟨t.sub hy, fun k => ?_⟩⟩
  exact (notMem_tsupport_iff_eventuallyEq.mpr
    (low hs ξ ((sub_nonpos.mpr k).trans_lt hs.1))) hy

theorem eventual_clamp (h : Test (exterior m) ξ) :
    ∀ᶠ δ in 𝓝[>] 0, clamp δ ξ = ξ := by
  obtain ⟨a, ha, b⟩ := h.compact.exists_forall_le' gap_cont.continuousOn (a := 0)
    (fun _ hx => sub_pos.mpr (lt_of_not_ge (h.sub hx).2))
  have z (y) (hy : gap y < a) : ξ y = 0 :=
    image_eq_zero_of_notMem_tsupport fun k => hy.not_ge (b _ k)
  filter_upwards [ev_small, Ioo_mem_nhdsGT (half_pos ha)] with δ hs ht
  funext y
  by_cases l : gap y < δ
  · exact (low hs ξ l).self_of_nhds.trans
      (z y (by linarith [ht.2])).symm
  by_cases s : 1/4 < gap y
  · exact (sub_eq_zero.mp (far hs ξ s).self_of_nhds).symm
  have hy : y ∈ shell := ⟨hs.1.le.trans (le_of_not_gt l), le_of_not_gt s⟩
  have rz (j) (hj : ratio j) : ξ (reflectPoint j y) = 0 :=
    z _ ((sub_nonpos.mpr (ref_geom hj hy).2.1).trans_lt ha)
  rw [clamp, rz 1 one, rz 2 two, smul_zero, smul_zero, sub_self, smul_zero, sub_zero]
  by_cases i : gap y < a
  · rw [z y i, smul_zero]
  have p : 2 ≤ (rad y - edge)/δ :=
    (le_div_iff₀ hs.1).mpr ((show 2 * δ ≤ a by linarith [ht.2]).trans (le_of_not_gt i))
  rw [Real.smoothTransition.one_of_one_le (by linarith), one_smul]

theorem mix_clamp (δ c : ℝ) (ξ η : Smearing) :
    clamp δ (c • ξ + η) = c • clamp δ ξ + clamp δ η := by
  funext y
  simp only [clamp, Pi.add_apply, Pi.smul_apply]
  module

/-! ## The transition strip

We will pass δ to the limit separately for each test,
so it is enough that the thru-2 jet stays bounded across
the transition strip for fixed data. -/

def dir (x : X3) := (rad x)⁻¹ • x

def coeff (ξ : Smearing) (x : X3) :=
  let b := reflectPoint 1 x
  let c := reflectPoint 2 x
  let u := (2:ℝ) • dir x
  chord (chord ξ) ((x,b),(b,c)) (u, dir x) u

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}

theorem smooth_chord (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (chord f) :=
  contDiff_iff_contDiffAt.mpr fun (_,_) => contDiffAt_chord
    (fun _ _ => h.contDiffAt.of_le (by decide)) (by decide)

theorem chord_eval [CompleteSpace F] (h : ContDiff ℝ ∞ f) (y z : E) :
    chord f (y,z) (y-z) = f y - f z :=
  chord_apply_sub (fun _ _ => h.contDiffAt.of_le (by decide))

end

theorem fine_coeff (h : ContDiff ℝ ∞ ξ) : Fine shell (coeff ξ) := by
  intro y hy
  have hd : ContDiffAt ℝ ∞ dir y :=
    (((smooth_rad (shell_pos hy)).inv (shell_pos hy).ne').smul contDiffAt_id)
  have b := smooth_ref 1 (shell_pos hy)
  have u := (contDiffAt_const (c := (2:ℝ))).smul hd
  exact (((smooth_chord (smooth_chord h)).contDiffAt.comp y
    ((contDiffAt_id.prodMk b).prodMk (b.prodMk (smooth_ref 2 (shell_pos hy))))).clm_apply
      (u.prodMk hd)).clm_apply u

theorem factor (h : ContDiff ℝ ∞ ξ) (hx : 0 < rad x) :
    ξ x - ((3:ℝ) • ξ (reflectPoint 1 x) - (2:ℝ) • ξ (reflectPoint 2 x)) =
      gap x ^ 2 • coeff ξ x := by
  let b := reflectPoint 1 x
  let c := reflectPoint 2 x
  let r := gap x
  let v := dir x
  let u := (2:ℝ) • v
  have p : x - b = r • u := by
    unfold b reflectPoint r gap u v dir
    nth_rw 1 [← one_smul ℝ x]
    rw [← sub_smul, smul_smul, smul_smul]
    congr 1
    field_simp
    ring
  have q : b - c = r • v := by
    unfold b c reflectPoint r gap v dir
    module
  symm
  change r ^ 2 • chord (chord ξ) ((x,b),(b,c)) (u,v) u = _
  have j : r • (u,v) = (x,b) - (b,c) := Prod.ext p.symm q.symm
  rw [sq, mul_smul, ← map_smul, ← smul_apply, ← map_smul, j,
    chord_eval (smooth_chord h), sub_apply]
  have e : r • u = (2:ℝ) • (b-c) := q.symm ▸ smul_comm ..
  nth_rw 1 [← p]
  rw [e, map_smul, chord_eval h, chord_eval h]
  unfold b c
  module

theorem cut_formula (h : ContDiff ℝ ∞ ξ) (hx : x ∈ shell) (l : gap x < 1/8) (δ : ℝ) :
    clamp δ ξ =ᶠ[𝓝 x] fun y =>
      Real.smoothTransition (gap y / δ - 1) • ((gap y * gap y) • coeff ξ y) := by
  filter_upwards [gap_cont.continuousAt.eventually (gt_mem_nhds l),
    rad_cont.continuousAt.eventually (lt_mem_nhds (shell_pos hx))] with y hi hp
  have e : rad y - edge < 1/8 := hi
  rw [clamp, Real.smoothTransition.one_of_one_le (x := 2 - _) (by linarith), one_smul,
    factor h hp, sq]
  rfl

theorem bound_extend (h : ContDiff ℝ ∞ ξ) {y : Hy X3} {s : Hy ℝ}
    (hs : Ev (small s)) (hy : Ev (y ∈ shell)) :
    Track true y 1 (extend s ξ) 1 := by
  rcases caseEv (2 * s < gap y) with hi|hi
  · exact (Track.compact true shell_compact hy
      (fun _ ht => smooth_reflected h (shell_pos ht))).congr
        ((hs.and hi).mono fun t => high t.1 ξ t.2)
  apply (Track.compact true shell_compact hy (.of h)).sub
  have pos := hs.mono (fun k => k.1)
  have b : s ≲ 1 := by ugrow [pos, hs.mono (fun k => k.2)]
  have z : gap y ≲ s := by ugrow [hy.mono (fun k => k.1), hi.mono le_of_not_gt]
  have g : Track true y s gap s :=
    (Track.compact true shell_compact hy
      (fun _ ht => smooth_gap (shell_pos ht))).zoom b pos (by vgrow [z]) (by ugrow [])
  have c : Track true y s (clamp s ξ) (s^2) := by
    have l : Ev (gap y < 1/8) :=
      (hs.and hi).mono fun t => by linarith [t.1.2, t.2]
    have u := (Track.compact true shell_compact hy (fine_coeff h)).small b pos
    exact (((g.step s .rfl).smul ((g.mul g).smul u)).mono
      (show 1 * ((s*s)*1) ≲ s^2 by ugrow [])).congr
        ((hy.and l).mono fun t => cut_formula h t.1 t.2 s)
  exact
    { cd := c.cd
      val := by ugrow [c.val, b]
      der := by ugrow [c.der, b]
      second := fun _ => by ugrow [c.second rfl] }

def jet (f : Smearing) (y : X3) := ‖f y‖ + ‖D f y‖ + ‖DD f y‖

theorem real_bound (h : ContDiff ℝ ∞ ξ) :
    ∃ M : ℝ, 0 < M ∧ ∀ δ, small δ → ∀ y ∈ shell, jet (extend δ ξ) y ≤ M := by
  obtain ⟨M, hp, k⟩ := uniformizeBound
    (fun z : ℝ × X3 => small z.1 ∧ z.2 ∈ shell) (fun z => jet (extend z.1 ξ) z.2)
    (fun _ => 1) (by
      intro z hz
      have t := bound_extend h hz.left hz.right
      unfold jet
      ugrow [t.val, t.der, t.second rfl])
  refine ⟨M, hp, fun δ hd y hy => (le_abs_self _).trans ?_⟩
  simpa using (ev_const.mp k) (δ,y) ⟨hd,hy⟩

/-- Strip on the exterior side only. -/
def strip (a : ℝ) : Set X3 := shell ∩ gap ⁻¹' Set.Ioc 0 a

theorem strip_meas (a : ℝ) : MeasurableSet (strip a) :=
  shell_compact.measurableSet.inter (measurableSet_Ioc.preimage gap_cont.measurable)

theorem strip_fin (a : ℝ) : volume (strip a) ≠ ⊤ :=
  ((measure_mono Set.inter_subset_left).trans_lt shell_compact.measure_lt_top).ne

theorem strip_thin {c : ℝ} (hp : 0 < c) :
    ∃ a, 0 < a ∧ volume.real (strip a) < c := by
  let r : ℕ → ℝ := fun n => 1/(n+1:ℝ)
  have e : (⋂ n, strip (r n)) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro y hy
    have h := Set.mem_iInter.mp hy
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (h 0).2.1
    exact hn.not_ge (h n).2.2
  have k : Antitone (fun n => strip (r n)) := by
    intro i j l x hx
    exact ⟨hx.1, hx.2.1, hx.2.2.trans
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right l 1))⟩
  have t := tendsto_measure_iInter_atTop (fun _ => (strip_meas _).nullMeasurableSet) k
    ⟨0, strip_fin _⟩
  rw [e, measure_empty] at t
  have u := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp t
  rw [ENNReal.toReal_zero] at u
  obtain ⟨n, hn⟩ := (u.eventually (gt_mem_nhds hp)).exists
  exact ⟨r n, by unfold r; positivity, hn⟩

end

section

variable {ξ : Hy Smearing} {ε : Hy ℝ}

theorem strip_pool (a : Hy ℝ) :
    Pool fun x t => Ev (x ∈ strip a) → 1 ≲ volume.real (strip a) * t^2 := by
  let f : Hy (X3 → ℝ) := (strip a).indicator (fun _ => 1)
  have hf : Ev (Integrable f) :=
    .of_forall ((integrable_indicator_iff (strip_meas _)).mpr (integrableOn_const (strip_fin _)))
  have hn : Ev (∀ x, 0 ≤ f x) := .of_forall (fun _ => Set.indicator_nonneg
    (fun _ _ => zero_le_one) _)
  have e : Ev ((∫ x, f x) = volume.real (strip a)) := .of_forall (by
    unfold f
    intro
    rw [integral_indicator (strip_meas _), setIntegral_const, smul_eq_mul, mul_one])
  pool_with [Pool.of_lone hf hn]
  intro x t k hx
  have j : Ev (f x = 1) := hx.mono fun h => Set.indicator_of_mem h _
  ugrow [j, k, e]

theorem strip_track (h : Ev (ContDiff ℝ ∞ ξ)) (hp : Ev (0 < ε)) :
    ∃ a : Hy ℝ, Ev (0 < a) ∧ Pool fun x t => Ev (x ∈ strip a) →
      ∀ δ : Hy ℝ, Ev (small δ) → Track true x 1 (extend δ ξ) (ε*t) := by
  obtain ⟨M, b⟩ := ev_exists.mp (h.mono real_bound)
  obtain ⟨a, p⟩ := ev_exists.mp ((hp.and b.left).mono fun k =>
    strip_thin (pow_pos (div_pos k.1 k.2) 2))
  refine ⟨a, p.left, ?_⟩
  pool_with [strip_pool a]
  intro x t s hx δ hd
  have r : Ev (0 ≤ volume.real (strip a)) := .of_forall measureReal_nonneg
  have u : M ≲ ε * t := by ugrow [s hx, p.right, b.left, r]
  have k := ((b.right.and hd).and hx).mono fun j => j.1.1 _ j.1.2 _ j.2.1
  unfold jet at k
  exact
    { cd := (h.and hd).mono fun j => (smooth_extend j.2 j.1).contDiffAt
      val := by ugrow [k, u]
      der := by ugrow [k, u]
      second := fun _ => by ugrow [k, u] }

end

/-! ## Convergence in the high norm -/

def narrow (δ a : ℝ) := small δ ∧ 2 * δ < a

theorem ev_narrow {a : ℝ} (ha : 0 < a) : ∀ᶠ δ in 𝓝[>] 0, narrow δ a :=
  (ev_small.and (Ioo_mem_nhdsGT (half_pos ha))).mono
    fun _ k => ⟨k.1, by linarith [k.2.2]⟩

theorem off_strip (ξ : Smearing) {δ σ a : ℝ} (h : narrow δ a) (k : narrow σ a)
    {x : X3} (hx : x ∉ strip a) : extend δ ξ =ᶠ[𝓝 x] extend σ ξ := by
  rcases le_or_gt (gap x) 0 with l|l
  · exact (inside h.1 ξ l).trans (inside k.1 ξ l).symm
  rcases le_or_gt (gap x) (1/4) with m|m
  · have hi : a < gap x := lt_of_not_ge fun i => hx ⟨⟨l.le, m⟩,l,i⟩
    exact (high h.1 ξ (h.2.trans hi)).trans (high k.1 ξ (k.2.trans hi)).symm
  · exact (far h.1 ξ m).trans (far k.1 ξ m).symm

theorem size2_zero {ξ : Smearing} {x : X3} (h : ξ =ᶠ[𝓝 x] 0) (m : ℝ) :
    size2 m ξ x = 0 := by
  simp [size2, hval, h.self_of_nhds, D_congr h, show D (D ξ) x = _ from DD_congr h, DD, D_zero]

def wallApprox (m : ℝ) (ξ : Smearing) (δ : ℝ) : W m :=
  (wall m).ι (clamp δ ξ)

def wallLim (m : ℝ) (ξ : Smearing) : W m :=
  limUnder (𝓝[>] 0) (wallApprox m ξ)

section
variable [Ellipse] {m : ℝ} {ξ : Smearing}

theorem cauchy_eps (f : Fits m) (h : Test (ball m) ξ) {r : ℝ} (hr : 0 < r) :
    ∃ a, 0 < a ∧ ∀ δ σ, narrow δ a → narrow σ a →
      dist (wallApprox m ξ δ) (wallApprox m ξ σ) < r := by
  obtain ⟨ε, hp, s⟩ := tiny
  obtain ⟨a, ha, p⟩ := strip_track (ev_const.mpr h.smooth) hp
  apply ev_const.mp
  refine ev_exists.mpr ⟨a, ha.and (ev_forall.mpr fun δ => ev_forall.mpr fun σ =>
    ev_imp.mpr fun hd => ev_imp.mpr fun hs => ?_)⟩
  have td := hd.mono fun k => test_clamp f k.1 h
  have ts := hs.mono fun k => test_clamp f k.1 h
  apply tiny_lt _ hr
  have e : Ev (dist (wallApprox m ξ δ) (wallApprox m ξ σ) =
      ‖(wall m).ι (clamp δ ξ - clamp σ ξ)‖) :=
    (td.and ts).mono fun k => by rw [dist_eq_norm, (valid_wall m).map_sub k.1 k.2]; rfl
  apply (Bound.of_ev_eq e).trans_strict
  apply (wall_size (Bound.const m) ((td.and ts).mono fun k => k.1.sub' k.2)).1.trans_strict
  apply Bound.trans_strict _ s
  simp only [show ∀ d t, clamp d ξ - clamp t ξ = extend t ξ - extend d ξ from
    fun _ _ => by unfold extend; abel]
  apply Pool.ltwo
  pool_with [p]
  intro x t b
  rcases caseEv (x ∈ strip a) with hx|hx
  · have k : Track true x 1 (extend σ ξ - extend δ ξ) (ε * t) :=
      (b hx σ (hs.mono (·.1))).sub (b hx δ (hd.mono (·.1)))
    have hi : Ev (x ∈ shell) := hx.mono fun j => j.1
    have rb := (Track.compact true shell_compact hi (.of smooth_R)).val
    have lb := (Track.compact true shell_compact hi
      ((fine_ℓ_inv m).mono fun _ g => f.2 (shell_sub g))).val
    have q := k.second rfl
    unfold DD at q
    unfold size2 hval
    vgrow [rb, lb, k.val, k.der, q]
  · have z := ((hd.and hs).and hx).mono fun k => size2_zero
      ((off_strip ξ k.1.2 k.1.1 k.2).sub (EventuallyEq.refl ..) |>.trans
        (.of_forall fun _ => sub_self _)) m
    ugrow [z]

theorem wall_tendsto (f : Fits m) (h : Test (ball m) ξ) :
    Tendsto (wallApprox m ξ) (𝓝[>] 0) (𝓝 (wallLim m ξ)) := by
  refine tendsto_nhds_limUnder (cauchy_map_iff_exists_tendsto.mp ?_)
  refine Metric.cauchy_iff.mpr ⟨by infer_instance, fun r hr => ?_⟩
  obtain ⟨a, ha, k⟩ := cauchy_eps f h hr
  refine ⟨wallApprox m ξ '' {δ | narrow δ a}, image_mem_map (ev_narrow ha), ?_⟩
  rintro _ ⟨δ, hd, rfl⟩ _ ⟨σ, hs, rfl⟩
  exact k δ σ hd hs

theorem wall_lin (f : Fits m) : Line (Test (ball m)) (wallLim m) := by
  intro c ξ η h k
  refine tendsto_nhds_unique (wall_tendsto f (h.mix c k))
    ((((wall_tendsto f h).const_smul c).add (wall_tendsto f k)).congr' ?_)
  filter_upwards [ev_small] with δ hd
  simp only [wallApprox, mix_clamp]
  exact ((valid_wall m).lin c (test_clamp f hd h) (test_clamp f hd k)).symm

theorem wall_ext (f : Fits m) (h : Test (exterior m) ξ) : wallLim m ξ = (wall m).ι ξ :=
  tendsto_nhds_unique (wall_tendsto f h.full) (tendsto_const_nhds.congr'
    ((eventual_clamp h).mono fun _ k => congrArg (wall m).ι k.symm))

end

/-! ## Compatibility with low norm -/

def down (m : ℝ) : W m →L[ℝ] He m :=
  adj (incl m) ∘L unpack m ∘L push m

def lowLim (m : ℝ) (ξ : Smearing) : He m :=
  limUnder (𝓝[>] 0) (fun δ => (eCore m).ι (clamp δ ξ))

section
variable {m : ℝ} {ξ : Smearing}

theorem adj_incl (x : He m) : adj (incl m) (incl m x) = x := by
  let i : He m →ₗᵢ[ℝ] H m := ⟨(incl m).toLinearMap, incl_norm⟩
  apply ext_inner_right ℝ
  intro y
  rw [adj, ContinuousLinearMap.adjoint_inner_left]
  exact i.inner_map_map _ _

variable [Ellipse]

theorem down_rule (h : Test (exterior m) ξ) :
    down m ((wall m).ι ξ) = (eCore m).ι ξ := by
  rw [down, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, push_rule h,
    unpack_hat h.full, ← incl_rule h, adj_incl]

theorem down_pair (w : W m) : incl m (down m w) = unpack m (push m w) := by
  refine (valid_wall m).induct (isClosed_eq ((incl m).continuous.comp (down m).continuous)
    ((unpack m).continuous.comp (push m).continuous)) ?_ w
  intro ξ h
  rw [Function.comp_apply, Function.comp_apply, down_rule h,
    incl_rule h, push_rule h, unpack_hat (Test.full h)]

theorem low_tendsto (f : Fits m) (h : Test (ball m) ξ) :
    Tendsto (fun δ => (eCore m).ι (clamp δ ξ)) (𝓝[>] 0) (𝓝 (down m (wallLim m ξ))) :=
  (((down m).continuous.tendsto _).comp (wall_tendsto f h)).congr'
    (ev_small.mono fun _ hd => down_rule (test_clamp f hd h))

theorem low_eq (f : Fits m) (h : Test (ball m) ξ) :
    lowLim m ξ = down m (wallLim m ξ) :=
  (low_tendsto f h).limUnder_eq

theorem low_lin (f : Fits m) : Line (Test (ball m)) (lowLim m) := by
  intro c ξ η h k
  rw [low_eq f (h.mix c k), low_eq f h, low_eq f k, wall_lin f c h k, map_add, map_smul]

theorem low_ext (f : Fits m) (h : Test (exterior m) ξ) :
    lowLim m ξ = (eCore m).ι ξ := by rw [low_eq f h.full, wall_ext f h, down_rule h]

end

/-! ## Pulling estimates out by reflection -/

section

def back (k : ℝ) := reflectPoint k⁻¹
def collar (k : ℝ) := reflectPoint k '' shell
def jac (k : ℝ) (x : X3) := |(fderiv ℝ (back k) x).det|

variable {k : ℝ} (hk : ratio k)

theorem ref_cont (k : ℝ) : ContinuousOn (reflectPoint k) shell :=
  fun _ hx => (smooth_ref k (shell_pos hx)).continuousAt.continuousWithinAt

theorem collar_compact (k : ℝ) : IsCompact (collar k) :=
  shell_compact.image_of_continuousOn (ref_cont k)

include hk

theorem collar_sub : collar k ⊆ fill := by
  rintro _ ⟨x, hx, rfl⟩
  exact (ref_geom hk hx).2.1

theorem back_fine : Fine (collar k) (back k) := by
  rintro _ ⟨x, hx, rfl⟩
  exact smooth_ref _ (ref_geom hk hx).1

theorem jac_cont : ContinuousOn (jac k) (collar k) :=
  fun x hx => (ContinuousLinearMap.continuous_det.abs.continuousAt.comp
    ((back_fine hk x hx).fderiv_right (show 0 + 1 ≤ _ by decide)).continuousAt).continuousWithinAt

theorem pull (g : X3 → ℝ) :
    (∫ x, shell.indicator (fun y => g (reflectPoint k y)) x) =
      ∫ x, (collar k).indicator (fun y => jac k y * g y) x := by
  have l : Set.LeftInvOn (back k) (reflectPoint k) shell :=
    fun _ hx => (ref_geom hk hx).2.2
  have r : Set.LeftInvOn (reflectPoint k) (back k) (collar k) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [l hx]
  have e : back k '' collar k = shell := by
    unfold collar
    rw [Set.image_image, Set.EqOn.image_eq l]
    exact Set.image_id _
  have d : ∀ x ∈ collar k,
      HasFDerivWithinAt (back k) (fderiv ℝ (back k) x) (collar k) x :=
    fun _ hx => ((back_fine hk).diff hx).hasFDerivAt.hasFDerivWithinAt
  have m := (collar_compact k).measurableSet
  rw [integral_indicator shell_compact.measurableSet, integral_indicator m,
    ← e, integral_image_eq_integral_abs_det_fderiv_smul _ m d r.injOn]
  apply setIntegral_congr_fun m
  intro x hx
  beta_reduce
  rw [r hx]
  rfl

theorem pull_pool {g : Hy (X3 → ℝ)} (gc : Ev (Continuous g)) {r : Hy ℝ}
    (h : Pool fun x t => Ev (x ∈ fill) → g x ≲ r * t) :
    Pool fun x t => Ev (x ∈ shell) → g (reflectPoint k x) ≲ r * t := by
  let G : Hy (X3 → ℝ) := shell.indicator (fun x => g (reflectPoint k x)^2)
  have i : Ev (Integrable G) := gc.mono fun c =>
    (integrable_indicator_iff shell_compact.measurableSet).mpr
      (((c.comp_continuousOn (ref_cont k)).pow 2).integrableOn_compact shell_compact)
  have p : Ev (∀ x, 0 ≤ G x) := .of_forall (fun _ => Set.indicator_nonneg
    (fun _ _ => sq_nonneg _) _)
  have b : (∫ x, G x) ≲ r^2 := by
    unfold G
    apply (Bound.of_ev_eq (.of_forall (pull hk (fun x => g x ^ 2)))).trans
    apply Pool.integral
    pool_with [h]
    intro x t kx
    rcases caseEv (x ∈ collar k) with hx|hx
    · apply (Bound.of_ev_eq (hx.mono fun j => Set.indicator_of_mem j _)).trans
      vgrow [kx (hx.mono (fun h => collar_sub hk h)), Track.compact_val (collar_compact k) hx (jac_cont hk)]
    · exact (Bound.of_ev_eq (hx.mono fun j => Set.indicator_of_notMem j _)).trans Bound.zero
  pool_with [Pool.of_lone i p]
  intro x t j hx
  have e : Ev (G x = g (reflectPoint k x)^2) :=
    hx.mono fun hx => Set.indicator_of_mem hx _
  ugrow [e, j, b]

end

def part (d : Bool) (ξ : Smearing) (x : X3) :=
  if d then jet ξ x else ‖ξ x‖ + ‖D ξ x‖

theorem part_cont (d : Bool) {ξ : Smearing} (h : ContDiff ℝ ∞ ξ) :
    Continuous (part d ξ) := by
  have k : Continuous (D ξ) := continuous_iff_continuousAt.mpr fun _ =>
    (smoothAt_D h.contDiffAt).continuousAt
  have s : Continuous (DD ξ) := continuous_iff_continuousAt.mpr fun _ =>
    (smoothAt_D (smoothAt_D h.contDiffAt)).continuousAt
  cases d
  · exact h.continuous.norm.add k.norm
  · exact (h.continuous.norm.add k.norm).add s.norm

section

variable {d : Bool} {ξ : Hy Smearing} {x : Hy X3} {r : Hy ℝ}

theorem from_part (h : Ev (ContDiff ℝ ∞ ξ)) (b : part d ξ x ≲ r) :
    Track d x 1 ξ r := by
  refine ⟨h.mono (·.contDiffAt), ?_, ?_, fun e => ?_⟩
  · cases d <;> simp [part, jet] at b <;> ugrow [b]
  · cases d <;> simp [part, jet] at b <;> ugrow [b]
  · simp [part, jet, e] at b
    ugrow [b]

theorem track_reflected (h : Ev (ContDiff ℝ ∞ ξ))
    (b : Pool fun y t => Ev (y ∈ fill) → part d ξ y ≲ r * t) :
    Pool fun y t => Ev (y ∈ shell) → Track d y 1 (reflected ξ) (r * t) := by
  have c := h.mono (part_cont d)
  pool_with [pull_pool one c b, pull_pool two c b]
  intro y t p q hy
  have g := Track.compact d shell_compact hy (fun _ k => smooth_gate (shell_pos k))
  have φ (a : ℝ) := Track.compact d shell_compact hy
    (fun _ k => smooth_ref a (shell_pos k))
  have i := (from_part h (p hy)).comp (φ 1)
  have j := (from_part h (q hy)).comp (φ 2)
  exact (g.smul ((i.scale 3).sub (j.scale 2))).mono (by ugrow [])

theorem track_extension (h : Ev (ContDiff ℝ ∞ ξ)) (hp : Ev (0 < r))
    (b : Pool fun y t => Ev (y ∈ fill) → part d ξ y ≲ r * t)
    (S : Hy (ℝ → Prop)) (hs : Ev (∀ᶠ δ in 𝓝[>] 0, S δ)) :
    ∃ δ : Hy ℝ, Ev (small δ) ∧ Ev (S δ) ∧
      Pool fun y t => Track d y 1 (extend δ ξ) (r * t) := by
  obtain ⟨a, ha, p⟩ := strip_track h hp
  obtain ⟨δ, k⟩ := ev_exists.mp
    ((ha.and hs).mono fun j => ((ev_narrow j.1).and j.2).exists)
  have n := k.left
  have sm := n.mono (·.1)
  refine ⟨δ, sm, k.right, ?_⟩
  pool_with [b, p, track_reflected h b]
  intro y t f s g
  rcases ev_or.mp (Ev.of_forall (le_or_gt (gap y) 0)) with l|l
  · exact (from_part h (f (l.mono sub_nonpos.mp))).congr
      ((sm.and l).mono fun j => inside j.1 ξ j.2)
  rcases ev_or.mp (Ev.of_forall (le_or_gt (gap y) (1/4))) with u|u
  · have hy : Ev (y ∈ shell) := (l.and u).mono fun j => ⟨j.1.le, j.2⟩
    rcases ev_or.mp (Ev.of_forall (le_or_gt (gap y) a)) with i|i
    · have j := s (hy.and (l.and i)) δ sm
      exact ⟨j.cd, j.val, j.der, fun _ => j.second rfl⟩
    · exact (g hy).congr ((n.and i).mono fun j => high j.1.1 ξ (j.1.2.trans j.2))
  · have z : Track d y 1 (fun _ => (0 : Smear)) (r*t) := Track.const (by vgrow [])
    exact z.congr ((sm.and u).mono fun j => far j.1 ξ j.2)

end

/-! ## Consequences for the limits, uniformly -/

section
variable {m : Hy ℝ} (hp : Ev (0 < m)) (hm : m ≺ 1)
  {ξ : Hy Smearing} {x : Hy X3}

theorem center_bound (hm : m ≺ 1) (hx : Ev (x ∈ center)) :
    Ev (x ∈ ball m) ∧ (R x ≐ 1) ∧ (z m x ≐ 1) ∧ (ℓ m x ≐ 1) := by
  change Ev (rad x < 3) at hx
  exact central_bound hm (by ugrow [hx, rad_bound x])

theorem sub : fill ⊆ center := fun _ hx =>
  lt_of_le_of_lt hx (edge_window.2.trans (by norm_num))

include hp hm

theorem low_bound [Ellipse] (h : Ev (Test (ball m) ξ))
    (b : ‖(hCore m).ι ξ‖ ≲ 1) : ‖lowLim m ξ‖ ≲ 1 := by
  have p : Pool fun y t => Ev (y ∈ fill) → part false ξ y ≲ 1 * t := by
    pool_with [h_pool h]
    intro y t c hy
    have k := center_bound hm (hy.mono fun j => sub j)
    simp only [part, Bool.false_eq_true, ↓reduceIte]
    vgrow [b, c, k.2, h_info ξ k.1]
  have f := fits hp hm
  obtain ⟨δ, hd, e, q⟩ := track_extension (h.mono (·.smooth)) (.of_forall one_pos) p
    (fun δ => dist ((eCore m).ι (clamp δ ξ)) (lowLim m ξ) < 1)
    ((f.and h).mono fun k => by
      rw [low_eq k.1 k.2]
      exact (Metric.tendsto_nhds.mp (low_tendsto k.1 k.2)) 1 one_pos)
  have tc := (f.and (hd.and h)).mono fun k => test_clamp k.1 k.2.1 k.2.2
  have te := (hd.and h).mono fun k => test_extend k.1 k.2.smooth
  have u : ‖(hCore m).ι (extend δ ξ)‖ ≲ 1 := by
    apply (h_size ((te.and f).mono fun k => k.1.mono k.2.2)).1.trans
    apply Pool.ltwo
    pool_with [q]
    intro y t i
    rcases caseEv (y ∈ center) with hy|hy
    · unfold hval
      vgrow [(center_bound hm hy).2, i.val, i.der]
    · vgrow [((f.and te).and hy).mono fun k => (test_hval_sub k.1.1.2 k.1.2).eq_zero k.2]
  have j : Ev ((hCore m).ι (extend δ ξ) = (hCore m).ι ξ - (hCore m).ι (clamp δ ξ)) :=
    (h.and tc).mono fun k => (hValid m).map_sub k.1 k.2.full
  vgrow! [j, tc.mono e_norm, e, b, u]

omit hp hm in
theorem inside_pool (h : Ev (Test (ball m) ξ)) :
    Pool fun y t => Ev (y ∈ fill) → size2 m ξ y ≲ inside2 m ξ * t := by
  classical
  have i : Ev (Integrable (fun y => ‖fill.indicator (size2 m ξ) y‖^2)) := by
    filter_upwards [h] with a ha
    have e : (fun y => ‖fill.indicator (size2 m ξ) y‖^2) =
        fill.indicator (fun y => ‖size2 m ξ y‖^2) := by
      ext y
      by_cases l : y ∈ fill <;> simp [l]
    rw [e]
    exact (integrable_indicator_iff fill_compact.measurableSet).mpr
      (((size2_cont ha).norm.pow 2).continuousOn.integrableOn_compact fill_compact)
  pool_with [Pool.ltwo_bound i]
  intro y t b hy
  have e : Ev (fill.indicator (size2 m ξ) y = size2 m ξ y) :=
    hy.mono fun k => Set.indicator_of_mem k _
  unfold inside2
  ugrow [b, e]

omit hp hm in
theorem inside_cost (h : Ev (Test (ball m) ξ)) : inside2 m ξ ≲ cost m ξ := by
  classical
  apply Pool.ltwo
  pool_with [cost_pool h]
  intro y t b
  rcases caseEv (y ∈ fill) with hy|hy
  · have e : Ev (fill.indicator (size2 m ξ) y = size2 m ξ y) :=
      hy.mono fun k => Set.indicator_of_mem k _
    ugrow [e, b, rad_bound y]
  · have e : Ev (fill.indicator (size2 m ξ) y = 0) :=
      hy.mono fun k => Set.indicator_of_notMem k _
    ugrow [e]

omit hp hm in
theorem inside_extend {δ : ℝ} (hs : small δ) (m : ℝ) (ξ : Smearing) :
    inside2 m (extend δ ξ) = inside2 m ξ := by
  classical
  unfold inside2
  congr 1
  funext y
  by_cases l : y ∈ fill
  · have k := inside hs ξ (sub_nonpos.mpr l)
    rw [Set.indicator_of_mem l, Set.indicator_of_mem l]
    unfold size2 hval
    rw [k.self_of_nhds, D_congr k, show D (D _) y = _ from DD_congr k]
  · simp [l]

/-- A localized approximation for the high complement. -/
theorem mirror [Ellipse] (h : Ev (Test (ball m) ξ)) {ε : Hy ℝ} (he : Ev (0 < ε)) :
    ∃ η : Hy Smearing, Ev (Test center η) ∧
      Ev (inside2 m η = inside2 m ξ) ∧
      (cost m η ≲ inside2 m ξ + ε) ∧
      (‖hat m η - (hat m ξ - push m (wallLim m ξ))‖ ≲ ε) := by
  have nn : Ev (0 ≤ inside2 m ξ) := .of_forall (Real.sqrt_nonneg _)
  have p : Pool fun y t => Ev (y ∈ fill) → part true ξ y ≲ (inside2 m ξ + ε) * t := by
    pool_with [inside_pool h]
    intro y t c hy
    have k := center_bound hm (hy.mono fun j => sub j)
    simp only [part, ↓reduceIte, jet, DD]
    vgrow [nn, he, c hy, k.2, size_info ξ k.1, h_info ξ k.1]
  have f := fits hp hm
  obtain ⟨δ, hd, e, q⟩ := track_extension (h.mono (·.smooth))
    ((nn.and he).mono fun k => add_pos_of_nonneg_of_pos k.1 k.2) p
    (fun δ => dist (wallApprox m ξ δ) (wallLim m ξ) < ε)
    (((f.and h).and he).mono fun k =>
      (Metric.tendsto_nhds.mp (wall_tendsto k.1.1 k.1.2)) _ k.2)
  have te := (hd.and h).mono fun k => test_extend k.1 k.2.smooth
  refine ⟨_, te, hd.mono (fun k => inside_extend k m ξ), ?_, ?_⟩
  · apply Pool.ltwo
    pool_with [q]
    intro y t i
    rcases caseEv (y ∈ center) with hy|hy
    · have u := i.second rfl
      unfold DD at u
      unfold size2 hval
      vgrow [(center_bound hm hy).2, i.val, i.der, u]
    · ugrow [(te.and hy).mono fun k => size2_zero (k.1.off k.2) m]
  · have j : Ev (‖hat m (extend δ ξ) - (hat m ξ - push m (wallLim m ξ))‖ =
        dist (wallApprox m ξ δ) (wallLim m ξ)) := by
      filter_upwards [f, hd, h] with a fa ha t
      have k := test_clamp fa ha t
      rw [extend, (line_hat m).sub t k.full, sub_sub_sub_cancel_left,
        ← push_rule k, ← map_sub, push_norm, dist_comm, dist_eq_norm]
      rfl
    ugrow [e, j]

theorem wall_bound [Ellipse] (h : Ev (Test (ball m) ξ)) (b : ‖hat m ξ‖ ≲ 1) :
    ‖wallLim m ξ‖ ≲ 1 := by
  obtain ⟨η,t,_,c,e⟩ := mirror hp hm h (ev_const.mpr one_pos)
  have j := hat_size hm.bound ((t.and (fits hp hm)).mono fun k => k.1.mono k.2.2)
  vgrow! [c, e, j, b, inside_cost h, hat_size hm.bound h,
    show Ev (‖push m (wallLim m ξ)‖ = ‖wallLim m ξ‖) from .of_forall (push_norm _)]

end

/-! ## Retractions -/

def Rule (m : ℝ) (T : Z m →L[ℝ] W m) :=
  ∀ ⦃ξ⦄, Test (ball m) ξ → T (hat m ξ) = wallLim m ξ

open Classical in
/-- The high retraction. -/
public def retract (m : ℝ) : Z m →L[ℝ] W m :=
  if h : ∃ T, Rule m T then h.choose else 0

theorem of_unit [Ellipse] {m : ℝ} (f : Fits m) {K : ℝ}
    (b : ∀ ξ, Test (ball m) ξ → ‖hat m ξ‖ ≤ 1 → ‖wallLim m ξ‖ ≤ K) :
    Rule m (retract m) ∧ ‖retract m‖ ≤ K := by
  have a := lens f.1
  have j := wall_lin f
  have e : ∃ T, Rule m T := a.extend j (a.scale j b)
  have r : Rule m (retract m) := by
    rw [retract, dite_eq_left e]
    exact e.choose_spec
  refine ⟨r, a.opNorm_unit fun ξ h k => ?_⟩
  rw [r h]
  exact b ξ h k

section
variable [Ellipse] {m : Hy ℝ} (hp : Ev (0 < m)) (hm : m ≺ 1)
include hp hm

theorem low_ok :
    Ev ((hCore m).HasMap (lowLim m) (retreat m)) ∧ (‖retreat m‖ ≲ 1) :=
  map_bound (.of_forall (hValid m)) ((fits hp hm).mono low_lin) (fun _ => low_bound hp hm)

public theorem retreat_bound : ‖retreat m‖ ≲ 1 := (low_ok hp hm).2

theorem high_ok : Ev (Rule m (retract m)) ∧ (‖retract m‖ ≲ 1) := by
  obtain ⟨K, _, b⟩ := uniformizeBound
    (fun ξ => Test (ball m) ξ ∧ ‖hat m ξ‖ ≤ 1)
    (fun ξ => ‖wallLim m ξ‖) (fun _ => 1) (fun _ h =>
      wall_bound hp hm h.left (by vgrow [h.right]))
  have e : Ev (Rule m (retract m) ∧ ‖retract m‖ ≤ K) :=
    ((fits hp hm).and b).mono fun k => of_unit k.1 fun ξ t l => by
      simpa using k.2 ξ ⟨t,l⟩
  exact ⟨e.left, by vgrow [e.right]⟩

public theorem retract_bound : ‖retract m‖ ≲ 1 := (high_ok hp hm).2

public theorem retreat_incl :
    Ev (∀ y : He m, retreat m (incl m y) = y) := by
  filter_upwards [(low_ok hp hm).1, fits hp hm] with i l f
  refine (eValid m).induct (p := fun y => retreat m (incl m y) = y)
    (isClosed_eq ((retreat m).continuous.comp (incl m).continuous) continuous_id) ?_
  intro ξ h
  rw [incl_rule h, l (Test.full h), low_ext f h]

public theorem retract_push :
    Ev (∀ w : W m, retract m (push m w) = w) := by
  filter_upwards [(high_ok hp hm).1, fits hp hm] with i r f
  refine (valid_wall m).induct (p := fun w => retract m (push m w) = w)
    (isClosed_eq ((retract m).continuous.comp (push m).continuous) continuous_id) ?_
  intro ξ h
  rw [push_rule h, r (Test.full h), wall_ext f h]

public theorem compatible :
    Ev (∀ z : Z m, incl m (retreat m (unpack m z)) = unpack m (push m (retract m z))) := by
  filter_upwards [(low_ok hp hm).1, (high_ok hp hm).1, fits hp hm] with i l r f
  refine (lens f.1).induct
    (p := fun z => incl m (retreat m (unpack m z)) = unpack m (push m (retract m z))) ?_ ?_
  · exact isClosed_eq ((incl m).continuous.comp ((retreat m).continuous.comp (unpack m).continuous))
      ((unpack m).continuous.comp ((push m).continuous.comp (retract m).continuous))
  intro ξ h
  rw [unpack_hat h, l h, low_eq f h, r h, down_pair]

public theorem kernel :
    Ev (∀ z : Z m, retreat m (unpack m z) = 0 ↔ retract m z = 0) := by
  filter_upwards [compatible hp hm] with i h
  intro z
  have u : Function.Injective (incl m) := Function.LeftInverse.injective adj_incl
  rw [← u.eq_iff, map_zero, h, ← map_zero (unpack m), (unpack_injective m).eq_iff,
    ← map_zero (push m), (push_injective m).eq_iff]

/-- A high parameter with zero exterior projection may be
approximated by a compactly supported parameter, whose size
is moreover controlled by that inside. -/
public theorem localized {z : Family (Z m)} (hz : Ev (retract m z = 0))
    {ε : Hy ℝ} (he : Ev (0 < ε)) :
    ∃ η : Hy Smearing, Ev (Test (ball m) η) ∧ Ev (Test center η) ∧
      (‖hat m η - z‖ ≲ ε) ∧
      (cost m η ≲ inside2 m η + ε) := by
  obtain ⟨ξ,h,k⟩ := lens_approx (hp.mono lens) z he
  obtain ⟨η,t,i,b,e⟩ := mirror hp hm h he
  refine ⟨η, (t.and (fits hp hm)).mono (fun j => j.1.mono j.2.2), t, ?_, ?_⟩
  · have u : Ev (wallLim m ξ = retract m (hat m ξ - z)) := by
      filter_upwards [(high_ok hp hm).1, h, hz] with a r h g
      rw [map_sub, g, sub_zero, r h]
    have j : Ev (hat m η - z = (hat m η - (hat m ξ - push m (wallLim m ξ))) +
        (hat m ξ - z) - push m (wallLim m ξ)) := .of_forall (by intro; abel)
    vgrow [e, k, u, j, retract_bound hp hm, push_bound m]
  · have j := i.mono fun s => congrArg (· + ε) s
    exact b.trans (SameOrder.of_ev_eq j).2

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Mirror
