module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse.Radio.Pole

/-!
# Adjoint cancellation

Argument for the quadratic gain of Mj5.2, Xh3.1. Provider: `Relay.theory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse.Radio

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Ultra _root_.Filter _root_.Set MeasureTheory Micro Zoom Cyl EAlg
open Complex (I)
open scoped Topology _root_.ContDiff FastInstances FastInstances.Normed
open scoped _root_.Matrix Matrix.Norms.Elementwise FastInstances.Elementwise

sb_fix_matrix

local notation "X" => V 4
local notation "Y" => V 3
local notation "H" => Ten ℝ
local notation "C" => Ten ℂ

/-!
## Spectral exclusion for the quadratic free source

We model superposition of plane waves with bounded mass via testing
(`Spek`). Products then have spectrum contained in the sumset
(with bounded mass). Applying this to the quadratic source, the only
possible null frequencies are collinear sums, excluding directions
away from the profile. Thus testing after a large cutoff gives zero
in the limit at such frequencies (uniform with a gap).

-/

section

namespace Spectrum

open scoped ComplexConjugate Pointwise
open WJ

def plane (q x : X) := cis (q ⬝ᵥ x)

lemma plane_cont (q : X) : Continuous (plane q) :=
  cis_cd.continuous.comp (continuous_const.dotProduct continuous_id)

lemma plane_neg (q x : X) : plane (-q) x = conj (plane q x) := by
  simp [plane, cis, ← Complex.exp_conj]

lemma plane_add (p q x : X) : plane (p+q) x = plane p x * plane q x := by
  simp [plane, cis, mul_add, Complex.exp_add]

/-- Uniform bound against plane waves. -/
def Low (S : Set X) (g : X → ℂ) (B : ℝ) :=
  ∀ q ∈ S, ‖∫ x, g x * plane q x‖ ≤ B

/-- Test characterization of bounded superposition. Multiplicative
because we can test against test function times the other factor. -/
structure Spek (S : Set X) (f : X → ℂ) : Prop where
  cont : Continuous f
  cost : ∃ M, 0 ≤ M ∧ ∀ g : X → ℂ, Continuous g → HasCompactSupport g →
    ∀ B, 0 ≤ B → Low S g B → ‖∫ x, g x * f x‖ ≤ M * B

section

variable {S T : Set X} {f f' : X → ℂ}

lemma Spek.zero : Spek S (fun _ => 0) :=
  ⟨continuous_const, 0, le_rfl, by simp⟩

lemma Spek.add (hf : Spek S f) (hf' : Spek S f') :
    Spek S (fun x => f x + f' x) := by
  obtain ⟨M, hM, h⟩ := hf.cost
  obtain ⟨N, hN, h'⟩ := hf'.cost
  refine ⟨hf.cont.add hf'.cont, M+N, add_nonneg hM hN, ?_⟩
  intro g hg hs B hb hl
  simp only [mul_add]
  rw [integral_add ((hg.fun_mul hf.cont).integrable_of_hasCompactSupport hs.mul_right)
    ((hg.fun_mul hf'.cont).integrable_of_hasCompactSupport hs.mul_right), add_mul]
  exact (norm_add_le ..).trans (add_le_add (h g hg hs B hb hl) (h' g hg hs B hb hl))

lemma Spek.mul (hf : Spek S f) (hf' : Spek T f') :
    Spek (S + T) (fun x => f x * f' x) := by
  obtain ⟨M, hM, h⟩ := hf.cost
  obtain ⟨N, hN, h'⟩ := hf'.cost
  refine ⟨hf.cont.mul hf'.cont, N*M, mul_nonneg hN hM, ?_⟩
  intro g hg hs B hb hl
  rw [mul_assoc]
  simp only [← mul_assoc (g _)]
  refine h' _ (hg.fun_mul hf.cont) hs.mul_right _ (mul_nonneg hM hb) ?_
  intro q hq
  simp only [mul_right_comm (g _) (f _) (plane q _)]
  refine h _ (hg.fun_mul (plane_cont q)) hs.mul_right _ hb ?_
  intro p hp
  simpa only [plane_add, mul_comm (plane p _) (plane q _), ← mul_assoc] using
    hl (p+q) (add_mem_add hp hq)

lemma Spek.conjugate (hf : Spek S f) (hs : ∀ q ∈ S, -q ∈ S) :
    Spek S (fun x => conj (f x)) := by
  obtain ⟨M, hM, h⟩ := hf.cost
  refine ⟨hf.cont.star, M, hM, ?_⟩
  intro g hg hc B hb hl
  have hw (f : X → ℂ) :
      ‖∫ x, g x * conj (f x)‖ = ‖∫ x, conj (g x) * f x‖ := by
    rw [← Complex.norm_conj, ← integral_conj]
    simp
  rw [hw]
  refine h (fun x => conj (g x)) hg.star (hc.comp_left (map_zero _)) _ hb ?_
  intro q hq
  rw [← hw]
  simpa only [plane_neg] using hl _ (hs q hq)

lemma Spek.const_mul (c : ℂ) (hf : Spek S f) :
    Spek S (fun x => c * f x) := by
  obtain ⟨M, hM, h⟩ := hf.cost
  refine ⟨continuous_const.mul hf.cont, ‖c‖*M, by positivity, ?_⟩
  intro g hg hs B hb hl
  simp only [mul_left_comm _ c]
  rw [integral_const_mul, norm_mul, mul_assoc]
  gcongr
  exact h g hg hs B hb hl

end

section

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Test through all components. -/
structure Pass (S : Set X) (f : X → E) : Prop where
  cont : Continuous f
  test (L : E →L[ℝ] ℝ) : Spek S (fun x => L (f x))

variable {S T : Set X} {f : X → E} {g : X → F}

namespace Pass

lemma map (L : E →L[ℝ] F) (hf : Pass S f) : Pass S (fun x => L (f x)) :=
  ⟨L.continuous.comp hf.cont, fun M => hf.test (M.comp L)⟩

lemma add {g : X → E} (hf : Pass S f) (hg : Pass S g) : Pass S (fun x => f x + g x) :=
  ⟨hf.cont.add hg.cont, fun L => by
    simp only [map_add, Complex.ofReal_add]; exact (hf.test L).add (hg.test L)⟩

lemma zero : Pass S (fun _ => (0 : E)) :=
  ⟨continuous_const, fun L => by simp only [map_zero, Complex.ofReal_zero]; exact Spek.zero⟩

lemma sum {ι : Type} {u : ι → X → E} (h : ∀ i, Pass S (u i)) (s : Finset ι) :
    Pass S (fun x => ∑ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert _ _ hi ih => simp only [Finset.sum_insert hi]; exact (h _).add ih

lemma prodMk (hf : Pass S f) (hg : Pass S g) : Pass S (fun x => (f x, g x)) := by
  simpa using (hf.map (ContinuousLinearMap.inl ℝ E F)).add
    (hg.map (ContinuousLinearMap.inr ℝ E F))

lemma pi {ι : Type} [Fintype ι] {f : X → ι → E}
    (h : ∀ i, Pass S (fun x => f x i)) : Pass S f := by
  classical
  let e (i : ι) : E →L[ℝ] (ι → E) := ContinuousLinearMap.single ℝ (fun _ => E) i
  have eq : f = fun x => ∑ i, e i (f x i) := by
    funext x j
    simp [e, Pi.single_apply]
  rw [eq]
  exact sum (u := fun i x => e i (f x i)) (fun i => (h i).map _) _

lemma of_real {f : X → ℝ} (hc : Continuous f) (hf : Spek S (fun x => f x)) : Pass S f := by
  refine ⟨hc, fun L => ?_⟩
  have eq (x : X) : L (f x) = L 1 * f x := by
    simpa [mul_comm] using L.map_smul (f x) 1
  simp only [eq, Complex.ofReal_mul]
  exact hf.const_mul _

lemma smul {u : X → ℝ} (hu : Pass S u) (hf : Pass T f) :
    Pass (S + T) (fun x => u x • f x) := by
  refine ⟨hu.cont.smul hf.cont, fun L => ?_⟩
  simp only [map_smul, smul_eq_mul, Complex.ofReal_mul]
  exact (hu.test (ContinuousLinearMap.id _ _)).mul (hf.test L)

lemma bilinear [FiniteDimensional ℝ E] (B : E →L[ℝ] F →L[ℝ] G)
    (hf : Pass S f) (hg : Pass T g) : Pass (S + T) (fun x => B (f x) (g x)) := by
  let e := Module.finBasis ℝ E
  let c i := (e.coord i).toContinuousLinearMap
  have h (x : X) : B (f x) (g x) = ∑ i, c i (f x) • B (e i) (g x) := by
    conv_lhs => rw [← e.sum_repr (f x), map_sum, sum_apply]
    simp only [map_smul]
    rfl
  rw [funext h]
  exact sum (u := fun i x => c i (f x) • B (e i) (g x))
    (fun i => (hf.map _).smul (hg.map _)) _

end Pass
end

/-! ### Wave spectrum -/

def pl (a : Y → ℂ) (x : X) (y : Y) := plane (Profile.freq y) x * a y

lemma spek_pl {S : Set X} {a : Y → ℂ} (ha : Continuous a) (hs : HasCompactSupport a)
    (h : ∀ y, a y ≠ 0 → Profile.freq y ∈ S) :
    Spek S (fun x => ∫ y, pl a x y) := by
  have hc : Continuous (Function.uncurry (pl a)) :=
    (cis_cd.continuous.comp
      ((Profile.continuous_freq.comp continuous_snd).dotProduct continuous_fst)).mul
      (ha.comp continuous_snd)
  have hn (x y) : ‖pl a x y‖ = ‖a y‖ := by simp [pl, plane]
  have hi := ha.integrable_of_hasCompactSupport (μ := volume) hs
  constructor
  · apply continuous_of_dominated
    · intro x
      have h' := hc.comp ((continuous_const (y := x)).prodMk continuous_id)
      exact h'.aestronglyMeasurable
    · exact fun x => .of_forall fun y => (hn x y).le
    · exact hi.norm
    · refine .of_forall fun y => ?_
      have h' := hc.comp (continuous_id.prodMk (continuous_const (y := y)))
      exact h'
  · refine ⟨∫ y, ‖a y‖, by positivity, ?_⟩
    intro g hg gs B hb hl
    have gi := hg.integrable_of_hasCompactSupport (μ := volume) gs
    have hp : Integrable (Function.uncurry fun x y => g x * pl a x y) (volume.prod volume) := by
      apply (gi.norm.mul_prod hi.norm).mono'
      · exact ((hg.comp continuous_fst).mul hc).aestronglyMeasurable
      · exact .of_forall fun p => by simp [Function.uncurry, hn]
    simp only [← integral_const_mul]
    rw [integral_integral_swap hp, ← integral_mul_const]
    apply norm_integral_le_of_norm_le (hi.norm.mul_const _)
    refine .of_forall fun y => ?_
    simp only [pl, ← mul_assoc]
    rw [integral_mul_const, norm_mul, mul_comm ‖a y‖ B]
    by_cases e : a y = 0
    · simp [e]
    · exact mul_le_mul_of_nonneg_right (hl _ (h y e)) (norm_nonneg _)

def rays (p : Profile) :=
  Profile.freq '' tsupport p ∪ (fun y => -Profile.freq y) '' tsupport p

lemma rays_neg (p : Profile) : ∀ q ∈ rays p, -q ∈ rays p := by
  rintro _ (⟨y, h, rfl⟩ | ⟨y, h, rfl⟩)
  · exact .inr ⟨y, h, rfl⟩
  · simpa [rays] using (Or.inl ⟨y, h, rfl⟩ : Profile.freq y ∈ rays p)

lemma rays_compact {p : Profile} (hp : p.Good) : IsCompact (rays p) :=
  (hp.compactSupport.image Profile.continuous_freq).union
    (hp.compactSupport.image Profile.continuous_freq.neg)

section

variable [Profile.WaveTheory] {p : Profile}

lemma pass_pds (hp : p.Good) (l : List (Fin 4)) :
    Pass (rays p) (pds l p.wave) := by
  let w y := freqMon I l (Profile.freq y) / rad y
  let a y := w y • p y
  have ha : Continuous a :=
    hp.continuous_weight (w := w) fun y hy =>
      ((continuous_freqMon _ _).comp Profile.continuous_freq).continuousAt.div
        continuous_rad.continuousAt.ofReal
        (Complex.ofReal_ne_zero.mpr (rad_eq_zero.not.mpr hy))
  have hs : HasCompactSupport a := hp.compactSupport.smul_left (f := w)
  have ho : pds l p.wave = fun x => (2:ℝ) • re
      (∫ y, plane (Profile.freq y) x • a y) := by
    funext x
    rw [hp.pds_wave]
    simp only [a, w, ← smul_assoc, smul_eq_mul, ← mul_div_assoc,
      mul_comm (plane _ _) (freqMon _ _ _)]
    rfl
  apply Pass.pi
  intro i
  let L : C →L[ℂ] ℂ := ContinuousLinearMap.proj i
  have ss := spek_pl (S := rays p) (L.continuous.comp ha) (hs.comp_left (map_zero L))
    (fun y hy => .inl ⟨y, subset_tsupport p fun e => hy (by simp [a, e]), rfl⟩)
  apply Pass.of_real
  · exact (continuous_apply i).comp ((hp.cd_wave.pds l (m := 0)
      (by rw [zero_add]; exact WithTop.coe_le_coe.mpr le_top)).continuous)
  rw [ho]
  let f x := ∫ y, pl (L ∘ a) x y
  have he (x : X) : L (∫ y, plane (Profile.freq y) x • a y) = f x := by
    rw [← L.integral_comp_comm]
    · simp [f, pl]
    · exact ((cis_cd.continuous.comp
        (Profile.continuous_freq.dotProduct continuous_const)).smul ha).integrable_of_hasCompactSupport
          (hs.smul_left (f := fun y => plane (Profile.freq y) x))
  change Spek _ (fun x => ((2 * (L _).re : ℝ) : ℂ))
  have add (v : ℂ) : 2 * (v.re : ℂ) = v + conj v := by
    apply Complex.ext <;> simp
    ring
  simp only [he, Complex.ofReal_mul, Complex.ofReal_ofNat, add]
  exact ss.add (ss.conjugate (rays_neg p))

lemma pass_wave_jet (hp : p.Good) : Pass (rays p) (j2 p.wave) := by
  refine Pass.prodMk (Pass.prodMk (pass_pds hp []) ?_) ?_
  · exact Pass.pi fun i => pass_pds hp [i]
  · exact Pass.pi fun i => Pass.pi fun j => pass_pds hp [i, j]

lemma pass_flatQ (hp : p.Good) : Pass (rays p + rays p) (flatQ p.wave) :=
  let h := pass_wave_jet hp
  (h.bilinear flatQJet h).map (actR W⁻¹)

end

/-! ### Null gap -/

lemma collinear {y v : Y} (hy : y ≠ 0) (hv : v ≠ 0) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hq : Q (a • Profile.freq y - b • Profile.freq v) = 0) :
    dir y = dir v := by
  simp only [Q, ρ, Profile.freq, Pi.sub_apply, Pi.smul_apply, tx_zero, smul_eq_mul,
    sp_sub, sp_smul, sp_tx, rad_sq, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, neg_dotProduct, dotProduct_neg] at hq
  rw [dotProduct_comm v y] at hq
  have h : y ⬝ᵥ v = rad y * rad v := by
    apply mul_left_cancel₀ (show 2 * a * b ≠ 0 from mul_ne_zero (mul_ne_zero (by norm_num) ha) hb)
    linear_combination hq - a^2 * rad_sq y - b^2 * rad_sq v
  apply sub_eq_zero.mp
  apply rad_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [rad_sq, dir, dir]
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm v y, h, ← rad_sq, ← rad_sq]
  have := rad_eq_zero.not.mpr hy
  have := rad_eq_zero.not.mpr hv
  field_simp
  ring

lemma rays_null {p : Profile} {q : X} (hq : q ∈ rays p) : Q q = 0 := by
  rcases hq with ⟨y, -, rfl⟩ | ⟨y, -, rfl⟩ <;>
    simp [Q, ρ, Profile.freq, sp_neg, rad_neg]

lemma repel {p : Profile} (hp : p.Good) {S : Set Y} (hs : p.Support S)
    {r : Receiver} (hr : Tuned r) (hg : Guarded S r)
    {y : Y} (hy : y ∈ tsupport r) {v : Y} (hv : v ∈ tsupport p) :
    v ≠ 0 ∧ y ≠ 0 ∧ dir y ≠ dir v := by
  have nz : (0 : Y) ∉ tsupport p := notMem_tsupport_iff_eventuallyEq.mpr hp.eventually_zero
  have ny : y ≠ 0 := fun e => hr.zero (e ▸ hy)
  have nv : v ≠ 0 := fun e => nz (e ▸ hv)
  obtain ⟨δ, hd, he⟩ := hg
  have hc : ContinuousAt (fun t : Y × Y => rad (dir t.1 - dir t.2)) (y, v) :=
    continuous_rad.continuousAt.comp
      (((contDiffAt_dir (k := 1) ny).continuousAt.comp (x := (y, v)) continuousAt_fst).sub
        ((contDiffAt_dir (k := 1) nv).continuousAt.comp (x := (y, v)) continuousAt_snd))
  have hm : (y, v) ∈ closure (Function.support r ×ˢ Function.support p) := by
    rw [closure_prod_eq]
    exact ⟨hy, hv⟩
  refine ⟨nv, ny, fun e => ?_⟩
  have hf : rad (dir y - dir v) < δ := by simpa [e]
  obtain ⟨⟨s, t⟩, hl, hs1, hs2⟩ := mem_closure_iff_nhds.mp hm _ (hc (gt_mem_nhds hf))
  have nt : t ≠ 0 := fun e => nz (e ▸ subset_tsupport p hs2)
  exact (he s hs1 _ (hs t hs2) (rad_dir nt)).not_gt hl

def receivers (r : Receiver) (l : ℝ) :=
  (fun y => l • Profile.freq y) '' tsupport r

lemma separate {p : Profile} (hp : p.Good) {S : Set Y} (hs : p.Support S)
    {r : Receiver} (hr : Tuned r) (hg : Guarded S r) {l : ℝ} (hl : 0 < l) :
    Disjoint (receivers r l) (rays p + rays p) := by
  rw [Set.disjoint_left]
  rintro _ ⟨y, hy, rfl⟩ ⟨q, hq, w, hw, h⟩
  obtain ⟨v, hv, b, hb, rfl⟩ : ∃ v ∈ tsupport p, ∃ b : ℝ, b ≠ 0 ∧ q = b • Profile.freq v := by
    rcases hq with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
    · exact ⟨v, hv, 1, one_ne_zero, by simp⟩
    · exact ⟨v, hv, -1, by simp, by simp⟩
  obtain ⟨nv, ny, ne⟩ := repel hp hs hr hg hy hv
  apply ne
  apply collinear ny nv hl.ne' hb
  beta_reduce at h
  rw [← h, add_sub_cancel_left]
  exact rays_null hw

/-! ### Testing away from spectrum -/

def cap (x : X) := (χ x : ℂ)

lemma cap_cd : ContDiff ℝ ∞ cap := Complex.ofRealCLM.contDiff.comp χ_cd

lemma cap_cs : HasCompactSupport cap := χ_compact.comp_left Complex.ofReal_zero

lemma cap_decay : ∃ D, 0 ≤ D ∧ ∀ q, ‖ft cap q‖ * brk q ^ 5 ≤ D := by
  have hc := cap_cd.of_le (m := ↑(5:ℕ)) (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨B, hB⟩ := ((List.finite_length_le (Fin 4) 5).image
    (fun l => ∫ x, ‖pds l cap x‖)).bddAbove
  have hb (l : List (Fin 4)) (hl : l.length ≤ 5) :
      ∫ x, ‖pds l cap x‖ ≤ |B| * 1⁻¹ ^ l.length := by
    rw [inv_one, one_pow, mul_one]
    exact (hB ⟨l, hl, rfl⟩).trans (le_abs_self _)
  refine ⟨(1 + Fintype.card (Fin 4) : ℝ)^5 * |B|, by positivity, fun q => ?_⟩
  simpa only [one_smul] using norm_ft_decay_of_integrable one_pos hc
    (integrable_pds hc cap_cs) hb q

def flash (s : ℝ) (q x : X) := cis (-(q ⬝ᵥ x)) * cap (s⁻¹ • x)

lemma low_flash {S T : Set X} (hs : IsCompact S) (ht : IsCompact T)
    (h : Disjoint T S) :
    ∃ M, 0 ≤ M ∧ ∀ q ∈ T, ∀ s : ℝ, 0 < s → Low S (flash s q) (M/s) := by
  have hv : (0:X) ∉ T - S := by
    rintro ⟨q, hq, p, hp, e⟩
    exact Set.disjoint_left.mp h hq ((sub_eq_zero.mp e).symm ▸ hp)
  have hcompact : IsCompact (T-S) := by
    rw [sub_eq_add_neg]
    exact ht.add hs.neg
  obtain ⟨δ, hd, he⟩ := Metric.mem_nhds_iff.mp (hcompact.isClosed.isOpen_compl.mem_nhds hv)
  obtain ⟨D, hD, hf⟩ := cap_decay
  refine ⟨D / δ^5, by positivity, ?_⟩
  intro q hq s hs p hp
  have e : δ ≤ ‖q-p‖ := by_contra fun h' =>
    he (show q-p ∈ Metric.ball 0 δ from by simpa using lt_of_not_ge h') (sub_mem_sub hq hp)
  have e' : s * δ ≤ brk (s • (q-p)) := by
    apply le_trans _ (norm_le_brk _)
    rw [norm_smul, Real.norm_of_nonneg hs.le]; gcongr
  have eq : (∫ x, flash s q x * plane p x) = ft (fun x => cap (s⁻¹ • x)) (q-p) := by
    simp [ft, flash, plane, sub_eq_add_neg, cis_add]
    congr 1
    funext x; ring
  rw [eq, ft_comp_smul _ (by positivity), inv_inv, inv_pow, inv_inv, norm_smul,
    Real.norm_of_nonneg (by positivity), Fintype.card_fin,
    le_div_iff₀ hs, le_div_iff₀ (by positivity)]
  calc
    _ = ‖ft cap (s • (q-p))‖ * (s * δ)^5 := by ring
    _ ≤ _ := le_trans (by gcongr) (hf (s • (q-p)))

lemma Pass.gap {S T : Set X} {f : Fabric} (hf : Pass S f)
    (hS : IsCompact S) (hT : IsCompact T) (h : Disjoint T S) :
    ∃ M, 0 ≤ M ∧ ∀ q ∈ T, ∀ s : ℝ, 0 < s →
      ‖ft (fun x => liftR (blackout s f x)) q‖ ≤ M/s := by
  obtain ⟨D, hD, hlo⟩ := low_flash hS hT h
  choose m hm hm' using fun i => (hf.test (ContinuousLinearMap.proj i)).cost
  refine ⟨(∑ i, m i)*D, mul_nonneg (Finset.sum_nonneg fun _ _ => hm _) hD, ?_⟩
  intro q hq s hs
  have hc : Continuous (flash s q) :=
    (cis_cd.continuous.comp (continuous_const.dotProduct continuous_id).neg).mul
      (cap_cd.continuous.comp (show Continuous (fun x : X => s⁻¹ • x) from by fun_prop))
  have hsup : HasCompactSupport (flash s q) :=
    (cap_cs.comp_smul (by positivity : s⁻¹ ≠ 0)).mul_left
  have eq : ft (fun x => liftR (blackout s f x)) q =
      ∫ x, flash s q x • liftR (f x) := by
    simp only [ft, blackout, map_smul, flash, cap, ← Complex.coe_smul, smul_smul]
  have hi : Integrable (fun x => flash s q x • liftR (f x)) :=
    (hc.smul (liftR.continuous.comp hf.cont)).integrable_of_hasCompactSupport hsup.smul_right
  rw [eq, mul_div_assoc, pi_norm_le_iff_of_nonneg
    (mul_nonneg (Finset.sum_nonneg fun _ _ => hm _) (by positivity))]
  intro i
  let L : C →L[ℂ] ℂ := ContinuousLinearMap.proj i
  change ‖L (∫ x, flash s q x • liftR (f x))‖ ≤ _
  rw [← L.integral_comp_comm hi]
  exact (hm' i _ hc hsup _ (by positivity) (hlo q hq s hs)).trans
    (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun j _ => hm j) (Finset.mem_univ i)) (by positivity))

lemma quiet_Q [Profile.WaveTheory] {S : Set Y} {p : Profile}
    (hp : p.Good) (hs : p.Support S) {l : ℝ} (hl : 0 < l)
    {r : Receiver} (hr : Tuned r) (hg : Guarded S r) :
    Tendsto (fun s => hear r (scan l (blackout s (flatQ p.wave)))) atTop (𝓝 0) := by
  have hc := rays_compact hp
  have ht : IsCompact (receivers r l) :=
    hr.compact.image (continuous_const.fun_smul Profile.continuous_freq)
  obtain ⟨M, hM, h⟩ := (pass_flatQ hp).gap (hc.add hc) ht (separate hp hs hr hg hl)
  have hri := (hr.cd.continuous.integrable_of_hasCompactSupport (μ := volume) hr.compact).norm
  have hle (s : ℝ) (hs : 0 < s) :
      ‖hear r (scan l (blackout s (flatQ p.wave)))‖ ≤ ((∫ y, ‖r y‖)*M) / s := by
    rw [mul_div_assoc, ← integral_mul_const]
    refine norm_integral_le_of_norm_le (hri.mul_const _) (.of_forall fun y => ?_)
    by_cases e : r y = 0
    · simp [e]
    · exact ((r y).le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (h _ ⟨_, subset_tsupport r e, rfl⟩ s hs) (norm_nonneg _))
  exact squeeze_zero_norm' ((eventually_gt_atTop 0).mono hle)
    (tendsto_const_nhds.div_atTop tendsto_id)

end Spectrum

end

/-!
## Pole tests against the special quadratic source

Provider of `ReceptionTheory`. The quadratic-wave part is tested
in `Spectrum`; here handle the correction `P v`. We use spacetime
cutoff and move it inside `P`, getting exact cancellation on the
adjoint kernel. Residual goes to zero by dominated convergence:
receiver (adjoint plane-wave superposition) has rapid decay wherever
`v` is supported.
-/

namespace Relay
open scoped Ultra.Grow

/-! ### Hearing as testing by an adjoint wave -/

local notation "Op" => C →L[ℂ] C

def banner (l : ℝ) (r : Receiver) (x : X) (y : Y) : Op :=
  cis (-((l • Profile.freq y) ⬝ᵥ x)) • r y

/-- Adjoint packet; `hear_eq` pairs against this. -/
def listener (l : ℝ) (r : Receiver) (x : X) := ∫ y, banner l r x y

section
variable {r : Receiver} (l : ℝ)

lemma listener_eq (x : X) :
    listener l r x = Free.wave (l⁻¹) (fun y _ => r y) (-x) := by
  simp [listener, Free.wave, banner, cis, smul_dotProduct, mul_comm]

lemma banner_cont (hr : Tuned r) : Continuous (Function.uncurry (banner l r)) := by
  have hc : Continuous (fun p : X × Y => l • Profile.freq p.2) :=
    continuous_const.fun_smul (Profile.continuous_freq.comp continuous_snd)
  exact (cis_cd.continuous.comp (hc.dotProduct continuous_fst).neg).smul
    (hr.cd.continuous.comp continuous_snd)

lemma banner_norm (x y) : ‖banner l r x y‖ = ‖r y‖ := by simp [banner, norm_smul]

lemma r_int (hr : Tuned r) : Integrable r :=
  hr.cd.continuous.integrable_of_hasCompactSupport hr.compact

lemma banner_int (hr : Tuned r) (x : X) : Integrable (banner l r x) := by
  have hc := (banner_cont l hr).comp ((continuous_const (y := x)).prodMk continuous_id)
  exact (r_int hr).mono hc.aestronglyMeasurable (.of_forall fun y => (banner_norm l x y).le)

lemma listener_cont (hr : Tuned r) : Continuous (listener l r) := by
  exact continuous_of_dominated
    (fun x => (banner_int l hr x).aestronglyMeasurable)
    (fun x => .of_forall fun y => (banner_norm l x y).le) (r_int hr).norm
    (.of_forall fun y => by
      have hc := (banner_cont l hr).comp (continuous_id.prodMk (continuous_const (y := y)))
      exact hc)

lemma hear_eq (hr : Tuned r) {f : Fabric} (hc : Continuous f) (hs : HasCompactSupport f) :
    hear r (scan l f) = ∫ x, listener l r x (liftR (f x)) := by
  let g x := liftR (f x)
  have hgc : Continuous g := liftR.continuous.comp hc
  have hg : Integrable g :=
    hgc.integrable_of_hasCompactSupport (hs.comp_left (map_zero liftR))
  have hi : Integrable (Function.uncurry fun x y => banner l r x y (g x)) (volume.prod volume) := by
    apply (hg.norm.mul_prod (r_int hr).norm).mono'
    · exact ((banner_cont l hr).clm_apply (hgc.comp continuous_fst)).aestronglyMeasurable
    · refine .of_forall fun p => (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [banner_norm, mul_comm]
  have he (x : X) : listener l r x (liftR (f x)) = ∫ y, banner l r x y (g x) :=
    (ContinuousLinearMap.integral_apply (banner_int l hr x) (g x))
  simp_rw [he]
  rw [integral_integral_swap hi]
  unfold hear
  congr 1
  funext y
  rw [scan, ft, ← (r y).integral_comp_comm (integrable_ft_integrand hg _)]
  simp [g, banner]

end

lemma ft_PC {g : X → C} (hc : ContDiff ℝ 2 g) (hs : HasCompactSupport g) (q : X) :
    ft (PC g) q = lamp q (ft g q) := by
  let D i j := pds [i, j] g
  let M i j := act (flatCoeff i j)
  let f i j x := M i j (D i j x)
  have hd (i j) : Integrable (D i j) := integrable_pds (k := 2) hc hs _ (by simp)
  have hf (i j) : Integrable (f i j) := (M i j).integrable_comp (hd i j)
  have he (i j) :
      ft (f i j) q = M i j ((I * q i) • (I * q j) • ft g q) := by
    rw [show ft (f i j) q = _ from ft_clm (M i j) (hd i j) q]
    simp [D, ft_pds (k := 2) hc hs [i, j] (by simp), smul_smul, freqMon]
  have hu (i) : Integrable fun x => ∑ j, f i j x :=
    integrable_finsetSum _ (fun j _ => hf i j)
  have eq : PC g = fun x => (-1:ℝ) • (∑ i, ∑ j, f i j x) := by
    funext x; rw [neg_one_smul]; rfl
  rw [eq, ft_real_smul, neg_one_smul, lamp_eq, ft_sum (fun i _ => hu i)]
  simp_rw [ft_sum (fun j _ => hf _ j), he]
  rfl

lemma cancel {r} (hr : Tuned r) {v : Fabric}
    (hc : ContDiff ℝ 2 v) (hs : HasCompactSupport v) (l : ℝ) :
    hear r (scan l (flatP v)) = 0 := by
  have e (y) : r y (scan l (flatP v) (Profile.freq y)) = 0 := by
    rw [scan, funext (fun x => lift_PC (z := x) hc.contDiffAt),
      ft_PC (g := fun x => liftR (v x)) (liftR.contDiff.comp hc) (hs.comp_left (map_zero liftR)), lamp_scale]
    simp [hr.null]
  simp [hear, e]

/-! ### Decay in beam -/

def lit (S : Set Y) (x : X) := ∃ h, OnCone h 1 x ∧ bearing h x ∈ S

section

variable {S : Set Y} {r : Receiver} {l : ℝ} {β : Budget}

lemma band (hr : Tuned r) :
    ∃ L : ℝ, 0 < L ∧ ∀ y, r y ≠ 0 → rad y ∈ Icc L⁻¹ L := by
  have hp (y) (hy : y ∈ tsupport r) : 0 < rad y :=
    rad_pos_iff.mpr fun e => hr.zero (e ▸ hy)
  obtain ⟨a, ha⟩ := hr.compact.bddAbove_image continuous_rad.continuousOn
  obtain ⟨b, hb⟩ := hr.compact.bddAbove_image
    (continuous_rad.continuousOn.inv₀ (fun y hy => (hp y hy).ne'))
  have hp' : 0 < max 1 (max a b) := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨_, hp', fun y hy => ?_⟩
  have ht := subset_tsupport r hy
  exact ⟨(inv_le_comm₀ hp' (hp y ht)).mpr
    (le_max_of_le_right (le_max_of_le_right (hb ⟨y, ht, rfl⟩))),
    le_max_of_le_right (le_max_of_le_left (ha ⟨y, ht, rfl⟩))⟩

lemma symbol (hr : Tuned r) (x : Hy X) :
    Free.Symbol β l⁻¹ 1 (fun y _ => r y) (-x) := by
  obtain ⟨L, hL, h⟩ := band hr
  exact ⟨⟨L, by ugrow [hL], .of_forall ⟨hL, .of_forall fun _ => h⟩⟩,
    fun y => Pole.free_test ((Boxed.fixed hr.cd hr.compact).jet y)⟩

lemma hit {x : X} (hx : lit S x) {h : Half} (hc : OnCone h l⁻¹ (-x)) : bearing h (-x) ∈ S := by
  obtain ⟨k, hk, e⟩ := hx
  have eq : k = h.op := time_unique hk.time (by simpa using hc.time.le)
  simpa [bearing, eq, sp_neg, dir_neg] using e

variable [AngularTheory]

lemma listener_cheap (hr : Tuned r) (hg : Guarded S r) (hl : 0 < l)
    (x : Hy X) (hx : Ev (lit S x)) :
    ‖listener l r x‖ ≲[β] (brk x^5)⁻¹ := by
  simp_rw [listener_eq]
  have hp := inv_pos.mpr hl
  have hp' : Ev (0 < l⁻¹) := .of_forall hp
  have : FiniteDimensional ℝ (C →L[ℂ] C) := FiniteDimensional.trans ℝ ℂ _
  have ha := AngularTheory.free hp' (symbol (β := β) hr x)
  have e := sizes hp' (-x)
  have e' : Ev (rad x ≤ R l⁻¹ (-x) ∧ 0 < brk x ∧ brk x ≤ |1| + rad x) := by
    apply Ev.of_forall
    intro
    exact ⟨by simpa [rad_neg] using rad_le_R l⁻¹ (-x), brk_pos _, by rw [Pole.brk_eq]; exact R_le ..⟩
  by_cases hoff : Ev (∀ h, ¬OnCone h l⁻¹ (-x))
  · exact (ha.thin 5).val.trans (by ugrow [hp, e, e', off_sizes hp' hoff])
  have : Ev (∃ h, OnCone h l⁻¹ (-x)) := by simpa using ev_not.mpr hoff
  obtain ⟨h, hc⟩ := ev_exists.mp this
  refine (ha.quiet hc ?_ 5).val.trans (by ugrow [hp, e, e'])
  obtain ⟨δ, hd, he⟩ := hg
  apply Pole.free_quiet (δ := δ) (by ugrow [hd])
  filter_upwards [hx, hc] with i hx hc
  exact ⟨hd, fun y hy => he y hy _ (hit hx hc) hc.unit⟩

lemma listener_decay (hr : Tuned r) (hg : Guarded S r) (hl : 0 < l) :
    ∃ M, 0 < M ∧ ∀ x ∈ closure {x | lit S x}, ‖listener l r x‖ ≤ M * (brk x^5)⁻¹ := by
  obtain ⟨m, -, hp, he⟩ := Budget.base.uniform (lit S)
    (fun x => ‖listener l r x‖) (fun x => (brk x^5)⁻¹) (listener_cheap hr hg hl)
  obtain ⟨i, hi, h⟩ := (hp.and he).exists
  let := i
  refine ⟨m, hi, fun x hx => ?_⟩
  have hc : Continuous (fun x : X => m * (brk x^5)⁻¹) :=
    continuous_const.mul ((continuous_brk.pow _).inv₀ fun x => (pow_pos (brk_pos _) _).ne')
  apply closure_minimal _ (isClosed_le (listener_cont l hr).norm hc) hx
  intro x hx
  simpa [abs_of_pos (brk_pos x)] using h x hx

end

/-! ### Audible part of a correction -/

/-- Commutator remainder left after `cancel`. -/
def hiss (s : ℝ) (v : Fabric) := blackout s (flatP v) - flatP (blackout s v)

structure Correction (S : Set Y) (v : Fabric) : Prop where
  cd : ContDiff ℝ 2 v
  beam : ∀ x, v x ≠ 0 → lit S x
  bound : ∃ D, 0 ≤ D ∧ ∀ s : ℝ, 1 ≤ s → ∀ x, ‖liftR (hiss s v x)‖ ≤ D

lemma black_cs {s : ℝ} (hs : 0 < s) (v : Fabric) :
    HasCompactSupport (blackout s v) :=
  (χ_compact.comp_smul (inv_pos.mpr hs).ne').smul_right

lemma black_cont {v : Fabric} (hv : Continuous v) (s : ℝ) : Continuous (blackout s v) :=
  (χ_cd.continuous.comp (continuous_const.fun_smul continuous_id)).smul hv

lemma black_cd {v : Fabric} (hv : ContDiff ℝ 2 v) (s : ℝ) : ContDiff ℝ 2 (blackout s v) :=
  ((χ_cd.of_le (WithTop.coe_le_coe.mpr le_top)).comp
    (contDiff_const.fun_smul contDiff_id)).smul hv

lemma Pcont {v : Fabric} (hv : ContDiff ℝ 2 v) : Continuous (flatP v) := by
  have h (i j) : Continuous (pd i (pd j v)) := (hv.pds [i, j] (m := 0) (by simp)).continuous
  change Continuous (fun x => -(∑ i, ∑ j, actR (flatCoeff i j) (pd i (pd j v) x)))
  exact (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (actR _).continuous.comp (h i j)).neg

lemma Plocal {f g : Fabric} {x} (he : f =ᶠ[𝓝 x] g) : flatP f x = flatP g x := by
  simp only [flatP, ((he.pd _).pd _).eq_of_nhds]

lemma Poff {v : Fabric} {x} (he : v =ᶠ[𝓝 x] 0) : flatP v x = 0 := by
  rw [Plocal he]
  have e (i) : pd i (0 : Fabric) = 0 := by funext; simp [pd]
  simp [flatP, e]

lemma Pcs {v : Fabric} (hs : HasCompactSupport v) : HasCompactSupport (flatP v) :=
  .of_support_subset_isCompact hs (fun _ hx => by_contra fun h =>
    hx (Poff (notMem_tsupport_iff_eventuallyEq.mp h)))

lemma hiss_last (v : Fabric) (x : X) : ∀ᶠ s in atTop, hiss s v x = 0 := by
  filter_upwards [eventually_gt_atTop (rad x)] with s h
  have hs : 0 < s := (rad_nonneg x).trans_lt h
  have eq (f : Fabric) : blackout s f =ᶠ[𝓝 x] f := by
    filter_upwards [continuous_rad.continuousAt.eventually (gt_mem_nhds h)] with y hy
    rw [blackout, χ_low, one_smul]
    rw [rad_smul, abs_of_pos (by positivity), inv_mul_le_iff₀ hs, mul_one]
    exact hy.le
  rw [hiss, Pi.sub_apply, (eq _).eq_of_nhds, Plocal (eq _), sub_self]

lemma hiss_off {S : Set Y} {v : Fabric} (hv : Correction S v)
    {x} (hx : x ∉ closure {x | lit S x}) (s : ℝ) : hiss s v x = 0 := by
  have he : v =ᶠ[𝓝 x] 0 :=
    (eventually_mem_set.mpr (isClosed_closure.isOpen_compl.mem_nhds hx)).mono fun y hy =>
      by_contra fun h => hy (subset_closure (hv.beam y h))
  have he' : blackout s v =ᶠ[𝓝 x] 0 := by
    filter_upwards [he] with y h
    simp [blackout, h]
  simp [hiss, Poff he']
  simp [blackout, Poff he]

lemma hiss_cont {v} (hv : ContDiff ℝ 2 v) (s : ℝ) : Continuous (hiss s v) :=
  (black_cont (Pcont hv) s).sub (Pcont (black_cd hv s))

lemma hiss_cs (v : Fabric) {s : ℝ} (hs : 0 < s) : HasCompactSupport (hiss s v) :=
  (black_cs hs _).sub (Pcs (black_cs hs _))

lemma quiet_P [AngularTheory] {S : Set Y} {v : Fabric}
    (hv : Correction S v) {l : ℝ} (hl : 0 < l)
    {r : Receiver} (hr : Tuned r) (hg : Guarded S r) :
    Tendsto (fun s => hear r (scan l (blackout s (flatP v)))) atTop (𝓝 0) := by
  let f s x := listener l r x (liftR (hiss s v x))
  have he (s) (hs : 0 < s) :
      hear r (scan l (blackout s (flatP v))) = ∫ x, f s x := by
    rw [show blackout s (flatP v) = hiss s v + flatP (blackout s v) by rw [hiss, sub_add_cancel],
      hear_scan_add hr, cancel hr (black_cd hv.cd s) (black_cs hs _) l, add_zero]
    · exact hear_eq l hr (hiss_cont hv.cd _) (hiss_cs v hs)
    · exact (hiss_cont hv.cd s).integrable_of_hasCompactSupport (hiss_cs v hs)
    · exact (Pcont (black_cd hv.cd s)).integrable_of_hasCompactSupport (Pcs (black_cs hs _))
  suffices Tendsto (fun s => ∫ x, f s x) atTop (𝓝 (∫ _ : X, (0 : C))) by
    rw [integral_zero] at this
    exact this.congr' ((eventually_gt_atTop 0).mono fun s hs => (he s hs).symm)
  obtain ⟨M, hM, h⟩ := listener_decay hr hg hl
  obtain ⟨D, hD, d⟩ := hv.bound
  apply tendsto_integral_filter_of_dominated_convergence (fun x => M * (brk x^5)⁻¹ * D)
  · exact .of_forall fun s =>
      ((listener_cont l hr).clm_apply
        (liftR.continuous.comp (hiss_cont hv.cd s))).aestronglyMeasurable
  · refine (eventually_ge_atTop 1).mono fun s hs => .of_forall fun x => ?_
    by_cases hx : x ∈ closure {x | lit S x}
    · exact ((listener l r x).le_opNorm _).trans
        (mul_le_mul (h x hx) (d s hs x) (norm_nonneg _) ((norm_nonneg _).trans (h x hx)))
    · simp only [f, hiss_off hv hx, map_zero, norm_zero]
      have := brk_pos x
      positivity
  · exact ((integrable_brk_inv_pow (by simp)).const_mul _).mul_const _
  · exact .of_forall fun x => tendsto_const_nhds.congr'
      ((hiss_last v x).mono fun s h => by simp [f, h])

/-! ### Varying data -/

section

variable {β : Budget} {A : Hy ℝ} {v : Hy Fabric} {x : Hy X}

lemma Pjet (hv : AllJetAt β A v x) : AllJetAt β A (flatP v) x := by
  let D i j : Hy Fabric := fun y => actR (flatCoeff i j) (pd i (pd j v) y)
  have h (i : Fin 4) : AllJetAt β A (fun y => ∑ j, D i j y) x :=
    AllJetAt.sum (f := fun j => D i j) fun j _ => ((hv.pd j).pd i).map _
  exact (AllJetAt.sum (f := fun i y => ∑ j, D i j y) (s := Finset.univ) (fun i _ => h i)).neg

lemma black_jet (hv : AllJetAt β A v x) {s : Hy ℝ} (hs : Ev (1 ≤ s)) :
    AllJetAt β A (blackout s v) x := by
  have h : AllJetAt β 1 (fun y => χ (s⁻¹ • y)) x := by
    refine ((Boxed.fixed χ_cd χ_compact).jet _).comp_centered (f := fun y => s⁻¹ • y) ?_
    simp only [← smul_sub]
    simpa only [one_mul] using
      (Pole.jet_sub_center x).const_smul (show s⁻¹ ≲[β] 1 from by ugrow [hs])
  exact (h.smul hv).mono (by ugrow [])

end

lemma correction [Zoom] [Early] {S : Hy (Set Y)} {v : Hy Fabric}
    (hv : ∀ x : Hy X, Thin (flat x) 1 ((R 1 x)⁻¹) v x)
    (hb : Ev (∀ x, v x ≠ 0 → lit S x)) : Ev (Correction S v) := by
  have hj (x : Hy X) : AllJetAt (flat x) ((R 1 x)⁻¹) v x :=
    roundAt_one.mp (((hv x).small Pole.one_pos').shrink (positive_d Pole.one_pos' x)
      (by ugrow [sizes Pole.one_pos' x]))
  have hc : Ev (ContDiff ℝ 2 v) := by
    simp only [contDiff_iff_contDiffAt, ev_forall]
    exact fun x => (hj x 2).cd
  have h : Ev (∀ s : ℝ, 1 ≤ s → ∀ x, ‖liftR (hiss s v x)‖ ≤ |b⁻¹|) := by
    simp only [ev_forall, ev_imp]
    intro s hs x
    have h1 := black_jet (Pjet (hj x)) hs
    have h2 := Pjet (black_jet (hj x) hs)
    have hh : ‖liftR (hiss s v x)‖ ≲[flat x] (R 1 x)⁻¹ := ((h1.sub h2).map liftR).val
    have e := sizes Pole.one_pos' x
    have he : Huge 0 (b⁻¹ * R 1 x) := b_huge.mono (by ugrow [b_pos, e])
    have he' : 1 ≺[flat x] b⁻¹ * R 1 x := he.one_strict
    exact (cheap_any (β := flat x) (x := ‖liftR (hiss s v x)‖) (y := b⁻¹)
      (by ugrow [hh, e, he'])).mono fun g => (le_abs_self _).trans g
  filter_upwards [hc, hb, h] with i hc hb h
  exact ⟨hc, hb, _, abs_nonneg _, h⟩

lemma theory [AngularTheory] [Profile.WaveTheory] : ReceptionTheory := by
  constructor
  intro _ _ f S hf
  obtain ⟨p, v, hp, hS, hv, hb, he⟩ := hf
  filter_upwards [hp.good, hS, correction hv hb, he] with i hp hs hv he
  intro l hl r hr hg
  have ha := Spectrum.quiet_Q hp hs hl hr hg
  have ht := ha.add (quiet_P hv hl hr hg)
  rw [add_zero] at ht
  refine ht.congr' ((eventually_gt_atTop 0).mono fun s h => ?_)
  beta_reduce
  rw [he, show blackout s (flatQ p.wave + flatP v)
    = blackout s (flatQ p.wave) + blackout s (flatP v) from by
      funext x; exact smul_add _ _ _]
  exact (hear_scan_add hr _
    ((black_cont (Spectrum.pass_flatQ hp).cont s).integrable_of_hasCompactSupport (black_cs h _))
    ((black_cont (Pcont hv.cd) s).integrable_of_hasCompactSupport (black_cs h _))).symm

end Relay

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Rig.Pulse.Radio.Relay.theory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse.Radio
