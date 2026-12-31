module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.SE.Pair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Clock
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Play.RayBorel

/-!
# Preparation for incoming radiation (§NP of CLK): layers

We work germwise at points of scri. Layer `n` means smooth divisibility
by a chosen defining function to power `n`. The leading coefficient has a
differential formula; annihilating it steps up a layer. In the characteristic
construction this is the filtration for successively improving the residual.

We give general calculus of layers and apply it to summation of asymptotic
series, and to the wave system in varying scale units. `Lens` bundles
such a coordinate change with local scale, for use also in estimates.
Then we specialize to the clock collar and prepare for the characteristic
construction with a scale-invariant extension operator.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.SE

open scoped Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
sb_fix_matrix

@[expose] public section
noncomputable section
section

open Set Filter Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Witness for the layer property. -/
structure Factor (f : E → ℝ) (n : ℕ) (g : E → F) (x : E) (q : E → F) : Prop where
  sm : Sm q x
  eqn : ∀ᶠ y in 𝓝 x, g y = f y ^ n • q y

/-- Smooth divisibility by the n-th power of `f`. -/
def Layer (f : E → ℝ) (n : ℕ) (g : E → F) (x : E) : Prop :=
  ∃ q, Factor f n g x q

def along (v : E → E) (g : E → F) (x : E) : F :=
  fderiv ℝ g x (v x)

/-- Explicit representative of leading coefficient by transverse derivatives. -/
def lead (f : E → ℝ) (v : E → E) : ℕ → (E → F) → E → F
  | 0, g => g
  | n + 1, g => fun x => (((n : ℝ) + 1) * along v f x)⁻¹ • lead f v n (along v g) x

structure Simple (f : E → ℝ) (v : E → E) (x : E) : Prop where
  sm : Sm f x
  zero : f x = 0
  sm_v : Sm v x
  nonzero : along v f x ≠ 0

/-- A face where the defining function vanishes simply, with a smooth
retraction in the line of the vector field v. -/
structure Face (C : Set E) (f : E → ℝ) (v σ : E → E) : Prop where
  simple : ∀ x ∈ C, Simple f v x
  fixed : ∀ x ∈ C, σ x = x
  sm : ∀ x ∈ C, Sm σ x
  near : ∀ x ∈ C, ∀ᶠ y in 𝓝 x, σ y ∈ C ∧ ∃ c : ℝ, y - σ y = c • v y

variable {f : E → ℝ} {n : ℕ} {g h q r : E → F} {x : E} {v : E → E}

namespace Factor

lemma layer (h : Factor f n g x q) : Layer f n g x := ⟨q, h⟩

lemma eventually (h : Factor f n g x q) : ∀ᶠ y in 𝓝 x, Factor f n g y q := by
  filter_upwards [h.sm.eventually, eventually_eventually_nhds.mpr h.eqn] with _ hs he
  exact ⟨hs, he⟩

lemma congr (hg : Factor f n g x q) (he : h =ᶠ[𝓝 x] g) :
    Factor f n h x q :=
  ⟨hg.sm, he.trans hg.eqn⟩

lemma pure (n : ℕ) (h : Sm q x) :
    Factor f n (fun y => f y ^ n • q y) x q :=
  ⟨h, .of_forall fun _ => rfl⟩

lemma add (hg : Factor f n g x q) (hh : Factor f n h x r) :
    Factor f n (fun y => g y + h y) x (fun y => q y + r y) := by
  refine ⟨hg.sm.add hh.sm, ?_⟩
  filter_upwards [hg.eqn, hh.eqn] with _ e e'
  rw [smul_add, e, e']

lemma sub (hg : Factor f n g x q) (hh : Factor f n h x r) :
    Factor f n (fun y => g y - h y) x (fun y => q y - r y) := by
  refine ⟨hg.sm.sub hh.sm, ?_⟩
  filter_upwards [hg.eqn, hh.eqn] with _ e e'
  rw [smul_sub, e, e']

lemma smul (hg : Factor f n g x q) {k : E → ℝ} (hk : Sm k x) :
    Factor f n (fun y => k y • g y) x (fun y => k y • q y) := by
  refine ⟨hk.smul hg.sm, ?_⟩
  filter_upwards [hg.eqn] with _ e
  rw [e, smul_comm]

lemma comp {k : G → E} {x : G} (hg : Factor f n g (k x) q) (hk : Sm k x) :
    Factor (fun y => f (k y)) n (fun y => g (k y)) x (fun y => q (k y)) :=
  ⟨hg.sm.comp hk, hk.cont.eventually hg.eqn⟩

lemma change {f' a : E → ℝ} (hg : Factor f n g x q) (ha : Sm a x)
    (he : ∀ᶠ y in 𝓝 x, f y = f' y * a y) :
    Factor f' n g x (fun y => a y ^ n • q y) := by
  refine ⟨(ha.pow n).smul hg.sm, ?_⟩
  filter_upwards [hg.eqn, he] with _ e he
  rw [e, he, mul_pow, mul_smul]

end Factor

namespace Layer

lemma sm (h : Layer f n g x) (hf : Sm f x) : Sm g x :=
  let ⟨_, h⟩ := h
  ((hf.pow n).smul h.sm).congr h.eqn

lemma vanish (h : Layer f n g x) (hf : Sm f x) (hz : f x = 0) :
    Vanish n g x := by
  obtain ⟨_, h⟩ := h
  exact (vanish_power hf hz h.sm n).congr h.eqn

lemma pure (n : ℕ) (h : Sm q x) : Layer f n (fun y => f y ^ n • q y) x :=
  (Factor.pure n h).layer

lemma congr (hg : Layer f n g x) (he : h =ᶠ[𝓝 x] g) : Layer f n h x :=
  let ⟨_, hg⟩ := hg
  (hg.congr he).layer

lemma zero : Layer f n (fun _ => (0 : F)) x := by
  simpa only [smul_zero] using pure (f := f) (x := x) n (Sm.const (c := (0 : F)))

lemma base (hg : Sm g x) : Layer f 0 g x := by
  simpa only [pow_zero, one_smul] using pure (f := f) 0 hg

lemma mono (hg : Layer f n g x) {m} (hm : m ≤ n) (hf : Sm f x) :
    Layer f m g x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨_, hg⟩ := hg
  refine ⟨_, (hf.pow k).smul hg.sm, ?_⟩
  filter_upwards [hg.eqn] with _ e
  rw [e, pow_add, mul_smul]

lemma add (hg : Layer f n g x) (hh : Layer f n h x) :
    Layer f n (fun y => g y + h y) x :=
  let ⟨_, hg⟩ := hg
  let ⟨_, hh⟩ := hh
  (hg.add hh).layer

lemma sub (hg : Layer f n g x) (hh : Layer f n h x) :
    Layer f n (fun y => g y - h y) x :=
  let ⟨_, hg⟩ := hg
  let ⟨_, hh⟩ := hh
  (hg.sub hh).layer

lemma comp {k : G → E} {x : G} (hg : Layer f n g (k x)) (hk : Sm k x) :
    Layer (fun y => f (k y)) n (fun y => g (k y)) x :=
  let ⟨_, hg⟩ := hg
  (hg.comp hk).layer

lemma change {f' a : E → ℝ} (hg : Layer f n g x) (ha : Sm a x)
    (he : ∀ᶠ y in 𝓝 x, f y = f' y * a y) :
    Layer f' n g x :=
  let ⟨_, hg⟩ := hg
  (hg.change ha he).layer

end Layer

/-! ### Extracting the coefficient -/

lemma Sm.along (hg : Sm g x) (hv : Sm v x) : Sm (along v g) x :=
  hg.fderiv.clm hv

lemma Factor.step (hg : Factor f (n + 1) g x q) (hf : Sm f x) (hv : Sm v x) :
    Factor f n (along v g) x (fun y =>
      f y • along v q y + (((n : ℝ) + 1) * along v f y) • q y) := by
  refine ⟨(hf.smul (hg.sm.along hv)).add
    ((Sm.const.mul (hf.along hv)).smul hg.sm), ?_⟩
  have he : g =ᶠ[𝓝 x] fun y => f y ^ (n + 1) • q y := hg.eqn
  filter_upwards [he.eventuallyEq_nhds, hf.eventually, hg.sm.eventually] with y he hf hq
  unfold along
  rw [he.fderiv_eq, fderiv_fun_smul (hf.pow _).diff hq.diff, fderiv_fun_pow _ hf.diff,
    Nat.add_sub_cancel, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
    add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
    smul_add, smul_smul, smul_smul, pow_succ, mul_comm _ (f y ^ n), mul_assoc]

lemma Factor.coeff (hg : Factor f n g x q) (s : Simple f v x) :
    lead f v n g x = q x := by
  induction n generalizing g q with
  | zero => simpa only [lead, pow_zero, one_smul] using hg.eqn.self_of_nhds
  | succ n ih =>
    simp only [lead, ih (hg.step s.sm s.sm_v), s.zero, zero_smul, zero_add,
      inv_smul_smul₀ (mul_ne_zero (show (n : ℝ) + 1 ≠ 0 by positivity) s.nonzero)]

lemma Layer.coeff_sub (hg : Layer f n g x) (hh : Layer f n h x) (s : Simple f v x) :
    lead f v n (fun y => g y - h y) x = lead f v n g x - lead f v n h x := by
  obtain ⟨q, hg⟩ := hg
  obtain ⟨r, hh⟩ := hh
  rw [(hg.sub hh).coeff s, hg.coeff s, hh.coeff s]

/-- At the first layer, any derivative reads the coefficient. -/
lemma Layer.d_one (hg : Layer f 1 g x) (s : Simple f v x) (a : E) :
    fderiv ℝ g x a = fderiv ℝ f x a • lead f v 1 g x := by
  obtain ⟨q, hg⟩ := hg
  have he : g =ᶠ[𝓝 x] fun y => f y • q y := by simpa only [pow_one] using! hg.eqn
  rw [hg.coeff s, he.fderiv_eq, fderiv_fun_smul s.sm.diff hg.sm.diff, s.zero, zero_smul,
    zero_add, ContinuousLinearMap.smulRight_apply]

lemma Simple.sm_lead (s : Simple f v x) (hg : Sm g x) (n : ℕ) :
    Sm (lead f v n g) x := by
  induction n generalizing g with
  | zero => rw [lead]; exact hg
  | succ n ih =>
    rw [lead]
    exact ((Sm.const.mul (s.sm.along s.sm_v)).inv
      (mul_ne_zero (by positivity) s.nonzero)).smul (ih (hg.along s.sm_v))

lemma cost_lead {x : Hy E} {f : Hy (E → ℝ)} {v : Hy (E → E)}
    {g : Hy (E → F)} {w : Hy ℝ}
    (hf : Cost 1 f x) (hv : Cost 1 v x) (hs : 1 ≲ along v f x)
    (hg : Cost w g x) (n : ℕ) : Cost w (lead f v n g) x := by
  induction n generalizing g with
  | zero => simp only [lead]; exact hg
  | succ n ih =>
    simp only [lead]
    have hmul := (Cost.std ((n : ℝ) + 1)).mul (show Cost 1 (along v f) x from
      hf.fderiv.clm hv)
    have hn : 1 ≲ (n : ℝ) + 1 := .of_le (.of_forall zero_le_one)
      (.of_forall (le_add_of_nonneg_left (Nat.cast_nonneg _)))
    refine (hmul.inv ?_).smul (ih (hg.fderiv.clm_one hv))
    simpa only [mul_one] using hn.mul hs

/-! ### Improving the layer -/

lemma Sm.chord (h : Sm g x) : Sm (chord g) (x, x) := by
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [prod_mem_nhds (Metric.ball_mem_nhds x hr) (Metric.ball_mem_nhds x hr)]
    with p hp
  refine contDiffAt_chord (fun z hz => ?_) (by simp)
  have hc : ContDiffAt ℝ ∞ g z := hb ((convex_ball x r).segment_subset hp.1 hp.2 hz)
  simpa using hc

variable {σ : E → E} {C : Set E}

namespace Face

private def delta (v σ : E → E) (g : E → F) (x : E) : F :=
  chord g (x, σ x) (v x)

variable (c : Face C f v σ)
include c

private lemma sm_delta (hx : x ∈ C) (hg : Sm g x) :
    Sm (delta v σ g) x :=
  (Sm.comp (by rw [c.fixed x hx]; exact hg.chord)
    (Sm.id.prod (c.sm x hx))).clm (c.simple x hx).sm_v

variable [CompleteSpace F]

private lemma delta_eq (hx : x ∈ C) (hg : Sm g x)
    (hz : ∀ᶠ y in 𝓝 x, y ∈ C → g y = 0) :
    ∀ᶠ y in 𝓝 x, ∀ a : ℝ, y - σ y = a • v y → a • delta v σ g y = g y := by
  have ht : Tendsto σ (𝓝 x) (𝓝 x) := by
    simpa only [ContinuousAt, c.fixed x hx] using (c.sm x hx).cont
  have hs : ∀ z ∈ segment ℝ x x, ContDiffAt ℝ 1 g z := by
    rw [segment_same]
    rintro _ rfl
    exact hg.cd.of_le (by simp)
  filter_upwards [(tendsto_id.prodMk_nhds ht).eventually (eventually_chord_apply_sub hs),
    ht.eventually hz, c.near x hx] with y he hz hy
  intro a ha
  simp only [id_eq] at he
  rw [delta, ← map_smul, ← ha, he, hz hy.1, sub_zero]

lemma one (hx : x ∈ C) (hg : Sm g x) (hz : ∀ᶠ y in 𝓝 x, y ∈ C → g y = 0) :
    Layer f 1 g x := by
  have hf := (c.simple x hx).sm
  have hn : delta v σ f x ≠ 0 := by
    rw [delta, c.fixed x hx, chord_diag]
    exact (c.simple x hx).nonzero
  refine ⟨_, ((c.sm_delta hx hf).inv hn).smul (c.sm_delta hx hg), ?_⟩
  filter_upwards [(c.sm_delta hx hf).cont.eventually_ne hn, c.near x hx, c.delta_eq hx hg hz,
    c.delta_eq hx hf (.of_forall fun _ h => (c.simple _ h).zero)] with y hn hy hg hf
  obtain ⟨a, ha⟩ := hy.2
  rw [pow_one, ← hg a ha, ← hf a ha, smul_smul, smul_eq_mul, mul_inv_cancel_right₀ hn]

lemma improve (hx : x ∈ C) (hg : Layer f n g x)
    (hz : ∀ᶠ y in 𝓝 x, y ∈ C → lead f v n g y = 0) :
    Layer f (n + 1) g x := by
  obtain ⟨q, hg⟩ := hg
  have hl : Layer f 1 q x := by
    refine c.one hx hg.sm ?_
    filter_upwards [hg.eventually, hz] with _ hg hz
    exact fun hy => (hg.coeff (c.simple _ hy)).symm.trans (hz hy)
  obtain ⟨r, hr⟩ := hl
  refine ⟨_, hr.sm, ?_⟩
  filter_upwards [hg.eqn, hr.eqn] with _ hg hr
  rw [hg, hr, pow_one, smul_smul, pow_succ]

end Face

/-! ### Layered summation by an extra variable -/

namespace Axis

def normal (_ : E × ℝ) : E × ℝ := (0, 1)

lemma along_snd (p : E × ℝ) : along normal Prod.snd p = 1 := by
  rw [along, hasFDerivAt_snd.fderiv]
  rfl

lemma face : Face {p : E × ℝ | p.2 = 0} Prod.snd normal (fun p => (p.1, 0)) where
  simple p hp := ⟨.of_cd contDiff_snd, hp, .const, by rw [along_snd]; exact one_ne_zero⟩
  fixed p hp := Prod.ext rfl (Eq.symm hp)
  sm _ _ := (Sm.of_cd contDiff_fst).prod Sm.const
  near _ _ := .of_forall fun p => ⟨rfl, p.2, by ext <;> simp [normal]⟩

variable {g : E × ℝ → F}

private lemma lead_zero (hs : Sm g (x, 0)) (hz : iteratedDeriv n (fun t => g (x, t)) 0 = 0) :
    lead Prod.snd normal n g (x, 0) = 0 := by
  induction n generalizing g with
  | zero => simpa only [lead, iteratedDeriv_zero] using hz
  | succ n ih =>
    have he : deriv (fun t => g (x, t)) =ᶠ[𝓝 0] fun t => along normal g (x, t) := by
      filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hs.eventually]
        with t ht
      exact (ht.diff.hasFDerivAt.comp_hasDerivAt (f := fun t => (x, t)) t
        ((hasFDerivAt_const x t).prodMk (hasFDerivAt_id t)).hasDerivAt).deriv
    rw [iteratedDeriv_succ', he.iteratedDeriv_eq] at hz
    simp only [lead, ih (hs.along (v := normal) Sm.const) hz, smul_zero]

private lemma layer [CompleteSpace F] (hs : ContDiff ℝ ∞ g)
    (hz : ∀ k < n, ∀ x, iteratedDeriv k (fun t => g (x, t)) 0 = 0) :
    Layer Prod.snd n g (x, 0) := by
  induction n with
  | zero => exact .base (.of_cd hs)
  | succ n ih =>
    refine face.improve rfl (ih fun _ hk => hz _ (Nat.lt_succ_of_lt hk)) (.of_forall ?_)
    rintro ⟨x, t⟩ (ht : t = 0)
    exact ht ▸ lead_zero (.of_cd hs) (hz n (Nat.lt_succ_self _) x)

def seriesPart (a : ℕ → E → F) (n : ℕ) (p : E × ℝ) : F :=
  ∑ i ∈ Finset.range n, p.2 ^ i • a i p.1

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private lemma part_jet (a : ℕ → E → F) {k} (hk : k < n) :
    iteratedDeriv k (fun t => seriesPart a n (x, t)) 0 = (k.factorial : ℝ) • a k x := by
  have hi (i : ℕ) : ContDiffAt ℝ k (fun t : ℝ => t ^ i) 0 := contDiffAt_id.pow i
  change iteratedDeriv k (fun t : ℝ => ∑ i ∈ Finset.range n, t ^ i • a i x) 0 = _
  rw [iteratedDeriv_fun_sum (f := fun i t => t ^ i • a i x)
    (fun i _ => (hi i).smul contDiffAt_const)]
  simp only [iteratedDeriv_smul_const (hi _), iteratedDeriv_pow]
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hk)]
  · rw [Nat.sub_self, pow_zero, mul_one, Nat.descFactorial_self]
  · intro i _ h
    rcases lt_or_gt_of_ne h with h | h
    · rw [Nat.descFactorial_of_lt h, Nat.cast_zero, zero_mul, zero_smul]
    · rw [zero_pow (Nat.sub_pos_of_lt h).ne', mul_zero, zero_smul]

lemma series [ProperSpace E] [CompleteSpace F] (a : ℕ → E → F)
    (ha : ∀ i, ContDiff ℝ ∞ (a i)) :
    ∃ g : E × ℝ → F, ContDiff ℝ ∞ g ∧ ∀ n x,
      Layer Prod.snd n (fun p => g p - seriesPart a n p) (x, 0) := by
  have hb (i) : ContDiff ℝ ∞ (fun x => (i.factorial : ℝ) • a i x) :=
    contDiff_const.smul (ha i)
  obtain ⟨g, hg, hz, -⟩ := SmoothBranching.Play.borel_axis hb
  refine ⟨g, hg, fun n x => ?_⟩
  have hs : ContDiff ℝ ∞ (seriesPart a n) :=
    ContDiff.sum fun i _ => (contDiff_snd.pow _).smul ((ha i).comp contDiff_fst)
  apply layer (hg.sub hs)
  intro k hk y
  have aux {u : E × ℝ → F} (hu : ContDiff ℝ ∞ u) :
      ContDiffAt ℝ k (fun t => u (y, t)) 0 :=
    contDiffAt_infty.mp (hu.comp (contDiff_const.prodMk contDiff_id)).contDiffAt k
  rw [iteratedDeriv_fun_sub (aux hg) (aux hs), hz, part_jet _ hk, sub_self]

end Axis

/-- Sum the series with formal terms `f^i a_i` on a Euclidean chart
domain. Guarantees smooth divisibility of each remainder. -/
lemma sum_on_chart [ProperSpace E] [CompleteSpace F] {s : Set E}
    (j k : E → E) (hj : ∀ x, Sm j x ∧ j x ∈ s)
    (hk : ∀ x ∈ s, Sm k x ∧ ∀ᶠ y in 𝓝 x, j (k y) = y)
    (a : ℕ → E → F) (ha : ∀ i x, x ∈ s → Sm (a i) x)
    (f : E → ℝ) :
    ∃ u : E → F, ∀ x ∈ s, Sm f x → Sm u x ∧
      (f x = 0 → ∀ n, Layer f n
        (fun y => u y - ∑ i ∈ Finset.range n, f y ^ i • a i y) x) := by
  obtain ⟨g, hg, hr⟩ := Axis.series (fun i z => a i (j z)) (fun i =>
    contDiff_iff_contDiffAt.mpr fun x => ((ha _ _ (hj x).2).comp (hj x).1).cd)
  refine ⟨fun x => g (k x, f x), fun x hx hf => ?_⟩
  have hp := (hk x hx).1.prod hf
  refine ⟨hp.then_cd hg, fun hz n => ?_⟩
  have hu := hr n (k x)
  rw [← hz] at hu
  refine (Layer.comp (k := fun y => (k y, f y)) hu hp).congr ?_
  filter_upwards [(hk x hx).2] with _ h
  simp only [Axis.seriesPart, h]

lemma sum_on_slab [CompleteSpace F] (t : ℝ)
    (a : ℕ → V 4 → F) (ha : ∀ i x, x 0 < t → Sm (a i) x)
    (f : V 4 → ℝ) :
    ∃ u : V 4 → F, ∀ x, x 0 < t → Sm f x → Sm u x ∧
      (f x = 0 → ∀ n, Layer f n
        (fun y => u y - ∑ i ∈ Finset.range n, f y ^ i • a i y) x) := by
  let j (x : V 4) := tx (t - Real.exp (x 0)) (sp x)
  let k (x : V 4) := tx (Real.log (t - x 0)) (sp x)
  have hs {x : V 4} {g : V 4 → ℝ} (hg : Sm g x) :
      Sm (fun y => tx (g y) (sp y)) x := by
    refine Sm.pi ?_
    intro i
    cases i using Fin.cases with
    | zero => exact hg
    | succ i => exact Sm.id.apply i.succ
  refine sum_on_chart (s := {x : V 4 | x 0 < t}) j k (fun x => ?_) (fun x hx => ?_) a ha f
  · exact ⟨hs (Sm.const.sub ((Sm.id.apply 0).then_cd contDiff_id.exp)),
      sub_lt_self _ (Real.exp_pos _)⟩
  · have hlt : ∀ᶠ y in 𝓝 x, y 0 < t :=
      (isOpen_lt (continuous_apply 0) continuous_const).eventually_mem hx
    constructor
    · apply hs
      filter_upwards [hlt] with y hy
      exact (contDiffAt_const.sub ((Sm.id.apply 0).cd)).log (sub_pos.mpr hy).ne'
    · filter_upwards [hlt] with y hy
      simp [j, k, sp_tx, Real.exp_log (sub_pos.mpr hy)]

/-- Asymptotic sum of updates starting in positive order. -/
lemma sum_updates [CompleteSpace F] (t : ℝ) (f : V 4 → ℝ) (m : ℕ)
    (u : ℕ → V 4 → F)
    (step : ∀ n, ∃ a : V 4 → F, (∀ x, x 0 < t → Sm a x) ∧
      ∀ x, u (n + 1) x = u n x + f x ^ (m + n) • a x) :
    ∃ v : V 4 → F, ∀ x, x 0 < t → Sm f x →
      Sm (fun y => v y - u 0 y) x ∧
      (f x = 0 → ∀ n, Layer f (m + n) (fun y => v y - u n y) x) := by
  choose a ha he using step
  have eqn (n : ℕ) (x : V 4) :
      u n x = u 0 x + f x ^ m • ∑ i ∈ Finset.range n, f x ^ i • a i x := by
    induction n with
    | zero => rw [Finset.sum_range_zero, smul_zero, add_zero]
    | succ n ih =>
      rw [he, ih, Finset.sum_range_succ, smul_add, smul_smul, pow_add, add_assoc]
  obtain ⟨v, hv⟩ := sum_on_slab t a ha f
  refine ⟨fun x => u 0 x + f x ^ m • v x, fun x hx hf => ?_⟩
  obtain ⟨hs, hr⟩ := hv x hx hf
  refine ⟨by simpa only [add_sub_cancel_left] using (hf.pow m).smul hs, fun hz n => ?_⟩
  obtain ⟨_, h⟩ := hr hz n
  refine ⟨_, h.sm, ?_⟩
  filter_upwards [h.eqn] with y hy
  rw [eqn n, add_sub_add_left_eq_sub, ← smul_sub, hy, smul_smul, pow_add]

/-! ### Residuals at layers -/

section
open Cartan

variable {b c : BField} {u v : WField} {h k : HField} {x : V 4}

lemma cx_congr (hb : b =ᶠ[𝓝 x] c) (hu : u =ᶠ[𝓝 x] v) :
    cx b u =ᶠ[𝓝 x] cx c v := by
  filter_upwards [hb, hu] with _ eb eu
  rw [cx, cx, eb, eu]

lemma drive_congr (hb : b =ᶠ[𝓝 x] c) (hu : u =ᶠ[𝓝 x] v) :
    drive b u =ᶠ[𝓝 x] drive c v := by
  filter_upwards [hb, hu.eventuallyEq_nhds] with _ eb eu
  rw [drive, drive, grad_congr eu, eu.self_of_nhds, eb]

lemma gauge_congr (hb : b =ᶠ[𝓝 x] c) (hu : u =ᶠ[𝓝 x] v) (hh : h =ᶠ[𝓝 x] k) :
    gauge b u h =ᶠ[𝓝 x] gauge c v k := by
  filter_upwards [drive_congr hb hu, hh] with _ ed eh
  rw [gauge, gauge, ed, eh]

lemma residual_congr [YMAPI] (hb : b =ᶠ[𝓝 x] c) (hu : u =ᶠ[𝓝 x] v) (hh : h =ᶠ[𝓝 x] k) :
    residual b u h =ᶠ[𝓝 x] residual c v k := by
  filter_upwards [hb, (cx_congr hb hu).eventuallyEq_nhds,
    (gauge_congr hb hu hh).eventuallyEq_nhds] with _ eb ec eg
  rw [residual, residual, eb, YMAPI.reduced_congr ec eg]

/-- Hypotheses for the indicial formula: in particular the defining
function must satisfy the eikonal equation modulo itself. -/
structure Shell (f : V 4 → ℝ) (b : BField) (u : WField) (h : HField)
    (x : V 4) : Prop where
  sm : Sm f x
  zero : f x = 0
  sound : Sound b u x
  sm_h : Sm h x
  null : Layer f 1 (fun y =>
    bil (inverse (b y) (u y)) (grad f y) (grad f y)) x

namespace Shell

variable [ReducedAPI] [IndicialAPI] [YMAPI] {f : V 4 → ℝ}

lemma indicial (s : Shell f b u h x) (hm : 2 ≤ n) :
    ∃ L : WVal →ₗ[ℝ] WVal, ∀ {v ψ : WField},
      Factor f n (fun y => v y - u y) x ψ →
      ∃ k, Factor f (n - 1) (fun y => residual b v h y - residual b u h y) x k ∧
        k x = (2 * (n : ℝ)) •
          fderiv ℝ ψ x (inverse (b x) (u x) *ᵥ grad f x) + L (ψ x) := by
  obtain ⟨q, hq⟩ := s.null
  obtain ⟨L, hL⟩ := IndicialAPI.correction hm (s.sound.eventually_fields s.sm_h)
    s.zero s.sm hq.sm (by simpa only [pow_one, smul_eq_mul] using hq.eqn)
  refine ⟨L, ?_⟩
  intro v ψ hv
  obtain ⟨k, hs, he, hk⟩ := hL ψ hv.sm
  have ev : v =ᶠ[𝓝 x] fun y => u y + f y ^ n • ψ y := by
    filter_upwards [hv.eqn] with _ e
    rw [← e, add_sub_cancel]
  refine ⟨k, ⟨hs, ?_⟩, hk⟩
  filter_upwards [residual_congr (b := b) (h := h) .rfl ev .rfl, he] with _ e he
  rw [e]
  exact he

lemma update (s : Shell f b u h x) (hn : 2 ≤ n)
    (hu : Layer f (n - 1) (residual b u h) x)
    (hv : Layer f n (fun y => v y - u y) x) :
    Layer f (n - 1) (residual b v h) x := by
  obtain ⟨_, hL⟩ := s.indicial hn
  obtain ⟨_, hv⟩ := hv
  obtain ⟨_, hk, -⟩ := hL hv
  simpa only [sub_add_cancel] using hk.layer.add hu

/-- End of a formal iteration at this point. -/
lemma final {u : ℕ → WField}
    (s : ∀ n, Shell f b (u n) h x)
    (hu : ∀ n, Layer f (n + 1) (residual b (u n) h) x)
    (hv : ∀ n, Layer f (n + 2) (fun y => v y - u n y) x) :
    FlatAt (residual b v h) x :=
  .of_vanish fun n =>
    (((s n).update (Nat.le_add_left ..) (hu n) (hv n)).vanish (s n).sm (s n).zero).mono
      (Nat.le_succ _)

end Shell

lemma Sound.adjust (s : Sound b u x) (hs : Sm (fun y => v y - u y) x)
    (he : v x = u x) : Sound b v x where
  bSm := s.bSm
  uSm := by simpa only [sub_add_cancel] using hs.add s.uSm
  reg := he.symm ▸ s.reg

/-- Invariance of full residual vanishing at points (e.g. vertex). -/
lemma residual_flat [ReducedAPI] [Profile] [ProfileAPI]
    (s : Sound b u x) (hh : Sm h x) (hr : FlatAt (residual b u h) x)
    (hu : FlatAt (fun y => v y - u y) x)
    (hk : FlatAt (fun y => k y - h y) x) :
    FlatAt (residual b v k) x :=
  (s.stable.residual_close s.stable.bCost.close ((flat_diff_iff s.uSm).mp hu)
    ((flat_diff_iff hh).mp hk) tiny_zero).cost hr.cost

end

/-! ### Changing scales in the layer calculation

We will extract the layer equation after both a coordinate change and
a diagonal field rescaling, the latter by powers of the local size d.
We call such a reading frame a lens. Rescaled profiles can be estimated
directly; we need here just the leading derivative structure that turns
the layer equation into transport.
-/

section Diagonal
variable {ι : Type}

/-- Activation by weights p on a scalar array. -/
def act (p : ι → ℕ) (d : ℝ) (u : ι → ℝ) (i : ι) : ℝ :=
  d ^ p i * u i

def raise (p : ι → ℕ) (m : ℕ) (i : ι) := p i + m

def pW (i : Slot) := (grade i).val
def pR : Slot → ℕ := raise pW 2
def pH (i : PairIdx) := (pairGrade i).val + 1

variable (p : ι → ℕ) (d : ℝ) (u v : ι → ℝ)

lemma act_add : act p d (u + v) = act p d u + act p d v :=
  funext fun _ => mul_add ..

lemma act_sub : act p d (u - v) = act p d u - act p d v :=
  funext fun _ => mul_sub ..

lemma act_smul (a : ℝ) : act p d (a • u) = a • act p d u :=
  funext fun _ => mul_left_comm ..

lemma act_zero : act p d 0 = 0 :=
  funext fun _ => mul_zero _

def actLinear : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun := act p d
  map_add' := act_add p d
  map_smul' _ _ := act_smul ..

lemma act_one : act p 1 u = u := by
  funext
  rw [act, one_pow, one_mul]

lemma act_mul (b : ℝ) : act p (d * b) u = act p d (act p b u) := by
  funext
  rw [act, act, act, mul_pow, mul_assoc]

lemma act_raise (m : ℕ) :
    act (raise p m) d u = d ^ m • act p d u := by
  funext
  rw [act, Pi.smul_apply, act, raise, pow_add, mul_comm _ (d ^ m), mul_assoc, smul_eq_mul]

variable {d}

lemma act_cancel (hd : d ≠ 0) : act p d⁻¹ (act p d u) = u := by
  rw [← act_mul, inv_mul_cancel₀ hd, act_one]

lemma act_cancel' (hd : d ≠ 0) : act p d (act p d⁻¹ u) = u := by
  rw [← act_mul, mul_inv_cancel₀ hd, act_one]

lemma act_ratio (b : ℝ) (hd : d ≠ 0) : act p (b / d) (act p d u) = act p b u := by
  rw [← act_mul, div_mul_cancel₀ _ hd]

variable [Fintype ι]

protected lemma Sm.act {u : E → ι → ℝ} {d : E → ℝ}
    (hu : Sm u x) (hd : Sm d x) : Sm (fun y => act p (d y) (u y)) x :=
  .pi fun i => (hd.pow _).mul (hu.apply i)

protected lemma Cost.act {u : Hy (E → ι → ℝ)} {x : Hy E} {d : Hy (E → ℝ)} {w : Hy ℝ}
    (hu : Cost w u x) (hd : Cost 1 d x) : Cost w (fun y => act p (d y) (u y)) x :=
  .pi fun i => (hd.pow _).mul (hu.apply i)

protected lemma Close.act {u v : Hy (E → ι → ℝ)} {x : Hy E} {d : Hy (E → ℝ)} {w : Hy ℝ}
    (hu : Close w u v x) (hd : Cost 1 d x) :
    Close w (fun y => act p (d y) (u y)) (fun y => act p (d y) (v y)) x :=
  .pi fun i => (hd.pow _).close.mul (hu.apply i)

lemma act_pd {x : V 4} {d : V 4 → ℝ} (hd : Sm d x) (j : Fin 4) :
    ∃ L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ), ∀ {u : V 4 → ι → ℝ}, Sm u x →
    pd j (fun y => act p (d y) (u y)) x =
      L (u x) + act p (d x) (pd j u x) := by
  refine ⟨LinearMap.mul ℝ _ (fun i => pd j (fun y => d y ^ p i) x), ?_⟩
  intro u hu
  funext i
  rw [← pd_apply (hu.act p hd).diff i]
  change pd j (fun y => d y ^ p i * u y i) x = _
  rw [pd_fun_mul (hd.pow _).diff (hu.apply i).diff, pd_apply hu.diff i]
  rfl

end Diagonal

structure Lens where
  k : V 4 → V 4
  d : V 4 → ℝ

namespace Lens

variable (l : Lens) {ι : Type}

structure Good (x : V 4) : Prop where
  change : Change l.k x
  sm : Sm l.d x
  pos : 0 < l.d x

def read (p : ι → ℕ) (g : V 4 → ι → ℝ) (x : V 4) : ι → ℝ :=
  act p (l.d x) (g (l.k x))

def depth (f : V 4 → ℝ) (x : V 4) : ℝ :=
  f (l.k x) / l.d x ^ 2

variable (p : ι → ℕ) {g h : V 4 → ι → ℝ}

lemma read_add :
    l.read p (fun y => g y + h y) = fun y => l.read p g y + l.read p h y :=
  funext fun _ => act_add ..

lemma read_sub :
    l.read p (fun y => g y - h y) = fun y => l.read p g y - l.read p h y :=
  funext fun _ => act_sub ..

lemma read_zero : l.read p (fun _ => 0) = fun _ => 0 := funext fun _ => act_zero ..

lemma read_ratio (m : Lens) {x y} (h : l.k x = m.k y) (hd : m.d y ≠ 0) :
    l.read p g x = act p (l.d x / m.d y) (m.read p g y) := by
  rw [read, read, act_ratio _ _ _ hd, h]

variable {l} {x : V 4}

namespace Good

lemma nz (hl : l.Good x) : l.d x ≠ 0 := hl.pos.ne'

lemma nz_ev (hl : l.Good x) : ∀ᶠ y in 𝓝 x, l.d y ≠ 0 :=
  hl.sm.cont.eventually_ne hl.nz

lemma read_congr (hl : l.Good x) (he : g =ᶠ[𝓝 (l.k x)] h) :
    l.read p g =ᶠ[𝓝 x] l.read p h := by
  filter_upwards [hl.change.sm.cont.eventually he] with _ he
  rw [read, read, he]

variable {f : V 4 → ℝ}

lemma depth_sm (hl : l.Good x) (hf : Sm f (l.k x)) :
    Sm (l.depth f) x :=
  (hf.comp hl.change.sm).div (hl.sm.pow _) (pow_ne_zero _ hl.nz)

lemma layer_of_comp {g : V 4 → F} (hl : l.Good x)
    (hg : Layer (l.depth f) n (fun y => g (l.k y)) x) :
    Layer f n g (l.k x) := by
  obtain ⟨j, hj, left, right⟩ := hl.change.inverse
  have he : ∀ᶠ y in 𝓝 x, l.depth f y = f (l.k y) * (l.d y ^ 2)⁻¹ :=
    .of_forall fun _ => div_eq_mul_inv ..
  obtain ⟨q, hq⟩ := hg.change ((hl.sm.pow 2).inv (pow_ne_zero _ hl.nz)) he
  refine ⟨_, Sm.comp (f := j) (g := q) (by rw [left.self_of_nhds]; exact hq.sm) hj, ?_⟩
  filter_upwards [(Change.tendsto_inverse hj left).eventually hq.eqn, right] with _ he hr
  rwa [hr] at he

variable [Fintype ι]

lemma read_sm (hl : l.Good x) (hg : Sm g (l.k x)) : Sm (l.read p g) x :=
  (hg.comp hl.change.sm).act p hl.sm

lemma sm_of_read (hl : l.Good x) (hg : Sm (l.read p g) x) : Sm g (l.k x) :=
  hl.change.sm_of_comp_right ((hg.act p (hl.sm.inv hl.nz)).congr
    (hl.nz_ev.mono fun _ hn => (act_cancel p _ hn).symm))

lemma read_factor_eq {x : V 4} (q : V 4 → ι → ℝ)
    (hn : l.d x ≠ 0) (he : g (l.k x) = f (l.k x) ^ n • q (l.k x)) :
    l.read p g x = l.depth f x ^ n • l.read (raise p (2 * n)) q x := by
  rw [read, read, he, act_smul, act_raise, smul_smul, depth,
    pow_mul, ← mul_pow, div_mul_cancel₀ _ (pow_ne_zero _ hn)]

lemma read_factor {q : V 4 → ι → ℝ} (hl : l.Good x) (hg : Factor f n g (l.k x) q) :
    Factor (l.depth f) n (l.read p g) x (l.read (raise p (2 * n)) q) := by
  refine ⟨hl.read_sm _ hg.sm, ?_⟩
  filter_upwards [hl.nz_ev, hl.change.sm.cont.eventually hg.eqn] with _ hn he
  exact read_factor_eq p q hn he

lemma read_layer (hl : l.Good x) (hg : Layer f n g (l.k x)) :
    Layer (l.depth f) n (l.read p g) x :=
  let ⟨_, h⟩ := hg
  (hl.read_factor p h).layer

lemma layer_of_read (hl : l.Good x) (hg : Layer (l.depth f) n (l.read p g) x) :
    Layer f n g (l.k x) := by
  obtain ⟨q, hq⟩ := hg
  refine hl.layer_of_comp ⟨_, hq.sm.act p (hl.sm.inv hl.nz), ?_⟩
  filter_upwards [hl.nz_ev, hq.eqn] with _ hn he
  rw [← act_smul, ← he, read, act_cancel _ _ hn]

/-- The principal term (scalar times derivative) passes through the
rescaling unchanged; differentiating the weights only changes the linear
endomorphism on values. -/
lemma read_transport (hl : l.Good x) (a : ℝ) (L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) :
    ∃ M : (ι → ℝ) →ₗ[ℝ] (ι → ℝ), ∀ {q : V 4 → ι → ℝ}, Sm q (l.k x) →
      act p (l.d x)
        (a • fderiv ℝ q (l.k x) (pd 0 l.k x) + L (q (l.k x))) =
        a • pd 0 (l.read p q) x + M (l.read p q x) := by
  obtain ⟨T, hT⟩ := act_pd p hl.sm 0
  refine ⟨((actLinear p (l.d x)).comp L - a • T).comp (actLinear p (l.d x)⁻¹), ?_⟩
  intro q hq
  let u := q ∘ l.k
  change _ = a • pd 0 (fun y => act p (l.d y) (u y)) x +
    (act p (l.d x) (L (act p (l.d x)⁻¹ (act p (l.d x) (u x)))) -
     a • T (act p (l.d x)⁻¹ (act p (l.d x) (u x))))
  have hu : Sm u x := hq.comp hl.change.sm
  have he : pd 0 u x = _ := pd_comp hq.diff hl.change.sm.diff
  rw [hT hu, he, act_cancel _ _ hl.nz, smul_add, act_add, act_smul]
  rw [add_comm (a • T _), add_assoc, add_sub_cancel]
  rfl

end Good
end Lens

def pCorrection (n : ℕ) := raise pW (2 * n)

lemma pR_raise (hn : 0 < n) : raise pR (2 * (n - 1)) = pCorrection n := by
  funext i
  simp only [pR, pCorrection, raise]
  omega

lemma Shell.lead_read [ReducedAPI] [IndicialAPI] [Cartan.YMAPI]
    {f : V 4 → ℝ} {b : BField} {u : WField} {h : HField} {l : Lens} {x : V 4}
    (s : Shell f b u h (l.k x)) (hn : 2 ≤ n) (hl : l.Good x)
    {z : V 4 → V 4} (hs : Simple (l.depth f) z x)
    {τ : ℝ} (ht :
      inverse (b (l.k x)) (u (l.k x)) *ᵥ grad f (l.k x) = τ • pd 0 l.k x) :
    ∃ M : WVal →ₗ[ℝ] WVal, ∀ {v q : WField},
      Factor f n (fun y => v y - u y) (l.k x) q →
        lead (l.depth f) z (n - 1)
          (l.read pR (fun y => residual b v h y - residual b u h y)) x =
        (2 * n * τ) • pd 0 (l.read (pCorrection n) q) x +
          M (l.read (pCorrection n) q x) := by
  obtain ⟨L, hL⟩ := s.indicial hn
  obtain ⟨M, hM⟩ := hl.read_transport (pCorrection n) (2 * n * τ) L
  refine ⟨M, ?_⟩
  intro v q hq
  obtain ⟨k, hk, he⟩ := hL hq
  rw [(hl.read_factor pR hk).coeff hs, pR_raise (by omega), Lens.read, he, ht,
    map_smul, smul_smul]
  exact hM hq.sm

/-! ### Scaling lenses -/

def plate (d : ℝ) (k : V 4 → V 4) : Lens where
  k y := k (d • y)
  d _ := d

section Plate
open scoped Ultra.Grow
variable {ι : Type} [Fintype ι]

lemma plate_good {d : ℝ} (hd : 0 < d) {k : V 4 → V 4} {x : V 4}
    (hk : Change k (d • x)) : (plate d k).Good x :=
  ⟨Change.comp (φ := fun y => d • y) hk (.smul hd.ne' _), .const, hd⟩

variable {g : V 4 → ι → ℝ} (p : ι → ℕ) {d : Hy ℝ} {x : Hy (V 4)}

lemma Sm.plate_cost (hg : Sm g 0) (hd : d ≺ 1) (hx : ‖x‖ ≲ 1) :
    Cost 1 ((plate d id).read p g) x := by
  have h := hg.scale hd hx
  simp only [dil, zero_add] at h
  exact h.act p (.const' hd.bound)

lemma FlatAt.plate_cost (hg : FlatAt g 0) (hd : d ≺ 1) (hx : ‖x‖ ≲ 1) (n : ℕ) :
    Cost (d ^ n) ((plate d id).read p g) x := by
  have h := hg.scale hd hx n
  simp only [dil, zero_add] at h
  exact h.act p (.const' hd.bound)

lemma flat_of_plate (hz : g 0 = 0)
    (hg : ∀ (d : Hy ℝ) (x : Hy (V 4)), d ≺ 1 → Ev (0 < d) → ‖x‖ ≐ 1 →
      ∀ n : ℕ, 0 < n → Cost (d ^ n) ((plate d id).read p g) x) :
    FlatAt g 0 := by
  refine Rapid.flat ⟨hz, ?_⟩
  intro d hd hp x hx n
  simp only [dil, zero_add]
  refine Cost.pi ?_
  intro i
  have h : Cost (d ^ (n + 1 + p i)) (fun y => d ^ p i * g (d • y) i) x :=
    (hg d x hd hp hx _ (by omega)).apply i
  refine (((Cost.const' (.refl (d ^ p i)⁻¹)).mul' h).mono ?_).congr ?_
  · simp only [pow_add, pow_one]
    ugrow [hd]
  · exact hp.mono fun h => .of_forall fun _ =>
      (inv_mul_cancel_left₀ (pow_ne_zero _ h.ne') _).symm

end Plate

end

/-!
# Extending trace coefficients through the collar

Both the finite prescription on the cone and the higher indicial corrections
will use an extension operator supported in a fixed, scale-invariant collar.
Here we specialize the layer calculus to this collar and set up jet cost rules
for passage between clock and sample coordinates. Coefficients for extension
may be expressed either in global spacetime units (`wrap`) or in local
clock units with prescribed weights (`extend`). The latter is used when
a trace coefficient is a solution of the indicial transport equation.
-/

open SmoothBranching.Extensions

open _root_.Set _root_.Filter Ultra Clock
open scoped Topology _root_.ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

variable {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

section
variable [HasContDiffBump E]

def unitBump : ContDiffBump (0 : E) := ⟨1/2, 1, by norm_num, by norm_num⟩

def cut (x : E) : ℝ := (unitBump (E := E)) x

lemma cd_cut : ContDiff ℝ ∞ (cut (E := E)) := unitBump.contDiff

lemma cut_off {x : E} (hx : 1 ≤ ‖x‖) : cut x = 0 :=
  unitBump.zero_of_le_dist (by rw [dist_zero_right]; exact hx)

lemma cut_near : ∀ᶠ x in 𝓝 (0 : E), cut x = 1 := unitBump.eventuallyEq_one

end

structure Collar (r : Rig) (κ : ℝ) : Prop where
  rig : r.Good
  band : Band r κ

def size (c : V 4) := mesh (c 0)

def window : Lens where
  k := cz
  d := size

lemma sm_size (c : V 4) : Sm size c :=
  .of_cd (cd_mesh.comp (contDiff_apply ℝ ℝ _))

lemma sm_zc {z : V 4} (hz : z ∈ slab) : Sm zc z :=
  (isOpen_slab.eventually_mem hz).mono fun _ hy => cd_zc hy

lemma good_window (c : V 4) : window.Good c where
  sm := sm_size c
  pos := mesh_pos _
  change := ⟨.of_cd cd_cz, zc, sm_zc (cz_mem _), .of_forall zc_cz,
    (isOpen_slab.eventually_mem (cz_mem _)).mono fun _ hy => cz_zc hy⟩

lemma sm_toCyl {c : V 4} (hc : sp c ≠ 0) : Sm toCyl c :=
  (continuous_sp.continuousAt.eventually_ne hc).mono fun _ hy => cd_toCyl hy

/-! ### The face and coefficients -/

def cross (c : V 4) := tx 0 (sp c)

lemma sm_cross (c : V 4) : Sm cross c :=
  .of_cd (contDiff_const.tx contDiff_sp)

variable {r : Rig} {κ : ℝ}

lemma cost_sp {c : Hy (V 4)} (hk : κ < 1) (hc : Ev (c ∈ tube κ)) :
    Cost 1 sp c :=
  ⟨.of_forall (.of_cd contDiff_sp), jets_sp hk hc⟩

lemma cost_toCyl {c : Hy (V 4)} (hk : κ < 1) (hc : Ev (c ∈ tube κ)) :
    Cost 1 (fun y => toCyl y - toCyl c) c :=
  ⟨hc.mono (fun h => (sm_toCyl (tube_sp_ne hk h)).sub .const), jets_toCyl hk hc⟩

namespace Collar

variable (h : Collar r κ)

lemma tube_of {c : V 4} (h : Collar r κ) (hc : c ∈ cyl) : c ∈ tube κ :=
  cyl_subset_tube h.band.pos.le hc

include h

lemma tube_ev {c : V 4} (hc : c ∈ cyl) : ∀ᶠ y in 𝓝 c, y ∈ tube κ :=
  nhds_tube h.band.pos (cyl_subset_tube le_rfl hc)

lemma sm_pace {c : V 4} (hc : c ∈ cyl) : Sm (pace r) c :=
  (h.tube_ev hc).mono fun _ hy => h.band.cd_pace _ hy

lemma simple {c : V 4} (hc : c ∈ cyl) : Simple (depth r) cross c :=
  ⟨(h.tube_ev hc).mono (fun _ hy => h.band.cd_depth _ hy),
    h.band.depth_zero _ hc, sm_cross c, h.band.depth_simple _ hc⟩

lemma face : Face cyl (depth r) cross toCyl where
  simple _ := h.simple
  fixed _ := toCyl_eq
  sm _ hc := sm_toCyl (cyl_sp_ne hc)
  near c hc := by
    filter_upwards [h.tube_ev hc] with y hy
    refine ⟨toCyl_mem (tube_sp_ne h.band.lt_one hy), 1 - (rad (sp y))⁻¹, ?_⟩
    rw [cross, toCyl, ← tx_smul, mul_zero, sub_smul, one_smul, Function.comp_apply, dir,
      ← sub_self (y 0), tx_sub, tx_sp]

variable {c : Hy (V 4)}

lemma toTube (hc : Ev (c ∈ cyl)) : Ev (c ∈ tube κ) := hc.mono h.tube_of

lemma cost_pace (hc : Ev (c ∈ cyl)) : Cost 1 (pace r) c :=
  ⟨hc.mono h.sm_pace, (h.band.pace_jets c hc).1⟩

lemma cost_depth (hc : Ev (c ∈ cyl)) : Cost 1 (depth r) c :=
  ⟨hc.mono (fun hx => (h.simple hx).sm), (h.band.depth_jets c hc).1⟩

lemma lead_cost {w : Hy ℝ} {g : Hy (V 4 → E)}
    (hc : Ev (c ∈ cyl)) (hg : Cost w g c) (n : ℕ) :
    Cost w (lead (depth r) cross n g) c :=
  cost_lead (h.cost_depth hc)
    ((cost_sp h.band.lt_one (h.toTube hc)).then_cd (contDiff_const.tx contDiff_id))
    (h.band.depth_jets c hc).2.2 hg n

end Collar

/-! ### Connecting to samples -/

structure RingPoint (q : ℝ) (d : Hy ℝ) (c : Hy (V 4)) : Prop where
  mem : Ev (c ∈ cyl)
  fits : Fits q (c 0)
  pos : Ev (0 < d)
  scale : d ≐ size c

variable {q : ℝ} {d w : Hy ℝ} {x c : Hy (V 4)} {F : V 4 → V 4}

lemma size_pos (c : Hy (V 4)) : Ev (0 < size c) := .of_forall (mesh_pos _)
lemma size_ne (c : Hy (V 4)) : Ev (size c ≠ 0) := .of_forall (mesh_pos _).ne'

namespace RingPoint

variable (hc : RingPoint q d c)
include hc

lemma nz : Ev (d ≠ 0) := hc.pos.mono fun h => h.ne'

lemma bound : d ≲ 1 := hc.scale.1.trans (mesh_bound (c 0))

lemma early (hd : d ≺ 1) (hq : q = 3.8) : Near atBot (c 0) := by
  rcases time_cases (c 0) with he | he | ⟨_, he⟩
  · exact he
  · exact absurd (hq.symm.trans (hc.fits.2 he)) (by norm_num)
  · exact (hd (hc.scale.trans (mesh_finite he)).2).elim

lemma weight : d ^ q ≐ weight 3.8 0.8 (c 0) :=
  (hc.scale.rpow_pos hc.pos (size_pos c) q).trans hc.fits.weight.symm

lemma ratio : size c / d ≐ 1 := hc.scale.symm.divOne hc.nz

end RingPoint

lemma ring_of (hc : Ev (c ∈ cyl)) (hf : Fits q (c 0)) : RingPoint q (size c) c :=
  ⟨hc, hf, size_pos c, .rfl⟩

lemma cost_size (c : Hy (V 4)) : Cost 1 (fun y => size y / size c) c :=
  ⟨.of_forall ((sm_size _).div Sm.const (mesh_pos _).ne'), jets_mesh_c c⟩

lemma RingPoint.cost_size_ratio (hc : RingPoint q d c) :
    Cost 1 (fun y => size y / d) c :=
  ((cost_size c).mul (.const' hc.ratio.1)).congr
    (.of_forall (.of_forall fun _ => (div_mul_div_cancel₀ (mesh_pos _).ne').symm))

lemma RingPoint.cost_ratio_size (hc : RingPoint q d c) :
    Cost 1 (fun y => d / size y) c := by
  simpa only [inv_div] using hc.cost_size_ratio.inv hc.ratio.2

lemma good_plate (hr : r.Good) (hs : Sample r q d F x) : Ev ((plate d F).Good x) := by
  filter_upwards [hs.pos, hs.local_chart hr] with _ hp hc using plate_good hp (.of_det hc)

def earlyScale (q : ℝ) (d : Hy ℝ) : Prop := d ≺ 1 ∧ q = 3.8

lemma sample_early (hs : Sample r q d F x) (he : earlyScale q d) : F = id := by
  rcases hs.cases with h | h | h
  · exact h.2.1
  · exact absurd (he.2.symm.trans h.2.2.2.1) (by norm_num)
  · exact (he.1 h.1.2).elim

lemma early_sample (r : Rig) (hd : d ≺ 1) (hp : Ev (0 < d)) (hx : ‖x‖ ≐ 1) :
    Sample r 3.8 d id x :=
  ⟨hp, hx, .inl ⟨hd, rfl, rfl⟩⟩

namespace Collar

variable (h : Collar r κ)
include h

lemma path (hc : RingPoint q d c) :
    ∃ (F : V 4 → V 4) (x : Hy (V 4 → V 4)), Sample r q d F (x c) ∧
      Cost 1 x c ∧ Ev (cz =ᶠ[𝓝 c] fun y => F (d • x y)) := by
  obtain ⟨F, x, hs, hj, he⟩ := h.band.sample c (h.toTube hc.mem) q hc.fits d hc.pos hc.scale
  refine ⟨F, x, hs, ⟨?_, hj⟩, he.mono fun he => he.2.symm⟩
  filter_upwards [good_plate h.rig hs, he] with _ hp he
  exact hp.change.sm_of_comp_left he.1.continuousAt ((Sm.of_cd cd_cz).congr he.2)

lemma sample (hc : RingPoint q d c) :
    ∃ (F : V 4 → V 4) (x : Hy (V 4)), Sample r q d F x ∧ Ev (F (d • x) = cz c) :=
  let ⟨_, _, hs, _, he⟩ := h.path hc
  ⟨_, _, hs, he.mono fun he => he.self_of_nhds.symm⟩

lemma cost_cz (hc : RingPoint q d c) (g : Hy (V 4 → E))
    (hg : ∀ (F : V 4 → V 4) (x : Hy (V 4)), Sample r q d F x → Ev (F (d • x) = cz c) →
      Cost w (fun y => g (F (d • y))) x) :
    Cost w (fun y => g (cz y)) c := by
  obtain ⟨F, x, hs, hx, he⟩ := h.path hc
  exact ((hg F (x c) hs (he.mono fun he => he.self_of_nhds.symm)).comp hx).congr
    (he.mono fun he => he.fun_comp _)

lemma window_cost {ι : Type} [Fintype ι] {g : Hy (V 4 → ι → ℝ)} {p : ι → ℕ}
    (hc : RingPoint q d c)
    (hg : ∀ (F : V 4 → V 4) (x : Hy (V 4)), Sample r q d F x → Ev (F (d • x) = cz c) →
      Cost w ((plate d F).read p g) x) :
    Cost w (window.read p g) c := by
  have hc' := h.cost_cz hc (fun y => act p d (g y)) hg
  exact (hc'.act p hc.cost_size_ratio).congr
    (hc.nz.mono fun hd => .of_forall fun _ => (act_ratio _ _ _ hd).symm)

lemma covers {z : Hy (V 4)} (hz : Ev (z ∈ cz '' tube κ)) :
    ∃ (q : ℝ) (d : Hy ℝ) (F : V 4 → V 4) (x : Hy (V 4)), Sample r q d F x ∧ Ev (F (d • x) = z) := by
  obtain ⟨q, hf⟩ := exists_fits (zc z 0)
  obtain ⟨F, x, hs, _, he⟩ := h.band.sample (zc z)
    (hz.mono fun hz => (mem_image_tube.mp hz).2) q hf (size (zc z)) (size_pos _) .rfl
  refine ⟨_, _, _, _, hs, ?_⟩
  filter_upwards [hz, he] with _ hz he using
    he.2.self_of_nhds.trans (cz_zc (mem_image_tube.mp hz).1)

end Collar

def toClock (d : ℝ) (F : V 4 → V 4) (x : V 4) : V 4 :=
  zc (F (d • x))

namespace Collar

variable (h : Collar r κ)
include h

lemma forward (hs : Sample r q d F x) (hz : Ev (F (d • x) ∈ cz '' tube κ)) :
    Ev (toClock d F x ∈ tube κ) ∧ Fits q (toClock d F x 0) ∧ d ≐ size (toClock d F x) ∧
      Cost 1 (fun y => toClock d F y - toClock d F x) x := by
  obtain ⟨ht, hc⟩ := ev_and.mp (hz.mono fun hz => mem_image_tube.mp hz)
  obtain ⟨hf, hd, hj⟩ := h.band.forward hs (toClock d F x) hc (ht.mono fun ht => (cz_zc ht).symm)
  refine ⟨hc, hf, hd, ?_, hj⟩
  filter_upwards [good_plate h.rig hs, ht] with _ hp ht
  exact ((sm_zc ht).comp (f := (plate d F).k) hp.change.sm).sub .const

lemma mesh_ratio (hc : RingPoint q d c) (hs : Sample r q d F x)
    (he : Ev (F (d • x) = cz c)) :
    Cost 1 (fun y => size (toClock d F y) / d) x := by
  have hz : Ev (F (d • x) ∈ cz '' tube κ) := by
    filter_upwards [he, h.toTube hc.mem] with _ he hc using ⟨_, hc, he.symm⟩
  refine (hc.cost_size_ratio.point ?_).comp_center (f := toClock d F) (h.forward hs hz).2.2.2
  filter_upwards [he] with _ he
  rw [toClock, he, zc_cz]

end Collar

/-! ### The cutoff and raw extension -/

def fringe (κ : ℝ) (c : V 4) : ℝ :=
  cut ((rad (sp c) - 1) / κ)

lemma sm_rad {x : V 3} (hx : x ≠ 0) : Sm rad x :=
  (eventually_ne_nhds hx).mono fun _ hy => contDiffAt_rad hy

lemma sm_fringe (κ : ℝ) {c : V 4} (hc : sp c ≠ 0) : Sm (fringe κ) c := by
  unfold fringe
  simp only [div_eq_mul_inv]
  exact ((((sm_rad hc).comp (.of_cd contDiff_sp)).sub .const).mul .const).then_cd cd_cut

lemma cost_fringe (hk : κ < 1) (hc : Ev (c ∈ tube κ)) : Cost 1 (fringe κ) c := by
  obtain ⟨_, _, hn, hx⟩ := tube_shadow hk hc
  have h := (Cost.near (sm_rad hn) hx).comp (cost_sp hk hc)
  unfold fringe
  simp only [div_eq_mul_inv]
  exact ((h.sub (.std _)).mul (.std _)).then_cd cd_cut

lemma fringe_near (κ : ℝ) {c : V 4} (hc : c ∈ cyl) : ∀ᶠ y in 𝓝 c, fringe κ y = 1 := by
  have h : Tendsto (fun y => (rad (sp y) - 1) / κ) (𝓝 c) (𝓝 0) := by
    simpa only [Pi.sub_apply, Function.comp_apply, mem_cyl.mp hc, sub_self, zero_div] using
      (((continuous_rad.comp continuous_sp).sub (continuous_const (y := 1))).div_const κ).tendsto c
  exact h.eventually cut_near

lemma fringe_off (hk : 0 < κ) {c : V 4} (hc : c ∉ tube κ) : fringe κ c = 0 := by
  apply cut_off
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hk]
  exact (one_le_div hk).mpr (lt_of_not_ge hc).le

variable {ι : Type}

open Classical in
def wrap (κ : ℝ) (g : V 4 → ι → ℝ) (z : V 4) : ι → ℝ :=
  if z ∈ slab then fringe κ (zc z) • g (toCyl (zc z)) else 0

section
variable {g : V 4 → ι → ℝ} {z c : V 4}

lemma wrap_in (hz : z ∈ slab) :
    wrap κ g z = fringe κ (zc z) • g (toCyl (zc z)) := by
  rw [wrap, ite_eq_left hz]

lemma wrap_tip : wrap κ g 0 = 0 := by
  rw [wrap, ite_eq_right (fun h => Clock.ne_zero h rfl)]

lemma wrap_off (hk : 0 < κ) (hz : z ∉ cz '' tube κ) : wrap κ g z = 0 := by
  unfold wrap
  split
  · rename_i ht
    rw [fringe_off hk (fun hc => hz (mem_image_tube.mpr ⟨ht, hc⟩)), zero_smul]
  · rfl

lemma wrap_near (hc : c ∈ cyl) :
    ∀ᶠ y in 𝓝 c, wrap κ g (cz y) = g (toCyl y) :=
  (fringe_near κ hc).mono fun _ he => by rw [wrap_in (cz_mem _), zc_cz, he, one_smul]

lemma wrap_cz (hc : c ∈ cyl) : wrap κ g (cz c) = g c := by
  rw [(wrap_near hc).self_of_nhds, toCyl_eq hc]

lemma wrap_zero_germ (hk : 0 < κ) (hn : z ≠ 0) (ht : z 0 < topTime) (hz : z ∉ cz '' tube κ) :
    wrap κ g =ᶠ[𝓝 z] fun _ => 0 :=
  (nhds_not_tube hn ht hz).mono fun _ hy => wrap_off hk hy

lemma Collar.wrap_sm [Fintype ι] (h : Collar r κ) (hg : ∀ c ∈ cyl, Sm g c)
    (hn : z ≠ 0) (ht : z 0 < topTime) : Sm (wrap κ g) z := by
  by_cases hz : z ∈ cz '' tube κ
  · obtain ⟨hz, hc⟩ := mem_image_tube.mp hz
    have he := tube_sp_ne h.band.lt_one hc
    exact (((sm_fringe κ he).smul ((hg _ (toCyl_mem he)).comp (sm_toCyl he))).comp (sm_zc hz)).congr
      ((isOpen_slab.eventually_mem hz).mono fun _ hy => wrap_in hy)
  · exact Sm.const.congr (wrap_zero_germ h.band.pos hn ht hz)

end

namespace Collar

variable (h : Collar r κ) [Fintype ι] {p : ι → ℕ}
include h

/-- The extension from trace coefficients preserves scaled costs, in
particular for rapid coefficients when restricted to early scales. -/
lemma wrap_cost {g : Hy (V 4 → ι → ℝ)} (hs : Sample r q d F x)
    (hg : ∀ c : Hy (V 4), RingPoint q d c → Cost w (fun y => act p d (g y)) c) :
    Cost w ((plate d F).read p (wrap κ g)) x := by
  by_cases hz : Ev (F (d • x) ∈ cz '' tube κ)
  · obtain ⟨hc, hf, hd, hcost⟩ := h.forward hs hz
    have hm : RingPoint q d (toCyl (toClock d F x)) :=
      ⟨hc.mono (fun hc => toCyl_mem (tube_sp_ne h.band.lt_one hc)), hf, hs.pos, hd⟩
    have hcost' := (hg _ hm).comp_center (cost_toCyl h.band.lt_one hc)
    refine (((cost_fringe h.band.lt_one hc).smul hcost').comp_center hcost).congr ?_
    filter_upwards [hz, good_plate h.rig hs] with _ hz hl
    filter_upwards [hl.change.sm.cont.eventually
      (isOpen_slab.eventually_mem (mem_image_tube.mp hz).1)] with y hy
    rw [Lens.read, wrap_in hy, act_smul]
    rfl
  · refine Cost.zero.congr ?_
    filter_upwards [ev_not.mpr hz, hs.ne_zero, hs.mem h.rig, good_plate h.rig hs]
      with _ hz hn hm hl
    rw [← (plate d F).read_zero p]
    exact hl.read_congr p (wrap_zero_germ h.band.pos hn (h.rig.time_lt _ hm) hz)

end Collar

/-! ### Extension in clock units -/

def unpack (p : ι → ℕ) (g : V 4 → ι → ℝ) (c : V 4) :=
  act p (size c)⁻¹ (g c)

/-- For solving indicial transport in local clock units.
`extend κ p g` is the correction coefficient in spacetime units. -/
def extend (κ : ℝ) (p : ι → ℕ) (g : V 4 → ι → ℝ) : V 4 → ι → ℝ :=
  wrap κ (unpack p g)

section
variable (κ) (p : ι → ℕ) {c : V 4} {g : V 4 → ι → ℝ}

lemma extend_window_germ (hc : c ∈ cyl) :
    window.read p (extend κ p g) =ᶠ[𝓝 c] g ∘ toCyl := by
  filter_upwards [wrap_near (κ := κ) (g := unpack p g) hc] with y he
  change act p (size y) (wrap _ _ (cz y)) = _
  rw [he]
  exact act_cancel' p _ (mesh_pos _).ne'

lemma extend_window (hc : c ∈ cyl) :
    window.read p (extend κ p g) c = g c := by
  rw [(extend_window_germ κ p hc).self_of_nhds, Function.comp_apply, toCyl_eq hc]

lemma extend_pd [Fintype ι] (hc : c ∈ cyl) (hg : Sm g c) :
    pd 0 (window.read p (extend κ p g)) c = pd 0 g c := by
  rw [pd, (extend_window_germ κ p hc).fderiv_eq]
  exact pd0_comp_toCyl hc hg.diff

lemma extend_const_germ {d : ℝ} {x : V 4} (v : ι → ℝ)
    (hc : c ∈ cyl) (hl : (plate d F).Good x) (he : F (d • x) = cz c) :
    (plate d F).read p (extend κ p (fun _ => v)) =ᶠ[𝓝 x]
      fun y => act p (size (toClock d F y) / d)⁻¹ v := by
  change (plate d F).k x = cz c at he
  have hz : (plate d F).k x ∈ slab := he.symm ▸ cz_mem _
  have ht : Tendsto (toClock d F) (𝓝 x) (𝓝 c) := by
    rw [← zc_cz c, ← he]
    exact (sm_zc hz).cont.tendsto.comp hl.change.sm.cont
  filter_upwards [ht.eventually (extend_window_germ κ p (g := fun _ => v) hc),
    hl.change.sm.cont.eventually (isOpen_slab.eventually_mem hz)] with y he hy
  rw [(plate d F).read_ratio p window (y := toClock d F y) (cz_zc hy).symm (mesh_pos _).ne',
    he, inv_div]
  rfl

end

namespace Collar
variable [Fintype ι] (h : Collar r κ) (p : ι → ℕ)
include h

lemma extend_sm {g : V 4 → ι → ℝ} {z : V 4} (hg : ∀ c ∈ cyl, Sm g c)
    (hn : z ≠ 0) (ht : z 0 < topTime) : Sm (extend κ p g) z :=
  h.wrap_sm (fun c hc => (hg c hc).act p ((sm_size c).inv (mesh_pos _).ne')) hn ht

lemma extend_cost {g : Hy (V 4 → ι → ℝ)} (hs : Sample r q d F x)
    (hg : ∀ c : Hy (V 4), RingPoint q d c → Cost w g c) :
    Cost w ((plate d F).read p (extend κ p g)) x := by
  apply h.wrap_cost hs
  intro c hc
  refine ((hg c hc).act p hc.cost_ratio_size).congr ?_
  filter_upwards with i
  exact .of_forall fun y => by dsimp only; rw [unpack, ← act_mul, div_eq_mul_inv]

end Collar

/-- Rapid through all derivatives at the early end of the cone. -/
structure Fast (g : V 4 → E) : Prop where
  sm : ∀ c ∈ cyl, Sm g c
  decay (c : Hy (V 4)) : Ev (c ∈ cyl) → Near atBot (c 0) →
    ∀ n : ℕ, Cost (size c ^ n) g c

lemma Collar.extend_flat [Fintype ι] (h : Collar r κ) (p : ι → ℕ)
    {g : V 4 → ι → ℝ} (hg : Fast g) : FlatAt (extend κ p g) 0 := by
  refine flat_of_plate p wrap_tip ?_
  intro d x hd hp hx n _
  refine h.extend_cost p (early_sample r hd hp hx) ?_
  intro c hc
  exact (hg.decay c hc.mem (hc.early hd rfl) n).mono (hc.scale.2.pow n)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.SE
