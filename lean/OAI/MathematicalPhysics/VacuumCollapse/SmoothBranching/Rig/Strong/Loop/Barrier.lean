module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Strong.Feel
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Barriers

We introduce notation for working on a cycle of the strong rig.

We prove the itinerary theorem `Loop.Feels.verdict` (Nf) by a pair
of effective barriers at each transition:

* `upper` measures longitudinal displacement from the tuned
  itinerary to the one being tested (evaluated on arrival, with the
  tuned contact form, divided by the partial multiplier). We also
  include an error allowance: ε² times squared initial position
  distance minus ε² times squared final transverse distance.
* The gap property forces this observable to decrease along
  the chain. With the quadratic allowance we can charge for both
  neighboring legs; see `Tuned.compare`. This already gives full
  rigidity, and approach on halves.
* `lower` swaps the two itineraries and negates. When upper stays
  in a small range, the gap implies we are in the inner patch,
  so the comparison also works in this direction. Thus lower
  would increase except the multipliers no longer perfectly match.
  But the multiplier-ratio error is small compared to the square
  root of the drop, so lower can decrease only slowly (its reciprocal
  changes by at most a constant in such a step). This blocks
  propagation from the positive to the negative key, and enforces
  slow decay on the half-chains from the keys.

This barrier implementation avoids further shadowing arguments to
control crossing or near-fast decay.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Strong

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Code Hb Set Filter Ultra
open scoped Matrix Topology FastInstances FastInstances.Normed

/-- One cycle of interest. -/
structure Loop extends Strings where
  j : Node
  B : ℝ

namespace Loop
open scoped RealArith Ultra.Grow
variable (W : Loop)

abbrev t (i : ℤ) := cy W.j i
abbrev n (i : ℤ) := W.note (W.t i)
abbrev c (i : ℤ) := W.chord (W.t i)
abbrev e (i : ℤ) := W.E (W.t i)
abbrev g (i : ℤ) := W.G (W.t i)
abbrev rcv (i : ℤ) := land (W.e i)
abbrev snd (i : ℤ) := launch (W.e i)

abbrev Fit (i : ℤ) := W.Fits W.B (W.t i)
abbrev Match (i : ℤ) := W.Pair W.j i

/-- Partial multiplier. -/
def m (i : ℤ) := Real.exp (W.fare (.cy W.j) 0 (i % W.s.N))

structure Tuned : Prop extends W.Clean W.B, W.InTune W.j where
  node : W.j ∈ W.s.c.nodes
  legs (i : ℤ) : ∃ a, |a - 1| ≤ W.ε ∧ ∀ q, ‖q‖ ≤ W.B →
    Quiet (W.e i) a (W.ε ^ 100) q

structure Feels (W : Hy Loop) : Prop extends Feel W.toStrings W.j W.B

theorem Feels.tuned {W : Hy Loop} (h : Feels W) : Ev W.Tuned := by
  filter_upwards [h.clean, h.tune, h.node, h.legs] with _ a b c d using ⟨a, b, c, d⟩

theorem join {i : ℤ} {q r} (h : W.Match i q r) :
    Join (W.T (W.t (i+1))) (W.rcv i q) (W.snd (i+1) r) :=
  (W.pair_iff ..).mp h

theorem t_mod (i : ℤ) :
    W.s.shift (i / W.s.N) (W.t (i % W.s.N)) = W.t i := by
  simp only [Score.shift, t, cy, Row.shift]
  rw [mul_comm, Int.emod_add_mul_ediv]

theorem m_pos (i : ℤ) : 0 < W.m i := Real.exp_pos _

namespace Tuned
variable {W} (h : W.Tuned)
include h

theorem N_pos : 0 < W.s.N := h.score.N_pos
theorem leg (i : ℤ) : W.s.Leg (W.t i) := W.s.leg_cy.mpr h.node
theorem post (i : ℤ) : W.s.Post (W.t i) := (h.leg i).start

theorem arrival (i : ℤ) : (W.rcv i (W.c i)).1 = W.n (i+1) := W.right_pos (h.offset i)

theorem paired (i : ℤ) : W.Match i (W.c i) (W.c (i+1)) := by
  simpa only [add_sub_cancel_right] using! h.stitch (i+1)

theorem seam (n : ℤ) : W.c (n * W.s.N) = W.c 0 := by
  conv_lhs => rw [← zero_add (n * W.s.N)]
  exact h.chord_shift n (h.leg 0)

theorem cd_g (i : ℤ) (p : Pos) : ContDiffAt ℝ 6 (W.g i) p := by
  exact cd_delay (h.T (h.post i) p) _

theorem m_next (i : ℤ) :
    W.m (i+1) = W.m i * (W.bend (W.t i) * W.stretch (W.t i)) := by
  have hh := h.fee_shift (i / W.s.N) (h.leg (i % W.s.N))
  rw [W.t_mod] at hh
  unfold m
  rw [← h.exp_fee (h.leg i), ← Real.exp_add, hh]
  have h₀ := Int.emod_nonneg i h.N_pos.ne'
  rw [← W.fare_succ (.cy W.j) h₀, ← Int.emod_add_emod i W.s.N]
  have h₁ := Int.emod_lt_of_pos i h.N_pos
  rcases (show i % W.s.N + 1 ≤ W.s.N from by omega).eq_or_lt with e | e
  · rw [e, Int.emod_self, W.fare_self]
    exact congrArg _ h.total.symm
  · rw [Int.emod_eq_of_lt (by omega) e]

end Tuned

/-! ## Barrier conditions -/

/-- The leg has both neighbors (or is a boundary condition at
a specified height). -/
structure Guard (i : ℤ) (q : Ends) : Prop where
  fit : W.Fit i q
  before : W.Lip .stable (W.t i) q ∨
    ∃ j r, W.Fit j r ∧ W.Match j r q ∧ j + 1 = i
  after : W.Lip .unstable (W.t i) q ∨
    ∃ r, W.Fit (i+1) r ∧ W.Match i q r

def D (i : ℤ) (q : Ends) := ‖q - W.c i‖

/-- Lower barrier advances forward if positive and backward if negative. -/
def Advances (v w : ℝ) := v ≤ w ∨ v - w ≤ v * w

structure Bars (u l : ℤ → Ends → ℝ) : Prop where
  upper {i q} : W.Guard i q → |u i q| ≤ W.D i q / W.ε
  lower {i q} : W.Guard i q → |l i q| ≤ W.D i q / W.ε
  lip {s i q} : W.Guard i q → W.Lip s (W.t i) q →
    |u i q| ≤ 2 * W.height ∧ 0 < signed s (l i q)
  next {i q r} : W.Guard i q → W.Guard (i+1) r → W.Match i q r →
    W.ε ^ 4 * ((W.D i q)^2 + (W.D (i+1) r)^2) ≤ u i q - u (i+1) r ∧
    (u i q - u (i+1) r ≤ 4 * W.height → Advances (l i q) (l (i+1) r))

theorem Advances.rev {v w : ℝ} (h : Advances v w) : Advances (-w) (-v) := by
  rcases h with h|h
  · left; simpa
  · right; linarith

theorem Advances.forward {v w : ℝ} (h : Advances v w) (hv : 0 < v) :
    0 < w ∧ 1 / w ≤ 1 / v + 1 := by
  have hw : 0 < w := by
    rcases h with h|h
    · exact hv.trans_le h
    · by_contra! h'; linarith [mul_nonpos_of_nonneg_of_nonpos hv.le h']
  refine ⟨hw, ?_⟩
  field_simp
  rcases h with h|h <;> linarith [mul_pos hv hw]

/-! ## Deterministic barrier logic -/

structure Run (d u l : ℤ → ℝ) (I : Set ℤ) : Prop where
  tuned : W.Tuned
  ord : I.OrdConnected
  bound {i} : i ∈ I →
    d i ≤ 2 * W.B ∧ |u i| ≤ d i / W.ε ∧ |l i| ≤ d i / W.ε
  next {i} : i ∈ I → i + 1 ∈ I →
    W.ε ^ 4 * (d i^2 + d (i+1)^2) ≤ u i - u (i+1) ∧
    (u i - u (i+1) ≤ 4 * W.height → Advances (l i) (l (i+1)))

namespace Run
variable {W} {d u l : ℤ → ℝ} {I : Set ℤ} (h : W.Run d u l I)
include h

theorem flip {J : Set ℤ} (hJ : J.OrdConnected) (hJI : ∀ i ∈ J, -i ∈ I) :
    W.Run (fun i => d (-i)) (fun i => -u (-i)) (fun i => -l (-i)) J where
  tuned := h.tuned
  ord := hJ
  bound hi := by simpa only [abs_neg] using h.bound (hJI _ hi)
  next {i} hi hj := by
    have hr : -(i+1) + 1 = -i := by omega
    have h' := h.next (hJI _ hj) (by rw [hr]; exact hJI _ hi)
    rw [hr] at h'
    rw [neg_sub_neg, add_comm]
    exact ⟨h'.1, fun hd => (h'.2 hd).rev⟩

theorem anti : AntitoneOn u I :=
  antitoneOn_of_succ_le h.ord fun _ _ hi hj =>
    sub_nonneg.mp ((h.next hi hj).1.trans' (by positivity))

theorem propagate {i j : ℤ} (hi : i ∈ I) (hj : j ∈ I) (hij : i ≤ j)
    (hu : u i - u j ≤ 4 * W.height) (hl : 0 < l i) :
    0 < l j ∧ 1 / l j ≤ 1 / l i + (j : ℝ) - (i : ℝ) := by
  induction j, hij using Int.leInduction with
  | base => exact ⟨hl, by linarith⟩
  | succ n hn ih =>
    have hn' := h.ord.out hi hj (show n ∈ Icc i (n+1) from ⟨hn, by omega⟩)
    have hu' := h.anti hn' hj (by omega)
    have ih' := ih hn' ((sub_le_sub_left hu' _).trans hu)
    have ha := ((h.next hn' hj).2
      ((sub_le_sub_right (h.anti hi hn' hn) _).trans hu)).forward ih'.1
    refine ⟨ha.1, ha.2.trans ?_⟩
    push_cast
    rarith [ih'.2]

theorem tends (hI : I ∈ atTop) : Tendsto d atTop (𝓝 0) ∧ Tendsto u atTop (𝓝 0) := by
  have hε := h.tuned.ε_pos
  obtain ⟨a, ha⟩ := mem_atTop_sets.mp hI
  let v (i : ℤ) := u (max a i)
  have ham (i : ℤ) := ha _ (le_max_left a i)
  have ha' : Antitone v := fun i j hij =>
    h.anti (ham i) (ham j) (max_le_max_left _ hij)
  have hb : BddBelow (range v) := by
    refine ⟨-(2 * W.B / W.ε), ?_⟩
    rintro _ ⟨i, rfl⟩
    have hh := h.bound (ham i)
    exact (abs_le.mp (hh.2.1.trans (by gcongr; exact hh.1))).1
  have hu : Tendsto u atTop (𝓝 (⨅ i, v i)) := by
    refine (tendsto_atTop_ciInf ha' hb).congr' ?_
    filter_upwards [eventually_ge_atTop a] with i hi using congrArg u (max_eq_right hi)
  have hd : Tendsto (fun i => d i ^ 2) atTop (𝓝 0) := by
    have hm : Tendsto (fun i => (u i - u (i+1)) / W.ε^4) atTop (𝓝 0) := by
      simpa only [sub_self, zero_div] using!
        (hu.sub (hu.comp (tendsto_atTop_add_const_right _ _ tendsto_id))).div_const (W.ε^4)
    apply squeeze_zero' (.of_forall fun _ => sq_nonneg _) _ hm
    filter_upwards [eventually_ge_atTop a] with i hi
    apply (le_div_iff₀' (by positivity)).mpr
    apply (h.next (ha _ hi) (ha _ (by omega))).1.trans'
    gcongr
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hd' : Tendsto d atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa [Real.sqrt_sq_eq_abs] using hd.sqrt
  refine ⟨hd', tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  have hh := hd'.div_const W.ε
  rw [zero_div] at hh
  exact squeeze_zero' (.of_forall fun _ => abs_nonneg _)
    (mem_of_superset hI fun _ hi => (h.bound hi).2.1) hh

theorem nonneg (hI : I ∈ atTop) {i} (hi : i ∈ I) : 0 ≤ u i := by
  apply le_of_tendsto (h.tends hI).2
  filter_upwards [hI, eventually_ge_atTop i] with j hj hij using h.anti hi hj hij

theorem slow (hI : I ∈ atTop) {i} (hi : i ∈ I) (hu : u i ≤ 2 * W.height) (hl : 0 < l i) :
    ¬Tendsto (fun n : ℤ => (n : ℝ) * d (n * W.s.N)) atTop (𝓝 0) := by
  intro hf
  have ht := tendsto_id.atTop_mul_const' h.tuned.N_pos
  have hd := (h.tends hI).1.comp ht
  have hzero := (hd.const_mul (1 / l i - (i : ℝ))).add (hf.const_mul (W.s.N : ℝ))
  rw [mul_zero, mul_zero, add_zero] at hzero
  have hε := h.tuned.ε_pos
  apply hε.not_ge
  apply ge_of_tendsto hzero
  filter_upwards [ht.eventually hI, ht.eventually (eventually_ge_atTop i)] with n hj hij
  let j := n * W.s.N
  obtain ⟨hp, hb⟩ := h.propagate hi hj hij
    (by rarith [hu, h.tuned.height_pos, h.nonneg hI hj]) hl
  have hdj : l j * W.ε ≤ d j :=
    (le_div_iff₀ hε).mp ((le_abs_self _).trans (h.bound hj).2.2)
  have hdj' : 0 ≤ d j := (mul_pos hp hε).le.trans hdj
  change 0 < l j at hp
  calc
    _ = (1 / l j) * (l j * W.ε) := by field_simp
    _ ≤ (1 / l j) * d j := by gcongr
    _ ≤ (1 / l i + (j : ℝ) - (i : ℝ)) * d j := by gcongr; exact hb
    _ = _ := by dsimp [j]; push_cast; rarith

end Run

namespace Bars
variable {W} {u l : ℤ → Ends → ℝ} (h : W.Bars u l) (t : W.Tuned)

variable {I : Set ℤ} {q : ℤ → Ends} (c : W.Chain W.B W.j I q)
include c

theorem guard_leg {i} (hi : i ∈ I)
    (hp : i - 1 ∈ I ∨ W.Lip .stable (W.t i) (q i))
    (hn : i + 1 ∈ I ∨ W.Lip .unstable (W.t i) (q i)) :
    W.Guard i (q i) := by
  refine ⟨c.fits hi, ?_, ?_⟩
  · rcases hp with hp|hp
    · refine Or.inr ⟨_, _, c.fits hp, ?_, by omega⟩
      simpa only [sub_add_cancel] using! c.pair hp (by simpa)
    · exact .inl hp
  · rcases hn with hn|hn
    · exact .inr ⟨_, c.fits hn, c.pair hi hn⟩
    · exact .inl hn

include h t

theorem run {J : Set ℤ} (hJ : J.OrdConnected) (hJI : J ⊆ I)
    (hg : ∀ i ∈ J, W.Guard i (q i)) :
    W.Run (fun i => W.D i (q i)) (fun i => u i (q i)) (fun i => l i (q i)) J where
  tuned := t
  ord := hJ
  bound {i} hi := by
    refine ⟨(norm_sub_le ..).trans ?_, h.upper (hg _ hi), h.lower (hg _ hi)⟩
    rw [two_mul]
    exact add_le_add (c.fits (hJI hi)).1 (t.chord_bound (t.leg i))
  next hi hj := h.next (hg _ hi) (hg _ hj) (c.pair (hJI hi) (hJI hj))

omit c

theorem full (s : W.Chain W.B W.j univ q) (i : ℤ) :
    q i = W.c i := by
  have r := h.run t s ordConnected_univ Subset.rfl fun _ hi =>
    guard_leg s hi (.inl trivial) (.inl trivial)
  have hp := r.nonneg univ_mem (mem_univ (i+1))
  have hn := (r.flip ordConnected_univ (fun _ _ => trivial)).nonneg univ_mem (mem_univ (-i))
  rw [neg_neg] at hn
  have hd := (r.next (mem_univ i) trivial).1
  by_contra hf
  have hdi : 0 < W.D i (q i) := norm_pos_iff.mpr (sub_ne_zero.mpr hf)
  have hε := t.ε_pos
  exact (hd.trans (sub_nonpos.mpr ((neg_nonneg.mp hn).trans hp))).not_gt (by positivity)

omit h in
theorem D_seam (n : ℤ) (q : Ends) :
    W.D (n*W.s.N) q = dist q (W.c 0) := by rw [D, t.seam, dist_eq_norm]

theorem verdict : W.Verdict W.B W.j where
  full s := h.full t s
  future {a q} s := by
    constructor
    · have r := h.run t s (J := Ici (a + 1)) ordConnected_Ici
        (Ici_subset_Ici.mpr (by omega)) fun i hi => by
          have := mem_Ici.mp hi
          apply guard_leg s <;> [skip; left; left] <;> exact mem_Ici.mpr (by omega)
      apply tendsto_iff_dist_tendsto_zero.mpr
      have h0 := (r.tends (mem_atTop _)).1.comp (tendsto_id.atTop_mul_const' t.N_pos)
      simpa only [Function.comp_def, D_seam t] using! h0
    · intro hl hf
      have hg (i : ℤ) (hi : i ∈ Ici a) : W.Guard i (q i) := by
        have := mem_Ici.mp hi
        apply guard_leg s hi _ (.inl (mem_Ici.mpr (by omega)))
        rcases this.eq_or_lt with rfl|hi
        · exact .inr hl
        · exact .inl (mem_Ici.mpr (by omega))
      have r := h.run t s ordConnected_Ici Subset.rfl hg
      have hb := h.lip (hg a self_mem_Ici) hl
      apply r.slow (mem_atTop _) self_mem_Ici ((le_abs_self _).trans hb.1) hb.2
      simpa only [D_seam t] using! hf
  past {a q} s := by
    constructor
    · have r := h.run t s (J := Iic (a - 1)) ordConnected_Iic
        (Iic_subset_Iic.mpr (by omega)) fun i hi => by
          have := mem_Iic.mp hi
          apply guard_leg s <;> [skip; left; left] <;> exact mem_Iic.mpr (by omega)
      have rn := r.flip (J := Ici (1-a)) ordConnected_Ici (by simp; omega)
      apply tendsto_iff_dist_tendsto_zero.mpr
      have h0 := (rn.tends (mem_atTop _)).1.comp
        (tendsto_neg_atBot_atTop.atTop_mul_const' t.N_pos)
      simpa only [Function.comp_def, neg_mul, neg_neg, D_seam t] using! h0
    · intro hl hf
      have hg (i : ℤ) (hi : i ∈ Iic a) : W.Guard i (q i) := by
        have := mem_Iic.mp hi
        apply guard_leg s hi (.inl (mem_Iic.mpr (by omega)))
        rcases this.eq_or_lt with rfl|hi
        · exact .inr hl
        · exact .inl (mem_Iic.mpr (by omega))
      have rn := (h.run t s ordConnected_Iic Subset.rfl hg).flip
        (J := Ici (-a)) ordConnected_Ici (by simp; omega)
      have hb := h.lip (hg a self_mem_Iic) hl
      apply rn.slow (mem_atTop _) self_mem_Ici
        (by rw [neg_neg]; exact (neg_le_abs _).trans hb.1) (by rw [neg_neg]; exact hb.2)
      simp only [← neg_mul, D_seam t]
      simpa only [Function.comp_def, Int.cast_neg, neg_mul, neg_neg, neg_zero] using!
        (hf.comp tendsto_neg_atTop_atBot).neg
  block {a b q} hab s ha hb := by
    have hg (i : ℤ) (hi : i ∈ Icc a b) : W.Guard i (q i) := by
      apply guard_leg s hi
      · rcases hi.1.eq_or_lt with rfl|hi'
        · exact .inr ha
        · exact .inl (mem_Icc.mpr (by have := hi.2; omega))
      · rcases hi.2.eq_or_lt with rfl|hi'
        · exact .inr hb
        · exact .inl (mem_Icc.mpr (by have := hi.1; omega))
    have h₁ := h.lip (hg a (left_mem_Icc.mpr hab)) ha
    have h₂ := h.lip (hg b (right_mem_Icc.mpr hab)) hb
    have hp := ((h.run t s ordConnected_Icc Subset.rfl hg).propagate
      (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab (by
        rarith [(abs_le.mp h₁.1).2, (abs_le.mp h₂.1).1]) h₁.2).1
    exact hp.not_gt (neg_pos.mp h₂.2)

end Bars

/-! ## Local comparisons -/

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Loss relative to tangent. -/
def loss (f : E → ℝ) (x y : E) : ℝ :=
  f x + fderiv ℝ f x (y-x) - f y

theorem loss_taylor {f : E → ℝ} {s : Set E} {x y}
    (hs : Convex ℝ s) (hx : x ∈ s) (hy : y ∈ s)
    (hf : ∀ z ∈ s, ContDiffAt ℝ 2 f z) :
    ∃ z ∈ s, loss f x y = -fderiv ℝ (fderiv ℝ f) z (y-x) (y-x) / 2 := by
  let z (t : ℝ) := x + t • (y-x)
  have hz : ∀ t ∈ Icc (0:ℝ) 1, z t ∈ s :=
    fun _ ht => hs.add_smul_sub_mem hx hy ht
  let F t := loss f (z t) y
  let H t := fderiv ℝ (fderiv ℝ f) (z t) (y-x) (y-x)
  have hd (t) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt F ((1-t)*H t) t := by
    have dz : HasDerivAt z (y-x) t := by
      simpa only [one_smul] using! (((hasDerivAt_id' t).smul_const (y-x)).const_add x)
    have d₁ := ((hf _ (hz _ ht)).differentiableAt
      (by decide)).hasFDerivAt.comp_hasDerivAt t dz
    have d₂ := (((hf _ (hz _ ht)).fderiv_right (m := 1) (by decide)).differentiableAt
      (by decide)).hasFDerivAt.comp_hasDerivAt t dz
    apply ((d₁.add (d₂.clm_apply (dz.const_sub y))).sub_const (f y)).congr_deriv
    simp only [Function.comp_apply, map_neg]
    rw [show y - z t = (1-t) • (y-x) from by
      rw [sub_smul, one_smul]; dsimp [z]; abel, map_smul]
    simp only [smul_eq_mul, H]; rarith
  obtain ⟨t, ht, he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope F (fun t => (1-t)*H t)
    zero_lt_one (fun t ht => (hd _ ht).continuousAt.continuousWithinAt)
    (fun t ht => hd _ (Ioo_subset_Icc_self ht))
    (fun t => t * (2-t)) (fun t => 1 * (2-t) + t * (-1))
    (by fun_prop) (fun t _ => (hasDerivAt_id' t).mul ((hasDerivAt_id' t).const_sub 2))
  refine ⟨_, hz t (Ioo_subset_Icc_self ht), ?_⟩
  rw [show F 0 = loss f x y by simp [F,z],
    show F 1 = 0 by simp [F,z,loss]] at he
  change _ = -H t / 2
  apply mul_right_injective₀ (sub_pos.mpr ht.2).ne'
  rarith [he]

end

/-- Longitudinal arrival displacement, using the contact form
at `q`, divided by partial multiplier. -/
def v (i : ℤ) (q r : Ends) :=
  pair (W.rcv i q) (W.rcv i r - W.rcv i q) / W.m (i+1)

def bar (i : ℤ) (q r : Ends) :=
  W.v i q r + W.ε^2 * (‖(r-q).1‖^2 - ‖(r-q).2‖^2)

def upper (i : ℤ) (q : Ends) := W.bar i (W.c i) q

def lower (i : ℤ) (q : Ends) := -W.bar i q (W.c i)

/-- Arrival position. -/
def p (i : ℤ) (q : Ends) := (W.rcv i q).1

def factor (i : ℤ) (r : Ends) :=
  lu (W.e (i+1)) r / W.m (i+1+1)

def ratio (i : ℤ) (q r : Ends) :=
  W.factor i r * dw (W.T (W.t (i+1))) (W.p i q) * W.m (i+1)

theorem Tuned.jump_loss {W : Loop} (h : W.Tuned) (i : ℤ) (x y : Pos) :
    loss (W.T (W.t i)) x y = W.ε * loss (W.g i) x y := by
  have hd := (h.T (h.post i) x).differentiableAt (by decide)
  have he := h.ε_pos.ne'
  rw [loss, loss, g, Strings.G, d_delay hd, delay, delay]
  simp only [Prod.fst_sub]
  field_simp
  rarith

private theorem join_loss {T : Pos → ℝ} {a b a' b' : Phase}
    (h : Join T a b) (h' : Join T a' b') :
    dw T a.1 * pair a (a'-a) - pair b (b'-b) = loss T a.1 a'.1 := by
  rw [pair, pair, Prod.fst_sub, Prod.fst_sub b' b,
    ← (mismatch_zero_iff T).mp h.match_angle (a'.1-a.1),
    ← h.pos, ← h'.pos]
  simp only [step, loss, Prod.fst_sub, Prod.snd_sub]
  rarith

private theorem leg_loss {E : Ends → ℝ} {q : Ends} (hne : lu E q ≠ 0) (r) :
    lu E q * pair (launch E q) (launch E r - launch E q) -
      pair (land E q) (land E r - land E q) = loss E q r := by
  change _ * pair _ (r-q) - _ = _
  rw [← leg_formula hne, pair]
  simp only [Prod.fst_sub, Prod.snd_sub, land_fst, loss]
  rarith

namespace Tuned
variable {W} (h : W.Tuned)
include h

theorem v_drop {i : ℤ} {q r q' r' : Ends} (hn : ‖r‖ ≤ W.B)
    (hj : W.Match i q r) (hj' : W.Match i q' r') :
    W.ratio i q r * W.v i q q' - W.v (i+1) r r' =
      W.factor i r * W.ε * loss (W.g (i+1)) (W.p i q) (W.p i q') +
      loss (W.e (i+1)) r r' / W.m (i+1+1) := by
  have h₁ := join_loss (W.join hj) (W.join hj')
  have h₂ := leg_loss (h.lu_pos (h.leg (i+1)) hn).ne' r'
  rw [h.jump_loss] at h₁
  unfold ratio factor v p
  rw [mul_assoc, mul_div_cancel₀ _ (W.m_pos _).ne']
  rarith [h₁ * (lu (W.e (i+1)) r / W.m (i+1+1)), h₂ * (W.m (i+1+1))⁻¹]

theorem ratio_ref (i : ℤ) : W.ratio i (W.c i) (W.c (i+1)) = 1 := by
  unfold ratio factor p
  rw [h.arrival]
  have := W.m_pos (i+1+1)
  field_simp
  rw [h.m_next (i+1)]
  unfold Strings.stretch Strings.bend
  rarith

theorem quiet (i : ℤ) {q} (hq : ‖q‖ ≤ W.B) :
    ∃ a, |a - 1| ≤ W.ε ∧ Quiet (W.e i) a (W.ε ^ 100) q := by
  obtain ⟨a, ha, he⟩ := h.legs i
  exact ⟨a, ha, he q hq⟩

theorem still {i : ℤ} {q r} (hj : W.Match i q r)
    (hq : W.Fit i q) (hr : W.Fit (i+1) r) :
    ‖W.p i q‖ ≤ W.B ∧ W.Still (W.t (i+1)) (W.p i q) := by
  obtain ⟨_,_,h₁⟩ := h.quiet i hq.1
  obtain ⟨_,_,h₂⟩ := h.quiet (i+1) hr.1
  exact ⟨max_le hq.2 ((norm_snd_le q).trans hq.1),
    _, _, h₁.land_small, h₂.launch_small, (W.join hj).match_angle⟩

theorem fit_ref (i : ℤ) : W.Fit i (W.c i) := by
  refine ⟨h.chord_bound (h.leg _), ?_⟩
  rw [sub_eq_zero.mp (h.offset i)]
  exact (norm_fst_le _).trans (h.note_le _)

end Tuned

open Classical in
def a (i : ℤ) : ℝ :=
  if h : W.Tuned then (h.legs i).choose else 0

/-- Departure from the affine leg. -/
def error (i : ℤ) (q : Ends) :=
  W.e i q - W.e i 0 - W.a i * q.1.1

namespace Tuned
variable {W} (h : W.Tuned)
include h

theorem gain (i : ℤ) : |W.a i - 1| ≤ W.ε := by
  rw [a, dite_eq_left h]
  exact (h.legs i).choose_spec.1

theorem leg_est (i : ℤ) {q} (hq : ‖q‖ ≤ W.B) :
    Quiet (W.e i) (W.a i) (W.ε ^ 100) q := by
  rw [a, dite_eq_left h]
  exact (h.legs i).choose_spec.2 q hq

theorem cd_error (i : ℤ) {q} (hq : ‖q‖ ≤ W.B) :
    ContDiffAt ℝ 6 (W.error i) q :=
  ((h.leg_est i hq).cd.sub contDiffAt_const).sub
    (contDiffAt_const.mul contDiffAt_fst.fst)

omit h in
private theorem conv : Convex ℝ {q : Ends | ‖q‖ ≤ W.B} := by
  simpa [Metric.closedBall] using convex_closedBall (0 : Ends) W.B

theorem inc (i : ℤ) {q r} (hq : ‖q‖ ≤ W.B) (hr : ‖r‖ ≤ W.B) :
    |W.e i r - W.e i q - W.a i * (r-q).1.1| ≤ W.ε^100 * ‖r-q‖ := by
  rw [show W.e i r - W.e i q - W.a i * (r-q).1.1 = W.error i r - W.error i q from by
    simp only [error, Prod.fst_sub]; rarith]
  exact conv.norm_image_sub_le_of_norm_fderiv_le
    (fun _ hz => (h.cd_error i hz).differentiableAt (by decide))
    (fun _ hz => (norm_le_jnorm 5 ..).trans
      (jnorm_fderiv_le.trans (h.leg_est i hz).jet))
    hq hr

theorem leg_loss (i : ℤ) {q r} (hq : ‖q‖ ≤ W.B) (hr : ‖r‖ ≤ W.B) :
    |loss (W.e i) q r| ≤ W.ε^100 * ‖r-q‖^2 := by
  have hd := DFunLike.congr_fun
    ((((h.leg_est i hq).cd.differentiableAt (by decide)).hasFDerivAt.sub_const (W.e i 0)).sub
      ((hasFDerivAt_id (𝕜 := ℝ) q).fst.fst.const_smul (W.a i))).fderiv (r-q)
  change fderiv ℝ (W.error i) q _ = fderiv ℝ (W.e i) q _ - W.a i * (r-q).1.1 at hd
  rw [show loss (W.e i) q r = loss (W.error i) q r from by
    unfold loss; rw [hd]; simp only [error, Prod.fst_sub]; rarith]
  obtain ⟨z,hz,he⟩ := loss_taylor conv hq hr (fun _ hz => (h.cd_error i hz).of_le (by decide))
  have h₂ : ‖fderiv ℝ (fderiv ℝ (W.error i)) z‖ ≤ W.ε^100 :=
    (norm_le_jnorm 4 ..).trans
      (jnorm_fderiv_le.trans (jnorm_fderiv_le.trans (h.leg_est i hz).jet))
  rw [he, abs_div, abs_neg]
  apply (div_le_self (abs_nonneg _) (by norm_num)).trans
  rw [← Real.norm_eq_abs]
  apply (ContinuousLinearMap.le_opNorm₂ ..).trans
  rw [pow_two ‖_‖, ← mul_assoc]
  gcongr

theorem lu_inc (i : ℤ) {q r} (hq : ‖q‖ ≤ W.B) (hr : ‖r‖ ≤ W.B) :
    |lu (W.e i) r - lu (W.e i) q| ≤ W.ε^100 * ‖r-q‖ := by
  let f (q : Ends) := lu (W.e i) q - W.a i
  rw [show lu (W.e i) r - lu (W.e i) q = f r - f q by dsimp [f]; rarith]
  refine conv.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := f) ?_ ?_ hq hr
  · exact fun _ hz => ((((h.leg_est i hz).cd.fderiv_right (m := 1)
      (by decide)).clm_apply contDiffAt_const).sub contDiffAt_const).differentiableAt
        (by decide)
  · exact fun _ hz => (norm_le_jnorm 4 ..).trans
      (jnorm_fderiv_le.trans (h.leg_est i hz).lu_jet)

omit h in
private theorem pair_bound (x : Ends) : ‖x‖^2 ≤ ‖x.1‖^2 + ‖x.2‖^2 := by
  rw [Prod.norm_def]
  rcases max_choice ‖x.1‖ ‖x.2‖ with e | e
  · rw [e]; exact le_add_of_nonneg_right (sq_nonneg _)
  · rw [e]; exact le_add_of_nonneg_left (sq_nonneg _)

omit h in
private theorem tax (x y : Ends) (R : ℝ) (hR : R ∈ Icc (1/2) 2) :
    (‖x‖^2 + ‖y‖^2)/2 - 3*(‖x.2‖^2 + ‖y.1‖^2) ≤
      R*(‖x.1‖^2-‖x.2‖^2) - (‖y.1‖^2-‖y.2‖^2) := by
  rarith [pair_bound x, pair_bound y,
    mul_le_mul_of_nonneg_right hR.1 (sq_nonneg ‖x.1‖),
    mul_le_mul_of_nonneg_right hR.2 (sq_nonneg ‖x.2‖),
    sq_nonneg ‖x.2‖, sq_nonneg ‖y.1‖, sq_nonneg ‖y.2‖]

private theorem leg_loss' (i : ℤ) {r r'} (hn : ‖r‖ ≤ W.B) (hn' : ‖r'‖ ≤ W.B)
    (he : W.ε ≤ 1/8) (hm : 1/2 ≤ W.m (i+1)) :
    -(W.ε^2/4 * ‖r'-r‖^2) ≤ loss (W.e i) r r' / W.m (i+1) := by
  have hε := h.ε_pos
  rw [neg_le, ← neg_div]
  calc
    _ ≤ (W.ε^100 * ‖r'-r‖^2)/(1/2) :=
      div_le_div₀ (by positivity) ((neg_le_abs _).trans (h.leg_loss i hn hn')) (by norm_num) hm
    _ ≤ _ := by
      rw [mul_div_right_comm]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have he' : W.ε^100 ≤ W.ε^(3:ℕ) := pow_le_pow_of_le_one hε.le (by linarith) (by decide)
      rarith [he', mul_le_mul_of_nonneg_right he (sq_nonneg W.ε)]

/-- Two-sided barrier comparison. It costs a little less than a quarter
of the normalized corner loss plus a negligible leg error to include
strict control of both leg distances in the drop estimate. -/
theorem compare {i : ℤ} {q r q' r' : Ends} (hn : ‖r‖ ≤ W.B) (hn' : ‖r'‖ ≤ W.B)
    (hj : W.Match i q r) (hj' : W.Match i q' r')
    (he : W.ε ≤ 1/8) (hm : 1/2 ≤ W.m (i+1+1)) (hf : 3/4 ≤ W.factor i r)
    (hR : W.ratio i q r ∈ Icc (1/2) 2)
    (hg : 20 * W.ε * (‖(q'-q).2‖^2 + ‖(r'-r).1‖^2) ≤
      loss (W.g (i+1)) (W.p i q) (W.p i q')) :
    W.ε * loss (W.g (i+1)) (W.p i q) (W.p i q')/2 +
      W.ε^2/4 * (‖q'-q‖^2 + ‖r'-r‖^2) ≤
      W.ratio i q r * W.bar i q q' - W.bar (i+1) r r' := by
  have hε := h.ε_pos
  have hp := hg.trans' (by positivity : (0 : ℝ) ≤ _)
  have ht := tax (q'-q) (r'-r) _ hR
  have hl := h.leg_loss' _ hn hn' he hm
  unfold bar
  rarith [sq_nonneg W.ε * ht, h.v_drop hn hj hj', hl,
    hε * hp * hf, hε * hg, hε * hp, sq_nonneg W.ε * sq_nonneg ‖q'-q‖]

end Tuned

/-! ## Asymptotic estimates -/

def Oneish (x : Hy ℝ) := Near (𝓝 1) x

namespace Oneish
variable {x y : Hy ℝ}

theorem tendsto (h : Oneish x) : Tendsto (@x) uf (𝓝 1) := h
theorem tiny (h : Oneish x) : x - 1 ≺ 1 := by
  apply near_zero_iff.mp
  have := h.tendsto.sub_const 1
  rw [sub_self] at this
  exact this

theorem of_tiny (h : x - 1 ≺ 1) : Oneish x := by
  have := (near_zero_iff.mpr h).tendsto.add_const 1
  simp only [sub_add_cancel, zero_add] at this
  exact this

theorem mul (h : Oneish x) (h' : Oneish y) : Oneish (x * y) := by
  simpa using! h.tendsto.mul h'.tendsto

theorem div (h : Oneish x) (h' : Oneish y) : Oneish (x / y) := by
  simpa using! h.tendsto.div h'.tendsto (by norm_num)

theorem high (h : Oneish x) {a : ℝ} (ha : a < 1) : Ev (a ≤ x) :=
  h.tendsto.eventually (le_mem_nhds ha)

theorem mem (h : Oneish x) {a b : ℝ} (ha : a < 1) (hb : 1 < b) :
    Ev (x ∈ Icc a b) :=
  h.tendsto.eventually (Icc_mem_nhds ha hb)

theorem same (h : Oneish x) : x ≐ 1 := by ugrow [h.tiny]

end Oneish

namespace Feels
variable {W : Hy Loop} (h : Feels W)
include h

theorem pos : Ev (0 < W.ε) := h.tuned.mono fun t => t.ε_pos
theorem height_pos : Ev (0 < W.height) := h.tuned.mono fun t => t.height_pos
theorem small_le {a : ℝ} (ha : 0 < a) : Ev (W.ε ≤ a) := by ugrow [ha, h.small]

private theorem seed_size (f : Seed → ℝ)
    (hf : Ev (0 < f W.k)) : f W.k ≐ 1 := by
  obtain ⟨_,h₁⟩ := std_zero_iff.mp (h.seed.map f)
  ugrow [h₁, hf]

theorem h_same : W.k.h ≐ 1 := h.seed_size Seed.h (h.tuned.mono fun t => t.seed.h_pos)
theorem R_same : W.k.R ≐ 1 := h.seed_size Seed.R (h.tuned.mono fun t => t.R_pos)
theorem height : W.height ≐ W.ε := by unfold Strings.height; ugrow [h.h_same]
theorem span : W.span ≐ W.ε := by unfold Strings.span; ugrow [h.height]

theorem within {b : Hy ℝ} (hb : b ≲ 1) : Ev (b ≤ W.B) := by
  have hp : Ev (0 < W.B) := h.tuned.mono fun t => t.R_pos.trans_le t.R_le
  ugrow [hb, hp, h.large]

theorem m_close (i : Hy ℤ) : Oneish (W.m i) := by
  have hf := h.fare (i % W.s.N) (h.tuned.mono fun t =>
    ⟨Int.emod_nonneg _ t.N_pos.ne', (Int.emod_lt_of_pos _ t.N_pos).le⟩)
  simpa only [Real.exp_zero] using!
    (Real.continuous_exp.tendsto 0).comp (near_zero_iff.mpr hf).tendsto

theorem note (i : Hy ℤ) : ‖W.n i‖ ≲ 1 := by
  have hb : Ev (‖W.n i‖ < W.k.R / 2) := h.tuned.mono fun t => t.note_bound _
  ugrow [hb, h.R_same]

theorem gain_bound (i : Hy ℤ) : W.a i - 1 ≲ W.ε := by
  ugrow [show Ev (|W.a i - 1| ≤ W.ε) from h.tuned.mono fun t => t.gain _]

theorem gain_close (i : Hy ℤ) : Oneish (W.a i) :=
  .of_tiny ((h.gain_bound i).trans_strict h.small)

theorem lu_close (i : Hy ℤ) {r : Hy Ends} (hn : Ev (‖r‖ ≤ W.B)) :
    Oneish (lu (W.e i) r) := by
  have hb : Ev (|lu (W.e i) r - W.a i| ≤ W.ε^100) := by
    filter_upwards [h.tuned, hn] with _ t hr using (t.leg_est i hr).lu_close
  apply Oneish.of_tiny
  have : (lu (W.e i) r - W.a i) + (W.a i - 1) ≺ 1 := by
    ugrow [hb, h.small, h.gain_bound i]
  simpa using this

theorem factor_close (i : Hy ℤ) {r : Hy Ends} (hn : Ev (‖r‖ ≤ W.B)) :
    Oneish (W.factor i r) :=
  (h.lu_close (i+1) hn).div (h.m_close _)

/-! ### Corners -/

theorem g_val (i : Hy ℤ) {p : Hy Pos} (hp : ‖p‖ ≲ 1) :
    W.g i p ≲ 1 :=
  (show W.g i p ≲ jnorm 5 (W.g i) p from Bound.of_abs_le
    (.of_forall ((norm_le_jnorm 5 (W.g i) p).trans (le_abs_self _)))).trans ((h.corner i).jets p hp)

theorem g_d (i : Hy ℤ) {p : Hy Pos} (hp : ‖p‖ ≲ 1) :
    ‖fderiv ℝ (W.g i) p‖ ≲ 1 := by
  apply Bound.trans _ ((h.corner i).jets p hp)
  exact Bound.of_le (.of_forall (norm_nonneg _))
    (.of_forall ((norm_le_jnorm 4 ..).trans jnorm_fderiv_le))

theorem g_dd (i : Hy ℤ) {p : Hy Pos} (hp : ‖p‖ ≲ 1) :
    ‖fderiv ℝ (fderiv ℝ (W.g i)) p‖ ≲ 1 := by
  apply Bound.trans _ ((h.corner i).jets p hp)
  exact Bound.of_le (.of_forall (norm_nonneg (fderiv ℝ (fderiv ℝ (W.g i)) p)))
    (.of_forall ((norm_le_jnorm 3 ..).trans (jnorm_fderiv_le.trans jnorm_fderiv_le)))

end Feels

section
variable {E F : Type*} [NormedAddCommGroup E]

def hull (x y : E) := {z : E | ‖z‖ ≤ ‖x‖ + ‖y‖}

theorem hull_l (x y : E) : x ∈ hull x y :=
  le_add_of_nonneg_right (norm_nonneg _)
theorem hull_r (x y : E) : y ∈ hull x y :=
  le_add_of_nonneg_left (norm_nonneg _)

theorem hull_bound {x y z : Hy E} (hx : ‖x‖ ≲ 1) (hy : ‖y‖ ≲ 1)
    (hz : Ev (z ∈ hull x y)) : ‖z‖ ≲ 1 :=
  (Bound.of_le (.of_forall (norm_nonneg _))
    (show Ev (‖z‖ ≤ ‖x‖ + ‖y‖) from hz)).trans (hx.add hy)

variable [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem convex_hull (x y : E) : Convex ℝ (hull x y) := by
  simpa [Metric.closedBall, hull] using convex_closedBall (0 : E) (‖x‖ + ‖y‖)

theorem mvt {f : Hy (E → F)} {A : Hy ℝ}
    (hd : Ev (∀ z, DifferentiableAt ℝ f z))
    (hb : ∀ z : Hy E, ‖z‖ ≲ 1 → ‖fderiv ℝ f z‖ ≲ A)
    {x y : Hy E} (hx : ‖x‖ ≲ 1) (hy : ‖y‖ ≲ 1) :
    ‖f x - f y‖ ≲ A * ‖x - y‖ := by
  obtain ⟨C, _, hc⟩ := uniformizeBound (fun z => z ∈ hull x y)
    (fun z => ‖fderiv ℝ f z‖) (fun _ => A)
    (fun z hz => hb z (hull_bound hx hy hz))
  refine Bound.of_at C ?_
  filter_upwards [hd, hc] with _ d c
  rw [abs_mul, abs_norm, abs_norm, ← mul_assoc]
  exact (convex_hull ..).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => d z) (fun z hz => (le_abs_self _).trans (c z hz)) (hull_r ..) (hull_l ..)

theorem mvt_one {f : Hy (E → F)}
    (hd : Ev (∀ z, DifferentiableAt ℝ f z))
    (hb : ∀ z : Hy E, ‖z‖ ≲ 1 → ‖fderiv ℝ f z‖ ≲ 1)
    {x y : Hy E} (hx : ‖x‖ ≲ 1) (hy : ‖y‖ ≲ 1) :
    ‖f x - f y‖ ≲ ‖x - y‖ := by simpa using mvt hd hb hx hy

end

namespace Feels
variable {W : Hy Loop} (h : Feels W)
include h

theorem g_inc (i : Hy ℤ) {x y : Hy Pos} (hx : ‖x‖ ≲ 1) (hy : ‖y‖ ≲ 1) :
    W.g i x - W.g i y ≲ ‖x - y‖ :=
  (abs_same _).2.trans (mvt_one (f := W.g i)
    (h.tuned.mono fun t z => (t.cd_g i z).differentiableAt (by decide))
    (fun _ hz => h.g_d i hz) hx hy)

theorem g_d_inc (i : Hy ℤ) {x y : Hy Pos} (hx : ‖x‖ ≲ 1) (hy : ‖y‖ ≲ 1) :
    ‖fderiv ℝ (W.g i) x - fderiv ℝ (W.g i) y‖ ≲ ‖x-y‖ :=
  mvt_one (f := fderiv ℝ (W.g i))
    (h.tuned.mono fun t z => ((t.cd_g i z).fderiv_right (m := 1)
      (by decide)).differentiableAt (by decide))
    (fun _ hz => h.g_dd i hz) hx hy

theorem g_loss (i : Hy ℤ) {x y : Hy Pos} (hx : ‖x‖ ≲ 1) (hy : ‖y‖ ≲ 1) :
    loss (W.g i) x y ≲ ‖y-x‖^2 := by
  have he : Ev (∃ z ∈ hull x y, loss (W.g i) x y =
      -fderiv ℝ (fderiv ℝ (W.g i)) z (y-x) (y-x) / 2) :=
    h.tuned.mono fun t => loss_taylor (convex_hull ..) (hull_l ..) (hull_r ..)
      (fun z _ => (t.cd_g _ z).of_le (by decide))
  rw [ev_exists] at he
  obtain ⟨z,he⟩ := he
  rw [ev_and] at he
  vgrow [he.2, h.g_dd i (hull_bound hx hy he.1)]

theorem dw_eq (i : Hy ℤ) (x : Hy Pos) :
    Ev (dw (W.T (W.t i)) x = 1 + W.ε * dw (W.g i) x) :=
  h.tuned.mono fun t => dw_delay ((t.T (t.post _) x).differentiableAt (by decide))
    t.ε_pos.ne'

theorem dw_close (i : Hy ℤ) {x : Hy Pos} (hx : ‖x‖ ≲ 1) :
    Oneish (dw (W.T (W.t i)) x) := by
  have hb : dw (W.g i) x ≲ 1 := by unfold dw; vgrow [h.g_d i hx]
  apply Oneish.of_tiny
  have he : Ev (dw (W.T (W.t i)) x - 1 = W.ε * dw (W.g i) x) :=
    (h.dw_eq i x).mono fun h' => by rw [h', add_sub_cancel_left]
  ugrow [he, hb, h.small]

theorem dw_inc (i : Hy ℤ) {x y : Hy Pos} (hx : ‖x‖ ≲ 1) (hy : ‖y‖ ≲ 1) :
    dw (W.T (W.t i)) x - dw (W.T (W.t i)) y ≲ W.ε * ‖x-y‖ := by
  have he : Ev (dw (W.T (W.t i)) x - dw (W.T (W.t i)) y =
      W.ε * (fderiv ℝ (W.g i) x - fderiv ℝ (W.g i) y) (1,0)) := by
    filter_upwards [h.dw_eq i x, h.dw_eq i y] with _ a b
    rw [a, b, add_sub_add_left_eq_sub, sub_apply, ← mul_sub]
    rfl
  vgrow [he, h.g_d_inc i hx hy]

theorem T_eq (i : Hy ℤ) (x : Hy Pos) :
    Ev (W.T (W.t i) x = x.1 + W.ε * W.g i x) :=
  h.tuned.mono fun t => delay_eq _ t.ε_pos.ne' x

theorem step_bound (i : Hy ℤ) {x : Hy Pos} (hx : ‖x‖ ≲ 1) :
    ‖step (W.T (W.t i)) x‖ ≲ 1 := by
  unfold step
  vgrow [hx, h.g_val i hx, h.T_eq i x, h.small]

theorem chord (i : Hy ℤ) : ‖W.c i‖ ≲ 1 := by
  change ‖(step (W.T (W.t i)) (W.n i), (W.n (i+1)).2)‖ ≲ 1
  vgrow [h.step_bound i (h.note i), h.note (i+1)]

theorem step_inc (i : Hy ℤ) {x y : Hy Pos} (hx : ‖x‖ ≲ 1) (hy : ‖y‖ ≲ 1) :
    ‖step (W.T (W.t i)) x - step (W.T (W.t i)) y‖ ≲ ‖x-y‖ := by
  have he : Ev (step (W.T (W.t i)) x - step (W.T (W.t i)) y =
      (x-y) + (W.ε * (W.g i x - W.g i y), 0)) := by
    filter_upwards [h.T_eq i x, h.T_eq i y] with _ a b
    rw [step, step, a, b]
    apply Prod.ext <;> simp; rarith
  vgrow [he, h.g_inc i hx hy, h.small]

end Feels

/-! ### Gap -/

/-- A position with the two legs meeting there. -/
structure Link (i : ℤ) (q r : Ends) : Prop where
  before : W.Fit i q
  after : W.Fit (i+1) r
  ok : W.Match i q r

theorem Tuned.ref_link {W : Loop} (t : W.Tuned) (i : ℤ) :
    W.Link i (W.c i) (W.c (i+1)) :=
  ⟨t.fit_ref _, t.fit_ref _, t.paired _⟩

/-- Corner loss for a displacement from q to q'. -/
def gap (i : ℤ) (q q' : Ends) :=
  loss (W.g (i+1)) (W.p i q) (W.p i q')

def sep (i : ℤ) (q q' : Ends) := ‖W.p i q' - W.p i q‖

structure Deep (W : Hy Loop) (i : Hy ℤ) (q q' : Hy Ends) : Prop where
  pos : Ev (0 ≤ W.gap i q q')
  width : W.sep i q q'^2 ≲ W.gap i q q'

namespace Feels
variable {W : Hy Loop} (h : Feels W) {i : Hy ℤ} {q r q' r' : Hy Ends}
include h

theorem ref_link (i : Hy ℤ) : Ev (W.Link i (W.c i) (W.c (i+1))) :=
  h.tuned.mono fun t => t.ref_link i

theorem still (hj : Ev (W.Link i q r)) :
    Ev (‖W.p i q‖ ≤ W.B ∧ W.Still (W.t (i+1)) (W.p i q)) := by
  filter_upwards [h.tuned, hj] with _ t j using t.still j.ok j.before j.after

theorem compact (hj : Ev (W.Link i q r)) : ‖W.p i q‖ ≲ 1 := by
  obtain ⟨_,_,_,_,_,hs⟩ := (h.corner (i+1)).gap
  exact (hs _ (h.still hj)).1

theorem gap_bound (hj : Ev (W.Link i q r)) (hj' : Ev (W.Link i q' r')) :
    W.gap i q q' ≲ W.sep i q q' ^ 2 :=
  h.g_loss (i+1) (h.compact hj) (h.compact hj')

theorem deep (hj : Ev (W.Link i q r)) :
    Deep W i (W.c i) q ∧ (Deep W i q (W.c i) ∨ Ev (20 * W.k.h < W.gap i (W.c i) q)) := by
  obtain ⟨δ,a,hδ,ha,hd,hs⟩ := (h.corner (i+1)).gap
  have deep_inner (x y : Hy Ends)
      (hx : Ev (‖W.p i x - W.n (i+1)‖ ≤ δ))
      (hy : Ev (‖W.p i y - W.n (i+1)‖ ≤ δ)) :
      Deep W i x y := by
    have hlow : Ev (a/2 * W.sep i x y ^ 2 ≤ W.gap i x y) := by
      filter_upwards [h.tuned,hd,hx,hy] with _ t hg hu hv
      have hc : Convex ℝ {z : Pos | ‖z - W.n (i+1)‖ ≤ δ} := by
        simpa [Metric.closedBall, dist_eq_norm] using convex_closedBall (W.n (i+1)) δ
      obtain ⟨z,hz,he⟩ := loss_taylor hc hu hv
        (fun z _ => (t.cd_g (i+1) z).of_le (by decide))
      rw [gap, he, sep]
      rarith [hg z hz (W.p i y - W.p i x)]
    exact ⟨hlow.mono fun hl => le_trans (by positivity) hl, by ugrow [ha, hlow]⟩
  have hx : Ev (‖W.p i (W.c i) - W.n (i+1)‖ ≤ δ) :=
    h.tuned.mono fun t => by rw [p, t.arrival, sub_self, norm_zero]; exact hδ.le
  by_cases hy : Ev (‖W.p i q - W.n (i+1)‖ ≤ δ)
  · exact ⟨deep_inner _ _ hx hy, Or.inl (deep_inner _ _ hy hx)⟩
  · have hb : Ev (20 * W.k.h < W.gap i (W.c i) q) := by
      filter_upwards [h.tuned, (hs _ (h.still hj)).2, ev_not.mpr hy] with _ t hs' hy'
      rw [gap, p, t.arrival]
      exact hs' (le_of_not_ge hy')
    have hp : Ev (0 < W.k.h) := h.tuned.mono fun t => t.seed.h_pos
    refine ⟨⟨by ugrow [hp, hb], ?_⟩, .inr hb⟩
    have hm : W.sep i (W.c i) q ≲ 1 := by
      unfold sep
      vgrow [h.compact hj, h.compact (h.ref_link i)]
    ugrow [hp, hb, hm, h.h_same]

omit h in
theorem depart (hj : Ev (W.Link i q r)) :
    Ev (step (W.T (W.t (i+1))) (W.p i q) = r.1) :=
  hj.mono fun j => (W.join j.ok).pos

theorem joint_bound (hj : Ev (W.Link i q r)) (hj' : Ev (W.Link i q' r')) :
    ‖(q'-q).2‖^2 + ‖(r'-r).1‖^2 ≲ W.sep i q q' ^ 2 := by
  have hx : ‖(q'-q).2‖ ≲ W.sep i q q' :=
    Bound.of_le (.of_forall (norm_nonneg _))
      (.of_forall (norm_snd_le (W.p i q' - W.p i q)))
  have he : Ev ((r'-r).1 =
      step (W.T (W.t (i+1))) (W.p i q') - step (W.T (W.t (i+1))) (W.p i q)) := by
    filter_upwards [depart hj, depart hj'] with _ x y using by rw [x,y]; rfl
  have hy : ‖(r'-r).1‖ ≲ W.sep i q q' :=
    (Bound.of_ev_eq (he.mono fun x => congrArg norm x)).trans
      (h.step_inc _ (h.compact hj') (h.compact hj))
  exact (hx.pow _).add (hy.pow _)

theorem ratio_close (hj : Ev (W.Link i q r)) : Oneish (W.ratio i q r) :=
  ((h.factor_close _ (hj.mono fun j => j.after.1)).mul (h.dw_close _ (h.compact hj))).mul
    (h.m_close _)

theorem factor_inc (hj : Ev (W.Link i q r)) (hj' : Ev (W.Link i q' r')) :
    W.factor i r' - W.factor i r ≲ W.ε^100 * ‖r'-r‖ := by
  have hl : lu (W.e (i+1)) r' - lu (W.e (i+1)) r ≲ W.ε^100 * ‖r'-r‖ := by
    apply Bound.of_abs_le
    filter_upwards [h.tuned, hj, hj'] with _ t j j' using
      (t.lu_inc _ j.after.1 j'.after.1).trans (le_abs_self _)
  simp only [factor, ← sub_div]
  ugrow [hl, (h.m_close (i+1+1)).same]

omit h in
private theorem product_inc {a a' b b' c x y : Hy ℝ}
    (hx : Ev (0 ≤ x)) (hy : Ev (0 ≤ y))
    (ha : a'-a ≲ x) (hb : b'-b ≲ y) (ha' : a' ≲ 1) (hb' : b ≲ 1) (hc : c ≲ 1) :
    a'*b'*c - a*b*c ≲ x + y := by
  have hs : a'*(b'-b)*c + (a'-a)*b*c ≲ x + y := by
    ugrow [hx,hy,ha,hb,ha',hb',hc]
  exact (Bound.of_ev_eq (.of_forall (by intro; rarith))).trans hs

theorem ratio_inc (hj : Ev (W.Link i q r)) (hj' : Ev (W.Link i q' r')) :
    W.ratio i q' r' - W.ratio i q r ≲ W.ε^100 * ‖r'-r‖ + W.ε * W.sep i q q' :=
  product_inc (h.pos.mono fun hp => by positivity)
    (h.pos.mono fun hp => by unfold sep; positivity)
    (h.factor_inc hj hj')
    (h.dw_inc _ (h.compact hj') (h.compact hj))
    (h.factor_close _ (hj'.mono fun j => j.after.1)).same.1
    (h.dw_close _ (h.compact hj)).same.1
    (h.m_close _).same.1

theorem compare (hj : Ev (W.Link i q r)) (hj' : Ev (W.Link i q' r'))
    (hd : Deep W i q q') :
    Ev (W.ε * W.gap i q q'/2 + W.ε^2/4 * (‖q'-q‖^2 + ‖r'-r‖^2) ≤
      W.ratio i q r * W.bar i q q' - W.bar (i+1) r r') := by
  have hg : Ev (20 * W.ε * (‖(q'-q).2‖^2 + ‖(r'-r).1‖^2) ≤ W.gap i q q') := by
    ugrow [h.joint_bound hj hj', h.small, hd.width, hd.pos]
  have hm := (h.m_close (i+1+1)).high (a := 1/2) (by norm_num)
  have hf := (h.factor_close i (hj.mono fun j => j.after.1)).high (a := 3/4) (by norm_num)
  have hr := (h.ratio_close hj).mem (a := 1/2) (b := 2) (by norm_num) (by norm_num)
  filter_upwards [h.tuned, hj, hj', h.small_le (a := 1/8) (by norm_num), hm, hf, hr, hg]
    with _ t j j' he m f r g
  exact t.compare j.after.1 j'.after.1 j.ok j'.ok he m f r g

omit h in
private theorem advance_aux {a b r : Hy ℝ}
    (h : Ev (0 ≤ b - r*a)) (hr : r-1 ≺ 1) (hd : (1-r)^2 ≺₀ b - r*a) :
    Ev (Advances a b) := by
  rw [show Advances = fun a b => a ≤ b ∨ a - b ≤ a*b from rfl]
  simp only [ev_or]
  apply or_iff_not_imp_left.mpr
  intro ha
  have ht : Ev ((b - r*a)+(a-b) = (1-r)*a) := .of_forall (by intro; rarith)
  have hs : 1-r ≺ 1 := by simpa using (neg_same _).1.trans_strict hr
  have hp : Ev (0 < a-b) := by
    filter_upwards [ev_not.mpr ha] with _ ha'
    exact sub_pos.mpr (lt_of_not_ge ha')
  ugrow [ht, hs, hp, h, hd]

theorem lower_advances (hj : Ev (W.Link i q r)) (hd : Deep W i q (W.c i)) :
    Ev (Advances (W.lower i q) (W.lower (i+1) r)) := by
  let a : Hy ℝ := W.lower i q
  let b : Hy ℝ := W.lower (i+1) r
  let R : Hy ℝ := W.ratio i q r
  let x : Hy ℝ := ‖W.c (i+1) - r‖
  let d : Hy ℝ := W.sep i q (W.c i)
  let g : Hy ℝ := W.gap i q (W.c i)
  have hs : Ev (W.ε*g/2 + W.ε^2/4 * x^2 ≤ b - R*a) := by
    filter_upwards [h.compare hj (h.ref_link _) hd] with _ hc
    unfold b a lower
    rw [mul_neg, neg_sub_neg]
    apply hc.trans'
    unfold g x
    gcongr
    exact le_add_of_nonneg_left (sq_nonneg _)
  have ht : (1-R) ≲ W.ε^100*x + W.ε*d := by
    apply Bound.trans _ (h.ratio_inc hj (h.ref_link _))
    apply Bound.of_ev_eq
    filter_upwards [h.tuned] with _ t using by rw [t.ratio_ref]
  have hg : Ev (0 ≤ g) := hd.pos
  have hw : d^2 ≲ g := hd.width
  have hp : Ev (0 ≤ b - R*a) := by
    filter_upwards [hs,hg,h.pos] with _ hs' hg' he
    exact hs'.trans' (by positivity)
  apply advance_aux hp (h.ratio_close hj).tiny
  ugrow [hs,ht,hg,hw,h.small,h.pos]

theorem next (hj : Ev (W.Link i q r)) :
    Ev (W.ε ^ 4 * ((W.D i q)^2 + (W.D (i+1) r)^2) ≤ W.upper i q - W.upper (i+1) r ∧
      (W.upper i q - W.upper (i+1) r ≤ 4 * W.height →
        Advances (W.lower i q) (W.lower (i+1) r))) := by
  obtain ⟨hd,ho⟩ := h.deep hj
  have hc := h.compare (h.ref_link _) hj hd
  rw [ev_and, ev_imp]
  constructor
  · have hs : Ev (W.ε ^ 4 ≤ W.ε^2/4) := by ugrow [h.small]
    filter_upwards [h.tuned,hc,hd.pos,hs] with _ t hb hp he
    rw [t.ratio_ref, one_mul] at hb
    apply hb.trans'
    have := t.ε_pos
    exact le_add_of_nonneg_of_le (by positivity)
      (mul_le_mul_of_nonneg_right he (by positivity))
  · intro hu
    apply h.lower_advances hj
    apply ho.resolve_right
    intro hn
    apply (show ¬ Ev False from by simp [ev_const])
    filter_upwards [h.tuned,hc,hu,hn] with _ t hb he hg
    rw [t.ratio_ref, one_mul] at hb
    unfold upper Strings.height at he
    have hbad := (le_add_of_nonneg_right (by positivity)).trans (hb.trans he)
    rarith [hbad, mul_lt_mul_of_pos_left hg t.ε_pos, mul_pos t.seed.h_pos t.ε_pos]

/-! ### Boundaries -/

theorem lip_scale {s : Hy End} (hl : Ev (W.Lip s (W.t i) q)) :
    W.lift s (W.t i) q ≲ W.ε := by
  have hb : Ev (|W.lift s (W.t i) q - W.key s| ≤ W.height/5) := hl.mono fun hh => hh.1
  have hk : Ev (|W.key s| = W.height) := h.tuned.mono fun t => t.key_abs _
  ugrow [hb,hk,h.height]

theorem guard_compact (hg : Ev (W.Guard i q)) : ‖q‖ ≲ 1 := by
  have hb : Ev (W.Lip .stable (W.t i) q ∨ ∃ r, W.Link (i-1) r q) := by
    filter_upwards [hg] with _ g
    apply g.before.imp id
    rintro ⟨j,r,h₁,h₂,h₃⟩
    refine ⟨r,?_⟩
    rw [show i-1 = j by omega]
    exact ⟨h₁, by rw [h₃]; exact g.fit, h₂⟩
  have ha : Ev (W.Lip .unstable (W.t i) q ∨ ∃ r, W.Link i q r) :=
    hg.mono fun g => g.after.imp id fun ⟨r,h₁,h₂⟩ => ⟨r,g.fit,h₁,h₂⟩
  rw [ev_or, ev_exists] at hb ha
  have hx : ‖q.1‖ ≲ 1 := by
    rcases hb with hl|⟨r,hj⟩
    · have hu : q.1.1 - (W.c i).1.1 ≲ 1 := (h.lip_scale hl).trans h.small.bound
      have he : Ev (‖q.1.2‖ ≤ W.k.R) := hl.mono fun hh => hh.2
      vgrow [hu,he,h.R_same,h.chord i]
    · vgrow [depart hj, h.step_bound (i-1+1) (h.compact hj)]
  have hy : ‖q.2‖ ≲ 1 := by
    rcases ha with hl|⟨r,hj⟩
    · have he : Ev (‖q.2‖ ≤ W.k.R) := hl.mono fun hh => hh.2
      ugrow [he,h.R_same]
    · exact (Bound.of_le (.of_forall (norm_nonneg _))
        (.of_forall (norm_snd_le (W.p i q)))).trans (h.compact hj)
  vgrow [hx,hy]

theorem leg_inc (i : Hy ℤ) (hq : ‖q‖ ≲ 1) (hr : ‖r‖ ≲ 1) :
    W.e i r - W.e i q - W.a i * (r-q).1.1 ≲ W.ε^100 * ‖r-q‖ := by
  apply Bound.of_abs_le
  filter_upwards [h.tuned,h.within hq,h.within hr] with _ t hn hn'
  exact (t.inc i hn hn').trans (le_abs_self _)

theorem leg_variation (i : Hy ℤ) (hq : ‖q‖ ≲ 1) (hr : ‖r‖ ≲ 1) :
    W.e i r - W.e i q ≲ ‖r-q‖ := by
  vgrow [h.leg_inc i hq hr, (h.gain_close i).same, h.small]

theorem v_approx (i : Hy ℤ) (hq : ‖q‖ ≲ 1) (r : Hy Ends) :
    W.v i q r - (W.e i r - W.e i q) / W.m (i+1) ≲ W.ε^100 * ‖r-q‖ := by
  have he : Ev (|W.v i q r - (W.e i r - W.e i q) / W.m (i+1)| ≤
      (2 * W.ε^100 * ‖r-q‖) / W.m (i+1)) := by
    filter_upwards [h.tuned,h.within hq] with _ t hn
    rw [v, pair, ← sub_div, abs_div, abs_of_pos (W.m_pos _)]
    change |W.e i r - W.e i q - (W.rcv i q).2 ⬝ᵥ (r-q).2 - (W.e i r - W.e i q)| / _ ≤ _
    rw [sub_right_comm, sub_self, zero_sub, abs_neg]
    apply div_le_div_of_nonneg_right _ (W.m_pos _).le
    apply (small_dot ..).trans
    gcongr
    · exact (t.leg_est i hn).land_small
    · exact norm_snd_le _
  ugrow [he,(h.m_close (i+1)).same]

theorem bar_approx (i : Hy ℤ) (hq : ‖q‖ ≲ 1) (hr : ‖r‖ ≲ 1) :
    W.bar i q r - (W.e i r - W.e i q) / W.m (i+1) ≲ W.ε^2 * ‖r-q‖ := by
  simp only [bar, add_sub_right_comm]
  refine Bound.add ((h.v_approx i hq r).trans ?_) ?_
  · ugrow [h.small]
  · vgrow [hq,hr]

theorem bar_bound (i : Hy ℤ) (hq : ‖q‖ ≲ 1) (hr : ‖r‖ ≲ 1) :
    Ev (|W.bar i q r| ≤ ‖r-q‖/W.ε) := by
  ugrow [h.bar_approx i hq hr, h.leg_variation i hq hr, (h.m_close (i+1)).same, h.small, h.pos]

theorem bounded (hg : Ev (W.Guard i q)) :
    Ev (|W.upper i q| ≤ W.D i q / W.ε ∧ |W.lower i q| ≤ W.D i q / W.ε) := by
  apply ev_and.mpr
  have hq := h.guard_compact hg
  refine ⟨h.bar_bound i (h.chord i) hq, ?_⟩
  filter_upwards [h.bar_bound i hq (h.chord i)] with _ hb
  rwa [lower, abs_neg, D, norm_sub_rev]

theorem bar_close (i : Hy ℤ) (hq : ‖q‖ ≲ 1) (hr : ‖r‖ ≲ 1)
    (hl : W.e i r - W.e i q ≲ W.ε) :
    W.bar i q r - (W.e i r - W.e i q) ≺ W.ε := by
  let b : Hy ℝ := W.e i r - W.e i q
  have h₁ : W.bar i q r - b/W.m (i+1) ≺ W.ε := by
    have hd : ‖r-q‖ ≲ 1 := by vgrow [hq,hr]
    apply (h.bar_approx i hq hr).trans_strict
    ugrow [hd,h.small,h.pos]
  have h₂ : b/W.m (i+1) - b ≺ W.ε := by
    have he : Ev (b/W.m (i+1) - b = -(b/W.m (i+1))*(W.m (i+1)-1)) := by
      refine .of_forall ?_
      intro
      have := W.m_pos (i+1)
      field_simp; rarith
    change b ≲ _ at hl
    ugrow [hl,he,(h.m_close (i+1)).tiny,h.pos]
  simpa using h₁.add h₂

omit h in
private theorem lip_aux {u l e lift height : ℝ} {s : End}
    (hp : 0 < height)
    (h : |u-e| ≤ height/5 ∧ |l-e| ≤ height/5 ∧ |e-lift| ≤ height/5)
    (hb : |lift - signed s height| ≤ height/5) :
    |u| ≤ 2*height ∧ 0 < signed s l := by
  simp only [abs_le] at h hb ⊢
  cases s <;> simp only [signed] at hb ⊢ <;>
    refine ⟨⟨?_,?_⟩,?_⟩ <;> rarith [hp,h,hb]

theorem lip (s : End) (hg : Ev (W.Guard i q))
    (hl : Ev (W.Lip s (W.t i) q)) :
    Ev (|W.upper i q| ≤ 2 * W.height ∧ 0 < signed s (W.lower i q)) := by
  have hq := h.guard_compact hg
  have hu := h.lip_scale hl
  let e : Hy ℝ := W.e i q - W.e i (W.c i)
  have he : e - W.lift s (W.t i) q ≺ W.ε := by
    cases s
    · let b : Hy ℝ := W.lift .stable (W.t i) q
      change b ≲ _ at hu
      have hs : e - W.a i * b ≺ W.ε := by
        apply (h.leg_inc i (h.chord i) hq).trans_strict
        vgrow [hq,h.chord i,h.pos,h.small]
      have ht : W.a i * b - b ≺ W.ε := by
        simpa only [sub_mul,one_mul] using
          (show (W.a i-1) * b ≺ W.ε from by ugrow [hu,(h.gain_close i).tiny,h.pos])
      simpa using hs.add ht
    · change e - e ≺ W.ε
      simp only [sub_self]; ugrow [h.pos]
  have hb : e ≲ W.ε := by ugrow [he,hu]
  have hx : W.upper i q - e ≺ W.ε := h.bar_close i (h.chord i) hq hb
  have hy : W.lower i q - e ≺ W.ε := by
    have hl' : W.e i (W.c i) - W.e i q ≲ W.ε := by
      simpa [e] using hb.neg
    have h' := (neg_same _).1.trans_strict (h.bar_close i hq (h.chord i) hl')
    exact (Bound.of_ev_eq (.of_forall (by intro; unfold lower e; rarith))).trans_strict h'
  have h₁ : Ev (|W.upper i q - e| ≤ W.height/5 ∧ |W.lower i q - e| ≤ W.height/5 ∧
      |e - W.lift s (W.t i) q| ≤ W.height/5) := by
    ugrow [hx,hy,he,h.height_pos,h.height]
  filter_upwards [h₁,hl,h.height_pos] with _ hh lip hp
  exact lip_aux hp hh lip.1

/-- Itinerary conclusion. -/
theorem verdict : Ev (W.Verdict W.B W.j) := by
  have hb : Ev (∀ i q, W.Guard i q →
      |W.upper i q| ≤ W.D i q / W.ε ∧ |W.lower i q| ≤ W.D i q / W.ε) := by
    simp only [ev_forall, ev_imp]
    exact fun _ _ => h.bounded
  have hl (s : End) : Ev (∀ i q, W.Guard i q → W.Lip s (W.t i) q →
      |W.upper i q| ≤ 2 * W.height ∧ 0 < signed s (W.lower i q)) := by
    simp only [ev_forall, ev_imp]
    exact fun _ _ => h.lip s
  have hn : Ev (∀ i q r, W.Link i q r →
      W.ε ^ 4 * ((W.D i q)^2 + (W.D (i+1) r)^2) ≤ W.upper i q - W.upper (i+1) r ∧
      (W.upper i q - W.upper (i+1) r ≤ 4 * W.height →
        Advances (W.lower i q) (W.lower (i+1) r))) := by
    rw [ev_forall]; intro i; rw [ev_forall]; intro q; rw [ev_forall]
    exact fun _ => ev_imp.mpr h.next
  filter_upwards [h.tuned, hb, hl .stable, hl .unstable, hn] with _ t b l l' n
  have bars : W.Bars W.upper W.lower :=
    ⟨fun g => (b _ _ g).1, fun g => (b _ _ g).2,
     fun {s} => by cases s; exact fun g => l _ _ g; exact fun g => l' _ _ g,
     fun g g' j => n _ _ _ ⟨g.fit,g'.fit,j⟩⟩
  exact bars.verdict t

end Feels
end Loop

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Strong
