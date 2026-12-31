module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Beam.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Cross.ModelTools
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.Average
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetPair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.FlatJet
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Cross

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Signed phase geometry

Predicates and algebra needed to localize quartet interactions to one
crossing event. A signed slot has a phase obtained by adding incident
phases, reflected by `-conj` for a negative sign. The only resonances
with the zero frequency will be the full slot with constant signs. After developing
this phase interface we verify it for the actual quartet of Gaussian
beams, also obtaining the estimate on the gain.

We begin with the sign combinatorics.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.Ultra.Grow
open Stabilization.Branching

/-!
## Signing a squarefree coefficient

To expand the real incident waves into complex waves and conjugates, a
slot indexed by `S` gets a sign pattern on `S`. Use positive padding to
index by ordinary functions (not types depending on the slot). This section
collects the combinatorics, in particular the identity reassembling the
signed expansion of a mixed coefficient.
-/

section

abbrev Signs := Fin 4 → Bool

open SmoothBranching.Cc Finset

variable {α : Type*}

def plus : α → Bool := fun _ => true

variable [DecidableEq α]

/-- Restrict sign pattern to a slot, using positive padding. -/
def mask (S : Finset α) (ε : α → Bool) (i : α) : Bool :=
  if i ∈ S then ε i else true

/-- Conjugate sign pattern on S (and zero information outside S). -/
def flipOn (S : Finset α) (ε : α → Bool) : α → Bool :=
  mask S (fun i => !(ε i))

variable {S T : Finset α} {ε : α → Bool} {i : α}

theorem mask_of_mem (h : i ∈ S) : mask S ε i = ε i := ite_eq_left h

theorem mask_plus (S : Finset α) : mask S plus = plus := by
  funext i; simp [mask, plus]

theorem mask_flip (h : T ⊆ S) :
    mask T (flipOn S ε) = flipOn T (mask T ε) := by
  funext i
  by_cases hi : i ∈ T
  · simp [mask, flipOn, hi, h hi]
  · simp [mask, flipOn, hi]

theorem flipOn_of_mem (h : i ∈ S) : flipOn S ε i = !(ε i) := ite_eq_left h

variable [Fintype α]

/-- Sign patterns with positive padding off S. -/
def signs (S : Finset α) : Finset (α → Bool) :=
  univ.filter fun ε => ∀ i, i ∉ S → ε i = true

theorem mem_signs : ε ∈ signs S ↔ ∀ i, i ∉ S → ε i = true :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem mask_mem (S : Finset α) (ε : α → Bool) : mask S ε ∈ signs S :=
  mem_signs.mpr fun _ h => ite_eq_right h

theorem flipOn_mem (S : Finset α) (ε : α → Bool) : flipOn S ε ∈ signs S :=
  mask_mem ..

theorem plus_mem (S : Finset α) : plus ∈ signs S := mem_signs.mpr fun _ _ => rfl

theorem signs_ext {ε' : α → Bool} (h : ε ∈ signs S) (h' : ε' ∈ signs S)
    (he : ∀ i ∈ S, ε i = ε' i) : ε = ε' := by
  funext i
  by_cases hi : i ∈ S
  · exact he i hi
  · rw [mem_signs.mp h i hi, mem_signs.mp h' i hi]

theorem flipOn_flipOn (h : ε ∈ signs S) : flipOn S (flipOn S ε) = ε :=
  signs_ext (flipOn_mem ..) h fun i hi => by rw [flipOn_of_mem hi, flipOn_of_mem hi, Bool.not_not]

omit [Fintype α] in
theorem plus_ne_flip (h : S.Nonempty) : plus ≠ flipOn S plus := by
  obtain ⟨i, hi⟩ := h
  intro e
  have := congrFun e i
  rw [flipOn_of_mem hi] at this
  contradiction

variable {I J K : Type*}

theorem sum_signs_flip [AddCommMonoid K] (S : Finset α) (f : (α → Bool) → K) :
    ∑ ε ∈ signs S, f (flipOn S ε) = ∑ ε ∈ signs S, f ε :=
  sum_bij' (fun ε _ => flipOn S ε) (fun ε _ => flipOn S ε)
    (fun _ _ => flipOn_mem ..) (fun _ _ => flipOn_mem ..)
    (fun _ h => flipOn_flipOn h) (fun _ h => flipOn_flipOn h)
    (fun _ _ => rfl)

theorem sum_signs_singleton [AddCommMonoid K] (i : α) (f : (α → Bool) → K) :
    ∑ ε ∈ signs {i}, f ε = f plus + f (flipOn {i} plus) := by
  have : signs {i} = {plus, flipOn {i} plus} := by
    ext ε
    rw [mem_insert, mem_singleton]
    constructor
    · intro h
      by_cases he : ε i = true
      · left
        exact signs_ext h (plus_mem _) (by simpa [plus] using he)
      · right
        apply signs_ext h (flipOn_mem ..)
        intro j hj
        rw [flipOn_of_mem hj, mem_singleton.mp hj]
        exact Bool.eq_false_iff.mpr he
    · rintro (rfl|rfl)
      exacts [plus_mem _, flipOn_mem ..]
  rw [this, sum_pair (plus_ne_flip (singleton_nonempty i))]

variable [CommSemiring K]

theorem prod_signs {n : ℕ} {p : Fin n → Finset α} (hp : IsPart S p)
    (f : Fin n → (α → Bool) → K) :
    ∏ l, ∑ ε ∈ signs (p l), f l ε =
      ∑ ε ∈ signs S, ∏ l, f l (mask (p l) ε) := by
  rw [prod_univ_sum]
  symm
  refine sum_bij (fun ε _ l => mask (p l) ε)
    (fun ε _ => Fintype.mem_piFinset.mpr fun _ => mask_mem ..)
    ?_ ?_ (fun _ _ => rfl)
  · intro ε hε ε' hε' h
    apply signs_ext hε hε'
    intro i hi
    obtain ⟨l, hl, -⟩ := hp.existsUnique hi
    simpa only [mask_of_mem hl] using congrFun (congrFun h l) i
  · intro v hv
    let ε i := if h : i ∈ S then v (hp.existsUnique h).exists.choose i else true
    refine ⟨ε, mem_signs.mpr (fun _ h => dite_eq_right h), ?_⟩
    funext l
    apply signs_ext (mask_mem ..) (Fintype.mem_piFinset.mp hv l)
    intro i hi
    have hS := hp.subset l hi
    rw [mask_of_mem hi]
    unfold ε
    rw [dite_eq_left hS,
      (hp.existsUnique hS).unique (hp.existsUnique hS).exists.choose_spec hi]

theorem signs_empty : signs (∅ : Finset α) = {plus} := by
  ext ε
  rw [mem_singleton]
  exact ⟨fun h => signs_ext h (plus_mem _) (fun i hi => by simp at hi),
    fun h => h.symm ▸ plus_mem _⟩

theorem mul_signs (hd : Disjoint S T) (f g : (α → Bool) → K) :
    (∑ ε ∈ signs S, f ε) * (∑ ε ∈ signs T, g ε) =
      ∑ ε ∈ signs (S ∪ T), f (mask S ε) * g (mask T ε) := by
  rw [sum_mul_sum, ← sum_product']
  symm
  refine sum_bij (fun ε _ => (mask S ε, mask T ε))
    (fun ε _ => mem_product.mpr ⟨mask_mem .., mask_mem ..⟩)
    ?_ ?_ (fun _ _ => rfl)
  · intro ε hε ε' hε' h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    apply signs_ext hε hε'
    intro i hi
    rcases mem_union.mp hi with hi|hi
    · simpa only [mask_of_mem hi] using congrFun h₁ i
    · simpa only [mask_of_mem hi] using congrFun h₂ i
  · rintro ⟨a, b⟩ h
    obtain ⟨ha, hb⟩ := mem_product.mp h
    refine ⟨fun i => if i ∈ S then a i else b i, mem_signs.mpr (fun i hi => ?_), ?_⟩
    · rw [ite_eq_right (mt (mem_union_left _) hi)]
      exact mem_signs.mp hb i (mt (mem_union_right _) hi)
    · congr 1
      · exact signs_ext (mask_mem ..) ha fun i hi => by rw [mask_of_mem hi, ite_eq_left hi]
      · exact signs_ext (mask_mem ..) hb fun i hi => by
          rw [mask_of_mem hi, ite_eq_right (disjoint_left.mp hd.symm hi)]

/-- Signed expansion of a squarefree mixed coefficient. -/
theorem mix_signs [Fintype I] (T : Table I J K)
    (f : Finset α → (α → Bool) → I → K) (S : Finset α) (w : Weight α K) :
    mix T (fun A => ∑ ε ∈ signs A, f A ε) S w =
      ∑ ε ∈ signs S, mix T (fun A => f A (mask A ε)) S w := by
  funext j
  simp only [mix, Finset.sum_apply]
  symm
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum, prod_signs (mem_parts.mp hp) (fun l ε => f (p l) ε (i l))]

end

open Set Filter MeasureTheory
open SmoothBranching.Ultra SmoothBranching.Rig Stabilization.Branching.Rig SmoothBranching.Rig.Zoom
open SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.EAlg Stabilization.Branching.EAlg Stabilization.Branching.EAlg.Reduced SmoothBranching.WJ Stabilization.Branching.WJ Stabilization.Beam Stabilization.Sweep
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise Stabilization.Fixed
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "X" => V 4

/-!
## The crossing Gaussian

Volume estimates and the scalar stationary term, assuming the phase
estimates. No determinant formula is needed: the mass itself will be
used for normalization. We only have to keep it bounded above and below
up to subpower losses.
-/

section
open Metric

section
variable [Zoom] [Early]

theorem width_pos : Ev (0 < width r) :=
  r_pos.mono (fun h => Real.rpow_pos_of_pos h _)

theorem width_small : width r ≺[subp] 1 := by
  unfold width
  ugrow [Fixed.small, r_pos]

theorem root_smaller : Real.sqrt r ≺[subp] width r := by
  unfold width
  ugrow [Fixed.small, r_pos]

theorem width_poly : width r ≐[poly] 1 := by
  unfold width
  ugrow [Fixed.polynomial, r_pos]

end

/-- Volume of a sup ball in four dimensions. -/
theorem ball_volume (y : X) {R : ℝ} (hR : 0 ≤ R) :
    volume.real (closedBall y R) = (2 * R) ^ 4 := by
  rw [measureReal_def, Real.volume_pi_closedBall y hR, Fintype.card_fin,
    ENNReal.toReal_ofReal (by positivity)]

private theorem lower {R r D : ℝ} (hr : 0 < r) (hd : 0 < D)
    (hD : Real.sqrt (r / D) ≤ R) {y : X} {u : X → ℝ}
    (h : IntegrableOn (fun x => Real.exp (-u x / r)) (closedBall y R))
    (high : ∀ x ∈ closedBall y R, u x ≤ D * dist x y ^ 2) :
    (2 * Real.sqrt (r / D)) ^ 4 * Real.exp (-1) ≤
      ∫ x in closedBall y R, Real.exp (-u x / r) := by
  rw [← ball_volume y (Real.sqrt_nonneg _), ← smul_eq_mul, ← setIntegral_const]
  have hsub := closedBall_subset_closedBall (x := y) hD
  refine le_trans ?_ (setIntegral_mono_set h (.of_forall fun _ => (Real.exp_pos _).le)
    (.of_forall hsub))
  refine setIntegral_mono_on (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
    (h.mono_set hsub) measurableSet_closedBall fun x hx => Real.exp_le_exp.mpr ?_
  rw [le_div_iff₀ hr, neg_one_mul, neg_le_neg_iff]
  refine (high x (hsub hx)).trans ((le_div_iff₀' hd).mp ?_)
  exact (Real.le_sqrt dist_nonneg (div_nonneg hr.le hd.le)).mp hx

private theorem upper {R r D : ℝ} (hr : 0 < r) (hd : 0 < D)
    (hD : Real.sqrt (D * (Real.log r⁻¹ * r)) ≤ R) {y : X} {u : X → ℝ}
    (h : IntegrableOn (fun x => Real.exp (-u x / r)) (closedBall y R))
    (low : ∀ x ∈ closedBall y R, dist x y ^ 2 ≤ D * u x) :
    (∫ x in closedBall y R, Real.exp (-u x / r)) ≤
      (2 * Real.sqrt (D * (Real.log r⁻¹ * r))) ^ 4 + (2 * R) ^ 4 * r := by
  let ρ := Real.sqrt (D * (Real.log r⁻¹ * r))
  have hρ : 0 ≤ ρ := Real.sqrt_nonneg _
  have hsub := closedBall_subset_closedBall (x := y) hD
  have const (a : ℝ) : IntegrableOn (fun _ => a) (closedBall y R) :=
    integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne
  let f := (closedBall y ρ).indicator (fun _ => (1 : ℝ))
  have hf : IntegrableOn f (closedBall y R) := (const _).indicator measurableSet_closedBall
  calc
    _ ≤ ∫ x in closedBall y R, f x + r := by
      refine setIntegral_mono_on h (hf.add (const _)) measurableSet_closedBall fun x hx => ?_
      change Real.exp (-u x / r) ≤ (closedBall y ρ).indicator _ x + r
      by_cases hx' : x ∈ closedBall y ρ
      · rw [indicator_of_mem hx']
        refine le_trans (Real.exp_le_one_iff.mpr ?_) (le_add_of_nonneg_right hr.le)
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
          (nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (low x hx)) hd)) hr.le
      · rw [indicator_of_notMem hx', zero_add, ← Real.le_log_iff_exp_le hr,
          div_le_iff₀ hr, neg_le, ← neg_mul, ← Real.log_inv]
        refine le_of_mul_le_mul_left (le_trans ?_ (low x hx)) hd
        exact (Real.sqrt_le_iff.mp (le_of_not_ge hx')).2
    _ = _ := by
      rw [integral_add hf (const _)]
      dsimp only [f]
      rw [setIntegral_indicator measurableSet_closedBall,
        inter_eq_self_of_subset_right hsub, setIntegral_const, setIntegral_const,
        smul_eq_mul, mul_one, smul_eq_mul, ball_volume y hρ, ball_volume y (hρ.trans hD)]

private theorem uniform_le {b : Budget} {s : Hy (Set X)} {f g : Hy (X → ℝ)}
    (hn : Ev (∀ x ∈ s, 0 ≤ g x)) (h : ∀ x : Hy X, Ev (x ∈ s) → f x ≲[b] g x) :
    ∃ d : Hy ℝ, Ev (0 < d) ∧ d ≐[b] 1 ∧ Ev (∀ x ∈ s, f x ≤ d * g x) := by
  obtain ⟨C, hc, hp, he⟩ := b.uniform (α := X) (fun x => x ∈ s) f g h
  refine ⟨C + 1, hp.mono (fun hi => add_pos hi one_pos), by ugrow [hp, hc], ?_⟩
  filter_upwards [he, hn] with _ he hn
  intro x hx
  have hi := he x hx
  rw [abs_of_nonneg (hn x hx)] at hi
  exact le_trans (le_abs_self _) (hi.trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (hn x hx)))

variable [Zoom] [Early]

/-- Normalized mass remains comparable to one under Gaussian
nondegeneracy (all up to subpower factors). -/
theorem mass_bound {y : Hy X} {Φ : Hy (X → ℂ)}
    (hc : Ev (ContinuousOn Φ (closedBall y (width r))))
    (hn : Ev (∀ x ∈ closedBall y (width r), 0 ≤ (Φ x).im))
    (hq : ∀ x : Hy X, Ev (x ∈ closedBall y (width r)) →
      (Φ x).im ≐[subp] dist x y ^ 2) :
    mass r y Φ ≐[subp] 1 := by
  let m : Hy ℝ := ∫ x in closedBall y (width r), Real.exp (-(Φ x).im / r)
  change (r ^ 2)⁻¹ * m ≐[subp] 1
  have hm : Ev (0 ≤ m) := .of_forall (integral_nonneg (fun _ => (Real.exp_pos _).le))
  have hi : Ev (IntegrableOn (fun x => Real.exp (-(Φ x).im / r))
      (closedBall y (width r))) :=
    hc.mono fun hc =>
      (Real.continuous_exp.comp_continuousOn
        ((Complex.continuous_im.comp_continuousOn hc).neg.div_const r)).integrableOn_compact
          (isCompact_closedBall _ _)
  suffices m ≐[subp] r ^ 2 from by ugrow [this, r_pos]
  constructor
  · obtain ⟨d, hd, hd', hu⟩ := uniform_le hn (f := fun x => dist x y ^ 2) (fun x hx => (hq x hx).2)
    let ρ : Hy ℝ := Real.sqrt (d * (Real.log r⁻¹ * r))
    have hρ : ρ ≐[subp] Real.sqrt r := by
      unfold ρ; ugrow [hd', hd, r_pos, log_r_tick.1, log_r_tick.2.2]
    have hs : Ev (ρ ≤ width r) := by ugrow [hρ, root_smaller, width_pos]
    have he : Ev (m ≤ (2 * ρ) ^ 4 + (2 * width r) ^ 4 * r) := by
      filter_upwards [r_pos, hd, hs, hi, hu] with _ hr hd hs hi hu
        using upper (u := fun x => (Φ x).im) hr hd hs hi hu
    have htail : (2 * width r) ^ 4 * r ≲[subp] r ^ 2 := by unfold width; ugrow [r_pos, Fixed.small]
    ugrow [he, hm, hρ, htail, r_pos]
  · obtain ⟨d, hd, hd', hu⟩ := uniform_le (s := closedBall y (width r))
      (g := fun x => dist x y ^ 2) (f := fun x => (Φ x).im)
      (.of_forall (by intro; exact fun _ _ => sq_nonneg _)) (fun x hx => (hq x hx).1)
    have hs : Ev (Real.sqrt (r / d) ≤ width r) := by
      ugrow [hd', hd, r_pos, root_smaller, width_pos]
    have he : Ev ((2 * Real.sqrt (r / d)) ^ 4 * Real.exp (-1) ≤ m) := by
      filter_upwards [r_pos, hd, hs, hi, hu] with _ hr hd hs hi hu
        using lower (u := fun x => (Φ x).im) hr hd hs hi hu
    ugrow [he, hd', hd, r_pos, Real.exp_pos (-1)]

/-! ### Crossing ball estimates -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The big ball: three times the working radius, leaving room for
extension with exact agreement on the working ball. -/
abbrev Inside (y x : Hy X) := Ev (x ∈ closedBall y (3 * width r))

def SmoothBox (y : Hy X) (a : Hy ℝ) (f : Hy (X → E)) : Prop :=
  ∀ ⦃x : Hy X⦄, Inside y x → AllJetAt subp a f x

variable {x y : Hy X}

theorem center : Inside y y :=
  width_pos.mono fun h => mem_closedBall_self (by positivity)

theorem inside (h : Ev (x ∈ closedBall y (width r))) : Inside y x := by
  have w : Ev (width r ≤ 3 * width r) :=
    width_pos.mono fun h => le_mul_of_one_le_left h.le (by norm_num)
  filter_upwards [h, w] with _ hx hw using closedBall_subset_closedBall hw hx

omit [Zoom.Early] in
theorem box_dist (h : Inside y x) : dist x y ≲[subp] width r := by
  have he : Ev (dist x y ≤ 3 * width r) := h
  ugrow [he, show Ev (0 ≤ dist x y) from .of_forall dist_nonneg]

theorem SmoothBox.cont {a : Hy ℝ} {f : Hy (X → E)} (h : SmoothBox y a f) :
    Ev (ContinuousOn f (closedBall y (width r))) := by
  unfold ContinuousOn
  exact ev_forall.mpr fun x => ev_imp.mpr fun hx =>
    (h (inside hx) 0).cd.mono fun hi => hi.continuousAt.continuousWithinAt

theorem SmoothBox.change {f : Hy (X → E)} (h : SmoothBox y 1 f) (hx : Inside y x) :
    Leads (width r) (f x) (f y) := by
  refine ⟨(h hx).val, (h center).val, ?_⟩
  have hd := box_dist hx
  simp only [dist_eq_norm] at hd
  exact (PairAt.of_segment (k := 0) (f := f)
    (fun z hz => h (show Inside y z from by
      filter_upwards [hx, center (y := y), hz] with _ hx hy hz
        using (convex_closedBall ..).segment_subset hx hy hz) 1)
    hd).val

omit [Zoom] [Zoom.Early] in
theorem wave_norm (r : ℝ) (z : ℂ) :
    ‖Complex.exp (Complex.I * z / r)‖ = Real.exp (-z.im / r) := by
  rw [Complex.norm_exp, Complex.div_ofReal_re, Complex.mul_re]
  simp

omit [Zoom] [Zoom.Early] in
private theorem drop_angle {r : ℝ} (z : ℂ) (hn : -z.im / r ≤ 0) (h : |z.re / r| ≤ 1) :
    ‖Complex.exp (Complex.I * z / r) - ↑(Real.exp (-z.im / r))‖ ≤ 2 * |z.re / r| := by
  have e : Complex.I * z / r = Complex.I * ↑(z.re / r) + ↑(-z.im / r) := by
    apply Complex.ext <;> simp
  rw [e, Complex.exp_add, ← Complex.ofReal_exp, ← sub_one_mul, norm_mul, Complex.norm_real]
  have he : ‖Real.exp (-z.im / r)‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr hn
  refine (mul_le_of_le_one_right (norm_nonneg _) he).trans ?_
  have hm : ‖Complex.I * ↑(z.re / r)‖ = |z.re / r| := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (Complex.norm_exp_sub_one_le (hm.trans_le h)).trans (by rw [hm])

private theorem wave_lead {z : Hy ℂ} (hn : Ev (0 ≤ z.im))
    (he : z.re ≲[subp] (width r) ^ 3) :
    Leads (r ^ (0.4 : ℝ)) (Complex.exp (Complex.I * z / r))
      ↑(Real.exp (-z.im / r)) := by
  have hnp : Ev (-z.im / r ≤ 0) := by ugrow [hn, r_pos]
  have he' : Ev (Real.exp (-z.im / r) ≤ 1) := hnp.mono fun h => Real.exp_le_one_iff.mpr h
  unfold width at he
  have hs : z.re / r ≲[subp] r ^ (0.4 : ℝ) := by ugrow [he, r_pos, Fixed.small]
  have hm : Ev (|z.re / r| ≤ 1) := by ugrow [hs, r_pos, Fixed.small]
  refine ⟨?_, ?_, .norm_of_le (x := 2 * |z.re / r|) ?_ (by ugrow [hs])⟩
  · exact .norm_of_le (he'.mono fun h => (wave_norm ..).trans_le h) .rfl
  · apply Budget.Bound.norm_of_le _ Budget.Bound.rfl
    filter_upwards [he'] with _ h
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using h
  · filter_upwards [hnp, hm] with _ h hm using drop_angle _ h hm

/-- Scalar stationary term. The real phase starts at cubic order.
Freeze the amplitude and keep only the Gaussian weight. -/
theorem stationary {Φ a : Hy (X → ℂ)}
    (hc : Ev (ContinuousOn Φ (closedBall y (width r))))
    (hn : Ev (∀ x ∈ closedBall y (width r), 0 ≤ (Φ x).im))
    (he : ∀ x : Hy X, Ev (x ∈ closedBall y (width r)) →
      (Φ x).re ≲[subp] (width r) ^ 3)
    (ha : SmoothBox y 1 a) :
    ‖(∫ x in closedBall y (width r), Complex.exp (Complex.I * Φ x / r) * a x) -
      ↑(r ^ 2 * mass r y Φ) * a y‖ ≲[subp] r ^ 2 * r ^ (0.2 : ℝ) := by
  let u : Hy (X → ℂ) := fun x => Complex.exp (Complex.I * Φ x / r) * a x
  let v : Hy (X → ℂ) := fun x => ↑(Real.exp (-(Φ x).im / r)) * a y
  refine Budget.Bound.trans (y := ‖∫ x in closedBall y (width r), u x - v x‖)
    (.norm_ev_eq ?_) ?_
  · filter_upwards [hc, ha.cont, r_pos] with _ hc hc' hr
    have hu : ContinuousOn u (closedBall y (width r)) :=
      (Complex.continuous_exp.comp_continuousOn ((continuousOn_const.mul hc).div_const _)).mul hc'
    have hv : ContinuousOn v (closedBall y (width r)) :=
      ((Complex.continuous_ofReal.comp Real.continuous_exp).comp_continuousOn
        (((Complex.continuous_im.comp_continuousOn hc).neg).div_const _)).mul continuousOn_const
    rw [integral_sub (hu.integrableOn_compact (isCompact_closedBall _ _))
      (hv.integrableOn_compact (isCompact_closedBall _ _))]
    dsimp only [u, v]
    rw [integral_mul_const,
      integral_complex_ofReal, mass, mul_inv_cancel_left₀ (pow_pos hr 2).ne']
  · refine Budget.Bound.norm_setIntegral
      (.of_forall (isCompact_closedBall _ _).measure_lt_top) (fun x hx => ?_)
    have hx' : Ev (0 ≤ (Φ x).im) := by
      filter_upwards [hn, hx] with _ h h' using h x h'
    have hap := ha.change (inside hx)
    have hwidth : width r ≲[subp] r ^ (0.4 : ℝ) := by unfold width; ugrow [Fixed.small, r_pos]
    have hd : Leads (r ^ (0.4 : ℝ)) (u x) (v x) :=
      (wave_lead hx' (he x hx)).mul (hap.mono hwidth)
    have vol : volume.real (closedBall y (width r)) ≲[subp] (2 * width r) ^ 4 :=
      .of_ev_eq (width_pos.mono fun h => ball_volume y h.le)
    refine (vol.mul hd.error).trans ?_
    unfold width
    ugrow [Fixed.small, r_pos]

/-- Gaussian off the core is negligible to all orders. -/
theorem wave_dust {z : Hy ℂ} (hn : Ev (0 ≤ z.im)) (h : r ≺[subp] z.im) :
    Dust (Complex.exp (Complex.I * z / r)) := by
  apply Fixed.all_powers.mpr
  intro n
  apply Budget.Bound.norm_of_le _ Budget.Bound.rfl
  have he : Ev ((n : ℝ) * Real.log r⁻¹ ≤ z.im / r) := by
    ugrow [h, hn, r_pos, log_r_tick.2.2]
  filter_upwards [r_pos, he] with _ hr hi
  rw [Real.log_inv, mul_neg] at hi
  rw [wave_norm, ← Real.le_log_iff_exp_le (pow_pos hr _), Real.log_pow, neg_div]
  exact neg_le.mpr hi

end

/-! ## Signed phases -/

open Metric SmoothBranching.Cc

structure Lens where
  y : X
  φ : Fin 4 → X → ℂ
  ξ : Fin 4 → X
deriving Inhabited

namespace Lens

variable (l : Lens)

/-- Sign one incident phase. -/
def turn (b : Bool) : ℂ →L[ℝ] ℂ :=
  if b then .id .. else -Complex.conjCLE.toContinuousLinearMap

/-- Signed phase. -/
def ψ (S : Slot) (ε : Signs) (x : X) : ℂ :=
  ∑ i ∈ S, turn (ε i) (l.φ i x)

def ν (S : Slot) (ε : Signs) : X := freq (twist ε l.ξ) S

def total := l.ψ Finset.univ plus

def weight (r : ℝ) := mass r l.y l.total

variable (r : ℝ) (S : Slot) (ε : Signs)

theorem ν_plus : l.ν S plus = freq l.ξ S := rfl

theorem plus_eq : l.ψ S plus = ∑ i ∈ S, l.φ i := by
  funext x
  rw [Finset.sum_apply]
  rfl

theorem singleton (i) : l.ψ {i} plus = l.φ i := by
  rw [plus_eq, Finset.sum_singleton]

theorem total_eq : l.total = ∑ i, l.φ i := l.plus_eq _

theorem turn_false (z : ℂ) : turn false z = -star z := rfl
theorem turn_true (z : ℂ) : turn true z = z := rfl

theorem turn_flip (b : Bool) (z : ℂ) : turn (!b) z = -star (turn b z) := by
  cases b <;> simp [turn_true, turn_false]

theorem turn_im (b : Bool) (z : ℂ) : (turn b z).im = z.im := by
  cases b <;> simp [turn_true, turn_false]

theorem im (x : X) : (l.ψ S ε x).im = ∑ i ∈ S, (l.φ i x).im := by
  simp only [ψ, Complex.im_sum, turn_im]

theorem flip : l.ψ S (flipOn S ε) = -star (l.ψ S ε) := by
  funext x
  change _ = -star (l.ψ S ε x)
  simp only [ψ, star_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [flipOn_of_mem hi, turn_flip]

theorem carrier_flip (x) :
    carrier r (l.ψ S (flipOn S ε)) x = star (carrier r (l.ψ S ε) x) := by
  rw [flip]
  change Complex.exp (_ * (-star (l.ψ S ε x)) / _) = star (Complex.exp _)
  simp only [Complex.star_def, ← Complex.exp_conj, map_div₀,
    map_mul, Complex.conj_I, Complex.conj_ofReal, mul_neg, neg_mul]

theorem ψ_mask : l.ψ S (mask S ε) = l.ψ S ε := by
  funext x
  exact Finset.sum_congr rfl fun i hi => by rw [mask_of_mem hi]

theorem carrier_parts {S : Slot} {n : ℕ} {p : Fin n → Slot} (hp : IsPart S p) (x : X) :
    ∏ j, carrier r (l.ψ (p j) (mask (p j) ε)) x = carrier r (l.ψ S ε) x := by
  simp only [ψ_mask, carrier]
  rw [← Complex.exp_sum, ← Finset.sum_div, ← Finset.mul_sum]
  rw [show ∑ j, l.ψ (p j) ε x = l.ψ S ε x from hp.sum_sum _]

end Lens

def Resonates (S : Slot) (ε : Signs) : Prop :=
  S = Finset.univ ∧ ∀ i, ε i = ε 0

/-- Phase estimates for crossing analysis. -/
structure Focused [Zoom] (l : Hy Lens) : Prop where
  smooth (S : Slot) (ε : Signs) : SmoothBox l.y 1 (l.ψ S ε)
  grad (S : Slot) (ε : Signs) :
    Ev (∀ i, pd i (l.ψ S ε) l.y = l.ν S ε i)
  nonneg (S : Slot) (ε : Signs) {x : Hy X} : Inside l.y x →
    Ev (0 ≤ (l.ψ S ε x).im)
  quad {S : Slot} (h : 2 ≤ S.card) (ε : Signs) {x : Hy X} : Inside l.y x →
    (l.ψ S ε x).im ≐[subp] dist x l.y ^ 2
  freq {S : Slot} (ε : Signs) : S.Nonempty → ¬Resonates S ε →
    ‖fderiv ℝ (l.ψ S ε) l.y‖ ≐[subp] 1
  cancel {x : Hy X} : Inside l.y x → (l.total x).re ≲[subp] width r ^ 3

namespace Focused

variable [Zoom] [Early] {l : Hy Lens} (h : Focused l)
include h

theorem positive (S : Slot) (ε : Signs) :
    Ev (∀ x ∈ closedBall l.y (width r), 0 ≤ (l.ψ S ε x).im) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun hx => h.nonneg S ε (inside hx)

theorem weight : l.weight r ≐[subp] 1 :=
  mass_bound (h.smooth _ _).cont (h.positive _ _) fun x hx =>
    h.quad (by decide) _ (inside hx)

variable {S : Slot} {x : Hy X}

theorem carrier_bound (S : Slot) (ε : Signs) (hx : Inside l.y x) :
    ‖carrier r (l.ψ S ε) x‖ ≲[subp] 1 := by
  refine .norm_of_le ?_ .rfl
  filter_upwards [h.nonneg S ε hx, r_pos] with _ hn hr
  rw [norm_carrier]
  exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hn) hr.le)

theorem edge (hS : 2 ≤ S.card) (ε : Signs) (hx : Inside l.y x)
    (he : Ev (width r / 2 ≤ dist x l.y)) :
    r ≺[subp] (l.ψ S ε x).im := by
  ugrow [h.quad hS ε hx, he, width_pos, root_smaller, r_pos]

theorem carrier_edge (hS : 2 ≤ S.card) (ε : Signs) (hx : Inside l.y x)
    (he : Ev (width r / 2 ≤ dist x l.y)) :
    Dust (carrier r (l.ψ S ε) x) :=
  wave_dust (h.nonneg _ _ hx) (h.edge hS _ hx he)

end Focused

/-!
## Crossing phase estimates from sounding inputs

* Any two different lanes have subpower-separated velocities. Thus
their two transverse Gaussians localize to the crossing point in all
four dimensions.
* Balanced frequency and matched real Hessians make the real total
phase cubic there.
-/

variable {n : ℕ}

def Choir.lens (c : Choir n) (a : Fin n) : Lens :=
  { y := c.stage.event a, φ := fun i => c.φ i a, ξ := c.ξ a }

namespace Lens

/-- The exact phase jets at the event, with balanced real Hessians. -/
structure Matched (l : Lens) : Prop where
  cd (i : Fin 4) : ContDiffAt ℝ 2 (l.φ i) l.y
  value (i : Fin 4) : l.φ i l.y = 0
  grad (i j : Fin 4) : pd j (l.φ i) l.y = l.ξ i j
  balanced : ∑ i, l.ξ i = 0
  hessian (v w : X) : ∑ i, (fderiv ℝ (fderiv ℝ (l.φ i)) l.y v w).re = 0

namespace Matched

variable {l : Lens} (h : Matched l) (S : Slot) (ε : Signs)
include h

theorem cd_ψ : ContDiffAt ℝ 2 (l.ψ S ε) l.y :=
  ContDiffAt.sum fun i _ => (turn _).contDiff.comp_contDiffAt _ (h.cd i)

theorem zero : l.ψ S ε l.y = 0 := by simp [ψ, h.value]

theorem signed (j) : pd j (l.ψ S ε) l.y = l.ν S ε j := by
  have hd i := (h.cd i).differentiableAt (by norm_num)
  have ht i := (turn (ε i)).differentiableAt.comp l.y (hd i)
  refine (pd_fun_sum (u := S) (fun i _ => ht i)).trans ?_
  rw [ν, freq, Finset.sum_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Function.comp_def, pd_clm_comp _ (hd i), h.grad]
  cases e : ε i <;> simp [turn_true, turn_false, twist, e]

theorem lower : ‖l.ν S ε‖ ≤ ‖fderiv ℝ (l.ψ S ε) l.y‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  rw [← Complex.norm_real, ← h.signed]
  exact norm_pd_le _ _ _

theorem im_flat :
    ∀ k < 2, iteratedFDeriv ℝ k (Complex.imCLM ∘ l.ψ S ε) l.y = 0 := by
  intro k hk
  rw [Complex.imCLM.iteratedFDeriv_comp_left (h.cd_ψ S ε) (by exact_mod_cast hk.le)]
  refine ContinuousMultilinearMap.ext fun v => ?_
  change ((iteratedFDeriv ℝ k (l.ψ S ε) l.y) v).im = 0
  interval_cases k
  · simp [h.zero]
  · rw [iteratedFDeriv_one_apply, fderiv_apply_eq_sum_pd]
    simp [h.signed]

theorem re_flat :
    ∀ k < 3, iteratedFDeriv ℝ k (Complex.reCLM ∘ l.total) l.y = 0 := by
  unfold total
  intro k hk
  rw [Complex.reCLM.iteratedFDeriv_comp_left (h.cd_ψ _ _) (by exact_mod_cast Nat.lt_succ_iff.mp hk)]
  refine ContinuousMultilinearMap.ext fun v => ?_
  change ((iteratedFDeriv ℝ k (l.ψ Finset.univ plus) l.y) v).re = 0
  interval_cases k
  · simp [h.zero]
  · rw [iteratedFDeriv_one_apply, fderiv_apply_eq_sum_pd]
    simp only [h.signed, ν_plus, freq, h.balanced]
    simp
  · rw [plus_eq, iteratedFDeriv_sum_apply (fun i _ => h.cd i)]
    simpa [sum_apply, iteratedFDeriv_two_apply] using h.hessian (v 0) (v 1)

end Matched
end Lens

variable [Zoom] [Early]

theorem SmoothBox.flat {x y : Hy X} (k : ℕ) {f : Hy (X → ℝ)} (h : SmoothBox y 1 f)
    (hf : Ev (∀ i < k, iteratedFDeriv ℝ i f y = 0)) (hx : Inside y x) :
    f x ≲[subp] dist x y ^ k := by
  have hd := box_dist hx
  simp only [dist_eq_norm] at hd ⊢
  have he := jetAt_flat_segment (j := 0) hf
    (fun z hz => h (show Inside y z from by
      filter_upwards [center (y := y), hx, hz] with _ hy hx hz
        using (convex_closedBall ..).segment_subset hy hx hz) k)
    (by ugrow [hd, width_small]) (.of_forall (Nat.zero_le k))
  ugrow [he.val]

theorem margin :
    Ev (3 * width r < r ^ (0.45 : ℝ)) := by
  unfold width
  ugrow [Fixed.small, r_pos]

namespace Sounding

variable {b : Hy BackgroundE} {P : Hy ℝ} {c : Hy (Choir n)}
  (h : Sounding b P c) (a : Fin n) {x : Hy X}

include h

theorem tube (i) (hx : Inside (c.lens a).y x) : Ev (x ∈ (c.stage.lane i a).tube r) := by
  filter_upwards [h.active.arranged, hx, margin] with _ harr hx hm
  exact (harr.crossing i a (lt_of_le_of_lt hx hm)).1

local notation "ℓ" => c.lens a

theorem lane_smooth (i) : SmoothBox (ℓ).y 1 ((ℓ).φ i) :=
  fun _ hx => (h.prepared i a).phase.slow (h.tube a i hx)

theorem smooth_phase (S : Slot) (ε : Signs) : SmoothBox (ℓ).y 1 ((ℓ).ψ S ε) :=
  fun _ hx => AllJetAt.sum fun i _ => (h.lane_smooth a i hx).map _

theorem matched : Ev (ℓ).Matched := by
  have he : Ev (∀ i, ContDiffAt ℝ 2 ((ℓ).φ i) (ℓ).y ∧
      (ℓ).φ i (ℓ).y = 0 ∧ (∀ j, pd j ((ℓ).φ i) (ℓ).y = (ℓ).ξ i j) ∧
      ∀ v w, (fderiv ℝ (fderiv ℝ ((ℓ).φ i)) (ℓ).y v w).re =
        (ℓ).ξ i ⬝ᵥ Coord.christApply b.metric (ℓ).y v w) := by
    refine eventually_all.mpr fun i => ?_
    have hp := (h.prepared i a).phase
    filter_upwards [(h.lane_smooth a i center 2).cd, hp.ray, hp.real, h.active.arranged,
      (h.active.base i a).event_mem] with _ hc hr hess harr ht
    specialize hr _ ht
    rw [harr.at_event] at hr hess
    exact ⟨hc, hr.1, hr.2, hess⟩
  filter_upwards [he, (h.law a).balance] with _ hi hb
  refine ⟨fun i => (hi i).1, fun i => (hi i).2.1, fun i => (hi i).2.2.1, hb, fun v w => ?_⟩
  change ∑ i, (ℓ).ξ i = 0 at hb
  simp only [fun i => (hi i).2.2.2, ← sum_dotProduct, hb, zero_dotProduct]

theorem lane_pos (hx : Inside (ℓ).y x) : Ev (∀ i, 0 ≤ ((ℓ).φ i x).im) := by
  refine eventually_all.mpr fun i => ?_
  filter_upwards [h.tube a i hx, (h.prepared i a).phase.pos] with _ hx hp using hp x hx

variable {S : Slot}

theorem pos (S : Slot) (ε : Signs) (hx : Inside (ℓ).y x) :
    Ev (0 ≤ ((ℓ).ψ S ε x).im) := by
  filter_upwards [h.lane_pos a hx] with _ hp
  rw [Lens.im]
  exact Finset.sum_nonneg (fun i _ => hp i)

theorem upper (S : Slot) (ε : Signs) (hx : Inside (ℓ).y x) :
    ((ℓ).ψ S ε x).im ≲[subp] dist x (ℓ).y ^ 2 :=
  SmoothBox.flat 2 (f := Complex.imCLM ∘ (ℓ).ψ S ε)
    (fun _ hx => (h.smooth_phase a S ε hx).map _)
    ((h.matched a).mono fun hm => hm.im_flat S ε) hx

/-! ### Transversality -/

theorem lane_dist {i} (hi : i ∈ S) (ε : Signs) (hx : Inside (ℓ).y x) :
    ‖x - (c.stage.lane i a).z (x 0)‖ ≲[subp] Real.sqrt ((ℓ).ψ S ε x).im := by
  have hle : Ev (0 ≤ (c.φ i a x).im ∧ (c.φ i a x).im ≤ ((ℓ).ψ S ε x).im) := by
    filter_upwards [h.lane_pos a hx] with _ hp
    rw [Lens.im]
    exact ⟨hp i, Finset.single_le_sum (fun j _ => hp j) hi⟩
  have hd := (h.prepared i a).phase.lower (h.tube a i hx)
  simp only [dist_eq_norm] at hd
  ugrow [hd, hle]

local notation "velocity" => fun i => rayVel (body (c.u b a)) (c.ξ a i)

private theorem at_center (i) :
    Ev ((c.stage.lane i a).z ((ℓ).y 0) = (ℓ).y ∧
      HasDerivAt (c.stage.lane i a).z (velocity i) ((ℓ).y 0)) := by
  have hl := h.active.base i a
  filter_upwards [h.active.arranged, hl.ray, hl.event_mem] with _ harr hr ht
  have he : (c.stage.lane i a).z (c.stage.lane i a).event = (ℓ).y := harr.at_event i a
  have ht' := (hr _ ht).time
  have hv := (hr _ ht).pos
  rw [he] at ht' hv
  rw [ht']
  exact ⟨he, hv⟩

private theorem vel_bound (i) : ‖velocity i‖ ≲[subp] 1 := by
  have hj := (h.active.base i a).z ((h.tube a i center).mono fun ht => ht.1)
  have he : Ev (velocity i = fderiv ℝ (c.stage.lane i a).z ((ℓ).y 0) 1) :=
    (h.at_center a i).mono fun ht => (fderiv_apply_one_eq_deriv.trans ht.2.deriv).symm
  vgrow! [he, hj.fderiv.val]

private theorem defect {i} (hi : i ∈ S) (ε : Signs) (hx : Inside (ℓ).y x) :
    ‖(x - (ℓ).y) - (x 0 - (ℓ).y 0) • velocity i‖ ≲[subp]
      Real.sqrt ((ℓ).ψ S ε x).im + (x 0 - (ℓ).y 0) ^ 2 := by
  let z : Hy (ℝ → X) := (c.stage.lane i a).z
  have hz : ‖z (x 0) - (ℓ).y - (x 0 - (ℓ).y 0) • velocity i‖ ≲[subp]
      ‖x 0 - (ℓ).y 0‖ ^ 2 := by
    refine Budget.Bound.trans ?_
      (square_segment (x := (ℓ).y 0) (y := x 0) (f := z)
        (fun t ht => (h.active.base i a).z ?_ 2))
    · apply Budget.Bound.norm_ev_eq
      filter_upwards [h.at_center a i] with _ hc
      dsimp only [z]
      rw [hc.1, hc.2.hasFDerivAt.fderiv]
      rfl
    · filter_upwards [h.tube a i center, h.tube a i hx, ht] with _ hy hx ht
      exact (convex_Ioo ..).segment_subset hy.1 hx.1 ht
  have hd : ‖x - z (x 0)‖ ≲[subp] Real.sqrt ((ℓ).ψ S ε x).im := h.lane_dist a hi ε hx
  have he : Ev ((x - (ℓ).y) - (x 0 - (ℓ).y 0) • velocity i =
      (x - z (x 0)) + (z (x 0) - (ℓ).y - (x 0 - (ℓ).y 0) • velocity i)) :=
    .of_forall (by intro; abel)
  vgrow [hz, hd, he]

omit [Zoom.Early] h in
private theorem transverse {t D : Hy ℝ} {v w u : Hy X}
    (hv : ‖v‖ ≲[subp] 1) (hne : ‖v - w‖ ≐[subp] 1)
    (h₁ : ‖u - t • v‖ ≲[subp] Real.sqrt D + t ^ 2)
    (h₂ : ‖u - t • w‖ ≲[subp] Real.sqrt D + t ^ 2) (ht : t ≺[subp] 1) :
    ‖u‖ ^ 2 ≲[subp] D := by
  have he : Ev (t • (v - w) = (u - t • w) - (u - t • v)) :=
    .of_forall (by intro; rw [smul_sub, sub_sub_sub_cancel_left])
  have hd : t ≲[subp] Real.sqrt D := by vgrow [he, h₁, h₂, hne, ht]
  vgrow! [hd, h₁, ht, hv]

theorem lower (hS : 2 ≤ S.card) (ε : Signs) (hx : Inside (ℓ).y x) :
    dist x (ℓ).y ^ 2 ≲[subp] ((ℓ).ψ S ε x).im := by
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hS
  simp only [dist_eq_norm]
  refine transverse (h.vel_bound a i) ((h.law a).velocity hij)
    (h.defect a hi ε hx) (h.defect a hj ε hx) ?_
  have he : Ev (|x 0 - (ℓ).y 0| ≤ dist x (ℓ).y) :=
    .of_forall (by intro; rw [dist_eq_norm]; exact norm_le_pi_norm (x - (ℓ).y) 0)
  ugrow [he, box_dist hx, width_small]

theorem focused : Focused ℓ where
  smooth := h.smooth_phase a
  grad S ε := (h.matched a).mono fun hm => hm.signed S ε
  nonneg S ε _ := h.pos a S ε
  quad hS ε _ hx := ⟨h.upper a _ ε hx, h.lower a hS ε hx⟩
  freq {S} ε hs he := by
    refine ⟨(h.smooth_phase a S ε center).fderiv.val,
      ((h.law a).nonstationary ε hs he).2.trans ?_⟩
    exact .norm_of_le ((h.matched a).mono fun hm => hm.lower S ε) .rfl
  cancel hx := by
    refine (SmoothBox.flat 3 (f := Complex.reCLM ∘ (ℓ).total)
      (fun _ hx => (h.smooth_phase a _ _ hx).map _)
      ((h.matched a).mono fun hm => hm.re_flat) hx).trans ?_
    ugrow [box_dist hx]

theorem kept : Probe.Gaussian.Kept (c.u b a) Good :=
  (h.active.base 0 a).kept_u (h.tube a 0 center)

end Sounding

omit [Zoom] [Zoom.Early] in
theorem gain_weight (c : Choir n) (r : ℝ) (b : BackgroundE) (a : Fin n) :
    c.gain r b a = 2 * (c.lens a).weight r * flux (c.u b a) ^ 2 := by
  rw [Lens.weight, Lens.total_eq]
  rfl

theorem Sounding.gain {b : Hy BackgroundE} {P : Hy ℝ} {c : Hy (Choir n)}
    (h : Sounding b P c) (a : Fin n) : c.gain r b a ≐[subp] 1 := by
  have hf : flux (c.u b a) ≐[mac] 1 :=
    kept_lower (h.kept a) (fun x hx => (flux_cd (n := 0) contDiffAt_id hx).continuousAt)
      (fun _ hx => (flux_pos hx).ne')
  simp only [gain_weight]
  ugrow [mac_subp, hf, (h.focused a).weight]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Cross
