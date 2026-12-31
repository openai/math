module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RigMSpacesBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.API

/-!
# Atom wave estimates (interface)

Some mixed norm and measure utilities; the interface `WaveAPI` (Mf3,4)
including shell geometry hypotheses. Also defines the mask-localized shell
envelope `Shield` needed of the approximate solution (Me3.1).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Spaces

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix Ultra.Grow

open MeasureTheory Set Micro Cyl Gauge Ultra Zoom
open scoped ContDiff Matrix Matrix.Norms.Elementwise

sb_fix_matrix

abbrev qvol : Measure ℝ := volume.restrict (Icc 0 1)

variable {n : ℕ}

lemma tvol_finite : IsFiniteMeasure (tvol (n := n)) := ⟨by unfold tvol; rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩

attribute [local instance] tvol_finite

lemma volume_tx : MeasurePreserving (txCLE n) (volume.prod volume) volume := by
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm _
  have e : ⇑(txCLE n) =
      ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm := by
    ext z i
    change Fin.cons (α := fun _ => ℝ) z.1 z.2 i = Fin.insertNth (α := fun _ => ℝ) 0 z.1 z.2 i
    simp
  rw [e]
  exact h

lemma tvol_tx : MeasurePreserving (txCLE n) (qvol.prod tvol) tvol := by
  have e : txCLE n ⁻¹' Icc 0 1 = Icc 0 1 ×ˢ Icc 0 1 := by
    ext z
    constructor
    · rintro ⟨h,g⟩
      exact ⟨⟨h 0, g 0⟩, fun i => h i.succ, fun i => g i.succ⟩
    · rintro ⟨⟨h,g⟩, h', g'⟩
      constructor <;> intro i <;> cases i using Fin.cases
      · exact h
      · exact h' _
      · exact g
      · exact g' _
  unfold qvol tvol
  rw [Measure.prod_restrict, ← e]
  exact volume_tx.restrict_preimage measurableSet_Icc

variable {E : Type} [NormedAddCommGroup E]

lemma integral_tx [NormedSpace ℝ E] {f : V (n+1) → E} (hf : Integrable f tvol) :
    (∫ y, f y ∂tvol) = ∫ t, (∫ x, f (tx t x) ∂tvol) ∂qvol := by
  rw [← tvol_tx.integral_comp (txCLE n).toHomeomorph.measurableEmbedding f]
  exact integral_prod _ ((tvol_tx.integrable_comp hf.aestronglyMeasurable).mpr hf)

lemma gbound_tx {R : Hy ℝ → Hy ℝ → Prop} {p : OneTwo} {A : Hy ℝ} {u : Hy (V (n+1) → E)} :
    GBound R (L p tvol) u A ↔
      GBound R (L p (qvol.prod tvol)) (u ∘ txCLE n) A := by
  constructor
  · intro h
    exact h.lmap (.of_forall tvol_tx.measurable.aemeasurable) (.of_forall tvol_tx.map_eq.le)
  · intro h
    have he : MeasurePreserving (txCLE n).symm tvol (qvol.prod tvol) :=
      MeasurePreserving.symm (txCLE n).toHomeomorph.toMeasurableEquiv tvol_tx
    refine (h.lmap (.of_forall he.measurable.aemeasurable) (.of_forall he.map_eq.le)).congr ?_
    exact .of_forall (funext fun y => by rw [Function.comp_apply, (txCLE n).apply_symm_apply])

/-! ### Slice maximum (unit spatial cube) -/

def sliceMax (f : V (n+1) → E) (q : ℝ) : ℝ :=
  sSup ((fun x => ‖f (tx q x)‖) '' Icc 0 1)

variable {f g : V (n+1) → E}

lemma continuous_sliceMax (hf : Continuous f) : Continuous (sliceMax f) :=
  isCompact_Icc.continuous_sSup (hf.comp (txCLE n).continuous).norm

lemma sliceMax_attains (hf : Continuous f) (q : ℝ) :
    ∃ x ∈ Icc 0 1, ‖f (tx q x)‖ = sliceMax f q := by
  have h : Continuous (fun x => ‖f (tx q x)‖) :=
    (hf.comp ((txCLE n).continuous.comp (continuous_const.prodMk continuous_id))).norm
  exact (isCompact_Icc.image h).sSup_mem ((nonempty_Icc.mpr zero_le_one).image _)

lemma sliceMax_nonneg (hf : Continuous f) (q : ℝ) : 0 ≤ sliceMax f q := by
  obtain ⟨x, _, e⟩ := sliceMax_attains hf q
  rw [← e]; exact norm_nonneg _

lemma le_sliceMax_cube (hf : Continuous f) (q : ℝ) {x : V n} (hx : x ∈ Icc 0 1) :
    ‖f (tx q x)‖ ≤ sliceMax f q := by
  have h : Continuous (fun x => ‖f (tx q x)‖) :=
    (hf.comp ((txCLE n).continuous.comp (continuous_const.prodMk continuous_id))).norm
  exact le_csSup (isCompact_Icc.image h).bddAbove ⟨x, hx, rfl⟩

lemma sliceMax_le {q t : ℝ} (h : ∀ x ∈ Icc 0 1, ‖f (tx q x)‖ ≤ t) :
    sliceMax f q ≤ t :=
  csSup_le ((nonempty_Icc.mpr zero_le_one).image _) (by rintro _ ⟨x,hx,rfl⟩; exact h x hx)

lemma le_sliceMax (hf : Continuous f) (hp : TPer f) (z : V (n+1)) :
    ‖f z‖ ≤ sliceMax f (z 0) := by
  let x : V n := fun i => Int.fract (z i.succ)
  let k : Λ (n+1) := Fin.cons 0 fun i => ⌊z i.succ⌋
  have e : tx (z 0) x + grid k = z := by
    ext i
    cases i using Fin.cases
    · simp [grid, k]
    · simp [grid, k, x]
  rw [← show f (tx (z 0) x) = f z by rw [← hp _ k, e]]
  exact le_sliceMax_cube hf _ ⟨fun _ => Int.fract_nonneg _, fun _ => (Int.fract_lt_one _).le⟩

lemma sliceMax_periodic (hp : TPer f) : Function.Periodic (sliceMax f) 1 := by
  intro q
  have e (x) : tx (q+1) x = tx q x + grid (Fin.cons 1 (0 : Λ n)) := by
    ext i
    cases i using Fin.cases <;> simp [grid]
  simp only [sliceMax, e, hp _ _]

lemma sliceMax_mem (hf : Continuous f) : (L2 qvol).mem (sliceMax f) :=
  ⟨_, .lof_integrable_sq
    (((continuous_sliceMax hf).norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc)⟩

lemma sliceMax_add (hf : Continuous f) (hg : Continuous g) (q : ℝ) :
    sliceMax (f + g) q ≤ sliceMax f q + sliceMax g q :=
  sliceMax_le fun _ hx => (norm_add_le ..).trans
    (add_le_add (le_sliceMax_cube hf _ hx) (le_sliceMax_cube hg _ hx))

lemma sliceMax_smul [NormedSpace ℝ E] (c : ℝ) (hf : Continuous f) :
    sliceMax (c • f) = |c| • sliceMax f := by
  funext q
  apply le_antisymm
  · exact sliceMax_le fun x hx => by
      rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (le_sliceMax_cube hf _ hx) (abs_nonneg _)
  · obtain ⟨x,hx,e⟩ := sliceMax_attains hf q
    simpa only [Pi.smul_apply, smul_eq_mul, norm_smul, Real.norm_eq_abs, e] using
      le_sliceMax_cube (hf.const_smul c) q hx

lemma qvol_prob : IsProbabilityMeasure qvol :=
  ⟨by simp [qvol]⟩

attribute [local instance] qvol_prob

lemma admits_str [NormedSpace ℝ E] :
    Admits (fun f : V 4 → E => (L2 qvol).norm (sliceMax f)) where
  nonneg _ := L_valid.norm_nonneg _
  add hf hg := by
    refine L_valid.norm_le ((L_valid.self (sliceMax_mem hf.2)).lpair
      (L_valid.self (sliceMax_mem hg.2)) ?_)
    intro q
    rw [Real.norm_of_nonneg (sliceMax_nonneg (hf.2.add hg.2) _)]
    exact (sliceMax_add hf.2 hg.2 q).trans (add_le_add (le_abs_self _) (le_abs_self _))
  smul c hf := by
    rw [sliceMax_smul c hf.2, L_valid.norm_smul _ (sliceMax_mem hf.2), abs_abs]
  bound := by
    refine ⟨1, zero_le_one, ?_⟩
    intro u _ hu r h
    apply L_valid.norm_le
    rw [← show (OneTwo.root .two (qvol.real univ)) = 1 from by simp [OneTwo.root]]
    exact .lbound ((norm_nonneg _).trans (h 0)) (.of_forall fun q => by
      rw [Real.norm_of_nonneg (sliceMax_nonneg hu _)]; exact sliceMax_le fun _ _ => h _)

/-! ## Shell hypotheses -/

section

variable [Zoom]

/-- Two-width thickness hypothesis. Typical use:
* `B = poly` for a single shell (width d, radius R) or
  shell intersections (widths d,R).
* `B = subp` for a union of shells (width d, radius R). -/
structure Thin (B : Budget) (d R : Hy ℝ) (A : Hy (Set (V 4))) : Prop where
  meas : Ev (MeasurableSet A)
  sub : Ev (A ⊆ ringSet)
  sizes : Ev (0 < d) ∧ Ev (0 < R) ∧ d ≲[B] R ∧ R ≲[B] 1
  vol : volume.real A ≲[poly] d * R
  localVol (x : Hy (V 4)) (l : Hy ℝ) : Ev (0 < l) → l ≺[poly] 1 →
    volume.real (A ∩ Metric.closedBall x l) ≲[B] min d l * min R l * l^2

/-- Time-space thickening. -/
def fatten (A : Set (V 4)) (l δ : ℝ) : Set (V 4) :=
  {y | ∃ x ∈ A, |x 0 - y 0| < l ∧ dist (sp x) (sp y) < δ}

def times (A : Set (V 4)) : Set ℝ := (fun x => x 0) '' A

/-- Times of encounter with A along a ray. -/
def visits (A : Set (V 4)) (g : Coeff) (s : ℝ) (e : Bichar.Phase) (t : ℝ) : Set ℝ :=
  {q ∈ Icc s t | tx q (Bichar.ray g s e q).1 ∈ A}

/-- Geometry hypothesis on a shell family, including ray occupancy for
inverse-polynomial spatial enlargement. Here g is the torus metric. -/
structure IsShell (g : Hy Coeff) (d R : Hy ℝ) (A : Hy (Set (V 4))) : Prop
    extends Thin subp d R A where
  occupancy : ∃ δ τ : Hy ℝ, Ev (0 < δ) ∧ Ev (0 < τ) ∧ 1 ≲[poly] δ ∧ 1 ≲[subp] τ ∧
    ∀ l : Hy ℝ, Ev (0 < l) → l ≺[poly] 1 →
      volume.real (times (fatten A l δ)) ≲[poly] R+l ∧
      ∀ (s : Hy ℝ) (e : Hy Bichar.Phase) (t : Hy ℝ),
        Ev (s ≤ t) → Ev (t-s ≤ τ) → Ev (Bichar.Lives g s e t) →
          volume.real (visits (fatten A l δ) g s e t) ≲[subp] R+l

/-- Near every point of A there is a temporal function, of size O(R) on A.
All costs (inverse localization radius included) polynomial. Used also
for codimension two. Here g is the torus metric. -/
def TimeSlab (g : Hy Coeff) (R : Hy ℝ) (A : Hy (Set (V 4))) : Prop :=
  ∀ x : Hy (V 4), Ev (x ∈ A) →
    ∃ (δ : Hy ℝ) (f : Hy (V 4 → ℝ)), Ev (0 < δ) ∧ 1 ≲[poly] δ ∧
      ∀ y : Hy (V 4), Ev (dist x y < δ) →
        Ev (ContDiffAt ℝ 1 f y) ∧
        ‖grad f y‖ ≲[poly] 1 ∧
        Ev (bil (g y)⁻¹ (grad f y) (grad f y) < 0) ∧
        1 ≲[poly] bil (g y)⁻¹ (grad f y) (grad f y) ∧
        Ev (((g y)⁻¹ *ᵥ grad f y) 0 < 0) ∧
        (Ev (y ∈ A) → f y ≲[poly] R)

variable {d R : Hy ℝ} {A : Hy (Set (V 4))}

lemma Thin.budget {B B' : Budget} (h : Thin B d R A) (hb : B ≤ B') :
    Thin B' d R A :=
  ⟨h.meas, h.sub, ⟨h.sizes.1, h.sizes.2.1, h.sizes.2.2.1.mono hb, h.sizes.2.2.2.mono hb⟩,
    h.vol, fun x l hl hp => (h.localVol x l hl hp).mono hb⟩

lemma Thin.shell {q : Hy ℝ} (h : Thin subp d R A) (g : Hy Coeff)
    (ht : ∀ x : Hy (V 4), Ev (x ∈ A) → x 0 - q ≲[subp] R) :
    IsShell g d R A := by
  refine ⟨h, 1, 1, .of_forall one_pos, .of_forall one_pos, .refl _, .refl _, ?_⟩
  obtain ⟨C, hc, hp, ht⟩ := subp.uniform (· ∈ A) (fun x => x 0 - q) (fun _ => R) ht
  intro l hl _
  have bound (U : Hy (Set ℝ)) (hu : Ev (U ⊆ times (fatten A l 1))) :
      volume.real U ≲[subp] R+l := by
    have hb : Ev (volume.real U ≤ 2 * (C*R+l)) := by
      filter_upwards [hu, ht, h.sizes.2.1, hl, hp] with i hu ht hr hl hp
      have hpos := add_pos (mul_pos hp hr) hl
      rw [← Real.volume_real_closedBall hpos.le (a := q)]
      refine measureReal_mono ?_ (isCompact_closedBall ..).measure_lt_top.ne
      rintro t hmem
      obtain ⟨y, ⟨x, hx, hxy, _⟩, rfl⟩ := hu hmem
      rw [Metric.mem_closedBall, dist_comm]
      apply (dist_triangle q (x 0) (y 0)).trans
      rw [dist_comm q, Real.dist_eq, Real.dist_eq]
      rw [abs_of_pos hr] at ht
      exact add_le_add (ht _ hx) hxy.le
    have hn : Ev (0 ≤ volume.real U) := .of_forall measureReal_nonneg
    ugrow [hn, hb, subp.bound_one.mpr hc, h.sizes.2.1, hl]
  refine ⟨(bound (times (fatten A l 1)) (.of_forall (fun h => h))).mono subp_poly, ?_⟩
  exact fun _ _ _ _ _ _ => bound _ (.of_forall (fun h => ⟨_, h.2, rfl⟩))

end

/-! ## Hypothesis on background perturbations (cf. Me3.1 iv) -/

/-- Shell data. -/
structure ShellData where
  d : ℝ
  R : ℝ
  A : Set (V 4)
deriving Inhabited

section

variable [NormedSpace ℝ E]

/-- Bounded differentiability through standard orders. -/
def Fine (u : Hy (V 4 → E)) : Prop :=
  ∀ n : ℕ, Ev ((cdGauge n).mem u)

variable [Zoom] [Depth]

/-- Envelopes for a perturbation on each working compact set and recentered
annulus: its derivatives fit inside a finite union of shells. The amplitude
per shell times (one plus the) number of shells costs `θ`.

`g` is the cylinder norm metric. `h` typically the difference between the
approximate solution and the norm metric (in the metric component). -/
def Shield (g : Hy Coeff) (h : Hy (V 4 → E)) (θ : Hy ℝ) : Prop :=
  ∀ K : Set (V 4), IsCompact K → K ⊆ interior ringSet → ∀ j : Hy ℤ,
    ∃ (a : Hy ℝ) (S : Hy (Finset ShellData)),
      a * (1 + (S.card : ℝ)) ≲[subp] θ ∧
      (∀ s : Hy ShellData, Ev (s ∈ S) →
        IsShell (torMet g j) s.d s.R s.A ∧ r ≲[subp] s.d) ∧
      ∀ (x : Hy (V 4)), Ev (x ∈ K) → ∀ n : ℕ,
        Ev (jnorm n (recenter j h) x ≠ 0) →
          ∃ s : Hy ShellData, Ev (s ∈ S) ∧ Ev (x ∈ s.A) ∧
            jnorm n (recenter j h) x ≲[subp] a*r / (s.R * s.d ^ n)

variable {g : Hy Coeff} {h : Hy (V 4 → E)} {θ θ' : Hy ℝ}

lemma Shield.mono (hs : Shield g h θ) (ht : θ ≲[subp] θ') :
    Shield g h θ' := by
  intro K hc hk j
  obtain ⟨a,S,ha,H⟩ := hs K hc hk j
  exact ⟨a,S,ha.trans ht,H⟩

lemma Shield.bound [Early] [Slow] (hs : Shield g h θ)
    {K : Set (V 4)} (hc : IsCompact K) (hk : K ⊆ interior ringSet)
    (j : Hy ℤ) {x : Hy (V 4)} (hx : Ev (x ∈ K)) (n : ℕ) :
    jnorm n (recenter j h) x ≲[subp] θ / r^n := by
  obtain ⟨a,S,ha,hS,he⟩ := hs K hc hk j
  by_cases h0 : Ev (jnorm n (recenter j h) x = 0)
  · ugrow [h0]
  obtain ⟨s,hs,_,he⟩ := he x hx n (ev_not.mpr h0)
  obtain ⟨hs,hd⟩ := hS s hs
  have hcard : Ev (0 ≤ (S.card : ℝ)) := .of_forall (Nat.cast_nonneg _)
  obtain ⟨hdp,hRp,g,_⟩ := hs.sizes
  ugrow [r_pos, ha, hcard, he, hd, hdp, hRp, g, hd.pow n,
    show Ev (0 < r^n) from r_pos.mono fun e => pow_pos e _,
    show Ev (0 < s.d^n) from hdp.mono fun e => pow_pos e _]

end

/-! ## Wave estimates interface -/

/-- Wave trace through one derivative, also for uses outside Rig M.
`grad` lists spacetime partials. -/
class WaveEnergyAPI : Prop where
  trace {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {g : Hy Coeff} {z : Hy (V 4 → E)} {A F : Hy ℝ} {B : Budget} {n : ℕ}
      (hb : Budget.level n ≤ B)
      {K : Hy (Set (Mat 4 4))}
      (hK : Std n K) (hr : Ev (IsCompact K ∧ (∀ G ∈ K, Sliced G) ∧ ∀ x, g x ∈ K))
      (ha : Ev (TPer g⁻¹)) (hac : Ev (ContDiff ℝ 1 g⁻¹))
      (ha1 : ∀ (i : Fin 4) (x : Hy (V 4)), ‖pd i g⁻¹ x‖ ≲[B] 1)
      (hp : Ev (TPer z)) (hc : Ev (ContDiff ℝ 2 z))
      (h : grad z ≲g[B, L2 tvol] A) (hw : wave g⁻¹ z ≲g[B, L2 tvol] F)
      (q : Hy ℝ) :
      (fun x => grad z (tx q x)) ≲g[B, L2 tvol] √(|A| * (|A| + |F|))

local notation "mu(" A ")" => volume.restrict A

structure WaveEst [Zoom] (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (g : Hy Coeff) (k : Hy ℝ) (z : Hy (V 4 → E)) (P : Hy ℝ) : Prop where

  slice (q : Hy ℝ) :
    (fun x => z (tx q x)) ≲g[subp, L2 tvol] P / √k
  sup (x : Hy (V 4)) : ‖z x‖ ≲[subp] P * k
  str : sliceMax z ≲g[subp, L2 qvol] P * √k * logFee k
  shell {d R : Hy ℝ} {A : Hy (Set (V 4))} (hs : IsShell g d R A) :
    z ≲g[poly, L2 mu(A)] P * √(R * min d k⁻¹)
  shell_high {d R : Hy ℝ} {A : Hy (Set (V 4))} (hs : IsShell g d R A) (hk : 1 ≺[poly] k) :
    z ≲g[subp, L2 mu(A)] P * √(R * min d k⁻¹)
  slab {d R : Hy ℝ} {A : Hy (Set (V 4))} (hv : Thin poly d R A) (ht : TimeSlab g R A) :
    z ≲g[poly, L2 mu(A)] P * √(R * min d k⁻¹)

class WaveAPI : Prop where
  est [Zoom] [Early]
      {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {g : Hy Coeff} (hg : GoodTor g) {C : ℝ} (hC : 1 ≤ C)
      {k m P : Hy ℝ} {z : Hy (V 4 → E)} (hz : AtomBd g⁻¹ C k m z P) :
      WaveEst E g k z P

  /-- Two accompanying estimates (no wave structure needed).
  One half derivative pays a codim-1 trace. -/
  thin_half [Zoom] [Early]
      {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {C : ℝ} (hC : 1 ≤ C) {k P : Hy ℝ} {z : Hy (V 4 → E)} (hk : Ev (1 ≤ k))
      (hz : Ev (Band C k z)) (h : z ≲g[poly, L2 tvol] P / √k)
      {d R : Hy ℝ} {A : Hy (Set (V 4))} (hv : Thin poly d R A) :
      z ≲g[poly, L2 mu(A)] P * √d

  /-- Weighted squared integral based on average weight on balls. -/
  local_l2 [Zoom] [Early]
      {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {C : ℝ} (hC : 1 ≤ C) {B : Budget} (hb : subp ≤ B)
      {k P M : Hy ℝ} {z : Hy (V 4 → E)} (hk : Ev (1 ≤ k))
      (hz : Ev (Band C k z)) (h : z ≲g[B, L2 tvol] P)
      {w : Hy (V 4 → ℝ)}
      (hs : Ev (Function.support w ⊆ Metric.closedBall 0 2))
      (hw : Ev (Integrable w volume))
      (hm : ∀ x : Hy (V 4), (∫ y in Metric.closedBall x k⁻¹, |w y|) ≲[B] M/k^4) :
      (∫ y, |w y| * ‖z y‖^2) ≲[B] M * P^2

/-! ## Using the estimates -/

lemma sliced_product
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {z : Hy (V (n+1) → E)} {f : Hy (ℝ → ℝ)} {w : Hy (V (n+1) → F)} {B : Budget}
    {a b : Hy ℝ} (hz : ∀ q : Hy ℝ, (fun x => z (tx q x)) ≲g[B, L2 tvol] a)
    (hf : f ≲g[B, L2 qvol] b)
    (hc : Ev (Continuous w))
    (h : ∀ x : Hy (V (n+1)), ‖w x‖ ≲[B] f (x 0) * ‖z x‖) :
    w ≲g[B, L2 tvol] a*b := by
  refine gbound_tx.mpr (hf.lunsliceOn (.of_forall inferInstance) (.of_forall inferInstance)
    (hc.mono fun e => (e.comp (txCLE _).continuous).aestronglyMeasurable)
    (fun _ => True) (.of_forall (.of_forall (fun _ => trivial))) ?_)
  intro q _
  refine ((hz q).lscale (s := ‖f q‖) ?_).trans (by ugrow [])
  intro x
  simp only [Function.comp_apply, txCLE_apply]
  have t := h (tx q x)
  simp only [tx_zero] at t
  ugrow [t]

lemma slice_mem (hf : Continuous f) (q : ℝ) :
    (L2 tvol).mem (fun x => f (tx q x)) :=
  ⟨_, .lof_integrable_sq (((hf.comp ((txCLE n).continuous.comp
     (continuous_const.prodMk continuous_id))).norm.pow 2).continuousOn.integrableOn_compact
      isCompact_Icc)⟩

variable [NormedSpace ℝ E]

lemma slice_probe (q : ℝ) :
    WeakProbe (fun f : V 4 → E => (L2 tvol).norm (fun x => f (tx q x))) where
  nonneg _ := L_valid.norm_nonneg _
  add hf hg := L_valid.norm_add_le (slice_mem hf.2.continuous q) (slice_mem hg.2.continuous q)
  smul c hf := L_valid.norm_smul c (slice_mem hf.2.continuous q)

variable [FiniteDimensional ℝ E]
variable [Zoom] [Early] [WaveAPI] [TorAPI]

lemma packet_slice {g : Hy Coeff} {u : Hy (V 4 → E)} {A k : Hy ℝ} {C : ℝ}
    (hg : GoodTor g) (ha : Macro g⁻¹) (hk : Ev (1 ≤ k)) (hC : 1 ≤ C)
    (hu : Ev (Band C k u))
    (h : u ≲g[subp, Xt g⁻¹ 1] A) (q : Hy ℝ) :
    (fun x => u (tx q x)) ≲g[subp, L2 tvol] A * logFee k / √k := by
  obtain ⟨m,z,hz,e⟩ := tor.packet_select ha hk hC hu h
    (.of_forall (slice_probe q))
  have hC' : 1 ≤ 2*C := one_le_mul_of_one_le_of_one_le (by norm_num) hC
  have hz := (WaveAPI.est hg hC' (.ofAtom hz)).slice q
  refine L_ev.iff.mpr ⟨hu.mono fun b => slice_mem b.continuous q, ?_⟩
  ugrow [e, L_ev.norm hz]

/-- Full Strichartz at the pulse frequency with two spare powers. -/
lemma xt_str_sup [Depth] [Slow]
    {g : Hy Coeff} {u : Hy (V 4 → E)} {A : Hy ℝ}
    (hg : GoodTor g) (ha : Macro g⁻¹)
    (h : u ≲g[subp, Xt g⁻¹ (tw r 2)] A) :
    sliceMax u ≲g[subp, L2 qvol] A / √r ∧
      ∀ x : Hy (V 4), ‖u x‖ ≲[subp] A / r := by
  have hc := (yt_iff.mp h.xtHt).2.1
  have hm := Moderate.tw (r_pos.mono le_of_lt) 2
  constructor
  · refine L_ev.iff.mpr ⟨hc.mono sliceMax_mem, ?_⟩
    obtain ⟨k,m,z,_,hz,e⟩ := select_atom h ha hm (.of_forall admits_str)
    have hz' := L_ev.norm (WaveAPI.est hg (by norm_num) (.ofAtom hz)).str
    have hk := hz.mono Atom.k1
    have hl := logFee_tau hk (show (0:ℝ) < 1/4 by norm_num)
    unfold tw tau at e
    unfold tau at hl
    ugrow [e, hz', hk, r_pos, hl]
  · intro x
    obtain ⟨k,m,z,_,hz,e⟩ := select_atom h ha hm (.of_forall (Admits.eval x))
    have hz' := (WaveAPI.est hg (by norm_num) (.ofAtom hz)).sup x
    have hk := hz.mono Atom.k1
    have hl := logFee_tau hk (show (0:ℝ) < 1/4 by norm_num)
    unfold tw tau at e
    unfold tau at hl
    ugrow [e, hz', hk, r_pos, hl]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Spaces
