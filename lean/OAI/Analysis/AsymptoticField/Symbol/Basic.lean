module

public import OAI.Analysis.AsymptoticField.SlackFactors
public import OAI.Analysis.Calculus.JetBounds.Derivative
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.MeanValue


open OAI.Analysis.Calculus.JetBounds
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section

namespace Symbol
open Filter
open scoped Topology

/-! ## Elementary growth estimates (order zero)

In each lemma we can pass a pointwise growth bound: its uniformity on an internal
set follows automatically. See also the symbol calculus for bounds on derivatives.

When quantifying over a varying type `ι i` via sequences, we assume it is nonempty
at **every** index. (Instead of summing over a possibly empty `Fin n` one can use
a range, for instance.)
-/

private lemma loss_card {ι : Type*} (s : Finset ι) (c a : ℝ) :
    c * |a * s.card| = ∑ _ ∈ s, c * |a| := by
  rw [abs_mul, Nat.abs_cast, ← mul_assoc, mul_comm, Finset.sum_const, nsmul_eq_mul]

namespace Growth
open _root_.MeasureTheory Set

variable [Scale]

section
variable {ι : ℕ → Type*} [∀ i, Nonempty (ι i)]
  {E : ℕ → Type*} [∀ i, SeminormedAddCommGroup (E i)]
  {s : ∀ i, Set (ι i)} {f : ∀ i, ι i → E i} {w : ∀ i, ι i → ℝ}

lemma uniform (h : ∀ x : ∀ i, ι i, (Ev i, x i ∈ s i) →
    (fun i => f i (x i)) ≼ (fun i => w i (x i))) (ε : ℝ) (he : 0 < ε) :
    Ev i, ∀ x ∈ s i, ‖f i x‖ ≤ scalePower ε i * |w i x| := by
  nonstandard
  intro x hx
  exact h x hx ε he

lemma uniform_const {A : RepresentativeSequence ℝ}
    (h : ∀ x : ∀ i, ι i, (Ev i, x i ∈ s i) → (fun i => f i (x i)) ≼ A)
    (ε : ℝ) (he : 0 < ε) :
    Ev i, ∀ x ∈ s i, ‖f i x‖ ≤ scalePower ε i * |A i| :=
  uniform (w := fun i _ => A i) h ε he

lemma sum_internal_const {s : ∀ i, Finset (ι i)} {A : RepresentativeSequence ℝ}
    (h : ∀ x : ∀ i, ι i, (Ev i, x i ∈ s i) → (fun i => f i (x i)) ≼ A) :
    (fun i => ∑ x ∈ s i, f i x) ≼ (fun i => A i * (s i).card) := by
  intro ε he
  have hh := uniform_const (s := fun i => s i) (f := f) h ε he
  internal i [hh]
  rw [loss_card]
  exact norm_sum_le_of_le _ hh

end

section
variable {ι : ℕ → Type*} [∀ i, Nonempty (ι i)] [∀ i, MeasurableSpace (ι i)]
  {E : ℕ → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
  {s : ∀ i, Set (ι i)} {μ : ∀ i, Measure (ι i)}
  {f : ∀ i, ι i → E i} {w : ∀ i, ι i → ℝ} {A : RepresentativeSequence ℝ}

/-- Weighted-majorant integral bound. As with `norm_integral_le_of_norm_le`,
integrability is required for the majorant only (though of course in applications
one generally knows integrability of the function too). -/
lemma setIntegral_mul
    (hs : Ev i, MeasurableSet (s i))
    (hw : Ev i, IntegrableOn (w i) (s i) (μ i))
    (hw₀ : Ev i, ∀ x ∈ s i, 0 ≤ w i x)
    (h : ∀ x : ∀ i, ι i, (Ev i, x i ∈ s i) →
      (fun i => f i (x i)) ≼ (fun i => A i * w i (x i))) :
    (fun i => ∫ x in s i, f i x ∂μ i) ≼
      (fun i => A i * ∫ x in s i, w i x ∂μ i) := by
  intro ε he
  have hb := uniform (f := f) (w := fun i x => A i * w i x) h ε he
  internal i
  rw [abs_mul, abs_of_nonneg (setIntegral_nonneg hs hw₀), ← mul_assoc, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hw.integrable.const_mul _) ?_
  filter_upwards [ae_restrict_mem hs] with x hx
  simpa only [abs_mul, abs_of_nonneg (hw₀ x hx), mul_assoc] using hb x hx

lemma intervalIntegral {f : ∀ i, ℝ → E i} {a b : RepresentativeSequence ℝ}
    (h : ∀ x : RepresentativeSequence ℝ, (Ev i, x i ∈ uIoc (a i) (b i)) → (fun i => f i (x i)) ≼ A) :
    (fun i => ∫ x in a i..b i, f i x) ≼ (A * (b - a)) := by
  intro ε he
  have hb := uniform_const (f := f) h ε he
  internal i
  rw [Pi.mul_apply, Pi.sub_apply, abs_mul, ← mul_assoc]
  exact intervalIntegral.norm_integral_le_of_norm_le_const hb

end

section
variable {E F : ℕ → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  {s : ∀ i, Set (E i)} {f : ∀ i, E i → F i}
  {x y : ∀ i, E i} {A : RepresentativeSequence ℝ}

lemma sub_of_fderiv_bound
    (hs : Ev i, Convex ℝ (s i))
    (hx : Ev i, x i ∈ s i) (hy : Ev i, y i ∈ s i)
    (hf : Ev i, ∀ z ∈ s i, DifferentiableAt ℝ (f i) z)
    (h : ∀ z : ∀ i, E i, (Ev i, z i ∈ s i) →
      (fun i => fderiv ℝ (f i) (z i)) ≼ A) :
    (fun i => f i (y i) - f i (x i)) ≼ (A * AsymptoticField.mag (y - x)) := by
  intro ε he
  have hb := uniform_const (f := fun i => fderiv ℝ (f i)) h ε he
  internal i
  rw [Pi.mul_apply, AsymptoticField.mag, abs_mul, abs_norm, ← mul_assoc]
  exact Convex.norm_image_sub_le_of_norm_fderiv_le hf hb hs hx hy

end

lemma mul_left_const (c : ℝ) {a b : RepresentativeSequence ℝ} (h : a ≼ b) :
    (fun i => c * a i) ≼ b := by
  simpa only [one_mul] using! (Growth.const c).mul h

end Growth

/-! ## Depth and jet estimates -/

/-- Cut of derivative orders to consider. -/
structure Depth where
  mem : RepresentativeSequence ℕ → Prop
  zero : mem 0
  lower : ∀ {k l : RepresentativeSequence ℕ}, mem k → (Ev i, l i ≤ k i) → mem l

instance : Membership (RepresentativeSequence ℕ) Depth := ⟨Depth.mem⟩

namespace Depth

instance : LE Depth := ⟨fun d d' => ∀ ⦃k⦄, k ∈ d → k ∈ d'⟩

/-- No cutoff. -/
def all : Depth := ⟨fun _ => True, trivial, fun _ _ => trivial⟩

/-- Single cutoff, possibly nonstandard. -/
def upto (n : RepresentativeSequence ℕ) : Depth where
  mem k := Ev i, k i ≤ n i
  zero := Eventually.of_forall fun _ => Nat.zero_le _
  lower hk h := (h.and hk).mono fun _ hh => hh.1.trans hh.2

/-- All standard orders. -/
def std : Depth where
  mem k := ∃ n : ℕ, Ev i, k i ≤ n
  zero := ⟨0, Eventually.of_forall fun _ => le_rfl⟩
  lower := fun ⟨n, hk⟩ h => ⟨n, (h.and hk).mono fun _ hh => hh.1.trans hh.2⟩

variable {d d' : Depth} {k l : RepresentativeSequence ℕ}

@[ext] lemma ext (h : ∀ k, k ∈ d ↔ k ∈ d') : d = d' := by
  cases d; cases d'; congr
  exact funext fun k => propext (h k)

instance : PartialOrder Depth where
  le_refl _ _ h := h
  le_trans _ _ _ hab hbc _ h := hbc (hab h)
  le_antisymm _ _ hab hba := ext fun _ => ⟨fun h => hab h, fun h => hba h⟩

@[simp] lemma zero_mem (d : Depth) : 0 ∈ d := d.zero

@[simp] lemma mem_all (k : RepresentativeSequence ℕ) : k ∈ all := trivial

lemma le_all (d : Depth) : d ≤ all := fun _ _ => trivial

lemma mem_upto : l ∈ upto k ↔ Ev i, l i ≤ k i := Iff.rfl

@[simp] lemma mem_upto_self (k : RepresentativeSequence ℕ) : k ∈ upto k :=
  mem_upto.mpr (Eventually.of_forall fun _ => le_rfl)

@[simp] lemma upto_le : upto k ≤ d ↔ k ∈ d :=
  ⟨fun h => h (mem_upto_self _), fun hk _ h => d.lower hk h⟩

lemma mem_std : k ∈ std ↔ ∃ n : ℕ, Ev i, k i ≤ n := Iff.rfl

@[simp] lemma const_mem_std (n : ℕ) : (fun _ => n) ∈ std :=
  mem_std.mpr ⟨n, Eventually.of_forall fun _ => le_rfl⟩

lemma std_eq (hk : k ∈ std) : ∃ n, Ev i, k i = n := by
  obtain ⟨n, hn⟩ := mem_std.mp hk
  have : Ev i, ∃ m : Fin (n + 1), k i = m :=
    hn.mono fun _ hi => ⟨⟨_, Nat.lt_succ_of_le hi⟩, rfl⟩
  obtain ⟨m, hm⟩ := holds_exists_fin.mp this
  exact ⟨m, hm⟩

lemma std_succ (hk : k ∈ std) : (fun i => k i + 1) ∈ std := by
  obtain ⟨n, h⟩ := mem_std.mp hk
  exact mem_std.mpr ⟨n + 1, h.mono fun _ => Nat.succ_le_succ⟩

end Depth

variable [Scale]
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- High-only estimate: the value at `x` need not be controlled. -/
structure HAt (d : Depth) (σ : ℝ) (r : RepresentativeSequence ℝ) (f : RepresentativeSequence
    (E → F)) (x : RepresentativeSequence E) (A : RepresentativeSequence ℝ) : Prop where
  smooth : ∀ (k : RepresentativeSequence ℕ), k ∈ d → Ev i, ContDiffAt ℝ (k i : ℕ) (f i) (x i)
  high : ∀ (k : RepresentativeSequence ℕ), k ∈ d → ∃ ρ :
    RepresentativeSequence ℝ, r ≼ ρ ∧ (fun i => jetSeminorm (k i) σ |ρ i| (f i) (x i)) ≼ A

/-- Gevrey estimate to orders in `d`, allowing sub-power losses. -/
structure GJetAt (d : Depth) (σ : ℝ) (r : RepresentativeSequence ℝ) (f : RepresentativeSequence
    (E → F)) (x : RepresentativeSequence E) (A : RepresentativeSequence ℝ)
    : Prop extends HAt d σ r f x A where
  value : (fun i => f i (x i)) ≼ A

/-- Symbol of size `A` at radius `r`. -/
abbrev SymbolAt (r : RepresentativeSequence ℝ) (f : RepresentativeSequence (E → F))
    (x : RepresentativeSequence E) (A : RepresentativeSequence ℝ) : Prop :=
  GJetAt .std 1 r f x A

/-! ## Basic properties -/

variable {d d' : Depth} {σ τ : ℝ} {r s A B : RepresentativeSequence ℝ}
  {f g : RepresentativeSequence (E → F)}
    {x y : RepresentativeSequence E} {k : RepresentativeSequence ℕ}

namespace HAt

lemma weaken (h : HAt d σ r f x A) (hA : A ≼ B) : HAt d σ r f x B where
  smooth := h.smooth
  high k hk := by
    obtain ⟨ρ, hr, he⟩ := h.high k hk
    exact ⟨ρ, hr, he.trans hA⟩

lemma mono (h : HAt d σ r f x A) (hd : d' ≤ d) (hσ : σ ≤ τ) (hr : s ≼ r) :
    HAt d' τ s f x A where
  smooth k hk := h.smooth k (hd hk)
  high k hk := by
    obtain ⟨ρ, hr', he⟩ := h.high k (hd hk)
    refine ⟨ρ, hr.trans hr', he.mono (Eventually.of_forall fun i => ?_)⟩
    rw [Real.norm_of_nonneg jetSeminorm_nonneg, Real.norm_of_nonneg jetSeminorm_nonneg]
    exact jetSeminorm_mono le_rfl hσ le_rfl

lemma order (h : HAt d σ r f x A) (hd : d' ≤ d) : HAt d' σ r f x A :=
  h.mono hd le_rfl (Growth.refl _)

lemma shrink (h : HAt d σ r f x A) (hr : s ≼ r) : HAt d σ s f x A :=
  h.mono le_rfl le_rfl hr

lemma congr (h : HAt d σ r f x A) (hg : Ev i, g i =ᶠ[𝓝 (x i)] f i) : HAt d σ r g x A where
  smooth k hk := by
    filter_upwards [h.smooth k hk, hg] with i hs he
    exact hs.congr_of_eventuallyEq he
  high k hk := by
    obtain ⟨ρ, hr, he⟩ := h.high k hk
    refine ⟨ρ, hr, he.mono ?_⟩
    filter_upwards [hg] with i hi
    rw [jetSeminorm_congr hi]

end HAt

namespace GJetAt

lemma weaken (h : GJetAt d σ r f x A) (hA : A ≼ B) : GJetAt d σ r f x B :=
  ⟨h.toHAt.weaken hA, h.value.trans hA⟩

lemma mono (h : GJetAt d σ r f x A) (hd : d' ≤ d) (hσ : σ ≤ τ) (hr : s ≼ r) :
    GJetAt d' τ s f x A :=
  ⟨h.toHAt.mono hd hσ hr, h.value⟩

lemma order (h : GJetAt d σ r f x A) (hd : d' ≤ d) :
    GJetAt d' σ r f x A :=
  ⟨h.toHAt.order hd, h.value⟩

lemma shrink (h : GJetAt d σ r f x A) (hr : s ≼ r) : GJetAt d σ s f x A :=
  ⟨h.toHAt.shrink hr, h.value⟩

lemma congr (h : GJetAt d σ r f x A) (hg : Ev i, g i =ᶠ[𝓝 (x i)] f i) : GJetAt d σ r g x A := by
  refine ⟨h.toHAt.congr hg, h.value.mono ?_⟩
  filter_upwards [hg] with i hi
  rw [hi.eq_of_nhds]

/-- Get internal radius and size supporting a finite jet bound. -/
lemma realize (h : GJetAt d σ r f x A) (hk : k ∈ d) :
    ∃ ρ B : RepresentativeSequence ℝ, r ≼ ρ ∧ B ≼ A ∧
      (Ev i, JetBoundAt (k i) σ |ρ i| (f i) (x i) (B i)) := by
  obtain ⟨ρ, hr, he⟩ := h.high k hk
  refine ⟨ρ, _, hr, h.value.mag.add he, ?_⟩
  filter_upwards [h.smooth k hk] with i hs
  exact ⟨hs, jetNorm_eq.le⟩

lemma of_jetNorm
    (h : ∀ k ∈ d, ∃ ρ B : RepresentativeSequence ℝ, r ≼ ρ ∧ B ≼ A ∧
      (Ev i, JetBoundAt (k i) σ |ρ i| (f i) (x i) (B i))) :
    GJetAt d σ r f x A where
  smooth k hk := by
    obtain ⟨_, _, _, _, he⟩ := h k hk
    exact he.mono fun _ hi => hi.smooth
  high k hk := by
    obtain ⟨ρ, B, hr, hB, he⟩ := h k hk
    refine ⟨ρ, hr, hB.mono ?_⟩
    filter_upwards [he] with i hi
    rw [Real.norm_of_nonneg jetSeminorm_nonneg, Real.norm_of_nonneg hi.nonneg]
    exact hi.hle
  value := by
    obtain ⟨ρ, B, hr, hB, he⟩ := h 0 d.zero
    refine hB.mono ?_
    filter_upwards [he] with i hi
    rw [Real.norm_of_nonneg hi.nonneg]
    exact hi.norm_le

end GJetAt

lemma gJetAt_upto :
    GJetAt (.upto k) σ r f x A ↔
    ∃ ρ B : RepresentativeSequence ℝ, r ≼ ρ ∧ B ≼ A ∧
      (Ev i, JetBoundAt (k i) σ |ρ i| (f i) (x i) (B i)) := by
  refine ⟨fun h => h.realize (Depth.mem_upto_self k), ?_⟩
  rintro ⟨ρ, B, hr, hB, he⟩
  refine .of_jetNorm fun l hl => ⟨ρ, B, hr, hB, ?_⟩
  filter_upwards [he, Depth.mem_upto.mp hl] with i hi hle
  exact hi.order hle

/-- Test the estimate with a given loss. -/
lemma GJetAt.jetAt (h : GJetAt d σ r f x A) (hk : k ∈ d) {ε : ℝ} (hε : 0 < ε) :
    Ev i, JetBoundAt (k i) σ (|r i| / scalePower ε i) (f i) (x i) (scalePower ε i * |A i|) := by
  obtain ⟨ρ, B, hr, hB, he⟩ := h.realize hk
  filter_upwards [he, hr ε hε, hB ε hε] with i hi hri hBi
  exact (hi.shrink ((div_le_iff₀' (scalePower_pos ..)).mpr hri)).weaken ((le_abs_self _).trans hBi)

/-- Turn a family of estimates with power losses into one with sub-power losses. -/
lemma realize_radius (r : RepresentativeSequence ℝ) (P : ℕ → ℝ → ℝ → Prop)
    (h : ∀ ε : ℝ, 0 < ε → Ev i, P i (|r i| / scalePower ε i) (scalePower ε i)) :
    ∃ ρ c : RepresentativeSequence ℝ, r ≼ ρ ∧ Slack c ∧ (Ev i, P i |ρ i| (c i)) := by
  obtain ⟨c, hc, he⟩ := exists_slack (fun i z => P i (|r i| / z) z) h
  refine ⟨_, c, hc.growth_abs_div r, hc, ?_⟩
  internal i [he]
  rwa [abs_div, abs_abs, hc.abs]

/-- Test the estimate only at the given losses. -/
lemma GJetAt.of_jetAt
    (h : ∀ k ∈ d, ∀ ε : ℝ, 0 < ε →
      Ev i, JetBoundAt (k i) σ (|r i| / scalePower ε i) (f i) (x i) (scalePower ε i * |A i|)) :
    GJetAt d σ r f x A := by
  apply GJetAt.of_jetNorm
  intro k hk
  obtain ⟨ρ, c, hρ, hc, he⟩ := realize_radius r
    (fun i s z => JetBoundAt (k i) σ s (f i) (x i) (z * |A i|)) (h k hk)
  exact ⟨ρ, _, hρ, hc.mul_abs_growth A, he⟩

/-- In a high-only bound the loss in size can be absorbed into the radius. -/
lemma HAt.sharp (h : HAt d σ r f x A) (hk : k ∈ d) :
    ∃ ρ : RepresentativeSequence ℝ, r ≼ ρ ∧
      (Ev i, jetSeminorm (k i) σ |ρ i| (f i) (x i) ≤ |A i|) := by
  obtain ⟨ρ, hρ, he⟩ := h.high k hk
  obtain ⟨c, hc, he⟩ := he.slack
  refine ⟨_, hρ.trans (hc.growth_div ρ), ?_⟩
  filter_upwards [he] with i hi
  rw [Pi.div_apply, abs_div, hc.abs, div_eq_inv_mul]
  refine le_trans (jetSeminorm_shrink (inv_nonneg_of_nonneg (hc.nonneg i))
    (inv_le_one_of_one_le₀ (hc.one_le i))) ?_
  exact (inv_mul_le_iff₀ (hc.pos i)).mpr ((le_abs_self _).trans hi)

lemma HAt.hle (h : HAt d σ r f x A) (hk : k ∈ d) {ε : ℝ} (hε : 0 < ε) :
    Ev i, jetSeminorm (k i) σ (|r i| / scalePower ε i) (f i) (x i) ≤ |A i| := by
  obtain ⟨ρ, hρ, he⟩ := h.sharp hk
  filter_upwards [he, hρ ε hε] with i hi hri
  exact (jetSeminorm_mono le_rfl le_rfl ((div_le_iff₀' (scalePower_pos ..)).mpr hri)).trans hi

lemma GJetAt.jetAt_all {f : RepresentativeSequence (E → F)} (h : GJetAt .all σ r f x A)
    {ε : ℝ} (hε : 0 < ε) :
    Ev i, ∀ k, JetBoundAt k σ (|r i| / scalePower ε i) (f i) (x i) (scalePower ε i * |A i|) := by
  nonstandard
  exact fun k => h.jetAt (Depth.mem_all k) hε

/-- For `.all`: a realization simultaneous on an internal set and in the order. -/
lemma realize_jetOn_all {f : RepresentativeSequence (E → F)} {S : RepresentativeSequence (Set E)}
    (h : ∀ x : RepresentativeSequence E, (Ev i, x i ∈ S i) → GJetAt .all σ r f x A) :
    ∃ c : RepresentativeSequence ℝ, Slack c ∧
      (Ev i, ∀ k, JetBoundOn k σ (|r i| / c i) (f i) (S i) (c i * |A i|)) := by
  apply exists_slack (fun i z => ∀ k, JetBoundOn k σ (|r i| / z) (f i) (S i) (z * |A i|))
  intro ε hε
  unfold JetBoundOn
  nonstandard
  exact fun k x hx => (h x hx).jetAt (Depth.mem_all k) hε

/-! ## Standard-order derivatives -/

namespace GJetAt

/-- At a standard order we can drop the slack on the radius. -/
lemma iter_std (h : GJetAt d σ r f x A) {n : ℕ} (hn : (fun _ => n) ∈ d) :
    (fun i => |r i| ^ n * ‖iteratedFDeriv ℝ n (f i) (x i)‖) ≼ A := by
  let c := (n.factorial : ℝ) ^ max 1 σ
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨ρ, B, hρ, hB, he⟩ := h.realize hn
  let T i := ‖iteratedFDeriv ℝ n (f i) (x i)‖
  calc
    _ ≼ fun i => |ρ i| ^ n * T i :=
      ((hρ.trans (Growth.self_mag _)).mag.pow n).mul (Growth.refl T)
    _ ≼ A := (Growth.mul_left_const (h := hB) c).mono (by
      internal i [he]
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _)),
        Real.norm_of_nonneg (mul_nonneg hc.le he.nonneg), ← div_le_iff₀' hc, ← div_mul_eq_mul_div]
      simpa only [jetWeight, max_eq_right (abs_nonneg (ρ i))] using he.term le_rfl)

/-- For standard orders, usual symbol estimates suffice. -/
lemma of_std (hd : d ≤ .std)
    (hs : ∀ n : ℕ, (fun _ => n) ∈ d → Ev i, ContDiffAt ℝ n (f i) (x i))
    (h : ∀ n : ℕ, (fun _ => n) ∈ d →
      (fun i => |r i| ^ n * ‖iteratedFDeriv ℝ n (f i) (x i)‖) ≼ A) :
    GJetAt d σ r f x A := by
  apply of_jetNorm
  intro k hk
  obtain ⟨n, hn⟩ := Depth.std_eq (hd hk)
  have hn' : (fun _ => n) ∈ d := d.lower hk (hn.mono fun _ hi => hi.ge)
  refine ⟨r, fun i => jetNorm n σ |r i| (f i) (x i), Growth.refl _, ?_, ?_⟩
  · unfold jetNorm
    refine (Growth.sum (s := Finset.range (n + 1))
      (f := fun j i => jetWeight σ |r i| j * ‖iteratedFDeriv ℝ j (f i) (x i)‖)
      ?_).congr (holds_of_all fun _ => Finset.sum_apply ..)
    intro j hj
    have hj' : (fun _ => j) ∈ d :=
      d.lower hn' (holds_of_all fun _ => Finset.mem_range_succ_iff.mp hj)
    refine (Growth.mul_left_const (h := (h j hj')) ((j.factorial : ℝ) ^ max 1 σ)⁻¹).congr
      (holds_of_all fun i => ?_)
    rw [jetWeight, max_eq_right (abs_nonneg (r i)), div_eq_inv_mul, mul_assoc]
  · filter_upwards [hs n hn', hn] with i hi hi'
    rw [hi']
    exact ⟨hi, le_rfl⟩

end GJetAt

lemma SymbolAt.iter (h : SymbolAt r f x A) (n : ℕ) :
    (fun i => |r i| ^ n * ‖iteratedFDeriv ℝ n (f i) (x i)‖) ≼ A :=
  h.iter_std (Depth.const_mem_std n)

lemma SymbolAt.contDiffAt (h : SymbolAt r f x A) (n : ℕ) :
    Ev i, ContDiffAt ℝ n (f i) (x i) :=
  h.smooth _ (Depth.const_mem_std n)

/-! ## Algebra -/

variable {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

namespace GJetAt

/-- Realize two estimates on a common radius. -/
lemma realize₂ {g : RepresentativeSequence (E → G)}
    (hf : GJetAt d σ r f x A) (hg : GJetAt d σ r g y B) (hk : k ∈ d) :
    ∃ ρ A' B' : RepresentativeSequence ℝ, r ≼ ρ ∧ A' ≼ A ∧ B' ≼ B ∧
      (Ev i, JetBoundAt (k i) σ |ρ i| (f i) (x i) (A' i) ∧
        JetBoundAt (k i) σ |ρ i| (g i) (y i) (B' i)) := by
  obtain ⟨ρ, c, hρ, hc, he⟩ := realize_radius r
    (fun i s z => JetBoundAt (k i) σ s (f i) (x i)
      (z * |A i|) ∧ JetBoundAt (k i) σ s (g i) (y i) (z * |B i|))
    (fun _ hε => (hf.jetAt hk hε).and (hg.jetAt hk hε))
  exact ⟨ρ, _, _, hρ, hc.mul_abs_growth A, hc.mul_abs_growth B, he⟩

lemma add (hf : GJetAt d σ r f x A) (hg : GJetAt d σ r g x A) :
    GJetAt d σ r (fun i y => f i y + g i y) x A := by
  refine .of_jetNorm fun k hk => ?_
  obtain ⟨ρ, _, _, hr, hA, hB, he⟩ := hf.realize₂ hg hk
  exact ⟨ρ, _, hr, hA.add hB, he.mono fun _ hi => hi.1.add hi.2⟩

lemma neg (hf : GJetAt d σ r f x A) :
    GJetAt d σ r (fun i y => -f i y) x A := by
  refine .of_jetNorm fun k hk => ?_
  obtain ⟨ρ, _, hr, hA, he⟩ := hf.realize hk
  exact ⟨ρ, _, hr, hA, he.mono fun _ => JetBoundAt.neg⟩

lemma const {c : RepresentativeSequence F} (hc : c ≼ A) :
    GJetAt d σ r (fun i _ => c i) x A :=
  .of_jetNorm fun _ _ => ⟨r, mag c, Growth.refl _, hc.mag,
    holds_of_all fun i => JetBoundAt.const (c i)⟩

lemma sum_internal_const {ι : ℕ → Type*} [∀ i, Nonempty (ι i)] {s : ∀ i, Finset (ι i)}
    {f : ∀ i, ι i → E → F}
    (h : ∀ j : ∀ i, ι i, (Ev i, j i ∈ s i) → GJetAt d σ r (fun i => f i (j i)) x A) :
    GJetAt d σ r (fun i y => ∑ j ∈ s i, f i j y) x (fun i => A i * (s i).card) := by
  apply GJetAt.of_jetAt
  intro k hk ε hε
  have hj : Ev i, ∀ j ∈ s i, JetBoundAt (k i) σ (|r i| / scalePower ε i) (f i j) (x i)
      (scalePower ε i * |A i|) := by
    nonstandard
    exact fun j hj => (h j hj).jetAt hk hε
  internal i
  rw [loss_card]
  exact JetBoundAt.sum hj

lemma sub (hf : GJetAt d σ r f x A) (hg : GJetAt d σ r g x A) :
    GJetAt d σ r (fun i y => f i y - g i y) x A := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma zero : GJetAt d σ r (fun _ _ => (0 : F)) x A := .const Growth.zero

lemma map {L : RepresentativeSequence (F →L[ℝ] G)} (hf : GJetAt d σ r f x A) (hL : L ≼ B) :
    GJetAt d σ r (fun i y => L i (f i y)) x (B * A) := by
  refine .of_jetNorm fun k hk => ?_
  obtain ⟨ρ, _, hr, hA, he⟩ := hf.realize hk
  exact ⟨ρ, _, hr, hL.mag.mul hA, he.mono fun i hi => hi.map (L i)⟩

lemma map_const (hf : GJetAt d σ r f x A) (L : F →L[ℝ] G) :
    GJetAt d σ r (fun i y => L (f i y)) x A := by
  simpa only [one_mul] using! hf.map (Growth.const L)

lemma prodMk (hf : GJetAt d σ r f x A)
    {g : RepresentativeSequence (E → G)} (hg : GJetAt d σ r g x A) :
    GJetAt d σ r (fun i y => (f i y, g i y)) x A := by
  simpa using (hf.map_const (ContinuousLinearMap.inl ℝ F G)).add
    (hg.map_const (ContinuousLinearMap.inr ℝ F G))

lemma fst {f : RepresentativeSequence (E → F × G)} (hf : GJetAt d σ r f x A) :
    GJetAt d σ r (fun i y => (f i y).1) x A :=
  hf.map_const (ContinuousLinearMap.fst ℝ F G)

lemma snd {f : RepresentativeSequence (E → F × G)} (hf : GJetAt d σ r f x A) :
    GJetAt d σ r (fun i y => (f i y).2) x A :=
  hf.map_const (ContinuousLinearMap.snd ℝ F G)

variable {ι : Type*} [Fintype ι] {M : ι → Type*}
  [∀ j, NormedAddCommGroup (M j)] [∀ j, NormedSpace ℝ (M j)]

variable {p : ENNReal} [Fact (1 ≤ p)]

lemma projLp {f : RepresentativeSequence (E → PiLp p M)} (hf : GJetAt d σ r f x A) (j : ι) :
    GJetAt d σ r (fun i y => f i y j) x A :=
  hf.map_const (PiLp.proj p M j)

end GJetAt

/-! ### High-only linear API, via centering -/

namespace HAt

lemma add_const (h : HAt d σ r f x A) (c : RepresentativeSequence F) :
    HAt d σ r (fun i y => f i y + c i) x A where
  smooth k hk := (h.smooth k hk).mono fun _ hs => hs.add contDiffAt_const
  high k hk := by
    obtain ⟨ρ, hr, he⟩ := h.high k hk
    exact ⟨ρ, hr, he.congr ((h.smooth k hk).mono fun _ hs => (jetSeminorm_add_const hs _).symm)⟩

lemma const (c : RepresentativeSequence F) : HAt d σ r (fun i _ => c i) x A := by
  have h : GJetAt d σ r (fun _ _ => (0 : F)) x A := .const Growth.zero
  simpa only [zero_add] using h.toHAt.add_const c

lemma center (h : HAt d σ r f x A) :
    GJetAt d σ r (fun i y => f i y - f i (x i)) x A where
  toHAt := by simpa only [sub_eq_add_neg] using h.add_const (fun i => -f i (x i))
  value := Growth.zero.congr (holds_of_all fun _ => (sub_self _).symm)

lemma of_center (h : GJetAt d σ r (fun i y => f i y - f i (x i)) x A) :
    HAt d σ r f x A := by
  simpa only [sub_add_cancel] using h.toHAt.add_const (fun i => f i (x i))

lemma add (hf : HAt d σ r f x A) (hg : HAt d σ r g x A) :
    HAt d σ r (fun i y => f i y + g i y) x A := by
  apply of_center
  simpa only [add_sub_add_comm] using hf.center.add hg.center

lemma neg (hf : HAt d σ r f x A) :
    HAt d σ r (fun i y => -f i y) x A := by
  apply of_center
  simpa only [neg_sub_neg, neg_sub] using hf.center.neg

lemma map {L : RepresentativeSequence (F →L[ℝ] G)} (hf : HAt d σ r f x A) (hL : L ≼ B) :
    HAt d σ r (fun i y => L i (f i y)) x (B * A) := by
  apply of_center
  simpa only [map_sub] using hf.center.map hL

lemma sub (hf : HAt d σ r f x A) (hg : HAt d σ r g x A) :
    HAt d σ r (fun i y => f i y - g i y) x A := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma id : HAt d σ r (fun _ y => y) x r where
  smooth _ _ := holds_of_all fun _ => contDiffAt_id
  high _ _ := by
    refine ⟨r, Growth.refl _, Growth.of_le (holds_of_all fun i => ?_)⟩
    rw [Real.norm_of_nonneg jetSeminorm_nonneg]
    exact jetSeminorm_id.trans (max_le (abs_nonneg _) le_rfl)

lemma clm {L : RepresentativeSequence (E →L[ℝ] F)} (hL : L ≼ B) :
    HAt d σ r (fun i y => L i y) x (B * r) :=
  id.map hL

lemma map_const (hf : HAt d σ r f x A) (L : F →L[ℝ] G) :
    HAt d σ r (fun i y => L (f i y)) x A := by
  simpa only [one_mul] using! hf.map (Growth.const L)

lemma prodMk (hf : HAt d σ r f x A) {g : RepresentativeSequence (E → G)} (hg : HAt d σ r g x A) :
    HAt d σ r (fun i y => (f i y, g i y)) x A := by
  exact of_center (hf.center.prodMk hg.center)

lemma fst {f : RepresentativeSequence (E → F × G)} (hf : HAt d σ r f x A) :
    HAt d σ r (fun i y => (f i y).1) x A :=
  hf.map_const (ContinuousLinearMap.fst ℝ F G)

lemma snd {f : RepresentativeSequence (E → F × G)} (hf : HAt d σ r f x A) :
    HAt d σ r (fun i y => (f i y).2) x A :=
  hf.map_const (ContinuousLinearMap.snd ℝ F G)

end HAt

lemma GJetAt.id (hx : x ≼ A) (hr : r ≼ A) :
    GJetAt d σ r (fun _ y => y) x A :=
  ⟨HAt.id.weaken hr, hx⟩

/-! ### Products -/

namespace GJetAt

lemma bilin_const {g : RepresentativeSequence (E → G)}
    (hf : GJetAt d σ r f x A) (hg : GJetAt d σ r g x B) (L : F →L[ℝ] G →L[ℝ] H) :
    GJetAt d σ r (fun i y => L (f i y) (g i y)) x (A * B) := by
  refine .of_jetNorm fun k hk => ?_
  obtain ⟨ρ, _, _, hr, hA, hB, he⟩ := hf.realize₂ hg hk
  exact ⟨ρ, _, hr, Growth.mul_left_const (h := (hA.mul hB)) ‖L‖,
    he.mono fun _ hi => hi.1.bilin L hi.2⟩

lemma clm_apply {f : RepresentativeSequence (E → F →L[ℝ] G)}
    (hf : GJetAt d σ r f x A) (hg : GJetAt d σ r g x B) :
    GJetAt d σ r (fun i y => f i y (g i y)) x (A * B) :=
  hf.bilin_const hg (ContinuousLinearMap.id ℝ _)

lemma clm_comp {f : RepresentativeSequence (E → G →L[ℝ] H)}
    {g : RepresentativeSequence (E → F →L[ℝ] G)}
    (hf : GJetAt d σ r f x A) (hg : GJetAt d σ r g x B) :
    GJetAt d σ r (fun i y => (f i y).comp (g i y)) x (A * B) :=
  hf.bilin_const hg (ContinuousLinearMap.compL ℝ F G H)

lemma smul {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
    {f : RepresentativeSequence (E → 𝕜)} (hf : GJetAt d σ r f x A) (hg : GJetAt d σ r g x B) :
    GJetAt d σ r (fun i y => f i y • g i y) x (A * B) :=
  hf.bilin_const hg (ContinuousLinearMap.lsmul ℝ 𝕜)

section

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] {u v : RepresentativeSequence (E → R)}

lemma mul (hu : GJetAt d σ r u x A) (hv : GJetAt d σ r v x B) :
    GJetAt d σ r (fun i y => u i y * v i y) x (A * B) :=
  hu.bilin_const hv (ContinuousLinearMap.mul ℝ R)

lemma one : GJetAt d σ r (fun _ _ => (1 : R)) x 1 := .const (Growth.const 1)

lemma pow (hu : GJetAt d σ r u x A) (m : ℕ) :
    GJetAt d σ r (fun i y => u i y ^ m) x (A ^ m) := by
  induction m with
  | zero => simp only [pow_zero]; exact one
  | succ m ih => simp only [pow_succ]; exact ih.mul hu

end

end GJetAt

end Symbol

end

end OAI.Analysis.AsymptoticField
