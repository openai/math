module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.Chart
public import OAI.NumberTheory.Transcendence.Geo.Analytic.Models
import OAI.NumberTheory.Transcendence.Geo.An.HolDomain

/-!
# Meromorphic functions

On a complex manifold. Actual functions; garbage values allowed along
a locally principal divisor.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence Analytic
open Set Filter Topology

variable {X : Type*} [TopologicalSpace X] [Plots X] {x : X}
  {a b : X → ℂ}

/-- Nonzero holomorphic germ. -/
structure Denom (a : X → ℂ) (x : X) : Prop where
  hol : HolAt a x
  freq : ∃ᶠ y in 𝓝 x, a y ≠ 0

section

variable {E : Type*} [TopologicalSpace E] [Plots E] [SMul ℂ E]
    {f g : X → E}

def Mer (f : X → E) (x : X) : Prop :=
  ∃ a, Denom a x ∧ HolAt (fun y => a y • f y) x

lemma Mer.congr (hf : Mer f x) (h : f =ᶠ[𝓝 x] g) : Mer g x := by
  obtain ⟨a,ha,hf⟩ := hf
  exact ⟨a,ha,hf.congr <| h.mono fun y hy => congrArg (a y • ·) hy⟩

/-- Pull along a map submersive at a dense set nearby. -/
lemma Mer.pull [CManifold X] {Y : Type*} [TopologicalSpace Y] [Plots Y] {y : Y}
    {p : Y → X} (hf : Mer f (p y)) (hp : HolAt p y)
    (ho : ∃ᶠ z in 𝓝 y, 𝓝 (p z) ≤ Filter.map p (𝓝 z)) :
    Mer (fun z => f (p z)) y := by
  obtain ⟨a,ha,hf⟩ := hf
  refine ⟨_, ⟨ha.hol.comp hp, ?_⟩, hf.comp hp⟩
  intro hn
  have en : ∀ᶠ z in 𝓝 y, a (p z) = 0 := hn.mono fun _ h => not_not.mp h
  apply ha.freq
  simp only [not_not, ne_eq]
  apply (hasDim_cdim _).eventuallyEq ha.hol regAt_const
  apply (hp.continuousAt.tendsto.frequently)
  exact ((ho.and_eventually en.eventually_nhds).mono fun z h => (show ∀ᶠ t in Filter.map p (𝓝 z), a t = 0
    from eventually_map.mpr h.2).filter_mono h.1)

lemma Denom.eventually [CManifold X] (ha : Denom a x) :
    ∀ᶠ y in 𝓝 x, Denom a y := by
  have e : ∀ᶠ y in 𝓝 x, ∃ᶠ z in 𝓝 y, a z ≠ 0 := by
    by_contra! h
    exact (not_eventually.mpr ha.freq) ((hasDim_cdim _).eventuallyEq ha.hol regAt_const h)
  exact (ha.hol.eventually.and e).mono fun _ h => ⟨h.1,h.2⟩

lemma Denom.mul [CManifold X] (ha : Denom a x) (hb : Denom b x) :
    Denom (fun y => a y * b y) x := by
  refine ⟨ha.hol.mul hb.hol, ?_⟩
  by_contra! h
  obtain ⟨y,hy,hay,hby,ey⟩ := (ha.freq.and_eventually (ha.eventually.and
    (hb.eventually.and h.eventually_nhds))).exists
  obtain ⟨z,hz,haz,ez⟩ := (hby.freq.and_eventually
    ((hay.hol.continuousAt.eventually_ne hy).and ey)).exists
  exact mul_ne_zero haz hz ez

lemma Mer.eventually [CManifold X] (hf : Mer f x) :
    ∀ᶠ y in 𝓝 x, Mer f y := by
  obtain ⟨a,ha,hf⟩ := hf
  exact (ha.eventually.and hf.eventually).mono fun _ h => ⟨a,h⟩

end

section
variable {E : Type*} [TopologicalSpace E] [Plots E] [MulAction ℂ E] {f : X → E}

lemma _root_.OAI.NumberTheory.Transcendence.Analytic.RegAt.lit_mer (hf : HolAt f x) : Mer f x :=
  ⟨fun _ => 1, ⟨regAt_const, .of_forall fun _ => one_ne_zero⟩, by simpa⟩

lemma Mer.const {v : E} : Mer (fun _ => v) x := regAt_const.lit_mer

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [Plots E] [IsHolModel E] {f g : X → E}

namespace Mer

lemma neg (hf : Mer f x) : Mer (fun y => -f y) x := by
  obtain ⟨a,ha,hf⟩ := hf
  exact ⟨a,ha,by simp only [smul_neg]; exact hf.neg⟩

variable [CManifold X]

lemma add (hf : Mer f x) (hg : Mer g x) : Mer (fun y => f y + g y) x := by
  obtain ⟨a,ha,hf⟩ := hf
  obtain ⟨b,hb,hg⟩ := hg
  refine ⟨_, ha.mul hb, ((hb.hol.smul hf).add (ha.hol.smul hg)).congr
    (.of_forall fun y => ?_)⟩
  dsimp only
  rw [smul_add, ← mul_smul, ← mul_smul, mul_comm (b y)]

lemma sub (hf : Mer f x) (hg : Mer g x) : Mer (fun y => f y - g y) x := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

lemma smul (h : Mer a x) (hf : Mer f x) : Mer (fun y => a y • f y) x := by
  obtain ⟨c,hc,h⟩ := h
  obtain ⟨b,hb,hf⟩ := hf
  refine ⟨_,hc.mul hb, (h.smul hf).congr (.of_forall fun y => ?_)⟩
  dsimp only
  rw [smul_eq_mul, ← mul_smul, ← mul_smul, mul_right_comm]

lemma mul (h : Mer a x) (hb : Mer b x) : Mer (fun y => a y * b y) x :=
  h.smul hb

lemma pow (h : Mer a x) (n : ℕ) : Mer (fun y => a y ^ n) x := by
  induction n with
  | zero => simp only [pow_zero]; exact const
  | succ n ih => simp only [pow_succ]; exact ih.mul h

lemma inv (h : Mer a x) : Mer (fun y => (a y)⁻¹) x := by
  obtain ⟨b,hb,h⟩ := h
  by_cases h0 : ∃ᶠ y in 𝓝 x, b y * a y ≠ 0
  · have d : Denom (fun y => b y * a y) x := ⟨h,h0⟩
    refine ⟨_, d.mul d, (d.hol.mul hb.hol).congr (.of_forall fun y => ?_)⟩
    by_cases hy : a y = 0
    · simp [hy]
    dsimp only
    rw [smul_eq_mul, mul_assoc _ (b y * a y), mul_assoc (b y) _ (a y)⁻¹,
      mul_inv_cancel₀ hy, mul_one]
  · push Not at h0
    refine ⟨b,hb,(regAt_const (c := 0)).congr (h0.mono fun y hy => ?_)⟩
    rcases mul_eq_zero.mp hy with h|h <;> simp [h]

lemma div (h : Mer a x) (hb : Mer b x) : Mer (fun y => a y / b y) x := by
  simp only [div_eq_mul_inv]
  exact h.mul hb.inv

lemma congr_off (hf : Mer f x) (ha : Denom a x)
    (h : ∀ᶠ y in 𝓝 x, a y ≠ 0 → f y = g y) : Mer g x := by
  obtain ⟨b,hb,hf⟩ := hf
  refine ⟨_, ha.mul hb, (ha.hol.smul hf).congr (h.mono fun y hy => ?_)⟩
  dsimp only
  rw [← mul_smul]
  by_cases h0 : a y = 0
  · simp [h0]
  rw [hy h0]

end Mer

end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
