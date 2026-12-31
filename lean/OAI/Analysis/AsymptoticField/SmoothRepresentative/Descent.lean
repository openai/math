module

public import OAI.Analysis.AsymptoticField.SmoothRepresentative.Definition
public import OAI.Analysis.Calculus.JetBounds.Basic
public import OAI.Analysis.AsymptoticField.Magnitude
import OAI.Analysis.Calculus.JetBounds.Derivative
import OAI.Analysis.AsymptoticField.Saturation
import Mathlib.Analysis.Calculus.MeanValue
import OAI.Algebra.BigOperators.SumPair
import OAI.Analysis.AsymptoticField.NearlyInternalFunctions


open OAI.Algebra.BigOperators OAI.Analysis.Calculus.JetBounds
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

public section
namespace SmoothRepresentative

open Filter
open scoped Topology

variable [Scale]

/-! ## Tameness calculus -/

theorem PolyGrowth.max {x y : RepresentativeSequence ℝ} (hx : PolyGrowth x) (hy : PolyGrowth y) :
    PolyGrowth (fun i ↦ max (x i) (y i)) :=
  ((represents_realiz (X := 𝓡) hx).max (represents_realiz (X := 𝓡) hy)).poly

theorem PolyGrowth.pow {x : RepresentativeSequence ℝ} (hx : PolyGrowth x) (k : ℕ) :
    PolyGrowth (fun i ↦ x i ^ k) :=
  ((represents_realiz (X := 𝓡) hx).pow k).poly

section

variable {E F G : ℕ → Type}
variable [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
variable [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
variable [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)]

variable {f : ∀ i, E i → F i} {x : ∀ i, E i}

theorem TameAt.value (hf : TameAt f x) : PolyGrowth (fun i ↦ f i (x i)) :=
  (hf.poly 0).mono (holds_of_all fun _ ↦ norm_iteratedFDeriv_zero.symm.le)

theorem TameAt.jetNorm (hf : TameAt f x) (k : ℕ) :
    PolyGrowth (fun i ↦ jetNorm k 1 1 (f i) (x i)) := by
  induction k with
  | zero =>
    simp only [jetNorm_zero_order]
    exact hf.value.mag
  | succ k ih =>
    simp only [jetNorm_succ]
    exact ih.add ((PolyGrowth.const _).mul (hf.poly _).mag)

theorem tameAt_iff_jetAt :
    TameAt f x ↔ ∀ k : ℕ, ∃ A, PolyGrowth A ∧ Ev i, JetBoundAt k 1 1 (f i) (x i) (A i) := by
  constructor
  · intro h k
    exact ⟨_, h.jetNorm k, (h.contDiffAt k).mono fun _ ↦ contDiffAt_jetAt⟩
  intro h
  constructor
  · intro k
    obtain ⟨_, _, h⟩ := h k
    exact h.mono fun _ ↦ JetBoundAt.smooth
  intro k
  obtain ⟨_, hA, h⟩ := h k
  apply (hA.mul (PolyGrowth.const (k.factorial : ℝ))).mono
  internal i
  exact (h.iter_unit le_rfl).trans (le_abs_self _)

alias ⟨TameAt.jetAt, _⟩ := tameAt_iff_jetAt

namespace TameAt

theorem congr (hf : TameAt f x) {g : ∀ i, E i → F i} (h : Ev i, g i =ᶠ[𝓝 (x i)] f i) :
    TameAt g x := by
  apply tameAt_iff_jetAt.mpr
  intro k
  obtain ⟨_, hA, hf⟩ := hf.jetAt k
  refine ⟨_, hA, ?_⟩
  internal i
  exact hf.congr h

theorem fderiv (hf : TameAt f x) : TameAt (fun i ↦ fderiv ℝ (f i)) x where
  contDiffAt k := (hf.contDiffAt (k + 1)).mono fun _ h ↦ h.fderiv_right (by simp)
  poly _ := (hf.poly _).mono (holds_of_all fun _ ↦ norm_iteratedFDeriv_fderiv.le)

theorem id (hx : PolyGrowth x) : TameAt (fun _ y ↦ y) x :=
  tameAt_iff_jetAt.mpr fun _ ↦
    ⟨_, hx.mag.add (PolyGrowth.const (max 0 1)), holds_of_all fun _ ↦ JetBoundAt.id⟩

theorem const {c : ∀ i, F i} (hc : PolyGrowth c) : TameAt (fun i _ ↦ c i) x :=
  tameAt_iff_jetAt.mpr fun _ ↦ ⟨_, hc.mag, holds_of_all fun _ ↦ JetBoundAt.const _⟩

theorem comp {g : ∀ i, F i → G i}
    (hg : TameAt g (fun i ↦ f i (x i))) (hf : TameAt f x) :
    TameAt (fun i y ↦ g i (f i y)) x := by
  apply tameAt_iff_jetAt.mpr
  intro k
  obtain ⟨_, hA, hg⟩ := hg.jetAt k
  obtain ⟨_, hB, hf⟩ := hf.jetAt k
  refine ⟨_, (PolyGrowth.pow (PolyGrowth.max (PolyGrowth.const 1) hB) k).mul hA, ?_⟩
  internal i
  exact hg.comp_unit hf

private theorem unary {g : ∀ i, E i → G i} (hf : TameAt f x)
    (step : ∀ {i k a}, JetBoundAt k 1 1 (f i) (x i) a → JetBoundAt k 1 1 (g i) (x i) a) :
    TameAt g x :=
  tameAt_iff_jetAt.mpr fun k ↦
    let ⟨_, hA, hf⟩ := hf.jetAt k
    ⟨_, hA, hf.mono fun _ ↦ step⟩

private theorem binary {H : ℕ → Type} [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℝ (H i)]
    {g : ∀ i, E i → G i} {u : ∀ i, E i → H i} (hf : TameAt f x) (hg : TameAt g x)
    (op : ℝ → ℝ → ℝ)
    (poly : ∀ {a b}, PolyGrowth a → PolyGrowth b → PolyGrowth (fun i ↦ op (a i) (b i)))
    (step : ∀ {i k a b}, JetBoundAt k 1 1 (f i) (x i) a → JetBoundAt k 1 1 (g i) (x i) b →
      JetBoundAt k 1 1 (u i) (x i) (op a b)) :
    TameAt u x :=
  tameAt_iff_jetAt.mpr fun k ↦
    let ⟨_, hA, hf⟩ := hf.jetAt k
    let ⟨_, hB, hg⟩ := hg.jetAt k
    ⟨_, poly hA hB, (hf.and hg).mono fun _ h ↦ step h.1 h.2⟩

theorem neg (hf : TameAt f x) :
    TameAt (fun i y ↦ -f i y) x :=
  unary hf fun h ↦ h.neg

theorem fst {f : ∀ i, E i → F i × G i} (hf : TameAt f x) :
    TameAt (fun i y ↦ (f i y).1) x :=
  unary hf fun h ↦ h.fst

theorem snd {f : ∀ i, E i → F i × G i} (hf : TameAt f x) :
    TameAt (fun i y ↦ (f i y).2) x :=
  unary hf fun h ↦ h.snd

theorem add {g : ∀ i, E i → F i} (hf : TameAt f x) (hg : TameAt g x) :
    TameAt (fun i y ↦ f i y + g i y) x :=
  binary hf hg (· + ·) PolyGrowth.add JetBoundAt.add

theorem sub {g : ∀ i, E i → F i} (hf : TameAt f x) (hg : TameAt g x) :
    TameAt (fun i y ↦ f i y - g i y) x :=
  binary hf hg (· + ·) PolyGrowth.add JetBoundAt.sub

theorem prodMk {g : ∀ i, E i → G i} (hf : TameAt f x) (hg : TameAt g x) :
    TameAt (fun i y ↦ (f i y, g i y)) x :=
  binary hf hg (· + ·) PolyGrowth.add JetBoundAt.prodMk

theorem map {L : ∀ i, F i →L[ℝ] G i} (hL : PolyGrowth L) (hf : TameAt f x) :
    TameAt (fun i y ↦ L i (f i y)) x := by
  apply tameAt_iff_jetAt.mpr
  intro k
  obtain ⟨_, hA, hf⟩ := hf.jetAt k
  exact ⟨_, hL.mag.mul hA, hf.mono fun _ ↦ JetBoundAt.map _⟩

section
variable {ι : Type} [Fintype ι] {H : ι → ℕ → Type}
variable [∀ j i, NormedAddCommGroup (H j i)] [∀ j i, NormedSpace ℝ (H j i)]

theorem proj {f : ∀ i, E i → ∀ j, H j i} (j : ι) (hf : TameAt f x) :
    TameAt (fun i y ↦ f i y j) x :=
  unary hf fun h ↦ h.proj _

theorem pi {f : ∀ j i, E i → H j i} (hf : ∀ j, TameAt (f j) x) :
    TameAt (fun i y j ↦ f j i y) x := by
  apply tameAt_iff_jetAt.mpr
  intro k
  choose A hA hf using fun j ↦ (hf j).jetAt k
  refine ⟨∑ j, A j, ?_, ?_⟩
  · exact Finset.sum_induction _ _ (fun _ _ ↦ PolyGrowth.add) PolyGrowth.zero fun _ _ ↦ hA _
  · simpa only [Finset.sum_apply] using
      (eventually_all.mpr hf).mono fun _ ↦ JetBoundAt.pi

end

theorem clm_apply {f : ∀ i, E i → F i →L[ℝ] G i} {g : ∀ i, E i → F i}
    (hf : TameAt f x) (hg : TameAt g x) :
    TameAt (fun i y ↦ f i y (g i y)) x :=
  binary hf hg (· * ·) PolyGrowth.mul JetBoundAt.clm_apply

variable {𝕜 : Type} [RCLike 𝕜]

theorem smul [∀ i, NormedSpace 𝕜 (F i)] [∀ i, IsScalarTower ℝ 𝕜 (F i)]
    {g : ∀ i, E i → 𝕜} (hg : TameAt g x) (hf : TameAt f x) :
    TameAt (fun i y ↦ g i y • f i y) x :=
  binary hg hf (· * ·) PolyGrowth.mul JetBoundAt.smul

theorem mul {f g : ∀ i, E i → 𝕜} (hf : TameAt f x) (hg : TameAt g x) :
    TameAt (fun i y ↦ f i y * g i y) x :=
  hf.smul hg

end TameAt

/-! ## Smooth representative calculus -/

variable {X Y Z : Type} [Model X E] [Model Y F] [Model Z G]
variable {u : X → Y} {S : Set X}

namespace SMRepOn

theorem mono (h : SMRepOn f u S) {T : Set X} (ht : T ⊆ S) : SMRepOn f u T where
  tameOn _ _ ha := h.tameOn (ht ha)
  repOn _ _ ha := h.repOn (ht ha)

theorem congr (h : SMRepOn f u S) {v : X → Y} (hv : Set.EqOn v u S) : SMRepOn f v S where
  tameOn := h.tameOn
  repOn _ _ ha hx := hv ha ▸ h.repOn ha hx

theorem comp {g : ∀ i, F i → G i} {v : Y → Z} {T : Set Y}
    (hg : SMRepOn g v T) (hf : SMRepOn f u S) (hst : Set.MapsTo u S T) :
    SMRepOn (fun i x ↦ g i (f i x)) (fun x ↦ v (u x)) S where
  tameOn _ _ ha hx := (hg.tameOn (hst ha) (hf.repOn ha hx)).comp (hf.tameOn ha hx)
  repOn _ _ ha hx := hg.repOn (hst ha) (hf.repOn ha hx)

theorem comp_univ {g : ∀ i, F i → G i} {v : Y → Z}
    (hg : SMRep g v) (hf : SMRepOn f u S) :
    SMRepOn (fun i x ↦ g i (f i x)) (fun x ↦ v (u x)) S :=
  hg.comp hf (Set.mapsTo_univ ..)

theorem id [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelNorm X E] :
    SMRepOn (fun _ x ↦ x) (fun x ↦ x) S where
  tameOn _ _ _ hx := TameAt.id hx.poly
  repOn _ _ _ hx := hx

theorem prodMk {g : ∀ i, E i → G i} {v : X → Z}
    (hf : SMRepOn f u S) (hg : SMRepOn g v S) :
    SMRepOn (fun i x ↦ (f i x, g i x)) (fun x ↦ (u x, v x)) S where
  tameOn _ _ ha hx := (hf.tameOn ha hx).prodMk (hg.tameOn ha hx)
  repOn _ _ ha hx := (hf.repOn ha hx).prod (hg.repOn ha hx)

theorem fst {f : ∀ i, E i → F i × G i} {u : X → Y × Z} (hf : SMRepOn f u S) :
    SMRepOn (fun i x ↦ (f i x).1) (fun x ↦ (u x).1) S where
  tameOn _ _ ha hx := (hf.tameOn ha hx).fst
  repOn _ _ ha hx := (hf.repOn ha hx).fst

theorem snd {f : ∀ i, E i → F i × G i} {u : X → Y × Z} (hf : SMRepOn f u S) :
    SMRepOn (fun i x ↦ (f i x).2) (fun x ↦ (u x).2) S where
  tameOn _ _ ha hx := (hf.tameOn ha hx).snd
  repOn _ _ ha hx := (hf.repOn ha hx).snd

section
variable {ι : Type} [Fintype ι] {H : ι → ℕ → Type}
variable [∀ j i, NormedAddCommGroup (H j i)] [∀ j i, NormedSpace ℝ (H j i)]
variable {W : ι → Type} [∀ j, Model (W j) (H j)]

theorem proj {f : ∀ i, E i → ∀ j, H j i} {u : X → ∀ j, W j}
    (j : ι) (hf : SMRepOn f u S) :
    SMRepOn (fun i x ↦ f i x j) (fun x ↦ u x j) S where
  tameOn _ _ ha hx := (hf.tameOn ha hx).proj j
  repOn _ _ ha hx := hf.repOn ha hx j

theorem pi {f : ∀ j i, E i → H j i} {u : ∀ j, X → W j}
    (hf : ∀ j, SMRepOn (f j) (u j) S) :
    SMRepOn (fun i x j ↦ f j i x) (fun x j ↦ u j x) S where
  tameOn _ _ ha hx := TameAt.pi fun j ↦ (hf j).tameOn ha hx
  repOn _ _ ha hx j := (hf j).repOn ha hx

end

variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelNorm Y F]

theorem congr_represents (hf : SMRepOn f u S) {g : ∀ i, E i → F i}
    (h : ∀ ⦃x z⦄, z ∈ S → Represents x z → Ev i, g i =ᶠ[𝓝 (x i)] f i) :
    SMRepOn g u S where
  tameOn _ _ ha hx := (hf.tameOn ha hx).congr (h ha hx)
  repOn _ _ ha hx := (hf.repOn ha hx).congr ((h ha hx).mono fun _ hg ↦ hg.eq_of_nhds.symm)

theorem const {c : ∀ i, F i} {d : Y} (hc : Represents c d) :
    SMRepOn (fun i _ ↦ c i) (fun _ ↦ d) S where
  tameOn _ _ _ _ := TameAt.const hc.poly
  repOn _ _ _ _ := hc

theorem zero : SMRepOn (fun _ _ ↦ 0) (fun _ ↦ (0 : Y)) S :=
  .const Represents.zero

theorem neg (hf : SMRepOn f u S) :
    SMRepOn (fun i x ↦ -f i x) (fun x ↦ -u x) S where
  tameOn _ _ ha hx := (hf.tameOn ha hx).neg
  repOn _ _ ha hx := (hf.repOn ha hx).neg

theorem add {g : ∀ i, E i → F i} {v : X → Y}
    (hf : SMRepOn f u S) (hg : SMRepOn g v S) :
    SMRepOn (fun i x ↦ f i x + g i x) (fun x ↦ u x + v x) S where
  tameOn _ _ ha hx := (hf.tameOn ha hx).add (hg.tameOn ha hx)
  repOn _ _ ha hx := (hf.repOn ha hx).add (hg.repOn ha hx)

theorem sub {g : ∀ i, E i → F i} {v : X → Y}
    (hf : SMRepOn f u S) (hg : SMRepOn g v S) :
    SMRepOn (fun i x ↦ f i x - g i x) (fun x ↦ u x - v x) S where
  tameOn _ _ ha hx := (hf.tameOn ha hx).sub (hg.tameOn ha hx)
  repOn _ _ ha hx := (hf.repOn ha hx).sub (hg.repOn ha hx)

theorem smul {f : ∀ i, E i → ℝ} {u : X → 𝓡} {g : ∀ i, E i → F i} {v : X → Y}
    (hf : SMRepOn f u S) (hg : SMRepOn g v S) :
    SMRepOn (fun i x ↦ f i x • g i x) (fun x ↦ u x • v x) S where
  tameOn _ _ ha hx := (hf.tameOn ha hx).smul (hg.tameOn ha hx)
  repOn _ _ ha hx := (hf.repOn ha hx).smul (hg.repOn ha hx)

variable {𝕜 : Type} [RCLike 𝕜]

theorem one : SMRepOn (fun _ _ ↦ 1) (fun _ ↦ (1 : Col 𝕜)) S :=
  .const Represents.one

theorem mul {f g : ∀ i, E i → 𝕜} {u v : X → Col 𝕜}
    (hf : SMRepOn f u S) (hg : SMRepOn g v S) :
    SMRepOn (fun i x ↦ f i x * g i x) (fun x ↦ u x * v x) S where
  tameOn _ _ ha hx := (hf.tameOn ha hx).mul (hg.tameOn ha hx)
  repOn _ _ ha hx := (hf.repOn ha hx).mul (hg.repOn ha hx)

theorem pow {f : ∀ i, E i → 𝕜} {u : X → Col 𝕜} (hf : SMRepOn f u S) (n : ℕ) :
    SMRepOn (fun i x ↦ f i x ^ n) (fun x ↦ u x ^ n) S := by
  induction n with
  | zero =>
    simp only [pow_zero]
    exact one
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul hf

theorem sum {ι : Type*} {s : Finset ι} {f : ι → ∀ i, E i → F i} {u : ι → X → Y}
    (hf : ∀ j ∈ s, SMRepOn (f j) (u j) S) :
    SMRepOn (fun i x ↦ ∑ j ∈ s, f j i x) (fun x ↦ ∑ j ∈ s, u j x) S := by
  simp_rw [← Finset.sum_apply]
  exact sum_induction₂ (fun f u ↦ SMRepOn f u S) zero add hf

end SMRepOn
end

/-! ## Descending smooth representatives

If an internal function is tame at all representatives, it induces a
regular nearly-internal function. The domain can be arbitrary.
-/

open Metric

variable {X : Type} {E : ℕ → Type} [Model X E]
variable [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
variable [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelNorm X E]
variable {Y : Type} {F : ℕ → Type} [Model Y F]
variable [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelNorm Y F]

section

variable {x : ∀ i, E i} {z : X}

/-- Overspill: if an increasing sequence of internal predicates covers
the representatives of a point, one predicate holds on an inverse
polynomial neighborhood. -/
theorem Rep.overspill (hx : Represents x z) (p : ℕ → ∀ i, E i → Prop)
    (hp : Monotone p) (h : ∀ y, Represents y z → ∃ k, Ev i, p k i (y i)) :
    ∃ k : ℕ, Ev i, ∀ y ∈ closedBall (x i) (scalePower (-(k : ℝ)) i), p k i y := by
  by_contra hn
  have hbad (k : ℕ) : Ev i, ∃ y ∈ closedBall (x i) (scalePower (-(k : ℝ)) i), ¬ p k i y := by
    have := holds_not.mpr (not_exists.mp hn k)
    push Not at this
    exact this
  let q (k : ℕ) (i : ℕ) (y : E i) := y ∈ closedBall (x i) (scalePower (-(k : ℝ)) i) ∧ ¬ p k i y
  have hq : Antitone q := by
    intro k m hm i y hy
    exact ⟨closedBall_subset_closedBall (scalePower_mono (by gcongr) _) hy.1,
      fun h ↦ hy.2 (hp hm i y h)⟩
  obtain ⟨y, hy⟩ := saturation_decreasing q hq hbad
  have hry : Represents y z := by
    apply hx.congr_rapid
    rw [rapid_iff_le_scalePower]
    intro a
    obtain ⟨k, hk⟩ := exists_nat_gt (-a)
    have hk' := hy k
    internal i
    rw [Pi.sub_apply, ← dist_eq_norm]
    exact le_trans hk'.1 (scalePower_mono (neg_le.mp hk.le) i)
  obtain ⟨k, hk⟩ := h y hry
  obtain ⟨i, h₁, h₂⟩ := ((hy k).and hk).exists
  exact h₁.2 h₂

variable {g : ∀ i, E i → F i} {S : Set X}

theorem TameOn.jetOn (hg : TameOn g S) (hz : z ∈ S) (hx : Represents x z) (k : ℕ) :
    ∃ a : ℝ, Ev i, JetBoundOn k 1 1 (g i)
      (closedBall (x i) (scalePower (-a) i)) (scalePower a i) := by
  obtain ⟨m, hm⟩ := Rep.overspill hx (fun n i y ↦ JetBoundAt k 1 1 (g i) y (scalePower n i))
    (fun _ _ h i _ hj ↦ hj.weaken (scalePower_mono (by gcongr) i)) (by
      intro y hy
      obtain ⟨A, hA, h⟩ := (hg hz hy).jetAt k
      obtain ⟨a, ha⟩ := hA
      obtain ⟨m, hm⟩ := exists_nat_gt a
      have hb := ha.lt_scalePower hm
      refine ⟨m, ?_⟩
      internal i
      exact h.weaken ((le_abs_self _).trans hb.le))
  exact ⟨_, hm⟩

theorem TameOn.rapid (hg : TameOn g S) (hz : z ∈ S)
    {y : ∀ i, E i} (hy : Represents y z) (hx : Represents x z) :
    Rapid (fun i ↦ g i (y i) - g i (x i)) := by
  obtain ⟨a, h⟩ := hg.jetOn hz hx 1
  have hr := hy.rapid_sub hx
  have hy' := rapid_iff_le_scalePower.mp hr (-a)
  apply (polyGrowth_scalePower a).mul_bound_rapid hr
  internal i
  rw [Real.norm_eq_abs, abs_scalePower]
  exact (convex_closedBall ..).norm_image_sub_le_of_norm_fderiv_le
    (fun _ hw ↦ (h _ hw).smooth.differentiableAt (by simp))
    (fun _ hw ↦ by simpa using (h _ hw).fderiv_le one_pos le_rfl)
    (mem_closedBall_self (scalePower_pos ..).le)
    (mem_closedBall_iff_norm.mpr hy')

variable (Y) in
theorem TameOn.exists_sMRepOn (hg : TameOn g S) :
    ∃ f : X → Y, SMRepOn g f S := by
  refine ⟨(fun z ↦ realiz Y (fun i ↦ g i (reprSeq z i))), hg, ?_⟩
  intro x z hz hx
  have hz' := represents_reprSeq z
  exact (represents_realiz (hg hz hz').value).congr_rapid (hg.rapid hz hx hz')

omit [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelNorm X E] in
theorem TameOn.fderiv (hg : TameOn g S) : TameOn (fun i ↦ fderiv ℝ (g i)) S :=
  fun _ _ hz hx ↦ (hg hz hx).fderiv

/-- Arbitrarily precise linearization on inverse-polynomial balls. -/
private theorem tame_linear (h : TameOn g S) (hz : z ∈ S) (hx : Represents x z) (a : ℝ) :
    ∃ k : ℕ, Ev i, ∀ y, ‖y - x i‖ ≤ scalePower (-(k : ℝ)) i →
      ‖g i y - g i (x i) - fderiv ℝ (g i) (x i) (y - x i)‖ ≤ scalePower a i * ‖y - x i‖ := by
  let p (i : ℕ) (y : E i) :=
    DifferentiableAt ℝ (g i) y ∧ ‖fderiv ℝ (g i) y - fderiv ℝ (g i) (x i)‖ ≤ scalePower a i
  obtain ⟨k, hk⟩ := Rep.overspill hx (fun _ ↦ p) monotone_const (fun y hy ↦ ⟨0, holds_and.mpr
    ⟨((h hz hy).contDiffAt 1).mono fun _ h ↦ h.differentiableAt (by simp),
      rapid_iff_le_scalePower.mp (h.fderiv.rapid hz hy hx) _⟩⟩)
  exact ⟨k, hk.mono fun _ hi _ hy ↦ (convex_closedBall ..).norm_image_sub_le_of_norm_fderiv_le'
    (fun _ hv ↦ (hi _ hv).1) (fun _ hv ↦ (hi _ hv).2)
    (mem_closedBall_self (scalePower_pos ..).le) (mem_closedBall_iff_norm.mpr hy)⟩

variable {f : X → Y}

namespace SMRepOn

theorem hasFDerivWithinAt (h : SMRepOn g f S) (hz : z ∈ S) (hx : Represents x z)
    {L : DCol (fun i ↦ E i →L[ℝ] F i)} (hL : Represents (fun i ↦ fderiv ℝ (g i) (x i)) L) :
    HasFDerivWithinAt f (actCLM X Y L) S z := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨k, hk⟩ := tame_linear h.tameOn hz hx (Real.log c)
  apply Metric.mem_nhdsWithin_iff.mpr
  refine ⟨Real.exp (-(k : ℝ)), Real.exp_pos _, ?_⟩
  rintro w ⟨hdist, hw⟩
  obtain ⟨y, hy⟩ := exists_represents w
  have hdiff := hy.sub hx
  have hnear := hdiff.eventually_lt (mem_ball_iff_norm.mp hdist)
  have hr := (((h.repOn hw hy).sub (h.repOn hz hx)).sub (hL.actCLM Y hdiff))
  have hb := hr.norm_le_norm_of_ev ((represents_cpowN (Real.log c)).smul hdiff) (by
    internal i
    rw [norm_smul, Real.norm_eq_abs, abs_scalePower]
    exact hk _ hnear.le)
  rwa [norm_smul, norm_cpowN, Real.exp_log hc] at hb

private theorem tangent (h : SMRepOn g f S) :
    ∃ D : X → X →L[𝓡] Y,
      (∀ z ∈ S, HasFDerivWithinAt f (D z) S z) ∧
      SMRepOn (fun i p ↦ fderiv ℝ (g i) p.1 p.2)
        (fun p : X × X ↦ D p.1 p.2) (S ×ˢ Set.univ) := by
  obtain ⟨d, hd⟩ := h.tameOn.fderiv.exists_sMRepOn (DCol (fun i ↦ E i →L[ℝ] F i))
  refine ⟨(fun z ↦ actCLM X Y (d z)),
    (fun z hz ↦ h.hasFDerivWithinAt hz (represents_reprSeq z) (hd.repOn hz (represents_reprSeq z))),
    ?_, ?_⟩
  · intro x z hz hx
    have hi := TameAt.id hx.poly
    exact ((hd.tameOn hz.1 hx.fst).comp hi.fst).clm_apply hi.snd
  · exact fun _ _ hz hx ↦ (hd.repOn hz.1 hx.fst).actCLM Y hx.snd

omit [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelNorm X E]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelNorm Y F] in
theorem niOn (h : SMRepOn g f S) : NearlyInternalOn f S := ⟨_, h.repOn⟩

/-- Descent: smooth representation implies regularity. -/
theorem regOn (h : SMRepOn g f S) : RegularOn f S := by
  intro n
  induction n generalizing X E with
  | zero => exact h.niOn
  | succ n ih =>
    obtain ⟨d, hd, h'⟩ := h.tangent
    exact ⟨h.niOn, d, hd, ih h'⟩

theorem fderiv_apply (h : SMRepOn g f S) (hz : z ∈ S) (hx : Represents x z)
    (hS : UniqueDiffWithinAt 𝓡 S z)
    {v : X} {u : ∀ i, E i} (hv : Represents u v) :
    Represents (fun i ↦ fderiv ℝ (g i) (x i) (u i)) (fderivWithin 𝓡 f S z v) := by
  obtain ⟨d, hd, ht⟩ := h.tangent
  rw [(hd z hz).fderivWithin hS]
  exact ht.repOn ⟨hz, trivial⟩ (hx.prod hv)

theorem cd (h : SMRepOn g f S) (hS : UniqueDiffOn 𝓡 S)
    {v : X} {u : ∀ i, E i} (hv : Represents u v) :
    SMRepOn (fun i x ↦ fderiv ℝ (g i) x (u i)) (dirDerivWithin S v f) S where
  tameOn _ _ hz hx := (h.tameOn.fderiv hz hx).clm_apply (TameAt.const hv.poly)
  repOn _ _ hz hx := h.fderiv_apply hz hx (hS _ hz) hv

end SMRepOn

omit [Scale] in
theorem iteratedFDeriv_apply_succ
    {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {g : A → B} {a : A} {k : ℕ} (hg : ContDiffAt ℝ (k + 1) g a)
    (u : Fin (k + 1) → A) :
    iteratedFDeriv ℝ (k + 1) g a u =
      fderiv ℝ (fun b ↦ iteratedFDeriv ℝ k g b (Fin.tail u)) a (u 0) := by
  exact (hg.differentiableAt_iteratedFDeriv (by norm_cast; omega)).iteratedFDeriv_succ_apply_left'

theorem SMRepOn.cds (h : SMRepOn g f S) (hS : UniqueDiffOn 𝓡 S)
    {k : ℕ} {v : Fin k → X} {u : ∀ i, Fin k → E i} (hv : ∀ j, Represents (fun i ↦ u i j) (v j)) :
    SMRepOn (fun i x ↦ iteratedFDeriv ℝ k (g i) x (u i)) (cds S (List.ofFn v) f) S := by
  induction k with
  | zero => simpa [AsymptoticField.cds]
  | succ k ih =>
    rw [List.ofFn_succ, AsymptoticField.cds]
    have hs := ih (u := fun i ↦ Fin.tail (u i)) (v := Fin.tail v) (fun _ ↦ hv _)
    apply (hs.cd hS (hv 0)).congr_represents
    intro x z hz hx
    refine ((h.tameOn hz hx).contDiffAt (k + 1)).mono fun i hg ↦ ?_
    refine (hg.eventually (by simp)).mono fun _ hg ↦ iteratedFDeriv_apply_succ ?_ _
    simpa using hg

end

/-! ## Exact inversion on representative fibres

At a point of injective (resp. surjective) derivative, a smooth representative
gives an injection (resp. surjection, assuming completeness) between the
representative fibres, modulo eventual **equality**, not just rapid decay.
For instance, in finite dimensions this helps lift chart embeddings.

We need unique differentiation on the set at that point.
Injectivity/surjectivity are handled separately. Key: applying a raw
difference quotient at rapid scales also realizes the derivative.
Thus two distinct raw preimages would give a *normalized*
displacement in the kernel; in the opposite direction, we can use
normalized discrepancies to make Newton corrections (bounded cost
and geometric decrease in the error). Saturation gives the
uniformity needed to iterate this in a ball.
-/

namespace SMRepOn

open Function Topology

variable {g : ∀ i, E i → F i} {S : Set X} {f : X → Y} {z : X} {x x' : ∀ i, E i}

/-- Even a difference quotient with a rapidly decaying step represents the derivative. -/
theorem slope_represents (h : SMRepOn g f S) (hz : z ∈ S)
    (hS : UniqueDiffWithinAt 𝓡 S z)
    (hx : Represents x z) {v : X} {u : ∀ i, E i} (hu : Represents u v)
    {r : RepresentativeSequence ℝ} (hr : Rapid r) (hne : Ev i, r i ≠ 0) :
    Represents (fun i ↦ (r i)⁻¹ • (g i (x i + r i • u i) - g i (x i)))
      (fderivWithin 𝓡 f S z v) := by
  refine (h.fderiv_apply hz hx hS hu).congr_rapid (rapid_iff_le_scalePower.mpr fun a ↦ ?_)
  obtain ⟨b, hb⟩ := polyGrowth_iff_le_scalePower.mp hu.poly
  obtain ⟨k, hk⟩ := tame_linear h.tameOn hz hx (a - b)
  have hnear := rapid_iff_le_scalePower.mp (hr.smul hu.poly) (-(k : ℝ))
  internal i
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hne)
  rw [← norm_smul, Pi.sub_apply, smul_sub, smul_inv_smul₀ hne, ← map_smul]
  have hm := hk (x i + r i • u i) (by rwa [add_sub_cancel_left])
  rw [add_sub_cancel_left, norm_smul, mul_left_comm] at hm
  refine hm.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact (mul_le_mul_of_nonneg_left hb (scalePower_pos _ _).le).trans_eq
    (by rw [← scalePower_add_apply, sub_add_cancel])

private theorem normalized (hne : Ev i, x i ≠ 0) :
    ∃ v : X, Represents (fun i ↦ ‖x i‖⁻¹ • x i) v ∧ v ≠ 0 := by
  have hn : Ev i, ‖‖x i‖⁻¹ • x i‖ = 1 :=
    hne.mono fun _ hh ↦ by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀
      (norm_ne_zero_iff.mpr hh)]
  obtain ⟨v, hv⟩ := (poly_iff_represents (X := X)).mp
    ((PolyGrowth.const (1 : ℝ)).mono (hn.mono fun _ hh ↦ hh.le.trans (by simp)))
  refine ⟨v, hv, norm_ne_zero_iff.mp ?_⟩
  rw [hv.norm_eq_norm_of_ev (Represents.one (𝕜 := ℝ)) (by simpa using hn), norm_one]
  exact one_ne_zero

theorem inj_reps (h : SMRepOn g f S) (hz : z ∈ S)
    (hS : UniqueDiffWithinAt 𝓡 S z)
    (hi : Injective (fderivWithin 𝓡 f S z))
    (hx : Represents x z) (hx' : Represents x' z)
    (he : Ev i, g i (x i) = g i (x' i)) : Ev i, x i = x' i := by
  by_contra hn
  have hne : Ev i, (x' - x) i ≠ 0 := (holds_not.mpr hn).mono fun _ hh ↦
    sub_ne_zero.mpr (Ne.symm hh)
  obtain ⟨v, hv, hv'⟩ := normalized (X := X) hne
  have hr := h.slope_represents hz hS hx hv (hx'.rapid_sub hx).mag
    (hne.mono fun _ hh ↦ norm_ne_zero_iff.mpr hh)
  refine hv' ((injective_iff_map_eq_zero _).mp hi v (hr.zero_iff.mpr (Rapid.of_zero ?_)))
  internal i
  rw [mag_apply, smul_inv_smul₀ (norm_ne_zero_iff.mpr hne), Pi.sub_apply,
    add_sub_cancel, he, sub_self, smul_zero]

theorem eventually_injOn (h : SMRepOn g f S) (ho : IsOpen S) (hi : Set.InjOn f S)
    (hd : ∀ z ∈ S, Injective (fderiv 𝓡 f z)) {U : ∀ i, Set (E i)}
    (capture : ∀ x, (Ev i, x i ∈ U i) → ∃ z ∈ S, Represents x z) :
    Ev i, Set.InjOn (g i) (U i) := by
  unfold Set.InjOn
  nonstandard
  intro x hx y hy he
  obtain ⟨z, hz, rz⟩ := capture x hx
  obtain ⟨w, hw, rw⟩ := capture y hy
  obtain rfl := hi hz hw ((h.repOn hz rz).eq_of_eq (h.repOn hw rw) he)
  refine h.inj_reps hz (ho.uniqueDiffOn _ hz) ?_ rz rw he
  rw [fderivWithin_of_isOpen ho hz]
  exact hd _ hz

theorem inj_fderiv (h : SMRepOn g f S) (hz : z ∈ S)
    (hS : UniqueDiffWithinAt 𝓡 S z)
    (hi : Injective (fderivWithin 𝓡 f S z))
    (hx : Represents x z) :
    Ev i, Injective (fderiv ℝ (g i) (x i)) := by
  simp only [injective_iff_map_eq_zero]
  nonstandard
  intro u hu
  by_contra hn
  obtain ⟨v, hv, hv'⟩ := normalized (X := X) (holds_not.mpr hn)
  refine hv' ((injective_iff_map_eq_zero _).mp hi v
    ((h.fderiv_apply hz hx hS hv).zero_iff.mpr (Rapid.of_zero ?_)))
  internal i
  rw [map_smul, hu, smul_zero]

omit [Scale] in
/-- Iterate local corrections with geometric decrease of an error. -/
private theorem correct {M : Type} [MetricSpace M] [CompleteSpace M]
    (a : M) (e : M → ℝ) (he : ∀ x, 0 ≤ e x)
    {c r : ℝ} (hc : 0 ≤ c) (hr : 2 * (c * e a) ≤ r)
    (h : ∀ x ∈ closedBall a r, ContinuousAt e x ∧
      ∃ y, dist y x ≤ c * e x ∧ e y ≤ (1 / 2) * e x) :
    ∃ b, dist b a ≤ 2 * (c * e a) ∧ e b = 0 := by
  have : Nonempty M := ⟨a⟩
  choose! g hg hg' using fun x hx ↦ (h x hx).2
  let x : ℕ → M := Nat.rec a fun _ ↦ g
  have lb n := mul_nonneg zero_le_two (mul_nonneg hc (he (x n)))
  have hb n : dist (x n) a ≤ 2 * (c * e a) := by
    suffices dist (x n) a + 2 * (c * e (x n)) ≤ 2 * (c * e a) from
      (le_add_of_nonneg_right (lb n)).trans this
    induction n with
    | zero => rw [show x 0 = a from rfl, dist_self, zero_add]
    | succ n ih =>
      have hn : x n ∈ closedBall a r :=
        (le_add_of_nonneg_right (lb n)).trans (ih.trans hr)
      change dist (g (x n)) a + 2 * (c * e (g (x n))) ≤ _
      linarith only [ih, dist_triangle (g (x n)) (x n) a, hg _ hn,
        mul_le_mul_of_nonneg_left (hg' _ hn) hc]
  have hx n : x n ∈ closedBall a r := (hb n).trans hr
  have hs n : e (x (n + 1)) ≤ 1 / 2 * e (x n) := hg' _ (hx n)
  obtain ⟨b, hl⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (f := x) _ (c * e a) one_half_lt_one fun n ↦ by
      rw [dist_comm, mul_assoc, mul_comm (e a)]
      exact (hg _ (hx n)).trans (mul_le_mul_of_nonneg_left
        (le_geom (u := e ∘ x) (by norm_num) n fun k _ ↦ hs k) hc))
  have hd := le_of_tendsto' (hl.dist tendsto_const_nhds) hb
  have ht := (h b (hd.trans hr)).1.tendsto.comp hl
  have := le_of_tendsto_of_tendsto' (ht.comp (tendsto_add_atTop_nat 1))
    (ht.const_mul (1 / 2)) hs
  exact ⟨b, hd, by linarith only [this, he b]⟩

/-- A single Newton correction using a preimage of the normalized discrepancy. -/
private theorem step_represents (h : SMRepOn g f S) (hz : z ∈ S)
    (hS : UniqueDiffWithinAt 𝓡 S z)
    (hs : Surjective (fderivWithin 𝓡 f S z))
    (hx : Represents x z) {y : ∀ i, F i} (hy : Represents y (f z)) :
    ∃ k : ℕ, Ev i, ∃ b,
      dist b (x i) ≤ scalePower k i * ‖y i - g i (x i)‖ ∧
      ‖y i - g i b‖ ≤ 1 / 2 * ‖y i - g i (x i)‖ := by
  by_cases he : Ev i, y i - g i (x i) = 0
  · exact ⟨0, he.mono fun i hh ↦ ⟨x i, by simp [hh]⟩⟩
  let r i := ‖y i - g i (x i)‖
  have hr : Rapid r := (hy.rapid_sub (h.repOn hz hx)).mag
  have hp : Ev i, 0 < r i := (holds_not.mpr he).mono fun _ hh ↦ norm_pos_iff.mpr hh
  obtain ⟨w, hw, -⟩ := normalized (X := Y) (holds_not.mpr he)
  obtain ⟨v, hv⟩ := hs w
  obtain ⟨u, hu⟩ := exists_represents v
  have hr' := (hw.eq_iff (h.slope_represents hz hS hx hu hr
    (hp.mono fun _ hh ↦ hh.ne'))).mp hv.symm
  have hd := rapid_iff_le_scalePower.mp hr' (-1)
  obtain ⟨a, ha⟩ := hu.poly
  obtain ⟨k, hk⟩ := exists_nat_gt a
  have hk' := ha.lt_scalePower hk
  refine ⟨k, ?_⟩
  internal i
  refine ⟨x i + r i • u i, ?_, ?_⟩
  · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hp.le, mul_comm]
    exact mul_le_mul_of_nonneg_right hk'.le hp.le
  · rw [Pi.sub_apply, ← smul_sub, sub_sub_sub_cancel_right, norm_smul, norm_inv,
      norm_norm, inv_mul_le_iff₀ hp] at hd
    rw [mul_comm]
    refine hd.trans (mul_le_mul_of_nonneg_left ?_ hp.le)
    rw [scalePower_neg, Pi.inv_apply, scalePower_one, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (Scale.two i)

theorem surj_reps [∀ i, CompleteSpace (E i)] (h : SMRepOn g f S) (hz : z ∈ S)
    (hS : UniqueDiffWithinAt 𝓡 S z)
    (hs : Surjective (fderivWithin 𝓡 f S z))
    {y : ∀ i, F i} (hy : Represents y (f z)) :
    ∃ x, Represents x z ∧ Ev i, g i (x i) = y i := by
  obtain ⟨a, ha⟩ := exists_represents z
  let e i x := ‖y i - g i x‖
  let p (k : ℕ) (i : ℕ) (x : E i) :=
    ContinuousAt (e i) x ∧
    ∃ b, dist b x ≤ scalePower k i * e i x ∧ e i b ≤ 1 / 2 * e i x
  have hp : Monotone p := by
    rintro k l hkl i x ⟨h₁, b, h₂, h₃⟩
    exact ⟨h₁, b, h₂.trans (mul_le_mul_of_nonneg_right (scalePower_mono (by gcongr) i)
      (norm_nonneg _)), h₃⟩
  obtain ⟨k, hk⟩ := Rep.overspill ha p hp (fun x hx ↦ by
    obtain ⟨k, hk⟩ := h.step_represents hz hS hs hx hy
    exact ⟨k, holds_and.mpr ⟨((h.tameOn hz hx).contDiffAt 0).mono fun _ hh ↦
      (continuousAt_const.sub hh.continuousAt).norm, hk⟩⟩)
  let d i := 2 * (scalePower k i * e i (a i))
  have hd : Rapid d := (PolyGrowth.const _).mul_rapid ((polyGrowth_scalePower _).mul_rapid
    (hy.rapid_sub (h.repOn hz ha)).mag)
  have hb : Ev i, ∃ b, dist b (a i) ≤ d i ∧ e i b = 0 := by
    have hd' := rapid_iff_le_scalePower.mp hd (-(k : ℝ))
    internal i
    exact correct (a i) (e i) (fun _ ↦ norm_nonneg _) (scalePower_pos _ i).le
      ((le_abs_self _).trans hd') hk
  nonstandard at hb
  obtain ⟨b, hb, hb'⟩ := hb
  refine ⟨b, ha.congr_rapid (hd.mono ?_), ?_⟩
  · internal i [hb]
    rw [dist_eq_norm] at hb
    exact hb.trans (le_abs_self _)
  · internal i [hb']
    exact (sub_eq_zero.mp (norm_eq_zero.mp hb')).symm

end SMRepOn
end SmoothRepresentative

end

end OAI.Analysis.AsymptoticField
