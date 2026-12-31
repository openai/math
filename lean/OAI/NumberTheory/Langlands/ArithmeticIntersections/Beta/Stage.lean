module

public import OAI.NumberTheory.Langlands.BLine.Box.TrunkDef
public import OAI.NumberTheory.Langlands.BLine.Dirichlet
public import OAI.NumberTheory.Langlands.JensenTest.Test
public import OAI.NumberTheory.Langlands.BLine.Box.Trunk
import OAI.NumberTheory.Langlands.BLine.PSHBasic

/-!
# Jensen comparisons on chamber collars

Scalar-test framework. We represent harmonic prescriptions as bounded shifts
on a stage (center plus germs along the boundary); values not seen by the stage,
or values away from the collars, can be chosen by any bounded extension. The
sets of samples will include both finite terminal lists (blade theorem) and
infinite lists of classical points (boundary theorem).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta

open BLine Filter Topology

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]

/-- Abstract stage for readings on a center and collars of a chamber. -/
structure Stage (b : Box K) (Ω : Type) where
  center : K
  mem : pt center ∈ b.trunk
  o : Ω
  read : BLine K → K → Ω

namespace Stage

variable {Ω : Type} {b : Box K} (s : Stage b Ω)

/-- Function read near vertex x. -/
abbrev germ {α} (f : Ω → α) (x : BLine K) : K → α :=
  f ∘ s.read x

/-- Synchrony with an actual interior family: equality at center and
distance vanishing at collars, through the trunk. -/
structure Link {α : Type*} [PseudoMetricSpace α] (f : Ω → α) (F : K → α) : Prop where
  center : f s.o = F s.center
  near : ∀ x ∈ b.bd,
    Tendsto (fun z ↦ dist (s.germ f x z) (F z)) (x.cn ⊓ 𝓟 (pt ⁻¹' b.trunk)) (𝓝 0)

section
variable {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]

theorem link_const (x : α) : s.Link (fun _ ↦ x) (fun _ ↦ x) where
  center := rfl
  near _ _ := by simpa [germ] using tendsto_const_nhds (x := (0 : ℝ))

variable {s} {f : Ω → α} {F : K → α}

theorem Link.map (h : s.Link f F) {φ : α → β} (hφ : UniformContinuous φ) :
    s.Link (fun i ↦ φ (f i)) (fun z ↦ φ (F z)) where
  center := congrArg φ h.center
  near x hx :=
    let t := tendsto_uniformity_iff_dist_tendsto_zero
      (f := fun z ↦ (s.germ f x z, F z)) |>.mpr (h.near x hx)
    tendsto_uniformity_iff_dist_tendsto_zero.mp (Tendsto.comp hφ t)

theorem Link.pair (h : s.Link f F) {g : Ω → β} {G : K → β} (k : s.Link g G) :
    s.Link (fun i ↦ (f i, g i)) (fun z ↦ (F z, G z)) where
  center := Prod.ext h.center k.center
  near x hx := by simpa [Prod.dist_eq] using (h.near x hx).max (k.near x hx)

end

variable [IsAlgClosed K]

def edge (f : Ω → ℝ) : ℝ :=
  ∑ x ∈ b.bd, b.weight (pt s.center) x * extend (s.germ f x) x

structure Shifts (f : Ω → ℝ) : Prop where
  bounded : HasBound f
  harm : ∀ x ∈ b.bd, HarmAt x (s.germ f x)
  center : f s.o = s.edge f

theorem shifts_const (c : ℝ) : s.Shifts (fun _ ↦ c) where
  bounded := .const _
  harm _ _ := harmAt_const c
  center := by
    simp [edge, germ, Function.comp_def, ← Finset.sum_mul, b.sum_weight (b.trunk_subset s.mem)]

def shifts : Submodule ℝ (Ω → ℝ) where
  carrier := {f | s.Shifts f}
  zero_mem' := s.shifts_const _
  add_mem' := by
    rintro f g ⟨bf, hf, cf⟩ ⟨bg, hg, cg⟩
    refine ⟨bf.add bg, fun x hx ↦ (hf x hx).add (hg x hx), ?_⟩
    rw [Pi.add_apply, cf, cg, edge, edge, edge, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [← mul_add, ← (hf x hx).extend_add (hg x hx)]
    rfl
  smul_mem' := by
    rintro c f ⟨bf, hf, cf⟩
    refine ⟨bf.const_mul c, fun x hx ↦ (hf x hx).const_mul c, ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, cf, edge, edge, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [mul_left_comm, ← (hf x hx).extend_const_mul]
    rfl

/-- A mean recovering weighted boundary extensions. -/
def Source (μ : Mean Ω) : Prop :=
  ∀ (f : Ω → ℝ), HasBound f → (∀ x ∈ b.bd, WPSHAt x (s.germ f x)) → μ f = s.edge f

variable {s}

/-- Dissolve a harmonic shift prescription to a single interpolant. -/
theorem Shifts.solve {f : Ω → ℝ} (hf : s.Shifts f) :
    ∃ F, HarmOn b.trunk F ∧ s.Link f F := by
  let φ x := extend (s.germ f x) x
  let F := b.interp φ
  have hF := b.harmOn_interp φ
  refine ⟨F, hF.mono b.trunk_subset, ?_, ?_⟩
  · have hc := b.trunk_subset s.mem
    dsimp only [F]
    rw [hf.center, ← (hF _ hc).extend_pt, b.extend_interp φ hc]
    rfl
  · intro x hx
    have hg : Tendsto (s.germ f x) x.cn (𝓝 (φ x)) := (hf.harm x hx).tendsto
    have ht : Tendsto F x.cn (𝓝 (φ x)) := by
      rw [← b.extend_interp_of_mem_bd φ hx]
      exact (hF _ (b.bd_subset hx)).tendsto
    simpa only [dist_self] using (hg.dist ht).mono_left
      (inf_le_left (b := 𝓟 (pt ⁻¹' b.trunk)))

def Source.test {μ} (h : s.Source μ) : JensenTest Ω where
  center := s.o
  source := μ
  h := s.shifts
  const_mem := s.shifts_const
  bounded hf := Shifts.bounded hf
  harmonic {f} hf := by
    change s.Shifts f at hf
    rw [hf.center]
    exact h _ hf.bounded (fun x hx ↦ (hf.harm x hx).wpshAt)

variable [CompleteSpace K]

theorem Link.compare {f : Ω → ℝ} {F : K → ℝ} (h : s.Link f F)
    (hf : ∀ x ∈ b.bd, WPSHAt x (s.germ f x)) (hF : WPSHOn b.trunk F) :
    f s.o ≤ s.edge f := by
  rw [h.center]
  refine Box.trunk_compare (c := fun x ↦ extend (s.germ f x) x) hF ?_ s.mem
  intro x hx a ha
  obtain ⟨d,hd,hd'⟩ := exists_between ha
  filter_upwards [(hf x hx).boundedAt.eventually_lt hd, eventually_inf_principal.mp
    ((h.near x hx).eventually (gt_mem_nhds (sub_pos.mpr hd')))] with z hz hz'
  intro h
  have hy := hz' h
  change dist (s.germ f x z) (F z) < a - d at hy
  rw [Real.dist_eq, abs_lt] at hy
  linarith

end Stage

/-- Center plus positions. -/
abbrev Places (b : Box K) := Option (b.bd : Type)

/-- Center plus collar families. -/
abbrev Collars (b : Box K) := Option (b.bd × K)

variable {b : Box K} {c : K}

open Classical in
def placeStage (h : pt c ∈ b.trunk) : Stage b (Places b) where
  center := c
  mem := h
  o := none
  read x _ := if hx : x ∈ b.bd then some ⟨x,hx⟩ else none

open Classical in
def collarStage (h : pt c ∈ b.trunk) : Stage b (Collars b) where
  center := c
  mem := h
  o := none
  read x z := if hx : x ∈ b.bd then some (⟨x,hx⟩,z) else none

set_option autoImplicit true in
set_option backward.isDefEq.respectTransparency.types false in
theorem place_germ (h : pt c ∈ b.trunk) (f : Places b → α) (x) (hx : x ∈ b.bd) :
    (placeStage h).germ f x = fun _ ↦ f (some ⟨x,hx⟩) := by
  simp [Stage.germ, placeStage, hx, Function.comp_def]

theorem collar_germ {α} (h : pt c ∈ b.trunk) (f : Collars b → α) (x) (hx : x ∈ b.bd) :
    (collarStage h).germ f x = fun z ↦ f (some (⟨x,hx⟩,z)) := by
  simp [Stage.germ, collarStage, hx, Function.comp_def]

variable [IsAlgClosed K] (h : pt c ∈ b.trunk)

def placeMean (h : pt c ∈ b.trunk) : Mean (Places b) :=
  (Mean.finset (α := (b.bd : Type)) Finset.univ (fun v ↦ b.weight (pt c) v)
    (fun v _ ↦ b.weight_nonneg (b.trunk_subset h) v)
    (by
      rw [← b.sum_weight (b.trunk_subset h)]
      exact Finset.sum_attach _ _)).map some

theorem place_edge (f) : (placeStage h).edge f = placeMean h f := by
  unfold Stage.edge
  rw [← Finset.sum_attach]
  simp [placeMean, place_germ, show (placeStage h).center = c from rfl]

theorem place_source : (placeStage h).Source (placeMean h) :=
  fun f _ _ ↦ (place_edge h f).symm

def placeTest : JensenTest (Places b) := (place_source h).test

theorem placeTest_center : (placeTest h).center = none := rfl

theorem placeTest_source (f) : (placeTest h).source f =
    ∑ x : b.bd, b.weight (pt c) x * f (some x) := rfl

theorem placeTest_mem (f) : f ∈ (placeTest h).h ↔ (placeTest h).source f = f none := by
  constructor
  · intro hf
    exact (placeTest h).harmonic hf
  · intro hf
    change (placeStage h).Shifts f
    refine ⟨HasBound.of_finite f, ?_, by rw [place_edge]; exact hf.symm⟩
    intro x hx
    rw [place_germ _ _ _ hx]
    exact harmAt_const _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
