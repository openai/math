module

public import OAI.NumberTheory.HeckeWeil.AR.Flat
public import OAI.NumberTheory.HeckeWeil.AR.CutLaw
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Set MeasureTheory Filter
open scoped unitInterval ENNReal

/-- A distributive sublattice of the rank lattice. -/
structure Patch {L : Type*} [RankLat L] (D : Set L) : Prop where
  bot_mem : ⊥ ∈ D
  top_mem : ⊤ ∈ D
  inf_mem {x y} : x ∈ D → y ∈ D → x ⊓ y ∈ D
  sup_mem {x y} : x ∈ D → y ∈ D → x ⊔ y ∈ D
  distrib {x y z} : x ∈ D → y ∈ D → z ∈ D →
    x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)

variable {X : Type*} [Flags X]

/-- Flags taking values in D. -/
def supported (D : Set (Obj X)) : Set X := {x | ∀ t, cut x t ∈ D}

section
variable [CutTheory X] {S : Set X} {x : X}

lemma MaxFlat.patch (h : MaxFlat S) : Patch {U | ind U ∈ S} where
  bot_mem := show ind (⊥ : Obj X) ∈ S from ind_bot (X := X) ▸ h.flat.zero_mem
  top_mem := show ind (⊤ : Obj X) ∈ S from ind_top (X := X) ▸ h.anchor_mem 1
  inf_mem hu hv := by
    simp only [mem_ofPred_eq, ind_inf]
    exact h.inf_mem hu hv
  sup_mem hu hv := by
    simp only [mem_ofPred_eq, ind_sup]
    exact h.sup_mem hu hv
  distrib hu hv hw := by
    apply ind_inj.mp
    simp only [ind_inf, ind_sup]
    exact h.distrib hu hv hw

lemma MaxFlat.cut_mem (h : MaxFlat S) (hx : x ∈ S) (t : ℝ) :
    ind (cut x t) ∈ S :=
  h.closed.mem_of_tendsto (tendsto_clip_cut x t) (.of_forall fun _ =>
    h.sup_mem (h.inf_mem (h.shift_mem (h.flat.dil_mem hx _) _) (h.anchor_mem _))
      (h.anchor_mem _))

end

/-- The event observed for object U (when its indicator belongs to the flat in use). -/
def seen (U : Obj X) : Set (X → ℝ) := {ω | ω (ind U) = 1}

lemma measurableSet_seen (U : Obj X) : MeasurableSet (seen U) :=
  (show Measurable (fun ω : X → ℝ => ω (ind U)) by fun_prop)
    (measurableSet_singleton (1 : ℝ))

/-- Coordinates readable with complements within this flat. -/
def opposables (S : Set X) : Set X := {x ∈ S | ∃ y ∈ S, cadd x y = 0}

/-- Sigma algebra of observations of coordinates having opposites in the flat.
The `ScoreLaw.boolean` property says all these events can be represented, up to
null sets, by `seen` of objects in the patch. -/
abbrev booleanEvents (S : Set X) : MeasurableSpace (X → ℝ) :=
  MeasurableSpace.comap (fun ω (x : opposables S) => ω x) inferInstance

/-- Joint scores at scale c (length units by default, c=1). -/
structure ScoreLaw (S : Set X) (μ : Measure (X → ℝ)) (c : ℝ := 1) : Prop where
  finite : IsFiniteMeasure μ
  mass : μ.real univ = c * rate X
  /- Moments and laws -/
  lp {x} : x ∈ S → MemLp (fun ω => ω x) 2 μ
  integral {x} : x ∈ S → (∫ ω, ω x ∂μ) = c * len x
  integral_mul {x y} : x ∈ S → y ∈ S → (∫ ω, ω x * ω y ∂μ) = c * pair x y
  map_eval {x} : x ∈ S → μ.map (fun ω => ω x) = ENNReal.ofReal c • displ 0 x
  map_diff {x y} : x ∈ S → y ∈ S →
    μ.map (fun ω => ω y - ω x) = ENNReal.ofReal c • displ x y
  /- Arithmetic -/
  ae_zero : ∀ᵐ ω ∂μ, ω 0 = 0
  ae_anchor (t) : ∀ᵐ ω ∂μ, ω (anchor t) = t
  ae_inf {x y} : x ∈ S → y ∈ S → ∀ᵐ ω ∂μ, ω (x ⊓ y) = min (ω x) (ω y)
  ae_sup {x y} : x ∈ S → y ∈ S → ∀ᵐ ω ∂μ, ω (x ⊔ y) = max (ω x) (ω y)
  ae_shift {x} : x ∈ S → ∀ t, ∀ᵐ ω ∂μ, ω (shift x t) = ω x + t
  ae_dil {x} : x ∈ S → ∀ {t : ℝ}, 0 ≤ t → ∀ᵐ ω ∂μ, ω (dil t x) = t * ω x
  ae_cadd {x y} : x ∈ S → y ∈ S → ∀ᵐ ω ∂μ, ω (cadd x y) = ω x + ω y
  ae_chord {x y} : x ∈ S → y ∈ S → ∀ t : I,
    ∀ᵐ ω ∂μ, ω (chord x y t) = (1 - (t : ℝ)) * ω x + t * ω y
  ae_ind {U} : ind U ∈ S → ∀ᵐ ω ∂μ, ω (ind U) = 0 ∨ ω (ind U) = 1
  /- Events -/
  measure_seen {U} : ind U ∈ S → μ.real (seen U) = c * len U
  seen_cut {x} : x ∈ S → ∀ t, seen (cut x t) =ᵐ[μ] {ω | t ≤ ω x}
  seen_bot : seen (⊥ : Obj X) =ᵐ[μ] (∅ : Set _)
  seen_top : seen (⊤ : Obj X) =ᵐ[μ] univ
  seen_inf {U V} : ind U ∈ S → ind V ∈ S → seen (U ⊓ V) =ᵐ[μ] (seen U ∩ seen V : Set _)
  seen_sup {U V} : ind U ∈ S → ind V ∈ S → seen (U ⊔ V) =ᵐ[μ] (seen U ∪ seen V : Set _)
  boolean {A} : MeasurableSet[booleanEvents S] A → ∃ U, ind U ∈ S ∧ seen U =ᵐ[μ] A

/-- Layer integrand for evaluating a function of an object. -/
def layer {X : Type*} [Flags X] (g : Obj X → ℝ) (x : X) (t : ℝ) : ℝ :=
  g (cut x t) - if t ≤ 0 then g ⊤ else 0

/-- Joint score theorem and related compatibilities. -/
class ScoreTheory (X : Type*) [Flags X] : Prop where
  /-- Patch implies flat after metric closure. -/
  patch_flat {D : Set (Obj X)} : Patch D → ConeFlat (supported (closure D))
  /-- Maximal flats carry scores. -/
  scores_scale {S : Set X} : MaxFlat S → ∀ {c}, 0 ≤ c → ∃ μ, ScoreLaw S μ c
  /-- Arbitrary two chains fit a maximal flat. -/
  chains_flat {C D : Set (Obj X)} : IsChain (· ≤ ·) C → IsChain (· ≤ ·) D →
    ∃ S : Set X, MaxFlat S ∧ (∀ U ∈ C, ind U ∈ S) ∧ (∀ U ∈ D, ind U ∈ S)
  /-- Level formula for pairing. -/
  integrable_layer_pair (x y : X) :
    Integrable (layer (fun U => pair (ind U) y) x)
  integral_layer_pair (x y : X) :
    (∫ t, layer (fun U => pair (ind U) y) x t) = pair x y

export ScoreTheory (patch_flat scores_scale chains_flat integrable_layer_pair integral_layer_pair)

universe u
class ScoreAPI : Prop where
  scores (X : Type u) [Flags X] : ScoreTheory X
attribute [instance] ScoreAPI.scores

variable [ScoreTheory X] {S : Set X}

lemma MaxFlat.scores (h : MaxFlat S) : ∃ μ, ScoreLaw S μ :=
  scores_scale h zero_le_one

lemma MaxFlat.scores_prob (h : MaxFlat S) (hp : 0 < rate X) :
    ∃ μ, ScoreLaw S μ (rate X)⁻¹ ∧ IsProbabilityMeasure μ := by
  obtain ⟨μ, k⟩ := scores_scale h (inv_nonneg.mpr hp.le)
  have := k.finite
  have u : μ.real univ = 1 := k.mass.trans (inv_mul_cancel₀ hp.ne')
  exact ⟨μ, k, ⟨by simpa using congrArg ENNReal.ofReal u⟩⟩

lemma MaxFlat.of_cuts [CutTheory X] (h : MaxFlat S) {x : X}
    (hx : ∀ t, ind (cut x t) ∈ S) : x ∈ S := by
  exact h.2 (patch_flat h.patch) (fun _ hy t => subset_closure (h.cut_mem hy t))
    (show x ∈ supported _ from fun t => subset_closure (hx t))

end OAI.NumberTheory.HeckeWeil.AR
