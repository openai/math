module
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.Topology.Continuous
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Algebra.GroupWithZero.Commute
public import Mathlib.Algebra.Group.Commute.Hom
public import Mathlib.Algebra.Ring.Commute
public import Mathlib.Algebra.Ring.Idempotent
public import Mathlib.Algebra.Ring.Hom.Defs

/-!
# Events

Boolean homomorphisms from measurable sets to commuting idempotents in a unital ring (think
End), i.e. projection-valued finitely additive probability measures. Countable additivity as
a predicate.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.SharedCat

/-- Boolean homomorphism from measurable sets into commuting projections. -/
structure Events (X : Type*) [MeasurableSpace X] (R : Type*) [Ring R] where
  toFun : Set X → R
  not_measurable' {s} : ¬MeasurableSet s → toFun s = 0
  univ' : toFun Set.univ = 1
  compl' {s} : MeasurableSet s → toFun sᶜ = 1 - toFun s
  inter' {s t} : MeasurableSet s → MeasurableSet t → toFun (s ∩ t) = toFun s * toFun t

end BSD.SharedCat

open Set Filter Topology

namespace BSD.SharedCat.Events

variable {X Y Z : Type*} {m : MeasurableSpace X} [mY : MeasurableSpace Y] [mZ : MeasurableSpace Z]
variable {R S T : Type*} [Ring R] [Ring S] [Ring T]
variable (E : Events X R) {s t : Set X}

instance : FunLike (Events X R) (Set X) R where
  coe := toFun
  coe_injective := by
    rintro ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ h
    cases h
    rfl

@[simp] theorem coe_mk (f : Set X → R) (h₁ h₂ h₃ h₄) :
    ⇑(mk f h₁ h₂ h₃ h₄) = f := rfl

initialize_simps_projections Events (toFun → apply)

@[simp] theorem not_measurable (h : ¬MeasurableSet s) : E s = 0 := E.not_measurable' h

@[simp] theorem univ : E Set.univ = 1 := E.univ'

theorem compl (hs : MeasurableSet s) : E sᶜ = 1 - E s := E.compl' hs

theorem inter (hs : MeasurableSet s) (ht : MeasurableSet t) :
    E (s ∩ t) = E s * E t := E.inter' hs ht

@[ext] theorem ext {E F : Events X R} (h : ∀ s, MeasurableSet s → E s = F s) : E = F :=
  DFunLike.ext _ _ fun s => by
    by_cases hs : MeasurableSet s
    · exact h s hs
    · simp [hs]

@[simp] theorem empty : E ∅ = 0 := by simpa using E.compl MeasurableSet.univ

@[simp] theorem mul_self (s) : E s * E s = E s := by
  by_cases hs : MeasurableSet s
  · rw [← E.inter hs hs, inter_self]
  · simp [hs]

theorem idempotent (s) : IsIdempotentElem (E s) := E.mul_self s

theorem commute (s t) : Commute (E s) (E t) := by
  by_cases hs : MeasurableSet s
  · by_cases ht : MeasurableSet t
    · show E s * E t = E t * E s
      rw [← E.inter hs ht, ← E.inter ht hs, inter_comm]
    · simp [ht]
  · simp [hs]

/-- No measurability needed. -/
theorem mul_of_disjoint (h : Disjoint s t) : E s * E t = 0 := by
  by_cases hs : MeasurableSet s <;> [skip; simp [hs]]
  by_cases ht : MeasurableSet t <;> [skip; simp [ht]]
  rw [← E.inter hs ht, disjoint_iff_inter_eq_empty.mp h, E.empty]

theorem mul_of_subset (h : s ⊆ t) (ht : MeasurableSet t) : E s * E t = E s := by
  by_cases hs : MeasurableSet s
  · rw [← E.inter hs ht, inter_eq_left.mpr h]
  · simp [hs]

theorem mul_of_subset' (h : s ⊆ t) (ht : MeasurableSet t) : E t * E s = E s := by
  rw [(E.commute _ _).eq, E.mul_of_subset h ht]

theorem sdiff (hs : MeasurableSet s) (ht : MeasurableSet t) :
    E (s \ t) = E s - E (s ∩ t) := by
  rw [sdiff_eq, E.inter hs ht.compl, E.compl ht, mul_sub, mul_one, E.inter hs ht]

theorem sdiff_of_subset (hs : MeasurableSet s) (ht : MeasurableSet t) (h : s ⊆ t) :
    E (t \ s) = E t - E s := by rw [E.sdiff ht hs, inter_eq_right.mpr h]

theorem union (hs : MeasurableSet s) (ht : MeasurableSet t) :
    E (s ∪ t) = E s + E t - E (s ∩ t) := by
  rw [← compl_compl (s ∪ t), E.compl (hs.union ht).compl, compl_union,
    E.inter hs.compl ht.compl, E.compl hs, E.compl ht, E.inter hs ht, mul_sub, mul_one,
    sub_mul, one_mul, sub_sub_eq_add_sub, ← sub_add_eq_add_sub, sub_sub_cancel, ← add_sub_assoc]

theorem union_of_disjoint (hs : MeasurableSet s) (ht : MeasurableSet t) (hd : Disjoint s t) :
    E (s ∪ t) = E s + E t := by
  rw [E.union hs ht, disjoint_iff_inter_eq_empty.mp hd, E.empty, sub_zero]

open Classical in
/-- Constructor from values on measurable sets. -/
def ofMeasurable (f : (s : Set X) → MeasurableSet s → R)
    (hu : f _ MeasurableSet.univ = 1)
    (hc : ∀ s (hs : MeasurableSet s), f _ hs.compl = 1 - f s hs)
    (hi : ∀ s t (hs : MeasurableSet s) (ht : MeasurableSet t),
      f _ (hs.inter ht) = f s hs * f t ht) :
    Events X R where
  toFun s := if hs : MeasurableSet s then f s hs else 0
  not_measurable' hs := _root_.dite_eq_right hs
  univ' := by rw [_root_.dite_eq_left MeasurableSet.univ, hu]
  compl' hs := by rw [_root_.dite_eq_left hs.compl, _root_.dite_eq_left hs, hc]
  inter' hs ht := by rw [_root_.dite_eq_left (hs.inter ht), _root_.dite_eq_left hs, _root_.dite_eq_left ht, hi]

@[simp] theorem ofMeasurable_apply (f : (s : Set X) → MeasurableSet s → R) (hu hc hi)
    (hs : MeasurableSet s) : ofMeasurable f hu hc hi s = f s hs :=
  _root_.dite_eq_left hs

/-- Countable additivity, expressed as continuity along increasing sequences. No topological
ring or group structure required. -/
def IsCountablyAdditive [TopologicalSpace R] : Prop :=
  ∀ ⦃s : ℕ → Set X⦄, (∀ i, MeasurableSet (s i)) → Monotone s →
    Tendsto (fun i => E (s i)) atTop (𝓝 (E (⋃ i, s i)))

/-- Pushforward. -/
def push (f : X → Y) (hf : Measurable f) : Events Y R :=
  ofMeasurable (fun s _ => E (f ⁻¹' s)) E.univ
    (fun _ hs => E.compl (hf hs))
    (fun _ _ hs ht => E.inter (hf hs) (hf ht))

@[simp] theorem push_apply (f : X → Y) (hf) {s} (hs : MeasurableSet s) :
    E.push f hf s = E (f ⁻¹' s) :=
  ofMeasurable_apply _ _ _ _ hs

@[simp] theorem push_id : E.push id measurable_id = E :=
  ext fun _ hs => E.push_apply _ _ hs

theorem push_push (f : X → Y) (hf) (g : Y → Z) (hg) :
    (E.push f hf).push g hg = E.push (g ∘ f) (hg.comp hf) :=
  ext fun s hs => by rw [push_apply _ _ _ hs, push_apply _ _ _ (hg hs), push_apply _ _ _ hs]; rfl

theorem IsCountablyAdditive.push [TopologicalSpace R] {E : Events X R}
    (h : E.IsCountablyAdditive) (f : X → Y) (hf : Measurable f) :
    (E.push f hf).IsCountablyAdditive := by
  intro s hs hm
  simp_rw [push_apply _ _ _ (hs _), push_apply _ _ _ (MeasurableSet.iUnion hs), preimage_iUnion]
  exact h (fun i => hf (hs i)) fun _ _ hij => preimage_mono (hm hij)

/-- Change target. -/
def map (φ : R →+* S) : Events X S where
  toFun s := φ (E s)
  not_measurable' hs := by rw [E.not_measurable hs, map_zero]
  univ' := by rw [E.univ, map_one]
  compl' hs := by rw [E.compl hs, map_sub, map_one]
  inter' hs ht := by rw [E.inter hs ht, map_mul]

@[simp] theorem map_apply (φ : R →+* S) (s) : E.map φ s = φ (E s) := rfl

@[simp] theorem map_id : E.map (RingHom.id _) = E := rfl

theorem map_map (φ : R →+* S) (ψ : S →+* T) :
    (E.map φ).map ψ = E.map (ψ.comp φ) := rfl

theorem push_map (f : X → Y) (hf) (φ : R →+* S) :
    (E.push f hf).map φ = (E.map φ).push f hf :=
  ext fun s hs => by rw [map_apply, push_apply _ _ _ hs, push_apply _ _ _ hs, map_apply]

theorem IsCountablyAdditive.map [TopologicalSpace R] [TopologicalSpace S]
    {E : Events X R} (h : E.IsCountablyAdditive) (φ : R →+* S) (hφ : Continuous φ) :
    (E.map φ).IsCountablyAdditive :=
  fun _ hs hm => (hφ.tendsto _).comp (h hs hm)

variable {mY}

/-- All events commute with `a`. -/
def CommutesWith (a : R) : Prop := ∀ s, Commute (E s) a

/-- Two systems of events pairwise commute. -/
def Commutes (F : Events Y R) : Prop := ∀ s t, Commute (E s) (F t)

@[refl, simp] theorem commutes_self : E.Commutes E := E.commute

variable {E}

theorem commutesWith_of_measurable {a : R} (h : ∀ s, MeasurableSet s → Commute (E s) a) :
    E.CommutesWith a := by
  intro s
  by_cases hs : MeasurableSet s
  · exact h s hs
  · simp [hs]

theorem CommutesWith.push {a : R} (h : E.CommutesWith a) (f : X → Z) (hf) :
    (E.push f hf).CommutesWith a :=
  commutesWith_of_measurable fun _ hs => by rw [push_apply _ _ _ hs]; exact h _

variable {F : Events Y R}

theorem commutes_of_measurable
    (h : ∀ s t, MeasurableSet s → MeasurableSet t → Commute (E s) (F t)) :
    E.Commutes F := by
  intro s t
  by_cases hs : MeasurableSet s <;> [skip; simp [hs]]
  by_cases ht : MeasurableSet t <;> [skip; simp [ht]]
  exact h s t hs ht

theorem Commutes.symm (h : E.Commutes F) : F.Commutes E :=
  fun t s => (h s t).symm

theorem Commutes.push_left (h : E.Commutes F) (f : X → Z) (hf) :
    (E.push f hf).Commutes F :=
  commutes_of_measurable fun _ _ hs _ => by rw [push_apply _ _ _ hs]; exact h _ _

theorem Commutes.push_right (h : E.Commutes F) (f : Y → Z) (hf) :
    E.Commutes (F.push f hf) :=
  (h.symm.push_left _ _).symm

theorem CommutesWith.map {a : R} (h : E.CommutesWith a) (φ : R →+* S) :
    (E.map φ).CommutesWith (φ a) :=
  fun s => (h s).map φ

theorem Commutes.map (h : E.Commutes F) (φ : R →+* S) :
    (E.map φ).Commutes (F.map φ) :=
  fun s t => (h s t).map φ

theorem commutesWith_apply (E : Events X R) (s) : E.CommutesWith (E s) := fun _ => E.commute _ _

variable [m] (R)

section
open Classical

/-- Events at a point. -/
def dirac (x : X) : Events X R :=
  ofMeasurable (fun s _ => if x ∈ s then 1 else 0)
    (by simp) (fun s _ => by by_cases h : x ∈ s <;> simp [h])
    (fun s t _ _ => by by_cases h : x ∈ s <;> simp [h])

@[simp] theorem dirac_apply (x : X) (hs : MeasurableSet s) :
    dirac R x s = if x ∈ s then 1 else 0 :=
  ofMeasurable_apply _ _ _ _ hs

@[simp] theorem dirac_isCountablyAdditive [TopologicalSpace R] (x : X) :
    (dirac R x).IsCountablyAdditive := by
  intro s hs hm
  refine tendsto_const_nhds.congr' ?_
  by_cases h : x ∈ ⋃ i, s i
  · obtain ⟨i, hi⟩ := mem_iUnion.mp h
    filter_upwards [eventually_ge_atTop i] with j hj
    simp only [dirac_apply R x (hs _), dirac_apply R x (MeasurableSet.iUnion hs),
      _root_.ite_eq_left h, _root_.ite_eq_left (show x ∈ s j from hm hj hi)]
  · filter_upwards with j
    simp only [dirac_apply R x (hs _), dirac_apply R x (MeasurableSet.iUnion hs),
      _root_.ite_eq_right h, _root_.ite_eq_right (show x ∉ s j from fun hx => h (mem_iUnion.mpr ⟨j, hx⟩))]

end

variable {R} {m}

theorem nonempty [Nontrivial R] (E : Events X R) : Nonempty X := by
  by_contra! h
  have hu : (Set.univ : Set X) = ∅ := by simpa using h
  exact one_ne_zero (E.univ.symm.trans <| by rw [hu, E.empty])

instance [Subsingleton R] : Subsingleton (Events X R) :=
  ⟨fun _ _ => ext fun _ _ => Subsingleton.elim _ _⟩

instance [Subsingleton R] : Unique (Events X R) :=
  { default :=
      { toFun := fun _ => 0
        not_measurable' := fun _ => rfl
        univ' := Subsingleton.elim _ _
        compl' := fun _ => Subsingleton.elim _ _
        inter' := fun _ _ => Subsingleton.elim _ _ }
    uniq := fun _ => Subsingleton.elim _ _ }

theorem isCountablyAdditive_of_subsingleton [Subsingleton R] [TopologicalSpace R]
    (E : Events X R) : E.IsCountablyAdditive :=
  fun _ _ _ => tendsto_const_nhds.congr fun _ => Subsingleton.elim _ _

end BSD.SharedCat.Events

end OAI.NumberTheory.BirchSwinnertonDyer
