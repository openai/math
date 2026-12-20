module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Meets
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Topology.Order.Lattice

/-!
# Finite stages of anchored infima

`meetsFin x f s` is `meets x` over a finite subfamily `s`. API:
* induction for finite `meets`
* `tendsto_meetsFin`; preservation of predicates/maps/relations at `meets`
* continuity of finite `meets`
-/

@[expose] public section
open Set Function Filter Topology

namespace OAI.NumberTheory.BSD.RADCOM

variable {α β ι : Type*}

/-- Meet with a finite subfamily. -/
def meetsFin [InfSet α] (x : α) (f : ι → α) (s : Finset ι) : α :=
  meets x (fun i : s => f i)

variable [ConditionallyCompleteLattice α] [OrderBot α]
         [ConditionallyCompleteLattice β] [OrderBot β]
         {x y z : α} {f : ι → α} {s : Finset ι}

@[simp] theorem le_meetsFin_iff : y ≤ meetsFin x f s ↔ y ≤ x ∧ ∀ i ∈ s, y ≤ f i := by
  simp [meetsFin]

theorem meetsFin_le_self (x : α) (f : ι → α) (s) : meetsFin x f s ≤ x :=
  meets_le_self ..

theorem meetsFin_le (x : α) (f : ι → α) {i} (hi : i ∈ s) : meetsFin x f s ≤ f i :=
  meets_le _ (fun j : s => f j) ⟨i, hi⟩

theorem le_meetsFin (h : y ≤ x) (hf : ∀ i ∈ s, y ≤ f i) : y ≤ meetsFin x f s :=
  le_meetsFin_iff.mpr ⟨h, hf⟩

section
variable (x) (f)

theorem meets_le_meetsFin (s) : meets x f ≤ meetsFin x f s :=
  le_meetsFin (meets_le_self ..) (fun _ _ => meets_le ..)

theorem antitone_meetsFin : Antitone (meetsFin x f) := fun _ _ h =>
  le_meetsFin (meetsFin_le_self ..) (fun _ hi => meetsFin_le _ _ (h hi))

theorem iInf_meetsFin : (⨅ s, meetsFin x f s) = meets x f := by
  apply le_antisymm
  · apply le_meets
    · exact (ciInf_le (by bddDefault) ∅).trans (meetsFin_le_self ..)
    · intro i
      exact (ciInf_le (by bddDefault) {i}).trans (meetsFin_le _ _ (by simp))
  · exact le_ciInf (meets_le_meetsFin x f)

@[simp] theorem meetsFin_empty : meetsFin x f ∅ = x :=
  eq_of_forall_le_iff (by simp)

@[simp] theorem meetsFin_singleton (i : ι) : meetsFin x f {i} = x ⊓ f i :=
  eq_of_forall_le_iff (by simp)

@[simp] theorem meetsFin_univ [Fintype ι] : meetsFin x f Finset.univ = meets x f :=
  eq_of_forall_le_iff (by simp)

theorem meetsFin_insert [DecidableEq ι] (i : ι) (s) :
    meetsFin x f (insert i s) = meetsFin x f s ⊓ f i :=
  eq_of_forall_le_iff (fun z => by
    rw [le_meetsFin_iff, Finset.forall_mem_insert, le_inf_iff, le_meetsFin_iff, ← and_assoc, and_right_comm])

end

/-! ## Preservation along finite meets -/

theorem rel_meetsFin {R : α → β → Prop} {x' : β} {g : ι → β}
    (h : R x x') (step : ∀ i ∈ s, ∀ ⦃z z'⦄, R z z' → R (z ⊓ f i) (z' ⊓ g i)) :
    R (meetsFin x f s) (meetsFin x' g s) := by
  classical
  induction s using Finset.induction_on with
  | empty => rwa [meetsFin_empty, meetsFin_empty]
  | @insert i s _ ih =>
    rw [meetsFin_insert, meetsFin_insert]
    exact step i (Finset.mem_insert_self ..)
      (ih (fun j hj => step j (Finset.mem_insert_of_mem hj)))

theorem rel_meets_finite [Finite ι] {R : α → β → Prop} {x' : β} {g : ι → β}
    (h : R x x') (step : ∀ i, ∀ ⦃z z'⦄, R z z' → R (z ⊓ f i) (z' ⊓ g i)) :
    R (meets x f) (meets x' g) := by
  let := Fintype.ofFinite ι
  rw [← meetsFin_univ, ← meetsFin_univ]
  exact rel_meetsFin h (fun i _ => step i)

theorem pred_meetsFin {P : α → Prop}
    (h : P x) (step : ∀ i ∈ s, ∀ ⦃z⦄, P z → P (z ⊓ f i)) : P (meetsFin x f s) :=
  rel_meetsFin (R := fun z _ => P z) (x' := x) (g := f) h
    (fun i hi _ _ hz => step i hi hz)

theorem pred_meets_finite [Finite ι] {P : α → Prop}
    (h : P x) (step : ∀ i, ∀ ⦃z⦄, P z → P (z ⊓ f i)) : P (meets x f) :=
  rel_meets_finite (R := fun z _ => P z) (x' := x) (g := f) h
    (fun i _ _ hz => step i hz)

theorem map_meetsFin (φ : α → β)
    (h : ∀ i ∈ s, ∀ z ≤ x, φ (z ⊓ f i) = φ z ⊓ φ (f i)) :
    φ (meetsFin x f s) = meetsFin (φ x) (fun i => φ (f i)) s :=
  (rel_meetsFin (R := fun z z' => z ≤ x ∧ φ z = z')
    ⟨le_rfl, rfl⟩ (fun i hi z _ hz =>
      ⟨inf_le_left.trans hz.1, by rw [h i hi z hz.1, hz.2]⟩)).2

theorem map_meets_finite [Finite ι] (φ : α → β)
    (h : ∀ i, ∀ z ≤ x, φ (z ⊓ f i) = φ z ⊓ φ (f i)) :
    φ (meets x f) = meets (φ x) (fun i => φ (f i)) := by
  let := Fintype.ofFinite ι
  rw [← meetsFin_univ, ← meetsFin_univ]
  exact map_meetsFin φ (fun i _ => h i)

variable [TopologicalSpace α]

/-! ## Continuity -/
section
variable [ContinuousInf α] {γ : Type*} {l : Filter γ} {X : γ → α} {F : γ → ι → α}

theorem _root_.Filter.Tendsto.meetsFin
    (h : Tendsto X l (𝓝 x)) (hf : ∀ i ∈ s, Tendsto (fun t => F t i) l (𝓝 (f i))) :
    Tendsto (fun t => meetsFin (X t) (F t) s) l (𝓝 (meetsFin x f s)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h
  | @insert i s _ ih =>
    simp only [meetsFin_insert]
    exact (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))).inf_nhds
      (hf i (Finset.mem_insert_self ..))

theorem _root_.Filter.Tendsto.meets [Finite ι]
    (h : Tendsto X l (𝓝 x)) (hf : ∀ i, Tendsto (fun t => F t i) l (𝓝 (f i))) :
    Tendsto (fun t => meets (X t) (F t)) l (𝓝 (meets x f)) := by
  let := Fintype.ofFinite ι
  simpa using h.meetsFin (s := Finset.univ) (fun i _ => hf i)

variable [Finite ι] [TopologicalSpace γ] {t : γ} {s : Set γ}

@[fun_prop] theorem _root_.ContinuousWithinAt.meets
    (h : ContinuousWithinAt X s t) (hf : ∀ i, ContinuousWithinAt (fun t => F t i) s t) :
    ContinuousWithinAt (fun t => meets (X t) (F t)) s t :=
  h.tendsto.meets hf

@[fun_prop] theorem _root_.ContinuousAt.meets
    (h : ContinuousAt X t) (hf : ∀ i, ContinuousAt (fun t => F t i) t) :
    ContinuousAt (fun t => meets (X t) (F t)) t :=
  h.tendsto.meets hf

@[fun_prop] theorem _root_.ContinuousOn.meets
    (h : ContinuousOn X s) (hf : ∀ i, ContinuousOn (fun t => F t i) s) :
    ContinuousOn (fun t => meets (X t) (F t)) s :=
  fun t ht => (h t ht).meets (fun i => hf i t ht)

@[fun_prop] theorem _root_.Continuous.meets
    (h : Continuous X) (hf : ∀ i, Continuous (fun t => F t i)) :
    Continuous (fun t => meets (X t) (F t)) :=
  continuous_iff_continuousAt.mpr fun _ =>
    h.continuousAt.meets (fun i => (hf i).continuousAt)

end

/-! ## Passage to arbitrary meets -/
variable [InfConvergenceClass α]

theorem tendsto_meetsFin (x : α) (f : ι → α) :
    Tendsto (meetsFin x f) atTop (𝓝 (meets x f)) := by
  rw [← iInf_meetsFin]
  exact tendsto_atTop_ciInf (antitone_meetsFin x f) (by bddDefault)

theorem pred_meets {P : α → Prop} (hc : IsClosed {x | P x})
    (h : P x) (step : ∀ i, ∀ ⦃z⦄, P z → P (z ⊓ f i)) : P (meets x f) :=
  hc.mem_of_tendsto (tendsto_meetsFin x f)
    (Eventually.of_forall fun _ => pred_meetsFin h (fun i _ => step i))

variable [TopologicalSpace β] [InfConvergenceClass β]

theorem rel_meets {R : α → β → Prop} (hc : IsClosed {p : α × β | R p.1 p.2})
    {x' : β} {g : ι → β} (h : R x x')
    (step : ∀ i, ∀ ⦃z z'⦄, R z z' → R (z ⊓ f i) (z' ⊓ g i)) :
    R (meets x f) (meets x' g) :=
  (hc.mem_of_tendsto ((tendsto_meetsFin x f).prodMk_nhds (tendsto_meetsFin x' g))
    (Eventually.of_forall fun _ => rel_meetsFin h (fun i _ => step i)) : _)

theorem map_meets [T2Space β] {φ : α → β} (hc : ContinuousOn φ (Iic x))
    (h : ∀ i, ∀ z ≤ x, φ (z ⊓ f i) = φ z ⊓ φ (f i)) :
    φ (meets x f) = meets (φ x) (fun i => φ (f i)) := by
  have hlim := (hc _ (meets_le_self x f)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_meetsFin x f, Eventually.of_forall (meetsFin_le_self x f)⟩)
  exact tendsto_nhds_unique
    (hlim.congr (fun s => map_meetsFin φ (fun i _ => h i)))
    (tendsto_meetsFin (φ x) (fun i => φ (f i)))

/-! ## Corollaries for ordinary nonempty infima -/

variable [Nonempty ι]

omit [TopologicalSpace α] [InfConvergenceClass α] in
theorem meets_eq_iInf (f : ι → α) (i : ι) : meets (f i) f = ⨅ j, f j := by
  rw [meets_eq, inf_eq_right.mpr (ciInf_le (by bddDefault) i)]

theorem pred_iInf {P : α → Prop} (hc : IsClosed {x | P x})
    (h : ∀ i, P (f i)) (step : ∀ i, ∀ ⦃z⦄, P z → P (z ⊓ f i)) :
    P (⨅ i, f i) := by
  inhabit ι
  rw [← meets_eq_iInf f default]
  exact pred_meets hc (h default) step

theorem rel_iInf {R : α → β → Prop} (hc : IsClosed {p : α × β | R p.1 p.2})
    {g : ι → β} (h : ∀ i, R (f i) (g i))
    (step : ∀ i, ∀ ⦃z z'⦄, R z z' → R (z ⊓ f i) (z' ⊓ g i)) :
    R (⨅ i, f i) (⨅ i, g i) := by
  inhabit ι
  rw [← meets_eq_iInf f default, ← meets_eq_iInf g default]
  exact rel_meets hc (h default) step

theorem map_iInf_bounded [T2Space β] {φ : α → β} (hc : ContinuousOn φ (Iic x))
    (hx : ∀ i, f i ≤ x)
    (h : ∀ i, ∀ z ≤ x, φ (z ⊓ f i) = φ z ⊓ φ (f i)) :
    φ (⨅ i, f i) = ⨅ i, φ (f i) := by
  inhabit ι
  rw [← meets_eq_iInf f default, ← meets_eq_iInf (fun i => φ (f i)) default]
  exact map_meets (hc.mono (Iic_subset_Iic.mpr (hx default)))
    (fun i z hz => h i z (hz.trans (hx default)))

end OAI.NumberTheory.BSD.RADCOM
