module

public import Mathlib.Basic.Finite.Sum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Support.Preserved
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull

/-!
## Constructing PP systems through wiring

A local PP system records what may be a smaller closure than
a full PP system: joins, meets of **closed** relations, and
pushing by simple coordinate wiring maps. 'Closed' is abstract;
it holds for kernels and is stable under preimages. We show that
this suffices for row formation, hence matrix graph formation and
all PP operations on closed-input relations. In particular, if
all relations are closed this constructs a PP system easily from
closure under simple wiring.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open BSD.SharedCat

namespace BSD.P3.Support

attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type*} [Category* C] [Abelian C]
  {X Y : C} {I J : Type} [Finite I] [Finite J]

/-- A simple wiring map: each output is zero or a signed input. -/
def Wired (f : Power X I ⟶ Power X J) : Prop :=
  ∀ j, f ≫ biproduct.π _ j = 0 ∨
    (∃ i, f ≫ biproduct.π _ j = biproduct.π _ i) ∨
    (∃ i, f ≫ biproduct.π _ j = -biproduct.π _ i)

variable [SubobjectComplete C]

/-- Local PP system. -/
structure LocalPP (X : C) where
  Good {I : Type} [Finite I] (R : Subobject (Power X I)) : Prop
  Closed {I : Type} [Finite I] (R : Subobject (Power X I)) : Prop
  closed_bot {I : Type} [Finite I] : Closed (⊥ : Subobject (Power X I))
  closed_pull {I J : Type} [Finite I] [Finite J] (f : Power X I ⟶ Power X J) :
    ∀ ⦃R⦄, Closed R → Closed (Subobject.pull f R)
  join {I : Type} [Finite I] {S : Set (Subobject (Power X I))} :
    (∀ R ∈ S, Good R) → Good (sSup S)
  meet {I : Type} [Finite I] {S : Set (Subobject (Power X I))} :
    (∀ R ∈ S, Closed R) → (∀ R ∈ S, Good R) → Good (sInf S)
  wire {I J : Type} [Finite I] [Finite J] (f : Power X I ⟶ Power X J) (hf : Wired f) :
    ∀ ⦃R⦄, Good R → Good (Subobject.push f R)

namespace LocalPP

variable (P : LocalPP X)

abbrev Admits (f : X ⟶ X) : Prop := P.Good (graphRel f)

theorem good_iSup {A : Sort*} {R : A → Subobject (Power X I)} (h : ∀ i, P.Good (R i)) :
    P.Good (⨆ i, R i) := P.join (by rintro _ ⟨i,rfl⟩; exact h i)

theorem good_iInf {A : Sort*} {R : A → Subobject (Power X I)}
    (hc : ∀ i, P.Closed (R i)) (h : ∀ i, P.Good (R i)) :
    P.Good (⨅ i, R i) :=
  P.meet (by rintro _ ⟨i,rfl⟩; exact hc i) (by rintro _ ⟨i,rfl⟩; exact h i)

@[simp] theorem good_bot : P.Good (⊥ : Subobject (Power X I)) := by
  rw [← sSup_empty]; exact P.join (by simp)

@[simp] theorem good_top : P.Good (⊤ : Subobject (Power X I)) := by
  rw [← sInf_empty]; exact P.meet (by simp) (by simp)

theorem good_sup {R S : Subobject (Power X I)}
    (h : P.Good R) (k : P.Good S) : P.Good (R ⊔ S) := by
  rw [← sSup_pair]; exact P.join (by simp [h,k])

theorem good_inf {R S : Subobject (Power X I)} (r : P.Closed R) (s : P.Closed S)
    (h : P.Good R) (k : P.Good S) : P.Good (R ⊓ S) := by
  rw [← sInf_pair]; exact P.meet (by simp [r,s]) (by simp [h,k])

theorem closed_kernel (f : Power X I ⟶ Power X J) : P.Closed (kernelSubobject f) := by
  rw [← Subobject.pull_bot]; exact P.closed_pull _ P.closed_bot

theorem closed_row (f : Power X I ⟶ X) : P.Closed (kernelSubobject f) := by
  let k := biproduct.ι (fun _ : Bool => X) false
  have : kernelSubobject k = ⊥ := Subobject.kernel_eq_bot_iff.mpr (by infer_instance)
  simpa [Subobject.kernel_comp,this,Subobject.pull_bot] using P.closed_kernel (f ≫ k)

theorem closed_top : P.Closed (⊤ : Subobject (Power X I)) := by
  simpa using P.closed_pull (0 : Power X I ⟶ Power X I) P.closed_bot

theorem closed_graphRel (f : X ⟶ X) : P.Closed (graphRel f) := by
  have : graphRel f = kernelSubobject
      (biproduct.π (fun _ => X) false ≫ f - biproduct.π _ true) := by
    apply eq_of_forall_le_iff
    intro S
    rw [← Subobject.push_arrow_top S, Subobject.push_top, image_le_graphRel,
      Subobject.image_le_kernel_iff, Preadditive.comp_sub, sub_eq_zero]
  rw [this]; exact P.closed_row _

private theorem admits_wire (f : X ⟶ X)
    (h : Wired (biproduct.π (fun _ => X) false ≫ graphMap f)) : P.Admits f := by
  have a := P.wire _ h P.good_top
  rw [Subobject.push_comp, Subobject.push_top,
    Subobject.image_eq_top_iff.mpr (by infer_instance), Subobject.push_top] at a
  exact a

theorem admits_id : P.Admits (𝟙 X) :=
  P.admits_wire _ (fun j => .inr (.inl ⟨false, by simp⟩))

theorem admits_zero : P.Admits 0 :=
  P.admits_wire _ (by
    rintro (_|_)
    · exact .inr (.inl ⟨false, by simp⟩)
    · left; simp)

theorem admits_neg : P.Admits (-𝟙 X) :=
  P.admits_wire _ (by
    rintro (_|_)
    · exact .inr (.inl ⟨false, by simp⟩)
    · exact .inr (.inr ⟨false, by simp⟩))

private theorem good_image_of_columns (m : Power X I ⟶ Power X J)
    (h : ∀ i, P.Good (imageSubobject (biproduct.ι _ i ≫ m))) :
    P.Good (imageSubobject m) := by
  have : imageSubobject m = ⨆ i, imageSubobject (biproduct.ι _ i ≫ m) := by
    apply eq_of_forall_ge_iff
    intro T
    rw [iSup_le_iff, ← Subobject.pull_proj_bot T, Subobject.pull_bot]
    simp_rw [Subobject.image_le_kernel_iff, Category.assoc]
    constructor
    · intro e i; rw [e, comp_zero]
    · intro e; apply biproduct.hom_ext'; intro i; rw [e,comp_zero]
  rw [this]; exact P.good_iSup h

/-- Form a single row kernel with one entry a known pivot. -/
theorem good_pivot (k : I) (f : Power X I ⟶ X) (e : biproduct.ι (fun _ => X) k ≫ f = -𝟙 X)
    (hf : ∀ i, i ≠ k → P.Admits (biproduct.ι (fun _ => X) i ≫ f)) :
    P.Good (kernelSubobject f) := by
  classical
  let m : Power X I ⟶ Power X I := 𝟙 _ + f ≫ biproduct.ι (fun _ => X) k
  have hk : kernelSubobject f = imageSubobject m := by
    apply le_antisymm
    · have hz := Subobject.le_kernel_iff.mp (le_refl (kernelSubobject f))
      have he : (kernelSubobject f).arrow ≫ m = (kernelSubobject f).arrow := by
        simp [m, ← Category.assoc, hz]
      rw [← Subobject.push_arrow_top (kernelSubobject f), ← he, Subobject.push_comp]
      exact Subobject.push_le_image _ _
    · rw [Subobject.image_le_kernel_iff]; simp [m,e]
  rw [hk]
  refine P.good_image_of_columns m (fun i => ?_)
  by_cases hi : i = k
  · subst i
    rw [Subobject.image_eq_bot_iff.mpr (by simp [m, ← Category.assoc, e])]
    exact P.good_bot
  let j : Power X Bool ⟶ Power X I :=
    biproduct.π _ false ≫ biproduct.ι (fun _ => X) i +
    biproduct.π _ true ≫ biproduct.ι (fun _ => X) k
  have hj : Wired j := by
    intro i'
    by_cases a : i = i'
    · subst i'; exact .inr (.inl ⟨false, by simp [j,Ne.symm hi]⟩)
    by_cases b : k = i'
    · subst i'; exact .inr (.inl ⟨true, by simp [j,hi]⟩)
    left; simp [j,a,b]
  have hc : biproduct.ι _ i ≫ m = graphMap (biproduct.ι _ i ≫ f) ≫ j := by
    simp [m,j]
  rw [hc, Subobject.image_comp]
  exact P.wire j hj (hf i hi)

end LocalPP

section
omit [SubobjectComplete C]

namespace Power

def left : Power X (I ⊕ J) ⟶ Power X I :=
  biproduct.lift (fun i => biproduct.π _ (.inl i))

def right : Power X (I ⊕ J) ⟶ Power X J :=
  biproduct.lift (fun j => biproduct.π _ (.inr j))

@[reassoc (attr := simp)]
theorem left_π (i : I) :
    (left : Power X (I ⊕ J) ⟶ _) ≫ biproduct.π _ i = biproduct.π _ (.inl i) :=
  biproduct.lift_π ..

@[reassoc (attr := simp)]
theorem right_π (j : J) :
    (right : Power X (I ⊕ J) ⟶ _) ≫ biproduct.π _ j = biproduct.π _ (.inr j) :=
  biproduct.lift_π ..

def pair (a : Y ⟶ Power X I) (b : Y ⟶ Power X J) : Y ⟶ Power X (I ⊕ J) :=
  biproduct.lift (Sum.elim (fun i => a ≫ biproduct.π _ i) (fun j => b ≫ biproduct.π _ j))

@[reassoc (attr := simp)]
theorem pair_left (a : Y ⟶ Power X I) (b : Y ⟶ Power X J) :
    pair a b ≫ left = a := by ext; simp [Power.pair]

@[reassoc (attr := simp)]
theorem pair_right (a : Y ⟶ Power X I) (b : Y ⟶ Power X J) :
    pair a b ≫ right = b := by ext; simp [Power.pair]

theorem pair_ext {f g : Y ⟶ Power X (I ⊕ J)}
    (l : f ≫ left = g ≫ left) (r : f ≫ right = g ≫ right) : f = g := by
  apply biproduct.hom_ext
  rintro (i|j)
  · simpa using congrArg (· ≫ biproduct.π _ i) l
  · simpa using congrArg (· ≫ biproduct.π _ j) r

theorem left_wired : Wired (left : Power X (I ⊕ J) ⟶ _) :=
  fun i => .inr (.inl ⟨_,left_π i⟩)

theorem right_wired : Wired (right : Power X (I ⊕ J) ⟶ _) :=
  fun j => .inr (.inl ⟨_,right_π j⟩)

def graph (f : Power X I ⟶ Power X J) : Subobject (Power X (I ⊕ J)) :=
  imageSubobject (pair (𝟙 _) f)

theorem graph_eq (f : Power X I ⟶ Power X J) :
    graph f = kernelSubobject (left ≫ f - right) := by
  apply le_antisymm
  · rw [graph, Subobject.image_le_kernel_iff]
    simp
  · set H := kernelSubobject (left ≫ f - right)
    have h := Subobject.le_kernel_iff.mp (le_refl H)
    rw [Preadditive.comp_sub, sub_eq_zero] at h
    have he : (H.arrow ≫ left) ≫ pair (𝟙 _) f = H.arrow := by
      apply pair_ext
      · simp
      · simpa using h
    rw [← Subobject.push_arrow_top H, ← he, Subobject.push_comp]
    exact Subobject.push_le_image _ _

end Power
end

open Power
namespace LocalPP
variable (P : LocalPP X)

theorem closed_graph (f : Power X I ⟶ Power X J) : P.Closed (Power.graph f) := by
  rw [graph_eq]; exact P.closed_kernel _

theorem good_graph (f : Power X I ⟶ Power X J)
    (hf : ∀ i j, P.Admits (biproduct.components f i j)) : P.Good (Power.graph f) := by
  classical
  rw [graph_eq]
  let g : Power X (I ⊕ J) ⟶ Power X J := left ≫ f - right
  have : kernelSubobject g = ⨅ j, kernelSubobject (g ≫ biproduct.π _ j) := by
    apply eq_of_forall_le_iff
    intro S
    simp only [le_iInf_iff, Subobject.le_kernel_iff, ← Category.assoc]
    constructor
    · intro e j; rw [e,zero_comp]
    · intro e; apply biproduct.hom_ext; intro j; rw [e,zero_comp]
  rw [this]
  refine P.good_iInf (fun _ => P.closed_row _) ?_
  have li (i : I) : biproduct.ι _ (.inl i) ≫ (left : Power X (I ⊕ J) ⟶ _) =
      biproduct.ι (fun _ => X) i := by ext; simp [biproduct.ι_π]
  have lj (j : J) : biproduct.ι (fun _ => X) (.inr j) ≫
      (left : Power X (I ⊕ J) ⟶ _) = 0 := by ext; simp
  intro j
  refine P.good_pivot (.inr j) _ ?_ ?_
  · simp [g, reassoc_of% lj]
  · rintro (i|k) h
    · simpa [g, reassoc_of% li, biproduct.components] using hf i j
    · simpa [g, reassoc_of% lj, h] using P.admits_zero

private theorem good_cylinder (p : Power X I ⟶ Power X J) (s : Power X J ⟶ Power X I)
    (e : s ≫ p = 𝟙 _) (hs : Wired s) (ht : Wired (𝟙 _ - p ≫ s))
    {R} (h : P.Good R) : P.Good (Subobject.pull p R) := by
  have hk : P.Good (kernelSubobject p) := by
    have : kernelSubobject p = Subobject.push (𝟙 _ - p ≫ s) ⊤ := by
      apply le_antisymm
      · have hz := Subobject.le_kernel_iff.mp (le_refl (kernelSubobject p))
        have he : (kernelSubobject p).arrow ≫ (𝟙 _ - p ≫ s) = (kernelSubobject p).arrow := by
          simp [← Category.assoc,hz]
        rw [← Subobject.push_arrow_top (kernelSubobject p), ← he, Subobject.push_comp]
        exact Subobject.push_mono _ le_top
      · rw [Subobject.push_top, Subobject.image_le_kernel_iff]
        simp [e]
    rw [this]
    exact P.wire _ ht P.good_top
  rw [← show (R.push s).push p = R by rw [← Subobject.push_comp,e,Subobject.push_id],
    Subobject.pull_push]
  exact P.good_sup hk (P.wire _ hs h)

theorem good_left {R} (h : P.Good R) :
    P.Good (R.pull (left : Power X (I ⊕ J) ⟶ _)) := by
  refine P.good_cylinder left (pair (𝟙 _) 0) (pair_left ..) ?_ ?_ h
  · rintro (i|j)
    · exact .inr (.inl ⟨i, by simp [Power.pair]⟩)
    · left; simp [Power.pair]
  · rintro (i|j)
    · left; simp [Power.pair]
    · exact .inr (.inl ⟨.inr j, by simp [Power.pair]⟩)

theorem good_right {R} (h : P.Good R) :
    P.Good (R.pull (right : Power X (I ⊕ J) ⟶ _)) := by
  refine P.good_cylinder right (pair 0 (𝟙 _)) (pair_right ..) ?_ ?_ h
  · rintro (i|j)
    · left; simp [Power.pair]
    · exact .inr (.inl ⟨j, by simp [Power.pair]⟩)
  · rintro (i|j)
    · exact .inr (.inl ⟨.inl i, by simp [Power.pair]⟩)
    · left; simp [Power.pair]

theorem good_push (f : Power X I ⟶ Power X J) (hf : ∀ i j, P.Admits (biproduct.components f i j))
    {R} (hc : P.Closed R) (h : P.Good R) : P.Good (R.push f) := by
  have hh := P.good_inf (P.closed_graph f) (P.closed_pull left hc)
    (P.good_graph _ hf) (P.good_left h)
  have hk := P.wire right right_wired hh
  rwa [Power.graph, ← Subobject.push_top, ← Subobject.push_inf_pull,
    ← Subobject.pull_comp, pair_left, Subobject.pull_id, top_inf_eq,
    ← Subobject.push_comp, pair_right] at hk

theorem good_pull (f : Power X I ⟶ Power X J) (hf : ∀ i j, P.Admits (biproduct.components f i j))
    {R} (hc : P.Closed R) (h : P.Good R) : P.Good (R.pull f) := by
  have hh := P.good_inf (P.closed_graph f) (P.closed_pull right hc)
    (P.good_graph _ hf) (P.good_right h)
  have hk := P.wire left left_wired hh
  rwa [Power.graph, ← Subobject.push_top, ← Subobject.push_inf_pull,
    ← Subobject.pull_comp, pair_right, top_inf_eq, ← Subobject.push_comp,
    pair_left, Subobject.push_id] at hk

private lemma admits_madd {f g h : X ⟶ X} (hf : P.Admits f) (hg : P.Admits g) (hh : P.Admits h) :
    P.Admits (h + f ≫ g) := by
  let m : Power X Bool ⟶ Power X Bool := biproduct.matrix
    (fun i j => if i then (if j then g else 0) else (if j then h else 𝟙 X))
  have hm : graphMap (h + f ≫ g) = graphMap f ≫ m := by
    unfold graphMap m
    rw [biproduct.lift_matrix]
    congr 1
    funext i
    cases i <;> simp [add_comm]
  simp only [Admits, graphRel, hm, Subobject.image_comp]
  refine P.good_push m (fun i j => ?_) (P.closed_graphRel _) hf
  unfold m
  rw [biproduct.matrix_components]
  cases i <;> cases j
  · exact P.admits_id
  · exact hh
  · exact P.admits_zero
  · exact hg

/-- Ring of admitted operators. -/
def maps : Subring (End X) where
  carrier := {f | P.Admits f.asHom}
  zero_mem' := P.admits_zero
  one_mem' := P.admits_id
  add_mem' {f g} hf hg := by
    simpa using! P.admits_madd hg P.admits_id hf
  neg_mem' {f} hf := by
    simpa using! P.admits_madd hf P.admits_neg P.admits_zero
  mul_mem' {f g} hf hg := by
    simpa using! P.admits_madd hg hf P.admits_zero

lemma mem_maps {f : End X} : f ∈ P.maps ↔ P.Admits f.asHom := .rfl

/-- Build a PP system when all relations are closed. -/
def full (hc : ∀ {I : Type} [Finite I] (R : Subobject (Power X I)), P.Closed R) :
    PPSystem X where
  Good := P.Good
  zero' := P.admits_zero
  id' := P.admits_id
  neg' := P.admits_neg
  sInf' := P.meet (fun _ _ => hc _)
  sSup' := P.join
  push' f hf _ := P.good_push f hf (hc _)
  pull' f hf _ := P.good_pull f hf (hc _)

end LocalPP

/-- Wiring criterion for a PP system. -/
def PPSystem.ofWiring
    (Good : ∀ {I : Type} [Finite I], Subobject (Power X I) → Prop)
    (join : ∀ {I : Type} [Finite I] {S : Set (Subobject (Power X I))},
      (∀ R ∈ S, Good R) → Good (sSup S))
    (meet : ∀ {I : Type} [Finite I] {S : Set (Subobject (Power X I))},
      (∀ R ∈ S, Good R) → Good (sInf S))
    (wire : ∀ {I J : Type} [Finite I] [Finite J] (f : Power X I ⟶ Power X J), Wired f →
      ∀ ⦃R⦄, Good R → Good (Subobject.push f R)) :
    PPSystem X :=
  LocalPP.full {
    Good := Good
    Closed := fun _ => True
    closed_bot := trivial
    closed_pull := fun _ _ _ => trivial
    join := join
    meet := fun _ => meet
    wire := wire
  } (fun _ => trivial)

end BSD.P3.Support

end OAI.NumberTheory.BirchSwinnertonDyer
