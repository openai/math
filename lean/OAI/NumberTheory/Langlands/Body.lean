module

public import OAI.Combinatorics.Langlands.LogSize

/-!
# Bodies

Finite-stage formalism used e.g. in *constituents*, *graded-flags*, *jordan*. The body
calculus (see also `Body/BodyEstimates.lean`) uses `drift A B` to track costs of change of
representatives, order errors, etc. It behaves much like an excess of rank, as long as
self-drifts (doubling errors) are also kept track of.

The order `≤` on bodies is just inclusion. Note that we will use `A + B`, not sup,
and `A.meet B`, not inf, as the join and meet operations in applications.
-/

@[expose] public section
noncomputable section
open scoped Pointwise
namespace OAI.NumberTheory.Langlands

/-- A body is a symmetric set containing zero; use in finite abelian groups. -/
structure Body (W : Type*) [AddCommGroup W] where
  carrier : Set W
  zero_mem' : 0 ∈ carrier
  neg_mem' {x} : x ∈ carrier → -x ∈ carrier

namespace Body

open Combinatorics.Langlands

variable {W V : Type*} [AddCommGroup W] [AddCommGroup V] {x y : W}

instance : SetLike (Body W) W where
  coe := carrier
  coe_injective := by rintro ⟨⟩ ⟨⟩ h; cases h; rfl

instance : PartialOrder (Body W) := .ofSetLike _ _

@[ext] theorem ext {A B : Body W} (h : ∀ x, x ∈ A ↔ x ∈ B) : A = B := SetLike.ext h

instance [Finite W] : Finite (Body W) := Finite.of_injective _ SetLike.coe_injective

@[simp] theorem zero_mem (A : Body W) : (0 : W) ∈ A := A.zero_mem'

theorem nonempty (A : Body W) : (A : Set W).Nonempty := ⟨_, A.zero_mem⟩

instance (A : Body W) : Nonempty A := ⟨⟨_, A.zero_mem⟩⟩

theorem neg_mem (A : Body W) (hx : x ∈ A) : -x ∈ A := A.neg_mem' hx

@[simp] theorem neg_mem_iff (A : Body W) : -x ∈ A ↔ x ∈ A :=
  ⟨fun h => neg_neg x ▸ A.neg_mem h, A.neg_mem⟩

@[simp] theorem neg_coe (A : Body W) : -(A : Set W) = (A : Set W) := by ext; simp

instance : BoundedOrder (Body W) where
  bot := ⟨{0}, rfl, by simp⟩
  top := ⟨Set.univ, trivial, by simp⟩
  bot_le A := Set.singleton_subset_iff.mpr A.zero_mem
  le_top _ := Set.subset_univ _

instance : SemilatticeInf (Body W) where
  inf A B := ⟨A ∩ B, ⟨A.zero_mem,B.zero_mem⟩, fun h => ⟨A.neg_mem h.1,B.neg_mem h.2⟩⟩
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ := Set.subset_inter

instance : Zero (Body W) := ⟨⊥⟩

instance : Add (Body W) where
  add A B := ⟨(A : Set W) + B, ⟨_, A.zero_mem, _, B.zero_mem, zero_add _⟩, by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact ⟨_, A.neg_mem ha, _, B.neg_mem hb, (neg_add ..).symm⟩⟩


@[simp] theorem mem_top : x ∈ (⊤ : Body W) := trivial
@[simp] theorem bot_eq_zero : (⊥ : Body W) = 0 := rfl
@[simp] theorem mem_zero : x ∈ (0 : Body W) ↔ x = 0 := Iff.rfl
@[simp] theorem mem_inf (A B : Body W) : x ∈ A ⊓ B ↔ x ∈ A ∧ x ∈ B := Iff.rfl
theorem mem_add {A B : Body W} : x ∈ A + B ↔ ∃ a ∈ A, ∃ b ∈ B, a + b = x := Iff.rfl

@[simp] theorem coe_top : ((⊤ : Body W) : Set W) = Set.univ := rfl
@[simp] theorem coe_zero : ((0 : Body W) : Set W) = {0} := rfl
@[simp] theorem coe_inf (A B : Body W) : ((A ⊓ B : Body W) : Set W) = (A : Set W) ∩ B := rfl
@[simp] theorem coe_add (A B : Body W) : ((A + B : Body W) : Set W) = (A : Set W) + B := rfl

instance : AddCommMonoid (Body W) where
  zero_add A := SetLike.coe_injective (zero_add (A : Set W))
  add_zero A := SetLike.coe_injective (add_zero (A : Set W))
  add_assoc A B C := SetLike.coe_injective (add_assoc (A : Set W) B C)
  add_comm A B := SetLike.coe_injective (add_comm (A : Set W) B)
  nsmul := nsmulRec

instance : IsOrderedAddMonoid (Body W) where
  add_le_add_left _ _ h _ := Set.add_subset_add h Set.Subset.rfl

@[simp] theorem nonneg (A : Body W) : 0 ≤ A := bot_le

theorem le_add_right (A B : Body W) : A ≤ A + B := le_add_of_nonneg_right B.nonneg
theorem le_add_left (A B : Body W) : A ≤ B + A := le_add_of_nonneg_left B.nonneg

theorem add_mem {A B : Body W} (hx : x ∈ A) (hy : y ∈ B) : x + y ∈ A + B :=
  mem_add.mpr ⟨_, hx, _, hy, rfl⟩

theorem sub_mem {A B : Body W} (hx : x ∈ A) (hy : y ∈ B) : x - y ∈ A + B :=
  sub_eq_add_neg x y ▸ add_mem hx (B.neg_mem hy)

@[simp] theorem add_top (A : Body W) : A + ⊤ = ⊤ := top_unique (le_add_left ..)
@[simp] theorem top_add (A : Body W) : ⊤ + A = ⊤ := top_unique (le_add_right ..)

def coeHom : Body W →+ Set W := ⟨⟨SetLike.coe, rfl⟩, fun _ _ => rfl⟩

@[simp] theorem coe_nsmul (n : ℕ) (A : Body W) :
    ((n • A : Body W) : Set W) = n • (A : Set W) :=
  map_nsmul coeHom n A

@[simp] theorem coe_sum {ι : Type*} (s : Finset ι) (f : ι → Body W) :
    ((∑ i ∈ s, f i : Body W) : Set W) = ∑ i ∈ s, (f i : Set W) :=
  map_sum coeHom f s

theorem sum_mem {ι : Type*} {s : Finset ι} {f : ι → W} {A : ι → Body W}
    (h : ∀ i ∈ s, f i ∈ A i) : (∑ i ∈ s, f i) ∈ ∑ i ∈ s, A i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact add_mem h.1 (ih h.2)

/-- Log size. -/
def vol (A : Body W) : ℝ := logSize (A : Set W)

/-- Directed cost: gain in log size on adding `A` to `B`. -/
def drift (A B : Body W) : ℝ := (A + B).vol - B.vol

def gap (A B : Body W) : ℝ := A.drift B + B.drift A

/-- Doubling cost. -/
def err (A : Body W) : ℝ := A.drift A

/-- Thick intersection. -/
def meet (A B : Body W) : Body W := (A+A) ⊓ (B+B)

def subgroup (H : AddSubgroup W) : Body W := ⟨H, H.zero_mem, fun h => H.neg_mem h⟩

@[simp] theorem mem_subgroup (H : AddSubgroup W) : x ∈ subgroup H ↔ x ∈ H := Iff.rfl
@[simp] theorem coe_subgroup (H : AddSubgroup W) : (subgroup H : Set W) = H := rfl
@[simp] theorem subgroup_bot : subgroup (⊥ : AddSubgroup W) = 0 := by ext; simp
@[simp] theorem subgroup_top : subgroup (⊤ : AddSubgroup W) = ⊤ := by ext; simp

@[simp] theorem subgroup_le_subgroup (H J : AddSubgroup W) :
    subgroup H ≤ subgroup J ↔ H ≤ J := Iff.rfl

theorem subgroup_sup (H J : AddSubgroup W) :
    subgroup (H ⊔ J) = subgroup H + subgroup J :=
  ext fun _ => AddSubgroup.mem_sup

@[simp] theorem subgroup_add_self (H : AddSubgroup W) :
    subgroup H + subgroup H = subgroup H := by rw [← subgroup_sup, sup_idem]

/-- Smallest body containing a set. -/
def hull (s : Set W) : Body W where
  carrier := {x | x = 0 ∨ x ∈ s ∨ -x ∈ s}
  zero_mem' := .inl rfl
  neg_mem' := by simp; tauto

@[simp] theorem mem_hull (s : Set W) : x ∈ hull s ↔ x = 0 ∨ x ∈ s ∨ -x ∈ s := Iff.rfl

theorem subset_hull (s : Set W) : s ⊆ hull s := fun _ hx => (mem_hull s).mpr (.inr (.inl hx))

theorem hull_le {s : Set W} {A : Body W} : hull s ≤ A ↔ s ⊆ A := by
  refine ⟨fun h => (subset_hull s).trans h, ?_⟩
  rintro h x (rfl|hx|hx)
  · exact A.zero_mem
  · exact h hx
  · exact A.neg_mem_iff.mp (h hx)

@[simp] theorem hull_coe (A : Body W) : hull (A : Set W) = A :=
  le_antisymm (hull_le.mpr .rfl) (subset_hull _)

def push (A : Body W) (f : W → V) : Body V := hull (f '' (A : Set W))

theorem mem_push {A : Body W} (f : W → V) (hx : x ∈ A) : f x ∈ A.push f :=
  subset_hull _ ⟨_,hx,rfl⟩

theorem push_le {A : Body W} {f : W → V} {B : Body V} :
    A.push f ≤ B ↔ ∀ x ∈ A, f x ∈ B :=
  hull_le.trans Set.image_subset_iff

@[simp] theorem push_id (A : Body W) : A.push id = A := by simp [push]

section hom

variable {F : Type*} [FunLike F W V] [AddMonoidHomClass F W V]

@[simp] theorem coe_push (A : Body W) (f : F) :
    (A.push f : Set V) = f '' (A : Set W) := by
  refine Set.Subset.antisymm ?_ (subset_hull ..)
  rintro y (rfl|hy|⟨x,hx,he⟩)
  · exact ⟨0,A.zero_mem,map_zero f⟩
  · exact hy
  · exact ⟨-x, A.neg_mem hx, by rw [map_neg, he, neg_neg]⟩

theorem add_push (A B : Body W) (f : F) : (A+B).push f = A.push f + B.push f := by
  apply SetLike.coe_injective
  simp [Set.image_add]

@[simp] theorem zero_push (f : F) : (0 : Body W).push f = 0 := by
  apply SetLike.coe_injective; simp

def comap (B : Body V) (f : F) : Body W where
  carrier := f ⁻¹' B
  zero_mem' := by simp
  neg_mem' := by simp

@[simp] theorem mem_comap (B : Body V) (f : F) : x ∈ B.comap f ↔ f x ∈ B := Iff.rfl
@[simp] theorem coe_comap (B : Body V) (f : F) : (B.comap f : Set W) = f ⁻¹' B := rfl

end hom

def prod (A : Body W) (B : Body V) : Body (W × V) where
  carrier := (A : Set W) ×ˢ (B : Set V)
  zero_mem' := ⟨A.zero_mem,B.zero_mem⟩
  neg_mem' h := ⟨A.neg_mem h.1,B.neg_mem h.2⟩

@[simp] theorem mem_prod (A : Body W) (B : Body V) (x : W × V) :
    x ∈ A.prod B ↔ x.1 ∈ A ∧ x.2 ∈ B := Iff.rfl

@[simp] theorem coe_prod (A : Body W) (B : Body V) :
    (A.prod B : Set (W × V)) = (A : Set W) ×ˢ (B : Set V) := rfl

theorem prod_add_prod (A : Body W) (B : Body V) (C : Body W) (D : Body V) :
    A.prod B + C.prod D = (A+C).prod (B+D) := by
  ext ⟨x,y⟩
  constructor
  · rintro ⟨_, ⟨ha,hb⟩, _, ⟨hc,hd⟩, h⟩
    rw [← h]
    exact ⟨add_mem ha hc, add_mem hb hd⟩
  · simp only [mem_prod, mem_add]
    rintro ⟨⟨a,ha,c,hc,rfl⟩, ⟨b,hb,d,hd,rfl⟩⟩
    exact ⟨(a,b), ⟨ha,hb⟩, (c,d), ⟨hc,hd⟩, rfl⟩

theorem vol_prod [Finite W] [Finite V] (A : Body W) (B : Body V) :
    (A.prod B).vol = A.vol + B.vol :=
  logSize_prod A.nonempty B.nonempty

theorem drift_prod [Finite W] [Finite V]
    (A : Body W) (B : Body V) (C : Body W) (D : Body V) :
    (A.prod B).drift (C.prod D) = A.drift C + B.drift D := by
  rw [drift, prod_add_prod, vol_prod, vol_prod, drift, drift]
  ring

theorem err_prod [Finite W] [Finite V] (A : Body W) (B : Body V) :
    (A.prod B).err = A.err + B.err :=
  drift_prod ..

section pi

variable {ι : Type*} {W : ι → Type*} [∀ i, AddCommGroup (W i)]
variable (A B : ∀ i, Body (W i))

def pi : Body (∀ i, W i) where
  carrier := {x | ∀ i, x i ∈ A i}
  zero_mem' i := (A i).zero_mem
  neg_mem' h i := (A i).neg_mem (h i)

@[simp] theorem mem_pi (x : ∀ i, W i) : x ∈ pi A ↔ ∀ i, x i ∈ A i := Iff.rfl

theorem coe_pi : (pi A : Set (∀ i, W i)) = Set.univ.pi (fun i => (A i : Set (W i))) := by
  ext; simp [Set.mem_pi]

theorem pi_add_pi : pi A + pi B = pi (fun i => A i + B i) := by
  ext x
  constructor
  · rintro ⟨_,ha,_,hb,rfl⟩
    exact fun i => add_mem (ha i) (hb i)
  · simp only [mem_pi, mem_add]
    intro h
    choose a ha b hb he using h
    exact ⟨a,ha,b,hb,funext he⟩

variable [Fintype ι] [∀ i, Finite (W i)]

theorem vol_pi : (pi A).vol = ∑ i, (A i).vol := by
  rw [vol, coe_pi]; exact logSize_pi _ fun i => (A i).nonempty

theorem drift_pi : (pi A).drift (pi B) = ∑ i, (A i).drift (B i) := by
  rw [drift, pi_add_pi, vol_pi, vol_pi, ← Finset.sum_sub_distrib]; rfl

theorem err_pi : (pi A).err = ∑ i, (A i).err := drift_pi ..

end pi

end Body
end OAI.NumberTheory.Langlands
