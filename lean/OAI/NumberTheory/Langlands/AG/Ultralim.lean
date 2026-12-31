module

public import OAI.NumberTheory.Langlands.AG.InvSystem.Spec
public import OAI.NumberTheory.Langlands.AG.AlgebraColim.Algebra
public import OAI.NumberTheory.Langlands.AG.ValuativeDefs
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
Algebra of ultraproduct for proving spreading of proper morphisms.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG.Ultralim

variable {k : Type} [CommRing k] {I : Type} (u : Ultrafilter I)
  (A B : I → CommAlgCat.{0} k)

abbrev Idx := ({s : Set I // s ∈ u})ᵒᵈ

variable {u}

instance : OrderBot (Idx u) where
  bot := OrderDual.toDual ⟨Set.univ, Filter.univ_mem⟩
  bot_le _ := Set.subset_univ _

instance : IsDirectedOrder (Idx u) :=
  ⟨fun i j => ⟨OrderDual.toDual ⟨_, Filter.inter_mem i.2 j.2⟩,
    Set.inter_subset_left, Set.inter_subset_right⟩⟩

abbrev ind (i : Idx u) : Set I := i.ofDual.1

abbrev patch (i : Idx u) := CommAlgCat.of k (∀ x : ind i, A x)

def ev (i : Idx u) (x : ind i) : patch A i ⟶ A x :=
  CommAlgCat.ofHom (Pi.evalAlgHom k (fun y : ind i => (A y : Type)) x)

def res {i j : Idx u} (h : i ≤ j) : patch A i ⟶ patch A j :=
  CommAlgCat.ofHom (AlgHom.pi fun x => (ev A i ⟨x, h x.property⟩).hom)

lemma res_ev {i j : Idx u} (h : i ≤ j) (x : ind j) :
    res A h ≫ ev A j x = ev A i ⟨x, h x.property⟩ := rfl

variable (u)

def index : Idx u ⥤ CommAlgCat.{0} k where
  obj := patch A
  map h := res A (leOfHom h)
  map_id _ := rfl
  map_comp _ _ := rfl

def atU : CommAlgCat.{0} k := colimit (index u A)

variable {u}

def push (i : Idx u) : patch A i ⟶ atU u A := colimit.ι (index u A) i

lemma res_push {i j : Idx u} (h : i ≤ j) : res A h ≫ push A j = push A i :=
  colimit.w (index u A) (homOfLE h)

variable {A B}

def patchMap (f : ∀ x, A x ⟶ B x) (i : Idx u) : patch A i ⟶ patch B i :=
  CommAlgCat.ofHom (AlgHom.pi fun x => (ev A i x ≫ f x).hom)

variable (u) in
def nt (f : ∀ x, A x ⟶ B x) : index u A ⟶ index u B :=
  ⟨patchMap f, fun _ _ _ => rfl⟩

variable (u) in
def map (f : ∀ x, A x ⟶ B x) : atU u A ⟶ atU u B := colimMap (nt u f)

lemma push_map (f : ∀ x, A x ⟶ B x) (i : Idx u) :
    push A i ≫ map u f = patchMap f i ≫ push B i :=
  ι_colimMap (nt u f) _

variable (u A)

def allRes (i : Idx u) : (∀ x, A x) →ₐ[k] patch A i :=
  AlgHom.pi fun x => Pi.evalAlgHom k _ (x:I)

def proj : (∀ x, A x) →ₐ[k] atU u A :=
  (push A ⊥).hom.comp (allRes u A ⊥)

lemma proj_eq (i : Idx u) (x : ∀ z, A z) : proj u A x = push A i (allRes u A i x) :=
  ConcreteCategory.congr_hom (res_push A (bot_le (a := i))).symm _

lemma proj_surj : Function.Surjective (proj u A) := by
  classical
  intro x
  obtain ⟨i,y,rfl⟩ := AlgebraColim.lift (colimit.isColimit (index u A)) x
  refine ⟨fun z => if h : z ∈ ind i then y ⟨z,h⟩ else 0, ?_⟩
  rw [proj_eq u A i]
  apply congrArg (push A i)
  exact funext fun z => dite_eq_left z.property

lemma proj_eq_iff (x y : ∀ z, A z) :
    proj u A x = proj u A y ↔ ∀ᶠ z in u, x z = y z := by
  constructor
  · intro h
    obtain ⟨i,_,e⟩ := AlgebraColim.eq_stage (colimit.isColimit (index u A)) (i := ⊥)
      (x := allRes u A ⊥ x) (y := allRes u A ⊥ y) h
    exact Filter.mem_of_superset i.2 (fun z hz => congrFun e ⟨z,hz⟩)
  · intro h
    let i : Idx u := .toDual ⟨_,h⟩
    rw [proj_eq u A i, proj_eq u A i]
    exact congrArg _ (funext fun z => z.property)

lemma map_proj (f : ∀ i, A i ⟶ B i) (x : ∀ i, A i) :
    map u f (proj u A x) = proj u B (fun i => f i (x i)) :=
  ConcreteCategory.congr_hom (push_map f (⊥ : Idx u)) (allRes u A ⊥ x)

variable [∀ i, IsDomain (A i)]

instance : IsDomain (atU u A) := by
  have : Nontrivial (atU u A) := ⟨proj u A 0, proj u A 1, fun h =>
    let ⟨_, e⟩ := ((proj_eq_iff ..).mp h).exists
    zero_ne_one e⟩
  have : NoZeroDivisors (atU u A) := by
    constructor
    intro a b
    obtain ⟨x,rfl⟩ := proj_surj u A a
    obtain ⟨y,rfl⟩ := proj_surj u A b
    rw [← map_mul, ← map_zero (proj u A), proj_eq_iff, proj_eq_iff, proj_eq_iff,
      ← Ultrafilter.eventually_or]
    exact fun h => h.mono fun _ h => mul_eq_zero.mp h
  exact NoZeroDivisors.to_isDomain _

instance [∀ i, ValuationRing (A i)] : ValuationRing (atU u A) where
  cond' a b := by
    obtain ⟨x,rfl⟩ := proj_surj u A a
    obtain ⟨y,rfl⟩ := proj_surj u A b
    choose c hc using fun i => PreValuationRing.cond' (x i) (y i)
    refine ⟨proj u A c, ?_⟩
    rw [← map_mul, ← map_mul, proj_eq_iff, proj_eq_iff, ← Ultrafilter.eventually_or]
    exact .of_forall hc

lemma fra :
    let B := fun i => fracAlg (A i)
    let f : ∀ i, A i ⟶ B i := fun _ => toFrac _
    letI := (map u f).hom.toRingHom.toAlgebra
    IsFractionRing (atU u A) (atU u B) := by
  intro B f
  let := (map u f).hom.toRingHom.toAlgebra
  refine ⟨⟨?_, ?_, ?_⟩⟩
  · rintro ⟨a,ha⟩
    obtain ⟨x,rfl⟩ := proj_surj u A a
    have hn := nonZeroDivisors.ne_zero ha
    rw [Ne, ← map_zero (proj u A), proj_eq_iff, ← Ultrafilter.eventually_not] at hn
    let : ∀ i, Field (B i) := fun i => inferInstanceAs (Field (FractionRing (A i)))
    change IsUnit (map u f (proj u A x))
    rw [map_proj, isUnit_iff_exists_inv]
    refine ⟨proj u B (fun i => (f i (x i))⁻¹), ?_⟩
    rw [← map_mul, ← map_one (proj u B), proj_eq_iff]
    exact hn.mono fun i h => mul_inv_cancel₀ ((map_ne_zero_iff _
      (IsFractionRing.injective (A i) (FractionRing (A i)))).mpr h)
  · intro z
    obtain ⟨w,rfl⟩ := proj_surj u B z
    choose t ht using fun i => IsLocalization.surj (S := FractionRing (A i))
      (nonZeroDivisors (A i)) (w i)
    have hn : proj u A (fun i => (t i).2) ≠ 0 := by
      rw [Ne, ← map_zero (proj u A), proj_eq_iff, ← Ultrafilter.eventually_not]
      exact .of_forall fun i => nonZeroDivisors.coe_ne_zero _
    refine ⟨(proj u A (fun i => (t i).1), ⟨_, mem_nonZeroDivisors_of_ne_zero hn⟩), ?_⟩
    change _ * map u f (proj _ _ _) = map u f (proj _ _ _)
    rw [map_proj, map_proj, ← map_mul, proj_eq_iff]
    exact .of_forall ht
  · intro a b h
    obtain ⟨x,rfl⟩ := proj_surj u A a
    obtain ⟨y,rfl⟩ := proj_surj u A b
    change map u f _ = map u f _ at h
    rw [map_proj, map_proj, proj_eq_iff] at h
    refine ⟨1, congrArg _ ((proj_eq_iff ..).mpr (h.mono ?_))⟩
    exact fun i h => IsFractionRing.injective (A i) (FractionRing (A i)) h
