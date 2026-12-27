module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VRep.Operations

/-! # Finite sums -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate BSD.Common CategoryTheory
namespace BSD.P6.PathMark

universe v u v' u'

open Filter Topology Limits
open scoped Classical
variable {I : Type} [Finite I]

namespace VB
variable {X : QP ℚ} (E : I → VB X)

@[instance_reducible]
def sumRule : Rule X (fun x => ∀ i, (E i).fiber x) where
  Valid v x := ∀ i, (E i).Valid (fun y => v y i) x
  event h := eventually_all.mpr fun i => (E i).fabric.event (h i)
  cong h e i := (E i).fabric.cong (h i) (e.mono fun _ p => congrFun p i)
  zero _ i := (E i).fabric.zero _
  add h k i := (E i).fabric.add (h i) (k i)
  smul g h i := (E i).fabric.smul g (h i)

theorem valid_single (i) {s : (E i).Raw} {x} (h : (E i).Valid s x) :
    (sumRule E).Valid (fun y => Pi.single i (s y)) x := by
  intro j
  by_cases e : j = i
  · subst j; simpa using h
  · simp_rw [Pi.single_eq_of_ne e]; exact (E j).fabric.zero x

theorem ribbon_sum : (sumRule E).fabric.Ribbon := by
  cases nonempty_fintype I
  intro x
  choose J _ s hs using fun i => (E i).ribbon x
  refine ⟨Sigma J, inferInstance, fun p y => Pi.single p.1 (s p.1 p.2 y), ?_⟩
  filter_upwards [eventually_all.mpr hs] with y hy
  refine Fabric.ribbonBasis ⟨?_, ?_⟩ (Pi.basis fun i => (hy i).basis) ?_
  · intro p
    exact valid_single E p.1 ((hy p.1).valid _)
  · intro v hv
    choose a ha ea using fun i => (hy i).spans (hv i)
    refine ⟨fun p => a p.1 p.2, fun p => ha _ _, ?_⟩
    filter_upwards [eventually_all.mpr ea] with z ez
    rw [Fintype.sum_sigma]
    change (∑ i, ∑ j, a i j z • (Pi.single i (s i j z) : ∀ k, (E k).fiber z)) = _
    funext k
    simp only [Finset.sum_apply, Pi.smul_apply]
    rw [Finset.sum_eq_single k]
    · simpa using ez k
    · intro i _ h
      simp [Pi.single_eq_of_ne h.symm]
    · simp
  · intro p
    refine (Pi.basis_apply _ p).trans ?_
    simp
    exact (hy _).basis_apply _

@[instance_reducible]
def sumBundle : VB X where
  fiber x := ∀ i, (E i).fiber x
  rule u := sumRule fun i => (E i).pull u
  ribbon_rule _ := ribbon_sum _
  change_rule u v := by exact fun h i => (E i).change_rule u v (h i)

def sumπ (i) : sumBundle E ⟶ E i :=
  ⟨fun _ => LinearMap.proj i, fun h => h i⟩

def sumι (i) : E i ⟶ sumBundle E :=
  ⟨fun x => LinearMap.single ℂ (fun i => (E i).fiber x) i, fun h => valid_single E i h⟩

@[simp] theorem ι_π (i) : sumι E i ≫ sumπ E i = 𝟙 _ :=
  hom_ext fun _ _ => Pi.single_eq_same i _

theorem ι_π_ne {i j} (h : i ≠ j) : sumι E i ≫ sumπ E j = 0 :=
  hom_ext fun _ _ => Pi.single_eq_of_ne h.symm _

variable {E} {F : I → VB X} {G : VB X}

def sumLift (a : ∀ i, G ⟶ E i) : G ⟶ sumBundle E :=
  ⟨fun _ => LinearMap.pi fun i => (a i).atPt _, fun h i => (a i).valid' h⟩

@[simp] theorem sumLift_π (a : ∀ i, G ⟶ E i) (i) : sumLift a ≫ sumπ E i = a i := rfl

theorem sum_ext {a b : G ⟶ sumBundle E}
    (h : ∀ i, a ≫ sumπ E i = b ≫ sumπ E i) : a = b :=
  congrArg sumLift (funext h)

def sumMap (a : ∀ i, E i ⟶ F i) : sumBundle E ⟶ sumBundle F :=
  sumLift fun i => sumπ E i ≫ a i

@[simp] theorem sumMap_π (a : ∀ i, E i ⟶ F i) (i) :
    sumMap a ≫ sumπ F i = sumπ E i ≫ a i := rfl

theorem ι_sumMap (a : ∀ i, E i ⟶ F i) (i) :
    sumι E i ≫ sumMap a = a i ≫ sumι F i := by
  apply sum_ext
  intro j
  rw [Category.assoc, sumMap_π, Category.assoc, ← Category.assoc]
  by_cases h : i = j
  · subst j; simp
  · rw [ι_π_ne _ h, ι_π_ne _ h, zero_comp, comp_zero]

@[instance_reducible]
def sumIso (e : ∀ i, E i ≅ F i) : sumBundle E ≅ sumBundle F where
  hom := sumMap fun i => (e i).hom
  inv := sumMap fun i => (e i).inv
  hom_inv_id := congrArg sumMap (funext fun i => (e i).hom_inv_id)
  inv_hom_id := congrArg sumMap (funext fun i => (e i).inv_hom_id)

variable (E)

theorem rank_sumBundle [Fintype I] (x) :
    (sumBundle E).rank x = ∑ i, (E i).rank x :=
  Module.finrank_pi_fintype _

theorem sum_total [Fintype I] : ∑ i, sumπ E i ≫ sumι E i = 𝟙 _ := by
  apply sum_ext
  intro j
  rw [Preadditive.sum_comp, Finset.sum_eq_single j]
  · simp
  · intro i _ h
    rw [Category.assoc, ι_π_ne _ h, comp_zero]
  · simp

end VB

namespace VRep
variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {X Y Z : C ⥤ QP ℚ} {G : VRep X}
variable (E : I → VRep X)

@[instance_reducible]
def sumBundle : VRep X where
  obj j := VB.sumBundle fun i => (E i).obj j
  map f s t w := VB.sumMap fun i => (E i).map f s t w
  iso_map f s t w := (VB.sumIso fun i => asIso ((E i).map f s t w)).isIso_hom
  map_id j s := congrArg VB.sumMap (funext fun i => (E i).map_id j s)
  map_comp f g r s t w w' := congrArg VB.sumMap (funext fun i => (E i).map_comp f g r s t w w')
  map_pull f a s t w := congrArg VB.sumMap (funext fun i => (E i).map_pull f a s t w)

theorem pull_sumBundle (u : Y ⟶ X) :
    (sumBundle E).pull u = sumBundle fun i => (E i).pull u := rfl

def sumπ (i) : sumBundle E ⟶ E i :=
  ⟨fun _ => VB.sumπ _ i, fun _ _ _ _ => rfl⟩

def sumι (i) : E i ⟶ sumBundle E :=
  ⟨fun j => VB.sumι (fun k => (E k).obj j) i,
   fun f s t w => (VB.ι_sumMap (fun i => (E i).map f s t w) i).symm⟩

@[simp] theorem ι_π (i) : sumι E i ≫ sumπ E i = 𝟙 _ :=
  hom_ext fun j => VB.ι_π (fun k => (E k).obj j) i

theorem ι_π_ne {i j} (h : i ≠ j) : sumι E i ≫ sumπ E j = 0 :=
  hom_ext fun l => VB.ι_π_ne (fun k => (E k).obj l) h

theorem surj_sumπ (i) : Surj (sumπ E i) := surj_split _ _ (ι_π E i)

theorem sum_rank [Fintype I] {r : I → ℕ} (h : ∀ i, (E i).Rank (r i)) :
    (sumBundle E).Rank (∑ i, r i) :=
  fun j x => (VB.rank_sumBundle (fun i => (E i).obj j) x).trans
    (Finset.sum_congr rfl fun i _ => h i j x)

theorem sum_total [Fintype I] : ∑ i, sumπ E i ≫ sumι E i = 𝟙 _ :=
  hom_ext fun j => by rw [sum_app]; exact VB.sum_total (fun i => (E i).obj j)

variable {E} {F : I → VRep X}

def sumLift (a : ∀ i, G ⟶ E i) : G ⟶ sumBundle E :=
  ⟨fun j => VB.sumLift fun i => (a i).app j,
    fun f s t w => congrArg VB.sumLift (funext fun i => (a i).naturality f s t w)⟩

@[simp] theorem sumLift_π (a : ∀ i, G ⟶ E i) (i) : sumLift a ≫ sumπ E i = a i := rfl

theorem sum_ext {a b : G ⟶ sumBundle E}
    (h : ∀ i, a ≫ sumπ E i = b ≫ sumπ E i) : a = b :=
  congrArg sumLift (funext h)

def sumMap (a : ∀ i, E i ⟶ F i) : sumBundle E ⟶ sumBundle F :=
  sumLift fun i => sumπ E i ≫ a i

@[simp] theorem sumMap_π (a : ∀ i, E i ⟶ F i) (i) :
    sumMap a ≫ sumπ F i = sumπ E i ≫ a i := rfl

theorem ι_sumMap (a : ∀ i, E i ⟶ F i) (i) :
    sumι E i ≫ sumMap a = a i ≫ sumι F i := by
  apply sum_ext
  intro j
  rw [Category.assoc, sumMap_π, Category.assoc, ← Category.assoc]
  by_cases h : i = j
  · subst j; simp
  · rw [ι_π_ne _ h, ι_π_ne _ h, zero_comp, comp_zero]

@[instance_reducible]
def sumIso (e : ∀ i, E i ≅ F i) : sumBundle E ≅ sumBundle F where
  hom := sumMap fun i => (e i).hom
  inv := sumMap fun i => (e i).inv
  hom_inv_id := congrArg sumMap (funext fun i => (e i).hom_inv_id)
  inv_hom_id := congrArg sumMap (funext fun i => (e i).inv_hom_id)

variable (E)

section
variable [Fintype I] {E}

def isoSum (π : ∀ i, G ⟶ E i) (ι : ∀ i, E i ⟶ G)
    (same : ∀ i, ι i ≫ π i = 𝟙 _)
    (diff : ∀ i j, i ≠ j → ι i ≫ π j = 0)
    (total : ∑ i, π i ≫ ι i = 𝟙 _) :
    G ≅ sumBundle E where
  hom := sumLift π
  inv := ∑ i, sumπ E i ≫ ι i
  hom_inv_id := by simp_rw [Preadditive.comp_sum, ← Category.assoc, sumLift_π, total]
  inv_hom_id := sum_ext fun j => by
    rw [Category.assoc, sumLift_π, Preadditive.sum_comp, Finset.sum_eq_single j]
    · simp [same]
    · intro i _ h
      rw [Category.assoc, diff _ _ h, comp_zero]
    · simp
end

def mapSum (L : VRep X ⥤ VRep Y) [L.Additive] :
    L.obj (sumBundle E) ≅ sumBundle fun i => L.obj (E i) :=
  letI := Fintype.ofFinite I
  isoSum (fun i => L.map (sumπ E i)) (fun i => L.map (sumι E i))
    (fun i => by rw [← L.map_comp, ι_π, L.map_id])
    (fun i j h => by rw [← L.map_comp, ι_π_ne _ h, L.map_zero])
    (by simp_rw [← L.map_comp, ← L.map_sum, sum_total, L.map_id])

variable {J : Type} [Finite J]

def flatten (F : I → J → VRep X) :
    (sumBundle fun i => sumBundle (F i)) ≅
    (sumBundle fun p : I × J => F p.1 p.2) where
  hom := sumLift fun p => sumπ _ p.1 ≫ sumπ _ p.2
  inv := sumLift fun i => sumLift fun j => sumπ _ (i,j)
  hom_inv_id := rfl
  inv_hom_id := rfl

def tensorSum (F : J → VRep X) :
    (sumBundle E).tensor (sumBundle F) ≅
      (sumBundle fun p : I × J => (E p.1).tensor (F p.2)) :=
  mapSum E (rightTensor (sumBundle F)) ≪≫
    sumIso (fun i => mapSum F (leftTensor (E i))) ≪≫
    flatten (fun i j => (E i).tensor (F j))

def prodSum (F : J → VRep X) :
    (sumBundle E).prod (sumBundle F) ≅ sumBundle (Sum.elim E F) where
  hom := sumLift fun
    | .inl i => fst _ _ ≫ sumπ E i
    | .inr j => snd _ _ ≫ sumπ F j
  inv := prodLift (sumLift fun i => sumπ (Sum.elim E F) (.inl i))
    (sumLift fun j => sumπ (Sum.elim E F) (.inr j))
  hom_inv_id := rfl
  inv_hom_id := sum_ext fun | .inl _ => rfl | .inr _ => rfl

def sumUnique [Unique I] : E default ≅ sumBundle E where
  hom := sumι E default
  inv := sumπ E default
  hom_inv_id := ι_π E _
  inv_hom_id := sum_ext fun i => by rw [Unique.eq_default i]; simp

def sumReindex (e : J ≃ I) : sumBundle E ≅ sumBundle fun j => E (e j) :=
  letI := Fintype.ofFinite I
  letI := Fintype.ofFinite J
  isoSum (fun j => sumπ E (e j)) (fun j => sumι E (e j))
    (fun _ => ι_π E _) (fun _ _ h => ι_π_ne E (e.injective.ne h))
    ((e.sum_comp (fun i => sumπ E i ≫ sumι E i)).trans (sum_total E))

theorem sum_rank_const {r} (h : ∀ i, (E i).Rank r) : (sumBundle E).Rank (Nat.card I * r) := by
  cases nonempty_fintype I
  simpa [Nat.card_eq_fintype_card] using sum_rank E h

theorem isZero_sum [IsEmpty I] : IsZero (sumBundle E) := by
  apply isZero_iff.mpr
  simpa using sum_rank_const E (r := 0) isEmptyElim

def freeAsSum (X : C ⥤ QP ℚ) (I : Type) [Finite I] :
    free X I ≅ sumBundle fun _ : I => one X :=
  Iso.refl _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VRep
