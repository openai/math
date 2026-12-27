module

public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.MapsTo
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull

/-!
# Complete filtrations

Completeness with respect to a decreasing sequence of subobjects.
-/

@[expose] public section
noncomputable section
universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory _root_.CategoryTheory.Subobject
open Category Limits Opposite

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {X Y Z : C} {S T R : Subobject X}

/-- Step map on quotients. -/
def quotStep (h : S ≤ T) : S.quot ⟶ T.quot := (MapsTo.of_le h).quot

@[reassoc (attr := simp)]
lemma proj_quotStep (h : S ≤ T) : S.proj ≫ quotStep h = T.proj := by simp [quotStep]

@[simp] lemma quotStep_refl : quotStep (le_refl S) = 𝟙 _ := MapsTo.quot_id _

@[reassoc (attr := simp)]
lemma quotStep_comp (h : S ≤ T) (k : T ≤ R) :
    quotStep h ≫ quotStep k = quotStep (h.trans k) := by
  rw [← cancel_epi S.proj]
  simp

variable {U V : ℕ → Subobject X}

/-- Inverse system of subobjects. -/
def subTower (h : Antitone U) : ℕᵒᵖ ⥤ C where
  obj i := U i.unop
  map f := ofLE _ _ (h (leOfHom f.unop))
  map_id _ := by simp
  map_comp _ _ := by simp

/-- Inverse system of quotients. -/
def quotTower (h : Antitone U) : ℕᵒᵖ ⥤ C where
  obj i := (U i.unop).quot
  map f := quotStep (h (leOfHom f.unop))
  map_id _ := quotStep_refl
  map_comp _ _ := (quotStep_comp ..).symm

/-- Cone of projections. -/
def quotCone (h : Antitone U) : Cone (quotTower h) where
  pt := X
  π :=
    { app := fun i => (U i.unop).proj
      naturality := fun _ _ f => (id_comp _).trans (proj_quotStep (h (leOfHom f.unop))).symm }

/-- Complete (including separated) filtration. -/
structure Fill (U : ℕ → Subobject X) : Prop where
  anti : Antitone U
  lim : Nonempty (IsLimit (quotCone anti))

namespace Fill

variable (h : Fill U)

/-- Completeness as a limit property. -/
def isLimit : IsLimit (quotCone h.anti) := h.lim.some

include h in
lemma hom_ext {f g : Y ⟶ X} (he : ∀ i, f ≫ (U i).proj = g ≫ (U i).proj) : f = g :=
  h.isLimit.hom_ext fun i => he i.unop

/-- Lift a compatible system. -/
def lift (f : ∀ i, Y ⟶ (U i).quot)
    (hf : ∀ {i j : ℕ} (le : i ≤ j), f j ≫ quotStep (h.anti le) = f i) : Y ⟶ X :=
  h.isLimit.lift
    { pt := Y
      π :=
        { app := fun i => f i.unop
          naturality := fun _ _ g => (id_comp _).trans (hf (leOfHom g.unop)).symm } }

@[reassoc (attr := simp)]
lemma lift_proj (f : ∀ i, Y ⟶ (U i).quot)
    (hf : ∀ {i j : ℕ} (le : i ≤ j), f j ≫ quotStep (h.anti le) = f i) (i : ℕ) :
    h.lift f hf ≫ (U i).proj = f i :=
  h.isLimit.fac _ (op i)

lemma of_lift (anti : Antitone U)
    (uniq : ∀ {Y} {f g : Y ⟶ X}, (∀ i, f ≫ (U i).proj = g ≫ (U i).proj) → f = g)
    (ex : ∀ {Y} (f : ∀ i, Y ⟶ (U i).quot),
      (∀ {i j : ℕ} (le : i ≤ j), f j ≫ quotStep (anti le) = f i) →
      ∃ g, ∀ i, g ≫ (U i).proj = f i) :
    Fill U := by
  have (s : Cone (quotTower anti)) :
      ∃ g, ∀ i, g ≫ (quotCone anti).π.app i = s.π.app i := by
    obtain ⟨g, hg⟩ := ex (fun i => s.π.app (op i)) fun le => s.w (homOfLE le).op
    exact ⟨g, fun i => hg i.unop⟩
  choose lift fac using this
  exact ⟨anti, ⟨{
    lift := lift
    fac := fac
    uniq := fun s _ eq => uniq (fun i => (eq (op i)).trans (fac s (op i)).symm) }⟩⟩

include h in
lemma of_le_all (S : Subobject X) (le : ∀ i, S ≤ U i) : S = ⊥ := by
  have : S.arrow = 0 := h.hom_ext (fun i => by
    rw [zero_comp, ← ofLE_arrow (le i), assoc, cokernel.condition, comp_zero])
  rw [← mk_arrow S, ← imageSubobject_mono, image_eq_bot_iff]
  exact this

include h

lemma iInf_eq_bot [BSD.SharedCat.SubobjectComplete C] : ⨅ i, U i = ⊥ :=
  h.of_le_all _ fun _ => iInf_le _ _

variable {W : ℕ → Subobject Y}

/-- Complete targets accept compatible systems transported along continuous maps. -/
lemma transfer (k : Antitone W) (f : Y ⟶ X)
    (hf : ∀ j, ∃ i, MapsTo f (W i) (U j)) (s : ∀ i, Z ⟶ (W i).quot)
    (hs : ∀ {i i' : ℕ} (le : i ≤ i'), s i' ≫ quotStep (k le) = s i) :
    ∃ g : Z ⟶ X, ∀ {i j} (m : MapsTo f (W i) (U j)), g ≫ (U j).proj = s i ≫ m.quot := by
  have c {i i' j} (a : MapsTo f (W i) (U j)) (le : i ≤ i') :
      s i ≫ a.quot = s i' ≫ (a.mono_left (k le)).quot := by
    have eq : quotStep (k le) ≫ a.quot = (a.mono_left (k le)).quot := by
      rw [← cancel_epi (W i').proj]
      simp
    rw [← hs le, assoc, eq]
  choose t m using hf
  have d {i j} (a : MapsTo f (W i) (U j)) :
      s (t j) ≫ (m j).quot = s i ≫ a.quot := by
    rw [c (m j) (le_max_left _ i), c a (le_max_right (t j) _)]
  have nat {j j'} (le : j ≤ j') :
      (s (t j') ≫ (m j').quot) ≫ quotStep (h.anti le) = s (t j) ≫ (m j).quot := by
    have eq : (m j').quot ≫ quotStep (h.anti le) = ((m j').mono_right (h.anti le)).quot := by
      rw [← cancel_epi (W (t j')).proj]
      simp
    rw [assoc, eq, ← d]
  exact ⟨h.lift _ nat, fun a => (h.lift_proj ..).trans (d a)⟩

/-- Retract by continuous maps. -/
lemma retract (k : Antitone W) (f : Y ⟶ X) (g : X ⟶ Y) (e : f ≫ g = 𝟙 _)
    (hf : ∀ j, ∃ i, MapsTo f (W i) (U j))
    (hg : ∀ i, ∃ j, MapsTo g (U j) (W i)) :
    Fill W := by
  refine of_lift k ?_ ?_
  · intro A x y he
    have := mono_of_mono_fac e
    rw [← cancel_mono f]
    refine h.hom_ext fun j => ?_
    obtain ⟨i, a⟩ := hf j
    rw [assoc, assoc, ← a.proj_quot, ← assoc, he, assoc]
  intro A s hs
  obtain ⟨x, hx⟩ := h.transfer k f hf s hs
  refine ⟨x ≫ g, fun i => ?_⟩
  obtain ⟨j, b⟩ := hg i
  obtain ⟨u, hu⟩ := hf j
  have a : MapsTo f (W (max i u)) (U j) := hu.mono_left (k (le_max_right ..))
  have eq : a.quot ≫ b.quot = quotStep (k (le_max_left ..)) := by
    rw [← cancel_epi (W (max i u)).proj, a.proj_quot_assoc, b.proj_quot, ← assoc, e,
      id_comp, proj_quotStep]
  rw [assoc, ← b.proj_quot, ← assoc, hx a, assoc, eq, hs (le_max_left ..)]

lemma cofinal (k : Antitone V) (h₁ : ∀ j, ∃ i, V i ≤ U j) (h₂ : ∀ i, ∃ j, U j ≤ V i) :
    Fill V :=
  h.retract k (𝟙 X) (𝟙 X) (id_comp _)
    (fun j => (h₁ j).imp fun _ => MapsTo.of_le)
    (fun i => (h₂ i).imp fun _ => MapsTo.of_le)

/-- On an open subobject. -/
lemma pull_of_mono (f : Y ⟶ X) [Mono f] (n : ℕ) (le : U n ≤ imageSubobject f) :
    Fill (fun i => (U i).pull f) := by
  have k : Antitone (fun i => (U i).pull f) := fun _ _ e => pull_mono f (h.anti e)
  refine of_lift k ?_ ?_
  · intro A x y he
    rw [← cancel_mono f]
    refine h.hom_ext fun i => ?_
    rw [assoc, assoc, ← (MapsTo.pull f _).proj_quot, ← assoc, he, assoc]
  intro A s hs
  obtain ⟨x, hx⟩ := h.transfer k f (fun j => ⟨_, MapsTo.pull f (U j)⟩) s hs
  have zero : x ≫ cokernel.π f = 0 := by
    let r := cokernel.desc _ (cokernel.π f) (le_kernel_iff.mp
      (le.trans (image_le_kernel_iff.mpr (cokernel.condition f))))
    have fac : (U n).proj ≫ r = cokernel.π f := cokernel.π_desc ..
    have z : (MapsTo.pull f (U n)).quot ≫ r = 0 := by
      rw [← cancel_epi ((U n).pull f).proj, MapsTo.proj_quot_assoc, fac, cokernel.condition, comp_zero]
    rw [← fac, ← assoc, hx (MapsTo.pull ..), assoc, z, comp_zero]
  refine ⟨Abelian.monoLift f x zero, fun i => ?_⟩
  have := (MapsTo.pull f (U i)).mono_quot_iff.mpr rfl
  rw [← cancel_mono (MapsTo.pull f (U i)).quot, assoc, MapsTo.proj_quot,
    ← assoc, Abelian.monoLift_comp, hx (MapsTo.pull ..)]

lemma restrict (S : Subobject X) (n : ℕ) (le : U n ≤ S) :
    Fill (fun i => (U i).pull S.arrow) :=
  h.pull_of_mono _ n (by rw [imageSubobject_mono, mk_arrow]; exact le)

end Fill
end OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject
