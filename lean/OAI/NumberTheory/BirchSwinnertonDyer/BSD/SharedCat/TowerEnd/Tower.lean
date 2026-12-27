module

public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.End
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TowerEndDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ray
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfMetric

/-! Actions of towers on sections, and their rank topology.

For `TowerEnd X ps` and an exact (or just additive) sensor `P`,
install `letI := TowerEnd.rank P X ps` for the rank topology: pointwise on
measured sections of the level slots at every twist.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter Topology

namespace BSD.SharedCat.TowerEnd
open P2 QSlot
open scoped ERankMetric ENNReal

variable {I T C A : Type*} [Finite I] [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable [Category* C] [Category* A] [Abelian C] [Abelian A]
variable {X : Sh I T C} {ps : List (Cut T)}

lemma add_sections : (sections I C).Additive := by
  unfold sections
  exact Functor.additive_of_preserves_binary_products _

attribute [local instance] add_sections

/-- Action on sections of a slot. -/
def gamma (qs : List (Cut T)) (hq : Live X ps qs) (t : T) :
    TowerEnd X ps →+* End ((Γ (QSlot X qs)).obj t) :=
  ((sections I C).mapEndRingHom _).comp (app qs hq t)

lemma gamma_coeHom (qs : List (Cut T)) (hq : Live X ps qs) (t : T) (a : TowerEnd X ps) :
    (gamma qs hq t a).coeHom = (Γmap (slot qs hq a).coeHom).app t := rfl

variable (P : C ⥤ A) [P.Additive]

/-- Action seen by the sensor. -/
def probe (qs : List (Cut T)) (hq : Live X ps qs) (t : T) :
    TowerEnd X ps →+* End (P.obj ((Γ (QSlot X qs)).obj t)) :=
  (P.mapEndRingHom _).comp (gamma qs hq t)

lemma probe_coeHom (qs : List (Cut T)) (hq : Live X ps qs) (t : T) (a : TowerEnd X ps) :
    (probe P qs hq t a).coeHom = P.map (gamma qs hq t a).coeHom := rfl

def allLevels (X : Sh I T C) (ps : List (Cut T)) :
    TowerEnd X ps →+* ∀ u : ℕ × T, End (P.obj ((Γ (QSlot X (level ps u.1))).obj u.2)) :=
  RingHom.pi fun u => probe P _ (.level X ps u.1) u.2

variable [LengthInf A]

@[instance_reducible] def rank (X : Sh I T C) (ps : List (Cut T)) : UniformSpace (TowerEnd X ps) :=
  .comap (allLevels P X ps) inferInstance

lemma inducing :
    letI := rank P X ps
    IsUniformInducing (allLevels P X ps) := by
  let := rank P X ps
  exact ⟨rfl⟩

private lemma transfer {R S : Type*} [Ring R] [Ring S]
    [UniformSpace R] [UniformSpace S] [IsUniformAddGroup S] [ContinuousMul S]
    (f : R →+* S) (h : IsUniformInducing f) : IsUniformAddGroup R ∧ IsTopologicalRing R := by
  have := h.isUniformAddGroup f
  have := h.isInducing.continuousMul f
  exact ⟨inferInstance, {}⟩

instance :
    letI := rank P X ps
    IsUniformAddGroup (TowerEnd X ps) := by
  let := rank P X ps
  exact (transfer _ (inducing P)).1

instance :
    letI := rank P X ps
    IsTopologicalRing (TowerEnd X ps) := by
  let := rank P X ps
  exact (transfer _ (inducing P)).2

lemma continuous_level (n : ℕ) (t : T) :
    letI := rank P X ps
    Continuous (probe P _ (.level X ps n) t) := by
  let := rank P X ps
  exact (continuous_apply (n,t)).comp (inducing P).isInducing.continuous

lemma tendsto_rank_iff {ι : Type*} (f : ι → TowerEnd X ps) (l : Filter ι) (a : TowerEnd X ps) :
    letI := rank P X ps
    Tendsto f l (𝓝 a) ↔ ∀ n t, Tendsto (fun i => probe P _ (.level X ps n) t (f i)) l
      (𝓝 (probe P _ (.level X ps n) t a)) := by
  let := rank P X ps
  rw [(inducing P).isInducing.tendsto_nhds_iff, tendsto_pi_nhds, Prod.forall]
  rfl

end BSD.SharedCat.TowerEnd

end OAI.NumberTheory.BirchSwinnertonDyer
