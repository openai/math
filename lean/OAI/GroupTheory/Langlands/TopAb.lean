module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Topology.Connected.TotallyDisconnected

import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
import Mathlib.GroupTheory.Abelianization.Defs
import OAI.NumberTheory.Langlands.ContinuousMonoidHom.Desc
import OAI.Topology.Langlands.IsOpenQuotientMap.OpenQuotient

/-!
# Topological abelianization
-/

public section

noncomputable section

namespace OAI.GroupTheory.Langlands

open NumberTheory.Langlands

open _root_.Topology

variable {G H A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CommGroup A] [TopologicalSpace A]

section IsTopAb

variable {M : Type*} [Group M] [TopologicalSpace M]

/-- `π` exhibits `M` as the maximal Hausdorff commutative quotient of `G`. -/
structure IsTopAb (π : G →ₜ* M) : Prop where
  isOpenQuotientMap : IsOpenQuotientMap π
  ker : π.toMonoidHom.ker = (commutator G).topologicalClosure

variable {π : G →ₜ* M}

theorem IsTopAb.surjective (hπ : IsTopAb π) : Function.Surjective π :=
  hπ.isOpenQuotientMap.surjective

theorem IsTopAb.isQuotientMap (hπ : IsTopAb π) : IsQuotientMap π :=
  hπ.isOpenQuotientMap.isQuotientMap

variable [T2Space A]

theorem commutator_topologicalClosure_le_ker (f : G →ₜ* A) :
    (commutator G).topologicalClosure ≤ f.toMonoidHom.ker :=
  Subgroup.topologicalClosure_minimal _ (Abelianization.commutator_subset_ker _)
    (isClosed_eq f.continuous continuous_const)

/-- Factor through a topological abelianization. -/
def IsTopAb.lift (hπ : IsTopAb π) (f : G →ₜ* A) : M →ₜ* A :=
  π.descAlong f hπ.isQuotientMap (hπ.ker ▸ commutator_topologicalClosure_le_ker f)

@[simp] theorem IsTopAb.lift_apply (hπ : IsTopAb π) (f : G →ₜ* A) (x : G) :
    hπ.lift f (π x) = f x :=
  ContinuousMonoidHom.descAlong_apply ..

end IsTopAb

variable (G)

/-- Opaque wrapper around `TopologicalAbelianization`. -/
def TopAb : Type _ := TopologicalAbelianization G

namespace TopAb

open OAI renaming Topology.Langlands.IsOpenQuotientMap.totallyDisconnectedSpace_of_lc → IsOpenQuotientMap.totallyDisconnectedSpace_of_lc

@[no_expose] instance : CommGroup (TopAb G) :=
  inferInstanceAs (CommGroup (TopologicalAbelianization G))

@[no_expose] instance : TopologicalSpace (TopAb G) :=
  inferInstanceAs (TopologicalSpace (TopologicalAbelianization G))

instance : IsTopologicalGroup (TopAb G) :=
  inferInstanceAs (IsTopologicalGroup (TopologicalAbelianization G))

instance : T2Space (TopAb G) :=
  have : IsClosed ((commutator G).topologicalClosure : Set G) := isClosed_closure
  inferInstanceAs (T2Space (TopologicalAbelianization G))

instance [CompactSpace G] : CompactSpace (TopAb G) :=
  inferInstanceAs (CompactSpace (TopologicalAbelianization G))

instance [LocallyCompactSpace G] : LocallyCompactSpace (TopAb G) :=
  inferInstanceAs (LocallyCompactSpace (TopologicalAbelianization G))

instance [SecondCountableTopology G] : SecondCountableTopology (TopAb G) :=
  inferInstanceAs (SecondCountableTopology (TopologicalAbelianization G))

/-- Canonical projection. -/
def mk : G →ₜ* TopAb G :=
  show G →ₜ* TopologicalAbelianization G from
  ⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩

theorem isTopAb_mk : IsTopAb (mk G) where
  isOpenQuotientMap := QuotientGroup.isOpenQuotientMap_mk
  ker := QuotientGroup.ker_mk' _

theorem surjective_mk : Function.Surjective (mk G) := (isTopAb_mk G).surjective

instance [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] :
    TotallyDisconnectedSpace (TopAb G) :=
  (isTopAb_mk G).isOpenQuotientMap.totallyDisconnectedSpace_of_lc

variable {G}

section Lift

variable [T2Space A]

/-- Descend to the topological abelianization. -/
def lift (f : G →ₜ* A) : TopAb G →ₜ* A :=
  (isTopAb_mk G).lift f

@[simp] theorem lift_mk (f : G →ₜ* A) (x : G) :
    lift f (mk G x) = f x :=
  (isTopAb_mk G).lift_apply f x

end Lift

/-- Functoriality. -/
def map (f : G →ₜ* H) : TopAb G →ₜ* TopAb H :=
  lift ((mk H).comp f)

@[simp] theorem map_mk (f : G →ₜ* H) (x : G) :
    map f (mk G x) = mk H (f x) :=
  lift_mk _ _

@[simp] theorem map_id (x : TopAb G) :
    map (ContinuousMonoidHom.id G) x = x := by
  obtain ⟨y, rfl⟩ := surjective_mk G x
  exact map_mk _ y

theorem map_comp {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    (g : H →ₜ* K) (f : G →ₜ* H) (x : TopAb G) :
    map (g.comp f) x = map g (map f x) := by
  obtain ⟨y, rfl⟩ := surjective_mk G x
  rw [map_mk, map_mk, map_mk]
  rfl

end TopAb

end OAI.GroupTheory.Langlands
