module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Basic

/-!
## Stone quotient representing a privacy field

Profiles on readable bits form a Stone space, quotienting by `agree`.
Readable labels are exactly labels descending along this quotient.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Topology

universe u

namespace BSD.Probe.Stone.Privacy

variable {P : Probe.{u}} {B : P.Stone} (q : B.Privacy) {U V : P.C}

def profile (U : P.C) :
    C(B.X U, { g : B.L U Bool // q.bit g } → Bool) :=
  ⟨fun u g => g.val u, continuous_pi fun g => g.val.continuous⟩

def space (U : P.C) := ↥(Set.range (q.profile U))

instance : TopologicalSpace (q.space U) := by unfold space; infer_instance
instance : T2Space (q.space U) :=
  inferInstanceAs (T2Space (Set.range (q.profile U)))
instance : TotallyDisconnectedSpace (q.space U) :=
  inferInstanceAs (TotallyDisconnectedSpace (Set.range (q.profile U)))

def proj (U : P.C) : C(B.X U, q.space U) :=
  ⟨Set.rangeFactorization (q.profile U), (q.profile U).continuous.subtype_mk _⟩

instance : Nonempty (q.space U) := Nonempty.map (q.proj U) inferInstance

theorem proj_surjective (U : P.C) : Function.Surjective (q.proj U) :=
  Set.rangeFactorization_surjective

instance : CompactSpace (q.space U) :=
  (q.proj_surjective U).compactSpace (q.proj U).continuous

theorem isQuotientMap_proj (U : P.C) : IsQuotientMap (q.proj U) :=
  .of_surjective_continuous (q.proj_surjective U) (q.proj U).continuous

theorem proj_eq_iff {u v : B.X U} :
    q.proj U u = q.proj U v ↔ q.agree u v := by
  constructor
  · intro h g hg
    exact congrFun (congrArg Subtype.val h) ⟨g, hg⟩
  · intro h
    exact Subtype.ext (funext fun g => h g.val g.prop)

variable {Z : Type*} [TopologicalSpace Z]

def spaceDesc (g : C(B.X U, Z)) (h : ∀ u v, q.agree u v → g u = g v) :
    C(q.space U, Z) :=
  (q.isQuotientMap_proj U).lift g (fun u v huv => h u v (q.proj_eq_iff.mp huv))

@[simp]
theorem spaceDesc_comp (g : C(B.X U, Z)) (h) :
    (q.spaceDesc g h).comp (q.proj U) = g := IsQuotientMap.lift_comp _ _ _

@[simp]
theorem spaceDesc_proj (g : C(B.X U, Z)) (h) (u) :
    q.spaceDesc g h (q.proj U u) = g u := ContinuousMap.congr_fun (q.spaceDesc_comp g h) u

theorem read_comap_proj {A : Type*} (x : LocallyConstant (q.space U) A) :
    q.read (x.comap (q.proj U)) :=
  fun _ _ h => congrArg x (q.proj_eq_iff.mpr h)

theorem read_iff_comap_proj {A : Type*} (x : B.L U A) :
    q.read x ↔ ∃ y : LocallyConstant (q.space U) A, y.comap (q.proj U) = x := by
  constructor
  · intro h
    let : TopologicalSpace A := ⊥
    let := discreteTopology_bot A
    let g := q.spaceDesc x.toContinuousMap h
    exact ⟨⟨g, (IsLocallyConstant.iff_continuous _).mpr g.continuous⟩,
      LocallyConstant.ext (q.spaceDesc_proj x.toContinuousMap h)⟩
  · rintro ⟨y, rfl⟩
    exact q.read_comap_proj y

def fwd (a : U ⟶ V) : C(q.space U, q.space V) :=
  q.spaceDesc ((q.proj V).comp (B.fwd a)) (fun _ _ h => q.proj_eq_iff.mpr (h.fwd a))

@[simp]
theorem fwd_proj (a : U ⟶ V) (u) :
    q.fwd a (q.proj U u) = q.proj V (B.fwd a u) :=
  q.spaceDesc_proj _ _ u

def transition {p q : B.Privacy} (h : p ≤ q) (U : P.C) : C(q.space U, p.space U) :=
  q.spaceDesc (p.proj U) (fun _ _ k => p.proj_eq_iff.mpr (k.anti h))

@[simp]
theorem transition_proj {p q : B.Privacy} (h : p ≤ q) (u) :
    transition h U (q.proj U u) = p.proj U u := q.spaceDesc_proj _ _ u

end BSD.Probe.Stone.Privacy

end OAI.NumberTheory.BirchSwinnertonDyer
