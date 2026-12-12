import OAI.Geometry.Skein.DiskReading

/-!
A degree-preserving map on labels that commutes with ball operations transports fillings and their
evaluations.
-/

/-! ## Comparing ordinary signed evaluations on possibly differently presented graded labels -/

namespace OAI.Geometry.Skein

open scoped ContDiff _root_.Manifold _root_.Topology BigOperators
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

namespace BallOperations
variable {H K J : BallOperations}

structure Hom (H K : BallOperations) where
  map (L : FramedLink) (j : Bidegree) : H.Label L j →ₗ[ℂ] K.Label L j
  shift_eq {m} {l : Fin m → FramedLink} {L} (D : BallDiagram l L) : H.qShift D = K.qShift D
  map_reparam {L A} (f : LinkEquiv L A) (j : Bidegree) (x : H.Label L j) : map A j (H.reparam f j x) = K.reparam f j (map L j x)
  map_enclose {m} {l : Fin m → FramedLink} {L} (D : BallDiagram l L) (j : Fin m → Bidegree) (x : H.Labels l j) :
    HEq (map L _ (H.enclose D j x)) (K.enclose D j (fun i => map (l i) (j i) (x i)))

open Filling
namespace Hom
variable (f : Hom H K)

variable {n : ℕ} {l : Fin n → FramedLink} {j : Fin n → Bidegree}

abbrev mapLabels (x : H.Labels l j) : K.Labels l j := fun i => f.map (l i) (j i) (x i)

end Hom
end BallOperations

end

end OAI.Geometry.Skein

namespace OAI.Geometry.Skein.BallOperations.Hom

open scoped ContDiff _root_.Manifold _root_.Topology BigOperators DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open DiskReading

variable {H K : BallOperations} (f : Hom H K)

def mapSlot (t : Slot H) : Slot K := ⟨t.port, t.link, t.deg, f.map _ _ t.label⟩

def mapIndexedFilling {L} (s : IndexedFilling H L) : IndexedFilling K L :=
  ⟨s.n, s.link, s.deg, s.ball, f.mapLabels s.labels⟩

def mapFilling {L} (a : DiskReading.Filling H L) := (f.mapIndexedFilling a.toIndexed).list

@[simp] theorem mapFilling_list {L} (s : IndexedFilling H L) :
    f.mapFilling s.list = (f.mapIndexedFilling s).list := by
  rw [mapFilling, Filling.list_toIndexed]

@[simp] theorem slots_mapFilling {L} (a : DiskReading.Filling H L) :
    (f.mapFilling a).holes = a.holes.map f.mapSlot := by
  conv_rhs => rw [←a.toIndexed_list]
  rw [IndexedFilling.list, List.map_ofFn]
  rfl

@[simp] theorem surface_mapFilling {L} (a : DiskReading.Filling H L) :
    (f.mapFilling a).sheet = a.sheet := rfl

theorem mapSlot_same {x y : Slot H} (e : x.Same y) : (f.mapSlot x).Same (f.mapSlot y) := by
  refine ⟨?_, e.2⟩
  exact congrArg f.mapSlot e.1

theorem mapSlot_reparam {x y : Slot H} (e : x.Reparam y) : (f.mapSlot x).Reparam (f.mapSlot y) := by
  obtain ⟨w⟩ := e
  refine ⟨w.f, w.reparam, (congrArg f.mapSlot w.label).trans ?_⟩
  exact congrArg (Slot.mk y.port y.link x.deg) (f.map_reparam ..)

theorem map_same {l r} (e : List.Forall₂ (@Slot.Same H) l r) :
    List.Forall₂ (@Slot.Same K) (l.map f.mapSlot) (r.map f.mapSlot) :=
  List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr (e.imp fun _ _ => f.mapSlot_same))

theorem map_reparam_list {l r} (e : List.Forall₂ (@Slot.Reparam H) l r) :
    List.Forall₂ (@Slot.Reparam K) (l.map f.mapSlot) (r.map f.mapSlot) :=
  List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
      (e.imp fun _ _ => f.mapSlot_reparam))

@[simp] theorem interiors_map (l) : slotInteriors (l.map f.mapSlot) = slotInteriors l := by
  ext
  simp only [slotInteriors, List.mem_map, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨_, ⟨y, t, rfl⟩, u⟩
    exact ⟨y, t, u⟩
  rintro ⟨y, t, u⟩
  exact ⟨f.mapSlot y, ⟨y, t, rfl⟩, u⟩

theorem map_reparam_filling {L} {s t : DiskReading.Filling H L} (e : s.Reparam t) :
    (f.mapFilling s).Reparam (f.mapFilling t) := by
  unfold Filling.Reparam
  rw [slots_mapFilling, slots_mapFilling, surface_mapFilling, surface_mapFilling, interiors_map]
  exact ⟨f.map_reparam_list e.1, e.2⟩

private theorem slot_eq_of_heq (H : BallOperations) (p : EmbeddedBall ℬ) {L i j}
    {x : H.Label L i} {y : H.Label L j} (e : i = j) (k : HEq x y) : Slot.mk p L i x =
      Slot.mk p L j y := by
  cases e; rw [eq_of_heq k]

lemma mapIndexedFilling_degree {L} (d : IndexedFilling H L) :
    (f.mapIndexedFilling d).degree = d.degree :=
  congrArg (outputDegree d.deg) (f.shift_eq d.ball).symm

lemma mapSlot_parent {L} (u : IndexedFilling H L) (t) :
    (f.mapIndexedFilling u).parent t = f.mapSlot (u.parent t) :=
  slot_eq_of_heq K t (f.mapIndexedFilling_degree u) (f.map_enclose u.ball u.deg u.labels).symm

lemma mapSlot_children {L} (u : IndexedFilling H L) (t) :
    (f.mapIndexedFilling u).children t = (u.children t).map f.mapSlot := by
  rw [IndexedFilling.children, IndexedFilling.children, List.map_ofFn]; rfl

def map_substitution {L} {s t : DiskReading.Filling H L} (e : s.Substitution t) :
    (f.mapFilling s).Substitution (f.mapFilling t) where
  L := e.L
  u := f.mapIndexedFilling e.u
  t := e.t
  l := e.l.map f.mapSlot
  r := e.r.map f.mapSlot
  first := by rw [slots_mapFilling,e.first,List.map_append,List.map_cons,mapSlot_parent]
  second := by rw [mapSlot_children,slots_mapFilling,←List.map_append,←List.map_append]; exact f.map_same e.second
  within := e.within
  unchange := e.unchange

def map_isotopy {L} {s t : DiskReading.Filling H L} (e : s.Isotopy t) :
    (f.mapFilling s).Isotopy (f.mapFilling t) where
  e := e.e
  positive := e.positive
  move := e.move
  fixed_off_disk := e.fixed_off_disk
  slots := by
    rw [slots_mapFilling, slots_mapFilling, List.map_map]
    have k := f.map_same e.slots
    rwa [List.map_map] at k
  transportsSheet := e.transportsSheet

theorem map_permutation {L} {s t : DiskReading.Filling H L} {c}
    (e : SeparatingCut.SignedPerm Slot.h s.holes t.holes c) :
    SeparatingCut.SignedPerm Slot.h (f.mapFilling s).holes (f.mapFilling t).holes c := by
  rw [slots_mapFilling, slots_mapFilling]; exact SeparatingCut.SignedPerm.map _ _ e

def mapFiber (L : FramedLink) : Fiber H L →ₗ[ℂ] Fiber K L :=
  DirectSum.toModule ℂ Bidegree _ (fun i => (includeLabel _ _ i).comp (f.map L i))

@[simp] theorem mapFiber_include (L i x) :
    f.mapFiber L (includeLabel H L i x) = includeLabel K L i (f.map L i x) :=
  DirectSum.toModule_lof ..

theorem map_evaluation {L} (t : DiskReading.Filling H L) :
    f.mapFiber L t.evaluation = (f.mapFilling t).evaluation := by
  suffices ∀ d :
      IndexedFilling H L, f.mapFiber L d.list.evaluation = (f.mapFilling d.list).evaluation by
    simpa only [t.toIndexed_list] using this t.toIndexed
  intro d
  erw [mapFilling_list, Filling.evaluation_list, Filling.evaluation_list, mapFiber_include]
  have aux {i j} {x : K.Label L i} {y : K.Label L j} (e : j = i) (k : HEq x y) :
      includeLabel K L i x = includeLabel K L j y := by subst j; rw [eq_of_heq k]
  exact aux (f.mapIndexedFilling_degree d) (f.map_enclose d.ball d.deg d.labels)

variable (g : Hom K H)

lemma mapFiber_leftInverse {L} (e : ∀ i x, g.map L i (f.map L i x) = x) :
    (g.mapFiber L).comp (f.mapFiber L) = LinearMap.id := by
  apply DirectSum.linearMap_ext
  intro i
  apply LinearMap.ext
  intro x
  change g.mapFiber L (f.mapFiber L (includeLabel H L i x)) = includeLabel H L i x
  rw [mapFiber_include, mapFiber_include, e]

theorem pullEvaluationLaws (S : EvaluationLaws K) (i : ∀ L, Injective (f.mapFiber L)) :
    EvaluationLaws H where
  exchange v u := i _ (by rw [map_smul, map_evaluation, map_evaluation]; exact S.exchange (f.map_permutation v) u)
  reparam v := i _ (by rw [map_evaluation, map_evaluation]; exact S.reparam (f.map_reparam_filling v))
  substitute v := i _ (by rw [map_evaluation, map_evaluation]; exact S.substitute (f.map_substitution v))
  isotopy v := i _ (by rw [map_evaluation, map_evaluation]; exact S.isotopy (f.map_isotopy v))
  id u a j x l v b := i _ (by
    rw [map_evaluation, mapFiber_include]
    exact S.id u (f.mapFilling a) j _ l (by rw [slots_mapFilling,v]; rfl) b)

end

end OAI.Geometry.Skein.BallOperations.Hom
