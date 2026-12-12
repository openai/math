import OAI.Geometry.Manifold.Gluing.CylinderContraction
import OAI.Geometry.Skein.FramedFamily.LocalDiffeomorphisms

/-!
A smoothly parametrized family of diffeomorphisms with common compact support extends by the
identity across an open embedding.
-/

/-! ## Families of diffeomorphisms -/

namespace OAI.Geometry.Manifold.Collars

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

open Gluing
open Set Function Filter _root_.Topology
open Skein.FramedFamily
open Sum (inl inr)

variable {m n : ℕ} {A : OpenManifold m} {B C : OpenManifold n}

structure DiffeoFamily (A : OpenManifold m) (B : OpenManifold n) where
  map : A.X → B.X → B.X
  bij : ∀ a, Bijective (map a)
  localDiffeo (x) : LocalDiffeoAt (A.prod B) (A.prod B) (over (uncurry map)) x

namespace DiffeoFamily
variable (w : DiffeoFamily A B)

lemma fiber_localDiffeo (a x) : LocalDiffeoAt B B (w.map a) x :=
  localDiffeoAt_slice (w.localDiffeo (a, x))

def iso (a) := IsLocalDiffeomorph.diffeomorphOfBijective
  (LocalDiffeoAt.global (w.fiber_localDiffeo a)) (w.bij a)

def back : DiffeoFamily A B where
  map a := (w.iso a).symm
  bij a := (w.iso a).symm.toEquiv.bijective
  localDiffeo := by
    rintro ⟨a, x⟩
    obtain ⟨x, rfl⟩ := (w.iso a).surjective x
    exact (w.localDiffeo (a, x)).of_left
      (Eventually.of_forall (fun ⟨p, z⟩ => Prod.ext rfl ((w.iso p).symm_apply_apply z)))

lemma smooth : (A.prod B).atlas.SmoothMap B.atlas (uncurry w.map) :=
  fun x => (w.localDiffeo x).smoothAt.snd.atPoint

lemma left (a x) : w.back.map a (w.map a x) = x := (w.iso a).symm_apply_apply x

lemma right (a x) : w.map a (w.back.map a x) = x := (w.iso a).apply_symm_apply x

def cutoff (w : DiffeoFamily R B) (done : ∀ x, w.map (1 : ℝ) x = x) :
    IsotopyExtension.IsotopyToId B where
  family := w.iso
  end_id := done
  smooth := w.smooth
  smooth_symm := w.back.smooth

variable (f : B.X → C.X)

def extendById (a) :=
  _root_.Function.extend f (f ∘ w.map a) id

lemma extendById_at (i : Injective f) (a x) :
    w.extendById f a (f x) = f (w.map a x) :=
  i.extend_apply _ _ _

lemma extendById_off (a) {x} (hx : x ∉ range f) :
    w.extendById f a x = x :=
  extend_apply' _ _ _ hx

lemma extendById_bij (i : Injective f) (a) : Bijective (w.extendById f a) := by
  constructor
  · refine LeftInverse.injective (g := w.back.extendById f a) fun x => ?_
    by_cases h : x ∈ range f
    · obtain ⟨x, rfl⟩ := h
      rw [extendById_at _ _ i, extendById_at _ _ i, left]
    · rw [extendById_off _ _ _ h, extendById_off _ _ _ h]
  · intro x
    by_cases h : x ∈ range f
    · obtain ⟨x, rfl⟩ := h
      exact ⟨f (w.back.map a x), by rw [extendById_at _ _ i, right]⟩
    · exact ⟨x, w.extendById_off _ _ h⟩

def CompactSupport : Prop :=
  ∃ K : Set B.X, IsCompact K ∧ ∀ a x, x ∉ K → w.map a x = x

variable [T2Space C.X] (l : B.atlas.LocalDiffeo C.atlas f)
  (i : Injective f) (small : w.CompactSupport)

def extend (l : B.atlas.LocalDiffeo C.atlas f)
    (i : Injective f) (small : w.CompactSupport) : DiffeoFamily A C where
  map := w.extendById f
  bij := w.extendById_bij f i
  localDiffeo := by
    let j := Prod.map (id (α := A.X)) f
    have p := SmoothStructure.LocalDiffeo.prod A.atlas.id_local l
    rintro ⟨a, x⟩
    by_cases h : x ∈ range f
    · obtain ⟨x, rfl⟩ := h
      apply SmoothStructure.LocalDiffeoAt.cancel_right (p (a, x))
      change (A.prod B).atlas.LocalDiffeoAt (A.prod C).atlas (_ ∘ j) _
      rw [show over (uncurry (w.extendById f)) ∘ j =
          j ∘ over (uncurry w.map) from funext fun ⟨a, x⟩ =>
        Prod.ext rfl (w.extendById_at f i a x)]
      exact LocalDiffeoAt.comp (A := A.prod B) (B := A.prod B) (C := A.prod C)
        (f := over (uncurry w.map)) (g := j) (x := (a, x)) (p _) (w.localDiffeo _)
    obtain ⟨K, k, o⟩ := small
    apply localDiffeoAt_id.congr
    filter_upwards [continuous_snd.continuousAt.eventually
      ((k.image (SmoothStructure.LocalDiffeo.isOpenEmbedding l i).continuous).isClosed.isOpen_compl.mem_nhds
        (show x ∉ f '' K from fun ⟨y, _, e⟩ => h ⟨y, e⟩))]
      with ⟨a', x'⟩ g
    refine Prod.ext rfl (show x' = w.extendById f a' x' from ?_)
    by_cases e : x' ∈ range f
    · obtain ⟨y, rfl⟩ := e
      rw [extendById_at _ _ i, o a' y (fun hy => g ⟨y, hy, rfl⟩)]
    · exact (w.extendById_off f _ e).symm

lemma extend_at (a x) :
    (w.extend f l i small).map a (f x) = f (w.map a x) := w.extendById_at f i a x

lemma extend_off (a) {x} (h : x ∉ range f) :
    (w.extend f l i small).map a x = x := w.extendById_off f _ h

lemma extend_done (a) (h : ∀ x, w.map a x = x) (x) :
    (w.extend f l i small).map a x = x := by
  by_cases hx : x ∈ range f
  · obtain ⟨x, rfl⟩ := hx
    rw [extend_at, h]
  · exact w.extend_off f l i small a hx

end DiffeoFamily

end

end OAI.Geometry.Manifold.Collars
