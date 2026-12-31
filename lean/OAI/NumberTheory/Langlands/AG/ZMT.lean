module

public import OAI.NumberTheory.Langlands.AG.RingProperty
import Mathlib.RingTheory.ZariskisMainTheorem

/-!
# An isolated point in a fiber and local finite models

Wraps Mathlib's Zariski main theorem. If an algebra `B/A` of finite type
has such a point, choose a finite subalgebra in it which recovers it locally
(invert a single element of the subalgebra).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG


open Space Function

variable {k : Type} [CommRing k]
variable {X Y Z : Space k}
variable {A B C : CommAlgCat.{0} k}

/-- Singleton open in the fiber. -/
def ThinAt (f : X ⟶ Y) (x : X.Pt) : Prop :=
  ∃ s, IsOpen s ∧ x ∈ s ∧ ∀ a ∈ s, ptMap f a = ptMap f x → a = x

lemma ThinAt.comp {f : X ⟶ Y} {g : Y ⟶ Z} {x : X.Pt}
    (hf : ThinAt f x) (hg : ThinAt g (ptMap f x)) : ThinAt (f ≫ g) x := by
  obtain ⟨s, hs, hx, a⟩ := hf
  obtain ⟨t, ht, ht', b⟩ := hg
  refine ⟨_, hs.inter (ht.preimage (continuous_ptMap f)), ⟨hx, ht'⟩,
    fun y hy e => a y hy.1 (b _ hy.2 ?_)⟩
  simpa using e

lemma ThinAt.of_comp {f : X ⟶ Y} {g : Y ⟶ Z} {x : X.Pt}
    (h : ThinAt (f ≫ g) x) : ThinAt f x := by
  obtain ⟨s, hs, hx, a⟩ := h
  exact ⟨s, hs, hx, fun y hy e => a y hy (by simp [e])⟩

lemma ThinAt.image {f : X ⟶ Y} {g : Y ⟶ Z} {x : X.Pt}
    (h : ThinAt (f ≫ g) x) (hf : IsOpenMap (ptMap f)) : ThinAt g (ptMap f x) := by
  obtain ⟨s, hs, hx, a⟩ := h
  refine ⟨_, hf _ hs, ⟨_, hx, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩ e
  rw [a y hy (by simpa using e)]

/-- Data to exhibit an isomorphism after inverting `r`. -/
structure Clears (i : C ⟶ B) (r : C) : Prop where
  inj : Injective i.hom
  clears (b : B) : ∃ (c : C) (n : ℕ), i.hom c = i.hom r ^ n * b

lemma ThinAt.zmt {f : A ⟶ B} {x : (Spec B).Pt}
    (h : ThinAt (Spec.map f) x) (hf : f.hom.toRingHom.FiniteType) :
    ∃ (C : CommAlgCat.{0} k) (g : A ⟶ C) (i : C ⟶ B) (r : C),
      g ≫ i = f ∧ g.hom.toRingHom.Finite ∧ Clears i r ∧
      i.hom r ∉ (ptSpec B x).asIdeal := by
  let := f.hom.toRingHom.toAlgebra
  have : IsScalarTower k A B := .of_algebraMap_eq (fun x => (f.hom.commutes x).symm)
  have : Algebra.FiniteType A B := hf
  obtain ⟨s, hs, hx, hh⟩ := h
  have : Algebra.QuasiFiniteAt A (ptSpec B x).asIdeal := by
    apply Algebra.QuasiFiniteAt.of_isOpen_singleton_fiber
    refine ⟨_, (ptSpec B).isOpenMap _ hs, Set.ext ?_⟩
    rintro ⟨p, hp⟩
    constructor
    · rintro ⟨y, hy, rfl⟩
      have := hh y hy ((ptSpec A).injective (by rw [ptSpec_ptMap, ptSpec_ptMap]; exact hp))
      exact Subtype.ext (congrArg (ptSpec B) this)
    · rintro (e : _ = _)
      rw [e]
      exact ⟨x, hx, rfl⟩
  obtain ⟨C, hc, r, nr, -, h⟩ :=
    Algebra.QuasiFiniteAt.exists_fg_and_exists_notMem_and_awayMap_bijective (R := A)
      (ptSpec B x).asIdeal
  have : Module.Finite A C := ⟨(Submodule.fg_top _).mpr hc⟩
  exact ⟨.of k C, CommAlgCat.ofHom (IsScalarTower.toAlgHom k A C),
    CommAlgCat.ofHom (C.val.restrictScalars k), r, rfl,
    RingHom.finite_algebraMap.mpr inferInstance,
    ⟨Subtype.val_injective, Localization.awayMap_surjective_iff.mp h⟩, nr⟩

lemma Clears.iso {i : C ⟶ B} {r : C} (h : Clears i r) : IsIso (awayMap i r) := by
  have b : Bijective (Localization.awayMap i.hom.toRingHom r) := by
    rw [Bijective, Localization.awayMap_injective_iff, Localization.awayMap_surjective_iff]
    exact ⟨fun a e => ⟨0, by rw [h.inj (e.trans (map_zero _).symm), mul_zero]⟩, h.clears⟩
  exact (CommAlgCat.isoMk
    (AlgEquiv.ofBijective (awayMap i r).hom b)).isIso_hom

lemma Clears.openImm {i : C ⟶ B} {r : C} (h : Clears i r) :
    OpenImm (Spec.map (toAway (i.hom r)) ≫ Spec.map i) := by
  have := h.iso
  rw [← Spec.map_comp]
  change OpenImm (Spec.map (i ≫ toAway (i r)))
  rw [← toAway_awayMap, Spec.map_comp]
  have : IsIso (Spec.map (awayMap i r)) :=
    ⟨Spec.map (inv _), by rw [← Spec.map_comp, IsIso.inv_hom_id, Spec.map_id],
      by rw [← Spec.map_comp, IsIso.hom_inv_id, Spec.map_id]⟩
  exact (OpenImm.of_isIso _).comp (openImm_toAway _)

lemma in_awayRange {x : (Spec B).Pt} {s : B} (h : s ∉ (ptSpec B x).asIdeal) :
    x ∈ Set.range (ptMap (Spec.map (toAway s))) := by
  obtain ⟨q, hq⟩ := exists_primeMap_toAway h
  obtain ⟨y, rfl⟩ := (ptSpec _).surjective q
  exact ⟨y, (ptSpec _).injective (by rw [ptSpec_ptMap]; exact hq)⟩

end OAI.NumberTheory.Langlands.AG
