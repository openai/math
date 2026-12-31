module

public import OAI.NumberTheory.Langlands.AG.MorphismsFpqc
public import OAI.NumberTheory.Langlands.AG.QIdeal.Zeros
public import OAI.NumberTheory.Langlands.AG.Affine
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.QIdealDescent

/-!
# Closed immersions and quasi-coherent ideals

Equivalence for arbitrary Spaces and fpqc locality.
-/

public section

namespace OAI.NumberTheory.Langlands.AG

open Langlands

open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {X Y Z W : Space k}
variable {A B C : CommAlgCat.{0} k}

/-- An ideal defining a (closed immersion) morphism. -/
structure QIdeal.Defines (I : QIdeal Y) (f : X ⟶ Y) : Prop where
  mono : Mono f
  mem {A : CommAlgCat.{0} k} (y : Y A) : (∃ x, f.app x = y) ↔ I.val y = ⊥

/-- Every ideal in an affine point's ring can be realized as kernel. -/
lemma exists_quotient (J : Ideal A) :
    ∃ (B : CommAlgCat.{0} k) (φ : A ⟶ B),
      Function.Surjective φ ∧ RingHom.ker φ.hom = J := by
  exact ⟨CommAlgCat.of k (A ⧸ J), CommAlgCat.ofHom (Ideal.Quotient.mkₐ k J),
    Ideal.Quotient.mk_surjective, Ideal.mk_ker⟩

lemma ideal_map_bot_iff (J : Ideal A) (φ : A ⟶ B) :
    J.map φ.hom = ⊥ ↔ J ≤ RingHom.ker φ.hom :=
  le_bot_iff.symm.trans Ideal.map_le_iff_le_comap

lemma ker_le_iff_factor {φ : A ⟶ B} (hφ : Function.Surjective φ) (ψ : A ⟶ C) :
    RingHom.ker φ.hom ≤ RingHom.ker ψ.hom ↔ ∃ g, φ ≫ g = ψ := by
  constructor
  · intro h
    exact ⟨CommAlgCat.ofHom (φ.hom.liftOfSurjective hφ ψ.hom h),
      CommAlgCat.hom_ext (AlgHom.liftOfSurjective_comp ..)⟩
  · rintro ⟨g, rfl⟩ t ht
    exact show g.hom (φ.hom t) = 0 by rw [show φ.hom t = 0 from ht, map_zero]

namespace QIdeal

lemma zeros_le_iff {I J : QIdeal Y} :
    I.zeros ≤ J.zeros ↔ J ≤ I := by
  refine ⟨fun h A y => ?_, fun h => zeros_anti h⟩
  obtain ⟨B, φ, -, hφ⟩ := exists_quotient (I.val y)
  rw [← hφ, ← ideal_map_bot_iff, ← J.naturality]
  apply h (x := Y.map φ y)
  rw [mem_zeros, I.naturality, ideal_map_bot_iff, hφ]

variable {I : QIdeal Y} {f : X ⟶ Y}

lemma defines_zeros (I : QIdeal Y) : I.Defines I.zeros.ι :=
  ⟨inferInstance, fun y => ⟨by rintro ⟨x, rfl⟩; exact x.property, fun h => ⟨⟨y, h⟩, rfl⟩⟩⟩

lemma Defines.range (h : I.Defines f) : Subsp.range f = I.zeros :=
  Subsp.ext (fun _ y => h.mem y)

lemma Defines.unique (h : I.Defines f) {J} (h' : Defines J f) : I = J := by
  apply le_antisymm
  · rw [← zeros_le_iff, ← h.range, ← h'.range]
  · rw [← zeros_le_iff, ← h.range, ← h'.range]

lemma Defines.lift (h : I.Defines f) (g : Z ⟶ Y) :
    (∃ u, u ≫ f = g) ↔ I.pull g = ⊥ := by
  have := h.mono
  constructor
  · rintro ⟨u, rfl⟩
    exact QIdeal.ext fun z => (h.mem _).mp ⟨u.app z, rfl⟩
  · intro e
    exact exists_lift_of_mono f g fun z => (h.mem _).mpr
      (show (I.pull g).val z = ⊥ from congrArg (fun K => K.val z) e)

lemma Defines.pull (h : I.Defines f) {g : Z ⟶ Y} {a : W ⟶ X} {b : W ⟶ Z}
    (sq : IsPullback a b f g) :
    (I.pull g).Defines b := by
  have := h.mono
  refine ⟨sq.mono_snd_of_mono, fun z => Iff.trans ?_ (h.mem _)⟩
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨_, sq.w_app w⟩
  · rintro ⟨x, e⟩
    obtain ⟨w, -, hw⟩ := sq.exists_app x z e
    exact ⟨w, hw⟩

lemma Defines.exists_sq (h : I.Defines f) (y : Y A) (φ : A ⟶ B)
    (hs : Function.Surjective φ) (hk : RingHom.ker φ.hom = I.val y) :
    ∃ x : X B, IsPullback (ofPoint x) (Spec.map φ) f (ofPoint y) := by
  have := h.mono
  obtain ⟨x, hx⟩ := (h.mem (Y.map φ y)).mpr (by
    rw [I.naturality, ideal_map_bot_iff, hk])
  refine ⟨x, isPullback_of_app ?_ ?_ ?_⟩
  · rw [ofPoint_comp, hx]
    exact hom_ext fun _ ψ => (Y.map_comp ..).symm
  · intro C i j _ e
    change φ ≫ i = φ ≫ j at e
    refine CommAlgCat.hom_ext (AlgHom.ext fun b => ?_)
    obtain ⟨a, rfl⟩ := hs b
    exact congrArg (fun g => (g : A ⟶ C) a) e
  · intro C z i e
    change A ⟶ C at i
    change f.app z = Y.map i y at e
    have hm := (h.mem _).mp ⟨z, e⟩
    rw [I.naturality, ideal_map_bot_iff, ← hk, ker_le_iff_factor hs] at hm
    obtain ⟨g, rfl⟩ := hm
    exact ⟨g, app_injective f (show f.app (X.map g x) = _ by
      rw [f.naturality, hx, e, Y.map_comp]), rfl⟩

lemma Defines.closedImm (h : I.Defines f) : ClosedImm f := by
  apply AffineWith.of_sq
  intro A j
  obtain ⟨B, φ, hs, hk⟩ := exists_quotient (I.val (j.app (𝟙 A)))
  obtain ⟨x, hx⟩ := h.exists_sq _ φ hs hk
  rw [ofPoint_app_id] at hx
  exact ⟨_, _, _, hx, hs⟩

lemma closedImm_zeros (I : QIdeal Y) : ClosedImm I.zeros.ι := I.defines_zeros.closedImm

end QIdeal

namespace ClosedImm

variable {f : X ⟶ Y}

/-- The ideal at a point. -/
private def Good (f : X ⟶ Y) (y : Y A) (I : Ideal A) : Prop :=
  ∀ ⦃B⦄ (φ : A ⟶ B), (∃ x, f.app x = Y.map φ y) ↔ I.map φ.hom = ⊥

private lemma good_sq (y : Y A) {φ : A ⟶ B} (hφ : Function.Surjective φ)
    {i : Spec B ⟶ X} (sq : IsPullback i (Spec.map φ) f (ofPoint y)) :
    Good f y (RingHom.ker φ.hom) := by
  intro C ψ
  rw [ideal_map_bot_iff, ker_le_iff_factor hφ]
  constructor
  · rintro ⟨x, e⟩
    obtain ⟨g, -, hg⟩ := sq.exists_app x ψ e
    exact ⟨g, hg⟩
  · rintro ⟨g, rfl⟩
    exact ⟨_, sq.w_app g⟩

private lemma exists_good (y : Y A) (h : ClosedImm (pb.snd f (ofPoint y))) :
    ∃ I, Good f y I := by
  obtain ⟨B, φ, i, s⟩ := h.affine.exists_sq (𝟙 _)
  exact ⟨_, good_sq y ((closedImm_spec φ).mp (h.base s))
    (s.paste_horiz (pb.isPullback ..))⟩

private lemma Good.le {y : Y A} {I J : Ideal A} (hi : Good f y I) (hj : Good f y J) :
    I ≤ J := by
  obtain ⟨B, φ, -, hk⟩ := exists_quotient J
  rw [← hk, ← ideal_map_bot_iff, ← hi φ, hj φ, ideal_map_bot_iff, hk]

private lemma Good.mem {y : Y A} {I : Ideal A} (hi : Good f y I) :
    (∃ x, f.app x = y) ↔ I = ⊥ := by
  simpa using hi (𝟙 A)

private lemma exists_ideal_of_local (hr : RelFpqc f) (h : HoldsFpqc ClosedImm f) :
    ∃ I : QIdeal Y, I.Defines f := by
  have hm : Mono f := FpqcLocal.mk_local (P := Mono) hr fun _ y =>
    (h y).mono (fun _ t => t.mono)
  have hl : ∀ {A} (y : Y A), FLocal A fun φ => ∃ J, Good f (Y.map φ y) J :=
    fun y => (h y).mono fun _ => exists_good _
  obtain ⟨I, hI⟩ := QIdeal.exists_ideal (Good f)
    (by
      intro A B φ y I hy C ψ
      rw [← idealMap_comp, ← Y.map_comp]
      exact hy _)
    (fun hi hj => le_antisymm (hi.le hj) (hj.le hi)) hl
  refine ⟨I, hm, fun y => ⟨?_, ?_⟩⟩

  · rintro ⟨x, hx⟩
    rw [← I.defines_zeros.mem]
    apply I.closedImm_zeros.affine.representable.relFpqc.exists_lift
    refine (hl y).mono ?_
    rintro B φ ⟨J, hJ⟩
    rw [I.defines_zeros.mem, hI _ J hJ, ← hJ.mem]
    exact ⟨_, (f.naturality φ x).trans (congrArg _ hx)⟩
  · intro hy
    refine hr.exists_lift y ((hl y).mono ?_)
    rintro B φ ⟨J, hJ⟩
    rw [hJ.mem, ← hI _ J hJ, I.naturality, hy, Ideal.map_bot]

lemma exists_ideal (h : ClosedImm f) :
    ∃ I : QIdeal Y, I.Defines f :=
  exists_ideal_of_local h.affine.representable.relFpqc
    (fun _ _ => .of_forall (fun _ => h.pb_snd _))

noncomputable def ideal (h : ClosedImm f) : QIdeal Y :=
  h.exists_ideal.choose

lemma defines (h : ClosedImm f) : h.ideal.Defines f :=
  h.exists_ideal.choose_spec

lemma _root_.OAI.NumberTheory.Langlands.AG.QIdeal.Defines.val_ker {I : QIdeal Y} (h : I.Defines f)
    (y : Y A) {φ : A ⟶ B} {i : Spec B ⟶ X}
    (sq : IsPullback i (Spec.map φ) f (ofPoint y)) :
    I.val y = RingHom.ker φ.hom := by
  have a : Good f y (I.val y) := by
    intro C ψ
    rw [h.mem, I.naturality]
  have b := good_sq y ((closedImm_spec φ).mp (h.closedImm.base sq)) sq
  exact le_antisymm (a.le b) (b.le a)

instance : FpqcLocal (k := k) ClosedImm where
  mk_local hr h := by
    obtain ⟨I, hI⟩ := exists_ideal_of_local hr h
    exact hI.closedImm

instance : TargetLocal (k := k) ClosedImm :=
  FpqcLocal.targetLocal ClosedImm (fun _ _ _ h => h.affine.representable)

end ClosedImm

instance : TargetLocal (k := k) Separated where
  mk_local hz h := ⟨Diag.zariski ClosedImm hz (fun _ y =>
    (h y).mono fun _ hi => hi.diagonal)⟩

instance : FpqcLocal (k := k) Separated where
  mk_local hz h := ⟨Diag.fpqc ClosedImm hz (fun _ y =>
    (h y).mono fun _ hi => hi.diagonal)⟩

instance : TargetLocal (k := k) Proper where
  mk_local hz h :=
    ⟨TargetLocal.mk_local hz (fun _ y => (h y).mono fun _ hi => hi.finiteType),
      TargetLocal.mk_local hz (fun _ y => (h y).mono fun _ hi => hi.separated),
      TargetLocal.mk_local hz (fun _ y => (h y).mono fun _ hi => hi.universallyClosed)⟩

end OAI.NumberTheory.Langlands.AG
