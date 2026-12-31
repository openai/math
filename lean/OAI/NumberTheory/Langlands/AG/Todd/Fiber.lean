module

public import OAI.NumberTheory.Langlands.AG.Todd.Aug
public import OAI.NumberTheory.Langlands.AG.FrobeniusAbsolute
public import OAI.NumberTheory.Langlands.SpacePullback
public import OAI.NumberTheory.Langlands.AG.QC.Unit
public import OAI.NumberTheory.Langlands.AG.MorphismsBasic
import OAI.NumberTheory.Langlands.AG.PushMapAt
import OAI.NumberTheory.Langlands.AG.QC.IsIsoOf

/-!
In an affine Frobenius fiber algebra, augmentation elements are p-nil, and the conormal to
the augmentation computes cotangent.
-/

open OAI.NumberTheory.Langlands

public section
open _root_.CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.Todd

open Space Sq

variable {k : Type} [CommRing k]
  {X : Space k} {A : CommAlgCat.{0} k} (p : ℕ) [Fact p.Prime] [ZeroCast k p]

lemma Sq.square {M : Type} [AddCommGroup M] [Module A M] {v : Sq A M}
    (h : π _ _ v = 0) : v ^ 2 = 0 := by
  rw [π_apply] at h
  apply Sq.ext <;> simp [pow_two, h]

lemma sq_close {M : Type} [AddCommGroup M] [Module A M] (y : X (Sq A M)) :
    (X.relFrob p).app (X.map (ι _ _) (X.map (π _ _) y)) = (X.relFrob p).app y := by
  have : π A M ≫ ι _ _ ≫ relFrobAlg p (Sq A M) = relFrobAlg p (Sq A M) := by
    apply ConcreteCategory.hom_ext
    intro v
    change relFrobAlg _ _ (ι _ _ (π _ _ v)) = _
    rw [← sub_eq_zero, ← map_sub]
    exact pow_eq_zero_of_le (Fact.out (p := p.Prime)).two_le
      (Sq.square (by rw [map_sub, sub_eq_zero]; rfl))
  rw [relFrob_app, ← X.map_comp, ← X.map_comp, this]
  rfl

variable {p} {x : X A} {D : Aug A} {v : Spec D.B ⟶ X}
  (pb : IsPullback (Spec.map D.i) v (ofPoint ((X.relFrob p).app x)) (X.relFrob p))
  (hv : v.app D.e = x)

private lemma comp {A B C : CommAlgCat.{0} k} (f : Spec A ⟶ X) (φ : A ⟶ B) (ψ : B ⟶ C) :
    f.app (φ ≫ ψ) = X.map ψ (f.app φ) := f.naturality _ _

include pb hv

/-- In the relative Frobenius fiber, two maps out of the affine fiber algebra
D.B are equal if they agree both on A and as X-points. Compare the Frobenius algebra map
with the composite through the augmentation. They agree on the former trivially; on the
latter since v and x have the same Frobenius. -/
lemma fiber_nil (b : D.B) (hb : b ∈ D.I) : b ^ p = 0 := by
  let F := relFrobAlg p D.B
  have : D.e ≫ D.i ≫ F = F := by
    apply pb.app_ext
    · rw [Spec.map_app, ← Category.assoc, D.ret]; rfl
    · rw [comp, hv, X.map_comp]
      have h := pb.w_app (𝟙 D.B)
      rw [Spec.map_app, Category.comp_id, ofPoint_app, ← (X.relFrob p).naturality] at h
      calc
        _ = X.map F (v.app (𝟙 D.B)) := h
        _ = _ := by rw [← comp, Category.id_comp]
  change F b = 0
  rw [← this]
  change (D.i ≫ F) (D.e b) = 0
  rw [(D.mem _).mp hb, map_zero]

/-- Derivations at x always land in the Frobenius fiber (`sq_close`). Hence
one can compute them using just that fiber algebra, i.e. conormal. -/
lemma fiber_cotangent : IsCotangent x D.Omega := by
  refine ⟨v.app D.jet, ?_, ?_⟩
  · rw [← comp, D.jet_π, hv]
  intro C φ N _ _ y hy
  obtain ⟨ρ, hρ, hρy⟩ := pb.exists_app (φ ≫ ι _ _) y (by
    rw [ofPoint_app, ← (X.relFrob p).naturality, X.map_comp, ← hy]
    exact sq_close p y)
  erw [Spec.map_app] at hρ
  have hr : ρ ≫ π _ _ = D.e ≫ φ := by
    apply pb.app_ext
    · erw [Spec.map_app, Spec.map_app, ← Category.assoc, ← Category.assoc D.i,
        D.ret, hρ]
      rfl
    · erw [comp, hρy, hy, comp, hv]
  obtain ⟨g, hg, un⟩ := D.lift φ ρ hρ hr
  refine ⟨g, ?_, ?_⟩
  · dsimp only
    rw [← comp, hg, hρy]
  · intro l hl
    apply un
    apply pb.app_ext
    · erw [Spec.map_app, Spec.map_app, hρ, ← Category.assoc, D.i_jet, Sq.map_ι]
    · rw [comp, hρy]
      exact hl

end OAI.NumberTheory.Langlands.AG.Todd
end

/-! The Frobenius fiber as a module. -/

public section
open _root_.CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.Todd

open Space

variable {k : Type} [CommRing k] {X Y : Space k} {A : CommAlgCat.{0} k}

/-- Twisting preserves affineness. -/
private lemma twist (e : k ≃+* k) (h : IsAffine X) : IsAffine (X.baseChange e.toRingHom) := by
  obtain ⟨A, ⟨i⟩⟩ := h
  have : Nonempty (Spec (restrictAlg e.symm.toRingHom A) ≅ (Spec A).baseChange e.toRingHom) := by
    exact ⟨{
      hom := {
        app := fun {_} φ ↦ ConcreteCategory.ofHom (C := CommAlgCat k) {
          toRingHom := φ.hom.toRingHom
          commutes' r := (congrArg (fun t ↦ φ.hom (algebraMap k A t))
            (e.symm_apply_apply r).symm).trans (φ.hom.commutes (e r)) }
        naturality := fun _ _ ↦ rfl }
      inv := {
        app := fun {B} φ ↦ ConcreteCategory.ofHom (C := CommAlgCat k) {
          toRingHom := φ.hom.toRingHom
          commutes' r := (φ.hom.commutes (e.symm r)).trans
            (congrArg (algebraMap k B) (e.apply_symm_apply r)) }
        naturality := fun _ _ ↦ rfl }
      hom_inv_id := rfl
      inv_hom_id := rfl }⟩
  exact ⟨_, ⟨this.some ≪≫ (baseChangeFunctor e.toRingHom).mapIso i⟩⟩

private lemma reflect (e : k ≃+* k) (f : X ⟶ Y) (h : Affine (f.baseChange e.toRingHom)) : Affine f := by
  intro A T i g j sq
  have sq' : IsPullback (i.baseChange e.toRingHom) (g.baseChange e.toRingHom)
      (f.baseChange e.toRingHom) (j.baseChange e.toRingHom) :=
    isPullback_of_app (hom_ext fun _ x ↦ sq.w_app x) (fun _ _ _ ↦ sq.app_ext)
      (fun _ ↦ sq.exists_app)
  have := twist e.symm ((h.base sq').isAffine (twist e (IsAffine.spec A)))
  have he : e.symm.toRingHom.comp e.toRingHom = .id k := RingHom.ext e.symm_apply_apply
  change IsAffine (T.baseChange (e.symm.toRingHom.comp e.toRingHom)) at this
  rw [he] at this
  exact this

variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

private lemma rel (hf : Affine (X.rootProjHom p)) : Affine (X.relFrob p) :=
  reflect (pfrobEquiv k p).symm _ ((relFrob_baseChange p (fun _ ↦ Affine)).mpr hf)

open QC

/-- After coefficient twist, the absolute push is relative push.
Despite the absolute push being defined using an inverse twist, this follows formally
via adjunction from the definition of absolute pull. -/
private lemma cancellation [HasPush (X.rootProjHom p)] [HasPush (X.relFrob p)]
    (M : QC X) : Nonempty (((QC.baseChange (pfrob k p)).obj ((frobPush p X).obj M))
      ≅ (push (X.relFrob p)).obj M) := by
  let E := (QC.baseChange (X := X) (pfrobEquiv k p).toRingHom).asEquivalence
  let i := (frobPullPushAdj p X).rightAdjointUniq (E.toAdjunction.comp (pullPushAdj (X.relFrob p)))
  exact ⟨E.functor.mapIso (i.app M) ≪≫ E.counitIso.app _⟩

lemma fiber (hf : Affine (X.rootProjHom p)) (x : X A) :
    ∃ D : Aug A,
      Nonempty (((frobPull p X).obj ((frobPush p X).obj (unit X))).obj x ≃ₗ[A] D.B) ∧
      (∀ b ∈ D.I, b ^ p = 0) ∧ IsCotangent x D.Omega := by
  have hr := rel p hf
  have := hf.hasPush
  have := hr.hasPush
  let y := (X.relFrob p).app x
  obtain ⟨B, i, v, sq⟩ := hr.exists_sq (ofPoint y)
  obtain ⟨e, he, ret⟩ := sq.exists_app x (𝟙 A) (ofPoint_id y).symm
  let D : Aug A := ⟨B, i, e, ret⟩
  refine ⟨D, ⟨?_⟩, fiber_nil sq.flip he, fiber_cotangent sq.flip he⟩
  let φ := pushMapAt sq (unit X)
  letI := i.hom.toRingHom.toAlgebra
  let ψ : _ →ₗ[A] D.B := ⟨φ.toAddHom, φ.map_smul'⟩
  exact (appEquiv (cancellation p (unit X)).some y).trans
    (LinearEquiv.ofBijective ψ (bijective_pushMapAt sq hr (unit X)))

end OAI.NumberTheory.Langlands.AG.Todd
