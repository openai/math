module

public import OAI.NumberTheory.Langlands.Fpqc
import OAI.NumberTheory.Langlands.IsBCExact
import OAI.NumberTheory.Langlands.IsBC.Res

/-! # Descent of ideals for a flat cover -/

public section

open CategoryTheory Limits

namespace OAI.NumberTheory.Langlands.AG

open Algebra.Langlands Langlands

variable {k : Type} [CommRing k] {A B C D : CommAlgCat.{0} k}

lemma FlatCover.mem_ideal (d : FlatCover A) {I : Ideal A} {x : A}
    (h : ∀ i, d.f i x ∈ I.map (d.f i).hom) : x ∈ I := by
  apply mem_of_near
  intro p
  obtain ⟨i,q,rfl⟩ := d.cover p
  exact (IsBC.ringHom (d.f i).hom.toRingHom).nearMem (d.flat i) q (h i)

lemma FlatCover.le_ideal (d : FlatCover A) {I J : Ideal A}
    (h : ∀ i, I.map (d.f i).hom ≤ J.map (d.f i).hom) : I ≤ J :=
  fun _ hx => d.mem_ideal (fun i => h i (Ideal.mem_map_of_mem _ hx))

lemma FlatCover.eq_ideal (d : FlatCover A) {I J : Ideal A}
    (h : ∀ i, I.map (d.f i).hom = J.map (d.f i).hom) : I = J :=
  (d.le_ideal (fun i => (h i).le)).antisymm (d.le_ideal (fun i => (h i).ge))

private noncomputable def cut (f : A ⟶ B) (I : Ideal B) :
    A →ₗ[A] Res f.hom.toRingHom (B ⧸ I) :=
  Res.lift (I.mkQ.comp f.hom.toRingHom.toSemilinearMap)

private lemma cut_zero (f : A ⟶ B) (I : Ideal B) (x) : cut f I x = 0 ↔ f x ∈ I :=
  Submodule.Quotient.mk_eq_zero I

private lemma cut_pushout {f : A ⟶ B} {g : A ⟶ C} {a : B ⟶ D} {b : C ⟶ D}
    (sq : IsPushout f g a b) (I : Ideal B) :
    ∃ h : Res f.hom.toRingHom (B ⧸ I) →ₛₗ[g.hom.toRingHom]
      Res b.hom.toRingHom (D ⧸ I.map a.hom),
      IsBC h ∧ ∀ x, h (cut f I x) = cut b (I.map a.hom) (g x) := by
  have bc := (IsBC.ringHom a.hom.toRingHom).mapQ I
  refine ⟨_, bc.res sq.cr, fun x => ?_⟩
  apply Res.ext
  exact congrArg (I.map a.hom).mkQ (congrArg (fun φ : A ⟶ D => φ x) sq.w)

private lemma map_ker {M N : Type} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module B N]
    (g : A ⟶ B) (hg : g.hom.toRingHom.Flat) (f : A →ₗ[A] M) (f' : B →ₗ[B] N)
    (h : M →ₛₗ[g.hom.toRingHom] N) (bc : IsBC h)
    (hw : ∀ x, h (f x) = f' (g x)) :
    f'.ker ≤ Ideal.map g.hom f.ker := by
  let u : f.ker →ₛₗ[g.hom.toRingHom] f'.ker :=
    g.hom.toRingHom.toSemilinearMap.restrict fun x (hx : f x = 0) =>
      show f' (g x) = 0 by rw [← hw, hx, map_zero]
  have bu : IsBC u := (IsBC.ringHom _).of_left_exact bc hg
    f.exact_subtype_ker_map f.ker.subtype_injective
    f'.exact_subtype_ker_map f'.ker.subtype_injective
    (fun _ => rfl) hw
  suffices ∀ y : f'.ker, y.val ∈ Ideal.map g.hom f.ker from fun y hy => this ⟨y,hy⟩
  intro y
  induction y using bu.inductionOn with
  | mem x => exact Ideal.mem_map_of_mem _ x.property
  | add _ _ h₁ h₂ => exact add_mem h₁ h₂
  | smul _ _ h => exact Submodule.smul_mem _ _ h

lemma FlatCover.exists_ideal (d : FlatCover A) (I : ∀ i, Ideal (d.B i))
    (h : ∀ i j {D} (a : d.B i ⟶ D) (b : d.B j ⟶ D),
      d.f i ≫ a = d.f j ≫ b → (I i).map a.hom = (I j).map b.hom) :
    ∃ K : Ideal A, ∀ i, K.map (d.f i).hom = I i := by
  let f := LinearMap.pi (fun i => cut (d.f i) (I i))
  refine ⟨f.ker, fun j => le_antisymm ?_ ?_⟩
  · exact Ideal.map_le_iff_le_comap.mpr fun _ (hx : f _ = 0) =>
      (cut_zero ..).mp (congrFun hx j)
  let a := fun i => pushout.inl (d.f i) (d.f j)
  let b := fun i => pushout.inr (d.f i) (d.f j)
  have sq (i) : IsPushout (d.f i) (d.f j) (a i) (b i) := IsPushout.of_hasPushout ..
  let J := fun i => (I i).map (a i).hom
  let f' := LinearMap.pi (fun i => cut (b i) (J i))
  choose u bc hw using fun i => cut_pushout (sq i) (I i)
  apply le_trans _ (map_ker _ (d.flat j) f f' (piMapSL u) (IsBC.piMap bc)
    (fun x => funext (fun i => hw i x)))
  intro x hx
  exact (show f' x = 0 from funext fun i => (cut_zero _ (J i) _).mpr
    (show b i x ∈ (I i).map (a i).hom by
      rw [h i j _ _ (sq i).w]
      exact Ideal.mem_map_of_mem _ hx))

lemma FlatCover.fg_ideal (d : FlatCover A) {I : Ideal A}
    (h : ∀ i, (I.map (d.f i).hom).FG) : I.FG := by
  have this (i) : ∃ J : Ideal A, J.FG ∧ J ≤ I ∧ I.map (d.f i).hom ≤ J.map (d.f i).hom := by
    obtain ⟨s,hs,eq⟩ := (Submodule.fg_span_iff_fg_span_finset_subset
      ((d.f i).hom '' (I : Set A))).mp (h i)
    choose a ha ea using fun x : s => hs x.2
    refine ⟨Ideal.span (Set.range a), Submodule.fg_span (Set.finite_range _),
      Ideal.span_le.mpr (Set.range_subset_iff.mpr ha), eq.le.trans (Ideal.span_le.mpr ?_)⟩
    intro x hx
    rw [show x = (d.f i).hom (a ⟨x,hx⟩) from (ea ⟨x,hx⟩).symm]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_range_self _))
  choose J hJ hle hi using this
  have e : iSup J = I := le_antisymm (iSup_le hle)
    (d.le_ideal fun i => (hi i).trans (Ideal.map_mono (le_iSup J i)))
  rw [← e]
  exact Submodule.fg_iSup _ hJ

end OAI.NumberTheory.Langlands.AG
