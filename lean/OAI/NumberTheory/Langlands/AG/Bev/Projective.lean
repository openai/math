module

public import OAI.NumberTheory.Langlands.AG.GrassBasic
public import OAI.NumberTheory.Langlands.AG.SpacePoint
import OAI.NumberTheory.Langlands.AG.PointEq
import OAI.NumberTheory.Langlands.HasRankExact
import Mathlib.Algebra.Polynomial.AlgebraMap

/-! Two points of a fiber of a projective bundle have a common generization,
by joining them by a line. -/

namespace OAI.NumberTheory.Langlands.AG.Bev

open CategoryTheory Space

section Linear

private lemma equal {K M : Type} [CommRing K] [AddCommGroup M] [Module K M]
    {p q : QuotientPoint K M 1} (h : p.kernel ≤ q.kernel) : p = q := by
  refine QuotientPoint.ext (le_antisymm h ?_)
  intro x hx
  rw [← Submodule.Quotient.mk_eq_zero]
  apply p.hasRank.injective_of_surjective q.hasRank (Submodule.factor_surjective h)
  rw [map_zero]
  exact (Submodule.Quotient.mk_eq_zero _).mpr hx

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M]
  {p q : QuotientPoint K M 1}

private lemma normal {x : M} (hx : x ∉ p.kernel) :
    ∃ f : M →ₗ[K] K, f.ker = p.kernel ∧ f x = 1 := by
  have := p.hasRank.finite
  let e := LinearEquiv.ofFinrankEq _ _ (p.hasRank.finrank.trans (HasRank.self K).finrank.symm)
  let a := e (p.kernel.mkQ x)
  have ha : a ≠ 0 := (map_ne_zero_iff _ e.injective).mpr
    (fun h ↦ hx ((Submodule.Quotient.mk_eq_zero _).mp h))
  let e' := e.trans (LinearEquiv.smulOfNeZero K K a⁻¹ (inv_ne_zero ha))
  refine ⟨e'.toLinearMap.comp p.kernel.mkQ, ?_, inv_mul_cancel₀ ha⟩
  ext v
  exact (map_eq_zero_iff _ e'.injective).trans (Submodule.Quotient.mk_eq_zero _)

private lemma common (h : p ≠ q) :
    ∃ x, x ∉ p.kernel ∧ x ∉ q.kernel := by
  obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp (show ¬ (p.kernel : Set M) ⊆ q.kernel from mt equal h)
  obtain ⟨y,hy,hy'⟩ := Set.not_subset.mp (show ¬ (q.kernel : Set M) ⊆ p.kernel from mt equal h.symm)
  exact ⟨x+y, fun e ↦ hy' ((p.kernel.add_mem_iff_right hx).mp e),
    fun e ↦ hx' ((q.kernel.add_mem_iff_left hy).mp e)⟩

end Linear

variable {k : Type} [CommRing k] {Z : Space k} {Q : QC Z}

private lemma reduce {A B : CommAlgCat.{0} k} {z : Z A}
    (i : A ⟶ B) (p : QuotientPoint B (Q.obj (Z.map i z)) 1)
    (g : Q.obj (Z.map i z) →ₗ[B] B) (hg : g.ker = p.kernel)
    (q : QuotientPoint A (Q.obj z) 1) (f : Q.obj z →ₗ[A] A) (hf : f.ker = q.kernel)
    (r : B ⟶ A) (hr : i ≫ r = 𝟙 A)
    (h : ∀ v, r (g (Q.map i rfl v)) = f v) :
    (ProjB Q).map r ⟨_,p⟩ = ⟨z,q⟩ := by
  have e : Z.map r (Z.map i z) = z := by rw [← Z.map_comp, hr, Z.map_id]
  have eq (w) : r (g w) = f (Q.map r e w) := by
    induction w using (Q.isBC i rfl).inductionOn with
    | mem v =>
      rw [QC.mapL_apply, h, Q.map_map]
      suffices ∀ (j : A ⟶ A), j = 𝟙 A → ∀ hj, f v = f (Q.map j hj v) from this _ hr _
      rintro _ rfl hj
      rw [Q.map_id]
    | add _ _ h₁ h₂ => simp [h₁, h₂]
    | smul _ _ ih => simp [ih]
  refine Grass.map_eq_iff.mpr ⟨e,equal ?_⟩
  rw [QuotientPoint.kernel_map, spanMap_le, ← hf, ← hg]
  intro w hw
  change f _ = 0
  rw [QC.mapL_apply, ← eq, show g w = 0 from hw, map_zero]

private lemma line {A B : CommAlgCat.{0} k} [IsDomain A] [IsDomain B] {z : Z A}
    (p q : QuotientPoint A (Q.obj z) 1)
    (i : A ⟶ B) (r s : B ⟶ A) (hr : i ≫ r = 𝟙 A) (hs : i ≫ s = 𝟙 A)
    (t : B) (h₀ : r t = 0) (h₁ : s t = 1)
    (f g : Q.obj z →ₗ[A] A) (hf : f.ker = p.kernel) (hg : g.ker = q.kernel)
    (x : Q.obj z) (hfx : f x = 1) (hgx : g x = 1) :
    ∃ u : (ProjB Q).Pt, u ⤳ point (X := ProjB Q) ⟨_,p⟩ ⊥ ∧ u ⤳ point (X := ProjB Q) ⟨_,q⟩ ⊥ := by
  let l : Q.obj z →ₛₗ[(i.hom : A →+* B)] B :=
    { toFun := fun v ↦ (1-t)*i (f v) + t*i (g v)
      map_add' := by intros; simp only [map_add]; ring
      map_smul' := by intros; simp; ring }
  obtain ⟨d, hd, -⟩ := Q.isBC i (rfl : Z.map i z = _) l
  have hd v : d (Q.map i rfl v) = (1-t)*i (f v) + t*i (g v) := hd v
  have surj : Function.Surjective d :=
    fun b ↦ ⟨b • Q.map i rfl x, by simp [hd, hfx, hgx]⟩
  let m : QuotientPoint B _ 1 := ⟨d.ker, (HasRank.self B).equiv
    (d.quotKerEquivOfSurjective surj).symm⟩
  have h (j : B ⟶ A) :
      point (X := ProjB Q) ⟨_,m⟩ ⊥ ⤳ point ((ProjB Q).map j ⟨_,m⟩) ⊥ := by
    erw [point_map]
    exact ((PrimeSpectrum.le_iff_specializes ..).mp bot_le).map (continuous_point _)
  refine ⟨point (X := ProjB Q) ⟨_,m⟩ ⊥, ?_, ?_⟩
  · rw [← reduce i m d rfl p f hf r hr]
    · exact h r
    · intro v; rw [hd, map_add, map_mul, map_mul, map_sub, map_one, h₀,
        sub_zero, one_mul, zero_mul, add_zero]
      exact congrArg (·.hom (f v)) hr
  · rw [← reduce i m d rfl q g hg s hs]
    · exact h s
    · intro v; rw [hd, map_add, map_mul, map_mul, map_sub, map_one, h₁,
        sub_self, zero_mul, one_mul, zero_add]
      exact congrArg (·.hom (g v)) hs

open Polynomial

private lemma join {K : Type} [Field K] [Algebra k K] (v w : ProjB Q (CommAlgCat.of k K))
    (e : v.base = w.base) :
    ∃ u, u ⤳ point (X := ProjB Q) v ⊥ ∧ u ⤳ point (X := ProjB Q) w ⊥ := by
  obtain ⟨z,p⟩ := v; obtain ⟨z',q⟩ := w
  obtain rfl : z = z' := e
  by_cases hp : p = q
  · subst hp
    exact ⟨_, le_rfl, le_rfl⟩
  obtain ⟨x,hx,hy⟩ := common (K := K) hp
  obtain ⟨f,hf,hfx⟩ := normal hx
  obtain ⟨g,hg,hgx⟩ := normal hy
  let i : CommAlgCat.of k K ⟶ CommAlgCat.of k K[X] := CommAlgCat.ofHom CAlgHom
  let r (a : K) : CommAlgCat.of k K[X] ⟶ CommAlgCat.of k K :=
    CommAlgCat.ofHom ((aeval a).restrictScalars k)
  have hr a : i ≫ r a = 𝟙 _ := by
    ext b; exact aeval_C _ _
  exact line p q i (r 0) (r 1) (hr _) (hr _) X (aeval_X _) (aeval_X _) f g hf hg x hfx hgx

public lemma common_generization (x y : (ProjB Q).Pt)
    (e : ptMap (Grass.π Q 1) x = ptMap (Grass.π Q 1) y) : ∃ u, u ⤳ x ∧ u ⤳ y := by
  induction x with | point A x p => _
  induction y with | point B y q => _
  obtain ⟨K,_,_,f,g,rfl,rfl,h⟩ := (point_eq_iff_field (X := Z) x.base p y.base q).mp e
  rw [← point_map, ← point_map]
  exact join _ _ h

end OAI.NumberTheory.Langlands.AG.Bev
