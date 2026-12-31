module

public import OAI.NumberTheory.Langlands.AG.Grass.API

import OAI.NumberTheory.Langlands.IsBCTensor
import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.IsBC.Ker

/-! # Irreducibility of a projective bundle -/

public section
noncomputable section
open CategoryTheory Function Module

namespace OAI.NumberTheory.Langlands.AG.Grass

open Langlands
open Space
variable {k : Type} [CommRing k] {X : Space k} {M : QC X}

section
variable {K : Type} [Field K] {E : Type} [AddCommGroup E] [Module K E]

private lemma func (a : QuotientPoint K E 1) :
    ∃ f : E →ₗ[K] K, Surjective f ∧ LinearMap.ker f = a.kernel := by
  have := a.hasRank.finite
  let e : (E ⧸ a.kernel) ≃ₗ[K] K := LinearEquiv.ofFinrankEq _ _ (by simp [a.hasRank.finrank])
  refine ⟨e.toLinearMap.comp a.kernel.mkQ, e.surjective.comp a.kernel.mkQ_surjective, ?_⟩
  ext v
  change e _ = 0 ↔ _
  simp

private lemma func_pair (a b : QuotientPoint K E 1) :
    ∃ (f g : E →ₗ[K] K) (v : E), f v = 1 ∧ g v = 1 ∧
      LinearMap.ker f = a.kernel ∧ LinearMap.ker g = b.kernel := by
  obtain ⟨f,hf,ef⟩ := func a
  obtain ⟨g,hg,eg⟩ := func b
  obtain ⟨v,hv,gv⟩ : ∃ v, f v ≠ 0 ∧ g v ≠ 0 := by
    obtain ⟨v,hv⟩ := hf 1
    obtain ⟨w,hw⟩ := hg 1
    by_cases h : g v = 0
    · by_cases h' : f w = 0
      · exact ⟨v+w, by simp [hv,h'], by simp [hw,h]⟩
      · exact ⟨w,h',hw ▸ one_ne_zero⟩
    · exact ⟨v,hv ▸ one_ne_zero,h⟩
  rw [←ef,←eg]
  refine ⟨(f v)⁻¹ • f,(g v)⁻¹ • g,v,by simp [hv],by simp [gv],?_,?_⟩
  · ext; simp [hv]
  · ext; simp [gv]

end

private def mk_pt {B : CommAlgCat.{0} k} (y : X B) (p : M.obj y →ₗ[B] B) (hp : Surjective p) :
    Grass M 1 B :=
  ⟨y,_,(HasRank.self B).equiv (p.quotKerEquivOfSurjective hp).symm⟩

private lemma spec {A B : CommAlgCat.{0} k} (x : X A) (i : A ⟶ B) (u : B ⟶ A)
    (e : i ≫ u = 𝟙 _) (a : QuotientPoint A (M.obj x) 1)
    (p : M.obj (X.map i x) →ₗ[B] B) (hp : Surjective p)
    (f : M.obj x →ₗ[A] A) (hf : LinearMap.ker f = a.kernel)
    (eq : ∀ v, u (p (M.mapL i rfl v)) = f v) :
    (Grass M 1).map u (mk_pt _ p hp) = ⟨x,a⟩ := by
  have h : X.map u (X.map i x) = x := by rw [← Space.map_comp,e,Space.map_id]
  refine map_eq_iff.mpr ⟨h, QuotientPoint.ext (Eq.trans ?_ hf)⟩
  refine (M.isBC u h).spanMap_ker (IsBC.ringHom _) (fun v => ?_) hp
  induction v using (M.isBC i rfl).inductionOn with
  | mem v =>
    have hm : M.mapL u h (M.mapL i rfl v) = v := by
      refine (M.map_map i u rfl h v).trans ?_
      simp [e]
    rw [hm]
    exact (eq v).symm
  | add => simp only [map_add, *]
  | smul s x hx => rw [map_smulₛₗ,map_smul,map_smul,map_smulₛₗ,hx]

private lemma line (K : Type) [Field K] [Algebra k K] (a b : Grass M 1 (CommAlgCat.of k K))
    (e : a.base = b.base) :
    ∃ (B : CommAlgCat.{0} k) (_ : IsDomain B) (y : Grass M 1 B)
      (s t : B ⟶ CommAlgCat.of k K), (Grass M 1).map s y = a ∧ (Grass M 1).map t y = b := by
  obtain ⟨x,a⟩ := a
  obtain ⟨x',b⟩ := b
  change x = x' at e; subst x'
  obtain ⟨f,g,v,hf,hg,ef,eg⟩ := func_pair a b
  let A := CommAlgCat.of k K
  let B := CommAlgCat.of k (Polynomial K)
  let T : B := Polynomial.X
  let i : A ⟶ B := CommAlgCat.ofHom (IsScalarTower.toAlgHom k K (Polynomial K))
  let s (r : K) : B ⟶ A := CommAlgCat.ofHom ((Polynomial.aeval r).restrictScalars k)
  have c (r : K) : i ≫ s r = 𝟙 _ := by ext; exact (Polynomial.aeval r).commutes _
  have d (r : K) (x) : s r (i x) = x := (Polynomial.aeval r).commutes _
  have t (r : K) : s r T = r := Polynomial.aeval_X r
  let j := (i.hom : A →+* B).toSemilinearMap
  let p := (M.isBC i (x:=x) rfl).lift ((1-T) • j.comp f + T • j.comp g)
  have ep (w) : p (M.mapL i rfl w) = (1-T) * i (f w) + T * i (g w) :=
    (M.isBC i rfl).lift_apply _ _
  have hp : Surjective p := by
    have h : p (M.mapL i rfl v) = 1 := by
      rw [ep,hf,hg,map_one,mul_one,mul_one,sub_add_cancel]
    exact fun r => ⟨r • _, by rw [map_smul,h,smul_eq_mul,mul_one]⟩
  refine ⟨B,inferInstanceAs (IsDomain (Polynomial K)),mk_pt _ p hp,s 0,s 1,
    spec x i _ (c _) a p hp f ef (fun w => ?_),
    spec x i _ (c _) b p hp g eg (fun w => ?_)⟩ <;>
    rw [ep,map_add,map_mul,map_sub,map_one,map_mul,d,d,t] <;> simp

lemma irreducible_proj [API] {n : ℕ} (hm : M.HasRank n) (hn : 0 < n)
    [IrreducibleSpace X.Pt] :
    IrreducibleSpace (Grass M 1).Pt := by
  have h := smooth_π hm.isBundle 1
  have ho := h.flat.isOpenMap h.locallyFinitePresentation
  have ne : Nonempty (Grass M 1).Pt := by
    obtain ⟨y,_⟩ := surjective_π hm hn (Classical.ofNonempty)
    exact ⟨y⟩
  refine { toNonempty := ne, isPreirreducible_univ := ?_ }
  intro S T s t
  simp only [Set.univ_inter]
  intro hs ht
  obtain ⟨_,⟨p,hp,rfl⟩,q,hq,e⟩ :=
    nonempty_preirreducible_inter (ho _ s) (ho _ t) (hs.image _) (ht.image _)
  have u := pb.isPullback (π M 1) (π M 1)
  obtain ⟨r,rfl,rfl⟩ := u.exists_pt _ _ e.symm
  clear e
  induction r using Pt.inductionField with
  | point K x =>
    rw [ptMap_point] at hp hq
    obtain ⟨B,_,w,a,b,ha,hb⟩ := line K _ _ (u.w_app x)
    rw [← ha,point_map] at hp
    rw [← hb,point_map] at hq
    obtain ⟨v,h₁,h₂⟩ := nonempty_preirreducible_inter
      (s.preimage (continuous_point w)) (t.preimage (continuous_point w)) ⟨_,hp⟩ ⟨_,hq⟩
    exact ⟨_,h₁,h₂⟩

end OAI.NumberTheory.Langlands.AG.Grass
