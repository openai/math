module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Cup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CompactSES
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.H1GalRam
import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.mappingFiber.Classes

/-!
# Cup into compactly supported cohomology

We realize cup of an ordinary H¹ class with a compact H² class as the
compact connecting map for the coefficient extension. Check compatibility
with local cup via localization boundary (minus sign). This construction
avoids needing more general cup products with supports.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
namespace CRep

open _root_.CategoryTheory CategoryTheory _root_.CochainComplex CochainComplex

variable {R : Type} [CommRing R]

/-- Localization and coefficients anticommute. -/
private lemma anti {X X' X'' Y Y' Y'' : CochainComplex (ModuleCat.{0} R) ℤ}
    {φ : X ⟶ Y} {ψ : X' ⟶ Y'} {χ : X'' ⟶ Y''}
    {a : X ⟶ X'} {b : Y ⟶ Y'} {h : a ≫ ψ = φ ≫ b}
    {a' : X' ⟶ X''} {b' : Y' ⟶ Y''} {h' : a' ≫ χ = ψ ≫ b'}
    (e : IsSES b b')
    (e' : IsSES (mappingFiber.map φ ψ a b h) (mappingFiber.map ψ χ a' b' h'))
    (i : ℤ) (x : Y''.homology i) :
    e'.δ (i+1) (mappingFiber.δ χ i x) = -mappingFiber.δ φ (i+1) (e.δ i x) := by
  obtain ⟨x,hx,rfl⟩ := Y''.exists_cls i x
  obtain ⟨y,hy⟩ := (e.f i).surj x
  obtain ⟨z,hz⟩ := ((e.f (i+1)).ex (Y'.d i (i+1) y)).mp (by
    rw [← ModuleCat.comp_apply,← b'.comm,ModuleCat.comp_apply,hy,hx])
  rw [e.δ_cls i x hx y hy z hz, mappingFiber.δ_cls,mappingFiber.δ_cls,← cls_neg]
  refine e'.δ_cls _ _ _ (mappingFiber.inr ψ _ i rfl y) ?_ _ ?_
  · rw [← ModuleCat.comp_apply,mappingFiber.inr_map_f,ModuleCat.comp_apply,hy]
  · rw [map_neg,← ModuleCat.comp_apply,mappingFiber.inr_map_f,ModuleCat.comp_apply,hz,
        ← ModuleCat.comp_apply,← ModuleCat.comp_apply,mappingFiber.inr_d _ _ _ _ rfl]
    rfl

variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
  {M N T M' N' T' : CRep R (GalS K S)}

lemma StrictSES.δc_toCompactAt {f : M ⟶ N} {g : N ⟶ T} (e : StrictSES f g)
    (r : Ref K) (v : SPlace K S) (i : ℤ) (x : (T.loc r v).H i) :
    e.δc r (i+1) (T.toCompactAt r v i x) = - M.toCompactAt r v (i+1) ((e.loc r v).δ i x) := by
  have hi : T.localIncl r v i ≫ (e.localCochains r).δ i =
      (e.loc r v).δ i ≫ M.localIncl r v (i+1) :=
    (e.loc r v).cochains.δ_natural (e.localCochains r) _ _ _
      (piComplex.ι_map _ _) (piComplex.ι_map _ _) i
  exact (anti (e.localCochains r) (e.compact r) i (T.localIncl r v i x)).trans
    (congrArg (fun y => - M.toCompact r (i+1) y) (ConcreteCategory.congr_hom hi x))

namespace Pair
variable (P : Pair M N T) (r : Ref K)

abbrev loc (v : Place K) : Pair (M.loc r v) (N.loc r v) (T.loc r v) :=
  P.res _

abbrev boundary (a : M.Z1) : N.Hc r 2 ⟶ T.Hc r 3 :=
  (P.strict a).δc r 2

lemma boundary_naturality (P' : Pair M' N' T') (a : M.Z1) (a' : M'.Z1)
    (g : N ⟶ N') (t : T ⟶ T')
    (h : ∀ σ y, P'.map (a' σ) (g y) = t (P.map (a σ) y)) :
    g.Hc r 2 ≫ P'.boundary r a' = P.boundary r a ≫ t.Hc r 3 := by
  let u : P.extension a ⟶ P'.extension a' :=
    ⟨t.hom.prodMap g.hom, by
      intro σ x
      change (t (_ + _),g _) = P'.act a' σ (t x.1, g x.2)
      rw [act_apply,map_add]
      simp only [← t.comm, ← g.comm,h]
      rfl
    ,(t.cont.comp continuous_fst).prodMk (g.cont.comp continuous_snd)⟩
  refine (P.strict a).δc_naturality r (P'.strict a') t u g ?_ rfl 2
  exact hom_ext fun _ => Prod.ext rfl g.hom.map_zero.symm

lemma boundary_push (P' : Pair M' N T') (a : M.Z1) (a' : M'.Z1) (t : T ⟶ T')
    (h : ∀ σ y, P'.map (a' σ) y = t (P.map (a σ) y)) :
    P'.boundary r a' = P.boundary r a ≫ t.Hc r 3 := by
  simpa only [Hom.Hc_id,Category.id_comp] using
    P.boundary_naturality r P' a a' (𝟙 _) t h

set_option backward.isDefEq.respectTransparency true in
lemma boundary_add (a b : M.Z1) :
    P.boundary r (a+b) = P.boundary r a + P.boundary r b := by
  let c : (M.prod M).Z1 := .mk (fun σ => (a σ,b σ))
    (a.continuous.prodMk b.continuous) (fun _ _ => Prod.ext (a.mul ..) (b.mul ..))
  let Q : Pair (M.prod M) N (T.prod T) :=
    ⟨{ toFun := fun x => (P.map x.1).prod (P.map x.2)
       map_add' := by intros; ext <;> simp
       map_smul' := by intros; ext <;> simp },
     fun _ _ _ => Prod.ext (P.comm ..) (P.comm ..),
     (P.continuous_map continuous_fst.fst continuous_snd).prodMk
       (P.continuous_map continuous_fst.snd continuous_snd)⟩
  rw [Q.boundary_push r P c a (fst T T) (fun _ _ => rfl),
      Q.boundary_push r P c b (snd T T) (fun _ _ => rfl),
      ← Preadditive.comp_add, ← Hom.Hc_add]
  exact Q.boundary_push r P c (a+b) _ (fun _ _ => by rw [Z1.add_apply,map_add]; rfl)

set_option backward.isDefEq.respectTransparency true in
lemma boundary_smul (u : R) (a : M.Z1) :
    P.boundary r (u • a) = u • P.boundary r a := by
  rw [P.boundary_push r P a (u • a) (u • 𝟙 T),Hom.Hc_smul,Hom.Hc_id,Linear.comp_smul,
      Category.comp_id]
  simp

private def boundaryL : M.Z1 →ₗ[R] N.Hc r 2 →ₗ[R] (T.Hc r 3) where
  toFun a := (P.boundary r a).hom
  map_add' a b := congrArg ModuleCat.Hom.hom (P.boundary_add r a b)
  map_smul' u a := congrArg ModuleCat.Hom.hom (P.boundary_smul r u a)

/-- Pairing via extension, compatible up to sign with ordinary local cup. -/
def cupC : M.H1 →ₗ[R] N.Hc r 2 →ₗ[R] (T.Hc r 3) :=
  H1.desc (P.boundaryL r) fun x => LinearMap.ext fun b => by
    obtain ⟨s,e⟩ := P.π_split x
    exact (((P.strict _).exactc₃ r 2).ex b).mpr ⟨s.Hc r 2 b,
      by rw [← ModuleCat.comp_apply, ← Hom.Hc_comp,e,Hom.Hc_id]; rfl⟩

lemma cupC_mk (a : M.Z1) (b : N.Hc r 2) :
    P.cupC r (H1.mk a) b = (P.strict a).δc r 2 b := by unfold cupC; rw [H1.desc_mk]; rfl

lemma cupC_map (P' : Pair M' N' T') (f : M ⟶ M') (g : N ⟶ N') (t : T ⟶ T')
    (h : ∀ x y, P'.map (f x) (g y) = t (P.map x y)) (a : M.H1) (b : N.Hc r 2) :
    P'.cupC r (f.H1 a) (g.Hc r 2 b) = t.Hc r 3 (P.cupC r a b) := by
  cases a; rename_i a
  rw [Hom.H1_mk,cupC_mk,cupC_mk]
  exact ConcreteCategory.congr_hom (P.boundary_naturality r P' a (f.Z1 a) g t (fun _ _ => h ..)) b

private lemma δ_congr {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {A B B' C : CRep R G} {f : A ⟶ B} {g : B ⟶ C} {f' : A ⟶ B'} {g' : B' ⟶ C}
    (e : StrictSES f g) (e' : StrictSES f' g')
    (h : B = B') (hf : f ≫ eqToHom h = f') (hg : eqToHom h ≫ g' = g) (i : ℤ) :
    e.δ i = e'.δ i := by
  subst B'
  simp only [eqToHom_refl,Category.comp_id,Category.id_comp] at hf hg
  subst f' g'
  rfl

lemma cupC_toCompactAt (v : SPlace K S) (a : M.H1) (b : (N.loc r v).H1) :
    P.cupC r a (N.toCompactAt r v 1 ((N.loc r v).h1Equiv.symm b)) =
    - T.toCompactAt r v 2 ((P.loc r v).cup (M.locH1 r v a) b) := by
  cases a; rename_i a
  rw [cupC_mk,locH1,restH1_mk,cup_eq_δ]
  rw [δ_congr ((P.loc r v).strict (M.restZ1 _ a))
     ((P.strict a).loc r v) rfl rfl rfl]
  exact (P.strict a).δc_toCompactAt r v 1 _

lemma sum_cup_loc [Fintype (SPlace K S)] (a : M.H1) (b : N.H1) :
    ∑ v : SPlace K S,
      T.toCompactAt r v 2 ((P.loc r v).cup (M.locH1 r v a) (N.locH1 r v b)) = 0 :=
  have h := T.sum_toCompactAt r 2 (T.locH r 2 (P.cup a b))
  (Finset.sum_congr rfl fun v _ =>
    congrArg (T.toCompactAt r v 2) ((P.cup_res (GalS.loc S r v) a b).trans
      (T.localHEquiv_locH r 2 (P.cup a b) v).symm)).trans
  (h.trans (((T.loc_exact₃ r 2).ex _).mpr ⟨_,rfl⟩))

end Pair
end CRep
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
