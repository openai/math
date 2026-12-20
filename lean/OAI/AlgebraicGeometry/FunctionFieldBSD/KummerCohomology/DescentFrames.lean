module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Statement
import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.PolynomialNorm
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.Morphisms.Integral
import OAI.NumberTheory.Transcendence.Geo.Proj.AmpleAvoid
import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.DescGlue
import OAI.NumberTheory.Transcendence.Geo.QC.SectionsBC

/-!
# Norming line bundles from an algebraic closure

For X = Y_Ω, any finite list of line bundles on X admits a common nonempty
finite list of conjugations such that the product over these conjugations,
up to a positive power, descends (in Picard). Here Y is any separated finite
type scheme over k (positive characteristic).

1. Choose frames on the preimages of a common finite affine open cover on Y.
   Indeed X → Y is integral with finite fibers over closed points.
2. Transition functions are sections on preimages of affine opens. By the
   pushout property each is polynomial over Ω in raw functions on Y.
3. Normalize the discontinuous framing to make a selected frame 1 over each
   point of Y. Then the frames themselves (not just ratios) have the same
   polynomiality property, using discontinuous patching over Y.
4. Apply the polynomial norm lemma to all these polynomials; the product
   frames descend as raw functions. The line bundle itself therefore descends
   (fpqc descent of regularity; `LineDescent.descend_line`).

-/

noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Mu

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function


open Limits LineBundle

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
  {Y : SchFT k} {X : SchFT Ω} (c : Geo Y X)

namespace Desc

lemma finite_fiber (y : Y.X) (h : IsClosed {y}) : (c.hom ⁻¹' {y}).Finite := by
  let i := Y.X.fromSpecResidueField y
  have : IsClosedImmersion i := isClosed_singleton_iff_isClosedImmersion.mp h
  have : LocallyQuasiFinite (i ≫ Y.π) := .of_injective fun _ _ _ => Subsingleton.elim ..
  let g := c.hom.fiberι y ≫ X.π
  have sq := (IsPullback.of_hasPullback c.hom i).paste_horiz c.pb.flip
  have : LocallyQuasiFinite g :=
    MorphismProperty.of_isPullback (P := @LocallyQuasiFinite) sq.flip inferInstance
  have : QuasiCompact g :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) sq.flip inferInstance
  have : Finite (c.hom.fiber y) :=
    Set.finite_univ_iff.mp (g.finite_preimage Set.finite_univ)
  rw [← c.hom.range_fiberι]
  exact Set.finite_range _

section
variable [Algebra.IsAlgebraic k Ω]

lemma integral : IsIntegralHom c.hom :=
  MorphismProperty.of_isPullback (P := @IsIntegralHom) c.pb.flip
    (IsIntegralHom.SpecMap_iff.mpr (fun x => Algebra.IsIntegral.isIntegral x))


omit [Algebra.IsAlgebraic k Ω] in
lemma frame_closed (L : X.X.Line) (y : Y.X) (h : IsClosed {y}) :
    ∃ u : X.X.Rawˣ, ∀ x, c.hom x = y → L.RegAt x u.val := by
  obtain ⟨U,hU,hy,_⟩ := exists_isAffineOpen_mem_and_subset
    (show y ∈ (⊤ : Y.X.Opens) from trivial)
  let V := c.hom ⁻¹ᵁ U
  have : IsAffine V.toScheme := QC.affine_base_change c.pb hU
  let S := ((finite_fiber c y h).preimage (f := V.ι) Subtype.val_injective.injOn).toFinset
  obtain ⟨n,s,hs,_,good,_⟩ :=
    (isAmple_one.eventually_avoid_finset (V.ι.lineMap L)
      (U := ⊤) (S := S) (fun _ _ => trivial)).exists
  obtain ⟨s,rfl⟩ := V.ι.rawMap_surjective s
  rw [one_pow,one_mul,reg_pull_ι] at hs
  refine ⟨unitize s, fun x hx => ?_⟩
  have hv : x ∈ V := show c.hom x ∈ U from hx.symm ▸ hy
  refine (hs hv).unitize ((V.ι.isUnit_rawMap (x := ⟨x,hv⟩) s).mp ?_)
  exact Scheme.isUnit_of_mem_unitOpen (good _ (Set.Finite.mem_toFinset _ |>.mpr hx))


variable {I : Type} [Finite I]

lemma frames_local (L : I → X.X.Line) (y : Y.X) :
    ∃ (U : Y.X.Opens) (u : I → X.X.Rawˣ), IsAffineOpen U ∧ y ∈ U ∧
      ∀ i, (L i).RegOn (c.hom ⁻¹ᵁ U) (u i).val := by
  have := integral c
  obtain ⟨z,hz,h⟩ := (isClosed_closure (s := {y})).exists_closed_singleton
    ⟨y,subset_closure rfl⟩
  choose u hu using fun i => frame_closed c (L i) z h
  let V := ⋂ i, {x | (L i).RegAt x (u i).val}
  have hv : IsOpen V := isOpen_iInter_of_finite fun i =>
    isOpen_iff_mem_nhds.mpr fun _ hx => RegAt.eventually hx
  let W : Y.X.Opens := ⟨_,(c.hom.isClosedMap _ hv.isClosed_compl).isOpen_compl⟩
  have hy : y ∈ W := (specializes_iff_mem_closure.mpr hz).mem_open W.isOpen
    (by rintro ⟨x,hx,rfl⟩; exact hx (Set.mem_iInter.mpr fun i => hu i x rfl))
  obtain ⟨U,a,yu,b⟩ := exists_isAffineOpen_mem_and_subset hy
  refine ⟨U,u,a,yu,fun i x hx => Set.mem_iInter.mp (show x ∈ V from ?_) i⟩
  by_contra hn
  exact (b hx) ⟨x,hn,rfl⟩


lemma frames (L : I → X.X.Line) :
    ∃ (J : Type) (_ : Fintype J) (U : J → Y.X.Opens) (u : J → I → X.X.Rawˣ),
      (∀ j, IsAffineOpen (U j)) ∧ (∀ y, ∃ j, y ∈ U j) ∧
      ∀ j i, (L i).RegOn (c.hom ⁻¹ᵁ U j) (u j i).val := by
  choose U u a b g using frames_local c L
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover _
    (fun y => (U y).isOpen) (fun y _ => Set.mem_iUnion.mpr ⟨y,b y⟩)
  refine ⟨S,inferInstance,fun y => U y,fun y => u y,fun y => a y,?_,fun y => g y⟩
  intro y
  obtain ⟨j,hj,yj⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ y))
  exact ⟨⟨j,hj⟩,yj⟩
end


def scalar (X : SchFT Ω) : Ω →+* X.X.Raw :=
  RingHom.pi X.π.spStalk

def ev : MvPolynomial Y.X.Raw Ω →+* X.X.Raw :=
  MvPolynomial.eval₂Hom (scalar X) c.hom.rawMap

lemma ev_section {U : Y.X.Opens} (a : IsAffineOpen U) (s : X.X.𝒪.Sec (c.hom ⁻¹ᵁ U)) :
    ∃ p, ∀ x, ∀ hx : c.hom x ∈ U, ev c p x = s x ⟨hx⟩ := by
  refine Subring.closure_induction
    (p := fun s _ => ∃ p, ∀ x, ∀ hx, ev c p x = s x ⟨hx⟩) ?_ ?_ ?_ ?_ ?_ ?_
    (x := s) (show s ∈ _ from (CommRingCat.closure_range_union_range_eq_top_of_isPushout
      (QC.isPushoutSp c.pb a)).symm ▸ Subring.mem_top _)
  · rintro _ (⟨r,rfl⟩|⟨t,rfl⟩)
    · exact ⟨MvPolynomial.C r, fun x _ => by rw [ev,MvPolynomial.eval₂Hom_C]; rfl⟩
    · refine ⟨MvPolynomial.X t.extend, fun x hx => ?_⟩
      rw [ev,MvPolynomial.eval₂Hom_X', Scheme.Hom.rawMap_apply,t.extend_of_mem (show c.hom x ∈ U from hx)]
      rfl
  · exact ⟨0, fun x _ => by rw [map_zero]; rfl⟩
  · exact ⟨1, fun x _ => by rw [map_one]; rfl⟩

  · rintro _ _ _ _ ⟨p,h⟩ ⟨q,g⟩
    exact ⟨p + q, fun x hx => by rw [map_add, Pi.add_apply,h _ hx,g _ hx]; rfl⟩
  · rintro _ _ ⟨p,h⟩
    exact ⟨-p, fun x hx => by rw [map_neg, Pi.neg_apply,h _ hx]; rfl⟩
  · rintro _ _ _ _ ⟨p,h⟩ ⟨q,g⟩
    exact ⟨p * q, fun x hx => by rw [map_mul, Pi.mul_apply,h _ hx,g _ hx]; rfl⟩

lemma patch {J : Type} [Fintype J] (j : Y.X → J)
    (q : J → MvPolynomial Y.X.Raw Ω) :
    ∃ p, ∀ x, ev c p x = ev c (q (j (c.hom x))) x := by
  classical
  let b (i : J) : Y.X.Raw := fun y => if i = j y then 1 else 0
  refine ⟨∑ i, MvPolynomial.X (b i) * q i, fun x => ?_⟩
  rw [map_sum,Finset.sum_apply,Fintype.sum_eq_single (j (c.hom x))]
  · rw [map_mul,Pi.mul_apply]
    rw [ev,MvPolynomial.eval₂Hom_X',Scheme.Hom.rawMap_apply]
    simp [b]
  · intro i ne
    rw [map_mul,Pi.mul_apply]
    rw [ev,MvPolynomial.eval₂Hom_X',Scheme.Hom.rawMap_apply]
    simp [b,ne]


lemma polynomial_frames [Algebra.IsAlgebraic k Ω] {I : Type} [Finite I]
    (D : I → X.X.Pic) :
    ∃ (M : I → X.X.Line) (J : Type) (_ : Finite J) (U : J → Y.X.Opens),
      (∀ i, X.X.pic (M i) = D i) ∧ (∀ y, ∃ j, y ∈ U j) ∧
      ∀ i j, ∃ p, (M i).RegOn (c.hom ⁻¹ᵁ U j) (ev c p) ∧
        ∀ x, c.hom x ∈ U j → IsUnit (ev c p x) := by
  choose L hL using fun i => X.X.pic_surjective (D i)
  obtain ⟨J,_,U,u,aff,cov,reg⟩ := frames c L
  choose a ha using cov
  let v (i : I) := LineDescent.diagonal (fun x => (u (a (c.hom x)) i)⁻¹)
  refine ⟨fun i => X.X.principalLine (v i) * L i,J,inferInstance,U,?_,fun y => ⟨_,ha y⟩,?_⟩
  · simp [hL]
  intro i j
  have h (l : J) : ∃ p, ∀ x, c.hom x ∈ U j ⊓ U l →
      ev c p x = ((u l i)⁻¹).val x * (u j i).val x := by
    have r : X.X.𝒪.sheets.RegOn (c.hom ⁻¹ᵁ (U j ⊓ U l)) (((u l i)⁻¹).val * (u j i).val) :=
      fun _ h => (reg l i h.2).frame_iff.mp (reg j i h.1)
    have : IsSeparated (terminal.from Y.X) := by
      rw [show terminal.from Y.X = Y.π ≫ terminal.from _ from Subsingleton.elim ..]
      infer_instance
    exact ev_section c ((aff j).inf (aff l)) r.sec

  choose q hq using h
  obtain ⟨p,hp⟩ := patch c a q
  have e (x) (hx : c.hom x ∈ U j) :
      ev c p x = (v i).val x * (u j i).val x :=
    (hp x).trans (hq _ x ⟨hx,ha _⟩)
  exact ⟨p, ((X.X.reg_principalLine (v i)).regOn _ |>.mul (reg j i)).congr
    (c.hom ⁻¹ᵁ U j).isOpen (fun x h => (e x h).symm),
    fun x hx => (e x hx).symm ▸ (Pi.isUnit_iff.mp (v i).isUnit x).mul (Pi.isUnit_iff.mp (u j i).isUnit x)⟩

lemma ev_conj (σ : Gal(Ω/k)) (p) :
    ev c (MvPolynomial.map (σ : Ω →+* Ω) p) = (galMap c σ).rawMap (ev c p) := by
  induction p using MvPolynomial.induction_on with
  | C x =>
    rw [ev,MvPolynomial.map_C,MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_C]
    funext t
    exact (X.π.spStalk_comp_map (σ : Ω →+* Ω) t x).symm.trans
      (by rw [← galMap_snd c σ,Scheme.Hom.comp_spStalk]; rfl)
  | add p q h g => rw [map_add,map_add,h,g,map_add,map_add]
  | mul_X p i h =>
    rw [map_mul,map_mul,h,map_mul,map_mul,MvPolynomial.map_X,
      ev,MvPolynomial.eval₂Hom_X',← RingHom.comp_apply _ c.hom.rawMap,
      ← Scheme.Hom.comp_rawMap,galMap_fst]

lemma ev_down (q) :
    ev c (MvPolynomial.map (algebraMap k Ω) q) =
      c.hom.rawMap (MvPolynomial.eval₂Hom (scalar Y) id q) := by
  induction q using MvPolynomial.induction_on with
  | C x =>
    rw [ev,MvPolynomial.map_C,MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_C]
    funext t
    exact (X.π.spStalk_comp_map (algebraMap k Ω) t x).symm.trans
      (by rw [← c.pb.w,Scheme.Hom.comp_spStalk]; rfl)
  | add p q h g => rw [map_add,map_add,h,g,map_add,map_add]
  | mul_X p i h =>
    rw [map_mul,map_mul,h,map_mul,map_mul,MvPolynomial.map_X,
      ev,MvPolynomial.eval₂Hom_X',MvPolynomial.eval₂Hom_X',id]


public lemma pic_norm [IsAlgClosure k Ω] (p : ℕ) [Fact p.Prime] [CharP k p]
    {I : Type} [Finite I] (D : I → X.X.Pic) :
    ∃ (A : Type) (_ : Fintype A) (_ : Nonempty A) (s : A → Gal(Ω/k)) (d : ℕ),
      0 < d ∧ ∀ i, ∃ E,
        c.hom.picMap E = d • ∑ a, (galMap c (s a)).picMap (D i) := by
  obtain ⟨M,J,_,U,hM,cov,h⟩ := polynomial_frames c D
  choose f reg unit using h
  obtain ⟨A,_,_,s,d,pos,hn⟩ := norms k (fun ij : I × J => f ij.1 ij.2) p
  refine ⟨A,inferInstance,inferInstance,s,d,pos,fun i => ?_⟩
  have := integral c
  have : Flat c.hom := MorphismProperty.of_isPullback (P := @Flat) c.pb.flip inferInstance
  have : AlgebraicGeometry.Surjective c.hom :=
    MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Surjective) c.pb.flip inferInstance
  let g a := galMap c (s a)
  let L a := (g a).lineMap (M i)
  suffices ∃ N, c.hom.lineMap N = ((∏ a, L a) ^ d) by
    obtain ⟨N,e⟩ := this
    refine ⟨Y.X.pic N, ?_⟩
    simp_rw [Scheme.Hom.picMap_pic,e, Scheme.pic_pow,← hM i, Scheme.Hom.picMap_pic]
    congr 1
    change X.X.pic (∏ a, L a) = ∑ a, X.X.pic (L a)
    classical
    induction (Finset.univ : Finset A) using Finset.induction_on with
    | empty => simp
    | insert a t h ih => simp [h,ih]

  refine LineDescent.descend_line _ fun y => ?_
  obtain ⟨j,hy⟩ := cov y
  obtain ⟨q,hq⟩ := hn (i,j)
  let t := MvPolynomial.eval₂Hom (scalar Y) id q
  let b a := (g a).rawMap (ev c (f i j))
  have eq : c.hom.rawMap t = (∏ a, b a)^d := by
    unfold t
    rw [← ev_down,hq,map_pow,map_prod]
    simp_rw [ev_conj]
    rfl
  have hy' (a) (x) (hx : c.hom x ∈ U j) : c.hom (g a x) ∈ U j := by
    unfold g
    rwa [← Scheme.Hom.comp_apply,galMap_fst]
  have hb a : (L a).RegOn (c.hom ⁻¹ᵁ U j) (b a) :=
    fun x hx => (reg i j (hy' a x hx)).pull _ _
  refine ⟨unitize t,U j,hy, ((regOn_prod fun a _ => hb a).pow d).congr
    (c.hom ⁻¹ᵁ U j).isOpen ?_⟩
  intro x hx
  have ut : IsUnit (t (c.hom x)) := by
    rw [← c.hom.isUnit_rawMap,eq,Pi.pow_apply,Finset.prod_apply]
    exact (IsUnit.prod_iff.mpr (fun a _ => ((g a).isUnit_rawMap _ x).mpr (unit i j _ (hy' a x hx)))).pow _
  rw [← eq,Scheme.Hom.rawMap_apply,Scheme.Hom.rawMap_apply,unitize_apply ut]

end Desc
end OAI.AlgebraicGeometry.FunctionFieldBSD.Mu
