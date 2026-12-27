module

public import OAI.NumberTheory.BirchSwinnertonDyer.Affine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Retro.Shear
public import Mathlib.RingTheory.Etale.StandardEtale
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.StandardEtaleTopology
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ChartTopology
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.NilPullback

/-!
# Affine calculations for RET

* Monic separable root implies finite étale.
* `project` projection lemma. Proof: present standard étale as
  cut, shear, localize, compute new cut by universal property.
* `baseCoord`, `rootCoord`: topology of basic opens and monic covers.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Polynomial

namespace BSD.Plate.Retro

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

lemma adjoin_etale {F : R[X]} (hm : F.Monic) (hs : F.Separable) :
    Algebra.Etale R (AdjoinRoot F) := by
  obtain ⟨p,q,e⟩ := hs
  let P : StandardEtalePair R :=
    ⟨F,hm,1,q,p,0,by rw [pow_zero,mul_comm,mul_comm F,add_comm,e]⟩
  let j := P.equivAwayAdjoinRoot
  have h : IsUnit (AdjoinRoot.mk P.f P.g) := IsUnit.map _ isUnit_one
  exact Algebra.Etale.of_equiv (j.trans
    (((IsLocalization.atUnit _ (Localization.Away _) _ h).restrictScalars R).symm))

lemma adjoin_cover {F : R[X]} (hm : F.Monic) (hs : F.Separable) :
    (AdjoinRoot.of F).IsEtCover :=
  have := hm.finite_adjoinRoot
  have := adjoin_etale hm hs
  RingHom.IsEtCover.algebra_map (R := R) (S := AdjoinRoot F)

/-- Universal property of a cut f=0, g invertible. -/
structure Cut (i : R →+* S) (f g : R) : Prop where
  zero : i f = 0
  unit : IsUnit (i g)
  lift {T : Type} [CommRing T] (x : R →+* T) : x f = 0 → IsUnit (x g) → ∃ y, RingHom.comp y i = x
  ext {T : Type} [CommRing T] {y z : S →+* T} : y.comp i = z.comp i → y = z

lemma standard_cut [Algebra R S] (P : StandardEtalePresentation R S) :
    Cut (aeval P.x).toRingHom P.f P.g where
  zero := P.hasMap.1
  unit := P.hasMap.2
  lift {T} _ x h u := by
    let := (x.comp C).toAlgebra
    have ex : (aeval (x X)).toRingHom = x := by
      apply ringHom_ext
      · intro r; exact aeval_C _ _
      · exact aeval_X _
    let y := (P.lift (x X) ⟨(DFunLike.congr_fun ex _).trans h, (DFunLike.congr_fun ex _).symm ▸ u⟩).comp
      P.equivRing.toAlgHom
    refine ⟨y.toRingHom, ringHom_ext (fun r => ?_) ?_⟩
    · change y (aeval _ _) = _
      rw [aeval_C]
      exact y.commutes _
    · change y (aeval _ _) = _
      simp [y]
  ext {T} _ y z e := by
    let := (y.comp (algebraMap R S)).toAlgebra
    let y' : S →ₐ[R] T := ⟨y,fun _ => rfl⟩
    have hz (r : R) : z (algebraMap R S r) = y (algebraMap R S r) := by
      simpa using DFunLike.congr_fun e.symm (C r)
    let z' : S →ₐ[R] T := ⟨z,hz⟩
    have h : y P.x = z P.x := by simpa using DFunLike.congr_fun e X
    exact congrArg AlgHom.toRingHom (show y' = z' from P.hom_ext h)

lemma Cut.change {i : R →+* S} {f g : R} (h : Cut i f g) (e : R ≃+* T) :
    Cut (i.comp e.symm.toRingHom) (e f) (e g) where
  zero := by simpa using h.zero
  unit := by simpa using h.unit
  lift x a b := by
    obtain ⟨y,hy⟩ := h.lift (x.comp e.toRingHom) a b
    refine ⟨y,?_⟩
    rw [← RingHom.comp_assoc,hy]; ext; simp
  ext he := h.ext ((RingHom.cancel_right (f := e.symm.toRingHom) e.symm.surjective).mp he)

lemma Cut.localize {i : R →+* S} {f g F G : R} (h : Cut i f g) (d : R)
    (e : ∀ {U : Type} [CommRing U] (x : R →+* U),
      x f = 0 ∧ IsUnit (x g) ∧ IsUnit (x d) ↔ x F = 0 ∧ IsUnit (x G)) :
    Cut ((algebraMap S (Localization.Away (i d))).comp i) F G := by
  let j := algebraMap S (Localization.Away (i d))
  obtain ⟨a,b⟩ := (e (j.comp i)).mp
    ⟨by rw [RingHom.comp_apply,h.zero,map_zero],h.unit.map j,
      IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (i d)) (i d)⟩
  refine ⟨a,b,fun x hx hx' => ?_,fun he => IsLocalization.ringHom_ext (.powers (i d)) (h.ext he)⟩
  obtain ⟨c,d',u⟩ := (e x).mpr ⟨hx,hx'⟩
  obtain ⟨y,rfl⟩ := h.lift x c d'
  change IsUnit (y (i d)) at u
  exact ⟨IsLocalization.Away.lift _ u,
    DFunLike.ext _ _ fun _ => IsLocalization.Away.lift_eq _ u _⟩

lemma Cut.iso {i : R →+* S} {j : R →+* T} {f g : R}
    (h : Cut i f g) (h' : Cut j f g) :
    ∃ e : S →+* T, e.comp i = j ∧ e.IsEtCover := by
  obtain ⟨u,hu⟩ := h.lift j h'.zero h'.unit
  obtain ⟨v,hv⟩ := h'.lift i h.zero h.unit
  have a : v.comp u = RingHom.id S := h.ext (by rw [RingHom.comp_assoc,hu,hv]; rfl)
  have b : u.comp v = RingHom.id T := h'.ext (by rw [RingHom.comp_assoc,hv,hu]; rfl)
  have hi : Function.LeftInverse v u := DFunLike.congr_fun a
  have hs : Function.RightInverse v u := DFunLike.congr_fun b
  exact ⟨u,hu,.of_surjective _ hs.surjective,.of_bijective ⟨hi.injective,hs.surjective⟩⟩

lemma eval₂_self (x : R[X] →+* S) (F : R[X]) :
    eval₂ (x.comp C) (x X) F = x F := by
  have e : eval₂RingHom (x.comp C) (x X) = x := by
    apply ringHom_ext <;> simp
  exact DFunLike.congr_fun e F

lemma away_adjoin_cut (F : R[X]) (d : R) [Algebra R S] [IsLocalization.Away d S] :
    let a := algebraMap R S
    let P := F.map a
    Cut (eval₂RingHom ((AdjoinRoot.of P).comp a) (AdjoinRoot.root P)) F (C d) := by
  intro a P
  constructor
  · exact (eval₂_map a _ _).symm.trans (AdjoinRoot.eval₂_root P)
  · simpa using (IsLocalization.Away.algebraMap_isUnit (S := S) d).map (AdjoinRoot.of P)
  · intro T _ x hx hd
    change IsUnit ((x.comp C) d) at hd
    let y : S →+* T := IsLocalization.Away.lift d hd
    have e : y.comp a = x.comp C := DFunLike.ext _ _ (IsLocalization.Away.lift_eq d hd)
    have hy : eval₂ y (x X) P = 0 := by rw [eval₂_map,e,eval₂_self,hx]
    refine ⟨AdjoinRoot.lift y (x X) hy, ?_⟩
    apply ringHom_ext
    · intro r
      simpa using DFunLike.congr_fun e r
    · simp
  · intro T _ y z e
    apply AdjoinRoot.ringHom_ext
    · apply IsLocalization.ringHom_ext (.powers d)
      exact DFunLike.ext _ _ fun r => by simpa using DFunLike.congr_fun e (C r)
    · simpa using DFunLike.congr_fun e X

lemma Cut.cover {i : R[X] →+* S} {F : R[X]} {d : R} (h : Cut i F (C d))
    (hm : F.Monic)
    (hs : ∀ {T : Type} [CommRing T] (ψ : R →+* T), IsUnit (ψ d) → (F.map ψ).Separable) :
    ∃ p : Localization.Away d →+* S,
      p.IsEtCover ∧ p.comp (algebraMap R _) = i.comp C := by
  let a := algebraMap R (Localization.Away d)
  obtain ⟨u,hu,hc⟩ := (away_adjoin_cut (S := Localization.Away d) F d).iso h
  refine ⟨_, hc.comp (adjoin_cover (hm.map a) (hs a (IsLocalization.Away.algebraMap_isUnit d))), ?_⟩
  exact DFunLike.ext _ _ fun r => by simpa using DFunLike.congr_fun hu (C r)

def GoodCut (d : R) (P G : R[X]) : Prop :=
  ∀ {T : Type} [CommRing T] (ψ : R →+* T), IsUnit (ψ d) →
    (P.map ψ).Separable ∧ IsCoprime (P.map ψ) (G.map ψ)

lemma GoodCut.mono {d d' : R} {P G : R[X]} (h : GoodCut d P G) (e : d ∣ d') :
    GoodCut d' P G :=
  fun _ u => h _ (isUnit_of_dvd_unit (map_dvd _ e) u)

lemma GoodCut.unit {P G : R[X]} {d : R} (h : GoodCut d P G)
    (x : R[X] →+* S) (hd : IsUnit (x (C d))) (e : x P = 0) : IsUnit (x G) := by
  have c := (h (x.comp C) hd).2.map (evalRingHom (x X))
  rw [coe_evalRingHom,eval_map,eval_map,eval₂_self,eval₂_self,e] at c
  obtain ⟨_,q,hq⟩ := c
  exact IsUnit.of_mul_eq_one q (by rw [mul_comm]; simpa using hq)

lemma Cut.refine {i : R[X] →+* S} {F U g P : R[X]} {d : R}
    (h : Cut i (F * U) g) (ha : Associated F P) (hg : GoodCut d P (U * g)) :
    Cut ((algebraMap S (Localization.Away (i (U * C d)))).comp i) P (C d) := by
  apply h.localize
  intro T _ x
  rw [map_mul,map_mul,IsUnit.mul_iff]
  constructor
  · rintro ⟨e,-,u,v⟩
    exact ⟨(ha.map x).eq_zero_iff.mp (u.mul_left_eq_zero.mp e),v⟩
  · rintro ⟨e,v⟩
    have u := hg.unit x v e
    rw [map_mul,IsUnit.mul_iff] at u
    exact ⟨u.1.mul_left_eq_zero.mpr ((ha.map x).eq_zero_iff.mpr e),u.2,u.1,v⟩

variable {k : Type} [Field k] {ι : Type}
local notation "A" => MvPolynomial ι k
local notation "B" => Polynomial (MvPolynomial ι k)
local notation "𝕔" => MvPolynomial.C
local notation "𝕩" => MvPolynomial.X


lemma Cut.project [CharZero k] {i : B →+* S} {f g : B} (h : Cut i f g)
    (x : S →+* k) (hc : ∀ r, x (i (C (𝕔 r))) = r)
    (hd : x (i (derivative f)) ≠ 0) :
    ∃ c : A, MvPolynomial.eval 0 c ≠ 0 ∧
      ∀ d : A, c ∣ d → MvPolynomial.eval 0 d ≠ 0 →
        ∃ (s : S) (p : Localization.Away d →+* Localization.Away s),
          x s ≠ 0 ∧ p.IsEtCover ∧ ∀ r,
            p (algebraMap A _ (𝕔 r)) = algebraMap S _ (i (C (𝕔 r))) := by
  let a : ι → k := fun j => x (i (C (𝕩 j)))
  let b := x (i X)
  have e : atPair a b = x.comp i := by
    apply bi_ext <;> simp [atPair,a,b,hc]
  obtain ⟨F,U,rfl,hF,t⟩ := shearInput_of_simple (a := a) (b := b) f g
    (by rw [e,RingHom.comp_apply,h.zero,map_zero]) (by rw [e]; exact hd)
    (by rw [e]; exact (h.unit.map x).ne_zero)
  obtain ⟨v,P,c,hP,hm,hc₀,hg⟩ := t.exists_good
  refine ⟨c,hc₀,fun d dvd d₀ => ?_⟩
  let E := shear a b v
  let j := i.comp E.symm.toRingHom
  have hj : Cut j (E F * E U) (E g) := by rw [← map_mul]; exact h.change E
  have good : GoodCut d P (E U * E g) := by rw [← map_mul]; exact GoodCut.mono hg dvd
  obtain ⟨p,hp,ep⟩ := (hj.refine hP good).cover hm (fun ψ u => (good ψ u).1)
  refine ⟨_,p,?_,hp,fun r => ?_⟩
  · have ex (H : B) : x (j H) = atPair 0 0 H := by
      obtain ⟨G,rfl⟩ := E.surjective H
      change x (i (E.symm (E G))) = _
      rw [RingEquiv.symm_apply_apply,shear_atPair,e]
      rfl
    rw [ex,map_mul,shear_atPair]
    exact mul_ne_zero
      (fun e => t.nonzero (by rw [map_mul,e,zero_mul]))
      (by simpa [atPair] using d₀)
  · rw [← RingHom.comp_apply,ep]
    change algebraMap S _ (i (E.symm _)) = _
    rw [show E.symm (C (𝕔 r)) = C (𝕔 r) from E.symm_apply_eq.mpr (shear_C _ _ _ _).symm]

open CategoryTheory AlgebraicGeometry BSD Common Sch

abbrev baseMap (d : A) : k →+* Localization.Away d :=
  (algebraMap A _).comp 𝕔

/-- Basic open in affine space. -/
abbrev base (d : A) : Sch k := spec (baseMap d)

variable {Z : Sch k}

private lemma standard_chart [Smooth Z.scheme.hom] (x : Z.pt (.id k)) :
    ∃ (c : Z.AffChart) (n : ℕ) (j : MvPolynomial (Fin n) k →+* c.S),
      c.contains x ∧ j.comp 𝕔 = c.a ∧ Sch.StandardEtale j := by
  obtain ⟨c,n,v,hx,he⟩ := Z.exists_etale_chart x
  obtain ⟨s,hs,h⟩ := Sch.exists_standardEtale _ ((c.etale_toAffine_iff v).mp he) (c.lift hx)
  refine ⟨c.away s,n,_,(c.contains_away_iff _ hx).mpr hs,?_,h⟩
  change _ = (algebraMap c.S (Localization.Away s)).comp c.a
  ext; simp

/-- Projection lemma. Every rational point has a neighborhood finite étale
over a basic open of affine space. Moreover this basic open can be any smaller
one through the origin. -/
theorem project [CharZero k] [Smooth Z.scheme.hom] (x : Z.pt (.id k)) :
    ∃ (n : ℕ) (c : MvPolynomial (Fin n) k), MvPolynomial.eval 0 c ≠ 0 ∧
      ∀ d, c ∣ d → MvPolynomial.eval 0 d ≠ 0 →
        ∃ (u : Z.AffChart) (p : spec u.a ⟶ base d), u.contains x ∧ p.IsEtCover := by
  obtain ⟨u,n,j,hx,hj,h⟩ := standard_chart x
  let := j.toAlgebra
  change Algebra.IsStandardEtale _ _ at h
  obtain ⟨⟨P⟩⟩ := h
  have a (r : k) : (aeval P.x).toRingHom (C (𝕔 r : MvPolynomial (Fin n) k)) = u.a r :=
    (aeval_C _ _).trans (DFunLike.congr_fun hj r)
  obtain ⟨c,hc,hp⟩ := (standard_cut P).project (u.lift hx)
    (fun r => by rw [a]; exact DFunLike.congr_fun (u.lift_a hx) r)
    ((P.hasMap.isUnit_derivative_f.map (u.lift hx)).ne_zero)
  refine ⟨n,c,hc,fun d dvd hd => ?_⟩
  obtain ⟨s,p,hs,g,e⟩ := hp d dvd hd
  have w : p.comp (baseMap d) = (u.away s).a :=
    DFunLike.ext _ _ fun r => (e r).trans (congrArg (algebraMap u.S (Localization.Away s)) (a r))
  exact ⟨_,specMap p w,(u.contains_away_iff _ hx).mpr (isUnit_iff_ne_zero.mpr hs),
    (isEtCover_specMap _ _).mpr g⟩

end BSD.Plate.Retro

open CategoryTheory AlgebraicGeometry
open BSD Common Plate
open scoped Analytic

open Sch Polynomial Topology
namespace BSD.Plate.Retro

variable {k : Type} [Field k]
variable {R S : Type} [CommRing R] [CommRing S]
variable {M : Type} [TopologicalSpace M]

section Loc
variable (a : k →+* R) (d : R)

abbrev loc : Sch k := spec ((algebraMap R (Localization.Away d)).comp a)

def locProj : loc a d ⟶ spec a := specMap (algebraMap R _) rfl

instance : IsOpenImmersion (locProj a d).scheme.left :=
  (prop_specMap (@IsOpenImmersion) _).mpr (IsOpenImmersion.of_isLocalization d)

lemma emb_locProj (σ : k →+* ℂ) : IsOpenEmbedding ((locProj a d).app σ) :=
  (locProj a d).isOpenEmbedding_app σ

lemma range_locProj (σ : k →+* S) (x : (spec a).pt σ) :
    x ∈ Set.range ((locProj a d).app σ) ↔ IsUnit (x.1 d) := by
  constructor
  · rintro ⟨z,rfl⟩
    exact (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away d) d).map z.1
  · intro h
    let y : Localization.Away d →+* S := IsLocalization.Away.lift d h
    have e : y.comp (algebraMap R _) = x.1 := DFunLike.ext _ _ (IsLocalization.Away.lift_eq d h)
    exact ⟨⟨y,(congrArg (·.comp a) e).trans x.2⟩,Subtype.ext e⟩

end Loc

section Root
variable (a : k →+* R) (P : R[X]) (σ : k →+* ℂ)

abbrev rootSpace : Sch k := spec ((AdjoinRoot.of P).comp a)

abbrev rootProj : rootSpace a P ⟶ spec a := specMap (AdjoinRoot.of P) rfl

lemma rootProj_cover (hm : P.Monic) (hs : P.Separable) : (rootProj a P).IsEtCover :=
  (isEtCover_specMap _ _).mpr (adjoin_cover hm hs)

def rootCoord (x : (rootSpace a P).pt σ) : ℂ := x.1 (AdjoinRoot.root P)
lemma continuous_rootCoord : Continuous (rootCoord a P σ) := continuous_spec _

lemma root_ext {x y : (rootSpace a P).pt σ}
    (h : (rootProj a P).app σ x = (rootProj a P).app σ y)
    (e : rootCoord a P σ x = rootCoord a P σ y) : x = y :=
  Subtype.ext (AdjoinRoot.ringHom_ext (congrArg Subtype.val h) e)

lemma root_exists (x : (spec a).pt σ) (t : ℂ) :
    (∃ y, (rootProj a P).app σ y = x ∧ rootCoord a P σ y = t) ↔
      eval t (P.map x.1) = 0 := by
  rw [eval_map]
  constructor
  · rintro ⟨y,rfl,rfl⟩
    change eval₂ (y.1.comp (AdjoinRoot.of P)) (y.1 _) _ = 0
    rw [← hom_eval₂,AdjoinRoot.eval₂_root,map_zero]
  · intro h
    have e : (AdjoinRoot.lift x.1 t h).comp (AdjoinRoot.of P) = x.1 := by ext; simp
    refine ⟨⟨_, (congrArg (·.comp a) e).trans x.2⟩,Subtype.ext e,?_⟩
    exact AdjoinRoot.lift_root h

lemma root_continuous (x : M → (rootSpace a P).pt σ)
    (h : Continuous ((rootProj a P).app σ ∘ x))
    (g : Continuous (rootCoord a P σ ∘ x)) : Continuous x := by
  apply continuous_spec_iff.mpr
  intro z
  obtain ⟨F,rfl⟩ := AdjoinRoot.mk_surjective z
  induction F using Polynomial.induction_on with
  | C r => exact continuous_spec_iff.mp h r
  | add _ _ a b => simp only [map_add]; exact a.add b
  | monomial _ _ ih =>
    rw [pow_succ, ← mul_assoc]
    simp only [map_mul] at ih ⊢
    exact ih.mul g

end Root

def polyHomeo (a : k →+* R) (σ : k →+* ℂ) :
    (spec (C.comp a)).pt σ ≃ₜ (spec a).pt σ × ℂ where
  toFun y := (⟨y.1.comp C,y.2⟩,y.1 X)
  invFun z := ⟨eval₂RingHom z.1.1 z.2, by ext s; simpa using DFunLike.congr_fun z.1.2 s⟩
  left_inv y := Subtype.ext (DFunLike.ext _ _ (eval₂_self y.1))
  right_inv z := Prod.ext (Subtype.ext (by ext; simp)) (by simp)
  continuous_toFun := Continuous.prodMk
    (continuous_spec_iff.mpr fun r => continuous_spec (C r)) (continuous_spec _)
  continuous_invFun := by
    apply continuous_spec_iff.mpr
    intro F
    change Continuous fun z : (spec a).pt σ × ℂ => eval₂ _ _ _
    induction F using Polynomial.induction_on with
    | C r =>
      simp only [eval₂_C]
      exact (continuous_spec _).comp continuous_fst
    | add _ _ a b => simp only [eval₂_add]; exact a.add b
    | monomial _ _ ih =>
      rw [pow_succ, ← mul_assoc]
      simp only [eval₂_mul,eval₂_X] at ih ⊢
      exact ih.mul continuous_snd

lemma emb_specMap_equiv {a : k →+* R} {b : k →+* S} (e : R ≃+* S)
    (h : e.toRingHom.comp a = b) (σ : k →+* ℂ) :
    IsOpenEmbedding ((specMap e.toRingHom h).app σ) ∧ Function.Surjective ((specMap e.toRingHom h).app σ) := by
  have := (isIso_specMap_iff h).mpr e.bijective
  let E := isoPtHomeo (asIso (specMap e.toRingHom h)) σ
  exact ⟨E.isOpenEmbedding,E.surjective⟩

variable {ι : Type}
local notation "A" => MvPolynomial ι k

lemma continuous_eval_mv (σ : k →+* ℂ) (F : A) :
    Continuous fun x => MvPolynomial.eval₂Hom σ x F := by
  induction F using MvPolynomial.induction_on with
  | C => simp [continuous_const]
  | add _ _ a b => simp only [map_add]; exact a.add b
  | mul_X _ i a => simp only [map_mul,MvPolynomial.eval₂Hom_X']; exact a.mul (continuous_apply i)

def mvHomeo (ι : Type) (σ : k →+* ℂ) :
    (spec (MvPolynomial.C (σ := ι))).pt σ ≃ₜ (ι → ℂ) where
  toFun x i := x.1 (MvPolynomial.X i)
  invFun z := ⟨MvPolynomial.eval₂Hom σ z, by ext; simp⟩
  left_inv x := Subtype.ext (MvPolynomial.ringHom_ext
    (fun r => by simpa using DFunLike.congr_fun x.2.symm r) (by simp))
  right_inv z := funext fun i => by simp
  continuous_toFun := continuous_pi fun _ => continuous_spec _
  continuous_invFun := continuous_spec_iff.mpr (continuous_eval_mv σ)

def baseCoord (d : A) (σ : k →+* ℂ) : (base d).pt σ → (ι → ℂ) :=
  mvHomeo ι σ ∘ (locProj _ d).app σ

lemma emb_baseCoord (d : A) (σ : k →+* ℂ) : IsOpenEmbedding (baseCoord d σ) :=
  (mvHomeo _ _).isOpenEmbedding.comp (emb_locProj _ _ _)

lemma range_baseCoord (d : A) (σ : k →+* ℂ) (x : ι → ℂ) :
    x ∈ Set.range (baseCoord d σ) ↔ MvPolynomial.eval₂Hom σ x d ≠ 0 := by
  rw [← isUnit_iff_ne_zero]
  change _ ↔ IsUnit (((mvHomeo ι σ).symm x).1 d)
  rw [← range_locProj]
  exact exists_congr fun y => (mvHomeo ι σ).toEquiv.eq_symm_apply.symm

lemma eval_baseCoord (d : A) (σ : k →+* ℂ) (x : (base d).pt σ) (F : A) :
    MvPolynomial.eval₂Hom σ (baseCoord d σ x) F = x.1 (algebraMap A _ F) :=
  DFunLike.congr_fun
    (congrArg Subtype.val ((mvHomeo _ _).symm_apply_apply ((locProj _ d).app σ x))) F

lemma smooth_base [Finite ι] (d : A) : Smooth (base d).scheme.hom :=
  (smooth_spec_hom _).mpr <|
    (RingHom.smooth_algebraMap.mpr ({} : Algebra.Smooth k A)).comp
      (RingHom.etale_algebraMap.mpr (Algebra.Etale.of_isLocalizationAway d)).smooth_ET

lemma affine_spec (a : k →+* R) : IsAffine (spec a).scheme.left :=
  have := isAffineHom_spec_hom a
  isAffine_of_isAffineHom (spec a).scheme.hom

lemma qc_spec (a : k →+* R) : QuasiCompact (spec a).scheme.hom :=
  have := isAffineHom_spec_hom a
  inferInstance

lemma connected_base {d : A} (hd : d ≠ 0) : ConnectedSpace (base d).scheme.left := by
  have : IsDomain (Localization.Away d) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors _
      (show Submonoid.powers d ≤ nonZeroDivisors A from
        Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hd))
  exact (specModelHomeo (baseMap d)).connectedSpace_iff.mp inferInstance

end BSD.Plate.Retro

end OAI.NumberTheory.BirchSwinnertonDyer
