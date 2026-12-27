module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.OneTwist.Track
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.PolarizationIsogeny
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Res
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.TwistSpec
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TwistAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FrobOps

/-!
# Line mode
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.OneTwist

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open scoped Classical RepNotation
open _root_.Representation Representation Function Module

open BSD BSD.Common Abelian Filter
namespace Lines

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  (A : AV K) (χ : GalAbs K →* ℂ) (q : Nat.Primes) [Algebra ℚ_[q] ℂ]

lemma embed (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
    (h : ∀ g, χ (GalAbs.restrict i g) = 1) :
    ∃ f : (A.ρVC q).twist χ →ᵣ ((A.bc (algebraMap K L)).res K).ρVC q, Injective f := by
  let B := A.bc (algebraMap K L)
  let r := (GalAbs.restrict i).toMonoidHom
  let e := A.resVpC q i
  let u : pull r ((A.ρVC q).twist χ) →ᵣ B.ρVC q :=
    .ofLinearMap e.toLinearEquiv.toLinearMap (fun g x => by
      change e (((A.ρVC q).twist χ) (GalAbs.restrict i g) x) = _
      rw [twist_apply, h, one_smul]
      exact e.comm g x)
  let m := (coindReciprocity _ _ _).symm u
  let w := (B.resCoindVpC q i).symm
  refine ⟨w.toIntertwiningMap.comp m, fun x y eq => ?_⟩
  have k : m x = m y := w.toLinearEquiv.injective eq
  have k1 := congrFun (congrArg Subtype.val k) 1
  change e (((A.ρVC q).twist χ) 1 x) = e (((A.ρVC q).twist χ) 1 y) at k1
  rw [map_one] at k1
  exact e.toLinearEquiv.injective k1

lemma host (h : IsOpen (SetLike.coe χ.ker)) :
    ∃ Y : AV K, ∀ (q : Nat.Primes) [Algebra ℚ_[q] ℂ],
      ∃ f : (A.ρVC q).twist χ →ᵣ Y.ρVC q, Injective f := by
  obtain ⟨F,p⟩ := GalAbs.exists_quotient_ker_subset (h.mem_nhds χ.ker.one_mem)
  let : NumberField F := NumberField.of_module_finite K _
  let i : AlgebraicClosure K →ₐ[K] AlgebraicClosure F := IsAlgClosed.lift
  refine ⟨_, fun q _ => embed A χ q i (fun g => p ?_)⟩
  let j := GalAbs.embedding i
  rw [GalAbs.quotient_ker_eq F.val j]
  exact AlgEquiv.ext fun x => j.injective
    ((GalAbs.quotient_apply j _ x).trans (GalAbs.restrict_embedding i _ x))

omit [NumberField K] in
lemma line_open (h : IsOpen (SetLike.coe χ.ker)) :
    IsOpen (SetLike.coe (twistLine χ).ker) := by
  refine Subgroup.isOpen_of_mem_nhds _ (mem_of_superset (h.mem_nhds χ.ker.one_mem) ?_)
  intro g (hg : χ g = 1)
  change (twistLine χ) g = 1
  rw [twistLine, MonoidHom.comp_apply, hg, map_one]

section
open scoped TensorProduct

omit [NumberField K]

def line_iso {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GalAbs K) V) :
    (ρ.tprod (twistLine χ)) ≃ᵣ ρ.twist χ :=
  .ofLinearEquiv (TensorProduct.rid ℂ V) (by
    intro g x
    induction x with
    | add _ _ a b => rw [map_add, map_add, a, b, map_add, map_add]
    | tmul x z =>
      simp
      change (χ g * z) • _ = _
      rw [mul_comm, mul_smul])

end

variable [Places K]

lemma compatible (h : IsOpen (SetLike.coe χ.ker)) (v) (ne : q ≠ v.p) :
    A.twistEuler 1 (twistLine χ) v = frobPoly true ((A.ρVC q).twist χ) v := by
  obtain ⟨_,isog⟩ := A.isogenous_dual
  let e := (line_iso χ (A.dual.ρVC q)).trans ((isog.equivVpC q).symm.twistEquiv χ)
  rw [A.twistEuler_one_eq_frobPoly (line_open χ h) v q ne]
  exact frobPoly_equiv _ e _

lemma send (i : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K) (Y : AV K)
    (h : IsOpen (SetLike.coe χ.ker))
    (inj : ∃ f : (A.ρVC q).twist χ →ᵣ Y.ρVC q, Injective f) :
    Signal (Y.res ℚ) ((A.twistEuler 1 (twistLine χ)).induce ℚ) q
      (coind (GalAbs.restrict i).toMonoidHom ((A.ρVC q).twist χ)) where
  embed := by
    obtain ⟨f,hf⟩ := inj
    let e := (Y.resCoindVpC q i).symm
    refine ⟨e.toIntertwiningMap.comp (coindMap _ f), fun x y eq => ?_⟩
    have k := e.toLinearEquiv.injective eq
    exact Subtype.ext (funext fun g => hf (congrFun (congrArg Subtype.val k) g))
  compatible v ne := by
    rw [frobPoly_coind]
    refine Finset.prod_congr rfl fun w _ => congrArg _ (compatible A χ q h _ ?_)
    rw [← w.val.p_below ℚ, w.property]; exact ne

end Lines

namespace Color

variable {H : Type} [Group H]

def line (ℓ : Nat.Primes) (χ : H →* ℂ) : Color ℓ .line H where
  S := Unit
  base := ()
  card := by simp [width]
  perm := 1
  orbit _ := ⟨1,rfl⟩
  weight := χ
  plain := by simp

variable (ℓ : Nat.Primes) (χ : H →* ℂ)

lemma realizes_line : (line ℓ χ).Realizes χ := ⟨fun _ => rfl, by simp⟩

variable {V : Type} [AddCommGroup V] [Module ℂ V]

def amp_line (ρ : Representation ℂ H V) : (line ℓ χ).amp ρ ≃ᵣ ρ.twist χ := by
  let c := line ℓ χ
  let f : c.Arr V ≃ₗ[ℂ] V :=
    { c.eval c.base with
      invFun := fun v => ⟨fun _ => v, by intro h; cases h⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact .ofLinearEquiv f (fun g x => c.at_amp ρ g x c.base)

end Color

variable {K L : Base} [NumberField K] [NumberField L]
  (A : AV K) (B : AV L) (χ : ArtChar K) (ψ : ArtChar L)

lemma twist_expr [Places K] :
    twist A.spec χ = ofCovariant (A.twistEuler 1 (twistLine χ.localWt)) := by
  have h := BSD.P7.isTwist_iff A _ (Lines.line_open _ (wt_open χ))
  exact (h _).mp (Classical.epsilon_spec ⟨_,(h _).mpr rfl⟩)

lemma twist_ok : TwistProductOk A.spec χ := by
  let := Places.canonical K
  have o := Lines.line_open _ (wt_open χ)
  constructor
  · intro D
    rw [twist_expr]
    exact BSD.P7.isTwist_iff A _ o D
  · rw [twist_expr]
    exact converges_ofCovariant _ (A.twistEuler_good .one o)

variable (ℓ : Nat.Primes)

lemma line_track :
    Track A (Color.line ℓ χ.localWt) (twist A.spec χ) where
  perm := Subgroup.isOpen_of_mem_nhds _ (g := 1) (Eventually.of_forall fun _ => rfl)
  weight := wt_open χ
  mon := by
    let := Places.canonical K
    have o := wt_open χ
    rw [twist_expr]
    obtain ⟨Y,y⟩ := Lines.host A _ o
    apply monitor _ (A.twistEuler_good .one (Lines.line_open _ o)) (Y.res ℚ)
    exact Eventually.of_forall fun q _ =>
      (Lines.send A _ q ((axis K).restrictScalars ℚ).toAlgHom Y o (y q)).change
        ((Color.amp_line ℓ _ (A.ρVC q)).coindEquiv (port K))

lemma line_answer (c : G) :
    Via A B χ (Color.line ℓ ψ.localWt) c ↔ LineAnswer A.spec B.spec χ ψ c := by
  apply via_iff
  intro al p
  constructor
  · intro r h
    obtain ⟨g,e,k⟩ := restrict_eq χ p h
    refine ⟨g,e,?_⟩
    rw [← k, ← r.line rfl]
    exact (wt_on ψ h).symm
  · intro ans
    suffices restrict χ p = ψ.localWt by rw [this]; exact Color.realizes_line _ _
    refine MonoidHom.ext fun h => ?_
    obtain ⟨h,rfl⟩ := (galAxis L).surjective h

    obtain ⟨g,e,k⟩ := ans h
    obtain ⟨g',e',k'⟩ := restrict_eq χ p h
    rw [k', wt_on, k, show g = g' from Subtype.ext (e.trans e'.symm)]

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.OneTwist
