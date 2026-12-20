module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.TBundle
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Translate

/-! # Translation frame for the tangent bundle. -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Lift

open Bundle AGp

attribute [local implicit_reducible] Tan AGp.mkPt

variable {k : Type} [Field k] {A : AGp (Sp k)}
variable {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
  {r : (Sp k).pt R} {s : (Sp k).pt S}

namespace AVtan

abbrev basis (A : AGp (Sp k)) : Module.Basis (Fin A.dim) k A.ratLie :=
  Module.finBasis k A.ratLie

abbrev coord (A : AGp (Sp k)) (r : (Sp k).pt R) :
    A.Lie r ≃ₗ[R] (Fin A.dim → R) := (extendBasis r (basis A)).equivFun

lemma coord_nat (φ : R →+* S) (e : r.map φ = s) (v : A.Lie r) (i : Fin A.dim) :
    coord A s (A.lieMap φ e v) i = φ (coord A r v i) := by
  induction show v ∈ Submodule.span R (Set.range (A.extend r)) by rw [span_extend]; trivial
      using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨w,rfl⟩ := hv
    subst s
    simp [coord]
  | zero => simp
  | add _ _ _ _ h g => simp only [map_add, Pi.add_apply, h, g]
  | smul _ _ _ h => simp only [map_smulₛₗ, RingHom.id_apply, Pi.smul_apply, h, smul_eq_mul, map_mul]

def triv (A : AGp (Sp k)) : (Tan A.alg.π).Hom (free _ (Fin A.dim)) where
  app x := ((translate (A.mkPt x rfl)).symm.trans (coord A _)).toLinearMap
  natural := by
    intro R S _ _ _ _ x y φ h v
    funext i
    let X := A.mkPt x rfl
    let Y := A.mkPt y rfl
    have e : (A.alg.π.pt x).map φ = A.alg.π.pt y := by rw [← Scheme.pt.pt_map,h]
    let u : TSpace X := v
    let w : TSpace Y := A.alg.π.tangentMap φ h v
    change coord A _ ((translate Y).symm w) i = φ (coord A _ ((translate X).symm u) i)
    rw [symm_translate Y w, symm_translate X u, ← coord_nat φ e, ← dlog_map]
    refine congrArg (fun z => coord A _ (A.dlog _ z) i) (AGp.pt.ext ?_)
    exact Scheme.Hom.tangentMap_dualPt (f := A.alg.π) φ h v

lemma trivIso (A : AGp (Sp k)) : (triv A).IsIso :=
  fun x => ((translate (A.mkPt x rfl)).symm.trans (coord A _)).bijective

lemma triv_eq {x : A.alg.X.pt R} (v : A.alg.π.Tangent x)
    (h : A.alg.π.pt x = r) :
    (triv A).app x v = coord A r ((translate (A.mkPt x h)).symm v) := by
  subst r; rfl

def form (A : AGp (Sp k)) (i : Fin A.dim) : (Tan A.alg.π).Hom (unit _) :=
  (proj i).comp (triv A)

variable {Z : SchFT k}

def traceForm (A : AGp (Sp k)) (i : Fin A.dim) (f : Z ⟶ A.alg) :
    (Tan Z.π).Hom (unit _) :=
  ((form A i).pull f.hom).comp (diff f.hom (𝟙 _) (by rw [f.over,Category.comp_id]))

lemma trace_eval (i : Fin A.dim) (f : Z ⟶ A.alg)
    {z : Z.X.pt R} (v : Z.π.Tangent z) :
    (traceForm A i f).app z v = coord A _
      (A.dlog (Z.π.pt z) (A.run f ⟨v.dualPt, v.pt_dualPt⟩)) i := by
  have e : A.alg.π.pt (f.hom.pt z) = Z.π.pt z := by rw [← Scheme.pt.pt_comp, f.over]
  let y := A.mkPt (f.hom.pt z) e
  let t : TSpace y := f.hom.relD f.over rfl v
  change (triv A).app (f.hom.pt z) t i = _
  rw [triv_eq _ e, symm_translate y t]
  refine congrArg (fun x => coord A _ (A.dlog _ x) i) (AGp.pt.ext ?_)
  exact Scheme.Hom.relD_dualPt ..

lemma trace_add (i : Fin A.dim) :
    traceForm A i A.addHom = traceForm A i (SFT.fst A.alg A.alg) +
      traceForm A i (SFT.snd A.alg A.alg) := by
  refine Bundle.Hom.ext fun z v => ?_
  rw [Bundle.Hom.add_app, LinearMap.add_apply,
    trace_eval, trace_eval, trace_eval, run_addHom, map_add, map_add]
  rfl

end AVtan
end OAI.AlgebraicGeometry.FunctionFieldBSD.Lift
