module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.CoverageDimension
public import OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison.Projective
public import OAI.AlgebraicGeometry.FunctionFieldBSD.BirchSwinnertonDyer
public import OAI.ArithmeticGeometry.FunctionField.BirchSwinnertonDyer
public import OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison.LineBundles


@[expose] public section
noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison
open OAI.ArithmeticGeometry.FunctionField

/-- The curve for BSD statements. -/
def curve (B : Base) : Curve where
  k := B.k
  X := B.X
  π := B.π
  smooth := inferInstanceAs (Smooth B.π)
  projective := by
    obtain ⟨ι,hι,e⟩ := B.projective.embedding
    rw [PSpace.eq_proj] at e
    exact ⟨ι,hι,e⟩
  connected := B.geomConn
  dim := by
    rw [← B.X.topologicalKrullDim_eq,
      ← B.π.rdim_eq_dim (genericPoint B.X), B.rdim, Nat.cast_one]

lemma curve_surjective : Function.Surjective curve := by
  intro C
  have sm : Smooth (Y := Sp C.k) C.π := C.smooth
  have gc : GeometricallyConnected C.π := C.connected
  have cc := GeometricallyConnected.connectedSpace_of_subsingleton C.π
  have dim : SmoothOfRelativeDimension 1 (Y := Sp C.k) C.π := by
    refine Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mpr ⟨sm, fun x => ?_⟩
    have e := Scheme.Hom.rdim_eq_dim (k := C.k) C.π x
    rw [C.X.topologicalKrullDim_eq, C.dim] at e
    exact_mod_cast e
  exact ⟨{ k := C.k, X := C.X, p := ringChar C.k, π := C.π,
           smoothDim := dim, geomConn := gc, projective := isProjective C.projective }, rfl⟩

variable (B : Base)

def places : (curve B).Place ≃ B.V where
  toFun v := ⟨v.x, v.closed⟩
  invFun v := ⟨v.x, v.closed⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {k : Type} [Field k] {A D : AGp (Sp k)}

/-- The abelian variety for BSD statements. -/
def av (hA : A.AbVar) : AV k where
  obj := A.over
  proper := hA.proper
  geom := hA.toGood.geomIntegral

lemma av_surjective [TheoremA] (X : AV k) :
    ∃ (A : AGp (Sp k)) (hA : A.AbVar), av hA = X := by
  obtain ⟨X,g,p,i⟩ := X
  obtain ⟨A,hA,rfl,rfl⟩ := TheoremA.coverage k X
  exact ⟨A,hA,rfl⟩

instance generic : (curve B).Generic where
  integral := inferInstanceAs (IsIntegral B.X)
  noetherian := inferInstanceAs (IsLocallyNoetherian B.X)
  codim v := (places B v).coheight
  finite v := inferInstanceAs (Finite (places B v).k)
  K := B.K
  η := B.η.hom
  incl v := (places B v).incl

lemma generic_eq : generic B = (curve B).canonical := rfl

open IsLocalRing

private theorem complete_O (v : B.V) :
    ∃ e : AdicCompletion (maximalIdeal v.O) v.O ≃+* v.Ô,
      ∀ a : v.O, e (algebraMap _ _ a) = v.completion a :=
  ⟨RingEquiv.refl _, fun _ => rfl⟩

private structure Input (A : Type) [CommRing A] where
  R : Type
  [ring : CommRing R]
  [isLocal : IsLocalRing R]
  i : R →+* A

attribute [instance] Input.ring Input.isLocal

private def Good {A : Type} [CommRing A] (d : Input A) : Prop :=
  ∃ e : AdicCompletion (maximalIdeal d.R) d.R ≃+* A,
    ∀ a : d.R, e (algebraMap _ _ a) = d.i a

variable (v : (curve B).Place)

theorem complete_stalk :
    ∃ e : AdicCompletion (maximalIdeal v.stalk) v.stalk ≃+* (places B v).Ô,
      ∀ a : v.stalk, e (algebraMap _ _ a) = (places B v).completion a := by
  change Good (A := (places B v).Ô) { R := v.stalk, i := (places B v).completion }
  have h : Good { R := (places B v).O, i := (places B v).completion } := complete_O B (places B v)
  exact h

instance : (curve B).Completions where
  Ohat v := (places B v).Ô
  domain _ := inferInstance
  completeIso v := (complete_stalk B v).choose
  Kv v := (places B v).K
  fraction _ := inferInstance
  localization v := (places B v).loc
  compatible v a := by
    rw [(complete_stalk B v).choose_spec]
    exact DFunLike.congr_fun (places B v).loc_incl a

end OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison
