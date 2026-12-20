module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.MatrixLift
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.Tangent
/-!
# Coordinates for a direct summand
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function


namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal

open AGp OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer DualNumber

variable {p : ℕ} {T D S : Type} [CommRing T] [CommRing D] [CommRing S]
  {X Y : Base p}

structure Summand (X Y : Base p) where
  H : Initial Y
  test : WTest p X.R
  σ : Y.R →+* X.R
  i : Arrow X Y (.id X.R) σ
  r : Arrow Y X σ (.id X.R)
  ri : r.comp i = .id _ _

/-- Matrix induces the given arrow on tangent spaces modulo p. -/
def Fits {s : X.R →+* T} {t : Y.R →+* T} (A : Matrix Y.Idx X.Idx T)
    (f : Arrow X Y s t) : Prop :=
  ∀ {S : Type} [CommRing S] (φ : T →+* S) (z : (p : S) = 0)
    {a : X.K →+* S} {b : Y.K →+* S}
    (e : φ.comp s = a.comp X.π) (d : φ.comp t = b.comp Y.π),
    (A.map φ).toLin' = tanAction X Y (f.eval φ z e d)

lemma Fits.mk {s : X.R →+* T} {t : Y.R →+* T} {A : Matrix Y.Idx X.Idx T}
    (f : Arrow X Y s t) {ρ : T →+* S} (r : Reduction p ρ)
    {a : X.K →+* S} {b : Y.K →+* S}
    (e : ρ.comp s = a.comp X.π) (d : ρ.comp t = b.comp Y.π)
    (h : A.map ρ = (tanAction X Y (f.eval ρ r.kill e d)).toMatrix') :
    Fits A f := by
  intro D _ φ z a' b' e' d'
  obtain ⟨ψ,rfl⟩ : ∃ ψ, RingHom.comp ψ ρ = φ := ⟨_,r.lift_comp φ z⟩
  rw [f.nat ρ r.kill e d _ z e' d' ψ rfl]
  apply LinearMap.toMatrix'.injective
  rw [LinearMap.toMatrix'_toLin', show A.map (ψ.comp ρ) = (A.map ρ).map ψ from rfl,h]
  apply map_matrix_of_comm
  apply map_tanAction

lemma Initial.unique_val (H : Initial X) (K : Shell Y) (g : WTest p T)
    {s : X.R →+* T} {t : Y.R →+* T} {f k : Arrow X Y s t} (e : f = k)
    (r : Response H.toShell K f) (q : Response H.toShell K k)
    (h : WTest p S) (i : T →+* S) :
    r.val h i = q.val h i := by
  subst k
  rw [H.unique K g f r q]

namespace Summand

variable (C : Summand X Y)

structure Matrices where
  I : Matrix Y.Idx X.Idx X.R
  R : Matrix X.Idx Y.Idx X.R
  fi : Fits I C.i
  fr : Fits R C.r
  ri : R * I = 1
  ir : I * R = (C.H.lin C.H C.test (C.i.comp C.r)).toMatrix'

lemma ir_ir : (C.i.comp C.r).comp (C.i.comp C.r) = C.i.comp C.r := by
  rw [Arrow.comp_assoc,← Arrow.comp_assoc C.r,C.ri,Arrow.id_comp]

lemma exists_matrices : Nonempty C.Matrices := by
  obtain ⟨S,_,ρ,r⟩ := exists_reduction p X.R
  obtain ⟨a,e⟩ := X.lifts (ρ.comp (.id X.R)) r.kill
  obtain ⟨b,d⟩ := Y.lifts (ρ.comp C.σ) r.kill
  let E := C.H.lin C.H C.test (C.i.comp C.r)
  let i := tanAction X Y (C.i.eval ρ r.kill e d)
  let j := tanAction Y X (C.r.eval ρ r.kill d e)
  have ee : E.toMatrix' * E.toMatrix' = E.toMatrix' := by
    rw [← LinearMap.toMatrix'_comp,← Initial.lin_comp,C.ir_ir]
  have ji : j.toMatrix' * i.toMatrix' = 1 := by
    rw [← LinearMap.toMatrix'_comp,← tanAction_comp,← Arrow.eval_comp,C.ri,
      Arrow.eval_id,tanAction_id,LinearMap.toMatrix'_id]
  have ij : i.toMatrix' * j.toMatrix' = E.toMatrix'.map ρ := by
    rw [← LinearMap.toMatrix'_comp,← tanAction_comp,← Arrow.eval_comp]
    exact (map_matrix_of_comm ρ (C.H.lin_mod C.H C.test _ ρ r.kill d d)).symm
  obtain ⟨I,R,hi,hj,ri,ir⟩ := lift_matrix_factorization C.test.wc r _ ee _ _ ji ij
  exact ⟨⟨I,R,Fits.mk _ r e d hi,Fits.mk _ r d e hj,ri,ir⟩⟩

def matrices : C.Matrices := C.exists_matrices.some

def proj : Response C.H.toShell C.H.toShell (C.i.comp C.r) :=
  C.H.answer _ C.test _

lemma proj_proj (g : WTest p T) (s : X.R →+* T) (x : C.H.H (s.comp C.σ)) :
    C.proj.val g s (C.proj.val g s x) = C.proj.val g s x :=
  DFunLike.congr_fun
    (C.H.unique_val _ C.test C.ir_ir (C.proj.comp C.proj) C.proj g s) x

def mI (s : X.R →+* T) : X.M T →ₗ[T] Y.M T := (C.matrices.I.map s).toLin'

def mR (s : X.R →+* T) : Y.M T →ₗ[T] X.M T := (C.matrices.R.map s).toLin'

lemma mR_mI (s : X.R →+* T) (v : X.M T) : C.mR s (C.mI s v) = v := by
  rw [mR,mI,← LinearMap.comp_apply,← Matrix.toLin'_mul,
    ← Matrix.map_mul,Matrices.ri,mmap_one,Matrix.toLin'_one]
  rfl

lemma mI_mR (g : WTest p T) (s : X.R →+* T) (v : Y.M T) :
    C.mI s (C.mR s v) = C.proj.lin g s v := by
  rw [mR,mI,← LinearMap.comp_apply,← Matrix.toLin'_mul,
    ← Matrix.map_mul,Matrices.ir,
    map_matrix_of_comm s (C.H.map_lin C.H C.test g _ s rfl rfl),
    Matrix.toLin'_toMatrix',C.H.lin_eq C.H g _ (C.proj.bc s)]
  rfl

lemma proj_mI (g : WTest p T) (s : X.R →+* T) (v : X.M T) :
    C.proj.lin g s (C.mI s v) = C.mI s v := by rw [← mI_mR,mR_mI]

variable {s : X.R →+* T} {t : X.R →+* S}

lemma map_mI (φ : T →+* S) (e : φ.comp s = t) (v : X.M T) :
    φ ∘ C.mI s v = C.mI t (φ ∘ v) :=
  map_toLin_map C.matrices.I φ e v

lemma mI_special (z : (p : T) = 0) {a : X.K →+* T} {b : Y.K →+* T}
    (e : s = a.comp X.π) (d : s.comp C.σ = b.comp Y.π) :
    C.mI s = tanAction X Y (C.i.eval s z e d) :=
  C.matrices.fi s z e d

lemma mI_ep (s : X.R →+* T) (v : X.M T) :
    C.mI (thickOver s) (ep v) = ep (C.mI s v) := by
  rw [ep_eq,ep_eq,map_smul,C.map_mI _ rfl]

end Summand
end OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal
