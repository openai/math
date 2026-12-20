module

public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Relative.Faithful
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.AffineBC
import Mathlib.RingTheory.LocalProperties.Exactness
import Mathlib.RingTheory.Localization.BaseChange

/-! Vector families and linear algebra for their realization. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.AG

open CategoryTheory Space

variable {A R S : Type} [CommRing A] [CommRing R] [CommRing S]
variable {X Y T : Space A}
variable {m : Type} [Fintype m] [DecidableEq m]
variable {ι κ : Type}
variable {U : Type} [CommRing U]

open Function

namespace LinFam

/-- All maps are base-change isomorphisms. -/
def Cartesian (M : LinFam Y) : Prop :=
  ∀ {R S} [CommRing R] [CommRing S] (q : FiberPt Y R) (f : R →+* S), IsBC (M.map q f)

/-- A cartesian family of finite projective modules of constant rank. -/
structure Vector (M : LinFam Y) (m : Type) : Prop where
  bc : M.Cartesian
  finite {R : Type} [CommRing R] (q : FiberPt Y R) : Module.Finite R (M q)
  proj {R : Type} [CommRing R] (q : FiberPt Y R) : Module.Projective R (M q)
  free {R : Type} [CommRing R] [IsLocalRing R] (q : FiberPt Y R) :
    Nonempty (M q ≃ₗ[R] Matrix m Unit R)

end LinFam

lemma Bundle.fam_vector (V : Bundle Y m) : V.fam.Vector m where
  bc q f := (q.vb V).isBC_Γbase (.pt _) f
  finite q := (q.vb V).finite_pt
  proj q := (q.vb V).projective_pt
  free q := ⟨V.coords q⟩

namespace LinFam

variable {M N : LinFam Y}

lemma Cartesian.mapTo (h : M.Cartesian) (q : FiberPt Y R) (f : R →+* S)
    {p : FiberPt Y S} (e : q.map f = p) : IsBC (M.mapTo f e) := by
  subst p
  exact h q f

section

variable (s : Submonoid R) (P : Type*) [AddCommGroup P] [Module R P]

private def loc : P →ₛₗ[algebraMap R (Localization s)] LocalizedModule s P where
  __ := LocalizedModule.mkLinearMap s P
  map_smul' r x := (map_smul (LocalizedModule.mkLinearMap s P) r x).trans
    (algebraMap_smul (Localization s) r _).symm

private lemma locBC : IsBC (loc s P) := by
  apply IsBC.of_equiv (LocalizedModule.isBaseChange s P).equiv
  intro x
  rw [IsBaseChange.equiv_tmul, one_smul]
  rfl

end

lemma Hom.bijective_of_local (u : M.Hom N) (hM : M.Cartesian) (hN : N.Cartesian)
    (h : ∀ {S} [CommRing S] [IsLocalRing S] (p : FiberPt Y S), Bijective (u.app p))
    (q : FiberPt Y R) : Bijective (u.app q) := by
  refine bijective_of_localized_maximal _ fun J _ => ?_
  let f := algebraMap R (Localization J.primeCompl)
  have bc : IsBC ((N.map q f).comp (u.app q)) :=
    ((hM q f).iff_bijective (u.app _) (fun x => (u.natural _ _ x).symm)).mpr
      (h (S := Localization.AtPrime J) _)

  let j := loc J.primeCompl (N q)
  let k := (hN q f).lift j
  have hk : Bijective k := ((hN q f).iff_bijective k ((hN q f).lift_apply j)).mp (locBC ..)
  have bc' : IsBC (j.comp (u.app q)) :=
    (bc.iff_bijective k (fun x => (hN q f).lift_apply j (u.app q x))).mpr hk
  exact ((locBC _ (M q)).iff_bijective _ (fun x => LocalizedModule.map_mk _ _ x 1)).mp bc'

end LinFam

namespace IsBC

/-- A finite projective module over a product maps isomorphically
to the product of the base changes to the factors. -/
lemma bijective_of_pi {ι : Type*} {R : ι → Type*} [∀ i, CommRing (R i)]
    {M : Type*} [AddCommGroup M] [Module (∀ i, R i) M]
    [Module.Finite (∀ i, R i) M] [Module.Projective (∀ i, R i) M]
    {N : ι → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Module (R i) (N i)]
    (f : ∀ i, M →ₛₗ[Pi.evalRingHom R i] N i) (h : ∀ i, IsBC (f i)) :
    Bijective fun x i => f i x := by
  obtain ⟨n,g,hg⟩ := Module.Finite.exists_fin' (∀ i, R i) M
  obtain ⟨k,hk⟩ := Module.projective_lifting_property g LinearMap.id hg
  let q (i : ι) := IsBC.piMap fun _ : Fin n => (Pi.evalRingHom R i).toSemilinearMap
  have hq (i) : IsBC (q i) := IsBC.pi fun _ => IsBC.ringHom _
  constructor
  · intro x y hxy
    have : k x = k y := by
      funext j i
      change q i (k x) j = q i (k y) j
      have hxy' : f i x = f i y := congrFun hxy i
      exact congrFun (((h i).lift_apply ((q i).comp k) x).symm.trans (by rw [hxy', lift_apply]; rfl)) j
    exact (LeftInverse.injective (g := g) (DFunLike.congr_fun hk)) this
  · intro y
    have hf (i) : Surjective (f i) := (h i).surjective (Function.surjective_eval _)
    choose x hx using fun i => ((hf i).comp hg) (y i)
    let z (j) (i) := x i j i
    refine ⟨g z, funext fun i => ?_⟩
    exact ((hq i).lift_apply ((f i).comp g) z).symm.trans
      (((hq i).lift_apply ((f i).comp g) (x i)).trans (hx i))

end IsBC

namespace Mat

def columnEquiv (m R : Type*) [CommRing R] :
    Matrix m Unit R ≃ₗ[R] (m → R) where
  toFun x i := x i ()
  invFun x := Matrix.of fun i _ => x i
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section

variable {m : Type} {R S : Type*} [CommRing R] [CommRing S] {f : R →+* S}
variable [Fintype m] [DecidableEq m]

lemma unit_ofCols {u : Matrix m Unit R →ₛₗ[f] Matrix m Unit S} (h : IsBC u) :
    IsUnit (ofCols (fun i => u (vecOne R i))) := by
  let a := ofCols (fun i => u (vecOne R i))
  have surj (y : Matrix m Unit S) : ∃ x, a * x = y := by
    induction y using h.induction with
    | gen s x =>
      refine ⟨s • x.map f, ?_⟩
      rw [Matrix.mul_smul, ofCols_mul]
    | add y z hy hz =>
      obtain ⟨v,rfl⟩ := hy
      obtain ⟨w,rfl⟩ := hz
      exact ⟨_, Matrix.mul_add a v w⟩
  choose b hb using fun i => surj (vecOne S i)
  have : a * ofCols b = 1 := by
    apply ext_vecOne; intro i
    rw [Matrix.mul_assoc, ofCols_mul_vecOne, hb, Matrix.one_mul]
  exact .of_mul_eq_one _ this

end

end Mat

end OAI.NumberTheory.BSD.RADCOM.AG
