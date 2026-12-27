module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Betti
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BC
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.SES
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.EvBC
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.FiniteType.FiniteCoeffs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Exact
import Mathlib.Algebra.Module.ZMod

/-!
Betti realization on diagrams: finiteness, flat base change,
and coefficient LES.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open Function

namespace Dia

open Sing

variable {S : Dia TopCat.{0}}

namespace FiniteType

variable (h : S.FiniteType)
include h

theorem finite (R M : Type) [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] :
    Module.Finite R (S.B M) :=
  S.ev_finite _ _ fun i => (h i).finite R M

theorem finite_self (R : Type) [CommRing R] [IsNoetherianRing R] :
    Module.Finite R (S.B R) :=
  h.finite _ _

theorem finite_type (M : Type) [AddCommGroup M] [Finite M] :
    Finite (S.B M) := by
  let := Fintype.ofFinite M
  let inst : Module (ZMod (Fintype.card M)) M :=
    AddCommGroup.zmodModule (fun _ => card_nsmul_eq_zero)
  have : Module.Finite (ZMod (Fintype.card M)) M := .of_finite
  have := @FiniteType.finite _ h (ZMod (Fintype.card M)) M _ _ _ inst this
  exact Module.finite_of_finite (ZMod (Fintype.card M))

variable {R K : Type} [CommRing R] [CommRing K]
variable {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module K N]

theorem qbc (σ : R →+* K) (u : M →+ N) (hu : IsBC σ u) (hσ : σ.Flat) :
    ((tCoeff u).eval S).QBC σ :=
  (tCoeff u).eval_qbc S hσ fun i => (h i).qbc σ u hu hσ

theorem coeff_bc (σ : R →+* K) (u : M →+ N) (hu : IsBC σ u) (hσ : σ.Flat) :
    IsBC σ (S.coeff u) :=
  (h.qbc σ u hu hσ).bc


theorem extB_bc (σ : R →+* K) (hσ : σ.Flat) :
    IsBC σ (S.extB σ) :=
  h.coeff_bc σ σ.toAddMonoidHom (.ring σ) hσ

end FiniteType
end Dia


namespace Theory.Hom

open CategoryTheory Dia

variable {C : Type*} [Category* C]
variable {T U V : Theory C} (u : T.Hom U) (v : U.Hom V) (D : Dia C)

theorem eval_exact (h : ∀ i, Exact (u.app (D.X i)) (v.app (D.X i))) :
    Exact (u.eval D) (v.eval D) := by
  intro x
  change _ ↔ ∃ y, u.eval D y = x
  rw [u.eval_range]
  simp_rw [← show ∀ i z, _ ↔ ∃ y, u.app (D.X i) y = z from h, ← v.get_eval₀]
  exact ⟨fun e i => by rw [e]; simp, fun e => eval_ext fun i => by simp [e]⟩

theorem eval_ses (h : ∀ i, DG.SES (u.app (D.X i)) (v.app (D.X i))) :
    DG.SES (u.eval D) (v.eval D) :=
  ⟨u.eval_injective D (fun i => (h i).injective),
    u.eval_exact v D (fun i => (h i).exact),
    v.eval_surjective D (fun i => (h i).surjective)⟩

end Theory.Hom

namespace Dia

open Sing

variable {M N L M' N' L' : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
  [AddCommGroup M'] [AddCommGroup N'] [AddCommGroup L']

structure CoeffSES (u : M →+ N) (v : N →+ L) : Prop where
  injective : Injective u
  exact : Exact u v
  surjective : Surjective v

namespace CoeffSES

variable {u : M →+ N} {v : N →+ L} (s : CoeffSES u v) (S : Dia TopCat.{0})
include s

lemma eval : DG.SES ((tCoeff u).eval S) ((tCoeff v).eval S) :=
  (tCoeff u).eval_ses _ S fun _ =>
    ⟨Sing.coeff_injective _ u s.injective,
      Sing.coeff_exact _ u v s.exact,
      Sing.coeff_surjective _ v s.surjective⟩

def δ : (S.B L).Hom (S.B M) 1 := (s.eval S).δ

lemma les : DG.LES (S.coeff u) (S.coeff v) (s.δ S) :=
  (s.eval S).les

lemma δ_B_tw {S T : Dia TopCat.{0}} {k : ℤ} (f : S.Hom T k) (x) :
    s.δ S (f.B L x) = tw k (f.B M (s.δ T x)) :=
  (s.eval T).triangle.naturality (s.eval S).triangle
    (f.eval (Sing M)) (f.eval (Sing N)) (f.eval (Sing L))
    ((tCoeff u).eval_natural f) ((tCoeff v).eval_natural f) x

lemma δ_B {S T : Dia TopCat.{0}} (f : S.Hom T 0) (x) :
    s.δ S (f.B L x) = f.B M (s.δ T x) := by
  simp [δ_B_tw]

omit s in
private lemma square (u' : M' →+ N') (a : M →+ M') (b : N →+ N')
    (h : ∀ x, u' (a x) = b (u x)) (x) :
    (tCoeff u').eval S ((tCoeff a).eval S x) = (tCoeff b).eval S ((tCoeff u).eval S x) := by
  have e : u'.comp a = b.comp u := AddMonoidHom.ext h
  simp only [← DG.Hom.comp_apply, ← Theory.Hom.eval_comp, ← tCoeff_comp, e]

lemma natural {u' : M' →+ N'} {v' : N' →+ L'} (t : CoeffSES u' v')
    (a : M →+ M') (b : N →+ N') (c : L →+ L')
    (h : ∀ x, u' (a x) = b (u x)) (g : ∀ x, v' (b x) = c (v x)) (x) :
    t.δ S (S.coeff c x) = S.coeff a (s.δ S x) :=
  (s.eval S).triangle.naturality (t.eval S).triangle
    ((tCoeff a).eval S) ((tCoeff b).eval S) ((tCoeff c).eval S)
    (square S u' a b h) (square S v' b c g) x

end CoeffSES
end Dia
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
