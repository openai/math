module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Annulus.Loss
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Adic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Eval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Haar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Arithmetic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Annulus.Tray
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.Properties
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Hull
import Mathlib.Data.Nat.Factorization.Basic


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Annulus

open _root_.CategoryTheory CategoryTheory Limits Probe P3 Vol Weft SharedCat Log

variable {P : Probe.{0}} [P.Saturated] (W : Lat P) (p : Nat.Primes)

/-- Lattice evaluation. -/
abbrev house := Lat.evalRaw W.actAQ

/-- Adic realization. -/
abbrev space : Raw W.AQ ⥤ P.RAb := house W ⋙ Lat.adicFunctor P p

/-- Unit lattice inclusion. -/
@[instance_reducible] def unit (X : Raw W.AQ) : ((house W).obj X).unit p ⟶ (space W p).obj X :=
  ((house W).obj X).unitι p

instance (X : Raw W.AQ) : Mono (unit W p X) :=
  inferInstanceAs (Mono (((house W).obj X).unitι p))

/-- A lattice object in the tray. -/
abbrev cup (Z : Lat P) : Tray P.RAb p where
  space := Z.adic p
  lat := Z.unit p
  i := Z.unitι p

attribute [local irreducible] Adic.Hat Frac.functor

private lemma clear {X Y : Raw W.AQ} (f : X ⟶ Y) :
    ∃ n : ℕ, 0 < n ∧ ((house W).map (n • f)).Integral := by
  obtain ⟨n,hn,h⟩ := RatSpan.cleared_family
    (fun i : Y.shape × X.shape => W.clears_iAQ (f.matrix i.1 i.2))
  refine ⟨n,hn,Lat.integral_evalRaw_map _ _ (fun i j => ?_)⟩
  have q (k : ℕ) : (k • f).matrix i j = k • f.matrix i j := by
    induction k with
    | zero => rw [zero_nsmul, zero_nsmul]; rfl
    | succ k ih => rw [succ_nsmul, succ_nsmul, ← ih]; rfl
  rw [q]
  exact h (i,j)

lemma carryUnit {X Y : Raw W.AQ} (f : X ⟶ Y) :
    Tray.Carry (X := cup p ((house W).obj X)) (Y := cup p ((house W).obj Y))
      ((space W p).map f) := by
  obtain ⟨n,hn,h⟩ := clear W f
  obtain ⟨a,ha⟩ : ∃ a, a ≫ unit W p Y = unit W p X ≫ (space W p).map (n • f) :=
    ⟨_, (Lat.unitι_adic p _ h).symm⟩
  rw [Functor.map_nsmul] at ha
  obtain ⟨k,s,hs,en⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p p.prop.ne_one
  have : IsIso (s • 𝟙 (((house W).obj X).unit p)) :=
    (Adic.Hat.complete p.val _).isIso_coprime (p.prop.coprime_iff_not_dvd.mpr hs)
  refine ⟨k, inv (s • 𝟙 _) ≫ a, ?_⟩
  change _ ≫ unit W p Y = p.val^k • (unit W p X ≫ _)
  rw [Category.assoc, ha, IsIso.inv_comp_eq, en]
  simp [mul_smul]

/-- Rational realization to the tray, using unit lattices. -/
@[instance_reducible] def stock : Raw W.AQ ⥤ Tray P.RAb p where
  obj X := cup p ((house W).obj X)
  map f := ⟨_,carryUnit W p f⟩
  map_id X := Subtype.ext ((space W p).map_id X)
  map_comp f g := Subtype.ext ((space W p).map_comp f g)

instance : (stock W p).Additive where
  map_add {_ _} f g := Subtype.ext ((space W p).map_add (f := f) (g := g))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Annulus
