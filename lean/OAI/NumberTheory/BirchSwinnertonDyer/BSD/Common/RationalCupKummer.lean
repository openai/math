module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BKTate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.H1
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Roots
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Completion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CohomKummer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.StandardTori
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BettiRoot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SelmerKummer

/-!
# Kummer map for Tate Z

The Kummer class of $u$, normalized via an orientation $e$ of roots.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common.tateZ
open GS Gm CRep CategoryTheory

variable {K : Type} [Field K] [CharZero K]
  (p : Nat.Primes) (e : AlgebraicClosure ℚ →+* AlgebraicClosure K)

/-- Identification of the Tate module of Gm via $e$. -/
private def gmIso : (Gm K).TpRep p ≅ tateZ K p 1 :=
  CRep.isoOfRepEquiv (.ofLinearEquiv (bettiGenOverT p e).symm fun g =>
    fun x => by
      rw [tateZ_ρ, tateChar_one]
      exact bettiGenOverT_symm_act ..)

private lemma gm_inv (x : ℤ_[p]) (n : ℕ) :
    (unit ((gmIso p e).inv x n)).val =
      e (bettiRoot ((p : ℕ)^n)) ^ (PadicInt.toZModPow n x).val :=
  (bettiGenOverT_val p e x n).trans (bettiRootIsoOver_val ..)

def kummer : Additive Kˣ →+ (tateZ K p 1).H1 :=
  (h1Congr (gmIso p e)).toLinearMap.toAddMonoidHom.comp
    (show Additive Kˣ →+ _ from (Gm K).kummer p)

variable (u : Additive Kˣ)

@[expose]
def Divisions (t : ℕ → AlgebraicClosure K) : Prop :=
  t 0 = algebraMap K _ u.toMul.val ∧ ∀ n, t (n+1) ^ (p : ℕ) = t n

omit [CharZero K] in
lemma Divisions.pow {p : Nat.Primes} {u : Additive Kˣ} {t}
    (h : Divisions p u t) (n) : t n ^ ((p : ℕ)^n) = algebraMap K _ u.toMul.val := by
  induction n with
  | zero => rw [pow_zero, pow_one, h.1]
  | succ n ih => rw [pow_succ', pow_mul, h.2, ih]

omit [CharZero K] in
lemma Divisions.nz {p : Nat.Primes} {u : Additive Kˣ} {t}
    (h : Divisions p u t) (n) : t n ≠ 0 :=
  fun e0 => ((map_ne_zero (algebraMap K (AlgebraicClosure K))).mpr u.toMul.ne_zero) <|
    by rw [← h.pow n, e0, zero_pow (NeZero.ne _)]

lemma kummer_eq_mk_iff (z : (tateZ K p 1).Z1) :
    kummer p e u = H1.mk z ↔
      ∃ t, Divisions p u t ∧ ∀ (g : GalAbs K) n,
        e (bettiRoot ((p : ℕ)^n)) ^ (PadicInt.toZModPow n (z g)).val =
          g (t n) / t n := by
  change h1Congr (gmIso p e) ((Gm K).kummer p u) = _ ↔ _
  rw [← (h1Congr (gmIso p e)).symm.injective.eq_iff, LinearEquiv.symm_apply_apply]
  change _ = H1.mk ((gmIso p e).inv.Z1 z) ↔ _
  rw [GS.kummer_eq_mk_iff]
  constructor
  · rintro ⟨t,h₀,hs,H⟩
    refine ⟨fun n => (unit (t n)).val, ⟨?_,fun n => ?_⟩, fun g n => ?_⟩
    · dsimp only; rw [h₀]; rfl
    · dsimp only; rw [← hs n, unit_nsmul]; rfl
    · rw [← gm_inv]
      change (unit ((gmIso p e).inv.Z1 z g n)).val = _
      rw [H, unit_sub, unit_galois, Units.val_div_eq_div_val]
      rfl
  · rintro ⟨t,ht,H⟩
    refine ⟨fun n => unit.symm (Units.mk0 (t n) (ht.nz n)),
      ext_val ht.1, fun n => ext_val (ht.2 n), fun g n => ext_val ?_⟩
    rw [unit_sub, unit_galois, Units.val_div_eq_div_val, Hom.Z1_apply, gm_inv]
    exact H ..

lemma Divisions.exists_z {t} (ht : Divisions p u t) :
    ∃ z : (tateZ K p 1).Z1,
      kummer p e u = H1.mk z ∧ ∀ (g : GalAbs K) n,
        e (bettiRoot ((p : ℕ)^n)) ^ (PadicInt.toZModPow n (z g)).val =
          g (t n) / t n := by
  obtain ⟨y,hy⟩ := (Gm K).exists_kummer_cocycle p u
    (fun n => unit.symm (Units.mk0 (t n) (ht.nz n)))
    (ext_val ht.1) (fun n => ext_val (ht.2 n))
  obtain ⟨z,rfl⟩ := (z1Congr (gmIso p e)).symm.surjective y
  change ∀ g n, (gmIso p e).inv (z g) n = _ at hy
  have claim (g : GalAbs K) (n) :
      e (bettiRoot ((p : ℕ)^n)) ^ (PadicInt.toZModPow n (z g)).val =
          g (t n) / t n := by
    rw [← gm_inv, hy, unit_sub, unit_galois, Units.val_div_eq_div_val]
    rfl
  exact ⟨z,(kummer_eq_mk_iff ..).mpr ⟨_,ht,claim⟩,claim⟩

end BSD.Common.tateZ

namespace BSD.Common
open CategoryTheory CRep

variable {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]
  (p : Nat.Primes)

section
variable [Algebra K L]
  (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)

private lemma cyc_galRestrict_aux (g : GalAbs L) :
    cyc K p (GalAbs.restrict i g) = cyc L p g :=
  (cyc_restrict p g _ i.toRingHom (fun x => (GalAbs.restrict_apply i g x).symm)).symm

variable (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [Algebra ℤ_[p] R] [ContinuousSMul ℤ_[p] R]

omit [IsTopologicalRing R] in
lemma tateChar_galRestrict (n : ℤ) (g : GalAbs L) :
    tateChar K p R n (GalAbs.restrict i g) = tateChar L p R n g := by
  rw [tateChar_apply, tateChar_apply, cyc_galRestrict_aux]

abbrev tateChar.restrict (n : ℤ) :
    (CRep.line (tateChar K p R n)).res (GalAbs.restrict i) ≅
      CRep.line (tateChar L p R n) where
  hom := ⟨LinearMap.id, fun _ x => congrArg (· * x) (tateChar_galRestrict ..), continuous_id⟩
  inv := ⟨LinearMap.id, fun _ x => congrArg (· * x) (tateChar_galRestrict ..).symm, continuous_id⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

abbrev tateZ.restrict (n : ℤ) :
    (tateZ K p n).res (GalAbs.restrict i) ≅ tateZ L p n :=
  tateChar.restrict p i ℤ_[p] n

abbrev tateQ.restrict (n : ℤ) :
    (tateQ K p n).res (GalAbs.restrict i) ≅ tateQ L p n :=
  tateChar.restrict p i ℚ_[p] n

abbrev tateZ.resH1 (n : ℤ) : (tateZ K p n).H1 →ₗ[ℤ_[p]] (tateZ L p n).H1 :=
  mapH1 _ (tateZ.restrict p i n).hom

abbrev tateQ.resH1 (n : ℤ) : (tateQ K p n).H1 →ₗ[ℚ_[p]] (tateQ L p n).H1 :=
  mapH1 _ (tateQ.restrict p i n).hom

end

namespace tateZ
variable (e : AlgebraicClosure ℚ →+* AlgebraicClosure K)

lemma resH1_kummer [Algebra K L]
    (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
    (u : Additive Kˣ) :
    resH1 p i 1 (kummer p e u) =
      kummer p (i.toRingHom.comp e)
        (.ofMul (Units.map (algebraMap K L).toMonoidHom u.toMul)) := by
  obtain ⟨z,hz⟩ := H1.mk_surjective (kummer p e u)
  obtain ⟨t,ht,H⟩ := (kummer_eq_mk_iff ..).mp hz.symm
  rw [← hz, resH1, mapH1_mk]
  symm
  rw [kummer_eq_mk_iff]
  refine ⟨fun n => i (t n), ⟨?_,?_⟩, ?_⟩

  · dsimp only
    rw [ht.1, i.commutes, IsScalarTower.algebraMap_apply K L (AlgebraicClosure L)]
    rfl
  · intro n
    rw [← map_pow, ht.2]
  · intro g n
    change i (e _) ^ (PadicInt.toZModPow n (z (GalAbs.restrict i g))).val = _
    rw [← map_pow, H, map_div₀, GalAbs.restrict_apply]


end tateZ
end BSD.Common

namespace BSD.Common.tateZ

open CRep GS

variable {K : Type} [Field K] [CharZero K]
  (p : Nat.Primes) (e : AlgebraicClosure ℚ →+* AlgebraicClosure K)

private lemma surj_complete :
    Function.Surjective ((Gm K).kummerCompletion p) := by
  -- As in the proof of [Gm.kummerCompletion_surjective](SelmerGm.lean).
  have : Subsingleton (Gm K).galPts.H1 :=
    inferInstanceAs (Subsingleton (unitsRep K).H1)
  exact fun y => ((Gm K).kummerCompletion_exact p y).mp
    (Tate.ext fun _ => Subsingleton.elim ..)


/-- Completed Kummer, isomorphism over any field in characteristic zero. -/
def kummerCompletion : PadicCompletion p (Additive Kˣ) ≃ₗ[ℤ_[p]] (tateZ K p 1).H1 :=
  (LinearEquiv.ofBijective ((Gm K).kummerCompletion p)
    ⟨(Gm K).kummerCompletion_injective _,surj_complete p⟩).trans
    (h1Congr (gmIso p e))

lemma kummerCompletion_of (u : Additive Kˣ) :
    kummerCompletion p e (PadicCompletion.of p u) = kummer p e u := by
  rfl


lemma exists_kummer_mod (n : ℕ) (x : (tateZ K p 1).H1) :
    ∃ u y, x = kummer p e u + p.val^n • y := by
  obtain ⟨x,rfl⟩ := (kummerCompletion p e).surjective x
  obtain ⟨u,hu⟩ := ModPow.mk_surjective p n (PadicCompletion.eval n x)
  obtain ⟨y,hy⟩ := (PadicCompletion.eval_eq_zero (n := n)
    (x := x-PadicCompletion.of p u)).mp (by rw [map_sub,← hu]; exact sub_self _)
  refine ⟨u,kummerCompletion p e y,?_⟩
  rw [← map_nsmul,hy,map_sub,kummerCompletion_of,add_sub_cancel]

lemma root_of_kummer (n : ℕ) (u : Additive Kˣ) (y : (tateZ K p 1).H1)
    (h : kummer p e u = p.val^n • y) :
    ∃ v, v^(p.val^n) = u.toMul := by
  obtain ⟨y,rfl⟩ := (kummerCompletion p e).surjective y
  rw [← kummerCompletion_of,← map_nsmul,EmbeddingLike.apply_eq_iff_eq] at h
  exact (ModPow.mk_eq_zero p n u).mp
    (PadicCompletion.eval_eq_zero.mpr ⟨y,h.symm⟩)

end BSD.Common.tateZ

end OAI.NumberTheory.BirchSwinnertonDyer
