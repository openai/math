module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.CohomPlaces
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.Claim
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.CohomH2
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.Tuned

/-!
# Translating the cyclotomic cohomological conclusions to the external spec
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Common P6 Length
open BSDSpec.Kato
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

variable {p : Primes} {S : Finset Primes}

open Patch hiding Γ
open Tuning _root_.Matrix Matrix

private lemma extra
    {R : Type} [CommRing R] [IsDomain R] {U : Type} {L : Type} [Fintype L] [DecidableEq L]
    (P : Screen R U) [DecidableEq P.Row] (hsize : P.Size (Fintype.card L))
    (b : R) (X : Matrix P.Col L R) (hX : P.D * X = 0)
    (hc : (∃ u, wedge (P.read * X).col u ≠ 0) ∧
      ∃ c : Rˣ, P.Credit (P.read * X).col (b * c)) :
    ∃ (e : L ⊕ P.Row ≃ P.Col) (T : Matrix P.Col P.Row R),
      (P.D * T).det ≠ 0 ∧
      Associated (((X.fromCols T).submatrix e id).det) (b * (P.D * T).det) := by
  obtain ⟨⟨u,hu⟩,c,hc⟩ := hc
  have hp := hc u
  let F := P.read.submatrix u id
  let B := fromRows F P.D
  rw [hp] at hu
  rw [P.wedge_matrix] at hp
  have hz : turn B ≠ 0 := right_ne_zero_of_mul hu
  obtain ⟨W,hW⟩ := exists_turn_mul B
  let T := W.submatrix id Sum.inr
  have hT : P.D * T = turn B • (1 : Matrix P.Row P.Row R) := by
    ext i j
    have w := congrArg (fun A => A (.inr i) (.inr j)) hW
    simpa [Matrix.one_apply, Matrix.mul_apply,T,B] using w
  let e := turnEquiv hsize.square
  refine ⟨e, T, by simpa [hT, Matrix.det_smul] using pow_ne_zero (Fintype.card P.Row) hz, Associated.symm ?_⟩
  refine ⟨c, mul_left_cancel₀ hz ?_⟩
  rw [show turn B * (b * (P.D * T).det * c) =
        b * c * P.psi u * (P.D * T).det by change _ = _ * turn B * _; ac_rfl, ← hp]
  symm
  rw [turn_def' _ hsize.square, ← det_mul, submatrix_mul_equiv, submatrix_id_id,
    show B * X.fromCols T = fromBlocks (F * X) (F * T) 0 (P.D * T) from by
      simp [B,fromRows_mul,mul_fromCols,hX], det_fromBlocks_zero₂₁]

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {σ : Γ →* Matrix ι ι (Λ p)} (r : Patch.Ready S σ)

private abbrev desc : Descent (globalQ S) σ where
  act := action (roster r (Λ p))
  formula _ _ := rfl
  continuous := (roster r (Λ p)).cont

variable {r} {P : Screen (Λ p) (Γ × ι)} (w : Tune r P)

local notation "R" => Λ p
local notation "B" => box (Λ p) (Λ p)
local notation "M" => roster r (Λ p)

private abbrev f : (P.Col → R) →ₗ[R] (M).Cochain 1 :=
  w.left B

private abbrev g : (P.Row → R) →ₗ[R] Pair M 1 :=
  (pairEquiv M 1).symm.toLinearMap.comp ((Submodule.subtype _).comp (w.right B))

private lemma chain (a : P.Col → R) :
    ((M).d 1 (f w a), (atReal M).f 1 (f w a)) = g w (P.D *ᵥ a) := by
  have u : pairEquiv M 0 (f w a, 0) = incl r B (f w a) := by
    change CochainComplex.mappingFiber.pair (atReal M) _ _ _ _ 0 = _
    rw [CochainComplex.mappingFiber.pair, map_zero, add_zero]
    rfl
  refine (pairEquiv M 1).eq_symm_apply.mpr ?_
  have h := pair_d M 0 (f w a, 0)
  rw [u, map_zero, sub_zero] at h
  exact h.symm.trans (congrArg Subtype.val (w.chain (A := B) a))

private lemma resp (t : P.Row → R) :
    pairEquiv M 1 (g w t) = (w.right B t).val :=
  LinearEquiv.apply_symm_apply _ _

private lemma test (y : Pair M 1) (z : Y r B) (e : pairEquiv M 1 y = z.val) :
    PlusBoundary (desc r).act (globalQ S).arch y ↔ hear r B z = 0 := by
  refine (boundary_iff M 0 y).symm.trans ?_
  rw [e]
  exact ((M).plusComplex.cls_eq_zero_iff' 2 1 rfl _ z.property).symm

private lemma inverse (z : (M).Pr) :
    ∃! a, P.D *ᵥ a = 0 ∧ ∀ x, f w a (fun _ => x) = z.val x := by
  obtain ⟨h,e⟩ := (w.cycles _ _).mpr ⟨(exact_emit r B).apply_apply_eq_zero z, rfl⟩
  refine ⟨_, ⟨h, fun x => DFunLike.congr_fun e _⟩, fun a ⟨h',e'⟩ =>
    ((w.cycles (A := B) a (emit r B z)).mp ⟨h', ContinuousMap.ext fun v => ?_⟩).2.symm⟩
  have ev : v = fun _ => v 0 := funext fun i => congrArg v (Subsingleton.elim ..)
  rw [ev]
  exact e' _

open Function (uncurry)

include w in
private lemma generates {b : R} {Y Z : Γ → ι → R} {y z : (M).Pr}
    (hp : p ∈ S)
    (size : P.Size (Fintype.card (Fin 2)))
    (hy : ∀ x, y.val (GalS.proj ℚ S x) = Y x) (hz : ∀ x, z.val (GalS.proj ℚ S x) = Z x)
    (hc : let cols := ![uncurry Y, uncurry Z]
          (∃ u, wedge cols u ≠ 0) ∧ ∃ c : Rˣ, P.Credit cols (b * c)) :
    Generates (desc r) Y Z b := by
  classical
  obtain ⟨x₁,h₁,e₁⟩ := (inverse w y).exists
  obtain ⟨x₂,h₂,e₂⟩ := (inverse w z).exists
  let X : Matrix P.Col (Fin 2) R := Matrix.of fun i j => ![x₁,x₂] j i
  have hX : P.D * X = 0 := by
    ext i j : 1
    fin_cases j
    · exact congrFun h₁ i
    · exact congrFun h₂ i
  have read : (P.read * X).col = ![uncurry Y, uncurry Z] := by
    funext j
    fin_cases j
    · exact (w.reads B x₁ h₁).symm.trans (funext fun u => congrFun ((e₁ _).trans (hy u.1)) u.2)
    · exact (w.reads B x₂ h₂).symm.trans (funext fun u => congrFun ((e₂ _).trans (hz u.1)) u.2)
  obtain ⟨e,T,det⟩ := extra P size b X hX (by rw [read]; exact hc)
  refine ⟨_,_,_,_,_,e,P.D,f w,g w, ?_,?_,?_,(fun z h k => inverse w ⟨z,h,k⟩),?_,?_,?_, X,T,hX,
    fun x => (e₁ _).trans (hy x), fun x => (e₂ _).trans (hz x), det⟩
  · intro a x
    exact (differential M (f w a) x).symm.trans
      (congrArg (fun z : Pair M 1 => z.1 x) (chain w a))
  · intro a x
    exact congrArg (fun z : Pair M 1 => z.2 x) (chain w a)
  · intro t
    refine (cycle_iff M _ _).mp ?_
    erw [resp w t]
    exact (w.right B t).property
  · intro v hv
    let z : Tuning.Y r B := ⟨_,(cycle_iff M _ v).mpr hv⟩
    obtain ⟨t, ht⟩ := w.onto_klass B (hear r B z)
    have sub : pairEquiv M 1 (v - g w t) = (z - w.right B t).val :=
      (map_sub (pairEquiv M 1) v (g w t)).trans
        (congrArg (pairEquiv M 1 v - ·) (resp w t))
    refine ⟨t, (test _ (z - w.right B t) sub).mpr ?_⟩
    rw [map_sub]
    exact sub_eq_zero.mpr ht.symm
  · intro t ht
    exact (w.exact_klass B t).mp ((test _ _ (resp w t)).mp ht)
  · intro n
    exact plus_exact M (n+1) (plusAmp _ hp _ (by omega) (by omega))

end

public theorem determinant {E : EC ℚ} {τ : Brand.Branch p}
    {y : E.cofShape → ℤ} {b : ℤ_[p]} {z : Γ → E.cofShape → Λ p}
    (h : E.Kato S τ y b z) (hc : Claim h) :
    Determinant placesQ S (E.cof.act p) (wind τ) y b z
      (E.fare p (wind τ) S) := by
  obtain ⟨Y, W, hY, hW, hdet, -⟩ := hc
  have r := h.eligible.ready_wind τ
  have hp := h.eligible.mem
  obtain ⟨P,m⟩ := existence r hp
  obtain ⟨w⟩ := tune r hp m
  let a := E.fare p (wind τ) S
  have hs : P.Size (Fintype.card (Fin 2)) := by rw [Fintype.card_fin,← E.card_shape]; exact m.size
  refine ⟨globalQ S, desc r, generates (y := Y) (z := a • W) w hp hs hY ?_ (hdet _ m)⟩
  exact fun g => congrArg (a • ·) (hW g)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato
