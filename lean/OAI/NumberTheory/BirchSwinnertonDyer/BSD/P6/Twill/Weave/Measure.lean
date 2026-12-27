module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Twill.Weave.Night
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Factors
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FrobOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Coeff
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Strong
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Magnitude
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Twill

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
namespace Weave

open _root_.CategoryTheory CategoryTheory Patch Common _root_.Matrix Matrix
open Module hiding Finite
open Nat (Primes)
variable {I : Type} [Fintype I] [DecidableEq I]
variable {E : EC ℚ} {A : AV ℚ} {p : Primes} {S : Finset Primes}
variable {ρ : RepMat Γ I ℤ} {e : ℤ} {y : E.cofShape → ℤ}
variable {v : Basis I ℂ (I → ℂ)} {ν : I → Γ →* ℂ} {j : Warp p}
local notation "K" => ℚ_[p]
local notation "R" => ℤ_[p]
variable (w : Weave E A ρ)

variable (h : Loom E p S ρ y e v ν)

def buoy (j : Warp p) : ℤ_[p] →+* ℂ :=
  j.base.comp (algebraMap R K)

section

variable {J : Type} [Fintype J] [DecidableEq J]

def wheel (X : Matrix I I ℂ) (r : ℂ) :=
  det (1 - r • X)

lemma wheel_swap (X : Matrix I I ℂ) (Y : Matrix J J ℂ)
    (U : Matrix I J ℂ) (V : Matrix J I ℂ)
    (hU : U * V = 1) (hV : V * U = 1)
    (e : X * U = U * Y) (r : ℂ) :
    wheel X r = wheel Y r := by
  have hx : X = U * Y * V := by rw [← e,Matrix.mul_assoc,hU,Matrix.mul_one]
  rw [wheel,hx,← Matrix.smul_mul,det_one_sub_mul_comm,Matrix.mul_smul,
    ← Matrix.mul_assoc,hV,Matrix.one_mul]
  rfl

lemma wheel_eq (X Y U : Matrix I I ℂ)
    (hU : U.det ≠ 0)
    (e : X * U = U * Y) (r : ℂ) :
    wheel X r = wheel Y r := by
  apply wheel_swap X Y U U⁻¹ _ _ e
  · exact mul_nonsing_inv U (isUnit_iff_ne_zero.mpr hU)
  · exact nonsing_inv_mul U (isUnit_iff_ne_zero.mpr hU)

lemma wheelT (X : Matrix I I ℂ) (r : ℂ) :
    wheel Xᵀ r = wheel X r := by
  rw [wheel,wheel,← det_transpose]; simp

lemma wheel_reindex (X : Matrix I I ℂ) (e : I ≃ J) (r : ℂ) :
    wheel (reindex e e X) r = wheel X r := by
  have w : reindex e e (1 : Matrix I I ℂ) = 1 := by ext; simp [one_apply]
  rw [wheel,← w]
  exact det_reindex_self e (1 - r • X)

lemma wheel_diag (X : Matrix J J ℂ) (a : I → ℂ) (r : ℂ) :
    wheel (kronecker (diagonal a) X) r = ∏ i, wheel X (r * a i) := by
  rw [kronecker,diagonal_kronecker,wheel_reindex,wheel,
    ← blockDiagonal_one, ← blockDiagonal_smul,← blockDiagonal_sub,det_blockDiagonal]
  simp [wheel,mul_smul]

lemma wheel_kron (Z U : Matrix I I ℂ) (a : I → ℂ)
    (hu : U.det ≠ 0) (ea : Zᵀ * U = U * diagonal a)
    (X : Matrix J J ℂ) (r : ℂ) :
    wheel (kronecker Z X) r = ∏ i, wheel X (r * a i) := by
  rw [← wheelT]
  change wheel (kronecker Zᵀ Xᵀ) r = _
  rw [wheel_eq _ (kronecker (diagonal a) Xᵀ) (kronecker U 1), wheel_diag]
  · simp_rw [wheelT]
  · simp [kronecker,det_kronecker,hu]
  · simp [kronecker,← mul_kronecker_mul,ea]

lemma wheel_charpoly (X : Matrix I I ℂ) {r : ℂ} (hr : r ≠ 0) :
    X.charpoly.reverse.eval r = wheel X r := by
  rw [← Matrix.charpoly_toLin',eval_charpoly_reverse _ hr,
    wheel,← LinearMap.det_toLin',map_sub Matrix.toLin',
    map_smul Matrix.toLin',Matrix.toLin'_one]
  rfl

end

variable (j)

def roll (A : AV ℚ) (g : Γ) : Matrix A.cofShape A.cofShape ℂ :=
  (A.cof.act p g).map (buoy j)

lemma roll_char {q : Primes} (hq : p ≠ q)
    (ha : ∀ g ∈ (ratPlace q).inertia, A.cof.act p g = 1) :
    A.euler (ratPlace q) = (roll j A (ratPlace q).arithFrob⁻¹).charpoly := by
  have uk : (ratPlace q).inertia ≤ (A.cof.matRep p).V.ρ.ker := by
    rw [P4.MatRep.ker_V]
    exact fun g hg => ha g hg
  have cast : j.base.comp (algebraMap ℚ K) = algebraMap ℚ ℂ := Subsingleton.elim ..
  rw [← A.eulerCompatible.map_eulerQ,← cast,← Polynomial.map_map,
    A.eulerCompatible.map_eulerQ_of_iso hq (A.vpCofIso p),
    frobPoly_unramified _ _ _ uk,FPlace.frob_true]
  let X : Matrix A.cofShape A.cofShape K :=
    (A.cof.act p (ratPlace q).arithFrob⁻¹).map (algebraMap R K)
  change (Matrix.toLin' X).charpoly.map j.base = (X.map j.base).charpoly
  rw [Matrix.charpoly_toLin',charpoly_map X]

lemma roll_twist (g) :
    w.D.castInt ℂ * roll j A g =
      kronecker ((ρ g).castInt ℂ) (roll j E.toAV g) * w.D.castInt ℂ := by
  have eq := congrArg (fun m => m.map (buoy j)) (w.twist_D p g)
  simp only [Matrix.map_mul,cast_map] at eq
  rw [roll,eq]
  congr 1
  ext ⟨i,a⟩ ⟨k,b⟩
  change buoy j ((ρ g i k : R) * _) = _
  rw [map_mul,map_intCast]; rfl

include h w

lemma wheel_twist (g) (r : ℂ) :
    wheel (roll j A g⁻¹) r = ∏ i, wheel (roll j E.toAV g⁻¹) (r * ν i g) := by
  rw [← wheel_swap _ _ _ _ (w.DF_cast ℂ) (w.FD_cast ℂ) (w.roll_twist j g⁻¹).symm]
  obtain ⟨d,hd⟩ := pattern h
  let U := d.castInt ℂ * (Pi.basisFun ℂ I).toMatrix v
  apply wheel_kron _ U (fun i => ν i g)
  · apply IsUnit.ne_zero
    rw [det_mul]
    apply IsUnit.mul _ ((Pi.basisFun ℂ I).isUnit_det v)
    exact (Int.castRingHom ℂ).map_det d ▸ hd.unit.map _
  · ext k i
    rw [mul_diagonal, mul_comm]
    exact congrFun (duple h hd i g) k

open Polynomial

include j in
lemma twist_D_factor {q : Primes} (hq : q ∉ S) (z : ℂ) :
    A.euler.D q z =
      ∏ i, aeval (ν i (ratPlace q).arithFrob / (q.val:ℂ)^(z+1)) (E.eulerPoly q) := by
  have qp : p ≠ q := ne_of_mem_of_not_mem h.eligible.mem hq
  let r := (q.val:ℂ)^(-z)
  have nq : (q.val:ℂ) ≠ 0 := by exact_mod_cast q.prop.ne_zero
  have nr : r ≠ 0 := by simp [r,nq]
  change (A.euler (ratPlace q)).reverse.eval r = _
  rw [roll_char j qp (fun _ hg => w.action_one h hq hg), wheel_charpoly _ nr,
    w.wheel_twist j h]
  refine Finset.prod_congr rfl fun i _ => ?_
  have nn := ((Group.isUnit (ratPlace q).arithFrob).map (ν i)).ne_zero
  rw [← wheel_charpoly _ (mul_ne_zero nr nn),← roll_char j qp
    (fun g hg => h.eligible.ready.quiet q hq g hg)]
  rw [aeval_def,← eval_map,E.map_eulerPoly,eval_comp,eval_mul,eval_C,eval_X]
  congr 1
  rw [Complex.cpow_add _ _ nq,Complex.cpow_one, div_eq_mul_inv]
  unfold r; rw [Complex.cpow_neg]
  field_simp [nq]

include j

lemma twist_L {F : I → ℂ → ℂ}
    (hF : ∀ i, E.TwSContinues S (fun q => ν i (ratPlace q).arithFrob) (F i))
    (z : ℂ) (hz : 1/2 < z.re) :
    ∏ i, F i (z+1) = A.euler.L z * A.euler.DS S z := by
  have hz' : 3/2 < (z+1).re := by simp; linarith
  have hs := hasProd_prod (s := Finset.univ) (fun i _ => (hF i).euler (z+1) hz')
  have gd := A.eulerCompatible.good
  have hz'' : -1/2 + 1 < z.re := by linarith
  rw [mul_comm,← gd.L_without hz'' S]
  refine HasProd.unique ?_ ((gd.without _).hasProd_L hz'')
  refine (congrArg (fun f : Primes → ℂ => HasProd f (∏ i, F i (z+1))) ?_).mpr hs
  funext q
  change Primes at q
  classical
  rw [Euler.D_without]
  by_cases hq : q ∈ S
  · simp [hq]
  · simp [hq,w.twist_D_factor j h hq]

omit j

lemma at_one
    (ne : ∀ i, E.twS S (fun q => ν i (ratPlace q).arithFrob) ≠ 0) :
    A.rank = 0 ∧
      ∏ i, E.twS S (fun q => ν i (ratPlace q).arithFrob) = A.B * A.euler.DS S 0 := by
  obtain ⟨j⟩ : Nonempty (Warp p) := inferInstance
  let νq i := fun q => ν i (ratPlace q).arithFrob
  have ex (i : I) : ∃ F, E.TwSContinues S (νq i) F ∧ E.twS S (νq i) = F 1 := by
    have hx := ne i
    rw [EC.twS] at hx ⊢
    split
    · rename_i h
      exact ⟨_,h.choose_spec,rfl⟩
    · rename_i h
      exact (hx (dite_eq_right h)).elim
  choose F hF valF using ex
  obtain ⟨u,hu,val,e⟩ := P7.strong_bsd A
  have eq := HasLead.eqOn_continuation
    (F := fun z => ∏ i, F i (z+1)) (G := fun z => z ^ A.rank * u z * A.euler.DS S z)
    (by
      intro z hz
      have hz' : 1 ≤ (z+1).re := by
        rcases hz with hz|rfl <;> simp
        linarith
      exact Finset.analyticAt_fun_prod _ (fun i _ =>
        AnalyticAt.fun_comp (f := fun z => z+1) ((hF i).analytic _ hz')
          (analyticAt_id.add analyticAt_const)))
    (fun z hz => ((analyticAt_id.fun_pow _).mul (hu z hz).1).mul (A.euler.analyticAt_DS S z))
    (fun z hz => by rw [w.twist_L j h hF z hz,val z hz,zpow_natCast])
    (Or.inr rfl)
  dsimp only at eq
  rw [zero_add,e,← Finset.prod_congr rfl (fun i _ => valF i)] at eq
  have np : ∏ i, E.twS S (νq i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => ne i)
  have rk : A.rank = 0 := by
    by_contra h
    rw [eq,zero_pow h,zero_mul,zero_mul] at np
    contradiction
  exact ⟨rk, by simpa [rk] using eq⟩

omit w
open scoped LocalNorm

lemma yieldImpl {u : R} (hu : u ≠ 0)
    (ne : ∀ i, E.twS S (fun q => ν i (ratPlace q).arithFrob) ≠ 0)
    (M : Port p) (q : Matrix I I (AlgebraicClosure ℚ))
    {z : I → Γ → I × E.cofShape → R}
    (r : Rime S ρ y v (fun i => E.twS S (fun t => ν i (ratPlace t).arithFrob)) u z M q)
    (x₂ : E.cofShape → ℤ) (hx : E.brace y x₂ = 2)
    (cx : E.cof.conj *ᵥ x₂ = (-e) • x₂) :
    Yield S ρ y z ((u.valuation : ℤ) * Fintype.card I) := by
  obtain ⟨A,⟨w⟩⟩ := exists_twist E ρ h.ready.continuous
  obtain ⟨rk,cen⟩ := w.at_one h ne
  exact w.obtainYield h r hu rk cen x₂ hx cx

end Weave
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Twill
