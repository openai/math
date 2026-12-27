module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Twill.Weave.World
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Twill.Weave.Dress
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic

/-!
# Recognition
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Twill
namespace Weave

open _root_.CategoryTheory CategoryTheory Patch Common _root_.Matrix Matrix
open Module hiding Finite
open Nat (Primes)
variable {I : Type} [Fintype I] [DecidableEq I]
variable {E : EC ℚ} {A : AV ℚ} {p : Primes} {S : Finset Primes}
variable {ρ : RepMat Γ I ℤ} {e : ℤ} {y : E.cofShape → ℤ}
variable {v : Basis I ℂ (I → ℂ)} {ν : I → Γ →* ℂ} {j : Warp p}
local notation "Ω" => AlgebraicClosure ℚ
local notation "K" => ℚ_[p]
local notation "R" => ℤ_[p]
local notation "H" => I × E.cofShape
variable (w : Weave E A ρ)

open Hodge P4 CRep Dress
open scoped LocalNorm
/-! Specify cocycles in splitting coordinates; an algebraic de Rham matrix there; and archimedean character identities. -/

structure Rime (S : Finset Primes) (ρ : RepMat Γ I ℤ)
    (y : E.cofShape → ℤ) (v : Basis I ℂ (I → ℂ)) (L : I → ℂ)
    (u : R) (z : I → Γ → H → R) (M : Port p) (q : Matrix I I Ω) : Prop where
  rel i : Relative S (tensor E p ρ) (z i)
  splits σ : ρ (M.res σ) = 1
  eig i : E.readingPeriod y • (q.map qbarComplex *ᵥ v i) = L i • v i
  readD i k (w : E.wire M) : (∀ σ a, w σ a = z i (M.res σ) (k,a)) →
    (E.bdReading M w : AlgebraicClosure K) =
      algebraMap K _ u * (ratPlace p).prolong (q k i)

variable (h : Loom E p S ρ y e v ν)
variable {d : Matrix I I ℤ} (hd : Pattern ρ d)
variable (b : Basis I ℚ A.Lie)
variable {L : I → ℂ} {u : ℤ_[p]}
variable {z : I → Γ → I × E.cofShape → ℤ_[p]}
variable {M : Port p} {q : Matrix I I (AlgebraicClosure ℚ)}
variable (r : Rime S ρ y v L u z M q)

local notation "W" => MatRep.V (A.cof.matRep p)

variable (Z : I → (A.cof.matRep p).V.Z1)
  (coor : ∀ i g, w.frame ℚ_[p] (Z i g) =
    algebraMap ℤ_[p] ℚ_[p] ∘ z i g)

variable {w} (t : w.Shore M.cove.orientation)

include coor in
lemma via_wires (i k σ a) :
    (t.thread k).Z1 (restrictZ M.cove (Z i)) σ a =
      z i (M.res σ) (k,a) := by
  rw [Hom.Z1_apply,t.thread_apply]
  exact congrFun (coor i (M.res σ)) _

def jump (M : Port p) : M.cove →+* AlgebraicClosure K := M.val.toRingHom

lemma jump_K (x : K) : jump M (algebraMap K _ x) = algebraMap K _ x :=
  M.val.commutes _

lemma jump_silk (i a) :
    jump M (E.readingOver M.cove ((t.u i).lie
        (A.lieExtendOver K M.cove (A.lieBasisOver K b a)))) =
      (ratPlace p).prolong (w.silk b i a) := by
  rw [row_apply b,GS.lieBasisOver_apply,GS.lieExtendOver_lieExtend,
    ← GS.lieBasisOver_apply]
  have e := congrArg M.cove.clos (t.row_proj b i a)
  rw [M.cove.clos.commutes] at e
  simp [mulVec,dotProduct]
  exact e.trans (M.cove.clos_ratProlong _)

include r coor in
lemma jump_read (i k) :
    jump M (E.bkScalar M.cove
      ((t.thread k).H1 (reach A M.cove (H1.mk (restrictZ (base p) (Z i)))))) =
      algebraMap K _ u * (ratPlace p).prolong (q k i) := by
  rw [reach_restrict,Hom.H1_mk]
  exact r.readD i k _ (via_wires Z coor t i k)

variable (w)

abbrev inkTwist : A.Score p := score (w.cross_inv p hd)
local notation "overK" => algebraMap K (AlgebraicClosure K)


include r coor t

lemma grid_scaled :
    (A.grid p (w.inkTwist hd) b Z).map overK =
      overK u • (w.shadeOver b d q).map ((ratPlace p).prolong.toRingHom) := by
  ext a l
  rw [Matrix.map_apply,← jump_K (M := M),inkTwist,grid_apply]
  refine (congrArg (jump M) (t.score_split hd
    (H1.mk (restrictZ (base p) (Z l))) (A.lieBasisOver K b a))).trans ?_
  simp only [map_sum,map_zsmul,map_mul,jump_read r Z coor]
  rw [Matrix.smul_apply,smul_eq_mul, shadeOver_map,Matrix.mul_assoc]
  simp only [zsmul_eq_mul,mul_apply, Finset.mul_sum,transpose_apply,
    Matrix.map_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  change _ = _ * (_ * ((d i k : AlgebraicClosure K) * _))
  refine (congrArg (fun x : AlgebraicClosure K => _ * (x * _)) (jump_silk b t i a)).trans ?_
  ring!

lemma grid_algebraic (hu : u ≠ 0) :
    (A.grid p (w.inkTwist hd) b (wash Z u)).map overK =
      (w.shadeOver b d q).map ((ratPlace p).prolong.toRingHom) := by
  have un : overK u ≠ 0 := by simpa
  apply smul_right_injective _ un
  dsimp only
  rw [← w.grid_scaled hd b r Z coor t, ← grid_wash _ b Z hu]
  ext
  simp [smul_eq_mul]

omit t coor

lemma rime_shore : Nonempty (w.Shore M.cove.orientation) :=
  w.shore M.cove.orientation fun σ => by
    have e : ρ (GalAbs.ratRest M.cove.orientation σ) = 1 := r.splits σ
    simpa [e] using (map_mul ρ (GalAbs.ratRest M.cove.orientation σ)⁻¹
      (GalAbs.ratRest M.cove.orientation σ)).symm

omit r


local notation "T" => (insert p S : Finset Primes)
local notation "G" => A.grid p (w.inkTwist hd) b Z
variable (Y : Basis I ℤ A.cof.plus)
variable [Finite A.Sha]

lemma criterion (hb : A.IsNeronBasis b)
    {N : Base p} (t : w.Shore N.orientation)
    (arch : ∀ i, Z i qbarConj = 0) (rk : A.rank = 0)
    (sm : A.cof.Small T p) (off : p ∉ S → A.GoodAt (ratPlace p))
    {F : Matrix I I Ω} {C : Matrix I I ℂ}
    (alg : (G).map overK = F.map ((ratPlace p).prolong.toRingHom))
    (betti : Shaded Y b (w.bridge d) (F.map qbarComplex.toRingHom) C)
    {s : ℤ} (sg : IsUnit s) (cen : C.det = s * (A.B * A.euler.DS T 0)) :
    LinearIndependent K (A.keys p Y Z) ∧
      A.cof.Mag T p (A.keys p Y Z) = 0 := by
  rw [← betti.pitch,det_mul,det_transpose, ← RingHom.mapMatrix_apply,
    ← RingHom.map_det] at cen
  have loc : overK (G).det = ((ratPlace p).prolong.toRingHom) F.det := by
    rw [RingHom.map_det,RingHom.map_det]
    exact congrArg Matrix.det alg
  have nz : (A.B : ℂ) ≠ 0 := by exact_mod_cast A.B_ne_zero
  have ds := A.eulerCompatible.good.DS_ne_zero (z := 0) (by norm_num) T
  have cn := mul_ne_zero (show (s:ℂ) ≠ 0 by exact_mod_cast sg.ne_zero) (mul_ne_zero nz ds)
  rw [← cen] at cn
  have fn : F.det ≠ 0 := (map_ne_zero_iff qbarComplex.toRingHom (qbarComplex.toRingHom).injective).mp
    (right_ne_zero_of_mul cn)
  have ne : (G).det ≠ 0 := by
    rw [← map_ne_zero_iff overK (overK).injective,loc]
    exact (_root_.map_ne_zero (ratPlace p).prolong.toRingHom).mpr fn
  have ear : A.Reaches p (w.inkTwist hd) := reaches_shore hd t
  refine ⟨(ear.det rk b Z Y arch).mp ne, ?_⟩
  obtain ⟨m,i,vol,fac,index⟩ := ear.formula b Z ne Y arch hb sm off
  have corrected : i * F.det = s * (m : Ω) := by
    apply (qbarComplex.toRingHom).injective
    rw [map_mul,map_mul,map_intCast,map_ratCast,map_ratCast]
    apply mul_left_cancel₀ (left_ne_zero_of_mul cn)
    rw [mul_left_comm,cen,mul_left_comm _ (s:ℂ),
      mul_left_comm _ (A.B:ℂ), ← fac, vol,mul_left_comm (s:ℂ)]
  have price : i * (G).det = s * (m : K) := by
    apply (overK).injective
    simpa only [map_mul,map_ratCast,map_intCast,loc] using congrArg ((ratPlace p).prolong.toRingHom) corrected
  rw [price, ← Rat.cast_intCast, ← Rat.cast_mul, Padic.valuation_ratCast] at index
  rcases Int.isUnit_iff.mp sg with rfl | rfl <;>
    simpa using index.symm

/-! ## Application -/

include h r w

lemma obtainYield (hu : u ≠ 0) (rk : A.rank = 0)
    (cen : ∏ i, L i = A.B * A.euler.DS S 0)
    (x₂ : E.cofShape → ℤ)
    (hx : E.brace y x₂ = 2) (cx : E.cof.conj *ᵥ x₂ = (-e) • x₂) :
    Yield S ρ y z ((u.valuation : ℤ) * Fintype.card I) := by
  obtain ⟨b⟩ := w.exists_lie_basis h
  obtain ⟨b,hb⟩ := A.exists_neron_basis b
  obtain ⟨d,hd⟩ := pattern h
  obtain ⟨t⟩ := w.rime_shore r
  have ear := reaches_shore hd t
  obtain ⟨C,betti,sg⟩ := w.shadeFrame b h hd L r.eig x₂ hx cx
  have ins := Finset.insert_eq_of_mem h.eligible.mem
  obtain ⟨li,mag⟩ := w.criterion (S := S) hd b _ _ hb t
    (fun i => wash_arch _ u i (w.cols_arch r.rel i)) rk
    (ins.symm ▸ w.small h) (fun hp => (hp h.eligible.mem).elim)
    (w.grid_algebraic hd b r _ (w.cols_frame r.rel) t hu) betti hd.unit
    (by rw [ins, sg, cen])
  have cast := w.gain h r.rel ((wash_li _ _ hu).mpr li)
  rw [ins] at mag
  have card : Nat.card (I ⊕ I) = Nat.card A.cofShape := by
    have e := (w.frame ℚ).finrank_eq
    rw [finrank_fintype_fun_eq_card,finrank_fintype_fun_eq_card,
      Fintype.card_prod,E.card_shape,mul_two] at e
    simpa [Nat.card_eq_fintype_card] using e.symm
  rw [keys, wash_mag _ _ (w.cols_arch _) hu h.eligible.mem (w.small h)
    ear.rigid (ear.full rk) card li, mag, zero_add] at cast
  exact cast

end Weave
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Twill
