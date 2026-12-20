module
public import OAI.NumberTheory.BSD.RADCOM.MRP.Record.Statement
public import OAI.NumberTheory.BSD.RADCOM.MRP.Fee
import OAI.NumberTheory.BSD.RADCOM.MRP.Record.Budget
import OAI.NumberTheory.BSD.RADCOM.MRP.Record.Descend
import OAI.NumberTheory.BSD.RADCOM.MRP.Record.Split
import OAI.NumberTheory.BSD.RADCOM.C05.Perm.Dispersion
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg
import OAI.NumberTheory.BSD.RADCOM.MRP.PackAPI

/-!
# Record estimate

Stretching and parameter choices. The worst parity bound follows from
dispersion, and is still bounded after stretching a fixed number of
times. At scale of order √n this makes the communication bound small.
Thus the projection service applies.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR Finset
open scoped Classical
variable {C : Sheet}


namespace MRP
open PermCharge

section
variable [C.Length] [C.Complete]
variable (S : Type) {Λ I : Type} [Fintype Λ] (P : PermObj C Λ I)

def stretched : PermObj C Λ (S × I) := ⟨P.X, stretch S P.π, P.F⟩

theorem stretch_shift {L} (h : P.Shift L) : (stretched S P).Shift L := by
  rintro ⟨a,i⟩ ⟨b,j⟩ t
  change (P.X.diagInd {s | (a, P.π s i) = (b,j)}).map (P.F.atCut t) ≤ P.F.atCut _
  by_cases he : a = b
  · rw [show {s | (a, P.π s i) = (b,j)} = {s | P.π s i = j} by simp [he]]
    exact h i j t
  · rw [show {s | (a, P.π s i) = (b,j)} = ∅ by simp [he]]
    simp

theorem disp_sum (u : S → Λ → ZMod 2) (r : Finset S) :
    P.X.dispSign P.F (∑ i ∈ r, u i) ≤ ∑ i ∈ r, P.X.dispSign P.F (u i) := by
  induction r using Finset.induction_on with
  | empty => simp
  | @insert i r hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (P.X.dispSign_add_le ..).trans (add_le_add le_rfl ih)

variable [Fintype I] [DecidableEq I] [Fintype S]

theorem parity_stretch (z : Signs (S × I)) :
    P.X.dispSign P.F (fun s => parity (stretch S P.π s) z) ^ 2 ≤
      (Fintype.card S * 4 : ℝ) ^ 2 * P.dispersion := by
  let u (a : S) (s : Λ) :=
    parity (P.π s) (fun i => z.1 (a,i), fun j => z.2 (a,j))
  have e : (fun s => parity (stretch S P.π s) z) = ∑ a, u a := by
    funext s
    rw [parity, Fintype.sum_prod_type, Finset.sum_apply]
    rfl
  have h := (disp_sum S P u univ).trans (sum_le_sum (fun _ _ => P.parity_le _))
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc] at h
  have k := pow_le_pow_left₀ (P.X.dispSign_nonneg ..) h 2
  rwa [← e, mul_pow, Real.sq_sqrt P.dispersion_nonneg] at k

def coeff (S : Type) [Fintype S] (K : ℝ) := Real.sqrt (2 * Fintype.card S) * K

variable [Nonempty S]

theorem coeff_pos {K : ℝ} (hK : 0 < K) : 0 < coeff S K := by
  have h : (0 : ℝ) < Fintype.card S := Nat.cast_pos.mpr Fintype.card_pos
  unfold coeff
  positivity

theorem stretch_budget [Nonempty I] {K γ b : ℝ} {n : ℕ}
    (hK : 0 < K) (hp : P.GoodSep K γ n)
    (hb : 0 < b) (hn : 0 < n)
    (h : Fintype.card S * 4 * K ≤ b * (coeff S K * Real.sqrt n)) :
    Budget (stretched S P) (coeff S K * Real.sqrt n) b where
  scale := mul_pos (coeff_pos S hK) (by positivity)
  pos := hp.pos
  nonneg := hb.le
  shift := by
    refine ⟨_, by positivity, stretch_shift S P hp.shift, ?_⟩
    have hi : (0:ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
    rw [coeff, Fintype.card_prod, Nat.cast_mul, div_pow, Real.sq_sqrt hi.le,
      mul_pow, mul_pow, mul_pow, Real.sq_sqrt (show (0:ℝ) ≤ 2 * Fintype.card S by positivity)]
    apply le_of_eq
    field_simp
  parity_bound z := by
    refine (parity_stretch S P z).trans ((mul_le_mul_of_nonneg_left hp.dispersion_le
      (sq_nonneg _)).trans ?_)
    rw [← mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h _) hp.pos.le

end

theorem rational_halves [C.Linear ℚ] : Halves C where
  exists_half X := by
    refine ⟨_, (Linear.scalar (1/2 : ℚ)).on X, ?_⟩
    rw [← Linear.add, show (1:ℚ)/2 + 1/2 = 1 by norm_num, Linear.one]

theorem halves_noTwo [Halves C] : C.NoTwo := by
  intro X x hx h
  obtain ⟨f,hf,e⟩ := Halves.exists_half X
  rw [← Ob.id_apply hx, ← e, Arr.add_apply (by wt), ← map_add, h, map_zero]

open Filter

public theorem recordEstimate (proj : Projection.{0}) : RecordEstimate where
  estimate := by
    intro S _ _ K ε hK hε
    have hK' : 0 < K := zero_lt_one.trans_le hK
    have hc := coeff_pos S hK'
    obtain ⟨η,hη,proj'⟩ := proj (ε / (8 * coeff S K)) (by positivity)
    refine ⟨η,hη,fun m => ?_⟩
    obtain ⟨b,hb,g⟩ := proj' m
    have tends : Tendsto (fun n : ℕ => b * (coeff S K * Real.sqrt n)) atTop atTop :=
      (((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hc).const_mul_atTop hb)
    filter_upwards [eventually_gt_atTop 0, tends.eventually
      (eventually_ge_atTop (Fintype.card S * 4 * K))] with n hn h
    intro C _ _ _ _ _ _ _ _ _ I Λ _ _ _ _ P γ t d hP hl happ hd
    have : Halves C := rational_halves
    have budget := stretch_budget S P hK' hP hb hn h
    obtain ⟨Q,hQ,p,q,hp,hq,hchain,lp,lq⟩ := g budget.fee hl hd.test.K_le happ.K happ.T
    obtain ⟨W,hw,rfl⟩ := Q.exists_weave
    let a : Divider (t.enlarge W) := ⟨p,q,hp,hq,hchain⟩
    have hδ : 0 ≤ ε * Real.sqrt n := by positivity
    refine hd.accurate (hd.descend hw hQ ?_) hδ
    refine a.close (hd.enlarge hw) halves_noTwo hδ ?_
    exact budget.cheap a (hd.test.enlarge hw) (Pack.Live.mul hl hQ) lp lq (by
      apply le_of_eq
      field_simp)

end MRP
end OAI.NumberTheory.BSD.RADCOM
