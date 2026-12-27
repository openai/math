module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Prize

/-!
# Changing offsets

The barycenter of the two endpoint scores in a bin has covariance
with *each* score equal to its own variance. Thus a small tilt moves
the whole field by a constant, preserving the winner.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory ProbabilityTheory Real Set

namespace BSD.H.Restrict

open Prob

variable {ι : Type}

namespace Round
variable (r : Round ι)

/-- Endpoint average. -/
def endpoint : StrongDual ℝ (r.Cell → ℝ) :=
  (1/2:ℝ) • (coord 0 + coord ⊤)

/-- Endpoint variance. -/
def baseV : ℝ := (1 + r.corr 0 ⊤)/2

lemma base_range : r.baseV ∈ Set.Icc (1/2) 1 := by
  have lo := abs_le.mp (r.center_bound 0 0)
  have hi := abs_le.mp (r.center_bound 0 ⊤)
  unfold baseV corr
  constructor
  · have : |r.center 0 0 - r.center 0 ⊤| ≤ 1 := abs_le.mpr (by constructor <;> linarith [r.ε_pos])
    linarith only [this]
  · linarith only [abs_nonneg (r.center 0 0 - r.center 0 ⊤)]

lemma base_pos : 0 < r.baseV := (by norm_num : (0:ℝ)<1/2).trans_le r.base_range.1

lemma corr_end (c) : (r.corr 0 c + r.corr ⊤ c)/2 = r.baseV := by
  have cen (a b : r.Cell) (h : a ≤ b) : r.center 0 a ≤ r.center 0 b := by
    rw [← sub_nonneg, r.center_sub]
    exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast Fin.le_def.mp h)) r.spacing_pos.le
  unfold baseV corr
  rw [abs_of_nonpos (sub_nonpos.mpr (cen 0 c (Fin.zero_le _))),
    abs_of_nonneg (sub_nonneg.mpr (cen c ⊤ le_top)),
    abs_of_nonpos (sub_nonpos.mpr (cen 0 ⊤ le_top))]
  ring

end Round

variable {r : Round ι}

namespace Stage
variable [Fintype ι] (s : Stage r)

def good (z : ℝ) (c : r.Cell) : Set (r.Cell → ℝ) :=
  (s.hit z c ∩ wins c) ∩ {x | |r.endpoint x - r.baseV*s.T| ≤ r.N}

lemma mgood (z c) : MeasurableSet (s.good z c) :=
  ((s.mhit _ _).inter (measurable_wins _)).inter
    (measurableSet_le (by fun_prop) measurable_const)

end Stage

namespace Round.CenterLaw

variable {P} (hP : r.CenterLaw P)
include hP

lemma endpoint_mean : avg P r.endpoint = 0 := by simp [endpoint,hP.mean]

lemma endpoint_cov (c) : cvs P r.endpoint (coord c) = r.baseV := by
  rw [← r.corr_end c]
  simp [endpoint,hP.cov]; ring

lemma endpoint_var : cvs P r.endpoint r.endpoint = r.baseV := by
  conv_lhs => rhs; rw [endpoint]
  simp [hP.endpoint_cov]; ring

/-- Translation of the field by a constant. -/
lemma translate (u : ℝ) :
    P.map (· + (fun _ => u * r.baseV)) = shift P (u • r.endpoint) := by
  let := hP.gaussian
  have i (c) : Integrable (coord c) P :=
    (coord c).integrable_comp IsGaussian.hasGaussianLaw_id.integrable
  apply gaussian_ext_coord
  · intro c
    rw [avg_shift,map_smul,avg_eq,avg_eq,integral_map] <;> try fun_prop
    simp only [map_add, integral_add (i c) (integrable_const _)]
    simp [hP.endpoint_cov]
  · intro c d
    rw [cvs_shift,cvs_eq,cvs_eq,covariance_map] <;> try fun_prop
    change cov[fun x => coord c x + u*r.baseV, fun x => coord d x + u*r.baseV; P] = _
    rw [covariance_add_const_left (i c), covariance_add_const_right (i d)]

variable [Fintype ι] (hr : r.Ok) (s : Stage r)
include hr

private lemma bad (z) (c : r.Cell) :
    P.real (s.hit z c ∩ {x | (r.N:ℝ)/2 ≤ |r.endpoint x - r.baseV*s.T|}) ≤
      s.q * exp (-z - 2*r.N) := by
  let := hP.gaussian
  let A (m : ℝ) := s.hit z c ∩ {x | 4*r.N ≤ m*(r.endpoint x - r.baseV*s.T)}
  let b := -(s.T^2/2 + z + 3*r.N)
  have tail (m : ℝ) (hm : m^2=64) : P.real (A m) ≤ exp b := by
    let X := s.T • coord c + m • r.endpoint
    refine chernoff _ X ((s.mhit _ _).inter (measurableSet_le measurable_const (by fun_prop))) ?_
    rintro x ⟨hx,hx'⟩
    have h := mul_le_mul_of_nonneg_left (show s.cut z ≤ x c from hx) (hr.T_pos s).le
    rw [hr.T_mul_cut] at h
    change 4*r.N ≤ m*(r.endpoint x - r.baseV*s.T) at hx'
    have e : cg P X = s.T^2/2 + m*s.T*r.baseV + 32*r.baseV := by
      rw [cg_add,cvs_comm P (_ • coord _) (_ • r.endpoint)]
      simp [cg,hP.mean,hP.cov,corr_self,hP.endpoint_mean,hP.endpoint_cov,hP.endpoint_var]
      linear_combination r.baseV/2 * hm
    rw [e]
    change _ ≤ s.T*x c + m*r.endpoint x - _
    linarith only [r.base_range.2,h,hx',hr.steps,hr.cliff]
  calc
    _ ≤ P.real (A 8 ∪ A (-8)) := measureReal_mono (by
      rintro x ⟨hx,g⟩
      rw [_root_.Set.mem_ofPred] at g
      rcases le_abs.mp g with h | h
      · exact Or.inl ⟨hx,show 4*r.N ≤ (8:ℝ)*(r.endpoint x - r.baseV*s.T) from by linarith⟩
      · exact Or.inr ⟨hx,show 4*r.N ≤ (-8:ℝ)*(r.endpoint x - r.baseV*s.T) from by linarith⟩)
    _ ≤ 2*exp b := (measureReal_union_le _ _).trans
      (two_mul (exp b) ▸ add_le_add (tail _ (by norm_num)) (tail _ (by norm_num)))
    _ ≤ _ := by
      stage_pos hr s
      rw [Stage.q]
      powerlog
      dsimp only [b]
      linarith only [hr.steps,hr.T_log s,hr.cliff]

private lemma transfer {z y : ℝ} (h : |z-y| ≤ (r.N:ℝ)^5) (c) :
    P.real (s.hit z c ∩ wins c) ≤
      exp (-(z-y-1/r.N)) * P.real (s.good y c) + s.q * exp (-z-2*r.N) := by
  let := hP.gaussian
  let u := (z-y)/(s.T*r.baseV)
  let v := r.baseV
  have ht := hr.T_pos s
  have hn := hr.N_pos
  have hv : 0 < v := r.base_pos
  have he : u * v * s.T = z-y := by
    change (z-y)/(s.T*v)*v*s.T = _
    field_simp
  have small : |u| ≤ 1/(r.N:ℝ)^2 := calc
    _ ≤ (r.N:ℝ)^5/(s.T*(1/2)) := by
      change |(z-y)/(s.T*v)| ≤ _
      rw [abs_div,abs_of_pos (mul_pos ht hv)]
      gcongr; exact r.base_range.1
    _ ≤ _ := by
      powerlog
      linarith only [hr.steps,hr.climb s]
  have hu : |u| * r.N ≤ 1/(r.N:ℝ) := by
    rw [le_div_iff₀ hn, mul_assoc, ←sq]
    exact (le_div_iff₀ (by positivity)).mp small
  have ub : |u| ≤ 1 :=
    small.trans (div_le_self (by norm_num) (one_le_pow₀ hr.one_le_N))
  have uv : |u*v| ≤ 1 := by
    rw [abs_mul,abs_of_pos hv]
    exact _root_.le_trans (_root_.mul_le_of_le_one_left hv.le ub) r.base_range.2
  let A := (s.hit z c ∩ wins c) ∩ {x | |r.endpoint x - v*s.T| ≤ r.N/2}
  let B := s.hit z c ∩ {x | (r.N:ℝ)/2 ≤ |r.endpoint x - v*s.T|}
  have sub : s.hit z c ∩ wins c ⊆ A ∪ B := by
    intro x hx
    rcases le_total |r.endpoint x - v*s.T| (r.N/2) with h|h
    · exact Or.inl ⟨hx,h⟩
    · exact Or.inr ⟨hx.1,h⟩
  have m : MeasurableSet A :=
    ((s.mhit _ _).inter (measurable_wins _)).inter (measurableSet_le (by fun_prop) measurable_const)
  refine (measureReal_mono sub).trans ((measureReal_union_le _ _).trans
    (add_le_add ?_ (hP.bad hr s z c)))
  have charge (x) (hx : x ∈ A) :
      z-y-1/r.N ≤ (u • r.endpoint) x - cg P (u • r.endpoint) := by
    have e : cg P (u • r.endpoint) = u*(u*v)/2 := by
      simp [cg,hP.endpoint_var,hP.endpoint_mean,v]
    rw [e]
    change _ ≤ u*r.endpoint x - _
    have a : |u * (r.endpoint x - v*s.T)| ≤ |u| * (r.N/2) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx.2 (abs_nonneg _)
    have b : u*(u*v) ≤ |u| * r.N := calc
      _ ≤ |u| * |u*v| := abs_mul u (u*v) ▸ le_abs_self _
      _ ≤ _ := mul_le_mul_of_nonneg_left (uv.trans hr.one_le_N) (abs_nonneg _)
    linarith only [he,abs_le.mp a,b,hu]
  refine (real_le_shift P _ m charge).trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
  rw [← hP.translate, Measure.real, Measure.map_apply (by fun_prop) m]
  refine measureReal_mono ?_
  rintro x ⟨⟨xh,xw⟩,xe⟩
  change s.cut z ≤ x c + u*v at xh
  refine ⟨⟨?_,?_⟩,?_⟩
  · change s.cut y ≤ x c
    apply le_of_mul_le_mul_left _ ht
    have g := mul_le_mul_of_nonneg_left xh ht.le
    rw [hr.T_mul_cut] at g ⊢
    linarith only [g,he]
  · simpa [wins] using xw
  · change |r.endpoint x - v*s.T| ≤ r.N
    have k : r.endpoint (fun _ => u * r.baseV) = u*v := by
      simp [endpoint,v]; ring
    rw [_root_.Set.mem_ofPred,map_add,k] at xe
    exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp xe,abs_le.mp uv,hr.big_N])

lemma ticket_shift {z : ℝ} (hz : |z| ≤ (r.N:ℝ)^5) (c) :
    exp (-z - 1/r.N) * (s.ticket c - s.q * exp (-(2*r.N))) ≤ P.real (s.good z c) := by
  have h := hP.transfer hr s (z := 0) (y := z) (by simpa) c
  rw [← s.ticket_eq hP,neg_zero,zero_sub,zero_sub] at h
  rw [← le_div_iff₀' (exp_pos _), div_eq_inv_mul, ← exp_neg]
  linarith only [h]

lemma threshold_bound {z : ℝ} (hz : |z| ≤ log r.L) :
    P.real (⋃ c, s.hit z c) ≤ exp (-z) * (1 + r.ε) * s.purse := by
  let := hP.gaussian
  have h : |z-0| ≤ (r.N:ℝ)^5 := by
    rw [sub_zero]
    exact (hr.window hz).trans (le_self_pow₀ hr.one_le_N (by decide))
  rw [Stage.mass_eq]
  have hp := hr.purse_pos s
  have hn := hr.N_pos
  have hk := r.ε_pos
  have e : exp (1/r.N) ≤ 1+r.ε/2 := by
    rw [← neg_neg (1/_ : ℝ), exp_neg, ←one_div, div_le_iff₀ (exp_pos _)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by positivity))
    have k : (1+r.ε/2)*(1/r.N) ≤ r.ε/2 := calc
      _ ≤ 2*(1/(r.N:ℝ)) := by gcongr; linarith only [r.ε_lt]
      _ ≤ _ := by powerlog; linarith only [hr.steps]
    linarith only [k]
  calc
    _ ≤ ∑ c, (exp (-(z-0-1/r.N)) * s.ticket c + s.q * exp (-z - 2*r.N)) :=
      Finset.sum_le_sum fun c _ => by
        refine (hP.transfer hr s h c).trans ?_
        rw [s.ticket_eq hP]
        exact add_le_add_left (mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_left) (exp_pos _).le) _
    _ = exp (-z) * (exp (1/r.N)*s.purse + (r.M * exp (-(2*r.N))) * s.q) := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum, ←Stage.purse, Finset.sum_const,
        Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        show -(z-0-1/r.N) = -z+1/r.N by ring, exp_add, sub_eq_add_neg (-z), exp_add]
      ring
    _ ≤ exp (-z) * ((1+r.ε/2)*s.purse + (r.ε/2)*s.purse) := by
      have := hr.q_pos s
      have hm : (0:ℝ) < r.M := by exact_mod_cast r.M_pos
      gcongr
      · powerlog; linarith only [hr.steps,hr.cliff,hr.M_log]
      · exact hr.q_le_purse s
    _ = _ := by ring

end Round.CenterLaw
end BSD.H.Restrict

end OAI.NumberTheory.BirchSwinnertonDyer
