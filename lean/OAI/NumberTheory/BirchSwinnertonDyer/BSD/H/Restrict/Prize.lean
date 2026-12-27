module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Prob.Normal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Center
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Offset

/-!
# Gaussian max prize

Per bin we use actual Gaussian max exceedance probability (offset zero).
We pay out a ticket to each winning center.

Use any law realizing the prescribed process, unique if it exists.
The definition takes a dummy fallback if none exists (we'll need
identification only in situations already producing such a law).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory ProbabilityTheory Filter Real Set

namespace BSD.H.Restrict

open Prob

namespace Prob

variable {C : Type*} [LinearOrder C]

/-- Among the centers in a bin, whether this one wins.
Resolve ties in favor of lower indices. -/
def wins (c : C) : Set (C → ℝ) :=
  {x | (∀ j, x j ≤ x c) ∧ (∀ j < c, x j < x c)}

lemma wins_le {c : C} {x : C → ℝ} (h : x ∈ wins c) (j) : x j ≤ x c := h.1 j

lemma wins_unique {c d : C} {x : C → ℝ}
    (h : x ∈ wins c) (g : x ∈ wins d) : c = d := by
  rcases lt_trichotomy c d with h'|h'|h'
  · exact ((g.2 c h').not_ge (h.1 d)).elim
  · exact h'
  · exact ((h.2 d h').not_ge (g.1 c)).elim

lemma exists_wins [Fintype C] [Nonempty C] (x : C → ℝ) :
    ∃ c, x ∈ wins c := by
  obtain ⟨d,_,hd⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  let s := Finset.univ.filter fun c => x d ≤ x c
  have ne : s.Nonempty := ⟨d, by simp [s]⟩
  have hc : x d ≤ x (s.min' ne) := (Finset.mem_filter.mp (s.min'_mem ne)).2
  refine ⟨s.min' ne, fun j => (hd j (Finset.mem_univ j)).trans hc, ?_⟩
  intro j hj
  exact lt_of_not_ge fun h =>
    hj.not_ge (s.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j,hc.trans h⟩))

lemma measurable_wins [Finite C] (c : C) : MeasurableSet (wins c) := by
  simp only [wins,_root_.Set.ofPred_and,_root_.Set.ofPred_forall]
  exact .inter
    (MeasurableSet.iInter fun _ => measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _))
    (MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _))

lemma wins_diff (c : C) (x : C → ℝ) :
    (fun j => x j - x c) ∈ wins c ↔ x ∈ wins c := by
  simp [wins]

end Prob

variable {ι : Type}

namespace Round

variable (r : Round ι)

/-- Center covariance. Independent of bin. -/
def corr (c d : r.Cell) : ℝ := 1 - |r.center 0 c - r.center 0 d|

lemma corr_self (c) : r.corr c c = 1 := by simp [corr]

lemma corr_def (b c d) : r.corr c d = 1 - |r.center b c - r.center b d| := by
  simp [corr, center_dist]

structure CenterLaw (P : Measure (r.Cell → ℝ)) : Prop where
  gaussian : IsGaussian P
  mean : ∀ c, avg P (coord c) = 0
  cov : ∀ c d, cvs P (coord c) (coord d) = r.corr c d

lemma CenterLaw.unique {r : Round ι} {P Q} (hP : r.CenterLaw P)
    (hQ : r.CenterLaw Q) : P = Q := by
  let := hP.gaussian
  let := hQ.gaussian
  exact gaussian_ext_coord
    (fun i => (hP.mean i).trans (hQ.mean i).symm)
    (fun i j => (hP.cov i j).trans (hQ.cov i j).symm)

end Round

variable {r : Round ι}

namespace Stage
variable [Fintype ι] (s : Stage r)

def hit (z : ℝ) (c : r.Cell) : Set (r.Cell → ℝ) := {x | s.cut z ≤ x c}

lemma mhit (z c) : MeasurableSet (s.hit z c) :=
  measurableSet_le measurable_const (measurable_pi_apply c)

open scoped Classical in
def ticket (c : r.Cell) : ℝ :=
  if h : ∃ P, r.CenterLaw P then h.choose.real (s.hit 0 c ∩ wins c)
  else s.q

def purse : ℝ := ∑ c, s.ticket c

def prize : ℝ := r.k * s.purse

def advance : ℝ := s.prize * ∏ i, s.K i

lemma ticket_eq {P} (hP : r.CenterLaw P) (c) :
    s.ticket c = P.real (s.hit 0 c ∩ wins c) := by
  have h : ∃ P, r.CenterLaw P := ⟨P,hP⟩
  rw [ticket, _root_.dite_eq_left h, h.choose_spec.unique hP]

lemma mass_eq {P : Measure (r.Cell → ℝ)} [IsFiniteMeasure P] (z) :
    P.real (⋃ c, s.hit z c) = ∑ c, P.real (s.hit z c ∩ wins c) := by
  have : (⋃ c, s.hit z c) = ⋃ c, (s.hit z c ∩ wins c) := by
    ext x; simp only [mem_iUnion,mem_inter_iff]
    constructor
    · rintro ⟨d,hd⟩
      obtain ⟨c,h⟩ := exists_wins x
      exact ⟨c,le_trans hd (wins_le h d), h⟩
    · rintro ⟨c,h,_⟩; exact ⟨c,h⟩
  rw [this]
  exact measureReal_iUnion_fintype (fun _ _ h => disjoint_left.mpr
      fun _ hx hy => h (wins_unique hx.2 hy.2))
    (fun c => (s.mhit z c).inter (measurable_wins c))

lemma purse_eq {P} (hP : r.CenterLaw P) :
    s.purse = P.real (⋃ c, s.hit 0 c) := by
  let := hP.gaussian
  simp [purse,s.ticket_eq hP,mass_eq]

end Stage

namespace Round.Ok

private lemma pdf (A) : (gaussianReal 0 1).real A =
    ∫ x in A, gaussianPDFReal 0 1 x := by
  rw [Measure.real, gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]

variable [Fintype ι] (hr : r.Ok) (s : Stage r)
include hr

lemma gaussian_hit (z) :
    (gaussianReal 0 1).real (Ici (s.cut z)) ≤ s.q * exp (-z) := by
  have h := hr.T_pos s
  have hn := neg_lt_zero.mpr h
  rw [pdf, integral_Ici_eq_integral_Ioi]
  calc
    _ ≤ ∫ x in Ioi (s.cut z), exp (s.T^2/2) * exp (-s.T * x) :=
      integral_mono (integrable_gaussianPDFReal _ _).restrict
        ((integrableOn_exp_mul_Ioi hn _).const_mul _) fun x => by
          rw [gaussianPDFReal, ←exp_add, sub_zero, NNReal.coe_one, mul_one, mul_one]
          have hs : (√(2*π))⁻¹ ≤ 1 :=
            inv_le_one_of_one_le₀ (one_le_sqrt.mpr (by linarith only [two_le_pi]))
          refine (mul_le_of_le_one_left (exp_pos _).le hs).trans (exp_le_exp.mpr ?_)
          linarith only [sq_nonneg (s.T - x)]
    _ = _ := by
      rw [integral_const_mul, integral_exp_mul_Ioi hn, Stage.q, neg_mul, hr.T_mul_cut,
        neg_div_neg_eq]
      powerlog
      ring

private lemma gaussian_lower :
    s.q / 100 ≤ (gaussianReal 0 1).real (Ici (s.cut 0)) := by
  simp only [Stage.cut,zero_div,add_zero]
  have ht := hr.T_pos s
  have h : 0 < 1/s.T := by positivity
  have he : s.T * (1/s.T) = 1 := by field_simp
  let A := Icc s.T (s.T + 1/s.T)
  calc
    _ = ∫ _ in A, exp (-(s.T^2/2))/100 := by
      rw [setIntegral_const,Real.volume_real_Icc_of_le (by linarith),smul_eq_mul,
        add_sub_cancel_left,Stage.q]
      ring
    _ ≤ (gaussianReal 0 1).real A := by
      rw [pdf]
      refine setIntegral_mono_on (integrableOn_const (by simp [A]))
        (integrable_gaussianPDFReal _ _).integrableOn measurableSet_Icc ?_
      rintro x ⟨hx,hx'⟩
      rw [gaussianPDFReal, sub_zero, NNReal.coe_one,mul_one,mul_one]
      have he' : exp (-(s.T^2/2)) ≤ exp 2 * exp (-x^2/2) := by
        rw [←exp_add]; apply exp_le_exp.mpr
        have le : 1/s.T ≤ 1 := (div_le_one ht).mpr (hr.T_one s)
        nlinarith
      have hp : √(2*π) ≤ 3 :=
        (sqrt_le_iff.mpr ⟨by norm_num,by linarith only [pi_le_four]⟩)
      have he2 : exp 2 ≤ 10 := by
        rw [show (2:ℝ)=1+1 by norm_num, exp_add]
        nlinarith only [exp_one_lt_d9,exp_pos 1]
      refine (div_le_div_of_nonneg_right he' (by norm_num)).trans ?_
      rw [mul_div_right_comm]
      gcongr
      rw [← one_div, div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith only [exp_pos 2, hp, he2]
    _ ≤ _ := measureReal_mono Icc_subset_Ici_self

omit hr in
private lemma mass_hit {P} (hP : r.CenterLaw P) (z c) :
    P.real (s.hit z c) = (gaussianReal 0 1).real (Ici (s.cut z)) := by
  let := hP.gaussian
  have h := map_normal P (coord c)
  rw [hP.mean, hP.cov, corr_self, toNNReal_one] at h
  rw [← h, Measure.real, Measure.real, Measure.map_apply (coord c).continuous.measurable measurableSet_Ici]
  rfl

lemma ticket_le (c) : s.ticket c ≤ s.q := by
  rw [Stage.ticket]
  split
  case isTrue h =>
    let := h.choose_spec.gaussian
    refine (measureReal_mono inter_subset_left).trans ?_
    rw [mass_hit s h.choose_spec]
    simpa using hr.gaussian_hit s 0
  exact le_rfl

lemma purse_le : s.purse ≤ r.M * s.q := calc
  _ ≤ ∑ _ : r.Cell, s.q := Finset.sum_le_sum fun c _ => hr.ticket_le s c
  _ = _ := by simp [Cell]

private lemma pair {P} (hP : r.CenterLaw P) (c d)
    (hp : r.L^4 / s.T^2 ≤ |r.center 0 c - r.center 0 d|) :
    P.real (s.hit 0 c ∩ s.hit 0 d) ≤ exp (-(s.T^2/2 + r.L^4/4)) := by
  let := hP.gaussian
  have ht := hr.T_pos s
  let X := (s.T/2) • (coord c + coord d)
  refine chernoff _ X ((s.mhit _ _).inter (s.mhit _ _)) ?_
  rintro x ⟨hx,hy⟩
  have h : s.T^2 ≤ X x := by
    change s.cut 0 ≤ x c at hx
    change s.cut 0 ≤ x d at hy
    simp only [Stage.cut,zero_div,add_zero] at hx hy
    change s.T^2 ≤ s.T/2*(x c + x d)
    nlinarith only [ht,hx,hy]
  suffices cg P X ≤ s.T^2/2 - r.L^4/4 from by linarith only [h,this]
  simp [cg,X,hP.mean,hP.cov,corr,abs_sub_comm (r.center 0 d) (r.center 0 c)]
  rw [div_le_iff₀ (by positivity)] at hp
  linarith only [hp]

private lemma small : r.M * exp (-(s.T^2/2 + r.L^4/4)) ≤ s.q/1000 := by
  have ht := hr.T_pos s
  have hp : (0:ℝ) < r.M := by exact_mod_cast r.M_pos
  rw [Stage.q]
  powerlog
  have h2 : 10000 ≤ r.L^2 := by nlinarith only [hr.hundred_le]
  have h4 : 10000 * r.L^2 ≤ r.L^4 := by
    simpa [← pow_add] using mul_le_mul_of_nonneg_right h2 (sq_nonneg r.L)
  linarith only [hr.M_log, hr.T_log s, h4, hr.steps, hr.cliff]

private lemma sparse {P} (hP : r.CenterLaw P) (S : Finset r.Cell)
    (hp : ∀ c ∈ S, ∀ d ∈ S, c ≠ d →
      r.L^4 / s.T^2 ≤ |r.center 0 c - r.center 0 d|) :
    S.card * (s.q/1000) ≤ s.purse := by
  let := hP.gaussian
  let A := s.hit 0
  let B c := ⋃ d ∈ S.erase c, A c ∩ A d
  have m c : MeasurableSet (B c) :=
    .iUnion fun _ => .iUnion fun _ => (s.mhit _ _).inter (s.mhit _ _)
  have low (c) (hc : c ∈ S) : s.q/1000 ≤ P.real (A c \ B c) := by
    have e : P.real (B c) ≤ s.q/1000 := calc
      _ ≤ ∑ d ∈ S.erase c, P.real (A c ∩ A d) := measureReal_biUnion_finset_le ..
      _ ≤ ∑ _ ∈ S.erase c, exp (-(s.T^2/2 + r.L^4/4)) :=
        Finset.sum_le_sum fun d hd => by
          obtain ⟨ne,hd⟩ := Finset.mem_erase.mp hd
          exact hr.pair s hP c d (hp c hc d hd ne.symm)
      _ ≤ _ := by
        refine le_trans ?_ (hr.small s)
        rw [Finset.sum_const,nsmul_eq_mul]
        gcongr
        simpa [Cell] using Finset.card_le_univ (S.erase c)
    rw [measureReal_sdiff (iUnion₂_subset fun _ _ => inter_subset_left) (m c), mass_hit s hP]
    linarith only [e,hr.q_pos s,hr.gaussian_lower s]
  calc
    _ = ∑ _ ∈ S, s.q/1000 := by simp
    _ ≤ ∑ c ∈ S, P.real (A c \ B c) := Finset.sum_le_sum low
    _ ≤ _ := by
      rw [s.purse_eq hP, ← measureReal_biUnion_finset _
        (fun c _ => (s.mhit 0 c).diff (m c))]
      · exact measureReal_mono (iUnion₂_subset fun c _ => sdiff_subset.trans (subset_iUnion _ c))
      · intro c _ d hd ne
        exact disjoint_left.mpr fun x hx hy =>
          hx.2 (mem_iUnion₂.mpr ⟨d,Finset.mem_erase.mpr ⟨ne.symm,hd⟩,hx.1,hy.1⟩)

open Stage

lemma prize_lb : s.T^2 / (1000*r.L^6) * s.q ≤ s.prize := by
  obtain ⟨S,hs,hp⟩ := hr.pack s
  have := hr.q_pos s
  have hk : (0:ℝ) < r.k := by exact_mod_cast r.k_pos
  calc
    _ = r.k * (s.T^2 / (r.k * r.L^6) * (s.q/1000)) := by field_simp
    _ ≤ r.k * (S.card * (s.q/1000)) := by gcongr
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ hk.le
      by_cases h : ∃ P, r.CenterLaw P
      · exact hr.sparse s h.choose_spec S (hp 0)
      simp [purse,ticket,h,Cell]
      gcongr
      · simpa [Cell] using Finset.card_le_univ S
      · linarith

lemma q_le_purse : s.q ≤ s.purse := by
  have := hr.q_pos s
  have hk : (0:ℝ) < r.k := by exact_mod_cast r.k_pos
  suffices (r.k:ℝ) ≤ s.T^2 / (1000*r.L^6) by
    apply le_of_mul_le_mul_left _ hk
    exact (mul_le_mul_of_nonneg_right this (hr.q_pos s).le).trans (hr.prize_lb s)
  refine hr.k_L.trans ?_
  stage_pos hr s
  powerlog
  linarith only [hr.steps,hr.climb s]

lemma purse_pos : 0 < s.purse := (hr.q_pos s).trans_le (hr.q_le_purse s)

lemma prize_pos : 0 < s.prize :=
  mul_pos (by exact_mod_cast r.k_pos) (hr.purse_pos s)

lemma advance_pos : 0 < s.advance :=
  mul_pos (hr.prize_pos s) (Finset.prod_pos fun i _ => hr.K_pos s i)

lemma M_le_prize : r.M * s.q ≤ r.L^26 * s.prize := by
  have hp : (0:ℝ) < r.M := by exact_mod_cast r.M_pos
  stage_pos hr s
  have := hr.q_pos s
  have := hr.prize_pos s
  have m := hr.M_hi s
  have p := hr.prize_lb s
  powerlog m p ⊢
  linarith only [m,p,hr.steps]

end Round.Ok

attribute [irreducible] Stage.ticket Stage.purse Stage.prize Stage.advance

end BSD.H.Restrict

end OAI.NumberTheory.BirchSwinnertonDyer
