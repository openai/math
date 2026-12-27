module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.CuspTools
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Extension.Extension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Cusp.Distortion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Twist
import Mathlib.Analysis.Analytic.Constructions

/-!
Extension of untwisted flags. On centered disks with basis from a central
orthonormal frame, twist displacement stays small by interpolation using
bounded moderately-sized powers. Thus we have the packets needed to extend.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS
open Set Filter Topology Matrix
open scoped Matrix.Norms.Operator ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {w : ι → ℤ} {B M : Matrix ι ι ℂ} {F : ℂ → Fil ι}


namespace Cusp
open Extension Metric
local notation "Sq" => Matrix ι ι ℂ

private lemma bin_conj (d : ℕ) {x y g : Sq} (h : SemiconjBy g x y) (z : ℂ) :
    SemiconjBy g (binTwist d x z) (binTwist d y z) := by
  rw [SemiconjBy,binTwist,binTwist,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ =>
    ((h.sub_right (.one_right _)).pow_right i).smul_right _

private lemma bin_small (d : ℕ) (C ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : Sq, ‖x‖ ≤ C → ∀ z, ‖z‖ ≤ δ →
      ‖binTwist d x z - binTwist d x 0‖ < ε := by
  have c : Continuous (fun p : Sq × ℂ => binTwist d p.1 p.2) := by
    refine continuous_finsetSum _ fun i _ => ?_
    have poly := IsPoly.polynomial (descPochhammer ℂ i)
    have cp := continuous_iff_continuousAt.mpr fun z => (poly.analyticAt z).continuousAt
    have f := (cp.comp (show Continuous (Prod.snd : Sq × ℂ → ℂ) from continuous_snd)).div_const
      (i.factorial : ℂ)
    have g : Continuous (fun p : Sq × ℂ => (p.1 - 1)^i) := by fun_prop
    exact f.smul g
  obtain ⟨δ,hδ,b⟩ := Metric.uniformContinuousOn_iff.mp
    (((isCompact_closedBall 0 C).prod
      (isCompact_closedBall 0 1)).uniformContinuousOn_of_continuous c.continuousOn)
    ε hε
  refine ⟨min 1 (δ/2),by positivity, fun x hx z hz => ?_⟩
  rw [← dist_eq_norm]
  refine b (x,z) ⟨by simpa,by simpa using (le_min_iff.mp hz).1⟩
    (x,0) ⟨by simpa,by simp⟩ ?_
  rw [Prod.dist_eq]
  simp
  exact ((le_min_iff.mp hz).2).trans_lt (half_lt_self hδ)

private lemma tip_im (n : ℕ) : (tip n).im = n := by simp [tip]

private lemma tip_norm (n : ℕ) : ‖tip n‖ = n := by simp [tip]

private lemma tip_sector : Tendsto tip atTop (sector 0) := by
  unfold tip
  simpa [Function.comp_def] using
    (sector_ray (a := 0) le_rfl).comp tendsto_natCast_atTop_atTop

private lemma tip_high : Tendsto tip atTop high := tip_sector.mono_right (sector_le_high _)

variable (h : Cusp w B M F) {e : ℕ}
include h

private lemma twist_near (he : UnipTurn M e) (ε : ℝ) (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in atTop, ∀ {g : Sq}, Ortho w B (F (tip n)) g →
      ∀ t, ‖t‖ ≤ a*n → ∃ A, twist M t * g = g*A ∧ ‖A-1‖ < ε := by
  obtain ⟨C,hC⟩ := h.powers_bound e
  obtain ⟨d,hd⟩ := he.2
  obtain ⟨δ,hδ,b⟩ := bin_small (ι := ι) d C ε hε
  have hep : 0 < (e:ℝ) := by exact_mod_cast he.pos
  refine ⟨δ*e,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0,tip_high.eventually hC] with n hn bpow
  intro g hg t ht
  let x := g⁻¹ * (M^(e*n) * g)
  have bx : ‖x‖ ≤ C := bpow g hg _ (by rw [Nat.cast_mul,tip_im])
  have c : SemiconjBy g x (M^(e*n)) := mat_mul_cancel hg.isUnit _
  have hd' : (M^(e*n) - 1)^d = 0 := by rw [pow_mul]; exact nil_index_power hd _
  let q := ((e*n:ℕ):ℂ)
  have eq (t : ℂ) : twist M t * g = g * binTwist d x (t/q) := by
    rw [twist_binTwist (Nat.mul_pos he.pos hn) hd']
    exact (bin_conj d c _).symm
  have t0 := eq 0
  rw [zero_div,he.quasi.twist_zero,one_mul] at t0
  have z : binTwist d x 0 = 1 := hg.isUnit.mul_left_cancel (by rw [mul_one,t0.symm])
  refine ⟨_,eq t,?_⟩
  rw [← z]
  apply b x bx
  dsimp only [q]
  rw [norm_div,Complex.norm_natCast,Nat.cast_mul,div_le_iff₀ (by positivity),← mul_assoc]
  exact ht

private lemma central_growth :
    ∃ K : ℕ, ∀ᶠ n in atTop, ∀ {g : Sq}, Ortho w B (F (tip n)) g →
      ‖twist M (-(tip n)) * g‖ ≤ (n:ℝ)^K ∧
      ‖(twist M (-(tip n)) * g)⁻¹‖ ≤ (n:ℝ)^K := by
  obtain ⟨k,hk⟩ := h.growth_result 0
  obtain ⟨C,d,_,b⟩ := h.quasi_result.poly.bound
  refine ⟨d+1+k,?_⟩
  filter_upwards [tip_sector.eventually hk, tendsto_natCast_atTop_atTop.eventually
    ((eventually_ge_atTop C).and (eventually_ge_atTop 1))] with n hn hC
  intro g hg
  have a := hn g hg
  rw [tip_im] at a
  have bt (z : ℂ) (hz : ‖z‖ ≤ n) : ‖twist M z‖ ≤ (n:ℝ)^(d+1) := by
    rw [pow_succ']
    exact (b n hC.2 z hz).trans (mul_le_mul_of_nonneg_right hC.1 (by positivity))
  rw [Matrix.mul_inv_rev,← h.quasi_result.twist_neg,neg_neg,pow_add]
  constructor
  · exact (norm_mul_le ..).trans (mul_le_mul (bt _ (by rw [norm_neg,tip_norm]))
      (by linarith [norm_nonneg g⁻¹]) (norm_nonneg _) (by positivity))
  · rw [mul_comm ((n:ℝ) ^ _)]
    exact (norm_mul_le ..).trans (mul_le_mul (by linarith [norm_nonneg g])
      (bt _ (by rw [tip_norm])) (norm_nonneg _) (by positivity))

theorem arc_result (he : UnipTurn M e) : ∃ g, ArcFrames w M F e g := by
  let G := fun z => pushFil (twist M (-z)) (F z)
  have hq := he.quasi
  have hol : ∀ᶠ z in high, HolFilAt w G z := by
    filter_upwards [h.regular] with z hz
    exact hz.hol.push ((hq.poly.analyticAt _).comp analyticAt_id.neg)
      (Eventually.of_forall fun _ => hq.twist_unit _)
  have per : ∀ᶠ z in high, G (z + ((e:ℝ):ℂ)) = G z := by
    filter_upwards [h.ortho_pow,h.regular] with z hp hz
    obtain ⟨g,hg⟩ := hz.polar
    rw [Complex.ofReal_natCast]
    dsimp only [G]
    rw [(hp g hg e).flag,hg.flag,pushFil_colFil,pushFil_colFil,
      ← mul_assoc,← he.turn,← hq.twist_add,neg_add,add_assoc,neg_add_cancel,add_zero]
  obtain ⟨g,ag,ug,hg⟩ := extend (by exact_mod_cast he.pos) per hol (by
    intro ε hε
    let δ := min (ε/4) 1
    have pd : 0 < δ := by unfold δ; positivity
    obtain ⟨a,ha,ba⟩ := h.twist_near he δ pd
    obtain ⟨b,hb,bb⟩ := h.close_frame δ pd
    obtain ⟨K,hK⟩ := h.central_growth
    refine ⟨K,min a b,by positivity,?_⟩
    filter_upwards [ba,tip_high.eventually bb,hK,tip_high.eventually h.regular]
      with n bn cn kn hn
    obtain ⟨p,op⟩ := hn.polar
    refine ⟨_,op.toFrames.push (hq.twist_unit (-(tip n))),(kn op).1,(kn op).2,?_⟩
    intro z hz
    rw [mem_closedBall,dist_eq_norm] at hz
    obtain ⟨A,eA,bA⟩ := bn op (-(z-tip n)) (by
      rw [norm_neg]; exact hz.trans (by gcongr; exact min_le_left ..))
    obtain ⟨R,oR,bR⟩ := cn z (by
      rw [tip_im]; exact hz.trans (by gcongr; exact min_le_right ..)) p op
    refine ⟨A*R,?_,?_⟩
    · rw [mul_assoc,← mul_assoc p,← eA,mul_assoc,
          ← mul_assoc (twist M (-(tip n))),← hq.twist_add,
          show -(tip n) + -(z-tip n) = -z by abel]
      exact oR.toFrames.push (hq.twist_unit (-z))
    · have h₁ : δ ≤ ε/4 := min_le_left ..
      have h₂ : δ ≤ 1 := min_le_right ..
      have hbnd := (mat_cost_mul A R).trans
        (show _ ≤ (1+δ)*(1+δ) by gcongr)
      nlinarith)
  refine ⟨g,arcFrames_intro he.pos ag ug ?_⟩
  filter_upwards [hg] with z hz
  dsimp only [G] at hz
  have k := hz.push (hq.twist_unit z)
  rwa [← pushFil_mul,← hq.twist_add,add_neg_cancel,hq.twist_zero,pushFil_one] at k

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Cusp
