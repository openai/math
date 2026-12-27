module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Discrepancy.Discrepancy
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Balance.Feed
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Balance.Truncate
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box.Cone
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.P5RecoveryTarget
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Discrepancy.Count

/-!
# Spectral discrepancy via balancing
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Balance
open Finset Real Filter Topology
set_option autoImplicit false

open Moment Discrepancy
variable {a b ℓ : ℝ}

lemma louder {R : ℝ} {c : ℕ → ℂ} {w : ℝ → ℝ}
    (s : Scale R ℓ) (H : Solution a b ℓ c w)
    (i j : Fin (d R ℓ)) :
    ‖((exp (a*ℓ) : ℝ) : ℂ) * root w (center R ℓ i) * root w (-center R ℓ j)‖ ≤
      exp ((6*ℓ + u R ℓ i - u R ℓ j - h a ℓ)*(b+50*a)) := by
  let x := center R ℓ i
  let y := -center R ℓ j
  have hxy : -ℓ ≤ x + y := by
    unfold x y center
    linarith [(s.u_mem i).1,(s.u_mem j).2]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.norm_real, norm_eq_abs,
    abs_of_pos (mul_pos (mul_pos (exp_pos _) (H.positive _)) (H.positive _)), mul_assoc]
  have e := H.gain x y hxy
  rw [exp_sub, le_div_iff₀' (exp_pos _),
    show t ℓ+x+y = 6*ℓ + u R ℓ i - u R ℓ j by unfold t x y center; ring] at e
  exact e

lemma left (T U : Target) (z : ℂ) (hn : T.m z ≠ U.m z) : z.re ≤ 1/2 := by
  by_cases h : T.m z = 0
  · rw [h] at hn
    exact U.radio.weak_left z hn.symm
  · exact T.radio.weak_left z h

lemma price {R θ : ℝ} (s : Scale R ℓ)
    (cap : 1/2 + θ ≤ 1) (small : 10^10*ℓ ≤ exp (2*ℓ)) :
    R * exp (-10*ℓ) * (10^10*d R ℓ*ℓ*exp (8*ℓ*(1/2+θ))/R) ≤ d R ℓ := by
  have := s.Rpos
  calc
    _ = d R ℓ * ((10^10*ℓ)*exp (-10*ℓ + 8*ℓ*(1/2+θ))) := by rw [exp_add]; field_simp
    _ ≤ _ := by
      apply mul_le_of_le_one_right s.dpos.le
      refine (mul_le_mul_of_nonneg_right small (exp_pos _).le).trans ?_
      rw [← exp_add, exp_le_one_iff]
      linarith [mul_le_mul_of_nonneg_left cap s.Lpos.le]

variable (T U : Target)

lemma at_segment {Y R L D ρ : ℝ} {M : ℕ}
    (prior : SegmentPrior (T.m - U.m) M Y R L)
    (hL : 1 ≤ L) (hR : exp (100*ℓ) ≤ R)
    (H : Ready a b ℓ (lead T U Y))
    (hlo : 10^8 * ((M : ℝ)+1) ≤ h a ℓ)
    (room : 10^8 * ((M : ℝ)+1)*L ≤ h a ℓ * min R (D-(b+50*a)))
    (hp : 0 < ρ) (detect : WeightedDetects a ρ ℓ)
    (amp : 2 < exp (a*ℓ) * ρ) (small : 10^10*ℓ ≤ exp (2*ℓ)) :
    Signal (T.m - U.m) (box Y R D) ((ρ/2)*R*ℓ) (R*exp (-10*ℓ)) := by

  have len : 1 ≤ h a ℓ := by linarith only [hlo,Nat.cast_nonneg (α:=ℝ) M]
  have hi : h a ℓ ≤ ℓ := by
    unfold h
    apply mul_le_of_le_one_left H.toRoom.pos.le
    linarith only [H.toRoom.a_le]
  have scale : Scale R ℓ := ⟨len.trans hi, hR⟩
  have pos := scale.Lpos
  have rp := scale.Rpos
  have dp := scale.dpos
  have hiℓ : ℓ ≤ log R / 100 := by linarith only [(le_log_iff_exp_le rp).mpr hR]
  have big : 1000 ≤ R := by
    have ll : 100 ≤ ℓ := by linarith only [hi,hlo,Nat.cast_nonneg (α:=ℝ) M]
    linarith only [ll,hR,add_one_le_exp (100*ℓ)]
  let θ := b + 50*a
  have θp : 0 ≤ θ := by unfold θ; linarith only [H.a_pos,H.b_pos]
  have cap : 1/2 + θ ≤ 1 := by unfold θ; linarith only [H.limit]

  obtain ⟨w,wk⟩ := H.solution
  let μ : ℂ := exp (a*ℓ)
  let Φ := Box.cone R (h a ℓ)
  let A := weightRow R ℓ (root w) (total R ℓ (t ℓ) Φ (lead T U Y))
  obtain ⟨col,dual⟩ := Box.gain_dual T U M Y L R D ℓ (h a ℓ) θ (1/2)
    (left T U) prior hL hlo hi hiℓ (by linarith only [big]) room θp (by norm_num) cap
    (u R ℓ) scale.u_mem
    (fun i => μ * root w (center R ℓ i)) (fun j => root w (-center R ℓ j))
    (louder scale wk) (μ • A) (fun i j => by

      simp only [A, weightRow, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
        total_apply, lead, mul_assoc]
      rfl)
  rw [Fintype.card_fin] at dual
  refine signal (r:=10^10*d R ℓ*ℓ*exp (8*ℓ*(1/2+θ))/R) (by positivity) (by positivity)
    (fun K hK => ?_)
  have lo (v : ℝ) (hv : |v| ≤ 1 / √R) : phi (R*v)/2 ≤ ‖Φ v‖ := by
    have hv' : ‖Φ v‖ = phi (R*v) := (Box.cone_spec len big v).2.1 hv
    rw [← hv']
    exact half_le_self (norm_nonneg _)
  obtain ⟨s,pay⟩ := wk.pays hR
  obtain ⟨ζ,hζ,P,kill,peek⟩ := detect R hR (t ℓ) Φ (lead T U Y) (root w) s
    (fun v => (Box.cone_spec len big v).1) lo pay K
    (by linarith only [hK, mul_le_mul_of_nonneg_left scale.le_d hp.le]) col
  obtain ⟨f,test,z,upper⟩ := dual P ζ hζ.le
  refine ⟨f,test,fun v hv => z v (kill v hv),?_⟩
  rw [smul_comm ζ μ, map_smul, smul_eq_mul, Complex.re_ofReal_mul] at upper
  have val : 2*d R ℓ <
      (∑' z, (T.m-U.m) z * f z) + d R ℓ * exp (-5*L) := calc
    _ < exp (a*ℓ) * (ρ * d R ℓ) := by rw [← mul_assoc]; exact mul_lt_mul_of_pos_right amp dp
    _ ≤ _ := (mul_le_mul_of_nonneg_left peek (exp_pos _).le).trans upper

  have err : (d R ℓ : ℝ) * exp (-5*L) ≤ d R ℓ :=
    mul_le_of_le_one_right dp.le (exp_le_one_iff.mpr (by linarith only [hL]))
  exact (price scale cap small).trans_lt (by linarith only [val,err])

public theorem segment (hne : ¬ T.A.Isogenous U.A)
    (g : ℕ) (hg : 1 ≤ g) (ht : T.g ≤ g) (hu : U.g ≤ g)
    (δ : ℝ) (hd : 0 < δ) (hd' : δ < 1/(16*(g:ℝ)^2)) (M : ℕ) :
    ∃ c > 0, ∃ C > 0, ∀ᶠ ℓ : ℝ in atTop, ∀ Y R D L : ℝ,
      1 ≤ L → SegmentPrior (T.m - U.m) M Y R L →
      exp (100*ℓ) ≤ R →
      C * L ≤ ℓ * min R (D - (1/2-δ)) →
      Signal (T.m - U.m) (box Y R D) (c*R*ℓ) (R*exp (-10*ℓ)) := by
  let G := 1/(16*(g:ℝ)^2)
  have gp : 1 ≤ (g:ℝ) := by exact_mod_cast hg
  have bound : G ≤ 1/16 := by
    unfold G
    gcongr
    nlinarith
  change δ < G at hd'
  let a := (G - δ) / 100
  let b := 1/2 - δ - 50*a
  have ha : 0 < a := by unfold a; linarith
  have hb : 0 < b := by unfold b a; linarith

  have limit : b + 50*a ≤ 1/2 := by unfold b; linarith
  have gap : 1/2-b < G := by unfold b a; linarith
  obtain ⟨ρ,hp,hw⟩ := weighted a ha (by linarith)
  have grow : Tendsto (fun ℓ => exp (a*ℓ) * ρ) atTop atTop :=
    (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop ha)).atTop_mul_const hp
  have tall : Tendsto (h a) atTop atTop := tendsto_id.const_mul_atTop (by positivity)
  refine ⟨ρ/2, by positivity, 10^8 * ((M:ℝ)+1)/(50*a), by positivity, ?_⟩
  filter_upwards [feed T U hne g hg ht hu a b ha hb limit gap, hw,
    grow.eventually (eventually_gt_atTop 2),
    tall.eventually (eventually_ge_atTop (10^8 * ((M:ℝ)+1))),
    exp_room (show (0:ℝ) < 2 by norm_num) (10^10)]
    with ℓ ready detect amp hlo small Y R D L hL prior hR room
  apply at_segment T U prior hL hR (ready Y) hlo _ hp detect amp small
  rw [h, show b+50*a = 1/2-δ from sub_add_cancel .., mul_assoc (50*a),
    ← div_le_iff₀' (by positivity), ← div_mul_eq_mul_div]
  exact room

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Balance
