module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.PacketBase
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Round
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Grain.Reduction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Dyadic

noncomputable section

/-!
Specialize the shared-parameter dyadic estimate for moving intervals.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet

open Real Filter

lemma sweep (e : Axis) {t : ℝ} (ht : 400 ≤ t) {m : ℕ} (hm : 0 < m) :
    ∃ w : Wave, w.e = e ∧ w.a = exp t / m ∧ w.L = 6*t ∧
      ∀ x ∈ Set.Icc 0 2, ∃ θ : ℝ, 0 < θ ∧ θ < exp (-5*t) ∧
        (w.band m x).a = exp t * (1-θ) ∧ (w.band m x).b = exp t * (3/2+θ) := by
  let s := exp (-(6*t))
  have pos : 0 < s := exp_pos _
  have small : s ≤ 1/400 := by
    unfold s; rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (6*t)])
  obtain ⟨w,E,a,L,on⟩ := Wave.affine e (by positivity : 0 < exp t / m)
    (by linarith : 1 ≤ 6*t) (1-s) (3/2+s) s (by linarith)
    (by unfold s; rw [← exp_add]; simp) (by linarith) (by linarith) (by linarith) (by linarith)
  refine ⟨w,E,a,L,?_⟩
  rintro x ⟨l,r⟩
  obtain ⟨l',r'⟩ := on x ⟨l,by linarith⟩
  rw [w.band_a hm,w.band_b hm,a,l',r',mul_div_cancel₀ _ (by positivity)]
  refine ⟨(x+1)*s,by positivity,?_,by ring,by ring⟩
  calc
    _ < exp t * s := by gcongr; linarith [add_one_le_exp t]
    _ = _ := by unfold s; rw [← exp_add]; congr 1; ring

/-- Mega surcharge makes the entropy error exponentially small,
even paying for the fixed fields and for multiplicity. -/
lemma afford {m t K x : ℝ} (hm : 0 ≤ m) (ht : 400 ≤ t)
    (cost : 6*K ≤ t) (hi : m * exp (-t/2) ≤ 2)
    (ok : exp (8*t) * x ≤ 3 * (K*t*m)) : x ≤ exp (-t) := by
  have tp : 0 < t := by linarith
  rw [neg_div,exp_neg,← div_eq_mul_inv,div_le_iff₀ (by positivity)] at hi
  apply le_of_mul_le_mul_left _ (exp_pos (8*t))
  calc
    _ ≤ t/2 * t * m := by linear_combination ok + (t/2 * m) * cost
    _ ≤ t/2 * t * (2 * exp (t/2)) := by gcongr
    _ = t^2 * exp (t/2) := by ring
    _ ≤ exp t ^ 2 * exp (t/2) := by gcongr; linarith [add_one_le_exp t]
    _ ≤ _ := by rw [← exp_nat_mul,← exp_add,← exp_add,exp_le_exp]; push_cast; linarith

variable {F : Type} [Field F] [NumberField F] [Places F] [IsGalois ℚ F]

local notation "d" => (Module.finrank ℚ F : ℝ)
public theorem moving_impl (e : Axis) (b : Basis F) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop, ∀ m : ℕ,
      (∃ k : ℕ, m = 2^k) → t^3 ≤ m → m * exp (-t/2) ≤ 2 →
      ∃ (θ : ℝ) (I : Band), 0 < θ ∧ θ < exp (-5*t) ∧
        I.a = exp t * (1-θ) ∧ I.b = exp t * (3/2+θ) ∧
        ∀ (g : F →ₐ[ℚ] F) (n : ℕ), 0 < n →
          ∃ q, Possible b g ⟨.full e,⟨I,m⟩,n⟩ q ∧
            d * log n - m * I.len - exp (-t) ≤ q.E ∧
            q.h - (m * I.mass / d) * q.E ≤ C * t * (m * exp (-t/2))^2 := by
  let S (g : F →ₐ[ℚ] F) := market b g
  let := Fintype.ofFinite (F →ₐ[ℚ] F)
  obtain ⟨R,gr⟩ := Grain.exists_for b
  let c := dyadicCost rigCost * ∑ g, (S g).d
  have cn : 0 ≤ c := mul_nonneg (dyadicCost_pos _).le
    (Finset.sum_nonneg fun g _ => (S g).pos.le)
  let K := 7*c + 1
  have kp : 0 < K := by unfold K; positivity
  refine ⟨3*K,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 400,eventually_ge_atTop R,eventually_ge_atTop (6*K)]
    with t ht tr cost m power lo hi
  have tp : 0 < t := by linarith
  have limit : DyadicLimit m (exp (8*t)) := by
    intro y hy h
    have : t ≤ y := by by_contra! lt; exact (lo.trans h).not_gt (by gcongr)
    gcongr
  have hm : 0 < m := by obtain ⟨k,e⟩ := power; rw [e]; positivity
  obtain ⟨w,E,a,L,u⟩ := sweep e ht hm
  have budget : c * (R+w.L) * m ≤ K * t * m := by
    rw [L]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold K
    linarith only [mul_le_mul_of_nonneg_left tr cn,tp]
  obtain ⟨x,hx,shared⟩ := w.shared S (fun g => market_rig g gr le_rfl) power
    (by positivity) (by positivity) limit budget
  obtain ⟨θ,p,r,l,b'⟩ := u x hx
  subst e
  refine ⟨θ,w.band m x,p,r,l,b',?_⟩
  intro g n hn
  obtain ⟨q,hq,X,D⟩ := shared g n hn
  refine ⟨q,hq,?_,?_⟩
  · have k := afford (by positivity) ht cost hi D
    rw [Request.D,Request.U,w.share,one_mul] at k
    exact sub_le_comm.mp k
  · apply le_of_mul_le_mul_left _ w.pos
    refine X.trans_eq ?_
    rw [a,mul_pow (m:ℝ),pow_two (exp _),← exp_add,add_halves,exp_neg]
    field_simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet
