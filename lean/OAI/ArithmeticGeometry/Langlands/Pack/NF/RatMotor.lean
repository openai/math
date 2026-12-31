module

public import OAI.ArithmeticGeometry.Langlands.Pack.RatSensors

/-!
# Number phase mechanism

Tuning phases on a word integer v multiplied by a scalar whose
coordinates have bounded height and denominators. Uniform over
scalars with a common denominator reserve.
-/

@[expose] public section
noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Pack.NF

open Real

variable {E K : Type} [Field E] [NumberField E] [NontriviallyNormedField K]

/-- A scalar fits given cost and denominator reserves. -/
structure Ready (x : E) (d : Bill) (M : ℝ) : Prop where
  height : htE x ≤ M
  paid : ∀ i, due (coord x i) ≤ d

variable {M : ℝ} {d : Bill}

theorem Fits.zmul {x : E} {L : ℝ} (hx : Fits x L) {v : ℤ} (hv : |(v : ℝ)| ≤ exp M) :
    Fits (v*x) (L+M) := by
  refine ⟨(isIntegral_intCast _).mul hx.int,?_⟩
  have h := wide_smul v x
  rw [Rat.smul_def,Rat.cast_intCast,Rat.cast_intCast] at h
  apply h.trans
  rw [exp_add, mul_comm (exp L)]
  exact mul_le_mul hv hx.wide (wide_nonneg _) (exp_pos _).le

theorem Ready.fits {x : E} (hx : Ready x d M) (hd : tariff.cost d ≤ M)
    {v : ℤ} (hv : |(v : ℝ)| ≤ exp M) :
    Fits (pay d * (v*x)) (3*M) := by
  rw [mul_left_comm]
  exact ((fits_paid hx.paid).zmul hv).mono (by linarith [hx.height])

/-- Shift spelling. -/
def stroke (u : K) (v : ℤ) := u * v

theorem stroke_one (u : K) : stroke u 1 = u := by simp [stroke]

theorem stroke_sub (u : K) (v w : ℤ) :
    stroke u v - stroke u w = stroke u (v-w) := by simp [stroke,mul_sub]

theorem stroke_bound [Ground K] {u : K} (hu : ‖u‖ ≤ exp (-2*M))
    (h : 0 ≤ M) {v : ℤ} (hv : |(v : ℝ)| ≤ exp M) :
    ‖stroke u v‖ ≤ exp (-M) := by
  rw [stroke,norm_mul]
  have g := (int_le_bump K hv).trans (bump_bounds K (one_le_exp h)).2
  exact (mul_le_mul hu g (norm_nonneg _) (exp_pos _).le).trans_eq
    (by rw [← exp_add]; congr 1; ring)

/-- Ability to shift and phase simulate. -/
structure Motor (f : E →+* K) (b : PhaseBase K) (C : ℝ) : Prop where
  large : 8 ≤ C
  tune : ∀ M : ℝ, C ≤ M → ∃ u : K, exp (-8*M) ≤ ‖u‖ ∧ ‖u‖ ≤ exp (-2*M)
  dial : ∀ (M : ℝ) (u : K) (d : Bill), C ≤ M → exp (-8*M) ≤ ‖u‖ → tariff.cost d ≤ M →
    ∀ Ψ : E →+ Tor, ∃ a : K, ‖a‖ ≤ exp (C*M/2) ∧
      ∀ x : E, Ready x d M → ∀ v : ℤ, |(v : ℝ)| ≤ exp M →
        dist (b (a * (f x * stroke u v))) (Ψ (v*x)) ≤ exp (-8*M)

theorem motor [Ground K] (f : E →+* K) {b : PhaseBase K} (hb : GoodPhase b) :
    ∃ C, Motor f b C := by
  obtain ⟨P,hP,probe⟩ := probeBound f hb
  obtain ⟨D,hD,h⟩ := shell K
  refine ⟨16*P+D,by linarith,?_,?_⟩
  · intro M hM
    obtain ⟨u,hu,lo⟩ := h _ (exp_pos (-2*M))
    refine ⟨u,le_of_mul_le_mul_right (le_trans ?_ lo) hD,hu⟩
    apply le_trans (mul_le_mul_of_nonneg_left (show D ≤ exp D by linarith [add_one_le_exp D])
      (exp_pos _).le)
    rw [← exp_add, exp_le_exp]; linarith
  · intro M u d hM hu hd Ψ
    have hp : (pay d : ℝ) ≤ exp (8*M) := by
      rw [← exp_cost,exp_le_exp]; linarith
    rw [neg_mul] at hu
    obtain ⟨a,ha,he⟩ := probe _ (pay d) u (by linarith) (pay_pos _) hp hu Ψ
    have h0 : 0 ≤ M := by linarith
    refine ⟨a,ha.trans (exp_le_exp.mpr (by linarith [mul_nonneg hD.le h0])),
      fun x hx v hv ↦ ?_⟩
    have eq : f x * stroke u v = u * f (v*x) := by
      rw [stroke,map_mul,map_intCast]; ring
    rw [eq,neg_mul]
    exact he _ ((hx.fits hd hv).mono (by linarith))

namespace Motor

variable {f : E →+* K} {b : PhaseBase K} {C : ℝ} (h : Motor f b C) {u : K}

include h

theorem residue (hM : C ≤ M) (hu : exp (-8*M) ≤ ‖u‖) (hd : tariff.cost d ≤ M)
    (i : Axis E) (y : E) (hy : Ready y d M) (n : ℕ) [NeZero n] {w : Bill}
    (hw : Packet w (due (coord y i))) (hn : n ∣ pay w) :
    ∃ a : K, ‖a‖ ≤ exp (C*M/2) ∧
      (∀ v : ℤ, |(v : ℝ)| ≤ exp M →
        dist (b (a * (f y * stroke u v))) (ZMod.toAddCircle (v : ZMod n)) ≤ exp (-8*M)) ∧
      ∀ x : E, Ready x d M → Disjoint w.support (due (coord x i)).support →
        ∀ v : ℤ, |(v : ℝ)| ≤ exp M → dist (b (a * (f x * stroke u v))) 0 ≤ exp (-8*M) := by
  obtain ⟨Ψ,onY,off⟩ := residue_sensor i y n (hy.paid i) hw hn
  obtain ⟨a,ha,g⟩ := h.dial _ _ _ hM hu hd Ψ
  exact ⟨a,ha,fun v hv ↦ by rw [← onY]; exact g y hy v hv,
    fun x hx dis v hv ↦ by rw [← off x (hx.paid i) dis v]; exact g x hx v hv⟩

/-- Local case for testing a single letter. -/
theorem letter (hM : C ≤ M) (hu : exp (-8*M) ≤ ‖u‖) (hd : tariff.cost d ≤ M)
    (i : Axis E) (y : E) (hy : Ready y d M) (p : Nat.Primes)
    (hp : p ∈ (due (coord y i)).support) :
    ∃ a : K, ‖a‖ ≤ exp (C*M/2) ∧
      dist (b (a * (f y * u))) (↑((p.val : ℝ)⁻¹) : Tor) ≤ exp (-8*M) ∧
      ∀ x : E, Ready x d M → p ∉ (due (coord x i)).support →
        dist (b (a * (f x * u))) 0 ≤ exp (-8*M) := by
  let : NeZero p.val := ⟨p.prop.pos.ne'⟩
  have hn : p.val ∣ pay (Finsupp.single p (due (coord y i) p)) := by
    rw [pay_single]
    exact dvd_pow_self _ (Finsupp.mem_support_iff.mp hp)
  obtain ⟨a,ha,g,j⟩ := h.residue hM hu hd i y hy p.val (Packet.single _ _) hn
  have hv : |((1 : ℤ) : ℝ)| ≤ exp M := by
    simpa using one_le_exp (show 0 ≤ M by linarith [h.large])
  specialize g 1 hv
  rw [ZMod.toAddCircle_intCast,stroke_one, Int.cast_one, one_div] at g
  refine ⟨a,ha,g,fun x hx xo ↦ ?_⟩
  rw [← stroke_one u]
  exact j x hx (Finset.disjoint_left.mpr fun _ ht ↦ (support_single ht) ▸ xo) 1 hv

end Motor
end OAI.ArithmeticGeometry.Langlands.Pack.NF
