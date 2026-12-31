module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.Rails.Fare
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.WorldReflect
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.RawAPI

/-!
Rebate when seeing both prices inside a strip.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace World

open Assembly Oscillator Literal _root_.MeasureTheory Filter
open scoped NNRat

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable [Finite L] [∀ n, Finite (Ls n)]
variable {D : Stage p N κ} {w v : World D}
variable {x y : Raw p Ls} {l u d : ℝ}

/-- Re-upgrade with both complementary prices secured after taxation. Here b is
the tax (added to intercepts, so b is nonpositive). -/
def upgradeBill (l u : ℝ) (h : Price) (b : ℝ) : ℝ :=
  ∫ z in zone l u, (-b - |eval h z|)⁺ ∂(Λ Plane)

lemma tendsto_rebate (hout : 0 < l ∨ u < 0) (h : Price) :
    Tendsto (fun B =>
      B * (Λ Plane).real (zone l u) -
        (toll l u (-h - vert 0 B) + upgradeBill l u h (-B)))
      atTop (nhds (toll l u h + toll l u (-h))) := by
  have hg := (zone_eval hout h).abs
  let g (B : ℝ) := ∫ z in zone l u, min B |eval h z| ∂(Λ Plane)
  have eqn (B) : B * (Λ Plane).real (zone l u) = upgradeBill l u h (-B) + g B := by
    unfold upgradeBill g
    have hi : Integrable (fun z => (B-|eval h z|)⁺) ((Λ Plane).restrict (zone l u)) :=
      ((zone_const hout B).sub hg).pos_part
    rw [neg_neg, ← integral_add (g := fun z => min B |eval h z|) hi ((zone_const hout B).inf hg)]
    have e (v : ℝ) : (B-v)⁺+min B v = B := by
      rcases le_total B v with h|h
      · rw [posPart_eq_zero.mpr (sub_nonpos.mpr h),min_eq_left h,zero_add]
      · rw [posPart_eq_self.mpr (sub_nonneg.mpr h),min_eq_right h,sub_add_cancel]
    simp_rw [e]
    rw [setIntegral_const,smul_eq_mul,mul_comm]
  simp_rw [eqn,add_comm (upgradeBill ..) (g _),add_sub_add_right_eq_sub]
  suffices Tendsto g atTop (nhds (toll l u h + toll l u (-h))) by
    simpa using this.sub (toll_low l u (-h))
  rw [toll_pair hout]
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun B => ((zone_const hout B).inf hg).aestronglyMeasurable) ?_ hg ?_
  · filter_upwards [eventually_ge_atTop 0] with B hB
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min hB (abs_nonneg _))]
    exact min_le_right ..
  · filter_upwards with z
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop |eval h z|] with B hB
    exact (min_eq_right hB).symm

variable [Process] [Helpers] [Bose.NuAPI] [IncrementAPI]
variable [BaseLaw D.rawData] {a : Apt N} {h : Price}

lemma Rails.reupgrade {b : ℝ} (hy : w.Rails y l u (d+b))
    (hout : 0 < l ∨ u < 0)
    (hp : w.Secured a y (vert 0 (d+b) + h))
    (hn : w.Secured a y (vert 0 (d+b) + -h)) :
    w.Afford (D.full (0,0) y d) (upgradeBill l u h b) := by
  have hi : Integrable (fun z => (-b-|eval h z|)⁺) ((Λ Plane).restrict (zone l u)) :=
    ((zone_const hout (-b)).sub (zone_eval hout h).abs).pos_part
  have hc : incrementCost (w.Secured a y) (vert 0 d) ≤ ENNReal.ofReal (upgradeBill l u h b) := by
    rw [hy.cost_zone, upgradeBill,
      ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => posPart_nonneg _)]
    refine lintegral_mono fun z => ?_
    obtain ⟨k,hk,he⟩ : ∃ k, w.Secured a y (vert 0 (d+b) + k) ∧ eval k z = |eval h z| := by
      rcases abs_choice (eval h z) with e|e
      · exact ⟨_,hp,e.symm⟩
      · exact ⟨_,hn,(eval_neg ..).trans e.symm⟩
    refine (excess_le hk z).trans (ENNReal.ofReal_le_ofReal (le_trans ?_ (le_posPart _)))
    change eval (vert 0 d) z - eval _ z ≤ _
    rw [eval_add,he,eval_vert,eval_vert]
    linarith
  have hc0 : 0 ≤ upgradeBill l u h b := integral_nonneg (fun _ => posPart_nonneg _)
  obtain ⟨_,hg,ht⟩ := hy.high hout a d
  obtain ⟨v,hv,hd⟩ := increment_read (.of_le hg ht.le) hc hc0
  exact hv.afford (hy.live 0).isOpen.legal_full ((hy.extend hv.le).full hout hd)

variable [Nontrivial N] [PlusLaw D]

/-- Coupon for the two-price split of x using y. -/
lemma Rails.rebate (B : ℝ) (hx : w.Rails x l u d) (hy : w.Rails y l u (d + -B))
    (hout : 0 < l ∨ u < 0)
    (hp : w.Secured a y (vert 0 (d + -B) + h))
    (hn : w.Secured a (x-y) (vert 0 (d + -B) + -h)) :
    w.Afford (D.full (0,0) y d)
      (toll l u (-h - vert 0 B) + upgradeBill l u h (-B)) := by
  obtain ⟨v,hv,hg⟩ := hx.buy (h := -h - vert 0 B) (.inl hout) a
  rw [sub_eq_add_neg,vert_neg,neg_zero,add_comm (-h),← add_assoc,vert_add,zero_add] at hg
  refine ((hy.extend hv.le).reupgrade hout (hp.extend (hy.live 0) hv.le) ?_).reflect hv
    (hy.live 0).isOpen.legal_full
  have hc := hx.compact.sub hy.compact
  rw [show y = x + -(x-y) by abel]
  exact PlusLaw.read_add (hx.compact.extend hv.le) ((hc.extend hv.le).neg) hg
    (Read.neg (hn.extend (hc.live 0) hv.le))

end World

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
