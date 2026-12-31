module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Segue.Canvas

/-!
# Finding a finite list of poles by exterior discounts
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

namespace Segue

open Literal Panel BL BF Filter BLine Theater
open scoped Ac Topology

variable {p : ℕ} [Fact p.Prime] {S : StudyOf p} {U : Region p} {V : Scan S}

variable {m : Ground p → ℝ} (c : Canvas U V)

/-- A prospective assay of a pole list. If the fee is cheap at x, a
challenge is paid off. Each pole forces a discount (as much as requested)
on a neighborhood of the pole, uniformly regardless of the challenge,
the number of other poles, etc. -/
structure Discount (m : Ground p → ℝ) (d : ℝ)
    (radius : PosReal → PosReal) {n : ℕ} (v : Fin n → Pt V.P) where
  fee : Ground p → ℝ
  cont : ∀ z, pt z ∈ U → ContinuousAt fee z
  bound : ∀ z ∈ V.spots, pt z ∈ U → |fee z| ≤ d
  psh : WPSHOn U (fun z => m z + fee z)
  discount (z) (e : z ∈ c.E ∩ V.spots) (j) (η : PosReal) :
    dist (V.focus z) (v j) ≤ (radius η : ℝ) → fee z ≤ (η : ℝ)

/-- Localized verification, checking on the spots. -/
lemma discount_of_local (d : ℝ)
    (radius : PosReal → PosReal) {n : ℕ} (v : Fin n → Pt V.P)
    (g : Ground p → ℝ)
    (bound : ∀ z ∈ V.spots, pt z ∈ U → |g z| ≤ d)
    (chart : ∀ y ∈ U, ∃ W, IsOpen W ∧ y ∈ W ∧ W ⊆ U ∧
      ∃ f, (∀ z, pt z ∈ W → ContinuousAt f z) ∧ WPSHOn W (fun z => m z + f z) ∧
        ∀ z ∈ V.spots, pt z ∈ W → g z = f z)
    (low : ∀ z ∈ c.E ∩ V.spots, ∀ j, ∀ η : PosReal,
      dist (V.focus z) (v j) ≤ (radius η : ℝ) → g z ≤ (η : ℝ)) :
    ∃ D : Discount c m d radius v, D.fee c.x = g c.x := by
  let fee z := limUnder (𝓝[V.spots] z) g
  have mk (y) (hy : y ∈ U) :
      (∀ z, pt z = y → ContinuousAt fee z ∧ (z ∈ V.spots → fee z = g z)) ∧
      WPSHAt y (fun z => m z + fee z) := by
    obtain ⟨W, op, yw, sub, f, ct, ps, eqn⟩ := chart y hy
    have h (z) (hz : pt z ∈ W) : f z = fee z := by
      have := mem_closure_iff_nhdsWithin_neBot.mp (V.closure_spots (c.sub (sub hz)))
      symm
      apply Tendsto.limUnder_eq
      refine ((ct z hz).continuousWithinAt (s := V.spots)).tendsto.congr' ?_
      filter_upwards [self_mem_nhdsWithin,
        continuous_pt.continuousWithinAt (op.mem_nhds hz)] with w ws hw
      exact (eqn w ws hw).symm
    constructor
    · rintro z rfl
      refine ⟨(ct z yw).congr ?_, fun m => (h z yw).symm.trans (eqn z m yw).symm⟩
      filter_upwards [continuous_pt.continuousAt (op.mem_nhds yw)] with w hw
      exact h w hw
    · apply (ps y yw).congr
      filter_upwards [(tendsto_pt_cn y).eventually (op.eventually_mem yw)] with w hw
      rw [h w hw]
  refine ⟨{
    fee := fee
    cont := fun z hz => ((mk _ hz).1 z rfl).1
    bound := fun z s hz => by rw [((mk _ hz).1 z rfl).2 s]; exact bound z s hz
    psh := fun y hy => (mk y hy).2
    discount := fun z e j η h => by
      rw [((mk _ (c.exterior e.1)).1 z rfl).2 e.2]
      exact low z e j η h
  }, ((mk _ (c.domain c.center.1)).1 c.x rfl).2 c.center.2⟩

/-- Some pole list makes *every* admissible assay cheap. -/
lemma auction (op : IsOpen U) (hm : WPSHOn U m) (d : ℝ)
    (radius : PosReal → PosReal) {r : ℝ} (hr : 0 < r) :
    ∃ (n : ℕ) (v : Fin n → Pt V.P), (∀ i, v i ∈ c.poles) ∧ Function.Injective v ∧
      ∀ D : Discount c m d radius v,
        D.fee c.x ≤ c.b.avg (BLine.extend m) (pt c.x) - m c.x + r := by
  classical
  by_contra! bad
  let v (s : Finset c.poles) (j) := ((Fintype.equivFin s).symm j).val.val
  choose D high using fun s => bad _ (v s)
    (fun i => ((Fintype.equivFin s).symm i).val.prop)
    (Subtype.val_injective.comp (Subtype.val_injective.comp (Fintype.equivFin s).symm.injective))
  let spots := pt ⁻¹' U ∩ V.spots
  have dense : pt ⁻¹' U ⊆ closure spots :=
    fun z hz => (op.preimage continuous_pt).inter_closure ⟨hz, V.closure_spots (c.sub hz)⟩
  refine (cheap atTop op hm c.exterior c.outward c.compare c.inside dense
    _ (fun s => (D s).cont)
    (fun s z hz => (D s).bound z hz.2 hz.1)
    (fun s => (D s).psh) ?_ hr).elim fun s h => (high s).not_ge h
  intro z e η hη
  let a := radius ⟨η,hη⟩
  let A := c.E ∩ V.focus ⁻¹' Metric.ball (V.focus z) ((a : ℝ)/2)
  have vz := c.sub (c.exterior e)
  have n : A ∈ 𝓝 z :=
    inter_mem (c.op.mem_nhds e) ((V.continuousAt_focus vz)
      (Metric.ball_mem_nhds _ (half_pos a.prop)))
  obtain ⟨w, hw, sw⟩ := mem_closure_iff_nhds.mp (V.closure_spots vz) A n
  let pole : c.poles := ⟨V.focus w, w, ⟨hw.1,sw⟩, rfl⟩
  refine ⟨A,n,?_⟩
  filter_upwards [eventually_ge_atTop ({pole} : Finset c.poles)] with s hs y hy sy
  apply (D s).discount y ⟨hy.1,sy.2⟩ ((Fintype.equivFin s) ⟨pole,hs (by simp)⟩) ⟨η,hη⟩
  simp only [v, Equiv.symm_apply_apply]
  apply (dist_triangle_right _ _ (V.focus z)).trans
  exact (add_le_add (Metric.mem_ball.mp hy.2).le
    (Metric.mem_ball.mp hw.2).le).trans (add_halves _).le

end Segue

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
