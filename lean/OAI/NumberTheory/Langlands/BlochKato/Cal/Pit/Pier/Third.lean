module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier.Marginal

/-!
# Third-band costs

One common price criterion handles relative-arc and axis-band
thirds.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier
open _root_.MeasureTheory TimeGroup Set Pump Surface

variable {μ : Mission} {k : ℕ}
    {b a : Band (μ.B k)}

def total (w : Match μ k) := ∑ p ∈ w.primes, logPrime p

structure Enough (w : Belt b a) (M C : ℝ) : Prop where
  good : w.toMatches.Good
  left : Compact b
  right : Compact a
  nonneg : 0 ≤ C
  reaches {i} : w.Live i → w.foot b.D i + w.foot a.D i ≤ M
  price : total w.toMatches * M^2 / w.s ≤ C^2 * (b.T * a.T)

namespace Enough

variable {w : Belt b a} {M C : ℝ}

lemma foot (e : Enough w M C) {i} (l : w.Live i) :
    w.foot (b.D+a.D) i ≤ M :=
  (sum_foot e.left e.right _ _).trans_le (e.reaches l)

lemma multiply (e : Enough w M C) {x y : ℝ} (p : 0 ≤ x) (q : 0 ≤ y) :
    total w.toMatches * (M^2 / w.s / y * x) ≤ C^2 * (b.T * a.T) * (x / y) := by
  refine Eq.trans_le ?_ (mul_le_mul_of_nonneg_right e.price (div_nonneg p q))
  ring


lemma ticket_le (e : Enough w M C) {i} (l : w.Live i)
    {u : Ray μ k → ℝ} {r g t} (h : u i = r * g)
    (p : 0 < r) (q : 0 ≤ g) (d : 0 < t) (m : r * t ≤ M) :
    ticket w.toMatches (b.D + a.D) u i ≤ M^2 / w.s / t * g := by
  have mp := (mul_pos p d).trans_le m
  rw [ticket,h, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ q
  apply (le_div_iff₀ d).mpr
  rw [mul_assoc]
  exact (mul_le_mul
    (div_le_div_of_nonneg_right (e.foot l) e.good.pos.le) m
    (mul_pos p d).le (div_nonneg mp.le e.good.pos.le)).trans_eq (by ring)

/-- Relative third. -/
lemma arc {o : Arc μ k} (h : o.Framed)
    (e : Enough w M C) (c : o.Caught w.toMatches)
    (m : ∀ i, w.Live i → o.foot w.s (o.ray i) = M) :
    w.Third o.band o.find C where
  nonneg := e.nonneg
  good := h.good
  hits := h.hits c e.good.pos
  reaches l := (e.reaches l).trans_eq
    ((h.footprint (c l)).trans (m _ l)).symm
  cost := by
    apply h.meter e.good.pos
    intro f sf _ pf
    rw [bill_sum]
    apply le_trans _ (e.multiply (integral_nonneg pf) h.good.pos.le)
    rw [total,Finset.sum_mul]
    refine Finset.sum_le_sum fun p d => ?_
    rw [← integral_const_mul]
    refine (sf.scale _).send_le (e.good.meas p d) (fun x => mul_nonneg
      (div_nonneg (div_nonneg (sq_nonneg _) e.good.pos.le) h.good.pos.le) (pf x)) ?_
    intro z s
    let i : Ray μ k := ⟨p,z⟩
    have l : w.Live i := ⟨d,s⟩
    have rp : 0 < o.lure w.s (o.ray i) :=
      div_pos (route_pos e.good.pos _) (tint_pos ..)
    refine e.ticket_le l rfl rp (pf _) h.good.pos ?_
    rw [← m i l, ← o.lure_density,h.T]
    exact mul_le_mul_of_nonneg_left (o.mass_le (c l).in_zone.1 _) rp.le

/-- Axis third, provided also an arc witness. -/
lemma axis {v : Pole μ k} {o : Arc μ k}
    (e : Enough w (v.foot w.s) C) (d : v.Shares w.toMatches)
    (c : o.Caught w.toMatches) :
    w.Third v.band v.find C where
  nonneg := e.nonneg
  good := v.good
  hits := v.hits d e.good.pos
  reaches l := (e.reaches l).trans_eq (v.footprint (d ▸ l.1)).symm
  cost := by
    refine Pole.meter d (P := fun t x => x ≤ C^2 * (b.T * a.T) * (t / v.band.T)) ?_
    intro p hp g t n u q
    let y := v.foot w.s ^ 2 / w.s / v.b
    have yp : 0 ≤ y :=
      div_nonneg (div_nonneg (sq_nonneg _) e.good.pos.le) v.pos.le
    have j := integral_nonneg (μ := poleLaw μ k p) n
    have sf : Strip o (o.zone.indicator fun _ => y) :=
      ⟨(integrable_indicator_iff o.zone_meas).mpr (integrable_const _),
        fun _ h => indicator_of_notMem h _⟩
    apply le_trans (sf.push_le t v.i (e.good.meas _ hp)
      (indicator_nonneg (fun _ _ => yp)) n ?_)
    · rw [integral_indicator o.zone_meas,setIntegral_const,smul_eq_mul, o.zone_mass]
      apply le_trans (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left yp (by linarith [flat_le μ o.r])) j)
      apply le_trans _ (e.multiply j v.good.pos.le)
      have T : total w.toMatches = v.u.total := by
        rw [total,show w.primes = _ from d]; rfl
      rw [T,v.cost,Pole.T,show _ / (v.b*v.u.total) = y / v.u.total by unfold y; ring, ← mul_assoc,
        mul_div_cancel₀ _ v.u.total_pos.ne']
    · intro z s
      have l : w.Live ⟨p,z⟩ := ⟨hp,s⟩
      rw [indicator_of_mem (c l).in_zone]
      exact e.ticket_le l (q z) (ratio_pos _ e.good.pos) (n _) v.pos le_rfl

end Enough

end OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier
