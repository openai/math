module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly.Raw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Lambda
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.BookLemmas

/-!
# Thin strips and vertical tail estimates
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped RealInnerProductSpace ENNReal

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly

variable {p : ℕ} [Fact p.Prime] {N L : Type}

open Topology

/-- Width tending to zero. -/
def gap (n : ℕ) : ℝ := 1 / (n+1)

lemma gap_pos (n) : 0 < gap n := by unfold gap; positivity

lemma gap_anti : Antitone gap :=
  fun _ _ h => one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.add_le_add_right h 1)

lemma gap_lim : Tendsto gap atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

/-- Thin residue in `S`, where price `h` is just below zero. -/
def strip (S : Set Plane) (h : Price) (δ : ℝ) : Set Plane :=
  side (lower (-h) δ) ∩ (side h ∩ S)

lemma mem_strip {S h δ q} :
    q ∈ strip S h δ ↔ -eval h q < δ ∧ eval h q < 0 ∧ q ∈ S := by
  simp [strip, sub_neg]

lemma open_strip {S} (hS : IsOpen S) (h δ) : IsOpen (strip S h δ) :=
  (open_side _).inter ((open_side _).inter hS)

lemma strip_lim {S} (hS : IsOpen S) (fin : Λ Plane S < ∞) (h) :
    Tendsto (fun n => Λ Plane (strip S h (gap n))) atTop (𝓝 0) := by
  have e : (⋂ n, strip S h (gap n)) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun q hq => ?_
    simp only [Set.mem_iInter, mem_strip] at hq
    have le := ge_of_tendsto gap_lim (Eventually.of_forall (fun n => (hq n).1.le))
    exact (neg_pos.mpr (hq 0).2.1).not_ge le
  rw [show (0 : ℝ≥0∞) = Λ Plane (⋂ n, strip S h (gap n)) by simp [e]]
  apply tendsto_measure_iInter_atTop
  · exact fun _ => (open_strip hS _ _).measurableSet.nullMeasurableSet
  · intro i j hij q hq
    obtain ⟨k, k'⟩ := mem_strip.mp hq
    exact mem_strip.mpr ⟨k.trans_le (gap_anti hij), k'⟩
  · exact ⟨0, ((measure_mono (show strip S h (gap 0) ⊆ S from fun _ h => h.2.2)).trans_lt fin).ne⟩

lemma eventual_small {f : ℕ → ℝ≥0∞} (h : Tendsto f atTop (𝓝 0))
    (x : ℝ) {ε} (he : 0 < ε) :
    ∀ᶠ n in atTop, ENNReal.ofReal x * f n < ENNReal.ofReal ε :=
  (ENNReal.Tendsto.const_mul h (Or.inr ENNReal.ofReal_ne_top)).eventually
    (gt_mem_nhds (by simpa))

namespace Data

namespace Name
open Model

lemma vertical_tail (s : ℝ) :
    Tendsto (fun n => Λ Plane (side (vert s (radius n)))) atTop (𝓝 0) := by
  have e : (⋂ n, side (vert s (radius n))) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun q hq => ?_
    simp only [Set.mem_iInter, mem_side, eval_vert] at hq
    obtain ⟨n, hn⟩ := (tendsto_radius.eventually (eventually_ge_atTop (-(s*q.im)))).exists
    linarith [hq n]
  rw [show (0 : ℝ≥0∞) = Λ Plane (⋂ n, side (vert s (radius n))) by simp [e]]
  apply tendsto_measure_iInter_atTop
  · exact fun _ => (open_side _).measurableSet.nullMeasurableSet
  · intro i j hij q hq
    rw [mem_side, eval_vert] at hq ⊢
    exact lt_of_le_of_lt (by unfold radius; gcongr) hq
  · exact ⟨0, (Λ_lt_top (away_side (radius_pos 0))).ne⟩

variable {d : Data p N L} [Law d] [Nontrivial N]
    {w u : d.W} {t : ℝ} {x : d.Z} {X : d.Name w t}

omit [Nontrivial N] in
lemma close_fence_rep {b} (g : d.Val u t x b) (hx : X.Rep u x) (c : d.Free w u)
    {a S} (hS : Fence (d.Ray u a x) S) (hz : 0 ∉ S)
    {b' ε} (he : ENNReal.ofReal (b'-b) * Λ Plane S < ENNReal.ofReal ε) :
    Close ε b' X := by
  obtain ⟨_, k, g⟩ := g.upgrade hS hz he
  exact (hx.extend k.le).close (c.free_trans k) g

lemma limits_low_right (X : d.Name w t) :
    Limits (fun n => low (radius_pos n).ne' X) X := by
  intro ε he b
  obtain ⟨_, c, _, hx⟩ := X.realize
  obtain ⟨r, g⟩ := hx.live.has
  obtain ⟨a⟩ := (inferInstance : Nonempty (Apt N))
  filter_upwards [eventual_small (vertical_tail (-1)) (b-r) he] with n hn
  obtain ⟨_, k, _, hr, hl⟩ := CoreLaw.vertical g (radius_pos n).ne'
  have hx := hx.extend k.le
  exact (close_fence_rep hl.val (hx.sub (hx.low_split hr hl (radius_pos n).ne')) (c.trans_free k)
    (Fence.single (hl.ray a) (vert_fst_neg_ne _) (radius_pos n).ne')
    (by simpa using (radius_pos n).le) hn).symm

lemma limits_low_left (X : d.Name w t) :
    Limits (fun n => low (radius_neg_ne n) X) 0 := by
  intro ε he b
  obtain ⟨_, c, _, hx⟩ := X.realize
  obtain ⟨r, g⟩ := hx.live.has
  obtain ⟨a⟩ := (inferInstance : Nonempty (Apt N))
  filter_upwards [eventual_small (vertical_tail 1) (b-r) he] with n hn
  rw [sub_zero]
  obtain ⟨_, k, _, hr, hl⟩ := CoreLaw.vertical g (radius_neg_ne n)
  rw [← neg_neg (radius n)] at hn
  exact close_fence_rep hr.val ((hx.extend k.le).low_split hr hl _) (c.trans_free k)
    (Fence.single (hr.ray a) (vert_fst_ne _) (neg_ne_zero.mpr (radius_neg_ne n)))
    (by simpa using (radius_pos n).le) hn

lemma limits_trunc (X : d.Name w t) : Limits (fun n => trunc n X) X := by
  simp only [trunc_eq]
  simpa only [sub_zero] using (limits_low_right X).sub (limits_low_left X)

end Name

/-! ## A secant bootstrap -/

variable {S : Set Plane} {h f : Price}

private lemma secant_cost (hS : IsOpen S) {r s δ : ℝ} (le : r-s ≤ δ) :
    ∫⁻ q in side h ∩ S, ENNReal.ofReal
      (eval (lower f s) q - eval (lower (f-h) r) q) ∂(Λ Plane) ≤
    ENNReal.ofReal (r-s) * Λ Plane (strip S h δ) := by
  rw [← setLIntegral_const, strip, ← setLIntegral_indicator (open_side (lower (-h) δ)).measurableSet]
  apply setLIntegral_mono' ((open_side _).inter hS).measurableSet
  rintro q ⟨hq, _⟩
  rw [eval_lower, eval_lower, eval_sub]
  rw [mem_side] at hq
  by_cases k : q ∈ side (lower (-h) δ)
  · rw [Set.indicator_of_mem k]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · rw [Set.indicator_of_notMem k]
    rw [mem_side, eval_lower, eval_neg, not_lt] at k
    exact le_of_eq (ENNReal.ofReal_of_nonpos (by linarith))

variable {d : Data p N L} [Law d] [Nontrivial N] {w : d.W}
    {a : Apt N} {x y : d.Z}

/-- Given opposite rays and a secant of the sum along one ray,
the first piece cannot lag below the sum's price. -/
lemma secant_bootstrap
    (hx : d.Compact w x) (hy : d.Compact w y)
    (hS : Fence (d.Ray w a x) S) (hz : 0 ∉ S)
    (rx : d.Ray w a x h) (ry : d.Ray w a y (-h)) (hd : h.1 ≠ 0)
    (hf : d.Secured w a (x+y) f)
    (hg : d.Secured w a (x+y) (f-h))
    {b} (hb : 0 ≤ b) (low : d.Secured w a x (lower f b)) :
    d.Secured w a x f := by
  apply BaseLaw.read_reflect (hx.live 0)
  intro ε he
  let m := ε / (b+1)
  have hm : 0 < m := by unfold m; positivity
  obtain ⟨n, hn⟩ := ((strip_lim hS.isOpen (Λ_lt_top (hS.away hz)) h).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr hm))).exists
  suffices ∃ v, d.Cost w v (b*m) ∧ d.Secured v a x (lower f 0) by
    obtain ⟨_, c, hv⟩ := this
    rw [lower_zero] at hv
    refine ⟨_, c.mono ?_, hv⟩
    have : (b+1)*m = ε := mul_div_cancel₀ _ (by positivity)
    linarith
  apply cost_descent (P := fun v s => d.Secured v a x (lower f s)) (gap_pos n) hb low
  intro u hu r s hr hs lt le
  have hyu := hy.extend hu
  have hxu := hx.extend hu
  have hf' := hf.extend ((hx.live 0).add (hy.live 0)) hu
  have hg' := hg.extend ((hx.live 0).add (hy.live 0)) hu
  have hsu := hxu.add hyu
  have ylow : d.Secured u a y (lower f r) := by
    simpa using (hf'.drop (hsu.live 0) (hs.trans lt.le)).sub hr hsu hxu
  have secant := ylow.along (hyu.live 0) (ry.extend (hy.live 0) hu) zero_le_one
  rw [one_smul, ← sub_eq_add_neg, lower_sub] at secant
  have baseline : d.Secured u a x (lower (f-h) r) := by
    simpa using (hg'.drop (hsu.live 0) (hs.trans lt.le)).sub secant hsu hyu
  apply baseline.increment (hxu.live 0)
    ((hS.cut hz rx hd).mono fun _ h => h.extend (hx.live 0) hu)
    (fun k => (hz k.2).elim)
  rw [ENNReal.ofReal_mul (sub_nonneg.mpr lt.le)]
  exact (secant_cost hS.isOpen le).trans_lt <|
    ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr (sub_pos.mpr lt)).ne' ENNReal.ofReal_ne_top hn

end Data

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly
