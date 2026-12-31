module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.SweepAPI
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.ReserveAPI
import OAI.ArithmeticGeometry.Langlands.BareProduct.BareScore
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.PotScene
import OAI.NumberTheory.Langlands.Surplus
import OAI.NumberTheory.Langlands.Concave.MoreauMap
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Dense
import OAI.NumberTheory.Langlands.LovaszConcave
import OAI.NumberTheory.Langlands.ScoreComplete
import OAI.NumberTheory.Langlands.CAT0Sector

/-!
# After SW-S8: additivity on all flags

Here we clarify L3092 in the setting of `SweepFacts`.
Namely, we prove additivity even for either pure-axis Lovász degree
without domain restrictions; start from `SweepFacts`, which treats
jointly regular inputs. We adapt R2's proof for positive linear
combinations (L340–386):

* Superadditivity is automatic, even without apartness.
* If the product has finite value, so does each factor. Instead of R2's
  averaging argument, exploit apartness + proximal gap (an idea also
  used in `AddLemma`). The proximal operation preserves
  support and mean, so in the gap inequality for first input tested
  against product, both squared distances to the product charge for
  the second input in exactly the same amount. See `factor`.
* Now get the upper bound by R2's short-time argument: use the
  ascending slope bound on products of jointly regular approximations.
  Additionally let the coefficient of the other axis tend to zero first;
  by the reserve estimates from `Surplus`, these approximations
  retain a useful slope bound for just our chosen degree and we're still
  controlling the displacement (think o(√t) as we let both parameters go to zero,
  the auxiliary one much faster). See `smooth`, `estimate`, `upper_bound`.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section.Fam.SweepFacts

open ArithmeticIntersections.Packet _root_.Filter
open scoped NNReal _root_.Topology

variable {D : DivSys} {F : Fam D} [F.Sound]
  [AxisAPI] [RRAPI] [Degree.EnergyAPI.{0}] [Degree.GridAPI.{0}]

private lemma mean_prox (i : Bool) {t : ℝ} (ht : 0 < t) (x : Score2 F.Generic) :
    ((F.free.pot i).prox t x).mean = x.mean := by
  lift t to ℝ≥0 using ht.le
  have p := F.free.potentialFacts i
  have q := ((t • F.free.axis i).pf (p.smul_l2 t)).tilt_l2 x
  rw [Model.pot, p.prox (NNReal.coe_pos.mp ht), Degree.hn2_eq _ q, Degree.mean_hn,
    Degree.total_add, Degree.total_smul, total_free, Score.degree_total x.l2.l1, mul_zero, zero_add]

variable [Scene F] {x y : Score2 F.Generic}

private lemma factor (s : F.SweepFacts) (a : Apart x y) (i : Bool)
    (hm : x + y ∈ (F.free.pot i).dom) : x ∈ (F.free.pot i).dom := by
  let f := F.free.pot i
  refine (f.recover (a := f (x + y)) fun t ht => ?_).1
  have d (z) (h : Apart z y) (m : z.mean = x.mean) :
      dist z (x + y) ^ 2 = dist z x ^ 2 + dist 0 y ^ 2 := by
    have b := (h.symm.prod a.symm).symm
    simpa [m] using s.bare.dist_sq ((b.imp fun g _ => Score2.smul_zero g).prod b)
  have k : Apart (f.prox t x) y := (a.symm.imp fun g => by
    have c : f.Carries f (g • ·) :=
      ⟨fun _ _ => (Score2.dist_smul ..).le, fun _ => (F.free_sym_mem ..).mpr,
        fun _ _ => (F.free_sym ..).ge⟩
    exact c.fixed_prox ht).symm
  have g := f.gap ht x hm
  rw [d _ a rfl, d _ k (mean_prox _ ht _)] at g
  have : 0 ≤ dist (f.prox t x) x ^ 2 / (2 * t) := by positivity
  rw [dist_self] at g
  linear_combination g + this

variable [ReserveAPI]

private def pair (F : Fam D) (i : Bool) : DegreePair (Score2 F.Generic) where
  h := F.free.pot i
  v := F.free.pot (!i)
  nonempty := by
    cases i
    · exact F.free.pair.nonempty
    · exact F.free.pair.swap.nonempty

omit [Degree.EnergyAPI] [Degree.GridAPI] in
private lemma reserve (F : Fam D) [F.Sound] (i : Bool) : (pair F i).HasReserve 0 := by
  have fin : F.free.FiniteChi := by rw [Model.FiniteChi, F.ax.chi_free]; simp
  have r := Model.hasReserve_chi fin
  rw [F.ax.chi_free, EReal.toReal_zero] at r
  cases i
  · exact r
  · exact r.swap

omit [ReserveAPI] in
private lemma fixed (i : Bool) {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    (g : Sym) (hx : g • x = x) :
    g • ((pair F i).mix t u).prox 1 x = ((pair F i).mix t u).prox 1 x := by
  refine Concave.Carries.fixed_prox (d := (g • ·)) ⟨fun _ _ => (Score2.dist_smul ..).le, ?_, ?_⟩
    zero_lt_one hx
  · rw [DegreePair.mix_dom]
    exact fun z h => ⟨(F.free_sym_mem i g z).mpr h.1, (F.free_sym_mem (!i) g z).mpr h.2⟩
  · intro z _
    simp only [DegreePair.mix_apply _ ht hu, pair, free_sym, le_refl]

omit [Scene F] [Degree.EnergyAPI] [Degree.GridAPI] in
private lemma smooth (i : Bool) {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    (x : Score2 F.Generic) :
    let D := pair F i
    let p := (D.mix t u).prox 1 x
    (∀ j, (F.free.pot j).Regular p) ∧
      D.h.SlopeLe p (dist x p / t) ∧
      D.h p + 2 * (dist x p ^ 2 / t) ≤
        D.h.M t x + 20 * (dist x (D.h.prox t x) ^ 2 / t + dist x (D.v.prox u x) ^ 2 / t) := by
  intro D p
  have r : D.HasReserve 0 := reserve F i
  obtain ⟨h, v⟩ := D.slopeLe_of_mix ht hu (r.ray ht hu)
    ((D.mix t u).slopeLe_prox zero_lt_one x)
  rw [mul_zero, mul_zero, sub_zero, div_one, Real.sqrt_sq dist_nonneg] at h
  refine ⟨fun j => ?_, h, ?_⟩
  · cases i <;> cases j
    · exact h.regular
    · exact v.regular
    · exact v.regular
    · exact h.regular
  · have s := r ht hu x
    rw [mul_zero] at s
    have l := D.dist_mix_prox ht hu x
    rw [max_eq_left (by linarith only [s]), Real.sqrt_zero, add_zero] at l
    have q := pow_le_pow_left₀ dist_nonneg l 2
    linear_combination D.h.le_M ht x h.mem + 5 / (2 * t) * q +
      10 / t * sq_nonneg (dist x (D.h.prox t x) - dist x (D.v.prox u x))

private lemma estimate (s : F.SweepFacts) (a : Apart x y) (i : Bool)
    (hm : x + y ∈ (F.free.pot i).dom)
    {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    let D := pair F i
    let e z := D.h.M t z + 20 * (dist z (D.h.prox t z) ^ 2 / t + dist z (D.v.prox u z) ^ 2 / t)
    D.h (x + y) ≤ e x + e y := by
  intro D e
  let p := (D.mix t u).prox 1
  have b : Apart (p x) (p y) :=
    (a.symm.imp (fixed i ht hu)).symm.imp (fixed i ht hu)
  -- Sweeping gives the value at the approximating product and estimates its slope.
  obtain ⟨rx, sx, lx⟩ := smooth i ht hu x
  obtain ⟨ry, sy, ly⟩ := smooth i ht hu y
  obtain ⟨eq, sl⟩ := s.tensor b rx ry i
  have lim := (sl sx sy).le hm
  rw [eq, dist_comm _ (x + y)] at lim
  refine le_trans ?_ (add_le_add lx ly)
  rw [add_add_add_comm]
  refine sub_le_iff_le_add'.mp (lim.trans ?_)
  -- Bound slope times distance by twice the sum of squares of displacements over t.
  have k : √((dist x (p x) / t) ^ 2 + (dist y (p y) / t) ^ 2) ≤
      dist x (p x) / t + dist y (p y) / t := by
    apply Real.sqrt_le_iff.mpr
    rw [add_sq]
    exact ⟨by positivity, add_le_add_left (le_add_of_nonneg_right (by positivity)) _⟩
  have l := dist_coneAdd_le x y (p x) (p y)
  rw [Score2.coneAdd_eq, Score2.coneAdd_eq] at l
  refine (mul_le_mul k l dist_nonneg (by positivity)).trans ?_
  linear_combination 1 / t * sq_nonneg (dist x (p x) - dist y (p y))

private lemma upper_bound (s : F.SweepFacts) (a : Apart x y) (i : Bool)
    (hm : x + y ∈ (F.free.pot i).dom) (hx : x ∈ (F.free.pot i).dom)
    (hy : y ∈ (F.free.pot i).dom) :
    F.free.pot i (x + y) ≤ F.free.pot i x + F.free.pot i y := by
  let D := pair F i
  have hd : Dense D.v.dom := by
    apply F.free.dense_pair.mono
    intro z hz
    cases i
    · exact hz.2
    · exact hz.1
  let b z t := D.h.M t z + 20 * (dist z (D.h.prox t z) ^ 2 / t)
  have l z (hz : z ∈ D.h.dom) : Tendsto (b z) (𝓝[>] 0) (𝓝 (D.h z)) := by
    simpa using (D.h.tendsto_M_zero hz).add
      ((D.h.tendsto_displacement_sq_div_zero hz).const_mul 20)
  -- Transfer the inequality from small t, then small u (depending on t).
  refine ge_of_tendsto ((l x hx).add (l y hy)) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have h z : Tendsto (fun u => D.h.M t z +
      20 * (dist z (D.h.prox t z) ^ 2 / t + dist z (D.v.prox u z) ^ 2 / t))
        (𝓝[>] 0) (𝓝 (b z t)) := by
    have e : Tendsto (fun u => dist z (D.v.prox u z) ^ 2 / t) (𝓝[>] 0) (𝓝 0) := by
      simpa using (((tendsto_const_nhds (x := z)).dist
        (D.v.tendsto_prox_zero_of_closure (hd z))).pow 2).div_const t
    refine tendsto_const_nhds.add (Tendsto.const_mul _ ?_)
    simpa using e.const_add (dist z (D.h.prox t z) ^ 2 / t)
  refine ge_of_tendsto ((h x).add (h y)) ?_
  filter_upwards [self_mem_nhdsWithin] with u hu using estimate s a i hm ht hu

/-- Additivity on tensor flags, **without** the regularity proviso. -/
public theorem full (s : F.SweepFacts) (a : Apart x y) (i : Bool) :
    (F.free.axis i).lovasz (x + y : Score2 F.Generic) =
      (F.free.axis i).lovasz x + (F.free.axis i).lovasz y := by
  refine le_antisymm ?_
    ((F.free.axis i).lovasz_superadd_l2 (F.free.axis_l2 i) x.l2 y.l2)
  obtain eq | ne := eq_or_ne ((F.free.axis i).lovasz (x + y : Score2 F.Generic)) ⊥
  · exact eq ▸ bot_le
  have p := F.free.potentialFacts i
  have hm := (p.mem_dom _).mpr ne
  have hx := factor s a i hm
  have hy := factor s a.symm i (by rwa [add_comm])
  rw [p.lovasz_eq hm, p.lovasz_eq hx, p.lovasz_eq hy, ← EReal.coe_add]
  exact EReal.coe_le_coe_iff.mpr (upper_bound s a i hm hx hy)

end OAI.NumberTheory.Langlands.BlochKato.Section.Fam.SweepFacts
