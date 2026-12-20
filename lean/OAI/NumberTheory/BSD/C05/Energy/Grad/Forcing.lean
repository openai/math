module

public import OAI.NumberTheory.BSD.C05.Energy.Grad.Stairs
public import OAI.NumberTheory.BSD.C05.Flags.Grading
import OAI.NumberTheory.BSD.Prob.Degree.Deriv
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Forcing a chain by prefix charges

First step of the chain criterion. To test a prescribed chain we charge each
prefix with a large positive weight. Nearby we produce a supervised chain
by using strikes near the middle of each jump of the cumulative prefix weights.
This recovers the chain in rank and degree.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.HeckeWeil.AR Set Filter
open scoped Topology

namespace OAI.NumberTheory.BSD

variable {L : Type*} [RankLat L]

namespace Grading

/-- Monotone displacement of chain vertices. -/
structure Move (L : Type*) [RankLat L] where
  f : L → L
  mono : Monotone f
  bot : f ⊥ = ⊥
  top : f ⊤ = ⊤

def move (g : Grading L) (m : Move L) : Grading L where
  I := g.I
  lo i := m.f (g.lo i)
  hi i := m.f (g.hi i)
  le i := m.mono (g.le i)
  before h := m.mono (g.before h)
  tele a := by
    simpa only [m.bot, m.top] using g.tele (fun x => a (m.f x))

end Grading

namespace Degree

/-- Charging with amount `n` at each prefix. -/
def prefixFee (D : Degree L) (g : Grading L) (n : ℝ) : Degree L :=
  D.fee g.hi (fun _ => n)

variable {D : Degree L} {g : Grading L}

private lemma reg_of_vertex (hg : D.GradingRegular g) {x} (hx : g.Vertex x) : D.reg x :=
  match hx with
  | .inl e => e.symm ▸ D.reg_bot
  | .inr ⟨i, e⟩ => e.symm ▸ (hg i).2

/-! ## Pricing the prefix charges -/

open Classical in
private def pin (z x : L) : ℝ := if x < z then 1 else if x = z then 1/2 else 0

private lemma pin_antitone (z : L) : Antitone (pin z) := by
  intro x y h
  by_cases hy : y < z
  · rw [pin, pin, ite_eq_left hy, ite_eq_left (h.trans_lt hy)]
  by_cases hye : y = z
  · subst y
    rcases h.eq_or_lt with rfl | h'
    · exact le_rfl
    norm_num [pin, h']
  rw [pin, ite_eq_right hy, ite_eq_right hye, pin]
  split_ifs <;> norm_num

private def gain (z x y : L) : ℝ :=
  len (x ⊓ z) - len (y ⊓ z) - pin z x * (len x - len y)

private lemma gain_self (x y : L) : gain x x y = dist y x / 2 := by
  have hd : dist y x = gap y x + gap x y := dist_eq_d1 _ _
  rw [gain, pin, ite_eq_right (lt_irrefl _), ite_eq_left rfl, inf_idem, hd, gap_eq, gap_eq, inf_comm x y]
  ring

private lemma gain_nonneg (z x y : L) (hx : x ≤ z ∨ z ≤ x) : 0 ≤ gain z x y := by
  by_cases h : x = z
  · rw [h, gain_self]
    exact div_nonneg dist_nonneg (by norm_num)
  rcases hx with hx|hx
  · rw [gain, pin, ite_eq_left (lt_of_le_of_ne hx h), inf_eq_left.mpr hx]
    cash only [len_mono (inf_le_left (a := y) (b := z))]
  · rw [gain, pin, ite_eq_right hx.not_gt, ite_eq_right h, inf_eq_right.mpr hx, zero_mul, sub_zero]
    exact sub_nonneg.mpr (len_mono inf_le_right)

private def price (g : Grading L) (n : ℝ) (x : L) : ℝ :=
  n * ∑ i, pin (g.hi i) x

private lemma price_antitone (g : Grading L) {n : ℝ} (hn : 0 < n) :
    Antitone (price g n) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => pin_antitone _ h) hn.le

private lemma pin_bound (hg : D.GradingRegular g) {n δ : ℝ}
    (hn : 0 < n) (hd : δ ∈ Ioo 0 (n/6))
    {x y : L} (hx : g.Vertex x) (hx' : x ≠ ⊥)
    (hy : (D.prefixFee g n).Opt (price g n x + δ) y) :
    D.d x + n/3 * dist y x ≤ D.d y := by
  have hgain : n * (dist y x / 2) ≤ ∑ i, n * gain (g.hi i) x y := by
    obtain ⟨j, hj⟩ := hx.resolve_left hx'
    have hs := Finset.single_le_sum (f := fun i => n * gain (g.hi i) x y)
      (fun i _ => mul_nonneg hn.le (gain_nonneg _ x y (hx.aligned i))) (Finset.mem_univ j)
    rwa [← hj, gain_self] at hs
  have hl : δ * (len x - len y) ≤ n/6 * dist y x := by
    have hgap : len x - len y ≤ dist y x := by
      rw [show dist y x = gap y x + gap x y from dist_eq_d1 _ _]
      exact le_add_of_nonneg_of_le (gap_nonneg ..) (sub_le_gap ..)
    exact (mul_le_mul_of_nonneg_left hgap hd.1.le).trans
      (mul_le_mul_of_nonneg_right hd.2.le dist_nonneg)
  have hxreg := reg_of_vertex hg hx
  unfold prefixFee at hy
  have hs := ((D.fee g.hi (fun _ => n)).le_call hxreg _).trans_eq (Opt.eq hy).symm
  rw [d_fee _ _ (fun _ => hn.le) hxreg, d_fee D _ (fun _ => hn.le) hy.reg, price,
    Finset.mul_sum] at hs
  simp only [gain, show ∀ z, n * (len (x ⊓ z) - len (y ⊓ z) -
    pin z x * (len x - len y)) =
    n * len (x ⊓ z) - n * len (y ⊓ z) - n * pin z x * (len x - len y) by intro; ring,
    Finset.sum_sub_distrib, ← Finset.sum_mul] at hgain
  linear_combination hs + hgain + hl

open MeasureTheory in
private lemma perturb_shift {ι : Type*} [Fintype ι] (E : Degree L) (p : ι → ℝ)
    {b : ℝ} (hb : 0 < b) :
    ∃ δ ∈ Ioo 0 b, ∀ i, DifferentiableAt ℝ E.call (p i + δ) := by
  let Bad := ⋃ i, (p i + ·) ⁻¹' {x : ℝ | ¬ DifferentiableAt ℝ E.call x}
  have hc : Bad.Countable := countable_iUnion fun i =>
    E.countable_not_differentiableAt_call.preimage (fun _ _ => add_left_cancel)
  by_contra! h
  have hs : Ioo 0 b ⊆ Bad := by
    intro δ hd
    obtain ⟨i, hi⟩ := h δ hd
    exact mem_iUnion.mpr ⟨i, hi⟩
  exact (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hb)).not_ge
    ((measure_mono hs).trans_eq (hc.measure_zero volume))

theorem force_chain (hc : D.Closed) (hg : D.GradingRegular g) {n : ℝ} (hn : 0 < n) :
    ∃ m : Grading.Move L, D.GradingRegular (g.move m) ∧
      (D.prefixFee g n).Supervised (g.move m).trim ∧
      ∀ x, g.Vertex x → D.reg (m.f x) ∧ D.d x + n/3 * dist (m.f x) x ≤ D.d (m.f x) := by
  classical
  have he : (D.prefixFee g n).Closed := hc.fee _ _
  obtain ⟨δ, hd, hdif⟩ := perturb_shift (D.prefixFee g n) (price g n ∘ g.hi)
    (show 0 < n/6 by positivity)
  let F (x : L) := (D.prefixFee g n).weak (price g n x + δ)
  have ho (x) : (D.prefixFee g n).Opt (price g n x + δ) (F x) := he.opt_weak _
  let m : Grading.Move L := {
    f := fun x => if x = ⊥ then ⊥ else if x = ⊤ then ⊤ else F x
    mono := by
      intro x y h
      dsimp only
      by_cases hx : x = ⊥
      · rw [ite_eq_left hx]; exact bot_le
      have hy : y ≠ ⊥ := fun e => hx (le_bot_iff.mp (h.trans_eq e))
      rw [ite_eq_right hx, ite_eq_right hy]
      by_cases hy' : y = ⊤
      · rw [ite_eq_left hy']; exact le_top
      have hx' : x ≠ ⊤ := fun e => hy' (top_le_iff.mp (e ▸ h))
      rw [ite_eq_right hx', ite_eq_right hy']
      exact he.antitone_weak (by gcongr; exact price_antitone g hn h)
    bot := by simp
    top := by split; exact Eq.symm (by assumption); simp
  }
  have mf (x : L) (hx : x ≠ ⊥) (hx' : x ≠ ⊤) : m.f x = F x := by simp [m, hx, hx']
  have hb (x) (hv : g.Vertex x) :
      D.reg (m.f x) ∧ D.d x + n/3 * dist (m.f x) x ≤ D.d (m.f x) := by
    by_cases hx : x = ⊥
    · simp [hx, m.bot]
    by_cases hx' : x = ⊤
    · simp [hx', m.top]
    rw [mf _ hx hx']
    exact ⟨(ho x).reg, pin_bound hg hn hd hv hx (ho x)⟩
  refine ⟨m, ?_, ?_, hb⟩
  · exact fun i => ⟨(hb _ (g.vertex_lo i)).1, (hb _ (g.vertex_hi i)).1⟩
  rintro ⟨i, hi⟩ hitop
  change m.f (g.lo i) < m.f (g.hi i) at hi
  change m.f (g.hi i) ≠ ⊤ at hitop
  have htop : g.hi i ≠ ⊤ := fun e => hitop (by rw [e, m.top])
  have hbot : g.hi i ≠ ⊥ := by
    intro h
    rw [h, m.bot] at hi
    exact not_lt_bot hi
  refine ⟨price g n (g.hi i) + δ, hdif i, ?_⟩
  change (D.prefixFee g n).Opt _ (m.f (g.hi i))
  rw [mf _ hbot htop]
  exact ho _

end Degree

namespace Paints.MatrixDegree

open Paint
variable {P : Paint} {D : MatrixDegree P L} {g : Grading L}

private lemma step_cont {a b w : ℝ} {A B W : ℕ → ℝ}
    (ha : Tendsto A atTop (𝓝 a)) (hb : Tendsto B atTop (𝓝 b))
    (hw : Tendsto W atTop (𝓝 w)) (hz : w = 0 → ∀ n, W n = 0) :
    Tendsto (fun n => W n * ((W n)⁻¹ * (B n - A n)) ^ 2) atTop
      (𝓝 (w * (w⁻¹ * (b-a)) ^ 2)) := by
  by_cases h : w = 0
  · subst w
    simp [hz rfl]
  · exact hw.mul (((hw.inv₀ h).mul (hb.sub ha)).pow _)

lemma tendsto_squareMean_move {m : ℕ → Grading.Move L} (Y : P.Swatch)
    (ht : ∀ x, g.Vertex x → Tendsto (fun n => (m n).f x) atTop (𝓝 x))
    (hd : ∀ x, g.Vertex x → Tendsto (fun n => Y ⬝ₘ D.d ((m n).f x)) atTop (𝓝 (Y ⬝ₘ D.d x))) :
    Tendsto (fun n => D.squareMean (g.move (m n)) Y) atTop (𝓝 (D.squareMean g Y)) := by
  simp only [squareMean, cellMean, dot_smul_right, dot_sub_right]
  let term (a b : L) : ℝ :=
    (len b - len a) * ((len b - len a)⁻¹ * (Y ⬝ₘ D.d b - Y ⬝ₘ D.d a)) ^ 2
  change Tendsto (fun n => ∑ i : g.I, term ((m n).f (g.lo i)) ((m n).f (g.hi i))) atTop
    (𝓝 (∑ i : g.I, term (g.lo i) (g.hi i)))
  unfold term
  refine tendsto_finsetSum _ (fun i _ => ?_)
  apply step_cont (hd _ (g.vertex_lo i)) (hd _ (g.vertex_hi i))
  · exact ((continuous_len.tendsto _).comp (ht _ (g.vertex_hi i))).sub
      ((continuous_len.tendsto _).comp (ht _ (g.vertex_lo i)))
  · intro h n
    have heq : g.hi i = g.lo i := congrArg Subtype.val (len_eq_zero.mp (show total (g.Cell i) = 0 from h))
    change len ((m n).f (g.hi i)) - len ((m n).f (g.lo i)) = 0
    rw [heq, sub_self]

/-- Asymptotic version of the Stairs inequality for the given grading and
large prefix charges. Hypothesis `hgraph` asks PD shadow convergence to
imply convergence of all degree components; stated using a comparison
that ensures shadow convergence in our Closed setting. -/
theorem Stairs.prefixFee {J : Type} [Fintype J] {extra : P.Extra J}
    {e : P.Swatch → P.Swatch → ℝ} (stairs : D.Stairs e extra)
    (hg : D.GradingRegular g)
    (i : P.I) (x y : P.axis i → ℝ) (X : P.Swatch) (hX : P.PD X)
    (hx : P.probe i x ≤ X) (hc : (D.view X).Closed)
    (hgraph : ∀ (a : L) (z : ℕ → L), D.reg a → (∀ n, D.reg (z n)) →
      Tendsto z atTop (𝓝 a) → (∀ n, X ⬝ₘ D.d a ≤ X ⬝ₘ D.d (z n)) →
      ∀ Y : P.Swatch, Tendsto (fun n => Y ⬝ₘ D.d (z n)) atTop (𝓝 (Y ⬝ₘ D.d a))) :
    ∃ B : ℕ → ℝ, Tendsto B atTop (𝓝 (D.stairBonus extra g i x y)) ∧ ∀ n : ℕ,
      ((D.view X).prefixFee g (n+1)).energy + e X (P.probe i y) +
        (∑ t, (n+1 : ℝ) * (P.probe i y ⬝ₘ D.d (g.hi t))) + B n ≤
      ((D.view (X + P.probe i y)).prefixFee g (n+1)).energy := by
  choose m hm hs hb using fun n : ℕ =>
    Degree.force_chain hc hg (show 0 < (n:ℝ)+1 by positivity)
  refine ⟨fun n => D.stairBonus extra (g.move (m n)) i x y, ?_, fun n => ?_⟩
  · obtain ⟨C,hC⟩ := (D.view X).bdd
    have ht (a) (ha : g.Vertex a) : Tendsto (fun n => (m n).f a) atTop (𝓝 a) := by
      have h0 : Tendsto (fun n : ℕ => 3 * (C - (D.view X).d a) / ((n:ℝ)+1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h0
      rw [le_div_iff₀ (by positivity)]
      linarith only [(hb n a ha).2, hC _ (hb n a ha).1]
    have hsq (Y : P.Swatch) := tendsto_squareMean_move (D := D) Y ht fun a ha =>
      hgraph a _ (Degree.reg_of_vertex (D := D.view X) hg ha) (fun n => (hb n a ha).1)
        (ht a ha) (fun n => by
          rw [← d_view _ hX.nonneg, ← d_view _ hX.nonneg]
          exact le_trans (le_add_of_nonneg_right (by positivity)) (hb n a ha).2) Y
    unfold stairBonus extraBonus
    exact ((hsq _).const_mul _).add ((tendsto_finsetSum _ (fun j _ => hsq _)).const_mul _)
  · dsimp only
    rw [← stairBonus_trim]
    exact stairs i x y X hX hx g.I g.hi (fun _ => (n:ℝ)+1) g.mono_hi (fun j => (hg j).2)
      (fun _ => by positivity) _ (Grading.positive_trim _) (hm n).trim (hs n)

end Paints.MatrixDegree

/-! ## Grading after a prefix fee -/

namespace Grading

variable (g : Grading L)

/-- Score accumulating one unit per prefix. -/
def prefixScore (i : g.I) : ℝ := ∑ j, if i ≤ j then 1 else 0

lemma strictAnti_prefixScore : StrictAnti g.prefixScore := by
  intro i j h
  apply Finset.sum_lt_sum
  · intro k _
    by_cases hj : j ≤ k
    · rw [ite_eq_left hj, ite_eq_left (h.le.trans hj)]
    · rw [ite_eq_right hj]
      split <;> norm_num
  · exact ⟨i, Finset.mem_univ _, by rw [ite_eq_right h.not_ge, ite_eq_left le_rfl]; norm_num⟩

lemma sum_prefixScore (f : L → ℝ) (n : ℝ) :
    ∑ i, n * g.prefixScore i * (f (g.hi i) - f (g.lo i)) =
    ∑ j, n * (f (g.hi j) - f ⊥) := by
  simp only [prefixScore, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← g.tele_le, Finset.sum_filter, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by split <;> simp

end Grading

namespace Degree

variable (D : Degree L) {g : Grading L}

set_option backward.isDefEq.respectTransparency false in
lemma cell_prefixFee {n : ℝ} (hn : 0 ≤ n) (hg : D.GradingRegular g) (i : g.I) :
    (D.prefixFee g n).cell hg i = (D.cell hg i).shift (n * g.prefixScore i) := by
  refine Degree.ext _ _ (fun _ => Iff.rfl) (fun x hx => ?_)
  change D.reg (x : L) at hx
  rw [d_cell (D.prefixFee g n) hx, d_shift (D.cell hg i) hx, d_cell D hx, prefixFee,
    d_fee D _ (fun _ => hn) hx, d_fee D _ (fun _ => hn) (hg i).1]
  rw [add_sub_add_comm, ← Finset.sum_sub_distrib, Grading.prefixScore, Finset.mul_sum,
    Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  split
  · next h =>
      rw [inf_eq_left.mpr (x.prop.2.trans (g.mono_hi h)),
        inf_eq_left.mpr ((g.le i).trans (g.mono_hi h)), ShaFiniteness.len_Icc]
      ring
  · next h =>
      have hj := g.before (not_le.mp h)
      rw [inf_eq_right.mpr (hj.trans x.prop.1), inf_eq_right.mpr hj]
      ring

lemma graded_prefixFee {n : ℝ} (hn : 0 ≤ n) (hg : D.GradingRegular g) :
    (D.prefixFee g n).graded hg =
      pi (fun i => (D.cell hg i).shift (n * g.prefixScore i)) := by
  unfold graded
  congr 1
  funext i
  exact D.cell_prefixFee hn hg i

end Degree
end OAI.NumberTheory.BSD
