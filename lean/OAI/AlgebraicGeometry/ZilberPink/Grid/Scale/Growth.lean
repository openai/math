module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Parameters
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.OrbitMeasurements
import all OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.LengthConservation
import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.SpacePurity
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.LengthConservationProofs

/-!
Quantitative sweep theorem. Adapts substantial parts of release PeriodBounds.SweepEstimates.LengthConservation
(Sweepable for a different weight; see *Arithmetic estimates* §G4). Credits as there, with modifications.
Uses helpers from there including via `import all`.

This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.Tuning
open OAI.NumberTheory.Transcendence.PeriodBounds

open Filter Topology Vec LimitStates SweepEstimates
open scoped Kinetic Compass

attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.Compass.holds

section Proof

variable {α : Type} {B : Batch α} {k : α → ℝ} {t t' : Therm} {P : PairGauge}

structure Grows (B : Batch α) (k : α → ℝ) : Prop where
  growth : Tendsto k B.U atTop

lemma Grows.high (h : Grows B k) : ∀ᶠ i in B.U, 1 ≤ k i :=
  h.growth.eventually (eventually_ge_atTop _)

/-- Sweepable pair for an arbitrary infinitesimal weight. -/
structure Soars (P : PairGauge) (B : Batch α) (k : α → ℝ) (x y : ComplexBandFamily B t Unit) : Prop where
  left : Nest B.U k x
  right : Nest B.U k y
  edge : ∀ᶠ i in B.U, Edge (x i) (y i)
  cost : Tendsto (fun i => B.weight i * k i * P.H (x i) (y i)) B.U (𝓝 0)

section
variable {x y : ComplexBandFamily B t Unit}
variable [B.VanishingBatch]

lemma nest_dial (hk : Grows B k) (hx : Nest B.U k x) {z : α → ℝ} {C : ℝ}
    (hz : ∀ᶠ i in B.U, |z i| ≤ C * k i) : Nest B.U k (x.dial z) := by
  obtain ⟨a,hx⟩ := hx
  obtain ⟨b,hb⟩ := StateSpace.dial_close (ι := Unit × Bool) t.width a C
  use b
  filter_upwards [hk.high, hx, hz] with i hi hx hz
  exact ⟨StateSpace.Maxwell.dial hx.1 _, hb le_rfl hx.2 (by rwa [max_eq_right hi])⟩

lemma nest_turn (hk : Grows B k) (hx : Nest B.U k x) (c : ℝ) : Nest B.U k (x.dial (fun _ => c)) :=
  nest_dial hk hx (hk.high.mono fun _ h => le_mul_of_one_le_right (abs_nonneg c) h)

lemma nest_normalized (hk : Grows B k) (hx : Nest B.U k x) (hy : Nest B.U k y) :
    Nest B.U k (x.normalizedLow y) ∧ Nest B.U k (x.normalizedHigh y) :=
  ⟨nest_turn hk (hx.compare hy).1 _, nest_turn hk (hx.compare hy).2 _⟩

lemma nest_brush (hk : Grows B k) (hx : Nest B.U k x) : Nest B.U k (brushed k x) := by
  obtain ⟨a,hx⟩ := hx
  obtain ⟨b,hb⟩ := roll_close a 0 t
  exact ⟨b, (hk.high.and hx).mono fun i h => ⟨roll_maxwell h.2.1, (hb h.1 h.2.2).1⟩⟩

namespace Soars

variable [∀ i, (B.arena i).Spry] (hP : Matches P) (hk : Grows B k)
include hP hk

lemma from_upper (hx : Nest B.U k x) (hy : Nest B.U k y) {z : α → ℝ}
    (hz : Tendsto (fun i => B.weight i * k i * z i) B.U (𝓝 0))
    (h : ∀ᶠ i in B.U, Edge (x i) (y i) ∧ P.H (x i) (y i) ≤ z i) :
    Soars P B k x y := by
  refine ⟨hx, hy, h.mono (fun _ e => e.1), ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hz ?_ ?_ <;>
    filter_upwards [hk.high, h] with i hi h <;>
    have r0 : 0 ≤ B.weight i * k i := mul_nonneg (B.nonneg i) (zero_le_one.trans hi)
  · exact mul_nonneg r0 ((Meter.atA hP).nonneg (Meter.formulas.arc_of h.1))
  · exact mul_le_mul_of_nonneg_left h.2 r0

lemma lift (h : Soars P B k x y) {u v : ComplexBandFamily B t' Unit}
    (hu : Nest B.U k u) (hv : Nest B.U k v)
    (e : ∀ i, Edge (x i) (y i) →
      Edge (u i) (v i) ∧ P.H (u i) (v i) ≤ P.H (x i) (y i)) :
    Soars P B k u v :=
  from_upper hP hk hu hv h.cost (h.edge.mono e)

lemma brush (h : Soars P B k x y) :
    Soars P B k (brushed k x) (brushed k y) :=
  h.lift hP hk (nest_brush hk h.left) (nest_brush hk h.right) (fun _ => roll_edge hP _ _)

lemma low {u v : ComplexBandFamily B t Unit} (h : Soars P B k x y)
    (g : Soars P B k u v) :
    Soars P B k (x.lowOut u) (y.lowOut v) := by
  apply from_upper hP hk (h.left.compare g.left).1 (h.right.compare g.right).1
    (z := fun i => P.H (x i) (y i) + P.H (u i) (v i))
  · simpa only [mul_add, add_zero] using h.cost.add g.cost
  · filter_upwards [h.edge, g.edge] with i a b
    exact ⟨(Laws.domains.edge.compare a b false).1,
      H_low hP (Meter.formulas.arc_of a) (Meter.formulas.arc_of b)⟩

lemma slice (h : Soars P B k x y) (s : t.Span) :
    Soars P B k (x.sliceLow s) (y.sliceLow s) ∧
    Soars P B k (x.sliceHigh s) (y.sliceHigh s) := by
  obtain ⟨hl,hh⟩ := h.left.slice s
  obtain ⟨gl,gh⟩ := h.right.slice s
  refine ⟨h.lift hP hk hl gl ?_, h.lift hP hk hh gh ?_⟩ <;>
    intro i e <;>
    obtain ⟨a,b⟩ := Laws.domains.edge.slice e s <;>
    have cost := (Laws.atA hP).slice (Meter.formulas.arc_of e) s
  · exact ⟨a, le_trans (le_add_of_nonneg_right
      ((Meter.atA hP).nonneg (Meter.formulas.arc_of b))) cost⟩
  · exact ⟨b, le_trans (le_add_of_nonneg_left
      ((Meter.atA hP).nonneg (Meter.formulas.arc_of a))) cost⟩

lemma rebase (h : Soars P B k x y) (ht : t'.width = t.width) :
    Soars P B k (x.rebase t') (y.rebase t') :=
  h.lift hP hk (h.left.rebase ht) (h.right.rebase ht) fun _ e =>
    ⟨Laws.domains.edge.rebase e t' ht, ((Laws.atA hP).rebase (Meter.formulas.arc_of e) t' ht).le⟩

variable (ht : 0 < t.width)
include ht

-- Reduction to Feather-pairs gives pairs comparable in order.
-- This lets us do the bootstrap in the macroscopic quotient:
--
-- Test node: 2 T |length difference| ≤ sq.
-- Comparable: sq ≤ T |length difference|.
private lemma read_feather (hx : Nest B.U k x) (hy : Nest B.U k y)
    {η : α → ℝ} (hη : Tendsto (fun i => B.weight i * k i * η i) B.U (𝓝 0))
    (h : ∀ᶠ i in B.U, Feather P (x i) (y i) (η i))
    (order : x.obj ≤ y.obj ∨ y.obj ≤ x.obj) :
    x.obj.length = y.obj.length := by
  have held {z : ComplexBandFamily B t Unit} (hz : Nest B.U k z) : MeshScale.Held B.U k z := by
    obtain ⟨a,h⟩ := hz
    exact ⟨a, h.mono fun _ w => w.2⟩
  obtain ⟨E,F,r⟩ := MeshScale.double_reading hk.growth ht (held hx) (held hy) hP
  have free : B.eval (fun i => k i * η i) = 0 := by
    rw [B.eval_eq_zero_iff]
    simpa only [mul_assoc] using hη
  let z := algebraMap ℝ (Ht B.U) t.width * (x.obj.length - y.obj.length)
  have meas : 2 * |z| ≤ x.obj.sq y.obj := by
    have bound := B.eval_le_of_add_bound F
      ((r.and h).mono fun _ h => h.1 _ h.2)
    rw [B.eval_const_mul, B.eval_abs, B.eval_const_mul, B.eval_sub,
      ← hx.length, ← hy.length, map_ofNat,
      B.eval_add, B.eval_const_mul, free, mul_zero, add_zero] at bound
    rw [← hx.good.shows.sq hy.good.shows]
    exact bound
  have reverse : x.obj.sq y.obj ≤ |z| := by
    rcases order with e | e
    · refine (FullBand.sq_le_of_le e).trans ?_
      rw [← neg_sub, mul_neg]
      exact neg_le_abs z
    · rw [FullBand.sq_comm]
      exact (FullBand.sq_le_of_le e).trans (le_abs_self z)
  have ez : z = 0 := abs_nonpos_iff.mp (by linear_combination meas + reverse)
  exact sub_eq_zero.mp ((mul_eq_zero.mp ez).resolve_left ((map_ne_zero _).mpr ht.ne'))

/-- If x is slow enough, both normalized comparator outputs must read
the same length as x; in particular x,y have the same order class. -/
lemma dock (h : Soars P B k x y) {F : ℝ}
    (hs : ∀ᶠ i in B.U, DilationSpeedBound (x i) (F / Real.sqrt (k i))) :
    x.obj = y.obj := by
  let η i := 1000 * (P.H (x i) (y i) + (F / Real.sqrt (k i))^2)
  have hη : Tendsto (fun i => B.weight i * k i * η i) B.U (𝓝 0) := by
    have term : Tendsto (fun i => B.weight i * F^2) B.U (𝓝 0) := by
      simpa using (Batch.VanishingBatch.weight (B := B)).mul_const (F^2)
    have lim := (h.cost.add term).const_mul 1000
    rw [add_zero, mul_zero] at lim
    refine lim.congr' ?_
    filter_upwards [hk.high] with i hi
    have k0 : 0 < k i := by linarith
    dsimp only [η]
    rw [div_pow, Real.sq_sqrt k0.le]
    field_simp
  obtain ⟨a, b⟩ := nest_normalized hk h.left h.right
  have e := read_feather hP hk ht h.left a hη
    ((h.edge.and hs).mono fun _ h => (feathers hP h.1 h.2).1)
    (.inr ((h.left.good.shows_normalizedLow h.right.good).eq.le.trans inf_le_left))
  have f := read_feather hP hk ht h.left b hη
    ((h.edge.and hs).mono fun _ h => (feathers hP h.1 h.2).2)
    (.inl (le_sup_left.trans (h.left.good.shows_normalizedHigh h.right.good).eq.ge))
  rw [(h.left.good.shows_normalizedLow h.right.good).eq] at e
  rw [(h.left.good.shows_normalizedHigh h.right.good).eq] at f
  exact le_antisymm
    ((FullBand.eq_of_length_le inf_le_left e.le).ge.trans inf_le_right)
    (le_sup_right.trans (FullBand.eq_of_length_le le_sup_left f.ge).ge)

lemma brush_equal (h : Soars P B k x y) :
    (brushed k x).obj = (brushed k y).obj := by
  apply (h.brush hP hk).dock hP hk ht (F := 32 * t.width)
  filter_upwards [hk.high, h.left.good.maxwell, h.left.good.localized] with i hi m loc
  refine ⟨by positivity, fun s => ?_⟩
  have := roll_slow (C := 0) m loc (zero_lt_one.trans_le hi) s 0
  rw [StateSpace.dial_zero, sub_zero] at this
  exact this

lemma length (h : Soars P B k x y) :
    x.obj.length = y.obj.length := by
  apply sub_eq_zero.mp
  rw [← sub_eq_zero.mpr (congrArg FullBand.length (h.brush_equal hP hk ht)),
      h.left.length, h.right.length, (nest_brush hk h.left).length, (nest_brush hk h.right).length,
      ← B.eval_sub, ← B.eval_sub]
  obtain ⟨_,a⟩ := h.left
  obtain ⟨_,b⟩ := h.right
  apply B.eval_congr
  filter_upwards [hk.high, a, b] with i hi a b
  exact (roll_length_diff a.2 b.2 hi).symm

/-! ## Conservation -/

lemma D {u v : ComplexBandFamily B t Unit} (h : Soars P B k x y)
    (g : Soars P B k u v) :
    x.obj.D u.obj = y.obj.D v.obj := by
  have e := (h.low hP hk g).length hP hk ht
  rw [(h.left.good.shows.lowOut g.left.good.shows).eq,
      (h.right.good.shows.lowOut g.right.good.shows).eq,
      FullBand.length_inf, FullBand.length_inf, h.length hP hk ht] at e
  exact sub_right_inj.mp e

end Soars
end

section

variable [B.VanishingBatch] {x y u v : ComplexBandFamily B t Unit}
variable [∀ i, (B.arena i).Spry]

lemma Soars.Dshift (hP : Matches P) (hk : Grows B k)
    (h : Soars P B k x y) (g : Soars P B k u v)
    {s : ℝ} (hs : 0 ≤ s) :
    x.obj.Dshift s u.obj = y.obj.Dshift s v.obj := by
  rcases le_or_gt t.width s with ht | ht
  · simp only [FullBand.Dshift, BandFamily.Dshift, StateSpace.Ds_zero ht]
  · have lt : s < t.u - t.l := ht
    let r : t.Span := ⟨t.l + s, by constructor <;> linarith⟩
    let q : t.Span := ⟨t.u - s, by constructor <;> linarith⟩
    have hw : (t.bottom q).width = (t.top r).width :=
      show t.u - s - t.l = t.u - (t.l + s) by ring
    have hw' : 0 < (t.bottom q).width := show 0 < t.u - s - t.l by linarith
    rw [D_clipped h.left.good g.left.good hs ht rfl rfl hw,
        D_clipped h.right.good g.right.good hs ht rfl rfl hw]
    exact ((h.slice hP hk r).2.rebase hP hk hw).D hP hk hw' (g.slice hP hk q).1

end
end Proof

public theorem sweep_bound (t : Therm) (ht : 0 < t.width) (a : Bond) (s : ℝ) (hs : 0 ≤ s) :
    ∃ C : ℕ, ∀ e : Engine, (C:ℝ) ≤ e.k → ∀ x y u v : ComplexState e.arena t Unit,
    Edge x y → Edge u v →
    x.Close a e.k → y.Close a e.k → u.Close a e.k → v.Close a e.k →
    |x.length - y.length| + |(x.Ds s u).toReal - (y.Ds s v).toReal| ≤
      C * (1 + e.k * (gauge.H x y + gauge.H u v)) := by
  by_contra! h
  choose e he x y u v ax au cx cy cu cv fail using h
  let k := fun n => (e n).k
  let L := fun n => (x n).length - (y n).length
  let D := fun n => ((x n).Ds s (u n)).toReal - ((y n).Ds s (v n)).toReal
  let q := fun n => |L n| + |D n|
  let p := fun n => 1 + k n * (gauge.H (x n) (y n) + gauge.H (u n) (v n))
  have fails (n : ℕ) : n * p n < q n := fail n
  have kn n : 0 ≤ k n := (Nat.cast_nonneg _).trans (he n)
  have nx n : 0 ≤ gauge.H (x n) (y n) :=
    (Meter.atA Meter.canonical).nonneg (Meter.formulas.arc_of (ax n))
  have nu n : 0 ≤ gauge.H (u n) (v n) :=
    (Meter.atA Meter.canonical).nonneg (Meter.formulas.arc_of (au n))
  have pone n : 1 ≤ p n :=
    le_add_of_nonneg_right (mul_nonneg (kn n) (add_nonneg (nx n) (nu n)))
  have qpos n : 0 < q n := (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (pone n))).trans_lt (fails n)
  let U := Ultrafilter.of (atTop (α := ℕ))
  let B : Batch ℕ :=
    ⟨⟨U, fun n => (q n)⁻¹, fun n => inv_nonneg.mpr (qpos n).le⟩, fun n => (e n).arena⟩
  have grows : Tendsto (fun n : ℕ => (n:ℝ)) B.U atTop :=
    tendsto_natCast_atTop_atTop.mono_left (Ultrafilter.of_le _)
  have hk : Grows B k := ⟨tendsto_atTop_mono he grows⟩
  have slim (z : ℕ → ℝ) (lo : ∀ n, 0 ≤ z n) (hi : ∀ n, z n ≤ p n) :
      Tendsto (fun n => B.weight n * z n) B.U (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun n => mul_nonneg (B.nonneg n) (lo n)) ?_
      grows.inv_tendsto_atTop
    filter_upwards [grows.eventually (eventually_gt_atTop 0)] with n hn
    change (q n)⁻¹ * z n ≤ (n:ℝ)⁻¹
    rw [inv_mul_le_iff₀ (qpos n), ← div_eq_mul_inv, le_div_iff₀' hn]
    exact (mul_le_mul_of_nonneg_left (hi n) hn.le).trans (fails n).le
  let : B.VanishingBatch := {
    flare := fun n => inferInstanceAs (e n).arena.FlagInterpolation
    fold := fun n => inferInstanceAs (e n).arena.Fold
    weight := by simpa using slim (fun _ => 1) (fun _ => zero_le_one) pone
  }
  let : ∀ n, (B.arena n).Spry := fun n => inferInstanceAs (e n).arena.Spry
  have xy : Soars gauge B k x y :=
    ⟨⟨_, .of_forall fun n => ⟨(ax n).1,cx n⟩⟩, ⟨_, .of_forall fun n => ⟨(ax n).2.1,cy n⟩⟩,
      .of_forall ax, by
        simp only [mul_assoc]
        refine slim _ (fun n => mul_nonneg (kn n) (nx n)) (fun n => ?_)
        unfold p
        linarith [mul_nonneg (kn n) (nu n)]⟩
  have uv : Soars gauge B k u v :=
    ⟨⟨_, .of_forall fun n => ⟨(au n).1,cu n⟩⟩, ⟨_, .of_forall fun n => ⟨(au n).2.1,cv n⟩⟩,
      .of_forall au, by
        simp only [mul_assoc]
        refine slim _ (fun n => mul_nonneg (kn n) (nu n)) (fun n => ?_)
        unfold p
        linarith [mul_nonneg (kn n) (nx n)]⟩
  have el := xy.length Meter.canonical hk ht
  rw [xy.left.length, xy.right.length] at el
  have ed := xy.Dshift Meter.canonical hk uv hs
  rw [← xy.left.good.shows.Dshift uv.left.good.shows hs,
      ← xy.right.good.shows.Dshift uv.right.good.shows hs] at ed
  have l : B.eval L = 0 := (B.eval_sub _ _).trans (sub_eq_zero.mpr el)
  have d : B.eval D = 0 := (B.eval_sub _ _).trans (sub_eq_zero.mpr ed)
  have w : B.eval q = 0 := by
    unfold q
    rw [B.eval_add, B.eval_abs, B.eval_abs, l, d, abs_zero, add_zero]
  rw [B.eval_eq_zero_iff] at w
  have wo : Tendsto (fun n => B.weight n * q n) B.U (𝓝 1) :=
    tendsto_const_nhds.congr fun n => (inv_mul_cancel₀ (qpos n).ne').symm
  exact zero_ne_one (tendsto_nhds_unique w wo)

open OAI.NumberTheory.Transcendence.Schanuel.Circuit Arena

/-- Finite one-step bound of *Arithmetic estimates* (D8), before passing to order. -/
public lemma step_gap {A : Arena} {X : Type} [AddCommGroup X]
    (x y : A X) (s : ℝ) :
    2*s * (D (A.shift x (-s)) y - D y y) ≤ dist x y ^ 2 := by
  let u := highOut (A.shift x (-s)) y
  let v := highOut (A.shift y (-s)) (A.shift y (-s))
  have le : dist u v ^ 2 ≤ dist (A.shift x (-s) ⊠ y) (A.shift y (-s) ⊠ A.shift y (-s)) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg (dist_gradeK ..) _
  rw [sq_pack, A.dist_shift_shift, dist_comm y, A.dist_shift_sq, dist_self] at le
  have bound := sq_nonneg (dist (A.shift u (-s)) v)
  rw [A.dist_shift_sq] at bound
  have d : D (A.shift y (-s)) (A.shift y (-s)) = D y y := defect_shift ..
  have l : A.length u - A.length v = D (A.shift x (-s)) y - D y y + s * width X := by
    unfold u v
    rw [length_highOut, length_highOut, length_shift, d]
    ring
  rw [l] at bound
  linear_combination le + bound

public lemma step_pad {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}
    {ι : Type} [Finite ι] {x y : StateSpace A t ι}
    (hx : x.Localized) (hy : y.Localized) {s : ℝ} (hs : 0 ≤ s) :
    2*s * ((x.Ds s y).toReal - (y.D y).toReal) ≤ dist x y ^ 2 := by
  apply le_of_tendsto
    (((StateSpace.tendsto_real_D_rho hs hx hy).sub (StateSpace.tendsto_real_D_rho le_rfl hy hy)).const_mul _)
  filter_upwards with n
  rw [neg_zero, A.shift_zero]
  refine (step_gap ..).trans (pow_le_pow_left₀ dist_nonneg ?_ _)
  exact ((StateSpace.lipschitz_restrict _).dist_le_mul x y).trans_eq (by simp)

end OAI.AlgebraicGeometry.ZilberPink.Grid.Tuning
