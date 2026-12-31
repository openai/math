module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Prep.Pack
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.PrepAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Margin
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Problem

/-! # Preparation with uniform margins

Nominal box B: either Good (with reference solutions) or of zero depth.
Preparation box: `B.grow r`, with padding radius r, for all sufficiently
small positive r.

Transfer strong convergence from the nominal box to the regions necessary
for preparation, by compactness (using radial invariance). In particular
we need this to extend positivity of the Jacobi determinant slightly beyond
the nominal axis.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Prep

set_option autoImplicit false

noncomputable section

open SmoothBranching SmoothBranching.Extensions

open _root_.Set _root_.Filter
open scoped _root_.ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-! ## Geometry -/

public abbrev small : Filter ℝ := 𝓝[>] (0 : ℝ)

public lemma small_pos : ∀ᶠ r in small, 0 < r := eventually_mem_nhdsWithin
public lemma small_le {δ : ℝ} (h : 0 < δ) : ∀ᶠ r in small, r ≤ δ :=
  (ge_mem_nhds h).filter_mono nhdsWithin_le_nhds

lemma double : Tendsto (fun r => r + r) small small := by
  simp only [← two_mul]
  exact tendsto_iff_comap.mpr (comap_mulLeft_nhdsGT_zero zero_lt_two).ge

variable {B : Box} {r : ℝ} {p : Pt}

public structure Thin (B : Box) : Prop where
  time : B.lo < B.hi
  bot : B.bot = 0
  top : B.top = 0

def Shape (B : Box) := B.Good ∨ Thin B

public lemma Thin.tidy (h : Thin B) : B.Tidy where
  time := h.time.le
  cd_bot v _ := by rw [h.bot]; exact Eventually.of_forall fun _ => contDiffAt_const
  cd_top v _ := by rw [h.top]; exact Eventually.of_forall fun _ => contDiffAt_const

lemma Thin.sep (h : Thin B) (v : ℝ) : B.bot v = B.top v := by rw [h.bot, h.top]

public lemma Thin.base (h : Thin B) (hp : p ∈ B.set) : p ∈ B.base :=
  ⟨hp, (hp.2.1.2.trans_eq (h.sep _).symm).antisymm hp.2.1.1⟩

namespace Shape

lemma tidy (h : Shape B) : B.Tidy := h.elim (·.tidy) (·.tidy)

lemma sep (h : Shape B) (v) (hv : v ∈ Icc B.lo B.hi) :
    ∀ᶠ u in 𝓝 v, B.bot u ≤ B.top u := by
  rcases h with g | t
  · exact ((g.tidy.cont_bot hv).eventually_lt (g.tidy.cont_top hv)
      (g.depth v hv)).mono fun _ h => h.le
  · exact Eventually.of_forall fun _ => (t.sep _).le

lemma baseBox_set (h : Shape B) : B.baseBox.set = B.base :=
  Box.baseBox_set_of fun _ hv => (h.sep _ hv).self_of_nhds

end Shape

/-- Uniform test region. -/
abbrev area (B : Box) (r : ℝ) := (B.fatten (r + r)).set

lemma v_area (hr : 0 < r) :
    vI (B.grow r) r ⊆ Icc (B.lo - (r + r)) (B.hi + (r + r)) :=
  Icc_subset_Icc (sub_le_sub_left (le_add_of_nonneg_right hr.le) _)
    (add_assoc B.hi r r).le

lemma Shape.coverage (h : Shape B) : ∀ᶠ r in small, Frame (B.grow r) r := by
  filter_upwards [small_pos, h.tidy.grow, double.eventually (Box.collar_Icc h.sep),
    double.eventually (Box.collar_Icc h.tidy.cd_bot)] with r hr t sep cd
  have lt (v) (hv : v ∈ vI (B.grow r) r) : B.bot v < B.top v + r :=
    (sep _ (v_area hr hv)).trans_lt (lt_add_of_pos_right _ hr)
  have sub := Icc_subset_Icc (sub_le_self B.lo hr.le)
    (le_add_of_nonneg_right (a := B.hi + r) hr.le)
  exact
    { box :=
        ⟨h.tidy.time.trans_lt (lt_add_of_pos_right _ hr),
          fun v hv => lt v (sub hv), t.cd_bot, t.cd_top⟩
      pos := hr
      sep := fun v hv => (lt v hv).le
      geom := fun _ hv => cd _ (v_area hr hv) }

namespace Frame
variable (h : Frame (B.grow r) r)
include h

lemma body : ((B.grow r).fatten r).set ⊆ area B r := by
  intro p hp
  exact ⟨v_area h.pos hp.1,
    ⟨(sub_le_sub_left (le_add_of_nonneg_right h.pos.le) _).trans hp.2.1.1,
      hp.2.1.2.trans (add_assoc _ r r).le⟩, hp.2.2⟩

lemma area_axis (t : p ∈ area B r) (hp : p.v ≤ B.lo) : p ∈ area B.axisBox r :=
  ⟨⟨t.1.1, hp.trans (le_add_of_nonneg_right (add_nonneg h.pos.le h.pos.le))⟩, t.2⟩

lemma area_bot : ((B.grow r).baseBox.fatten r).set ⊆ area B.baseBox r := by
  have le := le_add_of_nonneg_right (a := r) h.pos.le
  exact fun _ hp => ⟨v_area h.pos hp.1,
    ⟨(sub_le_sub_left le _).trans hp.2.1.1, hp.2.1.2.trans (add_le_add le_rfl le)⟩, hp.2.2⟩

end Frame

/-! ## Sufficient conditions for admissible bands -/

def positive (B : Box) (P : Problem) (p : Pt) : Prop :=
  0 < P.l p ∧ 0 < Axis.jac (baseW B) P p

lemma Band.single {T : Test Problem} {n : ℕ} (h : Band B r T n) :
    Band B r (Test.single T.base) n :=
  { h with
    e := fun p => (h.e p).cd.single
    l := fun p hp => (h.l p hp).cd.single
    left := fun p hp => (h.left p hp).cd.single
    bot := fun p hp => (h.bot p hp).cd.single }

/-- Have regularity on doubled margins. Also need axis positivity
on such a margin.

For a null bottom, this same positivity supplies the guard on the
backwards extension of the bottom face (`Axis.jac_ini`). For v ≥ lo,
just use admissibility on the doubly grown box. -/
lemma Frame.band (h : Frame (B.grow r) r) {T : Test Problem} {n : ℕ}
    (e : ∀ p : Pt, T.At (price n) (fun P _ => P.e) p)
    (l : ∀ p ∈ area B r, T.At (price n) Problem.l p)
    (left : ∀ p ∈ area B.axisBox r, T.At (price n) Problem.left p)
    (bot : ∀ p ∈ area B.baseBox r, T.At (price n) Problem.bot p)
    (g : ∀ p ∈ area B.axisBox r, positive B T.base p)
    (w : T.base.Works (price n) (B.grow (r + r)) (r + r)) :
    Band (B.grow r) r T n ∧ Data (B.grow r) r T.base n := by
  have m : leftPad (B.grow r) r ⊆ area B.axisBox r :=
    fun _ hp => h.area_axis (h.body (h.fat_left hp)) hp.1.le
  suffices band : Band (B.grow r) r T n from
    ⟨band, ⟨band.single, w.shrink (le_add_of_nonneg_right h.pos.le)⟩⟩
  refine
    { toFrame := h
      lapse := fun p hp => (g p (m hp)).1
      jac := fun p hp => (g p (m hp)).2
      scriGood := ?_
      e := e
      l := fun p hp => l p (h.body hp)
      left := fun p hp => left p (m hp)
      bot := fun p hp => bot p (h.area_bot hp) }
  intro hb p hp
  have t := h.body (h.fat_scri hb hp)
  rcases le_total p.v B.lo with le | le
  · have a := g p (h.area_axis t le)
    have hw : p.w = baseW B := hp.1.trans (congrFun hb _).symm
    rw [positive, Axis.jac_ini hw] at a
    exact a
  · have hw : p.w = B.bot p.v := hp.1.trans (congrFun hb _).symm
    exact (w.scri hb p ⟨⟨⟨le, t.1.2⟩, ⟨hw.ge, t.2.1.2⟩, t.2.2⟩, hw⟩).good

/-! ## Margins from strong convergence -/

/-- Axis positivity will follow on the nominal box:
either we already have reference solutions there, or the box is thin,
so we only need admissibility. -/
@[expose] public def Setting {Y : Type} (B : Box) (K : Set Y) (R : Y → Problem) : Prop :=
  (B.Good ∧ ∀ y ∈ K, ∃ s, (R y).Solves 2 B s) ∨
  (Thin B ∧ ∀ y ∈ K, ∃ n δ, (R y).Works n B δ)

lemma Setting.shape {Y : Type} {K : Set Y} {R : Y → Problem} (h : Setting B K R) :
    Shape B := h.imp (·.1) (·.1)

structure Radial (P : Problem) : Prop where
  l : RadialSpin P.l
  left : RadialSpin P.left
  bot : RadialSpin P.bot

lemma radial {P : Problem} {n : ℕ∞ω} (h : P.Works n B r) :
    Radial P where
  l := h.inv.radialSpin
  left p hp c hc := by
    have hn : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    have e : rot (c : ℂ) = 1 := by rw [rot, Complex.conj_ofReal, div_self hn]
    exact (h.spin p.v p.w c _ hn hp).trans (by rw [e, one_zpow, one_mul])
  bot := h.equiv.radialSpin

lemma Radial.pos {P : Problem} (s : Radial P) :
    RadialSpin (positive B P) := by
  intro p hp r hr
  have c t : cw.put t (p.turn r) = (cw.put t p).turn r := by rw [cw_put, cw_put]; rfl
  have ne t : (cw.put t p).u ≠ 0 := by rw [cw_put]; exact hp
  have j : Axis.jac (baseW B) P (p.turn r) = Axis.jac (baseW B) P p :=
    Axis.jac_ray rfl
      (fun t => by rw [c, s.left _ (ne t) _ hr])
      (fun t => by rw [c, s.l _ (ne t) _ hr])
      (by rw [c, s.bot _ (ne _) _ hr])
  rw [positive, s.l p hp r hr, j]
  rfl

variable {Y ι : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {z : Filter ι} {K : Set Y} {P : ι → Y → Problem} {R : Y → Problem}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ}

public lemma repeat_strong {D : Set Y} {f : Y → E} (z : Filter ι)
    (h : ∀ x ∈ D, CD n f x) : StrongNear n z (fun _ => f) f D :=
  fun x hx => (h x hx).near.mono fun _ h => h.tendsCAt

public lemma repeat_conv (z : Filter ι) (h : Problem.ThinRegular n K B R) :
    Problem.Converges n z K B (fun _ => R) R :=
  ⟨repeat_strong z h.e, repeat_strong z h.l, repeat_strong z h.left, repeat_strong z h.bot⟩

lemma thinRegular (c : Problem.Converges n z K B P R) :
    Problem.ThinRegular n K B R where
  e x hx := (c.e x hx).self_of_nhds.contDiffAt
  l x hx := (c.l x hx).self_of_nhds.contDiffAt
  left x hx := (c.left x hx).self_of_nhds.contDiffAt
  bot x hx := (c.bot x hx).self_of_nhds.contDiffAt

variable [FiniteDimensional ℝ Y]

def checkAt (z : Filter ι) (P : ι → Y → Problem) (R : Y → Problem) (y : Y) :
    Test Problem where
  Y := Y
  y := y
  ι := ι
  l := z
  ref := R
  seq := P

/-- From parameter-only convergence to field convergence. -/
lemma test_e {y : Y}
    (h : TendsCAt n z (fun i y => (P i y).e) (fun y => (R y).e) y) (p : Pt) :
    (checkAt z P R y).At n (fun P _ => P.e) p :=
  tendsCAt_fst.andThen (x := (y, p)) h

/-- Axis guard by openness. Crucially we have unconditional regularity
of the Jacobi determinant (`at_jac`). -/
lemma axis_margin (k : IsCompact K) (b : Setting B K R)
    (c : Problem.Converges 2 z K B P R)
    (s : ∀ᶠ j in z ×ˢ 𝓝ˢ K, Radial (P j.1 j.2)) :
    ∀ᶠ r in small, ∀ᶠ j in z ×ˢ 𝓝ˢ K,
      ∀ p ∈ area B.axisBox r, positive B (P j.1 j.2) p := by
  refine double.eventually (b.shape.tidy.axisBox.uniform
    (P := fun i y => positive B (P i y)) k ?_)
  rintro ⟨y, p⟩ ⟨hy, hp⟩
  rw [b.shape.tidy.axisBox_set] at hp
  have a : Axis.ReadyAt (checkAt z P R y) B.axis (baseW B) 2 :=
    { e := fun q _ => test_e (c.e y hy).self_of_nhds q
      l := fun q hq => (c.l (y, q) ⟨hy, hq.1⟩).self_of_nhds
      left := fun q hq => (c.left (y, q) ⟨hy, hq⟩).self_of_nhds
      bot := fun q hq hw => (c.bot (y, q) ⟨hy, base_mem hq hw⟩).self_of_nhds }
  have g : positive B (R y) p := by
    rcases b with ⟨good, h⟩ | ⟨thin, h⟩
    · obtain ⟨f, h⟩ := h y hy
      exact ⟨(h.onSet p hp.1).full.good.1, Axis.jac_pos (s := f)
        slab_axis (det_axis good)
        (fun q hq => (a.l q hq).cd)
        (fun q hq => (a.left q hq).cd)
        (fun q hq => ⟨h.cd q hq.1, (h.onSet q hq.1).full.axisAt⟩)
        (fun q hq => (h.onSet q hq.1).left hq.2)
        (fun q hq hw => (h.onSet q hq.1).bot (base_mem hq hw).2) hp⟩
    · obtain ⟨_, _, h⟩ := h y hy
      have m := thin.base hp.1
      rw [positive, Axis.jac_ini (baseW_corner ⟨hp, m⟩)]
      exact (h.scri thin.bot p m).good
  have lg := (a.l p hp).tc.tendsto.eventually (lt_mem_nhds g.1)
  have jg := (a.at_jac slab_axis le_rfl le_rfl hp).tc.tendsto.eventually (lt_mem_nhds g.2)
  have slice : Tendsto (fun j : ι × Y × Pt => (j.1, j.2.1)) (z ×ˢ 𝓝 (y, p)) (z ×ˢ 𝓝ˢ K) :=
    tendsto_fst.prodMk ((continuousAt_fst.mono_right (nhds_le_nhdsSet hy)).comp tendsto_snd)
  filter_upwards [lg, jg, slice.eventually s,
    tendsto_snd.eventually (continuousAt_snd.snd.eventually_ne hp.1.2.2)]
    with x lg jg s ne r hr
  rw [s.pos _ ne _ hr]
  exact ⟨lg, jg⟩

lemma axis_margin_ref (k : IsCompact K) (b : Setting B K R)
    (c : Problem.ThinRegular 2 K B R)
    (s : ∀ᶠ y in 𝓝ˢ K, Radial (R y)) :
    ∀ᶠ r in small, ∀ᶠ y in 𝓝ˢ K,
      ∀ p ∈ area B.axisBox r, positive B (R y) p :=
  (axis_margin k b (repeat_conv (pure ()) c) (tendsto_snd.eventually s)).mono
    fun _ h => (tendsto_const_pure.prodMk tendsto_id).eventually h

/-- Regularity for convergence tests based at the reference and
for single member tests. -/
lemma extend (f : Problem → Pt → E) (k : IsCompact K) (b : B.Tidy)
    (s₀ : ∀ᶠ y in 𝓝ˢ K, Radial (R y))
    (s : ∀ᶠ j in z ×ˢ 𝓝ˢ K, Radial (P j.1 j.2))
    (rad : ∀ P, Radial P → RadialSpin (f P))
    (c : StrongNear n z (fun i x => f (P i x.1) x.2) (fun x => f (R x.1) x.2) (K ×ˢ B.set)) :
    ∀ᶠ r in small,
      (∀ᶠ y in 𝓝ˢ K, ∀ p ∈ area B r, (checkAt z P R y).At n f p) ∧
      ∀ᶠ j in z ×ˢ 𝓝ˢ K, ∀ p ∈ area B r, (Test.single (P j.1 j.2)).At n f p := by
  change StrongNear _ _ (fun i => Function.uncurry fun y => f (P i y))
    (Function.uncurry fun y => f (R y)) _ at c
  have rs := s.mono fun _ h => rad _ h
  obtain ⟨δ, d, m⟩ := c.point_margin k b rs (s₀.mono fun _ h => rad _ h)
  filter_upwards [double.eventually (small_le d), double.eventually (c.fatten_cd k b rs)]
    with r dr e
  exact ⟨m.mono fun _ h _ hp => h _ (B.fatten_mono dr hp),
    e.mono fun _ h p hp => CD.single
      ((h p hp).comp p (contDiffAt_const.prodMk contDiffAt_id))⟩

lemma bands (k : IsCompact K) (b : Setting B K R)
    (c : Problem.Converges (price n) z K B P R)
    (w₀ : ∀ᶠ r in small, ∀ᶠ y in 𝓝ˢ K, (R y).Works (price n) (B.grow r) r)
    (w : ∀ᶠ r in small, ∀ᶠ j in z ×ˢ 𝓝ˢ K,
      (P j.1 j.2).Works (price n) (B.grow r) r) :
    ∀ᶠ r in small,
      (∀ᶠ y in 𝓝ˢ K, Band (B.grow r) r (checkAt z P R y) n ∧ Data (B.grow r) r (R y) n) ∧
      ∀ᶠ j in z ×ˢ 𝓝ˢ K, Data (B.grow r) r (P j.1 j.2) n := by
  obtain ⟨_, r₀, rs⟩ := (w₀.and w).exists
  have s₀ := r₀.mono fun _ h => radial h
  have s := rs.mono fun _ h => radial h
  have low := c.of_le (show 2 ≤ _ by have := le_price n; omega)
  have t := b.shape.tidy
  have l := extend Problem.l k t s₀ s (fun _ => Radial.l) c.l
  have left := extend Problem.left k t.axisBox s₀ s (fun _ => Radial.left)
    (n := price n) (by rw [t.axisBox_set]; exact c.left)
  have bot := extend Problem.bot k t.baseBox s₀ s (fun _ => Radial.bot)
    (n := price n) (by rw [b.shape.baseBox_set]; exact c.bot)
  filter_upwards [b.shape.coverage, axis_margin_ref k b (thinRegular low) s₀,
    axis_margin k b low s, l, left, bot, double.eventually w₀, double.eventually w]
    with r frame guard₀ guard l left bot w₀ w
  constructor
  · filter_upwards [mem_nhdsSet_iff_forall.mpr c.e, l.1, left.1, bot.1, guard₀, w₀]
      with y e l left bot g w using frame.band (test_e e) l left bot g w
  · filter_upwards [l.2, left.2, bot.2, guard, w] with j l left bot g w
      using (frame.band (fun _ => CD.single contDiffAt_const) l left bot g w).2

/-- Finite-order preparation on a slightly grown box, with strong convergence.
We ask that both families (sequence and reference) are admissible there. -/
public lemma prepare (k : IsCompact K) (b : Setting B K R)
    (c : Problem.Converges (price (n+2)) z K B P R)
    (w₀ : ∀ᶠ r in small, ∀ᶠ y in 𝓝ˢ K, (R y).Works (price (n+2)) (B.grow r) r)
    (w : ∀ᶠ r in small, ∀ᶠ j in z ×ˢ 𝓝ˢ K,
      (P j.1 j.2).Works (price (n+2)) (B.grow r) r) :
    ∀ᶠ r in small, ∃ f : Problem → Pt → State,
      (∀ᶠ y in 𝓝ˢ K, Pack (B.grow r) r (R y) n (f (R y))) ∧
      (∀ᶠ j in z ×ˢ 𝓝ˢ K, Pack (B.grow r) r (P j.1 j.2) n (f (P j.1 j.2))) ∧
      StrongNear (n+1) z (fun i x => f (P i x.1) x.2)
        (fun x => f (R x.1) x.2) (K ×ˢ B.set) := by
  filter_upwards [small_pos, bands k b c w₀ w] with r hr band
  refine ⟨finite (B.grow r) r n, band.1.mono fun _ h => h.2.finite_pack,
    band.2.mono fun _ h => h.finite_pack, ?_⟩
  rintro ⟨y, p⟩ ⟨hy, hp⟩
  filter_upwards [continuousAt_fst.eventually (band.1.filter_mono (nhds_le_nhdsSet hy)),
    continuousAt_snd.eventually (b.shape.tidy.nhds_fatten hp hr)] with x h hx
  exact (h.1.finite_at _ ⟨⟨hx.1.1, hx.1.2.trans (le_add_of_nonneg_right hr.le)⟩, hx.2.2⟩).pred.pred

/-! ### Smooth case -/

/-- Add a dummy parameter. We will also reuse this when applying
the solver with constant data families. -/
public lemma dummy {R : Problem} (s : R.Smooth B) (z : Filter ι) :
    Problem.Converges n z ({0} : Set ℝ) B (fun _ _ => R) (fun _ => R) :=
  repeat_conv z
    { e := fun _ _ => contDiffAt_const
      l := fun x hx => ((s.l _ hx.2).self_of_nhds.of_le (castBelow n)).comp x contDiffAt_snd
      left := fun x hx => ((s.left _ hx.2).self_of_nhds.of_le (castBelow n)).comp x contDiffAt_snd
      bot := fun x hx => ((s.bot _ hx.2).self_of_nhds.of_le (castBelow n)).comp x contDiffAt_snd }

lemma smooth_area {f : Pt → E} (b : B.Tidy)
    (s : RadialSpin f)
    (c : ∀ p ∈ B.set, ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ f q) :
    ∀ᶠ r in small, ∀ p ∈ area B r, ContDiffAt ℝ ∞ f p := by
  have h := b.uniform_fixed (P := fun (_ : ℝ) p => ContDiffAt ℝ ∞ f p)
    (K := {0}) isCompact_singleton fun x hx => by
      filter_upwards [continuousAt_snd.eventually (c _ hx.2),
        continuousAt_snd.snd.eventually_ne hx.2.2.2] with y cy ny r hr
      have d := contDiffAt_joint_turn (cy.comp y contDiffAt_snd)
        (Eventually.of_forall fun _ => s) ny hr
      exact d.comp _ (contDiffAt_const.prodMk contDiffAt_id)
  exact double.eventually (h.mono fun _ h => h.self_of_nhdsSet _ rfl)

/-- In the smooth, single-problem case we have admissible bands
simultaneously for all orders. -/
public lemma smooth_data {P : Problem} {f : Pt → State}
    (b : B.Good) (c : P.Smooth B) (sol : P.Solves 2 B f)
    (w : ∀ᶠ r in small, P.Works ∞ (B.grow r) r) :
    ∀ᶠ r in small, ∀ n, Data (B.grow r) r P n := by
  obtain ⟨_, hw⟩ := w.exists
  have s := radial hw
  have l := smooth_area b.tidy s.l c.l
  have left := smooth_area b.tidy.axisBox s.left (by rw [b.tidy.axisBox_set]; exact c.left)
  have bot := smooth_area b.tidy.baseBox s.bot (by rw [b.baseBox_set]; exact c.bot)
  have g := axis_margin_ref isCompact_singleton (.inl ⟨b, fun _ _ => ⟨f, sol⟩⟩)
    (thinRegular (dummy c (pure ()))) (Eventually.of_forall fun _ => s)
  filter_upwards [Shape.coverage (.inl b), l, left, bot, g, double.eventually w]
    with r frame l left bot g w n
  exact (frame.band (T := Test.single P)
    (fun _ => CD.single contDiffAt_const)
    (fun _ hp => CD.single ((l _ hp).of_le (castBelow _)))
    (fun _ hp => CD.single ((left _ hp).of_le (castBelow _)))
    (fun _ hp => CD.single ((bot _ hp).of_le (castBelow _)))
    (g.self_of_nhdsSet _ rfl)
    (w.of_le (castBelow _))).2

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Prep
