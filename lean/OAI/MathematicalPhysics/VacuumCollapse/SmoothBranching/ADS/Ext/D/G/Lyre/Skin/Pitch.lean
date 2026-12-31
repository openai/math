module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Strings

/-!
# Driver tests and response

After removing the still visible (but slow) modulation in a TT window,
we have better width estimates for the actual TT amplitude. This lets
us justify local inversion at some secular frequencies, and in all
cases replace model transport by ruling differentiation.

Together with support and rail checks this suffices for the main
response law, assuming agreement on duplicates.
See `Act.prelude`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Skin

set_option autoImplicit false

@[expose] public section
noncomputable section

open Head Geo DSL ZoomCalc Axis
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom] {m : Menu}

variable [Pen.Press] [Camera] [E.Size]
variable {s : Skin m} {p : Concert m} {i : Mode m K} {z : K4}

local notation "r" => score i
local notation "η" => whistle i
local notation "w" => s.window i
local notation "a" => s.boost r z

open EE SW

local notation "P" => s.palm i z
local notation "D" => s.finger i z
local notation "x₀" => Window.chart w z

/-- Matrix with all carriers removed. -/
def peeled (s : Skin m) (i : Mode m K) (y : MF) : MF :=
  fun x => Matrix.of fun j k => s.strip (score i) (whistle i) (fun x' => y x' j k) x

/-- Label stripped of remaining modulation. -/
def chime (s : Skin m) (i : Mode m K) (y : MF) (z : K4) :=
  let u := s.window i
  (u.amp z)⁻¹ • readTT (u.u z) (u.h z) (u.metric (s.peeled i y) z)

def Loose (s : Skin m) (i : Mode m K) (y : MF) : Prop :=
  ∀ j k, s.breadth (score i) (whistle i) (fun x => y x j k)

namespace Local
variable (g : s.Local p i z) {y : MF} (b : s.WhistleOK)
include g

theorem label_price [ArcTheory] {n} (hy : Price n ((w).Y y z)) : Price n ((w).label y z) := by
  have c : Price 0 (half : KC) := by
    have t : Price 0 (half : K) := Price.one.of_abs_le (by norm_num [half])
    simpa only [half, map_inv₀, map_ofNat, KC.ofK_inv, KC.ofK_ofNat] using t.ofK
  have t (j) : Price n (pair (raise ((w).u z) ((w).h z j)) ((w).Y y z)) := by
    have h := (g.u_price.matMul (g.h_price.apply j)).matMul g.u_price
    exact Price.sum fun i' _ => Price.sum fun j _ => ((h i' j).mul (hy i' j)).mono (by simp)
  intro j
  exact (g.amp_exact.low.inv.mul (c.mul (t j))).mono (by simp)

include b in
theorem label_eq (y : MF) : (w).label y z = s.bend i z • s.chime i y z := by
  have e : s.bend i z • s.peeled i y x₀ = ((w).e z)⁻¹ • y x₀ :=
    Matrix.ext fun j k => g.bend_mul_strip b (fun x => y x j k)
  rw [Window.label, chime, smul_comm (s.bend i z), ← (lin_readTT ..).map_smul (s.bend i z)]
  congr 2
  rw [Window.Y, Window.metric, Window.metric, smul_comm (s.bend i z), ← smul_mul_assoc (s.bend i z),
    ← mul_smul_comm (s.bend i z), e, mul_smul_comm, smul_mul_assoc, smul_comm]

variable [ArcTheory]

include b in
theorem chime_price {n} (hy : Price n ((w).Y y z)) : Price n (s.chime i y z) := by
  have h := (g.bend_exact b).low.inv.smul (g.label_price hy)
  rw [g.label_eq b, inv_smul_smul₀ (g.bend_exact b).ne_zero] at h
  simpa only [neg_zero, zero_add] using h

variable [TransferTheory] [FilterTheory] [ElemTheory]

theorem chime_width (l : s.Loose i y) : Hol (s.chime i y) P := by
  have m₀ : Hol ((w).metric (s.peeled i y)) P :=
    (Hol.const _).smul' ((g.jac_width.transposeZ.matMulZ
      (hol_matrix_iffZ.mpr (fun j k => g.strip_width (l j k)))).matMulZ g.jac_width)
  have u : Hol (w).u P := g.sight.u
  have h : Hol (w).h P := g.sight.h
  refine Hol.smul' (show Hol (fun t => ((w).amp t)⁻¹) P from g.sight.inv_amp) ?_
  rw [hol_pi_iff]
  intro j
  have raised := (u.matMulZ (h.apply j)).matMulZ u
  refine (Hol.const _).mul ?_
  exact Hol.sum fun j _ => Hol.sum fun k _ => (raised.entryZ j k).mul (m₀.entryZ j k)

include b

theorem label_width (l : s.Loose i y) : Hol ((w).label y) D :=
  ((g.bend_width b).smul' ((g.chime_width l).mono g.finger_palm)).congr
    (fun _ ht => ((g.palm (g.finger_palm ht)).label_eq b y).symm)

theorem dif_label (l : s.Loose i y) (j) :
    stroke ((w).label y) z j =
      stroke (s.bend i) z j • s.chime i y z +
      s.bend i z • stroke (s.chime i y) z j := by
  apply HasDifZ.difZ
  refine ((g.at_finger (g.bend_width b)).hasDifZ _ |>.smul'
    ((g.at_palm (g.chime_width l)).hasDifZ _)).congr ?_
  exact Filter.mem_of_superset (disc_mem_nhdsZ (w).rate) (fun _ ht => ((g.palm (g.disc_palm ht)).label_eq b y).symm)

variable [SW.Theory]

theorem align (q : (r).sec) (l : s.Loose i y) {n}
    (m₀ : ∀ t ∈ P, Price n ((w).Y y t)) :
    Price (n + (w).slack) ((w).drive y z - stroke ((w).label y) z 3) :=
  g.bow q (g.label_width b l)
    (fun _ ht => (g.palm (g.finger_palm ht)).label_price (m₀ _ (g.finger_palm ht)))

theorem socket_inverts (q : (r).sec) (j : Kit.pure r η = false)
    (l : s.Loose i y) {n} (m₀ : ∀ t ∈ P, Price n ((w).Y y t)) :
    Price (n + (w).slack) ((w).socket z • (w).drive y z - (w).label y z) := by
  rw [← sub_add_cancel ((w).drive y z) (stroke ((w).label y) z 3), smul_add, add_sub_assoc]
  refine (((g.socket_price' b q j).smul (g.align b q l m₀)).mono (zero_add _).symm.le).add ?_
  have c (t) (ht : t ∈ P) := (g.palm ht).chime_price b (m₀ t ht)
  rw [g.dif_label b l, g.label_eq b, smul_add, smul_smul, add_sub_right_comm, ← sub_smul]
  refine (((g.socket_bend b q j).smul (c z (g.disc_palm mem_disc_self))).mono
    (add_comm ..).le).add ?_
  apply ((g.socket_price b q j).smul ((g.bend_exact b).price.smul
    (price_stroke (q := -(s.payload i + s.fineFee)) (g.chime_width l) c ?_))).mono
  · linarith
  · rw [neg_add_cancel]
    exact Price.one

end Local

omit [Request] [Design] [Forecast] [Camera] [Pen.Press] [E.Size] in
private theorem derivative_lifts [TransferTheory] [FilterTheory]
    {S : Type} [AddCommGroup S] [Module ℝ S]
    {Y : Type} [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]
    [Reps Y S] [RepsCart Y S]
    {f : K4 → Y} {U} (hl : LiftsOn f U) {t}
    (h : ∀ x ∈ U, disc t x ⊆ U ∧ Hol f (disc t x))
    (j) : LiftsOn (fun x => stroke f x j) U := by
  have e := hl.difZ_local h
  have m₀ : LiftsOn (fun x => (x, (Pi.single j 1 : K4))) U :=
    LiftsOn.id.pair (LiftsOn.const _)
  exact e.comp m₀ (fun _ hx => ⟨hx, trivial⟩)

namespace Playing
variable (g : s.Playing p i) (b : s.WhistleOK) {y : MF}
include g
variable [ArcTheory] [TransferTheory] [FilterTheory]

theorem label_lifts (h : Lifts y) : LiftsOn ((w).label y) (w).S := by
  obtain ⟨⟨H, hH⟩, ⟨U, hU⟩, L, -⟩ := g.lift_cell
  have M : LiftsOn ((w).Y y) (w).S := by
    refine g.lifts_e.smul ((LiftsOn.const _).smul (LiftsOn.matMul ?_ g.fluid_jac.2))
    have tr : LiftsOn (fun t => ((w).jac t)ᵀ) (w).S := by
      obtain ⟨J, hJ⟩ := g.fluid_jac.2
      exact ⟨fun t => (J t)ᵀ, fun _ ht _ hx j k => hJ ht hx k j⟩
    exact tr.matMul (h.comp g.fluid_chart.2 (Set.mapsTo_univ ..))
  refine ((L.mono (Set.subset_univ _)).inv (fun _ ht => (g.point ht).amp_exact.ne_zero)).smul ?_
  obtain ⟨Y, hY⟩ := M
  exact ⟨fun t => readTT (U t) (H t) (Y t), fun _ ht _ hx =>
    PolyRead.reads_readTT (hU trivial hx) (hH trivial hx) (hY ht hx)⟩

variable [ElemTheory]
include b

theorem label_d_lifts (h : Lifts y) (l : s.Loose i y) (j) :
    LiftsOn (fun t => stroke ((w).label y) t j) (w).S :=
  derivative_lifts (g.label_lifts h) (fun t ht => ⟨g.wide_window t ht,
    ((g.point ht).label_width b l).mono g.disc_finger⟩) j

omit g b [Pen.Press] [Camera] [ArcTheory] [TransferTheory] [FilterTheory] [ElemTheory] in
theorem rail_d {u : Rail} (e : (w).rail z = some u) (t) :
    HasDifZ u.curve t 1 (Pi.single 3 1) := by
  rw [(rail_some e).2]
  apply hasDifZ_pi_iff.mpr
  intro j
  change HasDifZ (fun c => Function.update z 3 c j) _ _ _
  by_cases h : j = 3
  · subst j; simp only [Function.update_self, Pi.single_eq_same]; exact .id
  · simp only [Function.update_of_ne h, Pi.single_eq_of_ne h]; exact .const _

theorem tracks [SW.Theory] (good : (w).Good)
    {U} (wide : s.Wide U) (closed : (w).Closed (s.spanOver i U))
    (h : Lifts y) (l : s.Loose i y) {n}
    (wt : (w).Weight (s.spanOver i U) n y) :
    (w).Tracks (s.spanOver i U) n y := by
  have M {z} (hz : z ∈ s.spanOver i U) : ∀ t ∈ s.palm i z, Price n ((w).Y y t) :=
    fun _ ht => wt.main _ ((g.point hz.1).palm_above wide hz.2 ht)
  have cost : n + 10000 * (w).fee ≤ n + (w).slack := by
    unfold Window.slack; linarith only [good.fee]
  constructor
  · intro q z hz e
    exact ((g.point hz.1).socket_inverts b q (rail_none.mp e) l (M hz)).mono cost
  · intro q z hz u e
    have rg := good.rail q z hz.1 u e
    refine ⟨_, (g.label_d_lifts b h l 3).comp rg.curve rg.maps, ?_, ?_⟩
    · intro t ht
      have gp := g.point (rg.maps ht)
      exact (rail_d e t).comp (gp.at_finger (gp.label_width b l))
    · intro t ht
      have mu := closed q z hz u e ht
      simpa only [neg_sub] using ((g.point mu.1).align b q l (M mu)).neg.mono cost

end Playing

/-! ## Rails in pure windows -/

local notation "d" => s.perch (Head.Score.anchor r)
local notation "T" => s.patches r η
local notation "R" => s.rail r η z

omit [Pen.Press] [Camera] in
theorem pure_patches (q : Kit.pure r η) : T = (d).tent := by
  ext c
  constructor
  · exact fun h => ⟨h.1, h.2.1⟩
  · intro h
    refine ⟨h.1, h.2, (fun h => (h (pure_iff.mp q).2.2).elim), ?_⟩
    intro j hj
    rw [pure_solo q hj]
    exact ⟨_, h.1, rfl⟩

theorem Playing.channel (g : s.Playing p i) (q : Kit.pure r η) (c) (hc : c ∈ T) :
    (d).wing.Channel c.1 ∧ ∀ t, (d).wing.Pass c.1 c.2 t → (c.1, t) ∈ T := by
  rw [pure_patches q] at hc ⊢
  have prop := g.propels _ g.anchor_e
  have beam := prop.beam hc.1.shine_pos
  exact ⟨beam.channel, fun _ ht => prop.span hc (beam.pass ht)⟩

namespace Local
variable (g : s.Local p i z)
include g

theorem beam : (d).Beam (a).1 :=
  (g.propels _ g.anchor_e).beam g.attach.shine_pos

theorem lined : (d).wing.Lined (a).1 R :=
  ⟨rfl, g.beam.left, g.beam.right⟩

theorem rail_good (q : Kit.pure r η) : (R).Good (w).fee (w).S z := by
  have c := g.beam.channel
  have prop := g.propels _ g.anchor_e
  have dom (t) : t ∈ (R).domain ↔ ((a).1, t) ∈ (d).tent := by
    rw [← pure_patches q]; exact Iff.rfl
  have now : Price 0 (R).now := g.time _ _ g.lit
  have edge := g.edge_price (r).anchor
  have fee : -(w).fee ≤ 0 := neg_nonpos.mpr g.fee_pos.le
  have slope : (R).slope = (d).wing.tick (a).1 := funext fun t => (c.hasDif t).difZ
  exact {
    here := Function.update_eq_self 3 z
    left := fun _ ht => (dom _).mpr (prop.span g.tent (.inl ht))
    right := fun _ ht => (dom _).mpr (prop.span g.tent (.inr ht))
    near := by
      refine ⟨s.rangeWidth, fun t ht => (dom _).mpr (prop.tent g.tent (mem_disc.mpr ?_))⟩
      exact (show High s.rangeWidth ((a).1 - (a).1) by rw [sub_self]; exact High.zero).pair (mem_disc.mp ht)
    maps := by
      intro t ht
      change s.boost r (Function.update z 3 t) ∈ T
      rw [boost_slide]; exact ht
    curve := by
      apply LiftsOn.pi
      intro j
      change LiftsOn (fun t => Function.update z 3 t j) _
      by_cases e : j = 3
      · simp only [e, Function.update_self]; exact .id
      · simp only [Function.update_of_ne e]; exact .const _
    switch := c.lifts.mono (Set.subset_univ _)
    slope := by rw [slope]; exact c.tick.mono (Set.subset_univ _)
    hasDifZ := fun t _ => by rw [slope]; exact c.hasDif t
    price_left := (now.sub edge.neg).mono fee
    price_right := (now.sub edge).mono fee
    price_switch := fun t _ =>
      (Price.one.of_abs_le (by
        rw [g.lined.switch, abs_one, abs_of_nonneg (c.latch t).1]
        exact (c.latch t).2)).mono fee
  }
end Local

namespace Playing
variable (g : s.Playing p i)
include g

theorem closed [RingTheory] {U} (h : s.Holds U) : (w).Closed (s.spanOver i U) := by
  intro _ z hz u e t ht
  obtain ⟨q, rfl⟩ := rail_some e
  have gp := g.point hz.1
  have pass := gp.beam.channel.samples_pass gp.lined t ht
  refine ⟨?_, ?_⟩
  · change s.boost r (Function.update z 3 t) ∈ T
    rw [boost_slide]
    exact (g.channel q _ hz.1).2 t pass
  · change (d).pos (s.boost r (Function.update z 3 t)) ∈ U
    rw [boost_slide]
    exact h _ g.anchor_e _ _ gp.attach ⟨hz.2, gp.site.1⟩ t pass

theorem good [ArcTheory] [TransferTheory] [FilterTheory] [ElemTheory] [SW.Theory]
    (b : s.WhistleOK) : (w).Good :=
  g.good_of (g.socket b) (fun _ _ hz _ e =>
    (rail_some e).2.symm ▸ (g.point hz).rail_good (rail_some e).1)

end Playing

/-! ## No response off mode footprint

Even though we might move along a ruling, a branch activated there
would be attached here as well.
-/

omit [Request] [Design] [Forecast] [Camera] [Pen.Press] [E.Size] in
private theorem eval_zero [RingTheory] [IntegrationTheory]
    (p : K → Pulse KC) (f : Wing K) (l) (pc : f.Channel l)
    (lin : ∀ t, (p t).Linear) (o) (y : K → KM) (t)
    (here : y t = 0) (away : ∀ u, f.Pass l t u → y u = 0) :
    Pulse.eval p f l o y t = 0 := by
  have c : f.carry l o (fun u => (p u).send o (y u)) t = 0 := by
    funext j
    refine (pc.ring_congr (v' := fun _ => 0) ?_ o).trans ?_
    · intro u hu; dsimp only
      rw [away _ hu, ((lin _).send _).map_zero]
      rfl
    · cases o <;> simp [Wing.ring]
  cases o <;>
    simp only [Pulse.eval, here, c, (lin _).emit.map_zero, ((lin _).point _).map_zero,
      sub_zero, add_zero]

omit [Request] [Design] [Forecast] [Camera] [Pen.Press] [E.Size] in
private theorem flare_bright {x} (h : flare 1 x ≠ 0) : Stave.Bright x := by
  apply Stave.Bright.milli
  by_contra! b
  rw [flare, K.smoothTransition.zero_of_nonpos (by norm_num; linarith : 2 ^ (1 + 1) * x - 1 ≤ 0),
    KC.ofK_zero] at h
  contradiction

omit [Camera] [Pen.Press] in
private theorem shade_shine {c} (h : s.kit.shade r c ≠ 0) :
    0 < (d).wing.shine c.1 := by
  change 0 < (s.kit.wing r).shine c.1
  by_contra! b
  rw [Kit.shade, K.smoothTransition.zero_of_nonpos (by linarith), zero_mul] at h
  contradiction

theorem Playing.attach_of_hit (g : s.Playing p i) {c}
    (hc : 0 < (d).wing.chart.light c)
    (h : (d).pos c ∈ s.plan.face i) : Attached (d).wing c := by
  obtain ⟨b, hb, e⟩ := h.2.2 _ g.anchor
  have l : Stave.Bright _ := (g.scroll _).attaches hb
  exact (g.scroll _).same_attached hb ⟨l.pos, hc, e⟩

private theorem Playing.segment_off [RingTheory] [IntegrationTheory]
    (g : s.Playing p i)
    {y} (hy : ∀ x, x ∉ s.plan.face i → y x = 0)
    (c) (hc : c ∈ (d).sill) (off : (d).pos c ∉ s.plan.face i)
    (shade : s.kit.shade r c ≠ 0) (o) :
    (s.kit.segment r η c.1).eval o y c.2 = 0 := by
  cases q : Kit.pure r η
  · have here : y ((s.kit.b.chart (r).anchor).pos c) = 0 := hy _ off
    rw [Kit.segment_local _ _ _ _ q, here]
    exact ((Kit.linear_pulse ..).point _).map_zero
  · have prop := g.propels _ g.anchor_e
    have beam := prop.beam (shade_shine shade)
    refine eval_zero _ _ _ beam.channel (fun _ => Kit.linear_pulse ..) _ _ _ (hy _ off) ?_
    intro u hu
    refine hy _ (fun h => ?_)
    have child := beam.spans hc (beam.pass hu)
    have here : c ∈ T :=
      (pure_patches q).symm ▸ prop.attach hc (g.attach_of_hit child.1.pos h).1
    exact off here.2

theorem Playing.support [RingTheory] [IntegrationTheory]
    (g : s.Playing p i) {y} (hy : ∀ x, x ∉ s.plan.face i → y x = 0)
    (x) (off : x ∉ s.plan.face i) (o) :
    s.kit.op r η o y x = 0 := by
  simp only [Kit.op]
  by_cases b : s.kit.cut x = 0
  · rw [b, KC.ofK_zero, zero_smul]
  apply smul_eq_zero_of_right
  by_cases f : flare 1 ((s.kit.wing r).chart.pad x) = 0
  · rw [f, zero_smul]
  apply smul_eq_zero_of_right
  have p₀ := flare_bright f
  have sh := g.supp x ⟨_, g.anchor_e, p₀⟩ b
  have ch := (g.scroll (r).anchor).chart
  apply Finset.sum_eq_zero
  intro j _
  by_cases k : (s.kit.wing r).chart.share j x = 0
  · rw [k, KC.ofK_zero, zero_smul]
  apply smul_eq_zero_of_right
  by_cases l : s.kit.shade r ((s.kit.wing r).chart.back j x) = 0
  · rw [l, KC.ofK_zero, zero_smul]
  apply smul_eq_zero_of_right
  have pos := lt_of_le_of_ne (ch.share j x).1 (Ne.symm k)
  have e := ch.pos_back p₀.pos pos
  have h := ch.light_back p₀.pos pos
  refine g.segment_off hy ((d).wing.chart.back j x) ⟨?_, ?_⟩ ?_ l o
  · rw [h]; exact p₀
  · unfold Perch.pos; rw [e]; exact sh
  · unfold Perch.pos; rw [e]; exact off

/-! ## Assembly criterion: agreement on duplicates -/

section
variable (s : Skin m) (i : Mode m K)

structure Unison (c b : Coord K) : Prop where
  cell (y) :
    (s.kit.cell (score i) b).emit ((s.kit.cell (score i) b).label y) =
      (s.kit.cell (score i) c).emit ((s.kit.cell (score i) c).label y)
  op {y} : Lifts y → ∀ o,
    (s.kit.segment (score i) (whistle i) b.1).eval o y b.2 =
      (s.kit.segment (score i) (whistle i) c.1).eval o y c.2

def Accord : Prop :=
  ∀ c ∈ s.patches (score i) (whistle i), ∀ b,
    (s.b.chart (score i).anchor).Same c b → s.Unison i c b
end

namespace Playing
variable (g : s.Playing p i)
include g

local notation "C" => Wing.chart (Perch.wing d)

private theorem pad_one (c) (h : c ∈ T) : (C).pad ((C).pos c) = 1 := by
  have sc := g.scroll (r).anchor
  have l : Stave.Bright _ := sc.attaches h.1
  have canvas : (d).wing.canvas c = 1 :=
    ((g.propels _ g.anchor_e).beam h.1.shine_pos).canvas ⟨l, h.2.1⟩
  rw [sc.chart.pad_at l.pos]
  exact sc.light (canvas.symm ▸ zero_lt_one)

theorem patch_same {c b} (h : c ∈ T) (e : (C).Same c b) : b ∈ T :=
  ⟨(g.scroll _).same_attached h.1 e,
    show (C).pos b ∈ s.face r η from e.pos ▸ h.2⟩

omit g [Camera] [Pen.Press] in
private theorem shade_one (c) (h : c ∈ T) : s.kit.shade r c = 1 := by
  have j := h.1.1 (7 / 10) (by norm_num)
  have k := h.1.2 (8 / 10) (by norm_num)
  rw [map_div₀, map_ofNat, map_ofNat] at j k
  rw [Kit.shade, K.smoothTransition.one_of_one_le (by linarith),
    K.smoothTransition.one_of_one_le (by linarith), one_mul]

private theorem at_root (c) (h : c ∈ T) (Y : Coord K → KM)
    (e : ∀ b, (C).Same c b → Y b = Y c) :
    let x := (C).pos c
    flare 1 ((C).pad x) • ∑ j : Branch,
      (↑((C).share j x) : KC) •
        (↑(s.kit.shade r ((C).back j x)) : KC) • Y ((C).back j x) =
      Y c := by
  dsimp only
  rw [g.pad_one c h, flare, K.smoothTransition.one_of_one_le (by norm_num), KC.ofK_one, one_smul]
  have sc := g.scroll (r).anchor
  have pad : 0 < (C).pad ((C).pos c) := by rw [g.pad_one c h]; exact zero_lt_one
  refine Eq.trans (b := ∑ j : Branch, (↑((C).share j ((C).pos c)) : KC) • Y c) ?_ ?_
  · apply Finset.sum_congr rfl
    intro j _
    rcases (sc.chart.share j ((C).pos c)).1.eq_or_lt with z | t
    · rw [← z, KC.ofK_zero, zero_smul, zero_smul]
    · have b := sc.branch (sc.attaches h.1) t
      rw [e _ b, shade_one _ (g.patch_same h b), KC.ofK_one, one_smul]
  · rw [← Finset.sum_smul, ← KC.ofK_sum, sc.chart.sum_share pad, KC.ofK_one, one_smul]

end Playing

variable [ArcTheory] [TransferTheory] [FilterTheory] [ElemTheory] [SW.Theory]
variable [RingTheory] [IntegrationTheory]

theorem Playing.prepared (g : s.Playing p i)
    (b : s.WhistleOK) (e : s.Accord i) : s.Prepared i where
  soft := g.soft b
  bounds := g.bounds
  wide := g.wide_above
  closed := g.closed
  tracks wide hold h l wt := g.tracks b (g.good b) wide (g.closed hold) h l wt
  face := g.face
  pixel _ hz := g.pixel_eq b hz
  boost := g.boost
  phase q _ hz := (g.point hz).phase (pure_sec q)
  free := g.free b
  regular := Score.sec_normal
  channel := g.channel
  good := g.good b
  anchor := g.anchor
  lined _ _ hz := (g.point hz).lined
  send _ _ _ h := g.project.send g.int _ _ h
  support := g.support
  response := by
    dsimp only
    intro c h y hy o
    exact congrArg (_ • ·) (g.at_root c h
      (fun u => (s.kit.segment r η u.1).eval o y u.2)
      (fun u f => (e c h u f).op hy o))
  tap q c h := by
    dsimp only
    intro y
    rw [Kit.buzz, Kernel.localOp, ite_eq_left q]
    exact g.at_root c h
      (fun u => (s.kit.cell r u).emit
        ((s.kit.cell r u).label (y ((d).pos c))))
      (fun u f => (e c h u f).cell _)

theorem Act.prelude [Axis.RenderTheory] [ClockTheory] (g : s.Act p)
    (b : s.WhistleOK) (e : ∀ j, s.plan.Has j → s.Accord j) : s.Prelude p.A where
  prepared _ h := (g.playing h).prepared b (e _ h)
  tune := g.project.tune
  cost := g.cost_pos.le
  fee := g.fee_pos
  width := g.width_le
  bounded := g.bounded
  entropy := g.entropy
  weather f _ h _ q := (g.playing h).weather_of ((g.playing h).good b) f q

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Skin
