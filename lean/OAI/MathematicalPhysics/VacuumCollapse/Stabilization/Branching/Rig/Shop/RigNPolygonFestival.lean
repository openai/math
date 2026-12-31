module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Shop.RigNPolygonPromises
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Shop

/-!
# Strong polygon construction: submitting the array

This is the final file in the proof of `FestivalAPI`, the challenge form
of Nb. We label the polygon by placement slots, check all geometry
tests (including charge via local counting), and turn the whole family
into a request. This closes the loop: applying optical placement
(the `Play.API`) transfers the geometry to the placed metrics.

-/

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Shop

open Set _root_.Filter Cal Mirror Mirror.Festival SmoothBranching.Rig.Strong SmoothBranching.Bichar SmoothBranching.Ultra SmoothBranching.Code
open SmoothBranching.Hb (Arm Cord Socket)
open scoped Matrix Topology ContDiff Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

open Branching.Cyl SmoothBranching.Cyl

/-! ## Labelling placement sites -/

def digit (t : Tick) := (Key.shim t).addr
def tick := Function.invFun digit

lemma digit_injective : Function.Injective digit :=
  fun _ _ e => Key.shim.inj (Key.addr_injective e)

@[simp] lemma tick_digit (t : Tick) : tick (digit t) = t :=
  Function.leftInverse_invFun digit_injective _

variable [Stock]
section
variable [UIdx]

def slots₀ := s.spots.image digit

def label (t : Tick) : Lift :=
  (digit (s.rep t), -s.period t)

def readout (i : Lift) : Tick := s.shift (-i.2) (tick i.1)

def Has (i : Lift) := i.1 ∈ slots₀

@[simp] lemma read_label (t : Tick) : readout (label t) = t := by
  simp only [label, readout, tick_digit, neg_neg, Score.shift_rep]

lemma label_injective : Function.Injective label :=
  Function.LeftInverse.injective read_label

lemma slots_read {i} (h : i ∈ slots₀) : tick i ∈ s.spots ∧ digit (tick i) = i := by
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
  exact ⟨by simpa only [tick_digit], by rw [tick_digit]⟩

namespace SetUp

variable (g : SetUp)
include g

lemma shift_label (t : Tick) (z) :
    label (s.shift z t) = ((label t).1, (label t).2 - z) := by
  simp only [label, g.score.rep_shift, g.score.period_shift, neg_add, sub_eq_add_neg]

lemma label_rep {t} (h : s.Here t) :
    label t = (digit t, 0) := by
  rw [label, g.score.rep_of_here h, g.score.period_zero.mpr h, neg_zero]

lemma slot_spot {i} (h : i ∈ slots₀) :
    s.Spot (tick i) ∧ s.Here (tick i) :=
  g.score.mem_spots.mp (slots_read h).1

variable {i j : Lift}

lemma has_read (hi : Has i) : s.Spot (readout i) :=
  (s.spot_shift ..).mpr (g.slot_spot hi).1

lemma label_read (hi : Has i) : label (readout i) = i := by
  simp only [readout, g.shift_label, g.label_rep (g.slot_spot hi).2, (slots_read hi).2,
    sub_neg_eq_add, zero_add, Prod.mk.eta]

lemma read_inj (hi : Has i) (hj : Has j) (e : readout i = readout j) : i = j := by
  rw [←g.label_read hi, e, g.label_read hj]

lemma has_label {t} (h : s.Spot t) : Has (label t) :=
  Finset.mem_image_of_mem _ (g.score.rep_mem_spots.mpr h)

end SetUp

/-! ## Family data -/

def kit (x : Param) : Kit where
  period := run
  cap0 := cutAll 0.2019
  cap := roof
  g := basisF.g (pin x)
  slots := slots₀
  v i := crown (tick i) x
  profile _ := long.p s.L
  amp i := Real.sqrt (s.amp β τ x (tick i))
  Y := basisF.Y (pin x)
  quiet i := quiet (tick i)

def array : KitFamily Param where
  K := cube
  d := kit
  slots := slots₀
  quiet i := quiet (tick i)

lemma kit_has (x) (i) : (kit x).has i ↔ Has i := Iff.rfl

lemma kit_big (x) (i) : (kit x).big i ↔ Has i :=
  ⟨And.left, fun h => ⟨h, Finset.notMem_empty _⟩⟩

lemma SetUp.bij (g : SetUp) (x) :
    BijOn label {t | s.Spot t} {i | (kit x).big i} :=
  ⟨fun _ h => (kit_big ..).mpr (g.has_label h), label_injective.injOn,
   fun _ h => ⟨_, g.has_read h.1, g.label_read h.1⟩⟩

lemma kit_quiet (x) (i : Lift) :
    (kit x).quiet i.1 = quiet (readout i) := (quiet_shift ..).symm

section
variable [SiteCore] [Deal] {x : Param} (hx : Pledge x)
include hx

lemma Pledge.vertex {i} (hi : Has i) :
    (kit x).vertex i = crown (readout i) x := by
  rw [readout, hx.chime.crown_echo (hx.setup.slot_spot hi).1.corner.post, neg_neg]
  rfl

lemma Pledge.vertex_label {t} (h : s.Spot t) :
    (kit x).vertex (label t) = crown t x := by
  rw [hx.vertex (hx.setup.has_label h), read_label]

lemma Pledge.tube' {i} (hi : Has i) :
    ((kit x).vertex i).x ∈ domI ∧ rad (sp (toI ((kit x).vertex i).x)) < basisF.w := by
  rw [hx.vertex hi]
  exact hx.tube (hx.setup.has_read hi)

end

/-! ## Tests -/

section
variable [SiteCore] [Deal] {x : Param} (hx : Pledge x)
include hx

namespace Pledge

lemma centers :
    slotSet (kit x) = (layout x).z '' {t | s.Spot t} := by
  apply Subset.antisymm
  · rintro _ ⟨i, hi, rfl⟩
    rw [hx.vertex hi]
    exact ⟨_, hx.has_read hi, (toI_ofI _).symm⟩
  · rintro _ ⟨t, ht, rfl⟩
    refine ⟨label t, hx.has_label ht, ?_⟩
    rw [hx.vertex_label ht]
    exact (toI_ofI _).symm

lemma cones : (kit x).Cones brief.θ.S budget Kit.sectors where
  ready _ hi := hx.ready (hx.slot_spot hi).1 (hx.slot_spot hi).2
  cone := by
    rintro i h a p ⟨hi, w⟩
    rw [hx.vertex hi] at w
    exact hx.cone (hx.has_read hi) w
  unique := by
    rintro i j h a p b q ⟨hi, w⟩ ⟨hj, v⟩
    rw [hx.vertex hi] at w
    rw [hx.vertex hj] at v
    exact hx.unique (hx.has_read hi) (hx.has_read hj) w v

lemma spaced : (kit x).Spaced fog := by
  intro i hi j hj ne
  rw [hx.vertex hi, hx.vertex hj]
  exact hx.space (hx.has_read hi) (hx.has_read hj) (ne ∘ hx.read_inj hi hj)

lemma adjacent {i j} (h : (kit x).Adjacent s.b i j) :
    ∃ n, NearPair (readout i) (readout j) n := by
  obtain ⟨hi, hj, ne, a, ha, p, q, th, hz⟩ := h
  rw [hx.vertex hi] at ha
  rw [hx.vertex hj] at hz
  refine hx.neighbor (hx.has_read hi) (hx.has_read hj) (ne ∘ hx.read_inj hi hj)
    ⟨a, p, _, ha, hz, ?_⟩
  rw [Hit, Flight.pos, tx_zero, sp_tx]
  exact ⟨th, rfl⟩

lemma aimed {i j} (h : (kit x).Adjacent s.b i j) :
    (kit x).Aim budget s.b s.r i j := by
  unfold Kit.Aim
  rw [hx.vertex h.1, hx.vertex h.2.1, kit_quiet]
  exact hx.aim (hx.adjacent h)

lemma degree (i) (l : Finset Lift) (h : ∀ j ∈ l, (kit x).Adjacent s.b i j) :
    l.card ≤ 3 := by
  obtain ⟨u, v, w, all⟩ := hx.neighbors (readout i)
  have hl : l.card ≤ ({u, v, w} : Finset _).card := by
    refine Finset.card_le_card_of_injOn readout (fun j hj => ?_)
      (fun _ ea _ eb => hx.read_inj (h _ ea).2.1 (h _ eb).2.1)
    obtain ⟨n, hn⟩ := hx.adjacent (h j hj)
    simpa using all _ n hn
  exact hl.trans ((Finset.card_insert_le ..).trans
    (Nat.add_le_add_right ((Finset.card_insert_le ..).trans (by simp)) 1))

end Pledge
end

/-! ## Coloring representatives -/

def colors : ℕ :=
  2 * s.rows.sup (fun r => (Key.sync r).addr) + 2

def color (t : Tick) :=
  2 * (Key.sync t.row).addr + if Even t.i then 1 else 0

omit [Stock] [UIdx] in
lemma same_color {t k} (e : color t = color k) :
    t.row = k.row ∧ (Even t.i ↔ Even k.i) := by
  unfold color at e
  constructor
  · apply Key.sync.inj
    apply Key.addr_injective
    split_ifs at e <;> omega
  · split_ifs at e
    · exact iff_of_true (by assumption) (by assumption)
    · omega
    · omega
    · exact iff_of_false (by assumption) (by assumption)

open Classical in
lemma spot_row {t} (h : t ∈ s.spots) : t.row ∈ s.rows :=
  (s.mem_ticks.mp (Finset.mem_filter.mp h).1).1

lemma color_bound {t} (h : t ∈ s.spots) : color t < colors := by
  have : (Key.sync t.row).addr ≤ s.rows.sup (fun r => (Key.sync r).addr) :=
    Finset.le_sup (f := fun r => (Key.sync r).addr) (spot_row h)
  unfold color colors
  split <;> omega

lemma Pledge.groups {x} (hx : Pledge x) (hb : colors ≤ budget) :
    (kit x).Groups budget s.b := by
  refine ⟨colors, hb, fun i => color (tick i), fun _ h => color_bound (slots_read h).1, ?_⟩
  intro i hi j hj ne e le _
  have neq : tick i ≠ tick j := by
    intro eq
    apply ne
    rw [←(slots_read hi).2, eq, (slots_read hj).2]
  exact hx.vault (hx.slot_spot hi).1 (hx.slot_spot hj).1 (same_color e).1 (same_color e).2 neq le

/-! ## Local count -/

/-- Store one row and one absolute tick. -/
def serial (t : Tick) : Row × ℤ :=
  ((s.rep t).row, t.i)

lemma serial_injective : Function.Injective serial := by
  intro t k e
  obtain ⟨h, p⟩ := Prod.mk.inj e
  have g : s.period t = s.period k := congrArg (· / s.N) p
  exact Tick.ext
    (calc t.row = (s.rep t).row.shift (s.period t) :=
            congrArg Tick.row (s.shift_rep t).symm
          _ = (s.rep k).row.shift (s.period k) := by rw [h, g]
          _ = k.row := congrArg Tick.row (s.shift_rep k)) p

omit [Stock] [UIdx] in
lemma box_count (z : ℝ) {d : ℝ} (p : 0 ≤ d) :
    ((Finset.Icc ⌈z⌉ ⌊z + d⌋).card : ℝ) ≤ d + 1 := by
  rw [Int.card_Icc]
  by_cases e : 0 ≤ ⌊z + d⌋ + 1 - ⌈z⌉
  · rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg e]
    push_cast
    linarith only [Int.le_ceil z, Int.floor_le (z + d)]
  · rw [Int.toNat_of_nonpos (le_of_not_ge e), Nat.cast_zero]
    positivity

def localCount : ℝ := s.rows.card * (3 / stride + 1)

lemma Pledge.sparse [SiteCore] [Deal] {x} (hx : Pledge x)
    (hb : localCount ≤ quota / s.b) :
    (kit x).Sparse quota s.b := by
  intro a l h
  let z := (ell (ofI 0) - a - 2) / stride
  let box := Finset.Icc ⌈z⌉ ⌊z + 3 / stride⌋
  have stamp {t} (ht : s.Spot t) (p : ell (planet t x) ∈ Icc a (a + 1)) : t.i ∈ box := by
    have w := abs_le.mp (hx.bar ht)
    rw [tap_stride] at w
    unfold box z
    rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor, ←add_div, div_le_iff₀ hx.stride_pos,
      le_div_iff₀ hx.stride_pos]
    constructor <;> linarith only [w.1, w.2, p.1, p.2]
  have size : l.card ≤ (s.rows ×ˢ box).card := by
    apply Finset.card_le_card_of_injOn (serial ∘ readout)
    · intro i hi
      obtain ⟨p, q⟩ := h i hi
      rw [hx.vertex p] at q
      exact Finset.mem_product.mpr
        ⟨spot_row (hx.rep_mem_spots.mpr (hx.has_read p)), stamp (hx.has_read p) q⟩
    · intro i hi j hj e
      exact hx.read_inj (h i hi).1 (h j hj).1 (serial_injective e)
  apply le_trans (Nat.cast_le (α := ℝ) |>.mpr size)
  apply le_trans _ hb
  rw [Finset.card_product, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left
    (box_count z (div_nonneg (by norm_num) hx.stride_pos.le)) (Nat.cast_nonneg _)

/-! ## Budget -/

structure Price : Prop where
  slot_count : slots₀.card ≤ budget / s.b
  palettes : colors ≤ budget
  degree : 3 ≤ budget
  amps : Real.sqrt (β + τ) ≤ budget
  sparse : localCount ≤ quota / s.b
  local_budget : quota ∈ Icc 1 budget
  charge : (β + τ) * s.L ^ (-0.9 : ℝ) ≤ basisF.ε / quota
  fee : ∀ n : V 3, rad n = 1 → ∀ z, |pd 0 ((long.p s.L).phi n) z| ≤ s.L ^ (-0.9 : ℝ)

end

variable [SiteCore] [Deal]

lemma palette_count : ↑colors ≲ 1 := by
  obtain ⟨c, e⟩ := std_zero_iff.mp tune.plan
  have h : Ev ((colors : ℝ) = ((2 * (Score.mk c 0).rows.sup (fun r => (Key.sync r).addr)
      + 2 : ℕ) : ℝ)) :=
    e.mono fun e => by rw [←e]; rfl
  ugrow [h]

open Classical in
lemma kit_price : Ev Price := by
  boat
  · have e : Ev ((slots₀.card : ℝ) ≤ s.ticks.card) :=
      .of_forall (Nat.cast_le.mpr (Finset.card_image_le.trans (Finset.card_filter_le ..)))
    drum [e, tick_count]
  · drum [palette_count]
  · drum []
  · drum []
  · unfold localCount
    drum [row_count]
  · apply ev_and.mpr
    constructor <;> drum []
  · drum [hire.ε]
  · exact profile_length.mem long.charge

/-! ## Amplitudes and request tests -/

section
variable [UIdx] {x : Param}

lemma amp_limits (h : x ∈ cube) (t) : s.amp β τ x t ∈ Icc 0 (β + τ) := by
  obtain ⟨p,q⟩ := abs_le.mp (s.amp_close β τ_pos.le h t)
  constructor <;> linarith only [p, q, τ_lt]

lemma kit_sq (h : x ∈ cube) i : (kit x).amp i ^ 2 = s.amp β τ x (tick i) :=
  Real.sq_sqrt (amp_limits h _).1

lemma kit_amp_label (h : x ∈ cube) t :
    (kit x).amp (label (s.place t)).1 ^ 2 = s.amp β τ x t := by
  rw [kit_sq h]
  simp only [label, tick_digit, Score.rep, Score.amp_shift, Score.amp_place]

namespace Pledge

variable (hx : Pledge x) (p : Price)
include hx p

lemma charge (h : x ∈ cube) : Placement.Charge budget s.b basisF.ε (kit x) := by
  refine ⟨quota, p.local_budget, hx.sparse p.sparse, fun i _ n hn z => ?_⟩
  apply le_trans _ p.charge
  rw [kit_sq h]
  exact mul_le_mul (amp_limits h _).2 (p.fee n hn z) (abs_nonneg _)
    (add_nonneg (τ_pos.trans τ_lt).le τ_pos.le)

lemma tests : (kit x).StrongTests brief.θ.S budget s.b s.r basisF.ρ where
  toCones := hx.cones
  count := p.slot_count
  cavity _ hi := hx.cabin (hx.slot_spot hi).1
  clock _ hi := hx.clock (hx.slot_spot hi).1
  spaced := hx.spaced
  groups := hx.groups p.palettes
  aim _ _ h := hx.aimed h
  degree i l h := le_trans (by exact_mod_cast hx.degree i l h) p.degree

lemma strong (h : x ∈ cube) : Placement.Strong brief.θ.S budget s.b s.r
    basisF.ρ basisF.ε (long.p s.L) (kit x) := by
  refine ⟨hx.tests p, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, ?_, hx.charge p h⟩
  intro i _
  change |Real.sqrt (s.amp β τ x (tick i))| ≤ budget
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (Real.sqrt_le_sqrt (amp_limits h _).2).trans p.amps

end Pledge
end

/-! ## The family -/

variable [ChangeAPI]

lemma crown_family : Ev (∀ i ∈ slots₀, ContinuousOn (crown (tick i)) cube) := by
  ship (i h x hx)
  exact SetDial.crown_cont hx ((ready.and h).mono fun k => (k.1.slot_spot k.2).1.corner)

lemma steady : Ev (array.Steady basisF.I) := by
  filter_upwards [dial_set, crown_family] with _ k v
  have t : MapsTo pin cube basisF.basis.K := fun x hx => (k x hx).mem
  have g := hire.basis.g.pull pin_cont.continuousOn t
  exact {
    compact := cube_compact
    slots := fun _ _ => rfl
    tiny := fun _ _ => rfl
    beam := fun _ _ => rfl
    quiet := fun _ _ => rfl
    g := g
    f := g
    Y := hire.basis.Y.pull pin_cont.continuousOn t
    mask := fun _ _ _ _ => tendsCAt_const (tendsto_const_nhds (x := (0 : ℝ)))
    v := v
    amp := fun i _ => (s.continuous_amp β τ (tick i)).sqrt.continuousOn
    red := continuousOn_const
    flash1 := continuousOn_const
    flash2 := continuousOn_const
    ramp := continuousOn_const }

variable [Lor.PathTheory] [Lor.PushAPI]

lemma submit : Ev (order array) := by
  filter_upwards [steady, pledge, kit_price] with _ v g p
  exact {
    cube := rfl
    request := {
      steady := v
      inside := fun _ _ => ⟨rfl, rfl, rfl⟩
      basis := fun x h => ⟨pin x, (g x h).key.mem, rfl, rfl⟩
      strong := fun x h => (g x h).strong p h }
    bg := fun _ _ => rfl
    tube := fun x h _ hi => (g x h).tube' hi }

lemma stage_ready {x : Hy Param} (hx : SetDial x) :
    Ev (Rig.Play.Ready (layout x) (wick x) s (kit x) label (long.p s.L)
      (s.amp β τ x) (Festival.delay s x)) := by
  filter_upwards [hx.layout_valid, hx.wick_valid, hx.layout_positions, hx.wick_fits,
    pledge, hx.mem] with _ a b c d u e
  have j := u x e
  refine {
    drum := a
    wick := b
    positions := c
    delay := d
    shim_echo := ?_
    cap := roof_pos.le
    period := j.tour
    labels := j.bij x
    vertex := fun h => j.vertex_label h
    shift := fun _ z => j.shift_label _ z
    representative := fun _ h => by rw [j.label_rep h]
    profile := fun _ => rfl
    amp := fun _ => kit_amp_label e _ }
  intro t _ z
  rw [Festival.delay, j.rep_shift]; rfl

theorem constructed : Fair layout wick slots array label where
  order_ok := submit
  basis _ := rfl
  centers := pledge.mono fun h x hx => (h x hx).centers
  drum := layout_family
  wick := wick_family
  ready := by ship (x hx); exact stage_ready hx
  style hx := hx.layout_style
  booth hx := hx.booth

omit [Stock] [Deal] in
/-- Strong placement scaffolds as in Nb. -/
theorem festival [Rig.Play.API] : FestivalAPI :=
  arrange (fun {_} {_} => constructed.put_on)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Rig.Shop.festival

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Shop
