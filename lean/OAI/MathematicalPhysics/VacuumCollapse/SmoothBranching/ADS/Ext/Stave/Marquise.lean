module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BAxisShade
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ.BRawRegularDif
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Aperture signals and picking through a wing

Proof of `Stave.ShadeTheory`. See ADS bchirp (WKB) and breact (tiles
and strips). Here we combine the stave geometry and aperture conventions:

* the region sampled by switch integration along a ruling retains the
  needed guards;
* picking and summing on the gated part work with unique wing and
  compatible placements, even without choosing coordinates globally
  (points in the pad can have multiple lifts);
* regularity, and motion of placements on the face under small changes,
  also with a spectator.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Stave.Marquise

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open Wing SlotAperture DSL ZoomCalc

section
open scoped RealArith

variable [Zoom]
variable {r : Gear} {g : K4 → M4} {s : Stave K} {f : Wing K}
  {clk : K} {e e' : Bool} {z z' : K} {l : Launch K} {a a' : Coord K}

-- For families.

variable {ρ : Type} {G : (ρ → K) → K4 → M4} {S : (ρ → K) → Stave K}

theorem lit_of_canvas (hf : f.Rich r g) (h : 0 < f.canvas a) : f.Lit a := by
  unfold Lit
  rw [hf.aperture.light h]
  exact bright_one

/-! ## Ruling channel -/

theorem bent (hf : f.Rich r g) (l) : f.Bent l where
  inverse := hf.warp.aff_slope l
  mono i j h := by
    apply (hf.warp.strictMono_slope l).le_iff_le.mp
    simpa only [hf.warp.slope_aff] using h
  aff := ⟨_, hf.smooth.warp_aff.fix_fst l⟩

/-- Active canvas lies inside the slope extrema we use as integration endpoints. -/
theorem extremes (hf : f.Rich r g) {t} (h : 0 < f.canvas (l, t)) :
    f.low l ≤ t ∧ t ≤ f.high l := by
  have hm := hf.warp.strictMono_slope l
  have hy := hf.aperture.slope (lit_of_canvas hf h)
  constructor
  · apply hm.le_iff_le.mp
    rw [low, hf.warp.slope_aff]
    exact le_trans (by norm_num) hy.1
  · apply hm.le_iff_le.mp
    rw [high, hf.warp.slope_aff]
    exact hy.2.trans (by norm_num)

section

variable [ArcTheory]

theorem tick_eq (hf : f.Rich r g) (l t) :
    f.tick l t = difZ f.hinge (l, t) (0, 1) := by
  have d := ((HasDifZ.const (x := t) (v := 1) l).pair .id).comp (hf.smooth.hinge.holAt _)
  exact d.difZ

variable [TransferTheory] [FilterTheory]

theorem tick (hf : f.Rich r g) : UniformZ r.b (Function.uncurry f.tick) := by
  change UniformZ r.b (fun x : Coord K => f.tick x.1 x.2)
  simp only [tick_eq hf]
  exact hf.smooth.hinge.difZ_dir (0, 1)

theorem channel (hf : f.Rich r g) (hl : 0 < f.shine l) : f.Channel l := by
  have mono := hf.aperture.mono hl
  obtain ⟨t, v, ht, hv, ht', hv'⟩ := hf.aperture.switch hl
  have htlo := (extremes hf (l := l) (t := t) (ht.symm ▸ one_pos)).1
  have hvhi := (extremes hf (l := l) (t := v) (hv.symm ▸ one_pos)).2
  have hL : UniformZ r.b (f.latch l) := hf.smooth.hinge.fix_fst l
  exact {
    low := ((mono htlo).trans_eq ht').antisymm (hf.aperture.hinge _).1
    high := (hf.aperture.hinge _).2.antisymm (hv'.symm.trans_le (mono hvhi))
    latch := fun _ => hf.aperture.hinge _
    mono := mono
    lifts := hL.lifts
    tick := (hL.difZ_dir 1).lifts
    hasDif := fun t => (hL.holAt t).hasDifZ 1
  }

theorem tick_joint [Finite ρ] (h : Quality r G S) (e) :
    UniformZ r.b (fun x : (ρ → K) × Coord K => ((S x.1).wing e).tick x.2.1 x.2.2) := by
  have hh := (h.wing e).hinge
  refine (congrArg (UniformZ r.b) ?_).mpr (hh.difZ_dir (0, 0, 1))
  funext x
  have d := ((HasDifZ.const (x := x.2.2) (v := 1) x.1).pair
    ((HasDifZ.const x.2.1).pair .id)).comp (hh.holAt _)
  exact d.difZ

end

/-! ## Passing along a ruling -/

/-- The canvas cannot decrease moving toward the switch:
we are between our start and a full-value point. -/
theorem canvas_pass (hf : f.Rich r g) (hl : 0 < f.shine l) {s t}
    (h : f.Pass l s t) : f.canvas (l, s) ≤ f.canvas (l, t) := by
  obtain ⟨u, v, hu, hv, hu', hv'⟩ := hf.aperture.switch hl
  have hb := (hf.aperture.canvas (l, s)).2
  have ht := hf.aperture.hinge (l, t)
  have hm := hf.aperture.mono hl
  rcases h with rfl | ⟨hts, hn⟩ | ⟨hst, hn⟩
  · exact le_rfl
  · have hut : u < t := lt_of_not_ge fun he =>
      hn (((hm he).trans_eq hu').antisymm ht.1)
    refine le_trans ?_ (hf.aperture.between l hut.le hts.le)
    exact le_min (hb.trans_eq hu.symm) le_rfl
  · have htv : t < v := lt_of_not_ge fun he =>
      hn (ht.2.antisymm (hv'.symm.trans_le (hm he)))
    refine le_trans ?_ (hf.aperture.between l hst.le htv.le)
    exact le_min le_rfl (hb.trans_eq hv.symm)

theorem face_pass (hs : s.Rich r g) (ha : s.Face e z a)
    {t} (ht : (s.wing e).Pass a.1 a.2 t) : s.Face e z (a.1, t) :=
  ⟨ha.toOpen, ha.canvas.trans_le (canvas_pass (hs.pen e) ha.toOpen.shine_pos ht)⟩

theorem mate_pass (hf : f.Rich r g) (h : f.Mate a a') (hl : 0 < f.shine a.1)
    (hc : 0 < f.canvas a) {t} (ht : f.Pass a.1 a.2 t) :
    f.Pass a'.1 a'.2 t ∧ f.Mate (a.1, t) (a'.1, t) := by
  have hm := hf.twins h
  have h' := hm.along (lit_of_canvas hf (hc.trans_le (canvas_pass hf hl ht)))
  refine ⟨?_, h'⟩
  rw [Pass, latch, ← (hf.twins h').hinge, ← hm.snd]
  exact ht

theorem gated_pass (hs : s.Rich r g) (ha : s.Gated clk e z a)
    {t} (ht : (s.wing e).Pass a.1 a.2 t) : s.Gated clk e z (a.1, t) := by
  have hm : (s.wing e).lining a ≤ (s.wing e).lining (a.1, t) :=
    K.smoothTransition.monotone (div_le_div_of_nonneg_right
      (sub_le_sub_right (canvas_pass (hs.pen e) ha.shine_pos ht) _) (by norm_num))
  have hp := (lining_mem (s.wing e) a).1.lt_of_ne' ha.lining_ne
  exact ⟨mul_ne_zero ha.shutter_ne (hp.trans_le hm).ne', ha.leaf⟩

/-! ## Port dial

`Stave.offset` depends only on gear. On this fractional dial use
two fixed caps for shutter and glow sections.
-/

def dial (r : Gear) (z : K) : K :=
  if r.tiled then cfrac (z - r.port / 2) / r.port else 0

theorem dial_eq (hs : s.Legal r g) : s.offset = dial r := by
  funext z; rw [offset, hs.port, hs.tiled]; rfl

theorem dial_alert (hr : r.Valid) {y : K} (h : |y / r.port| ≤ 1) :
    Bright (1/2 - |y|) := by
  rw [abs_div, abs_of_pos hr.port_pos, div_le_one hr.port_pos] at h
  exact .milli (by linarith only [h.trans hr.port_le])

theorem belt (hs : s.Rich r g) (h : s.shutter e z l ≠ 0) : z ∈ r.belt := by
  have h' := offset_of_shutter h
  rw [dial_eq hs.toLegal, dial] at h'
  unfold Gear.belt Gear.band
  split
  · rename_i ht
    rw [ite_eq_left ht] at h'
    have hl := (lt_div_iff₀ hs.valid.port_pos).mp (abs_lt.mp h').1
    have hu := (div_lt_iff₀ hs.valid.port_pos).mp (abs_lt.mp h').2
    refine ⟨_, int_sub_cfrac (z - r.port / 2), ?_, ?_⟩
    · linarith only [hl, hs.valid.port_pos]
    · linarith only [hu, hs.valid.port_pos]
  · trivial

theorem belt_mem (hr : r.Valid) (hz : z ∈ r.belt) :
    z ∈ r.positive ∧ z ∈ r.window ∧ z ∈ r.band (-1) 1 := by
  unfold Gear.belt Gear.band at hz
  unfold Gear.positive Gear.window Gear.band
  split
  · rename_i ht
    rw [ite_eq_left ht] at hz
    obtain ⟨k, hk, hl, hu⟩ := hz
    have mul := fun {a b : K} h => mul_le_mul_of_nonneg_right (show a ≤ b from h) hr.port_pos.le
    refine ⟨⟨k, hk, ?_, ?_⟩, ⟨k, hk, (mul ?_).trans hl, hu.trans (mul ?_)⟩,
      ⟨k, hk, (mul ?_).trans hl, hu.trans (mul ?_)⟩⟩
    · exact lt_of_lt_of_le (mul_pos (by norm_num) hr.port_pos) hl
    · exact hu.trans (mul_le_of_le_one_left hr.port_pos.le (by norm_num))
    all_goals norm_num
  · exact ⟨trivial, trivial, trivial⟩

theorem dial_move (hr : r.Valid) (h : ShadeLE |dial r z| 0.2)
    (hz : High r.offset (z' - z)) : ShadeLE |dial r z'| 0.2 := by
  apply h.of_high_abs
  unfold dial at h ⊢
  split
  · rename_i ht
    rw [ite_eq_left ht] at h
    have hc := dial_alert hr (h.lt (z := 1) (.milli (by norm_num))).le
    rw [← sub_div, cfrac_close hc, add_sub_cancel_left, sub_sub_sub_cancel_right]
    · exact (hz.div hr.port_low).mono (by rw [sub_self])
    · rw [sub_sub_sub_cancel_right]; exact hz.mono hr.offset_nonneg
  · rw [sub_self]; exact High.zero

theorem dial_uniform [ElemTheory] (hr : r.Valid) {a b : K}
    (hab : Bright (b - a)) (hb : b ≤ 1) :
    UniformZ r.offset (fun z => cap a b (dial r z)) := by
  unfold dial
  by_cases ht : r.tiled = true
  · simp only [ite_eq_left ht]
    have he : UniformZ r.offset (fun y => cap a b (y / r.port)) := by
      refine (uniform_cap hab.low).comp ?_ ?_
      · simp only [div_eq_mul_inv]
        exact UniformZ.id.mul' (.const _)
      · intro x y hy
        rw [mem_disc, ← sub_div]
        exact ((mem_disc.mp hy).div hr.port_low).mono (by rw [sub_self])
    have h := uniform_comp_cfrac hr.offset_nonneg he fun y hy =>
      dial_alert hr ((lt_of_cap hy (sub_pos.mp hab.pos)).le.trans hb)
    simp only [sub_eq_add_neg]
    exact h.translate _
  · simp only [ite_eq_right ht]
    exact .const _

/-! ## Signal regularity and guard motion -/

section

/-- A base signal (does not depend on strip offset). -/
def Steady {X R : Type} [Sub X] [Arcs X] [Prices X] [Reps X R]
    (r : Gear) (u : X → K) : Prop :=
  UniformZ r.b u ∧ ∀ x, u x ∈ Set.Icc 0 1

variable {X R : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X] [Reps X R]

namespace Steady

variable [ArcTheory] {u : X → K}

theorem move (hu : Steady r u) {x y} (h : High r.b (y - x)) : High 0 (u y - u x) :=
  hu.1.mapsTo_disc (fun x => price_of_mem (hu.2 x)) x h

variable [ElemTheory]

theorem pass (hu : Steady r u) {a b : K} (hab : Bright (b - a)) :
    UniformZ r.b (fun x => ramp a b (u x)) :=
  (uniform_ramp hab.low).comp_price hu.1 (fun x => price_of_mem (hu.2 x))

theorem pass_dial (hu : Steady r u) (hr : r.Valid) {a b c d : K}
    (hab : Bright (b - a)) (hcd : Bright (d - c)) (hd : d ≤ 1) :
    Strip r (fun x => ramp a b (u x.2) * cap c d (dial r x.1)) := by
  have h₁ := hu.pass hab
  have h₂ := dial_uniform hr hcd hd
  constructor
  · exact h₁.pre_snd.lifts.mul h₂.pre_fst.lifts
  · exact fun z x => ((h₁.hol x).comp Hol.id.snd (fun _ h => h.2)).mul
      ((h₂.hol z).comp Hol.id.fst (fun _ h => h.1))

theorem outer (hu : Steady r u) (hr : r.Valid) :
    Strip r (fun x => ramp 0.6 0.7 (u x.2) * cap 0.25 0.30 (dial r x.1)) :=
  hu.pass_dial hr (.milli (by norm_num)) (.milli (by norm_num)) (by norm_num)

theorem inner (hu : Steady r u) (hr : r.Valid) :
    Strip r (fun x => ramp 0.8 0.9 (u x.2) * cap 0.10 0.15 (dial r x.1)) :=
  hu.pass_dial hr (.milli (by norm_num)) (.milli (by norm_num)) (by norm_num)

end Steady

end

/-- Combination rule to dress a strip signal with an extra base factor. -/
theorem dress {X R Y T : Type} [Sub X] [Prices X] [Arcs X] [Reps X R]
    [Sub Y] [Prices Y] [Arcs Y] [Reps Y T]
    {u : K × X → K} {v : Y → K} (hu : Strip r u) (hv : UniformZ r.b v)
    (p : Y → X) (hp : UniformZ r.b p)
    (hd : ∀ {x y}, High r.b (y - x) → High r.b (p y - p x)) :
    Strip r (fun z => u (z.1, p z.2) * v z.2) where
  lifts := (hu.lifts.comp (LiftsOn.id.fst.pair hp.pre_snd.lifts) (fun _ _ => trivial)).mul
    hv.pre_snd.lifts
  hol z x := by
    let D := disc r.offset z ×ˢ disc r.b x
    have h₂ : Set.MapsTo Prod.snd D (disc r.b x) := fun _ h => h.2
    have ha := (hp.hol x).comp Hol.id.snd h₂
    exact ((hu.hol z _).comp (Hol.id.fst.pair ha) (fun _ h => ⟨h.1, hd h.2⟩)).mul
      ((hv.hol x).comp Hol.id.snd h₂)

theorem steady_shine (hf : f.Rich r g) : Steady r f.shine :=
  ⟨hf.smooth.shine, hf.aperture.shine⟩

theorem steady_canvas (hf : f.Rich r g) : Steady r f.canvas :=
  ⟨hf.smooth.canvas, hf.aperture.canvas⟩

section

variable [ArcTheory]

theorem open_move (hs : s.Rich r g) (h : s.Open e z l) {l'}
    (hz : High r.offset (z' - z)) (hl : High r.b (l' - l)) : s.Open e z' l' := by
  refine ⟨h.shine.of_high_right ((steady_shine (hs.pen e)).move hl), ?_⟩
  have ho := h.offset
  rw [dial_eq hs.toLegal] at ho ⊢
  exact dial_move hs.valid ho hz

theorem face_move (hs : s.Rich r g) (h : s.Face e z a)
    (hz : High r.offset (z' - z)) (ha : High r.b (a' - a)) : s.Face e z' a' :=
  ⟨open_move hs h.toOpen hz ha.fst, h.canvas.of_high_right ((steady_canvas (hs.pen e)).move ha)⟩

variable [ElemTheory]

theorem fringe_reg (hf : f.Rich r g) : UniformZ r.b f.fringe :=
  (steady_canvas hf).pass (.milli (by norm_num))

theorem lining_reg (hf : f.Rich r g) : UniformZ r.b f.lining :=
  (steady_canvas hf).pass (.milli (by norm_num))

theorem shutter_reg (hs : s.Rich r g) (e) : Strip r (Function.uncurry (s.shutter e)) := by
  unfold shutter
  rw [dial_eq hs.toLegal]
  exact (steady_shine (hs.pen e)).outer hs.valid

theorem glow_reg (hs : s.Rich r g) (e) : Strip r (Function.uncurry (s.glow e)) := by
  unfold glow
  rw [dial_eq hs.toLegal]
  exact (steady_shine (hs.pen e)).inner hs.valid

theorem taper_reg (hs : s.Rich r g) (e) : Strip r (Function.uncurry (s.taper e)) :=
  dress (shutter_reg hs e) (fringe_reg (hs.pen e)) Prod.fst (.fst .id) (fun h => h.fst)

theorem gate_reg (hs : s.Rich r g) (e) : Strip r (Function.uncurry (s.gate e)) :=
  dress (shutter_reg hs e) (lining_reg (hs.pen e)) Prod.fst (.fst .id) (fun h => h.fst)

end

section

variable (hs : Quality r G S) {v v' : ρ → K}
include hs

theorem family_shine (e) :
    Steady r (fun x : (ρ → K) × Launch K => ((S x.1).wing e).shine x.2) :=
  ⟨(hs.wing e).shine, fun _ => ((hs.legal _).wing e).aperture.shine _⟩

theorem family_canvas (e) :
    Steady r (fun x : (ρ → K) × Coord K => ((S x.1).wing e).canvas x.2) :=
  ⟨(hs.wing e).canvas, fun _ => ((hs.legal _).wing e).aperture.canvas _⟩

variable [Finite ρ] [ArcTheory]

theorem open_joint (h : (S v).Open e z l) {l'}
    (hv : High r.b (v' - v)) (hz : High r.offset (z' - z)) (hl : High r.b (l' - l)) :
    (S v').Open e z' l' := by
  refine ⟨h.shine.of_high_right ?_, ?_⟩
  · exact (family_shine hs e).move (x := (v, l)) (y := (v', l')) (hv.pair hl)
  · have ho := h.offset
    rw [dial_eq (hs.legal v)] at ho
    rw [dial_eq (hs.legal v')]
    exact dial_move (hs.legal v).valid ho hz

theorem face_joint (h : (S v).Face e z a)
    (hv : High r.b (v' - v)) (hz : High r.offset (z' - z)) (ha : High r.b (a' - a)) :
    (S v').Face e z' a' :=
  ⟨open_joint hs h.toOpen hv hz ha.fst, h.canvas.of_high_right
    ((family_canvas hs e).move (x := (v, a)) (y := (v', a')) (hv.pair ha))⟩

variable [ElemTheory]

theorem fringe_joint (e) :
    UniformZ r.b (fun x : (ρ → K) × Coord K => ((S x.1).wing e).fringe x.2) :=
  (family_canvas hs e).pass (.milli (by norm_num))

theorem lining_joint (e) :
    UniformZ r.b (fun x : (ρ → K) × Coord K => ((S x.1).wing e).lining x.2) :=
  (family_canvas hs e).pass (.milli (by norm_num))

theorem shutter_joint (e) :
    Strip r (fun x : K × (ρ → K) × Launch K => (S x.2.1).shutter e x.1 x.2.2) := by
  simp only [shutter, fun v => dial_eq (hs.legal v)]
  exact (family_shine hs e).outer (hs.legal 0).valid

theorem glow_joint (e) :
    Strip r (fun x : K × (ρ → K) × Launch K => (S x.2.1).glow e x.1 x.2.2) := by
  simp only [glow, fun v => dial_eq (hs.legal v)]
  exact (family_shine hs e).inner (hs.legal 0).valid

theorem taper_joint (e) :
    Strip r (fun x : K × (ρ → K) × Coord K => (S x.2.1).taper e x.1 x.2.2) :=
  dress (shutter_joint hs e) (fringe_joint hs e) (fun y => (y.1, y.2.1))
    (.pair (.fst .id) (.fst (.snd .id))) (fun h => h.fst.pair h.snd.fst)

theorem gate_joint (e) :
    Strip r (fun x : K × (ρ → K) × Coord K => (S x.2.1).gate e x.1 x.2.2) :=
  dress (shutter_joint hs e) (lining_joint hs e) (fun y => (y.1, y.2.1))
    (.pair (.fst .id) (.fst (.snd .id))) (fun h => h.fst.pair h.snd.fst)

end

/-! ## Deck and placement -/

theorem i_symm {x y : K} (h : IntK (x - y)) : IntK (y - x) := by
  rw [← neg_sub]; exact h.neg

theorem i_trans {x y z : K} (h : IntK (x - y)) (g : IntK (y - z)) : IntK (x - z) :=
  sub_add_sub_cancel x y z ▸ h.add g

theorem leaf_iff : s.Leaf clk e z l ↔ IntK (z - (s.wing e).leaf e clk l) := by
  unfold Leaf leaf
  cases e
  · rw [sign, one_mul, one_mul, sub_sub_eq_add_sub, add_comm clk]
    exact ⟨i_symm, i_symm⟩
  · rw [sign]
    apply iff_of_eq; apply congrArg IntK; ring

theorem placed_leaf {x : K4} (h : (s.wing e).Places e clk x z a) :
    s.Leaf clk e z a.1 := by
  rw [leaf_iff, h.leaf, sub_self]; exact IntK.zero

section

variable (hs : s.Rich r g)
include hs

theorem leaf_places (hl : s.Leaf clk e z a.1) (ha : (s.wing e).Lit a) :
    (s.wing e).Places e clk ((s.wing e).hit z a) ((s.wing e).leaf e clk a.1) a :=
  have hm : (s.wing e).Mate a a := ⟨ha, ha, ha.pos, ha.pos, rfl⟩
  ⟨ha, rfl, (((hs.pen e).twins hm).hit (leaf_iff.mp hl)).symm⟩

theorem leaf_mate (hl : s.Leaf clk e z a.1) (ha : (s.wing e).Lit a)
    (hl' : s.Leaf clk e z' a'.1) (ha' : (s.wing e).Lit a')
    (he : (s.wing e).hit z a = (s.wing e).hit z' a') :
    (s.wing e).Mate a a' ∧ IntK (z - z') := by
  have hp := leaf_places hs hl ha
  rw [he] at hp
  obtain ⟨hm, hi⟩ := (hs.pen e).mate hp (leaf_places hs hl' ha')
  exact ⟨hm, i_trans (i_trans (leaf_iff.mp hl) hi) (i_symm (leaf_iff.mp hl'))⟩

theorem mate_leaf (hl : s.Leaf clk e z a.1) (hm : (s.wing e).Mate a a')
    (hi : IntK (z - z')) : s.Leaf clk e z' a'.1 :=
  leaf_iff.mpr (i_trans (i_symm hi)
    (i_trans (leaf_iff.mp hl) (((hs.pen e).twins hm).leaf e clk)))

theorem mate_gated (ha : s.Gated clk e z a) (hm : (s.wing e).Mate a a')
    (hi : IntK (z - z')) : s.Gated clk e z' a' := by
  refine ⟨?_, mate_leaf hs ha.leaf hm hi⟩
  have ht := (hs.pen e).twins hm
  rw [gate, shutter, lining, ← s.offset_int hi, ← ht.shine, ← ht.canvas]
  exact ha.gate_ne

theorem mate_through (ha : s.Through clk e z a) (hm : (s.wing e).Mate a a')
    (hi : IntK (z - z')) : s.Through clk e z' a' :=
  have ht := (hs.pen e).twins hm
  ⟨⟨⟨ht.shine ▸ ha.face.shine, s.offset_int hi ▸ ha.face.offset⟩,
    ht.canvas ▸ ha.face.canvas⟩, mate_leaf hs ha.leaf hm hi⟩

theorem gated_lit (ha : s.Gated clk e z a) : (s.wing e).Lit a :=
  lit_of_canvas (hs.pen e) ha.canvas_pos

theorem leaf_positive (ha : s.Gated clk e z a) :
    (s.wing e).leaf e clk a.1 ∈ r.positive :=
  have hb := gated_lit hs ha
  have hm : (s.wing e).Mate a a := ⟨hb, hb, hb.pos, hb.pos, rfl⟩
  have hg := mate_gated hs ha hm (leaf_iff.mp ha.leaf)
  (belt_mem hs.valid (belt hs hg.shutter_ne)).1

theorem same_wing (hp : Split r s) (ha : s.Gated clk e z a) (ha' : s.Gated clk e' z' a')
    (he : (s.wing e).hit z a = (s.wing e').hit z' a') : e = e' := by
  have ht := leaf_places hs ha.leaf (gated_lit hs ha)
  rw [he] at ht
  exact hs.separate hp ht (leaf_places hs ha'.leaf (gated_lit hs ha'))
    (leaf_positive hs ha) (leaf_positive hs ha')

end

/-! ## Picking and reading -/

theorem pad_flare {x : K} (h : flare 2 x ≠ 0) : Bright x := by
  apply Bright.milli
  by_contra! hx
  exact h (by
    rw [flare, K.smoothTransition.zero_of_nonpos (by norm_num; linarith only [hx])]
    simp)

theorem flare_one {x : K} (h : High 0 (x - 1)) : flare 2 x = 1 := by
  have he := (Bright.milli (x := 1/2) (by norm_num)).gt_high h.sub_symm
  rw [flare, K.smoothTransition.one_of_one_le (by norm_num; linarith only [he])]
  simp

theorem gated_pick (hs : s.Rich r g) (ha : s.Gated clk e z a) :
    (s.wing e).Lit a ∧
    let f := s.wing e
    let x := f.hit z a
    flare 2 (f.chart.pad x) = 1 ∧
    ∀ j, f.chart.share j x ≠ 0 →
      let b := f.pick e clk j x
      f.Places e clk x b.1 b.2 ∧ f.Mate a b.2 ∧ IntK (z - b.1) := by
  have hl := gated_lit hs ha
  have hf := hs.pen e
  refine ⟨hl, flare_one (hf.canvas_pad ha.canvas_pos z), fun j hj => ?_⟩
  have hp := hf.pick (hf.bright_pad hl z) ((hf.chart.share _ _).1.lt_of_ne' hj) e clk
  exact ⟨hp, leaf_mate hs ha.leaf hl (placed_leaf hp) hp.lit hp.hit.symm⟩

section

variable {B : Type} [AddCommMonoid B] [Module KC B] {x : K4}

/-- If constant on the lifts, the contribution of this wing is just the
marked value. No uniqueness needed. -/
theorem branch_sum (hf : f.Rich r g) {u : K → Coord K → B} (v : B)
    (hu : ∀ z a, f.Places e clk x z a → u z a = v) :
    flare 2 (f.chart.pad x) •
      (∑ j, (f.chart.share j x : KC) • u (f.pick e clk j x).1 (f.pick e clk j x).2)
    = flare 2 (f.chart.pad x) • v := by
  by_cases h : flare 2 (f.chart.pad x) = 0
  · rw [h, zero_smul, zero_smul]
  apply congrArg (_ • ·)
  have hp := pad_flare h
  calc
    _ = ∑ j, (f.chart.share j x : KC) • v := by
      apply Finset.sum_congr rfl
      intro j _
      rcases (hf.chart.share j x).1.eq_or_lt with hj|hj
      · rw [← hj, KC.ofK_zero, zero_smul, zero_smul]
      · rw [hu _ _ (hf.pick hp hj e clk)]
    _ = v := by
      rw [← Finset.sum_smul, ← KC.ofK_sum, hf.chart.sum_share hp.pos, KC.ofK_one, one_smul]

variable {u : Bool → K → Coord K → B}

theorem sound_zero (hs : s.Rich r g)
    (hu : ∀ e z a, s.Leaf clk e z a.1 → (s.wing e).Lit a →
      (s.wing e).hit z a = x → u e z a = 0) : s.sound clk u x = 0 :=
  Finset.sum_eq_zero fun e _ =>
    (branch_sum (hs.pen e) 0 (fun z a hp =>
      hu e z a (placed_leaf hp) hp.lit hp.hit)).trans (smul_zero _)

theorem sound_at_gate (hs : s.Rich r g) (hp : Split r s)
    (hu : ∀ e z a, s.gate e z a = 0 → u e z a = 0)
    (ha : s.Gated clk e z a)
    {v} (hv : ∀ z' a', (s.wing e).Mate a a' → IntK (z - z') → u e z' a' = v) :
    s.sound clk u ((s.wing e).hit z a) = v := by
  unfold sound
  rw [Finset.sum_eq_single_of_mem e (Finset.mem_univ _)]
  · obtain ⟨hl, hm, -⟩ := gated_pick hs ha
    refine (branch_sum (hs.pen e) v ?_).trans (by rw [hm, one_smul])
    intro z' a' ht
    obtain ⟨hm, hi⟩ := leaf_mate hs ha.leaf hl (placed_leaf ht) ht.lit ht.hit.symm
    exact hv z' a' hm hi
  · intro e' _ he
    refine (branch_sum (hs.pen e') 0 ?_).trans (smul_zero _)
    intro z' a' ht
    apply hu
    by_contra hne
    have hg : s.Gated clk e' z' a' := ⟨hne, placed_leaf ht⟩
    exact he (same_wing hs hp hg ha ht.hit)

end

/-! ## Hitching a point on the face to nearby spacetime and clock data

First stay in one snapshot. Pick through a good branch and use the
deck properties to get a point *nearby*, regardless of whether the
branch was picking the given lift.
-/

local macro "fee " hr:term:max "[" args:term,* "]" : tactic => do
  let premises := #[← `(($hr).lt_pitch), ← `(($hr).offset_nonneg),
    ← `(($hr).offset_le)] ++ args.getElems
  `(tactic| rarith [$premises,*])

theorem bright_share (hf : f.Rich r g) {x} (hx : Bright (f.chart.pad x)) :
    ∃ j, Bright (f.chart.share j x) := by
  have h : ∑ _j : Branch, (1 / 1000 : K) ≤ ∑ j, f.chart.share j x := by
    rw [hf.chart.sum_share hx.pos]
    norm_num [Branch]
  obtain ⟨j, -, hj⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty h
  exact ⟨j, Bright.milli hj⟩

variable [ArcTheory]

theorem pick_near (hf : f.Rich r g) {x j} (hx : Bright (f.chart.pad x))
    (hj : Bright (f.chart.share j x)) {y} (hy : High r.b (y - x)) (e clk) :
    f.Places e clk y (f.pick e clk j y).1 (f.pick e clk j y).2 :=
  have hp : Steady r f.chart.pad := ⟨hf.smooth.chart_pad, hf.chart.pad⟩
  have hs : Steady r (f.chart.share j) := ⟨hf.smooth.chart_share j, hf.chart.share j⟩
  hf.pick (hx.congr (hp.move hy)) (hj.congr (hs.move hy)).pos e clk

theorem hitch (hs : s.Rich r g) (ha : s.Through clk e z a)
    {clk' x' p} (hp : 0 ≤ p) (hc : High (p + 10 * r.b) (clk' - clk))
    (hx : High (p + r.pitch + 10 * r.b) (x' - (s.wing e).hit z a)) :
    ∃ z' a', s.Through clk' e z' a' ∧ (s.wing e).hit z' a' = x' ∧
      High (p + r.b) (z' - z) ∧ High (p + r.pitch) (a' - a) := by
  have hr := hs.valid
  let f := s.wing e
  let x := f.hit z a
  have hf := hs.pen e
  have hl := hs.face_lit ha.face
  have hb := hf.bright_pad hl z
  obtain ⟨j, hj⟩ := bright_share hf hb
  -- Pick at both points.
  let b := f.pick e clk j x
  let b' := f.pick e clk' j x'
  have h0 : f.Places e clk x b.1 b.2 := hf.pick hb hj.pos e clk
  have h1 : f.Places e clk' x' b'.1 b'.2 :=
    pick_near hf hb hj (hx.mono (by fee hr [hp])) e clk'
  obtain ⟨hz, hd⟩ := (hf.pickup hb hj e clk).lip hp
    (hc.mono (by rarith)) (hx.mono (by rarith))
  -- Move by the same increments.
  let z' := z + (b'.1 - b.1)
  let a' := a + (b'.2 - b.2)
  have hz' : High (p + r.b) (z' - z) := by
    rw [add_comm p, show z' - z = _ from add_sub_cancel_left z _]; exact hz
  have hd' : High (p + r.pitch) (a' - a) := by
    rw [add_comm p, show a' - a = _ from add_sub_cancel_left a _]; exact hd
  obtain ⟨hm, hi⟩ := leaf_mate hs (placed_leaf h0) h0.lit ha.leaf hl h0.hit
  have hi' : IntK (b'.1 - z') := by
    rw [show b'.1 - z' = b.1 - z by unfold z'; abel]
    exact hi
  have hm' : f.Mate b'.2 a' := by
    have hb' : High r.b (b'.2 - b.2) := (mem_disc.mp hd).mono (by fee hr [hp])
    have h := (hf.twins hm).mate_shift hb'
    rw [add_sub_cancel] at h
    exact h
  have hf' := face_move hs ha.face (hz'.mono (by fee hr [hp])) (hd'.mono (by fee hr [hp]))
  exact ⟨z', a', ⟨hf', mate_leaf hs (placed_leaf h1) hm' hi'⟩,
    ((hf.twins hm').hit hi').symm.trans h1.hit, hz', hd'⟩

/-! For joint hitching, we need not assume the deck action between
snapshots is the same. Move the spectator first, *adjusting* the clock
to keep the patch coordinates, and then use within-snapshot hitching. -/

variable [Finite ρ] {v v' : ρ → K}

/-- Entering the core as spectator varies is cheap: skew displacement
has small amplitude. -/
theorem core_shift (hs : Quality r G S) {q} (hv : Price q (v' - v)) (e z a) :
    Price q (((S v').wing e).enter z a - ((S v).wing e).enter z a) := by
  let F := fun x : (ρ → K) × Coord K => ((S x.1).wing e).skew z x.2
  have h := (hs.wing e).skew
  have hf : UniformZ r.b F :=
    ⟨h.lifts.comp ((LiftsOn.const z).pair .id) (fun _ _ => trivial), fun x =>
      (h.hol z x).comp ((Hol.const z).pair .id) (fun _ hy => ⟨mem_disc_self, hy⟩)⟩
  have hp : Price (r.pitch - r.b) F :=
    fun x => ((hs.legal x.1).wing e).diagram.skew _ _
  have hd : Price q ((v', a) - (v, a)) :=
    hv.pair (show Price q (a - a) by rw [sub_self]; exact Price.zero)
  have hr := (hs.legal v).valid
  rw [enter, enter, add_sub_add_left_eq_sub]
  exact (hf.price_sub hp hd).mono (by fee hr [])

theorem hitch_joint [Theory] (hs : Quality r G S) (ha : (S v).Through clk e z a)
    {clk' x' p} (hp : 0 ≤ p)
    (hv : High (p + r.pitch + 30 * r.b) (v' - v))
    (hc : High (p + 30 * r.b) (clk' - clk))
    (hx : High (p + r.pitch + 30 * r.b) (x' - ((S v).wing e).hit z a)) :
    ∃ z' a', (S v').Through clk' e z' a' ∧ ((S v').wing e).hit z' a' = x' ∧
      High (p + r.b) (z' - z) ∧ High (p + r.pitch) (a' - a) := by
  have hr := (hs.legal v).valid
  let f := (S v).wing e
  let f' := (S v').wing e
  let d := f'.theta a.1 - f.theta a.1
  let t := clk - sign e * d
  have ht : (S v').Through t e z a := by
    refine ⟨face_joint hs ha.face (hv.mono (by fee hr [hp]))
      (by rw [sub_self]; exact High.zero) (by rw [sub_self]; exact High.zero), ?_⟩
    rw [show t - sign e * (z - f'.theta a.1) = clk - sign e * (z - f.theta a.1)
      by unfold t d; ring]
    exact ha.leaf
  obtain ⟨q, hq, hvq⟩ := hv
  have hb : r.b < q := by fee hr [hp, hq]
  have hl := (hs.rich v).face_lit ha.face
  have hm := hs.varies e
  apply hitch (hs.rich v') ht hp
  · have h : Price q ((v', a) - (v, a)) :=
      hvq.pair (show Price q (a - a) by rw [sub_self]; exact Price.zero)
    have hd : High (p + 10 * r.b) d :=
      (hm.motion hl (h.high hb) h).theta.high (by fee hr [hq])
    refine (hc.mono ?_).sub_trans ?_
    · fee hr []
    · rw [show clk - t = sign e * d from sub_sub_cancel ..]
      cases e
      · rw [sign, one_mul]; exact hd
      · rw [sign, neg_one_mul]; exact hd.neg
  · have h : Price q ((v', f'.enter z a) - (v, f.enter z a)) :=
      hvq.pair (core_shift hs hvq e z a)
    have he := (((hs.rich v).pen e).lit_enter z a).mpr hl
    have hy : High (p + r.pitch + 10 * r.b) (f'.hit z a - f.hit z a) :=
      (hm.motion he (h.high hb) h).pos.high (by fee hr [hq])
    exact (hx.mono (by fee hr [])).sub_trans hy.sub_symm

end

theorem shade [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory] [Theory] :
    ShadeTheory where
  fringe := fringe_reg
  lining := lining_reg
  tick := tick
  tick_eq := tick_eq
  channel := fun h => channel h
  bent := bent
  canvas_pass := fun h => canvas_pass h
  mate_pass := fun h => mate_pass h
  shutter := shutter_reg
  glow := glow_reg
  taper := taper_reg
  gate := gate_reg
  open_move := fun h => fun y => open_move h y
  face_move := fun h => face_move h
  belt := fun h => belt h
  belt_mem := fun h => belt_mem h
  leaf_iff := leaf_iff
  leaf_places := fun h => leaf_places h
  leaf_mate := fun h => leaf_mate h
  mate_gated := fun h => mate_gated h
  mate_through := fun h => mate_through h
  gated_pick := fun h => gated_pick h
  same_wing := fun h y => same_wing h y
  sound_zero := fun h => sound_zero h
  sound_at_gate := fun h hp => fun hu => sound_at_gate h hp hu
  face_pass := fun h => face_pass h
  gated_pass := fun h => gated_pass h
  hitch := fun h => hitch h
  open_joint := fun h => fun y => open_joint h y
  face_joint := fun h => fun y => face_joint h y
  hitch_joint := fun h => fun y => fun hp => hitch_joint h y hp
  tick_joint := tick_joint
  fringe_joint := fun h => fringe_joint h
  lining_joint := fun h => lining_joint h
  shutter_joint := fun h => shutter_joint h
  glow_joint := fun h => glow_joint h
  taper_joint := fun h => taper_joint h
  gate_joint := fun h => gate_joint h

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Stave.Marquise.shade

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Stave.Marquise
