module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Paired
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.OFocusKnot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.WZ.Cash
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.KSlotTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio.Rescue.Rim
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ribbon.Loom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tuning.Theory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BYearPrice

/-!
# A working loom

Build the loom over a working spool. Also support geometry:
coherence in central and actual coordinates, darkness
for publication with lit support, and the air condition
for capture.

Second half: the `Stilt`s for terrain operations as needed in
pen dictionaries. Work in a `Booth`; get the posed geometry
factors, knot-width helpers and covariance under all the `Twin`
steps including jumps. In particular scalar factors like the
entries of the screen metric fall under the envelope multiplication
laws. We only need `Stilt` width, not joint width through
dark patches. Even for multipliers involving division we can
do it directly, without tapering or clipping the denominator.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ribbon

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
section
open ZoomCalc Rotate DSL
open scoped Matrix

variable [Zoom]

/-- Match frames under an orthogonal change of ambient coordinates. -/
structure FramePair (i : Iso) (f g : KnotFrame) : Prop where
  F : g.F = i.m * f.F
  m : g.m = i.m * f.m * i.mᵀ
  d : g.d = i.m *ᵥ f.d

namespace FramePair

private theorem dot_iso (i : Iso) (u v) :
    (i.m *ᵥ u) ⬝ᵥ (i.m *ᵥ v) = u ⬝ᵥ v := by
  rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    i.orth, Matrix.one_mulVec]

variable {i : Iso} {f g : KnotFrame} (h : FramePair i f g)
include h

theorem col (j) : g.F.col j = i.m *ᵥ f.F.col j := by rw [h.F]; rfl

theorem plus : g.plus = i.m *ᵥ f.plus := h.col 3

theorem m_inv : g.m⁻¹ = i.m * f.m⁻¹ * i.mᵀ := by
  rw [h.m, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.inv_eq_left_inv i.orth,
    Matrix.inv_eq_left_inv i.orth', mul_assoc]

theorem amp (p) : g.amp (i.m *ᵥ p) = f.amp p := by rw [KnotFrame.amp, h.plus, dot_iso]; rfl

theorem rho : g.rho = f.rho := by rw [KnotFrame.rho, h.d, h.amp]; rfl

theorem flat (v) : g.flat (i.m *ᵥ v) = i.m *ᵥ f.flat v := by
  rw [KnotFrame.flat, KnotFrame.flat, h.m, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    mul_assoc (_ * _), i.orth, mul_one]

theorem sharp (p) : g.sharp (i.m *ᵥ p) = i.m *ᵥ f.sharp p := by
  rw [KnotFrame.sharp, KnotFrame.sharp, h.m_inv, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    mul_assoc (_ * _), i.orth, mul_one]

theorem pair (u v) : g.pair (i.m *ᵥ u) (i.m *ᵥ v) = f.pair u v := by
  rw [KnotFrame.pair, h.flat, dot_iso]; rfl

theorem minus : g.minus = i.m *ᵥ f.minus := by
  dsimp only [KnotFrame.minus]
  rw [h.d, h.amp, h.sharp, ← Matrix.mulVec_smul, h.pair, h.plus,
    Matrix.mulVec_add, ← Matrix.mulVec_smul]

theorem mF : g.mF = f.mF := by
  simp only [KnotFrame.mF, h.F, h.m, Matrix.transpose_mul, mul_assoc]
  rw [← mul_assoc i.mᵀ, i.orth, one_mul, ← mul_assoc i.mᵀ, i.orth, one_mul]

theorem G : g.G = f.G := by rw [KnotFrame.G, h.mF]; rfl

theorem rise (ξ) : g.rise ξ = f.rise ξ := by rw [KnotFrame.rise, h.G]; rfl

omit h in
private theorem screen_col (z : KnotFrame) (j) :
    z.screen.col j =
      z.F.col (Wing.ys j) + z.pair z.minus (z.F.col (Wing.ys j)) • z.plus := rfl

theorem screen : g.screen = i.m * f.screen := by
  suffices ∀ j, g.screen.col j = i.m *ᵥ f.screen.col j from
    Matrix.ext fun k j => congrFun (this j) k
  intro j
  rw [screen_col, screen_col, h.col, h.minus, h.pair, h.plus,
    Matrix.mulVec_add, Matrix.mulVec_smul]

theorem dir (ξ) : g.dir ξ = i.m *ᵥ f.dir ξ := by
  rw [KnotFrame.dir, KnotFrame.dir, h.minus, h.screen, h.rise, h.plus, Matrix.mulVec_add,
    Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_smul]

theorem send (ξ) : g.send ξ = i.m *ᵥ f.send ξ := by
  rw [KnotFrame.send, KnotFrame.send, h.dir, h.rho, h.flat, Matrix.mulVec_smul]

end FramePair

end

section
open DSL ZoomCalc

open Credit
variable [Request] [Design] [Forecast] [Zoom]
variable {e : Venue} (w : e.Wings)
local notation "G" => e.gear (Subtype.val (Prod.fst w))
local notation "F" => e.wing w

open SlotAperture Pass

variable (s : Spool) (r : Tray)

variable {w s r} {p q : Pos} {S u : ℝ}

/-- Tone geometry has the snapshot bounds. -/
theorem proper (h : e.OK) (v) : Tuning.Proper ⟨e.y, e.j⟩ (e.tone v) := by
  have d : e.dawn ≤ e.y.aim e.j 20 := by yearprice []
  exact ⟨h.scale, h.nom.healthy v, (h.nom.width.fix_fst v).mono' d, h.map.mono' d,
    fun x v hv => (h.map_fee x v hv).mono (neg_le_neg d)⟩

section
variable [Tuning.Theory]

theorem slow (h : e.OK) : SlowRoll e :=
  fun _ _ m => (Tuning.Theory.motion (proper h 0) h.badge.good m).1

theorem relocate (h : e.OK) {l : Lease} {k : Rate e.y} {v x y f}
    (m : High (e.y.aim e.j 800000) (y - x))
    (a : x ∉ l.air v → y ∉ l.air v) (hf : Hum l k v y f) :
    Hum l k v x f := by
  have u := slow h m
  have q := (Tuning.Theory.motion (proper h v) h.badge.good m).2 a (high_pi_iff.mp u 0) hf
  simpa only [Hum, add_sub_assoc, sub_sub_cancel_left, ← sub_eq_add_neg] using q

end

local notation "B" => 1e9 * e.y.B0
local notation "u₀" => e.y.uThin / 100

theorem Range.coarse (r : Range e S u) : 1e9 * e.y.B0 ≤ S / 2 := by
  yearprice [r.base]

theorem Range.coarse_u (r : Range e S u) : e.y.uThin / 100 ≤ u := by yearprice [r.u_lo]

theorem glow_high [ArcTheory] (h : s.Works r e w) {v v' z z' l l'}
    (mv : High (B) (v' - v)) (mz : High (u₀) (z' - z)) (ml : High (B) (l' - l)) :
    High 0 (s v' z' l' - s v z l) := by
  have k : Hol (fun x : K × Launch K => s x.1 z' x.2) (disc (B) (v, l)) :=
    fun _ a d => h.hol v z' l (a.fst.pair ((Arc.const z').pair a.snd)) fun _ ht =>
      ⟨(mem_disc.mp (d ht)).fst, mem_disc_self, (mem_disc.mp (d ht)).snd⟩
  have j : Hol (fun t => s v t l) (disc (u₀) z) :=
    fun _ a d => h.hol v z l ((Arc.const v).pair (a.pair (Arc.const l))) fun _ ht =>
      ⟨mem_disc_self, d ht, mem_disc_self⟩
  have m : High (B) ((v', l') - (v, l)) := mv.pair ml
  refine High.sub_trans (b := s v z' l) ?_ ?_
  · simpa using k.high_sub_disc (fun _ _ => price_of_mem (h.range ..)) m mem_disc_self m
  · simpa using j.high_sub_disc (fun _ _ => price_of_mem (h.range ..)) mz mem_disc_self mz

/-- Day has enough light for spool illumination lemmas. -/
theorem Lit.edges (d : Day w s p) :
    0.02 ≤ Ribbon.glow s p ∧ 0.06 ≤ Ribbon.canvas w p :=
  ⟨(d.glow.gt (.milli (by norm_num))).le, (d.canvas.gt (.milli (by norm_num))).le⟩

theorem Lit.band (d : Day w s p) (h : s.Works r e w) :
    p.2.1 ∈ (G).band 0.45 0.55 ∧ 0.92 ≤ (F p.1).shine p.2.2.1 :=
  h.lights (le_trans (by norm_num) d.edges.1)

theorem Lit.aperture (d : Day w s p) (h : s.Works r e w) :
    Aperture e w p.1 p.2.1 p.2.2 r.waste :=
  h.aperture d.edges.1 d.edges.2

section

variable (h : s.Works r e w)
include h

private theorem glowPaint : Paint w (glow s) where
  twin := by
    intro p q t
    cases t with
    | offset i =>
      rcases i with i|i
      · exact h.periodic _ _ i
      · exact h.untiled i _ _ _ _
    | latch j l => exact h.latched j l _
  price p := price_of_mem (h.range ..)
  lifts := h.lifts.comp
    (.pair (.fst .id) (.pair (.fst (.snd .id)) (.fst (.snd (.snd .id)))))
    (Set.mapsTo_univ ..)
  arc {S u γ} m hp :=
    h.hol (γ 0).1 (γ 0).2.1 (γ 0).2.2.1
      (hp.arc.fst.pair (hp.arc.snd.fst.pair hp.arc.snd.snd.fst)) fun _ ht =>
        ⟨(hp.v ht).mono (m.coarse.trans m.half_le),
          (hp.lam ht).mono m.coarse_u, (hp.a ht).fst.mono m.coarse⟩

end

section
variable (L : LoomBase w)
include L

private theorem canvasPaint (m : Latches w) : Paint w (canvas w) where
  twin := by
    intro p q t
    cases t with
    | offset => rfl
    | latch j l => exact ((m j).patch l).canvas
  price p := price_of_mem ((L.rich _).aperture.canvas _)
  lifts := L.quality.canvas.lifts.comp lifts_coords (Set.mapsTo_univ ..)
  arc r hp := (woven_coords r L.quality.canvas).arc hp

end

/-- Build a loom; only venue and spool, no tray hypotheses beyond that. -/
theorem make_loom [ChartTheory] [Stave.Theory] [Tuning.Theory] [Theory] [ArcTheory]
    (he : e.OK) (h : s.Works r e w) : Loom w s := by
  let L := loomBase w he
  have m : Latches w := Theory.latch he w
  refine { L with
    slow := slow he
    relocate := relocate he
    latches := m
    glowPaint := glowPaint h
    canvasPaint := canvasPaint L m
    on := fun {p} d => ?_
    blinks := ?_
    near_lit := ?_ }
  · have hl := (L.rich _).aperture.light (lt_of_lt_of_le (by norm_num) d.edges.2)
    exact (hl.symm ▸ Stave.bright_one : Stave.Bright _)
  · intro g c p m d
    exact ⟨le_trans (by norm_num) ((d.day m).band h).2,
      ((d.mono m.glow m.canvas).canvas.gt (.milli (by norm_num))).le⟩
  · intro S u k p q g c n d
    exact ⟨d.glow.of_high_right (glow_high h (n.v.mono (k.coarse.trans k.half_le))
             (n.lam.mono k.coarse_u) (n.a.fst.mono k.coarse)),
           d.canvas.of_high_right (L.high_canvas ((n.coords k).mono (k.b_le w)))⟩

/-- A loom on a working spool with the tray hypotheses. -/
structure Booth (r : Tray) (w : e.Wings) (s : Spool) : Prop extends Loom w s where
  tray : r.OK e
  works : s.Works r e w

theorem booth [ChartTheory] [Stave.Theory] [Tuning.Theory] [Theory] [ArcTheory]
    (he : e.OK) (hr : r.OK e) (h : s.Works r e w) : Booth r w s :=
  ⟨make_loom he h, hr, h⟩

/-! ## Support -/

variable {g c : K} {v z t : K} {a b : Coord K} {x : K4}

namespace Booth
variable (h : Booth r w s)
include h

theorem mate (m : (F v).Mate a b) (d : Lit w s g c (v, z, a)) : Lit w s g c (v, z, b) :=
  ⟨d.glow.trans_le (h.works.mate m z).le, d.canvas.trans_le ((h.rich v).twins m).canvas.le⟩

theorem occupied (hg : 0.022 ≤ g) (hc : 0.062 ≤ c) {f : Signal}
    (hf : Occupy w s g c f) (ha : (F v).Lit a) {X}
    (n : f v X (z, (F v).chart.pos a) ≠ 0) : Lit w s g c (v, z, a) := by
  obtain ⟨b, hb, d⟩ := hf _ _ _ _ n
  have bb : (F v).Lit b := h.on (d.mono hg hc)
  exact h.mate ⟨bb, ha, bb.pos, ha.pos, hb⟩ d

theorem dark (hg : 0.022 ≤ g) (hc : 0.062 ≤ c) {f : Signal}
    (hf : Occupy w s g c f) {U} (hu : ∀ x, (v, x) ∈ r.safe → x ∉ U) :
    e.Dark w v U f := by
  intro X z a ha n t hca
  have d := h.occupied hg hc hf ha n
  exact hu _ (h.works.safe (a := (a.1, t))
    (((d.mono hg hc).glow.gt (.milli (by norm_num))).le)
    (le_trans (by norm_num) hca)).1

theorem secure (d : Noon w s p) :
    (p.1, center F p) ∈ r.safe ∧ (p.1, actual F p) ∈ r.safe :=
  h.works.safe (d.glow.gt (.milli (by norm_num))).le (d.canvas.gt (.milli (by norm_num))).le

theorem safe {l : Lease}
    (hl : ∀ v, l.air v = ∅ ∨ ∀ x, (v, x) ∈ r.safe → x ∈ l.air v) :
    Safe w s l := by
  intro p d off
  rcases hl p.1 with e|m
  · simp [e]
  · exact (off (m _ (h.secure d).1)).elim

/-- Pin offset representative dictated by the tile clock. -/
private theorem place (ha : (F v).Lit a) (he : actual F (v, z, a) = x)
    (hi : IntK (t - clk w (v, z, a))) :
    ∃ z', IntK (z' - z) ∧ (F v).Places w.2 t x z' a := by
  have i : IntK ((F v).leaf w.2 t a.1 - z) := by
    dsimp only [Wing.leaf]
    dsimp only [clk, slot] at hi
    cases hw : w.2 <;> rw [hw] at hi <;> dsimp only [Wing.sign] at hi ⊢
    · convert hi using 1; ring
    · convert hi.neg using 1; ring
  have m : (F v).Mate a a := ⟨ha, ha, ha.pos, ha.pos, rfl⟩
  exact ⟨_, i, ha, rfl, (((h.rich v).twins m).hit i).trans he⟩

theorem touch_places (hg : 0.022 ≤ g) (hc : 0.062 ≤ c) (u : Touch w s g c v x t) :
    ∃ z a, (F v).Places w.2 t x z a ∧ Lit w s g c (v, z, a) := by
  obtain ⟨z, a, he, hi, d⟩ := u
  obtain ⟨z', i, hp⟩ := h.place (h.on (d.mono hg hc)) he hi
  exact ⟨z', a, hp, h.toLoom.twin_lit (.offset (.inl i)) d⟩

/-- Touch identifies illumination in every bright placement. -/
theorem touched (hg : 0.022 ≤ g) (hc : 0.062 ≤ c) (u : Touch w s g c v x t)
    (ha : (F v).Lit a) (he : actual F (v, z, a) = x) (hi : IntK (t - clk w (v, z, a))) :
    Lit w s g c (v, z, a) := by
  obtain ⟨za, ia, pa⟩ := h.place ha he hi
  obtain ⟨zb, b, pb, d⟩ := h.touch_places hg hc u
  obtain ⟨m, i⟩ := (h.rich v).mate pb pa
  have iz : IntK (z - zb) := by simpa using (i.add ia).neg
  exact h.toLoom.twin_lit (.offset (.inl iz)) (h.mate m d)

end Booth

theorem clk_of_places (hp : (F v).Places w.2 t x z a) : clk w (v, z, a) = t := by
  rw [← hp.leaf]
  dsimp only [clk, slot, Wing.leaf]
  cases w.2 <;> dsimp only [Wing.sign] <;> ring

theorem places_of_actual (ha : (F v).Lit a) (he : actual F (v, z, a) = x) :
    (F v).Places w.2 (clk w (v, z, a)) x z a where
  lit := ha
  hit := he
  leaf := by
    dsimp only [clk, slot, Wing.leaf]
    cases w.2 <;> dsimp only [Wing.sign] <;> ring

theorem touch_of_places (hp : (F v).Places w.2 t x z a)
    (d : Lit w s g c (v, z, a)) : Touch w s g c v x t :=
  ⟨z, a, hp.hit, by rw [clk_of_places hp, sub_self]; exact .zero, d⟩

theorem touch_of_spot (h : s.Spot e w g c v t x) : Touch w s g c v x t :=
  let ⟨_, _, hp, hg, hc⟩ := h
  touch_of_places hp (Lit.mk_le hg hc)

namespace Booth

variable (h : Booth r w s)
include h

theorem shade (hg : 0.022 ≤ g) {l} (d : ShadeLE g (s v z l)) {lo hi : K}
    (hl : lo ≤ 0.45) (hu : 0.55 ≤ hi) :
    z ∈ (G).band lo hi ∧ 0.92 ≤ (F v).shine l := by
  obtain ⟨b, m⟩ := h.works.lights (((ShadeLE.of_le hg).trans d).gt (.milli (by norm_num))).le
  refine ⟨?_, m⟩
  have a := (h.rich 0).valid.port_pos.le
  unfold Stave.Gear.band at b ⊢
  split
  · rename_i e; rw [ite_eq_left e] at b
    obtain ⟨k, i, x, y⟩ := b
    exact ⟨k, i, (mul_le_mul_of_nonneg_right hl a).trans x, y.trans (mul_le_mul_of_nonneg_right hu a)⟩
  · trivial

theorem band (d : Day w s p) {lo hi : K}
    (hl : lo ≤ 0.45) (hu : 0.55 ≤ hi) :
    p.2.1 ∈ (G).band lo hi :=
  (h.shade le_rfl d.glow hl hu).1

end Booth

variable (w)

theorem coarse_pen (i) :
    1e9 * e.y.B0 ≤ e.y.pen w.1 i ∧ e.y.uThin / 100 ≤ e.y.pen w.1 i ∧
    (G).b ≤ e.y.pen w.1 i := by
  show _ ∧ _ ∧ e.y.charge ≤ _
  refine ⟨?_, ?_, ?_⟩ <;>
    exact le_trans (by yearprice [show e.y.B0 ≤ e.y.aim e.j 0 by yearprice []]) (before w 1 i).le

variable {w}

namespace Booth
variable (h : Booth r w s) [ArcTheory]
include h

theorem shade_near {v' z' l l'} (d : ShadeLE g (s v z l)) {i}
    (mv : High (e.y.pen w.1 i) (v' - v))
    (mz : High (e.y.pen w.1 i) (z' - z)) (ml : High (e.y.pen w.1 i) (l' - l)) :
    ShadeLE g (s v' z' l') :=
  let ⟨a, b, _⟩ := coarse_pen w i
  d.of_high_right (glow_high h.works (mv.mono a) (mz.mono b) (ml.mono a))

theorem lit_near (d : Lit w s g c p) {i} (m : High (e.y.pen w.1 i) (q - p)) :
    Lit w s g c q :=
  ⟨h.shade_near d.glow m.fst m.snd.fst m.snd.snd.fst,
   let n := m.mono (coarse_pen w i).2.2
   d.canvas.of_high_right (h.toLoomBase.high_canvas (.pair (high_pi_iff.mpr fun _ => n.fst) n.snd.snd))⟩

end Booth

/-! ## Poses and terrain factors -/

open scoped Matrix

variable (w)

abbrev site (p : Pos) : KnotFrame.Family.Site Unit := (p.2.1, coords p)

def family : KnotFrame.Family Unit := ⟨fun v => F (v ()), fun v => e.nom (v ()), Pi.single 0 1⟩

/-- Knot frame at this pose. The reference covector is dt. -/
abbrev station (p : Pos) : KnotFrame := knot e w p.1 p.2.1 p.2.2

theorem station_family : station w = fun p => (family w).pose (site p) := rfl

/-- A jump matching two posed frames. -/
structure Roll (p q : Pos) (t z : K) : Prop where
  jump : e.group.Jump p.1 q.1 t z
  center : center F q = (Rotate.Iso.az t z).pos (center F p)
  actual : actual F q = (Rotate.Iso.az t z).pos (actual F p)
  clk : IntK (clk w q - clk w p) ∨ (G).tiled = false
  frame : FramePair (.az t z) (station w p) (station w q)

variable {w}

open Rotate (Iso)
open D.Studio.Rescue (plain_hit plain_frame paired_warp)

omit [Request] [Design] [Forecast] in
private theorem dt (t z) : (Iso.az t z).m *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
  rw [Iso.m_az, Iso.azMat_mulVec]
  funext i
  fin_cases i <;> simp

private theorem roll (ok : e.OK) (j : e.group.Jump p.1 q.1 t z)
    (c : center F q = (Iso.az t z).pos (center F p))
    (a : actual F q = (Iso.az t z).pos (actual F p))
    (i : IntK (clk w q - clk w p) ∨ (G).tiled = false)
    (f : (station w q).F = (Iso.az t z).m * (station w p).F) :
    Roll w p q t z :=
  ⟨j, c, a, i, f, (congrArg (e.nom q.1) a).trans (ok.nom.turns j _), (dt t z).symm⟩

namespace Loom
variable (L : Loom w s)
include L

theorem roll_offset {z'} (ha : (F v).Lit a)
    (i : IntK (z' - z) ∨ (G).tiled = false) :
    Roll w (v, z, a) (v, z', a) 0 0 := by
  have m := (L.rich v).twins (a := a) (c := a) ⟨ha, ha, ha.pos, ha.pos, rfl⟩
  refine roll L.ok .refl ?_ ?_ ?_ ?_
  · rw [Iso.az_zero, Iso.pos_ident]; rfl
  · rw [Iso.az_zero, Iso.pos_ident]
    exact i.elim m.hit fun u =>
      let b := plain_hit ((L.rich v).plain u)
      (b _ _).trans (b _ _).symm
  · refine i.imp_left fun h => ?_
    dsimp only [clk, slot]
    rw [← mul_sub, sub_sub_sub_cancel_right]
    cases w.2 <;> dsimp only [Wing.sign]
    · simpa using h
    · simpa using h.neg
  · rw [Iso.az_zero, Iso.m_ident, one_mul]
    exact i.elim (m.frame 0) fun u =>
      let b := plain_frame ((L.rich v).plain u)
      (b _ _).trans (b _ _).symm

variable [ArcTheory]

theorem roll_latch {v' z'} (j : e.group.Jump v v' t z')
    (m : Latch (F v) (F v') (.az t z') a b) (z) :
    Roll w (v, z, a) (v', z, b) t z' := by
  have k := (L.latches j).paired m
  refine roll L.ok j k.patch.pos (k.patch.hit _) (.inl ?_) (k.frame (L.rich v).smooth ..)
  dsimp only [clk, slot]
  rw [← mul_sub, sub_sub_sub_cancel_left]
  cases w.2 <;> dsimp only [Wing.sign]
  · simpa using k.patch.theta.neg
  · simpa using k.patch.theta

theorem act (t : Twin w p q) (d : Day w s p) : ∃ t z, Roll w p q t z := by
  cases t with
  | offset i => exact ⟨_, _, L.roll_offset (L.on d) i⟩
  | latch j m => exact ⟨_, _, L.roll_latch j m _⟩

end Loom

/-! ### Frame wage -/

omit [Request] [Design] [Forecast] in
theorem lifts_site : Lifts site := .pair (.fst (.snd .id)) lifts_coords

variable {γ : K → Pos}

theorem Probe.site_arc (hp : Probe F S u γ) : Arc (fun t => site (γ t)) :=
  hp.arc.snd.fst.pair ((arc_pi_iff.mpr fun _ => hp.arc.fst).pair hp.arc.snd.snd)

theorem Near.oval (hp : Near F S u p q) (k : Range e S u) :
    site q ∈ (family w).oval G S (site p) :=
  ⟨hp.lam.mono (k.offset_le w), high_pi_iff.mpr fun _ => hp.v,
    hp.a.mono (k.b_le w), hp.x⟩

namespace Booth
variable (h : Booth r w s)
include h

theorem full (d : Day w s p) : p.2.1 ∈ (G).band (-1) 1 := h.band d (by norm_num) (by norm_num)
theorem window (d : Day w s p) : p.2.1 ∈ (G).window := h.band d (by norm_num) (by norm_num)

theorem posed (d : Day w s p) : (F p.1).Posed G (e.nom p.1) p.2.1 p.2.2 :=
  (h.rich _).posed (h.full d) (h.on d)

theorem region (d : Day w s p) : site p ∈ (family w).region G :=
  ⟨⟨h.full d, h.on d⟩, (d.aperture h.works).test⟩

variable [KnotFrame.Theory]

theorem ready : (family w).Ready G :=
  KnotFrame.Theory.ready (h.ok.active w).quality w.2 _

theorem wage (k : Range e S u) (d : Day w s p) : (family w).Wage G S (site p) :=
  h.ready.wage (by unfold KnotFrame.fee; linarith [k.big w, b_pos w])
    (le_trans (by yearprice [k.S_hi]) (before w 900001 _).le) (h.region d) (h.window d)

theorem send (ξ) : Daytime w s (fun p => (station w p).send ξ) where
  lifts := by
    rw [station_family]
    have l := lifts_site.mono (Set.subset_univ {p | Day w s p})
    have v := h.ready.send.comp (l.pair (.const ξ)) fun _ d => ⟨h.region d, trivial⟩
    exact v
  arc k hp d := by
    rw [station_family]
    have v := (h.wage k d).send (hp.site_arc.pair (.const ξ))
      fun _ ht => ⟨(hp.near ht).oval k, trivial⟩
    exact v

theorem send_flight {ξ} (hξ : Price 0 ξ)
    (k : Range e S u) (hp : Probe F S u γ) (d : Day w s (γ 0)) :
    Flight (S - KnotFrame.fee (G).b) (fun t => (station w (γ t)).send ξ) :=
  ⟨(h.send ξ).arc k hp d, by
    rw [station_family]
    exact fun _ ht => (h.wage k d).move ((hp.near ht).oval k) hξ⟩

variable [ArcTheory]

theorem rho : Stilt w s (fun p => (station w p).rho) where
  lifts := by
    rw [station_family]
    exact h.ready.rho.comp (lifts_site.mono (Set.subset_univ _)) fun _ => h.region
  arc k hp d := by
    rw [station_family]
    exact (h.wage k d).rho hp.site_arc fun _ ht => (hp.near ht).oval k
  twin t d := let ⟨_, _, r⟩ := h.toLoom.act t d; r.frame.rho

theorem rho_inv : Stilt w s (fun p => (station w p).rho⁻¹) where
  lifts := by
    rw [station_family]
    exact h.ready.rho_inv.comp (lifts_site.mono (Set.subset_univ _)) fun _ => h.region
  arc k hp d := by
    rw [station_family]
    exact (h.wage k d).rho_inv hp.site_arc fun _ ht => (hp.near ht).oval k
  twin t d := congrArg _ (h.rho.twin t d)

end Booth

/-! ### Matrix factors -/

section
omit [Request] [Design] [Forecast]

variable {A R n : Type} [Reps A R] {U : Set A} [Fintype n] [DecidableEq n]
  {m : A → Matrix n n K}

private theorem lifts_det (hm : LiftsOn m U) : LiftsOn (fun a => (m a).det) U := by
  simp only [Matrix.det_apply']
  refine .sum fun σ _ => .mul (.const _) ?_
  generalize (Finset.univ : Finset n) = I
  induction I using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact .const 1
  | insert _ _ h ih =>
    simp only [Finset.prod_insert h]
    exact .mul (hm.entry _ _) ih

private theorem lifts_inv (hm : LiftsOn m U) (h : ∀ a ∈ U, (m a).det ≠ 0) :
    LiftsOn (fun a => (m a)⁻¹) U := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  refine ((lifts_det hm).inv h).smul (.matrix fun i j => ?_)
  simp only [Matrix.adjugate_apply]
  refine lifts_det (.matrix fun k l => ?_)
  by_cases e : k = j
  · simp only [Matrix.updateRow_apply, ite_eq_left e]; exact .const _
  · simp only [Matrix.updateRow_apply, ite_eq_right e]; exact hm.entry k l

end

variable (w)
abbrev basis (p : Pos) : Wing.M4 := (F p.1).frame 0 p.2.1 p.2.2
abbrev ambient (p : Pos) : Wing.M4 := e.nom p.1 (actual F p)
abbrev metric (p : Pos) : Wing.M4 := (F p.1).metric (e.nom p.1) 0 p.2.1 p.2.2
abbrev panel (p : Pos) : Wing.M2 := (F p.1).screen (e.nom p.1) 0 p.2.1 p.2.2
abbrev area (p : Pos) := Wing.quarter (panel w p)

variable {w}

local notation "V" => (Unit → K)
variable (w)
abbrev poseBox (p : Pos) := disc (G).offset p.2.1 ×ˢ disc (100 * (G).b) (coords p)

variable {w}

theorem Range.box (k : Range e S u) : 100 * (G).b ≤ S / 2 := by linarith [k.big w, b_pos w]

theorem Near.box (hp : Near F S u p q) (k : Range e S u) : site q ∈ poseBox w p :=
  ⟨hp.lam.mono (k.offset_le w), (hp.coords k).mono (k.box)⟩

theorem Probe.mapsTo_box (hp : Probe F S u γ) (k : Range e S u) :
    Set.MapsTo (fun t => site (γ t)) delta (poseBox w (γ 0)) :=
  fun _ ht => (hp.near ht).box k

section

variable {A A' : Type} [Arcs A] [Reps A A']

theorem daytime_strip {f : KnotFrame.Family.Site Unit → A} (h : Wing.Strip G f) :
    Daytime w s (fun p => f (site p)) where
  lifts := h.lifts.comp (lifts_site.mono (Set.subset_univ _)) (Set.mapsTo_univ ..)
  arc k hp _ := (woven_strip k h).arc hp

theorem actual_day (L : Loom w s) : Daytime w s (actual F) :=
  daytime_strip L.varies.hit

theorem daytime_actual [ArcTheory] [ChartTheory]
    (L : Loom w s) {f : V × K4 → A} (h : UniformZ (G).b f) :
    Daytime w s (fun p => f (spectator p.1, actual F p)) where
  lifts := h.lifts.comp (.pair (.pi fun _ => .fst .id) (actual_day L).lifts) (Set.mapsTo_univ ..)
  arc k hp d :=
    (((Flight.pi fun _ => hp.flight_v).pair
      (L.toLoomBase.flight_actual k hp (L.on d))).mono
        ((k.b_le w).trans k.half_le)).arc_comp h

end

namespace Booth
variable (h : Booth r w s)
include h

private theorem hol (d : Day w s p) :
    Wing.PoseHol
      (fun y : KnotFrame.Family.Site Unit => F (y.2.1 ()))
      (fun y => e.nom (y.2.1 ())) Prod.fst (fun y => y.2.2) (poseBox w p) :=
  h.varies.posed_hol (h.window d) (h.on d)

theorem basis_day : Daytime w s (basis w) where
  lifts := by
    unfold basis; simp only [Wing.frame, clipMat_zero_floor]
    refine (daytime_strip (s := s) h.varies.jac).lifts.mul
      (lifts_inv (daytime_strip (s := s) h.varies.adapt).lifts fun p d => ?_)
    exact (h.posed d).det_adapt.trans_ne (h.posed d).opt_low.ne_zero
  arc k hp d := let a := (h.hol d).frame hp.site_arc (hp.mapsTo_box k); a

theorem basis_inv_day : Daytime w s (fun p => (basis w p)⁻¹) where
  lifts := lifts_inv h.basis_day.lifts fun _ d => (h.posed d).frame_low.ne_zero
  arc k hp d := let a := (h.hol d).frame_inv hp.site_arc (hp.mapsTo_box k); a

variable [ArcTheory] [ChartTheory]

theorem ambient_day : Daytime w s (ambient w) :=
  daytime_actual h.toLoom (h.ok.active w).quality.nominal

theorem ambient_inv_day : Daytime w s (fun p => (ambient w p)⁻¹) :=
  daytime_actual h.toLoom (h.ok.active w).quality.nominal_inv

theorem matrix : Stilt w s (metric w) where
  lifts := by
    have a : LiftsOn (fun p => (basis w p)ᵀ) {p | Day w s p} :=
      .matrix fun i j => h.basis_day.lifts.entry j i
    exact (a.mul h.ambient_day.lifts).mul h.basis_day.lifts
  arc k hp d := let a := (h.hol d).metric hp.site_arc (hp.mapsTo_box k); a
  twin t d := let ⟨_, _, r⟩ := h.toLoom.act t d; r.frame.mF

theorem γ_stilt : Stilt w s (panel w) where
  lifts := .matrix fun i j => h.matrix.lifts.entry (Wing.ys i) (Wing.ys j)
  arc k hp d := let a := (h.hol d).screen hp.site_arc (hp.mapsTo_box k); a
  twin t d := congrArg (fun m => Matrix.submatrix m Wing.ys Wing.ys) (h.matrix.twin t d)

theorem inv_stilt : Stilt w s (fun p => (panel w p)⁻¹) where
  lifts := lifts_inv h.γ_stilt.lifts fun _ d => (h.posed d).det_screen_pos.ne'
  arc k hp d := let a := (h.hol d).screen_inv hp.site_arc (hp.mapsTo_box k); a
  twin t d := congrArg _ (h.γ_stilt.twin t d)

theorem det_stilt : Stilt w s (fun p => (panel w p).det) where
  lifts := lifts_det h.γ_stilt.lifts
  arc k hp d := by
    have a := h.γ_stilt.arc k hp d
    simp only [Matrix.det_fin_two]
    exact .sub (.mul (a.entry _ _) (a.entry _ _)) (.mul (a.entry _ _) (a.entry _ _))
  twin t d := congrArg _ (h.γ_stilt.twin t d)

theorem area_stilt : Stilt w s (area w) where
  lifts := h.det_stilt.lifts.sqrt.sqrt
  arc k hp d := let a := (h.hol d).area hp.site_arc (hp.mapsTo_box k); a
  twin t d := congrArg Wing.quarter (h.γ_stilt.twin t d)

theorem area_inv_stilt : Stilt w s (fun p => (area w p)⁻¹) where
  lifts := h.area_stilt.lifts.inv fun _ d => (h.posed d).area_pos.ne'
  arc k hp d := let a := (h.hol d).area_inv hp.site_arc (hp.mapsTo_box k); a
  twin t d := congrArg _ (h.area_stilt.twin t d)

end Booth

omit [Request] [Design] [Forecast] in
private theorem periodic {A : Type} {f : K → A} (hp : PeriodicZ f)
    {z z'} (i : IntK (z' - z)) : f z' = f z := by
  simpa using hp z _ (cartInt_k.mpr i)

namespace Loom
variable (L : Loom w s)
include L

theorem pol_stilt : Stilt w s (fun p => (F p.1).pol p.2.1 p.2.2) where
  toDaytime := daytime_strip L.toLoomBase.quality.pol
  twin := by
    intro p q t _
    cases t with
    | @offset v _ _ _ i =>
      rcases i with i|i
      · exact congrFun (periodic (L.rich _).periods.pol i) _
      · have h := ((L.rich v).plain i).pol
        exact congrFun ((h _).trans (h _).symm) _
    | latch j l => exact ((L.latches j).patch l).pol _

theorem w_stilt : Stilt w s (fun p => (F p.1).w p.2.1 p.2.2) where
  toDaytime := daytime_strip L.toLoomBase.quality.w
  twin := by
    intro p q t _
    cases t with
    | @offset v _ _ _ i =>
      rcases i with i|i
      · exact congrFun (periodic (L.rich _).periods.w i) _
      · have h := ((L.rich v).plain i).w
        exact congrFun ((h _).trans (h _).symm) _
    | latch j l => exact ((L.latches j).patch l).w _

theorem hingePaint : Paint w (fun p => (F p.1).hinge p.2.2) where
  twin := by
    intro p q t
    cases t with
    | offset => rfl
    | latch j l => exact ((L.latches j).patch l).hinge
  price _ := price_of_mem ((L.rich _).aperture.hinge _)
  lifts := L.toLoomBase.quality.hinge.lifts.comp lifts_coords (Set.mapsTo_univ ..)
  arc k hp := (woven_coords k L.toLoomBase.quality.hinge).arc hp

end Loom

namespace Booth
variable (h : Booth r w s) [ArcTheory]
include h

/-- The offset can move on a much larger disc, but it has
only tiny effect here. -/
theorem inv_motion (k : Range e S u) (n : Near F S u p q) (d : Day w s p) :
    Price (G).η ((panel w q)⁻¹ - (panel w p)⁻¹) := by
  have dq := h.near_lit k n d
  let z := p.2.1
  let f (y : V × Coord K) := (panel w (y.1 (), z, y.2))⁻¹
  have a : Hol f (disc (100 * (G).b) (coords p)) :=
    fun _ a b =>
      have l := (h.hol d).screen_inv ((Arc.const z).pair a) (fun _ t => ⟨mem_disc_self, b t⟩)
      l
  have b y (m : y ∈ disc (100 * (G).b) (coords p)) : Price (-(G).η) (f y) := by
    have sq : coords (y.1 (), z, y.2) = y := Prod.ext (funext fun | () => rfl) rfl
    have o : On F (y.1 (), z, y.2) :=
      h.toLoomBase.on (h.on d) (by rw [sq]; exact (mem_disc.mp m).mono (by linarith [b_pos w]))
    exact ((h.rich (y.1 ())).posed (a := y.2) (h.full d) o).screen_inv
  have c := a.high_sub_disc b (n.box k).2 mem_disc_self (n.coords k)
  have j := ((h.rich _).posed (h.full d) (h.on dq)).inv_small
  have l := (h.rich 0).valid
  have e1 : (G).η ≤ (G).pitch - 22 * (G).b := by linarith [l.lt_pitch, l.η_le, b_pos w]
  exact ((h.posed dq).inv_small.mono e1).sub_trans
    ((j.mono e1).sub_symm.sub_trans (c.price.mono (by linarith [l.η_le, b_pos w, k.big w])))

variable [ChartTheory]

theorem quad_inv {m : Fin 2 → K} (hm : Price 0 m) (hl : Low 0 (m 0)) :
    Stilt w s (fun p => (m ⬝ᵥ ((panel w p)⁻¹ *ᵥ m))⁻¹) := by
  have b p (d : Day w s p) : Low (G).η (m ⬝ᵥ ((panel w p)⁻¹ *ᵥ m)) := by
    simpa only [mul_zero, zero_add] using (h.posed d).quad_low 0 hl
  have a := h.inv_stilt
  refine ⟨⟨LiftsOn.inv ?_ (fun p d => (b p d).ne_zero), ?_⟩, ?_⟩
  · refine .sum fun i _ => .mul (.const _) ?_
    dsimp only [Matrix.mulVec, dotProduct]
    exact .sum fun j _ => .mul (a.lifts.entry i j) (.const _)
  · intro S u γ k hp d
    refine Arc.inv_of_price_sub ?_ ?_ (b _ d)
    · unfold Matrix.mulVec dotProduct
      exact .sum fun i _ => .mul (.const _) (.sum fun j _ =>
        .mul ((a.arc k hp d).entry i j) (.const _))
    · intro t ht
      rw [← dotProduct_sub, ← Matrix.sub_mulVec]
      have l := (h.inv_motion k (hp.near ht) d).mulVec hm
      exact .sum fun i _ => ((hm.apply i).mul (l.apply i)).mono (by simp)
  · intro p q t d; rw [a.twin t d]

theorem quad_zero : Stilt w s (fun p => ((panel w p)⁻¹ 0 0)⁻¹) := by
  have m : Price 0 (Pi.single 0 1 : Fin 2 → K) := price_pi_iff.mpr fun i => by
    rw [Pi.single_apply]
    split
    · exact Price.one
    · exact Price.zero
  simpa only [single_dotProduct, one_mul, Matrix.mulVec_single_one] using!
    h.quad_inv m (by rw [Pi.single_eq_same]; exact ExactPrice.one.low)

end Booth

/-! ### Slope factors -/

variable (w)
def bent (p : Pos) : V × Coord K := Warp.bendAt (fun v => (F (v ())).warp) (coords p)
abbrev stretch (p : Pos) := (F p.1).warp.stretch ((F p.1).warp.bend p.2.2)
abbrev speed (p : Pos) := (F p.1).warp.gSlope ((F p.1).warp.bend p.2.2)

variable {w}

namespace Loom
variable (L : Loom w s)
include L

theorem flight_bent (k : Range e S u) (hp : Probe F S u γ) :
    Flight (2 * (G).b) (fun t => bent w (γ t)) :=
  ⟨((hp.coords k).mono (k.b_le w)).arc_comp L.warp.bend, fun _ ht =>
    L.warp.maps_bend (by linarith [b_pos w]) _
      (((hp.near ht).coords k).mono (by linarith [k.big w, b_pos w]))⟩

private theorem bent_day {f : V × Coord K → K} (h : UniformZ (G).b f) :
    Daytime w s (fun p => f (bent w p)) where
  lifts :=
    let a := L.warp.bend.lifts.comp lifts_coords (Set.mapsTo_univ ..)
    (h.lifts.comp a (Set.mapsTo_univ ..)).mono (Set.subset_univ _)
  arc k hp _ := ((L.flight_bent k hp).mono (by linarith [b_pos w])).arc_comp h

variable [ArcTheory]

theorem slope_match (t : Twin w p q) (d : Day w s p) :
    stretch w q = stretch w p ∧ speed w q = speed w p := by
  have d' := L.twin_lit t d
  cases t with
  | offset => exact ⟨rfl, rfl⟩
  | latch j l =>
    exact paired_warp (L.rich _) (L.rich _) (L.on d) (L.on d') ((L.latches j).paired l)

theorem stretch_stilt : Stilt w s (stretch w) where
  toDaytime := L.bent_day L.warp.stretch
  twin t d := (L.slope_match t d).1

theorem speed_stilt : Stilt w s (speed w) where
  toDaytime := L.bent_day L.warp.gSlope
  twin t d := (L.slope_match t d).2

omit [ArcTheory] in
theorem speed_pos (p) : 0 < speed w p :=
  (L.warp.rich (spectator p.1)).gSlope_pos _

theorem inv_sqrt_stilt [ElemTheory] : Stilt w s (fun p => (speed w p).sqrt⁻¹) where
  lifts := L.speed_stilt.lifts.sqrt.inv fun p _ => (K.sqrt_pos.mpr (L.speed_pos p)).ne'
  twin t d := congrArg (fun x => (K.sqrt x)⁻¹) (L.speed_stilt.twin t d)
  arc {S u γ} k hp d := by
    let f t := speed w (γ t)
    have a : Arc f := L.speed_stilt.arc k hp d
    have b : Low (G).cost (f 0) :=
      (L.warp.rich (spectator (γ 0).1)).low_gSlope _
    have c t (ht : t ∈ delta) : Price (G).cost (f t - f 0) :=
      (L.warp.gSlope.high_sub
        (price_pi_iff.mpr fun _ => (L.warp.rich _).price_gSlope _)
        ((L.flight_bent k hp).mapsTo ht)).price.mono (by linarith [(L.rich 0).valid.cost_le])
    refine ((a.sqrt b c).mul (a.inv_of_price_sub c b)).congr fun t _ => ?_
    change (f t).sqrt * (f t)⁻¹ = (f t).sqrt⁻¹
    have e : 0 < f t := L.speed_pos _
    field_simp [e.ne', (K.sqrt_pos.mpr e).ne']
    exact K.sq_sqrt e.le

end Loom

theorem Booth.clk_lifts (h : Booth r w s) : Lifts (clk w) :=
  .mul (.const _) (.sub (.fst (.snd .id)) (h.toLoomBase.quality.theta.lifts.comp
    (lifts_coords.fst.pair lifts_coords.snd.fst) (Set.mapsTo_univ ..)))

theorem Booth.clk_woven (h : Booth r w s) (k : Range e S u) : Woven F S u (clk w) := by
  refine ⟨h.clk_lifts, fun _ hp => ?_⟩
  have q := (hp.coords k).mono (k.b_le w)
  exact (Arc.const _).mul (hp.arc.snd.fst.sub
    ((q.fst.pair q.snd.fst).arc_comp h.toLoomBase.quality.theta))

end

/-!
# Shade support

ADS breact: tracing a marked response to the intended stage wing
and strip. Specialize the WZ mask-support criterion to spool
brightness of the ruling. We use the *shadow* threshold: this
support can be read from an ink sample, and survives width
propagation losslessly as well as descending through aliases.
-/

open DSL ZoomCalc Credit

variable [Request] [Design] [Forecast] [Zoom]
variable {e : Venue} (w : e.Wings)

open SlotAperture Pass Pen
variable (s : Spool) {r : Tray}

def Strip (v : K) (g : K) : WZ.Shade :=
  fun wing z l => wing = w.2 ∧ ShadeLE g (s v z l)

variable {w s} {g c v : K}

namespace Booth

local notation "P" => e.snap (Subtype.val (Prod.fst w)) v

variable [Press] [ArcTheory] (h : Booth r w s)
include h

theorem strip_good : (Strip w s v g).Good P where
  wide := by
    refine ⟨e.y.pen w.1 1, ?_⟩
    intro i a b _ _ z l d
    exact ⟨d.1, h.shade_near (i := 1) d.2 (by rw [sub_self]; exact .zero)
      (by simpa using z.neg) (by simpa using l.neg)⟩
  mate := by
    intro i a b _ _ m z d
    obtain ⟨rfl, d⟩ := d
    exact ⟨rfl, d.trans_le ((h.works.mate m a.z).trans (h.works.periodic v b.l z)).le⟩

omit [Press] [ArcTheory] h in
private theorem gap (w : e.Wings) :
    e.y.pen w.1 1 < (e.y.key w.1).w 44999 := by
  show _ < e.y.pen w.1 44999
  yearprice []

open Pen.Print
variable (api : (e.snap w.1 v).SpotAPI (e.y.key w.1) (e.gear w.1))
include api

theorem on_strip (hg : 0.022 ≤ g) (hc : 0.062 ≤ c)
    {f : Signal} (hf : Occupy w s g c f) {X}
    {i : (staff e.y.menu).Lane} {q : Spot}
    (face : (P).face w.2 q) (flare : ((P).record w.2 i q).flare ≠ 0)
    (ink : f v X ((P).record w.2 i q).take ≠ 0) :
    ShadeLE g (s v q.z q.l) := by
  have bright := (api.badge _ _ _).lit flare
  have d : ShadeLE g (s v ((P).sample w.2 i q).1 ((P).sample w.2 i q).2.1) :=
    (h.occupied hg hc hf (v := v) bright ink).glow
  have a := api.payment (api.face face).lit i
  dsimp only [Snap.sample] at d
  split at d
  · exact d
  · exact h.shade_near (i := 1) d (by rw [sub_self]; exact .zero)
      (by simpa using (a.z0_sub.high (gap w)).neg)
      (by simpa [DSL.Warp.unbend] using (a.l0_sub.high (gap w)).neg)

variable {m : WZ.Slip (staff e.y.menu)} {a : Addr e.y} {f : Item e.y} {X : Credit.Dials}

/-- For a coupon with the addressed ink, coverage implies touch,
given support even just for the slip polarity. -/
theorem touch_covered (hg : 0.022 ≤ g) (hc : 0.062 ≤ c)
    (snap : m.snap = P)
    (wing : a.wing = w.2)
    (ink : m.ink = Item.ink a f v X)
    (hf : ∀ i, Occupy w s g c (f i m.neg))
    {x} (hx : m.covered x) :
    Touch w s g 0.2 v x m.ct := by
  have coat : m.coats (Strip w s v g) := by
    intro j _ i q live _ flare nz
    rw [ink, Item.ink_lane] at nz
    rw [snap] at nz live flare
    split at nz
    case isFalse => exact (nz rfl).elim
    case isTrue z =>
      have := z.2.trans wing
      subst i
      exact ⟨rfl, h.on_strip api hg hc (hf _) live.1 flare nz⟩
  have n := hx _ (by rw [snap]; exact h.strip_good) coat
  rw [snap] at n
  obtain ⟨_, q, face, hit, clk, rfl, shade⟩ := n
  exact ⟨q.z, q.a, hit, clk, shade, face.canvas⟩

end Booth

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ribbon
