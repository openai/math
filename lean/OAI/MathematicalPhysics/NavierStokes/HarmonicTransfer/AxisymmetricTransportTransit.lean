module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.AxisymmetricTransport.Forge.HorizontalSolver
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ConstantHarmonicPackets
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Itin.PhaseAtlasesOnEachLane
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MemoryStatement
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldIntegral
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Data
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MajorantIntegralBudgets
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.VerticalPacketOperators
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Over
import OAI.Analysis.AsymptoticField.Point
import OAI.Analysis.AsymptoticField.Ultrametric
import OAI.Analysis.AsymptoticField.Param
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Segment
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tactic

/-!
# Reference velocities and transport solvers

These implement the basis and retarded contracts in the axisymmetric
iteration. In the short case we need just an axis primitive; in the longer
focusing stage use the retarded estimates of the memory calculus.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.AxisymmetricTransport.Forge

open Analysis.AsymptoticField Packet Memory
open scoped FastPack

variable [Scale]

open Set

/-! ## Real single packets -/

section

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {b : Tile X} {f : X → 𝓡}

variable [Challenge] [Frame X] [Fabric X]

theorem priceReal {V A p} (hf : b.RealFits V f A)
    (h : ∀ x ∈ b.dom, JetBound (Fabric.dirs (whenAt x)) f x (p (whenAt x))) :
    Price (realPkt b f) p :=
  .of_jet hf.single fun x hx => hf.cjet hx (h x hx)

end

variable [Challenge]

/-! ## Reference data -/

theorem origin_le : ‖origin‖ ≤ ‖emissionTimescale‖ := by
  unfold origin
  split
  · tfast
  · exact Time.norm_start.le

namespace Reference

def age (x : TZYQ) : 𝓡 := Frame.t x - origin

section

variable {w : Span} [CellCap w.slab] [Scope w]

theorem jet_age {x} (hx : x ∈ w.slab.qSlab.dom) :
    JetBound (whenAt x).dirQ age x (whenAt x).r := by
  have ht : JetBound (whenAt x).dirQ (⇑Frame.t) x (whenAt x).r := by
    refine ((PositiveOrderJetBound.id (Clock.dirQ_zero _) subset_rfl).clm Frame.t ?_).cjet
      (time_le hx.1.1.1)
    intro v hv
    exact le_trans hv.1.1.1 (by cost_le : (whenAt x).σ⁻¹ ≤ (whenAt x).r)
  exact (ht.sub (JetBound.const origin)).mono (max_le le_rfl (origin_le.trans (by cost_le)))

variable (w)

theorem fits_age : w.slab.qSlab.RealFits w.slab.qSlab.cap age ‖Dawn‖ :=
  .pack subset_rfl
    ((RegularOn.id.clm Frame.t).sub (.const origin))
    (fun _ hx => ((jet_age hx).mono_set (Clock.cap_dirQ _ _)).mono
      (max_le (by tfast) (horizon hx.1.1.1)))

theorem dt_age : dt (realPkt w.slab.qSlab age) = 1 :=
  ((fits_age w).sole.dt).ext .one (TrigonometricField.ext fun x hx => by
    rw [(fits_age w).pd_val _ hx, dirDerivWithin_univ]
    unfold age
    rw [(Frame.t.hasFDerivAt.sub_const origin).fderiv, Frame.t_et, map_one,
      ← Pack.single_zero_one, Pack.single_self, TrigonometricField.one_apply])

end

def rangeV : Set TZYQ :=
  {v | ‖v.2‖ ≤ 1 ∧ (Challenge.goal ≠ .wide → ‖Frame.z v‖ ≤ ‖L0‖)}

theorem range_zero : 0 ∈ rangeV := by simp [rangeV, Real.exp_nonneg]

theorem range_dir (t : 𝓡) : (tick t).dirQ ⊆ rangeV := by
  intro _ hv
  refine ⟨le_trans hv.2 (by tfast : ‖B‖⁻¹ ≤ 1), fun h =>
    le_trans hv.1.1.2 (?_ : (tick t).k⁻¹ ≤ ‖L0‖)⟩
  cases hg : Challenge.goal with
  | wide => contradiction
  | narrow => rw [Short.tick_eq hg]; tfast

variable [Layout] [LayoutBounds] (b : Block) (i : Strip)

def v (x : TZYQ) : 𝓡 := rest b i (Frame.z x) x.2

theorem regular_v : Regular (v b i) := by
  have hd := (LayoutBounds.reg b i).comp
    (RegularOn.id (S := (univ : Set TZYQ))).snd (mapsTo_univ ..)
  unfold v rest
  split_ifs
  · exact hd
  · exact (RegularOn.const _).add ((regular_taper.comp (RegularOn.id.clm Frame.z)
      (mapsTo_univ ..)).mul (hd.sub (.const _)))

theorem jet_v {x : TZYQ} (hq : x.2 ∈ qBand.dom) :
    JetBound rangeV (v b i) x (max ‖U‖ ‖design b i x.2‖) := by
  have hid := PositiveOrderJetBound.id (x := x) range_zero subset_rfl
  have hd := (LayoutBounds.cjet b i hq).comp
    (hid.clm (.snd _ _ _) (fun _ hv => hv.1))
  unfold v rest
  split_ifs with h
  · exact hd.mono (le_max_right ..)
  · have ht := (taper_jet _).comp (hid.clm Frame.z (fun _ hv => hv.2 h))
    exact ((JetBound.const U).add (ht.mul (hd.sub (.const U)))).mono
      (by rw [one_mul, max_comm ‖design b i x.2‖]; exact max_le (le_max_left ..) le_rfl)

variable (w : Span) [CellCap w.slab]

theorem fits_v : w.slab.qSlab.RealFits rangeV (v b i) ‖P‖ :=
  .pack (subset_trans (Clock.cap_dirQ _ _) (range_dir 0))
    ((regular_v b i).mono (subset_univ _))
    (fun _ hx => (jet_v b i hx.2).mono (max_le (by tfast) (Itin.norm_design b i hx.2)))

theorem dz_v : Price (dz (realPkt w.slab.qSlab (v b i))) Clock.vz := by
  have hf := fits_v b i w
  refine ⟨hf.single.dz, fun {x} hx => ?_⟩
  have hp : Pays (.box rangeV x) (realPkt w.slab.qSlab (v b i)) ‖P‖ := by
    rw [hf.sole.single]
    exact .single_zero hx (.box (hf.cjet hx (hf.jet x hx)))
  change Pays (key x) _ ((tick x.1.1.1).vz)
  refine ((hp.pd_cost range_zero (by cost_le : 0 < (tick x.1.1.1).vz / ‖P‖) ?_).mono_box
    range_zero (range_dir _)).mono (by cost_le)
  intro t ht
  refine ⟨by simp [Frame.ez_prod], fun h => ?_⟩
  rw [map_smul, Frame.z_ez, smul_eq_mul, mul_one]
  cases hg : Challenge.goal with
  | wide => contradiction
  | narrow => exact ht.trans (by rw [Short.tick_eq hg]; tfast)

variable [Scope w]

theorem basis : Nonempty (Basis w) := by
  refine ⟨{
    age := realPkt _ age
    cost := priceReal (fits_age w) (fun _ => jet_age)
    dt_age := dt_age w
    dz_age := (fits_age w).pd_zero (fun _ _ _ => by simp [age, Frame.t_ez])
    age_apply := (fits_age w).val
    v := fun b i => realPkt _ (v b i)
    speed := fun b i => priceReal (fits_v b i w) (fun _ hx =>
      ((fits_v b i w).jet _ hx).mono_set (range_dir _))
    slow := ?_
    dt_v := fun b i => (fits_v b i w).pd_zero (fun _ _ _ => by
      simp [v, Frame.et_prod, Frame.z_prod])
    slope := fun b i => dz_v b i w
    v_apply := fun b i => (fits_v b i w).val }⟩
  intro b i hb
  refine priceReal (fits_v b i w) fun _ hx =>
    ((jet_v b i hx.2).mono_set (range_dir _)).mono ?_
  rw [LayoutBounds.design_banked hb, norm_of_mem_qBand hx.2]
  tfast

end Reference

/-! ## Short solves -/

namespace Short

section

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [Frame X] [Fabric X] {b : Tile X}

structure AxisOK (a : Axis b) : Prop where
  time : a.coord = Frame.t
  span : a.span = timeTile.dom
  velocity : a.dir = Frame.et + U • Frame.ez
  width (c) : MapsTo a.coord (Fabric.dirs c) {r | ‖r‖ ≤ c.r}
  move (c t) : ‖t‖ ≤ 1 → MapsTo (a.slideD t) (Fabric.dirs c) (Fabric.dirs c)

namespace AxisOK

variable {a : Axis b} (ha : AxisOK a)

include ha

omit [Challenge] in
theorem start_mem : Time.start ∈ a.span := ha.span.symm ▸ Time.start_mem

variable (hn : Challenge.goal = .narrow) {p : Clock → ℝ} {f : Packet b}

include hn

theorem slide (hf : Price f p) {x} (hx : x ∈ b.dom) {t} (ht : t ∈ uIcc 0 1) :
    JetBound (Fabric.dirs (whenAt x)) (fun y => f 0 (a.slide Time.start t y)) x (p (whenAt x)) := by
  let := b.model; let := b.finite
  have hj := hf.jet ((a.maps_slide ha.start_mem ht).mapsTo hx) 0
  simp only [whenAt, tick_eq hn] at hj ⊢
  apply hj.comp
  rw [a.slide_eq]
  exact ((PositiveOrderJetBound.id (Fabric.zero _) subset_rfl).clm _
    (ha.move _ _ (col_unit_le' ht))).add_const _

theorem pull (hf : Price f p) :
    Price (Pack.map (TrigonometricField.pull (a.maps_set ha.start_mem)) f) p := by
  refine .of_jet (hf.single.map _ (TrigonometricField.pull_star _)) (fun _ hx => ?_)
  refine (ha.slide hn hf hx left_mem_uIcc).congr ?_
  filter_upwards [b.isOpen.mem_nhds hx] with y hy
  rw [Pack.map_apply, TrigonometricField.pull_apply _ _ hy, Axis.slide, zero_mul, add_zero]

omit hn in
private theorem stamp {x} (hx : x ∈ b.dom) :
    JetBound (Fabric.dirs (whenAt x)) (fun y => a.coord y - Time.start) x (whenAt x).r := by
  have hm := a.coord_mem hx
  rw [ha.span] at hm
  let := b.model; let := b.finite
  have hc := (PositiveOrderJetBound.id (x := x)
    (Fabric.zero (whenAt x)) subset_rfl).clm a.coord (ha.width _)
  exact ((hc.cjet ((Time.norm_le hm).trans (by cost_le))).sub (.const _)).mono
    (max_le le_rfl (Time.norm_start.trans_le (by cost_le)))

theorem prim (hf : Price f (fun c => p c / c.r)) :
    Price (Pack.map (a.prim Time.start) f) p := by
  refine .of_jet (hf.single.map _ (a.prim_star ha.start_mem)) (fun x hx => ?_)
  let := b.model; let := b.finite
  have hj := (ha.stamp hx).smul
    (JetBound.ci (f := fun y t => f 0 (a.slide Time.start t y)) (a.reg_slide ha.start_mem _)
      b.isOpen hx (fun _ ht => ha.slide hn hf hx ht))
  rw [sub_zero, norm_one, one_mul, mul_div_cancel₀ _ (Clock.r_pos _).ne'] at hj
  refine hj.congr ?_
  filter_upwards [b.isOpen.mem_nhds hx] with y hy
  rw [Pack.map_apply, a.prim_length ha.start_mem _ hy, a.average_apply _ _ hy]

omit hn [Challenge] in
private theorem pull_zero (g : TrigonometricField b) :
    TrigonometricField.pd a.dir (TrigonometricField.pull (a.maps_set ha.start_mem) g) = 0 := by
  have h := congrArg (TrigonometricField.pd a.dir) (a.prim_pd ha.start_mem g)
  rw [a.pd_prim ha.start_mem, map_sub] at h
  simpa using h.symm

/-- Retarded contract from an axis. -/
theorem retard (L : Packet b → Packet b)
    (hL : ∀ g, L g = dt g + (U : 𝓒) • dz g) :
    Nonempty (Retard L) := by
  refine ⟨{
    go := fun y f =>
      Pack.map (TrigonometricField.pull (a.maps_set ha.start_mem)) y + Pack.map (a.prim Time.start) f
    eqn := ?_
    start := ?_
    price := fun hy hf _ => (ha.pull hn hy).add_same (ha.prim hn hf)
    disc := fun hy hf => (hy.cmap _).add (hf.cmap _) }⟩
  · intro y f
    apply Sync.of_eq
    have h (g) : L g = pd a.dir g := by
      rw [hL, ha.velocity, pd_add_dir, pd_smul_dir, algebraMap_smul]
    rw [h, map_add]
    apply Pack.ext
    intro i
    rw [Pack.add_apply, pd_apply, pd_apply, Pack.map_apply, Pack.map_apply,
      ha.pull_zero, a.pd_prim ha.start_mem, zero_add]
  · intro _ y f i x hx _ ht
    have hs : Time.start = a.coord x := by rw [ha.time]; exact ht.symm
    rw [Pack.add_apply, TrigonometricField.add_apply, Pack.map_apply,
      Pack.map_apply, TrigonometricField.pull_apply _ _ hx,
      a.prim_apply ha.start_mem _ hx, hs, Axis.set_coord]
    simp

end AxisOK
end

section

omit [Challenge]

theorem glide {p q : ℝ} (hp : p ≤ q) {v : TZ} {t : 𝓡} (ht : ‖t‖ ≤ 1)
    (h1 : ‖v.1‖ ≤ p) (h2 : ‖v.2‖ ≤ q) :
    let d := v + (t * v.1 - v.1) • ((1, U) : TZ)
    ‖d.1‖ ≤ p ∧ ‖d.2‖ ≤ q := by
  have hs := um_mul_left ht h1
  have he := um_sub hs h1
  exact ⟨by simpa using hs, um_add h2 (um_smul_right (he.trans hp) (by tfast))⟩

def wall : Axis Span.last.slab where
  coord := Frame.t
  dir := (1, U)
  span := timeTile.dom
  coord_dir := rfl
  ordConnected := Time.ordConnected
  bounded := ⟨‖emissionTimescale‖, fun _ => Time.norm_le⟩
  coord_mem _ hx := hx.1
  dom _ _ _ ht := by
    rw [Span.slab_mem, Prod.fst_add, Prod.smul_fst, Frame.t_base, smul_eq_mul,
      mul_one, add_sub_cancel]
    exact ht
  cap _ hv _ ht := glide le_rfl ht hv.1 hv.2

theorem wall_ok : AxisOK wall where
  time := rfl
  span := rfl
  velocity := by simp [wall, Frame.et_base, Frame.ez_base]
  width c := fun _ hv => le_trans hv.1 (by cost_le : c.σ⁻¹ ≤ c.r)
  move c _ ht := fun _ hv => glide (by cost_le : c.σ⁻¹ ≤ c.k⁻¹) ht hv.1 hv.2

def lane : Axis Span.last.slab.qSlab := (wall.left _).left _

theorem lane_ok : AxisOK lane where
  time := rfl
  span := rfl
  velocity := by
    simp [lane, wall_ok.velocity, Frame.et_prod, Frame.ez_prod]
  width c := fun _ hv => wall_ok.width c hv.1.1
  move c t ht := by
    intro v hv
    change ((wall.slideD t v.1.1 ∈ c.dir ∧
      ‖v.1.2 + (t * v.1.1.1 - v.1.1.1) • (0 : 𝓡)‖ ≤ ‖P‖⁻¹) ∧
      ‖v.2 + (t * v.1.1.1 - v.1.1.1) • (0 : 𝓡)‖ ≤ ‖B‖⁻¹)
    rw [smul_zero, add_zero, add_zero]
    exact ⟨⟨wall_ok.move _ _ ht hv.1.1, hv.1.2⟩, hv.2⟩

end

theorem fleet (hn : Challenge.goal = .narrow) [Layout] (a : Basis Span.last) :
    Nonempty (Fleet a) := by
  let u : Span.last.slab.Qpkt := (U : 𝓒) • 1
  obtain ⟨r⟩ := wall_ok.retard hn _ (fun _ => rfl)
  obtain ⟨s⟩ := lane_ok.retard hn (fun f => dt f + u * dz f)
    (fun _ => by unfold u; rw [smul_mul_assoc, one_mul])
  refine ⟨⟨fun _ _ => u, r, fun _ _ => s, fun b i =>
    ((a.speed b i).sub (Price.one.csmul U)).mono_at (fun _ _ => ?_)⟩⟩
  rw [whenAt, tick_eq hn]
  tfast

end Short

/-! ## Longer focusing: memory operators -/

namespace Extended

open Nom (win)

section

omit [Challenge]

private theorem past {s t : 𝓡} (ht : t ∈ win.tile.dom) (hs : s ∈ uIcc win.lo t) :
    s ∈ win.tile.dom :=
  win.ordConnected.uIcc_subset win.lo_mem ht hs

private theorem ramp : Sync live win.ramp (1 : Packet win.slab) := by
  classical
  intro i x hx _ ht
  have h : win.fade x.1 = 1 := (covers ht).2
  by_cases hi : 0 = i
  · subst i
    rw [Span.ramp, Pack.single_self, win.rampFld_apply hx, h, map_one, Pack.one_apply,
      ite_eq_left rfl, TrigonometricField.one_apply]
  rw [Span.ramp, Pack.single_of_ne (Ne.symm hi), Pack.one_apply, ite_eq_right hi]

private theorem lift_ramp :
    Sync live (liftQ (liftY win.ramp)) (1 : win.slab.Qpkt) := by
  rw [← liftQ_one, ← liftY_one]
  exact ramp.liftY.liftQ

end

variable (hw : Challenge.goal = .wide)
include hw

theorem key_eq (x : TZ) : key x = chart.box x :=
  congrArg (Key.box · x) (dir hw x)

theorem keyY_eq (x : TZY) : key x = chart.boxY x :=
  congrArg (Key.box · x) (dirY hw x)

theorem keyQ_eq (x : TZYQ) : key x = chart.boxQ x :=
  congrArg (Key.box · x) (dirQ hw x)

private theorem budget {g t} (ht : t ∈ win.tile.dom) (hp : 0 ≤ g (tick t)) (hg : Rises g) :
    Budget win.lo t (fun s => g (tick s) / (tick s).r) (g (tick t)) := by
  refine Budget.decay 0 _ chart.base_pos hp fun s hs => ?_
  rw [sub_zero, max_comm, ← show (tick s).r = max ‖s‖ chart.base from r hw s,
    mul_div_cancel₀ _ (Clock.r_pos _).ne']
  let := extended_scope hw
  exact hg _ _ (flow ht hs)

variable [Retarded]

private theorem wall : Nonempty (Retard (fun f : Packet win.slab => dt f + (U : 𝓒) • dz f)) := by
  have hu : ‖U‖ ≤ 1 := by tfast
  refine ⟨{
    go := fun _ f => win.roll U f
    eqn := fun _ f => ?_
    start := fun hn => by rw [hw] at hn; contradiction
    disc := fun _ hf => hf.cmap _
    price := ?_ }⟩
  · rw [algebraMap_smul, win.free_roll hu]
    exact (ramp.mul .refl).left (.of_eq (one_mul _))
  · intro y f g hy hf hg
    refine ⟨⟨?_, hf.single.sole.map (win.rollFld U)⟩, fun {x} hx => ?_⟩
    · rw [win.star_roll hu, hf.single.real]
    rw [key_eq hw]
    refine win.pays_roll hu time_ok ?_ (budget hw hx.1 (hy.nonneg hx) hg)
    intro s hs
    rw [← key_eq hw]
    exact hf.pays (x := ray U x s) (win.slab_mem.mpr (past hx.1 hs))

variable [Differential]

private theorem lane (a : Atlas) (ha : a.stripe = ∅) :
    Nonempty (Retard (fun f : win.slab.Qpkt => dt f + a.proto * dz f)) := by
  refine ⟨{
    go := fun _ f => win.rollQ a f
    eqn := fun _ f => ?_
    start := fun hn => by rw [hw] at hn; contradiction
    disc := fun _ hf => hf.cmap _
    price := ?_ }⟩
  · rw [← a.free_eq, win.free_rollQ small]
    exact (lift_ramp.mul .refl).left (.of_eq (one_mul _))
  · intro y f g hy hf hg
    refine ⟨⟨?_, hf.single.sole.map (win.rollQFld a)⟩, fun {x} hx => ?_⟩
    · rw [win.star_rollQ small, hf.single.real]
    rw [keyQ_eq hw]
    refine Pays.off_stripe (a := a) ?_ (by simp [ha])
    refine win.pays_rollQ small time_ok ?_ (budget hw hx.1.1.1 (hy.nonneg hx) hg)
    intro s hs
    apply Pays.to_mem
    rw [← keyQ_eq hw]
    exact hf.pays (x := a.ray x s) ⟨⟨win.slab_mem.mpr (past hx.1.1.1 hs), hx.1.2⟩, hx.2⟩

variable [Layout] [LayoutBounds]

omit hw [Retarded] [Differential] in
private def clear (b : Block) (i : Strip) : Atlas :=
  { Itin.cyl b i with
    stripe := ∅
    heat := fun _ _ => False
    interior := empty_subset _
    affine := fun _ h => h.elim
    heated := False.elim
    low := fun _ _ _ => False.elim }

omit [Retarded] [Differential] in
private theorem proto_eq (a : Basis win) (b i) :
    a.v b i = (clear b i).proto := by
  rw [Atlas.proto, (a.speed b i).single.sole.single]
  refine congrArg _ (TrigonometricField.ext fun _ hx => ?_)
  rw [a.v_apply _ _ hx, rest, ite_eq_left hw, Atlas.protoFld_apply _ hx]
  rfl

theorem fleet (a : Basis win) : Nonempty (Fleet a) := by
  refine ⟨⟨fun b i => (clear b i).proto,
    (wall hw).some, fun b i => (lane hw _ rfl).some, ?_⟩⟩
  intro b i
  rw [proto_eq hw a, sub_self]
  exact Price.zero.mono fun _ => by cost_le

end Extended
end HarmonicTransfer.AxisymmetricTransport.Forge

end

end OAI.MathematicalPhysics.NavierStokes
