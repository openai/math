module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.WindowsAndMomentsInQuietIteration
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Sync
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LowRatesAndSpan
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MoreOnQuietSolution
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.StateSync
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Over
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.GratingSpectrumStatement
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tactic

/-!
# Equations on interior windows

We solved for the bed on the large tile. Here we transfer to shorter
intervals (`Cut.law`, `exists_cut`). The equations of motion were
imposed on the interior and become global. In particular we include
both vacuum operations and vertical integrations (whether nominal
or actual cell convention).
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField Memory Set
open scoped FastPack

variable [Scale]

namespace Packet.Sync

open AxisymmetricTransport AxisymmetricTransport.Forge

section Restrict

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X]
  {a b : Tile X} {f g : Packet a} {f' g' : Packet b}
  (hf : Sync univ f f')

include hf

theorem of_sync {s} (sub : b.dom ⊆ a.dom) (hs : MapsTo Frame.t b.dom s)
    (hg : Sync univ g g') (h : Sync s f g) : f' = g' :=
  ((hf.symm.mono (subset_univ s)).trans (h.left (hg.mono (subset_univ s)))
    (fun _ hx _ _ => sub hx)).eq hs

theorem of_common {c : Tile X} {f'' : Packet c} (sub : b.dom ⊆ a.dom) (h : Sync univ f f'') :
    Sync univ f' f'' :=
  hf.symm.trans h (fun _ hx _ _ => sub hx)

theorem transfer (sub : b.dom ⊆ a.dom) (hg : Sync univ g g') (h : f = g) : f' = g' :=
  (hf.of_common sub (h ▸ hg)).eq_of_univ

omit hf in
theorem on (hn : Sync univ f f') (sub : b.dom ⊆ a.dom) {x} (hx : x ∈ b.dom) (i) :
    f' i x = f i x :=
  (hn i x (sub hx) hx trivial).symm

theorem norm (sub : b.dom ⊆ a.dom) : ‖f'‖ ≤ ‖f‖ := by
  refine Pack.norm_le fun i => TrigonometricField.norm_le fun x hx => ?_
  rw [hf.on sub hx]
  exact (TrigonometricField.norm_apply_le _ _).trans (Pack.norm_apply_le _ _)

theorem single (sub : b.dom ⊆ a.dom) (h : Single f) : Single f' where
  real := hf.star.transfer sub hf h.real
  sole i hi := TrigonometricField.ext fun x hx => (hf.on sub hx i).trans (by rw [h.sole _ hi]; rfl)

theorem pays {k m} (hx : k.x ∈ b.dom) (h : Pays k f m) : Pays k f' m :=
  ⟨hx, fun i => (h.sees i).congr
    (Filter.EventuallyEq.rfl.mul ((hf.symm i).eventuallyEq isOpen_univ hx h.mem trivial))⟩

theorem price [Challenge] [Fabric X] {p} (sub : b.dom ⊆ a.dom)
    (h : Price f p) : Price f' p :=
  ⟨hf.single sub h.single, fun hx => hf.pays hx (h.pays (sub hx))⟩

end Restrict

variable {s : Set 𝓡}

section Column

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X]
  {a a' : Tile X} [CellCap a] [CellCap a']

theorem bed_lift {f : Packet a} {g : Packet a'} (h : Sync s f g) (b i) :
    Sync s (liftV f b i) (liftV g b i) := by
  rw [liftV_apply, liftV_apply]
  exact h.liftY.liftQ

variable {f : a.Vol} {g : a'.Vol} (h : ∀ b i, Sync s (f b i) (g b i))
include h

theorem cells (b) : Sync s (cells f b) (cells g b) := by
  rw [cells_apply, cells_apply]
  exact .totalQ (h b)

variable [Challenge]

theorem bed_total : Sync s (total f) (total g) := by
  cases hw : Challenge.goal
  · rw [total_narrow hw, total_narrow hw]
    exact .totalV h
  · rw [total_wide hw, total_wide hw]
    exact .totalY (cells h)

theorem column (b i) : Sync s (column f b i) (column g b i) := by
  cases hw : Challenge.goal
  · rw [column_narrow hw, column_narrow hw]
    exact .mount h b i
  · rw [column_wide hw, column_wide hw, continuum_apply, continuum_apply]
    exact (startY (cells h) b).liftQ

end Column

section Vacuum

variable {τ σ : Tile 𝓡} {y f : ExteriorPotential.Sheet τ} {z g : ExteriorPotential.Sheet σ}

theorem valid (h : Sync univ y z) (sub : (σ.prod zTile).dom ⊆ (τ.prod zTile).dom)
    (hy : ExteriorPotential.Valid y) : ExteriorPotential.Valid z :=
  ((h.sub half).norm sub).trans hy

variable [Vacuum] [ExteriorPotential.SliceAPI] [FrameCap (τ.prod zTile)] [FrameCap (σ.prod zTile)]
  (hy : Sync s y z) (hf : Sync s f g)
  (vy : ExteriorPotential.Valid y) (vz : ExteriorPotential.Valid z) (hs : IsOpen s) (e : Side)

include hy hf vy vz hs

theorem vac_bern : Sync s (ExteriorPotential.bern e y f) (ExteriorPotential.bern e z g) :=
  hy.bernTerm (hy.vel hf vy vz e) hs

theorem vac_pressure [ExteriorPotential.Global] :
    Sync s (ExteriorPotential.pressure e y f) (ExteriorPotential.pressure e z g) := by
  rw [ExteriorPotential.pressure_eq, ExteriorPotential.pressure_eq]
  have p := hy.pot hf vy vz e
  exact (p.labC hs).neg.add (hy.vac_bern hf vy vz hs e).red

end Vacuum
end Packet.Sync

namespace AxisymmetricTransport.Forge

open Packet

variable {w v : Span} [CellCap w.slab] [CellCap v.slab]

/-- Restricted quiet sheet. -/
structure Cut (d : Sheet w.tile) (e : Sheet v.tile) : Prop extends d.Sync univ e where
  sub : v.tile.dom ⊆ w.tile.dom
  live : v.tile.dom ⊆ live

namespace Cut

variable {d : Sheet w.tile} {e : Sheet v.tile} (h : Cut d e)

theorem self (hl : w.tile.dom ⊆ Forge.live) : Cut d d where
  sub := .rfl
  live := hl
  toSync := by constructor <;> intros <;> exact .refl

include h

theorem base : v.slab.dom ⊆ w.slab.dom := prod_mono h.sub Subset.rfl

theorem lane : v.slab.qSlab.dom ⊆ w.slab.qSlab.dom :=
  prod_mono (prod_mono h.base Subset.rfl) Subset.rfl

theorem lives : MapsTo Frame.t v.slab.dom Forge.live := fun _ hx => h.live hx.1

theorem lives_lane : MapsTo Frame.t v.slab.qSlab.dom Forge.live := fun _ hx => h.lives hx.1.1

theorem common {v' : Span} [CellCap v'.slab] {e' : Sheet v'.tile} (k : Cut d e') :
    e.Sync univ e' where
  iY := h.iY.of_common h.base k.iY
  oY := h.oY.of_common h.base k.oY
  iF := h.iF.of_common h.base k.iF
  oF := h.oF.of_common h.base k.oF
  ip := h.ip.of_common h.base k.ip
  op := h.op.of_common h.base k.op
  jump := h.jump.of_common h.base k.jump
  Y b i := (h.Y b i).of_common h.lane (k.Y b i)
  p b i := (h.p b i).of_common h.lane (k.p b i)
  u b i := (h.u b i).of_common h.lane (k.u b i)
  m b i := (h.m b i).of_common h.lane (k.m b i)
  del b i := (h.del b i).of_common h.lane (k.del b i)
  shift b i := (h.shift b i).of_common h.lane (k.shift b i)
  v0 b i := (h.v0 b i).of_common h.lane (k.v0 b i)
  masked b i := (h.masked b i).of_common h.lane (k.masked b i)

theorem good (hd : d.Good) : e.Good where
  single_iY := h.iY.single h.base hd.single_iY
  single_oY := h.oY.single h.base hd.single_oY
  single_iF := h.iF.single h.base hd.single_iF
  single_oF := h.oF.single h.base hd.single_oF
  single_ip := h.ip.single h.base hd.single_ip
  single_op := h.op.single h.base hd.single_op
  single_jump := h.jump.single h.base hd.single_jump
  single_Y b i := (h.Y b i).single h.lane (hd.single_Y b i)
  single_p b i := (h.p b i).single h.lane (hd.single_p b i)
  single_u b i := (h.u b i).single h.lane (hd.single_u b i)
  single_m b i := (h.m b i).single h.lane (hd.single_m b i)
  single_del b i := (h.del b i).single h.lane (hd.single_del b i)
  single_shift b i := (h.shift b i).single h.lane (hd.single_shift b i)
  single_v0 b i := (h.v0 b i).single h.lane (hd.single_v0 b i)
  single_masked b i := (h.masked b i).single h.lane (hd.single_masked b i)
  valid_iY := h.iY.valid h.base hd.valid_iY
  valid_oY := h.oY.valid h.base hd.valid_oY
  norm_Y b i :=
    (((Sync.ofNat 2).mul (h.Y b i)).sub .one).norm h.lane |>.trans_lt (hd.norm_Y b i)

theorem D (b i) {f : w.slab.Qpkt} {g : v.slab.Qpkt} (hf : Sync univ f g) :
    Sync univ (d.D b i f) (e.D b i g) :=
  (hf.dt isOpen_univ).add ((h.u b i).mul hf.dz)

theorem rr (hd : d.Good) (b i) : Sync univ (d.rr b i) (e.rr b i) := by
  have hy := h.D b i (h.Y b i)
  have hi := ((Sync.ofNat 2).mul (h.Y b i)).inverse (hd.unit_Y b i) ((h.good hd).unit_Y b i)
  exact ((h.D b i hy).mul hi).sub ((hy.mul hi).pow 2)

theorem g (hd : d.Good) (b i) : Sync univ (d.g b i) (e.g b i) :=
  ((h.m b i).mul (h.rr hd b i)).neg

variable [Challenge]

theorem N : Sync univ d.N e.N := .bed_total h.m

theorem J : Sync univ d.J e.J := .bed_total fun b i => (h.m b i).mul (h.u b i)

theorem G (hd : d.Good) : Sync univ d.G e.G := .bed_total (h.g hd)

theorem geometry [Vacuum] [ExteriorPotential.Global]
    [ExteriorPotential.SliceAPI] (hd : d.Good) (hg : d.Geometry) :
    e.Geometry where
  oY_eq := h.oY.transfer h.base (h.iY.add h.N) hg.oY_eq
  Y_eq := by
    funext b i
    exact (h.Y b i).transfer h.lane
      ((h.iY.bed_lift b i).add (Sync.column h.m b i)) (congrFun (congrFun hg.Y_eq b) i)
  oF_eq := h.oF.transfer h.base (h.iF.sub (h.J.sub (h.N.smul (U : 𝓒)))) hg.oF_eq
  ip_eq := h.ip.transfer h.base
    (h.iY.vac_pressure h.iF hd.valid_iY (h.good hd).valid_iY isOpen_univ .inner) hg.ip_eq
  op_eq := h.op.transfer h.base
    (h.oY.vac_pressure h.oF hd.valid_oY (h.good hd).valid_oY isOpen_univ .outer) hg.op_eq
  p_eq b i := (h.p b i).transfer h.lane
    ((h.ip.bed_lift b i).add (Sync.column (h.g hd) b i).red) (hg.p_eq b i)
  red_jump := h.jump.red.transfer h.base
    ((h.oY.pot h.oF hd.valid_oY (h.good hd).valid_oY .outer).sub
      (h.iY.pot h.iF hd.valid_iY (h.good hd).valid_iY .inner)) hg.red_jump

variable [Layout] [KPop] [DPop] [PadPop]

theorem spec (hd : d.Spec) : e.Spec where
  v0_apply b i _ hx := by
    rw [(h.v0 b i).on h.lane hx, hd.v0_apply b i (h.lane hx)]
  shift_apply b i _ hx := by
    rw [(h.v0 b i).on h.lane hx, (h.del b i).on h.lane hx, (h.shift b i).on h.lane hx]
    exact hd.shift_apply b i (h.lane hx)
  masked_apply b i _ hx := by
    rw [(h.masked b i).on h.lane hx, (h.shift b i).on h.lane hx,
      (h.shift b i).dz.on h.lane hx]
    exact hd.masked_apply b i (h.lane hx)
  m_apply b i _ hx := by
    rw [(h.masked b i).on h.lane hx, (h.m b i).on h.lane hx]
    exact hd.m_apply b i (h.lane hx)

variable [Vacuum] {a : Basis w} (hd : Forged a d)
include hd

theorem kin_i : red e.iF = dt e.iY + (U : 𝓒) • dz e.iY :=
  h.iF.red.of_sync h.base h.lives (h.iY.labC isOpen_univ) hd.kin.symm

theorem axial (b i) :
    e.D b i (e.u b i) + e.p b i + e.rr b i * dz (e.Y b i) = 0 :=
  (((h.D b i (h.u b i)).add (h.p b i)).add
    ((h.rr hd.good b i).mul (h.Y b i).dz)).of_sync h.lane h.lives_lane .zero
      (hd.axial b i)

theorem shift_eq (b i) : e.D b i (e.shift b i) = -e.u b i :=
  (h.D b i (h.shift b i)).of_sync h.lane h.lives_lane (h.u b i).neg (hd.label b i)

theorem jump_eq [ExteriorPotential.SliceAPI] :
    dt e.jump + (U : 𝓒) • dz e.jump =
      ExteriorPotential.bern .outer e.oY e.oF - ExteriorPotential.bern .inner e.iY e.iF - e.G := by
  have he := h.good hd.good
  have hi := h.iY.vac_bern h.iF hd.good.valid_iY he.valid_iY isOpen_univ .inner
  have ho := h.oY.vac_bern h.oF hd.good.valid_oY he.valid_oY isOpen_univ .outer
  exact (h.jump.labC isOpen_univ).of_sync h.base h.lives ((ho.sub hi).sub (h.G hd.good)) hd.gap

end Cut

/-! ## Recover all quiet equations -/

section

variable [Challenge] [Layout] [KPop] [DPop] [PadPop]
  {e : Sheet v.tile}

private theorem dye_eqn (hg : e.Good) (hs : e.Spec) (b i)
    (he : e.D b i (e.shift b i) = -e.u b i)
    (A : 𝓡 → 𝓡 → 𝓒) {f : v.slab.Qpkt}
    (hf : Single f)
    (h : ∀ x ∈ v.slab.qSlab.dom, f 0 x = A x.1.2 x.2 * e.masked b i 0 x) :
    dt f + dz (f * e.u b i) = 0 := by
  rw [mul_comm]
  apply GratingSpectrum.along_lane (hg.single_u b i) he
  intro j x hx
  obtain rfl | hj := eq_or_ne j 0
  · refine ⟨fun s => A x.1.2 x.2 * window b i x.2 s, ?_, ?_⟩
    · exact (differentiable_const _).mul
        (differentiableOn_univ.mp (regular_window b i (norm_of_mem_qBand hx.2)).ofReal.diff)
    filter_upwards [v.slab.qSlab.isOpen.mem_nhds hx] with y hy hy₁ hy₂
    rw [h y hy, hs.masked_apply b i hy, hy₁, hy₂]
    ring
  · refine ⟨fun _ => 0, differentiable_const _, ?_⟩
    filter_upwards with y _ _
    rw [hf.sole j hj, mul_zero]
    rfl

variable [Vacuum] [ExteriorPotential.Global] [ExteriorPotential.SliceAPI]
  {a : Basis w} {d : Sheet w.tile}

/-- All quiet equations hold on the shorter slab. -/
theorem Cut.law (h : Cut d e) (hd : Forged a d) : e.Law := by
  have hg := h.good hd.good
  have hs := h.spec hd.spec
  have hgeo := h.geometry hd.good hd.toGeometry
  have hc (b i) := dye_eqn hg hs b i (h.shift_eq hd b i)
    (fun y q => amplitude b i y q) (hg.single_m b i) (fun _ => hs.m_apply b i)
  exact
    { toGood := hg
      toGeometry := hgeo
      kin_i := h.kin_i hd
      kin_o := hgeo.prove_kin_o hg (Sheet.continuity_total hc) (h.kin_i hd)
      compat := hgeo.prove_compat (h.jump_eq hd)
      jump_eq := h.jump_eq hd
      continuity := hc
      axial := h.axial hd
      shift_eq := h.shift_eq hd
      masked_eq := fun b i => dye_eqn hg hs b i (h.shift_eq hd b i)
        (fun _ _ => 1) (hg.single_masked b i) (fun _ _ => (one_mul _).symm) }

end

/-! ## Existence on shorter intervals -/

/-
Most fields restrict directly (cap containment). For E lane variables
we may need a larger allowance in q than on Pre. Since E times are
recent, we can pay this larger allowance, even for the windowed masses.
-/
section

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {a b : Tile X}

open Classical in
private def trim (f : Packet a) : Packet b :=
  if h : b.Fits (f 0) then Pack.single 0 (TrigonometricField.of _ h) else 0

variable [Frame X] {f : Packet a} (sub : b.dom ⊆ a.dom)

include sub

private theorem trim_sync (hf : Single f) {m}
    (h : ∀ x ∈ b.dom, JetBound b.cap (f 0) x m) :
    Sync univ f (trim f : Packet b) := by
  have fits : b.Fits (f 0) := ⟨(f 0).reg.mono sub, m, h⟩
  rw [trim, dite_eq_left fits]
  intro i x _ hx _
  obtain rfl | hi := eq_or_ne i 0
  · simp [TrigonometricField.of_apply _ fits hx]
  · simp [hi, hf.sole i hi]

private theorem trim_small (cap : b.cap ⊆ a.cap) (hf : Single f) :
    Sync univ f (trim f : Packet b) :=
  trim_sync sub hf fun _ hx => ((f 0).jet (sub hx)).mono_set cap

end

variable [Challenge]

private theorem trim_lane (sub : v.slab.qSlab.dom ⊆ w.slab.qSlab.dom)
    (cap : v.slab.qSlab.cap ⊆ w.slab.qSlab.cap ∨ (∀ t ∈ v.tile.dom, Recent (tick t)))
    {f : w.slab.Qpkt} (hf : Single f) {m}
    (h : ∀ x ∈ w.slab.qSlab.dom, Recent (whenAt x) → JetBound (whenAt x).dirQ (f 0) x m) :
    Sync univ f (trim f : v.slab.Qpkt) := by
  rcases cap with hc|hl
  · exact trim_small sub hc hf
  · exact trim_sync sub hf fun _ hx =>
      (h _ (sub hx) (hl _ hx.1.1.1)).mono_set (Clock.cap_dirQ _ v)

variable [Layout] [LayoutBounds] [KPop] [DPop] [PadPop]
  [Scope w] {d : Sheet w.tile} {a : Basis w}

theorem Primed.mask_jet (hd : Primed a d) (b i) {x}
    (hx : x ∈ w.slab.qSlab.dom) (hl : Recent (whenAt x)) :
    JetBound (whenAt x).dirQ (d.masked b i 0) x 1 :=
  ((hd.loaded b i).h_recent hx hl).mono (norm_paint ..)

variable [FilmPopBounds]

theorem Primed.m_jet (hd : Primed a d) (b i) {x}
    (hx : x ∈ w.slab.qSlab.dom) (hl : Recent (whenAt x)) :
    JetBound (whenAt x).dirQ (d.m b i 0) x 1 :=
  ((hd.loaded b i).m_recent hx hl).mono ((wash_le ..).trans (amp_le _ _ hx.1.2))

theorem exists_cut (hd : Prices a d)
    (sub : live ⊆ w.tile.dom) (hv : v.tile.dom ⊆ live)
    (cap : v.slab.qSlab.cap ⊆ w.slab.qSlab.cap ∨ (∀ t ∈ v.tile.dom, Recent (tick t))) :
    ∃ e : Sheet v.tile, Cut d e := by
  replace sub := hv.trans sub
  have base : v.slab.dom ⊆ w.slab.dom := prod_mono sub Subset.rfl
  have lane : v.slab.qSlab.dom ⊆ w.slab.qSlab.dom :=
    prod_mono (prod_mono base Subset.rfl) Subset.rfl
  have lane' {p} {f : w.slab.Qpkt} (hf : Price f p)
      (hp : ∀ c, Recent c → p c ≤ ‖Dawn‖) :
      Sync univ f (trim f : v.slab.Qpkt) :=
    trim_lane lane cap hf.single fun _ hx hl => (hf.jet hx 0).mono (hp _ hl)
  refine ⟨{
    iY := trim d.iY
    oY := trim d.oY
    iF := trim d.iF
    oF := trim d.oF
    ip := trim d.ip
    op := trim d.op
    jump := trim d.jump
    Y b i := trim (d.Y b i)
    p b i := trim (d.p b i)
    u b i := trim (d.u b i)
    m b i := trim (d.m b i)
    del b i := trim (d.del b i)
    shift b i := trim (d.shift b i)
    v0 b i := trim (d.v0 b i)
    masked b i := trim (d.masked b i)
  }, ⟨?_, sub, hv⟩⟩
  have hg := hd.good
  exact {
    iY := trim_small base Subset.rfl hg.single_iY
    oY := trim_small base Subset.rfl hg.single_oY
    iF := trim_small base Subset.rfl hg.single_iF
    oF := trim_small base Subset.rfl hg.single_oF
    ip := trim_small base Subset.rfl hg.single_ip
    op := trim_small base Subset.rfl hg.single_op
    jump := trim_small base Subset.rfl hg.single_jump
    Y b i := lane' (hd.Y b i) fun _ _ => by cost_le
    p b i := lane' (hd.pressure b i) fun _ _ => by cost_le
    u b i := lane' (hd.u b i) fun _ _ => by cost_le
    m b i := trim_lane lane cap (hg.single_m b i) fun _ => hd.m_jet b i
    del b i := lane' (hd.offset b i) fun _ _ => by cost_le
    shift b i := lane' (hd.shift b i) fun _ hl => by cost_le [hl]
    v0 b i := lane' (hd.v0 b i) fun _ _ => by cost_le
    masked b i := trim_lane lane cap (hg.single_masked b i) fun _ => hd.mask_jet b i
  }

end AxisymmetricTransport.Forge
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
