module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CylinderEvolution.Dynamics
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.Vacuum
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ConstantHarmonicPackets
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EmissionCurve.Surface
import OAI.Analysis.AsymptoticField.Derivative
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldBasic

/-!
# Calendar

Fixed time cutoffs, retiming the inherited vacuum fields
and transporting their charges.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

-- Internal lemmas in a common ambient configuration.

@[expose] public noncomputable section
namespace HarmonicTransfer.CylinderEvolution
open Analysis.AsymptoticField Memory FiberEquations
open scoped FastPack FastFlight

variable [Scale] [Params] [FarApart]

/-!
## Masking the launch data

Layer budgets needn't hold for the arbitrary extensions given in
the launch. We obtain global budgets after masking; the mask is 1
on the patch we keep, and zero (even as a germ) elsewhere off the
launch patch.
-/

open Filter Topology

abbrev keep := before hold

def ticker (f : 𝓡 → 𝓡) : Base :=
  realPkt win.slab (fun x => f x.1)

namespace Ticker
abbrev window := {v : 𝓡 | ‖v‖ ≤ ‖duration‖}

theorem cap_mem {x} (hx : x ∈ win.slab.cap) : x.1 ∈ window :=
  (show ‖x.1‖ ≤ ‖K‖⁻¹ from hx.1).trans (by trop [])

structure Nice (f : 𝓡 → 𝓡) : Prop where
  reg : Regular f
  jet {t} : ‖t‖ ≤ ‖duration‖ → JetBound window f t 1

omit [FarApart] in
theorem veilNice : Nice dimmer.fade := ⟨dimmer.regular_fade, fun _ => dimmer.jet_fade _⟩
omit [FarApart] in
theorem speedNice : Nice suppression.speed :=
    ⟨suppression.regular_speed, fun h => suppression.jet_speed h⟩

variable [EmissionCurve] [EmissionCurve.Props]

namespace Nice
variable {f} (h : Nice f)
include h

omit [EmissionCurve] [EmissionCurve.Props] in
private theorem curve {x} {D : Set TZ} (hx : x ∈ whole)
    (mem : ∀ v ∈ D, v.1 ∈ window) :
    JetBound D (fun y => f y.1) x 1 :=
  (h.jet (upper_x hx)).comp_linear (x := x) (.fst ..) fun _ hv => mem _ hv

omit [EmissionCurve] [EmissionCurve.Props] in
private theorem pack : Packet.OfReal (ticker f) (fun x => f x.1) :=
  .pack ⟨(h.reg.after RegularOn.id.fst).ofReal, 1,
    fun _ hx => (h.curve hx (fun _ => cap_mem)).ofReal⟩

omit [EmissionCurve] [EmissionCurve.Props] in
theorem ev {x} (hx : x ∈ whole) : page.ev x (ticker f) = Pack.single 0 (f x.1 : 𝓒) :=
  h.pack.ev hx

theorem plain : Plain (ticker f) (fun _ => 1) where
  real := h.pack.real
  periodic := h.pack.periodic (by simp [Frame.ez_base])
  pays {x} hx := by
    rw [h.pack.sole.single]
    refine Packet.Pays.single_zero hx (.box (h.pack.cjet hx (h.curve hx ?_)))
    intro v hv
    rw [Chart.dir, chart_τ hx.1, inv_inv] at hv
    exact (show ‖v.1‖ ≤ stretch x.1 from hv.1).trans (by trop [limits_ok hx, upper_x hx])

end Nice
end Ticker

abbrev mask := ticker dimmer.fade

namespace Mask

variable [EmissionCurve] [EmissionCurve.Props]

theorem plain : Plain mask (fun _ => 1) := Ticker.veilNice.plain

omit [EmissionCurve] [EmissionCurve.Props] in
theorem zero {x} (hx : x ∈ whole) (ht : dim < x.1) : page.ev x mask = 0 := by
  rw [Ticker.veilNice.ev hx, dimmer.fade_zero ht.le, map_zero, Pack.single_zero]

omit [EmissionCurve] [EmissionCurve.Props] in
theorem one {x} (hx : x ∈ keep) : page.ev x mask = 1 := by
  rw [Ticker.veilNice.ev hx.1, dimmer_one hx.2.le, map_one]
  rfl

variable [PagesTheory]

variable [Layout] [LayoutBounds] [Differential]

theorem layer {f a} (h : Aboard launchPatch f a) (n : ∀ x, 0 ≤ a x) :
    Aboard whole (page.lift mask * f) a := by
  have m : Aboard whole (page.lift mask) (fun _ => 1) := plain.lift
  refine ⟨by rw [star_mul', m.real, h.real],
    fun b i => (m.periodic b i).mul (h.periodic b i), ?_⟩
  intro s u
  rcases lt_or_ge s.pos.1 covered with lt | ge
  · exact ((m.pays u).mul (h.pays (s := s) ⟨⟨u.1, lt⟩, u.2⟩)).mono (one_mul _).le
  · refine ((Packet.Pays.zero u.2).mono (n _)).congr (fun l => ?_)
    have e : ∀ᶠ x in 𝓝 s.coord, dim < x.1.1.1 :=
      continuous_fst.fst.fst.continuousAt.eventually (lt_mem_nhds (dim_lt_covered.trans_le ge))
    filter_upwards [e, win.slab.qSlab.isOpen.mem_nhds u.2] with x ht hx
    have z := (page.lev_lift mask s.b s.i hx.1.1 hx.1.2 hx.2).trans (zero hx.1.1 ht)
    -- evaluate product at this lane point
    suffices page.lev x.1.1 s.b s.i x.1.2 x.2
      (page.lift mask * f) = 0 from congrArg (fun k => k l) this
    rw [map_mul, z, zero_mul]

end Mask

/-!
## Retiming

Maps and pullbacks.
-/

open Column Set

namespace Rewind

abbrev τ (x : TZ) : TZ := (zeta x.1, x.2)
abbrev ζ (x : TZ × 𝓡) := (τ x.1, x.2)

theorem lands : MapsTo τ whole keep :=
  fun _ hx => ⟨⟨zeta_mem hx.1, hx.2⟩, zeta_lt_hold _⟩

theorem still {x} (hx : x ∈ overlapPatch) : τ x = x :=
  Prod.ext (zeta_overlap hx.2.le) rfl

section
variable [EmissionCurve] [EmissionCurve.Props] {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] {P : Set X} {f : X → TZ} {x : X}

private abbrev close (r : ℝ) := {v : 𝓡 | ‖v‖ ≤ r}

omit [EmissionCurve] [EmissionCurve.Props] in
private theorem after {r} {S} (h : PositiveOrderJetBound P f x (close r ×ˢ S))
    (hx : f x ∈ whole) (hr : r ≤ ‖duration‖) :
    PositiveOrderJetBound P (fun y => τ (f y)) x (close r ×ˢ S) :=
  ((suppression.map (upper_x hx) hr).comp (f := fun y => (f y).1) h.fst (fun v hv w hw =>
    (IsUltrametricDist.norm_add_le_max v w).trans (max_le hv hw))).prod h.snd

private theorem dir (h : PositiveOrderJetBound P f x (chart.dir (f x))) (hx : f x ∈ whole) :
    PositiveOrderJetBound P (fun y => τ (f y)) x (chart.dir (τ (f x))) := by
  refine PositiveOrderJetBound.mono (Q := chart.dir (f x)) ?_ (fun v hv => ?_)
  · rw [chart_dir hx] at *
    exact after h hx (by trop [limits_ok hx, upper_x hx])
  · rw [mem_dir hx] at hv
    rw [mem_dir (lands hx).1]
    exact hv.trans (div_le_div_of_nonneg_right
      ((upper_x hx).trans (norm_zeta hx.1).ge) (norm_nonneg B))
end

theorem slab : win.slab.Maps win.slab τ where
  mapsTo _ hx := (lands hx).1
  reg := (regular_zeta.after RegularOn.id.fst).prod RegularOn.id.snd
  cds_mem x hx _ n h :=
    (after (PositiveOrderJetBound.id win.slab.zero_mem_cap (Set.Subset.refl _)) hx
      (by trop [])).maps _ h n

theorem sky : win.slab.sky.Maps win.slab.sky ζ := slab.comp_fst.prodMk .snd

def ground : Base →L[𝓒] Base := Pack.map (TrigonometricField.pull slab)
def high : Sky →L[𝓒] Sky := Pack.map (TrigonometricField.pull sky)

theorem ground_ev {x} (hx : x ∈ whole) (f) :
    page.ev x (ground f) = page.ev (τ x) f :=
  Pack.ext fun _ => TrigonometricField.pull_apply slab _ hx

theorem high_ev {x} (hx : x ∈ whole) {y} (hy : ‖y‖ < reach) (f) :
    column.ev x y (high f) = column.ev (τ x) y f :=
  Pack.ext fun _ => TrigonometricField.pull_apply sky _ ⟨hx, hy⟩

variable [EmissionCurve] [EmissionCurve.Props]

theorem plain {f a} (h : Plain f a) : Plain (ground f) (a ∘ τ) where
  real := congrArg ground h.real
  periodic := h.periodic.pull _ (fun x _ _ => by
    ext <;> simp [τ, Frame.ez_base])
  pays {x} u :=
    let v := slab.mapsTo u
    (h.pays v).pull_box (chart.dir_zero _) u
      (dir (PositiveOrderJetBound.id (chart.dir_zero _) (Set.Subset.refl _)) u)

theorem upper {f a} (h : High f a) : High (high f) (a ∘ τ) where
  real := congrArg high h.real
  periodic := h.periodic.pull _ (fun x _ _ => by
    ext <;> simp [ζ, τ, Frame.ez_prod, Frame.ez_base])
  pays {x} v :=
    let i := PositiveOrderJetBound.id (x := x) (sky_zero _) (Set.Subset.refl _)
    let z := sky.mapsTo v
    (h.pays z).pull_box (sky_zero _) v ((dir i.fst v.1).prod i.snd)

/-!
## Commutation of retiming with derivatives
-/

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {f : X → X} {p : X × 𝓡}

omit [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] in
private theorem push (hf : RegularAt f p.1) (v : X × 𝓡) :
    dirDerivWithin univ v (fun x => (f x.1, x.2)) p = (dirDerivWithin univ v.1 f p.1, v.2) := by
  have i := RegularAt.id (p := p)
  rw [(hf.comp i.fst).cdr.dirDerivWithin_prod i.snd.cdr,
      hf.cdr.dirDerivWithin_comp i.fst.cdr (mapsTo_univ ..),
      i.cdr.dirDerivWithin_fst, i.cdr.dirDerivWithin_snd, dirDerivWithin_id uniqueDiffWithinAt_univ]
end

omit [FarApart] [EmissionCurve] [EmissionCurve.Props] in
private theorem dirDerivWithin_τ (v x) :
    dirDerivWithin univ v τ x = (dirDerivWithin univ v.1 zeta x.1, v.2) :=
  push (RegularOn.regAt regular_zeta Filter.univ_mem) v

omit [EmissionCurve] [EmissionCurve.Props] in
theorem dx (f) : page.dx (ground f) = ground (page.dx f) :=
  Pack.ext fun _ => TrigonometricField.pd_pull slab _ Frame.ez Frame.ez
    (fun _ _ => by rw [dirDerivWithin_τ, Frame.ez_base]; exact Prod.ext (dirDerivWithin_zero_dir ..) rfl)

omit [EmissionCurve] [EmissionCurve.Props] in
private theorem fixed (v : TZ × 𝓡) (h : v.1.1 = 0) (f) :
    Packet.pd v (high f) = high (Packet.pd v f) := by
  refine Pack.ext fun _ => TrigonometricField.pd_pull sky _ v v (fun x hx => ?_)
  have a : RegularAt τ x.1 := slab.reg.regAt (win.slab.isOpen.mem_nhds hx.1)
  unfold ζ
  rw [push a, dirDerivWithin_τ, h, dirDerivWithin_zero_dir]
  exact Prod.ext (Prod.ext h.symm rfl) rfl

omit [EmissionCurve] [EmissionCurve.Props] in
theorem sky_dx (f) : column.dx (high f) = high (column.dx f) :=
  fixed (Frame.ez, 0) rfl f

omit [EmissionCurve] [EmissionCurve.Props] in
theorem sky_dh (f) : column.dh (high f) = high (column.dh f) :=
  fixed (0, 1) rfl f

omit [EmissionCurve] [EmissionCurve.Props] in
theorem sky_da (f) : column.da (high f) = high (column.da f) :=
  Packet.da_map _ _

variable [PagesTheory]

abbrev beat := ticker suppression.speed

omit [EmissionCurve] [EmissionCurve.Props] in
theorem dt (f) : page.dt (ground f) = beat * ground (page.dt f) := by
  refine page.extB fun x hx => ?_
  rw [map_mul, ground_ev hx, Ticker.speedNice.ev hx, Pack.single_zero_mul]
  have e : dirDerivWithin univ Frame.et τ x = suppression.speed x.1 • Frame.et := by
    rw [dirDerivWithin_τ, Frame.et_base, Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]
    rfl
  refine Pack.ext fun i => ?_
  change TrigonometricField.pd Frame.et (TrigonometricField.pull slab (f i)) x =
    (suppression.speed x.1 : 𝓒) * TrigonometricField.pd Frame.et (f i) (τ x)
  rw [TrigonometricField.pd_pull_apply _ _ _ hx, e, TrigonometricField.pd_smul_dir,
    TrigonometricField.smul_apply, Algebra.smul_def]

/-!
## Vacuum retiming
-/

def pass : Pass column column where
  region := whole
  map := τ
  read _ := RingHom.id _
  left x := page.ev (τ x)
  right := page.ev

omit [EmissionCurve] [EmissionCurve.Props] in
theorem ground_eq {f g} (h : pass.Base f g) : ground f = g :=
  page.extB fun _ hx => (ground_ev hx f).trans (h _ hx)

omit [PagesTheory] [EmissionCurve] [EmissionCurve.Props] in
theorem rel (f) : pass.Sky f (high f) :=
  fun _ hx _ hy => (high_ev hx hy f).symm

omit [PagesTheory] [EmissionCurve] [EmissionCurve.Props] in
theorem high_eq {f g} (h : pass.Sky f g) : high f = g :=
  Pack.ext fun i => TrigonometricField.ext fun _ hx => congrArg (fun p => p i)
    ((high_ev hx.1 hx.2 f).trans (h _ hx.1 _ hx.2))

omit [PagesTheory] [EmissionCurve] [EmissionCurve.Props] in
theorem on_ground (f) : pass.Base f (ground f) :=
  fun _ hx => (ground_ev hx f).symm

omit [PagesTheory] in
theorem wall_rel : pass.WallRel wall wall := by
  have e {f g a} (h : EmissionCurve.Stamp (b := win.slab) f g a) :
      pass.Base (Pack.single 0 f) (Pack.single 0 f) := by
    intro x hx
    change Packet.ev (τ x) _ = Packet.ev x _
    rw [Packet.ev_single, Packet.ev_single, h.apply hx, h.apply (slab.mapsTo hx)]
    rfl
  exact ⟨e (EmissionCurve.stamp_R _), e (EmissionCurve.stamp_Z _),
    e (EmissionCurve.stamp_nr _), e (EmissionCurve.stamp_nz _)⟩

omit [EmissionCurve] [EmissionCurve.Props] in
theorem flat : pass.Flat where
  lift {f g} h x hx y hy := by
    change column.ev (τ x) y _ = _
    rw [column.ev_lift (p := page) hx hy, column.ev_lift (p := page) (slab.mapsTo hx) hy]
    exact h _ hx
  tr {f g} h x hx := by
    change page.ev (τ x) _ = page.ev x _
    rw [column.ev_tr (slab.mapsTo hx), column.ev_tr hx]
    exact h _ hx _ Column.height_zero
  H x hx y hy := by
    change Packet.ev (τ x, y) _ = Packet.ev (x, y) _
    rw [Column.pkt_H, Packet.ev_single, Packet.ev_single,
      Column.fld_H _ _ _ (x := (x, y)) ⟨hx, hy⟩,
      Column.fld_H _ _ _ (x := (τ x, y)) ⟨slab.mapsTo hx, hy⟩]
  dx h := by rw [← high_eq h, sky_dx]; exact rel _
  da h := by rw [← high_eq h, sky_da]; exact rel _
  dh h := by rw [← high_eq h, sky_dh]; exact rel _
  smul z {_ _} h := by rw [← ground_eq h, ← map_smul]; exact on_ground _
  cont_left _ := page.continuous_ev _
  cont_right := page.continuous_ev

/-!
## The inherited charge

Retiming the ghost vacuum, inherited on a shorter interval, gives a
valid vacuum for all times and transports the jumps. Besides exactness
we also keep the estimates for the jump rates; to see this we pay
via the dynamic charges computed from the ghost state (so no loss in
the budget from the undifferentiated potential).
-/

abbrev air (a : Air Sky) : Air Sky := a.via high

def wind (v : Weather) : Weather := fun b => air (v b)

def bill (p : Change) : Change := (beat * ground p.j, ground p.d₀, ground p.d₁)

omit [PagesTheory] [EmissionCurve] [EmissionCurve.Props] in
theorem air_rel (a) : pass.AirRel a (air a) := ⟨rel _, rel _, rel _, rel _⟩

variable [Layout] [LayoutBounds]

theorem calm {v} (h : Calm keep v) : Calm whole (wind v) :=
  fun b => flat.vacuum wall_rel (air_rel _) lands (h b)

omit [EmissionCurve.Props] in
private theorem leap_fst (v) : (leap (wind v)).1 = ground (leap v).1 := by
  unfold leap
  rw [map_sub]
  exact congrArg₂ (· - ·)
    (ground_eq (flat.tr (air_rel _).φ)).symm
    (ground_eq (flat.tr (air_rel _).φ)).symm

private theorem leap_snd (v) : (leap (wind v)).2 = ground (leap v).2 := by
  unfold leap
  rw [map_sub]
  exact congrArg₂ (· - ·)
    (ground_eq (flat.tr (flat.fluxH wall_rel (air_rel _)))).symm
    (ground_eq (flat.tr (flat.fluxH wall_rel (air_rel _)))).symm

omit [Layout] [LayoutBounds] in
private theorem flux (p) : (bill p).flux = ground p.flux := by
  change ground p.d₀ + page.dx (wall.R * ground p.d₁) =
    ground (p.d₀ + page.dx (wall.R * p.d₁))
  rw [← ground_eq (wall_rel.R.mul (on_ground p.d₁)), map_add, dx]

omit [Layout] [LayoutBounds] [EmissionCurve] [EmissionCurve.Props] in
theorem eq_on {f g} (h : page.Base keep f g) : ground f = ground g :=
  page.extB fun _ hx => by rw [ground_ev hx, ground_ev hx]; exact h _ (lands hx)

theorem paid {v} {p : Change} (h : (edgeRate (leap v)).Agrees keep p.edge) :
    edgeRate (leap (wind v)) = (bill p).edge := by
  change (page.dt (leap (wind v)).1, (leap (wind v)).2) =
    (beat * ground p.j, (bill p).flux)
  rw [leap_fst, leap_snd, dt, flux]
  exact Prod.ext (congrArg (beat * ·) (eq_on h.1)) (eq_on h.2)

omit [PagesTheory] [Layout] [LayoutBounds] [EmissionCurve] [EmissionCurve.Props] in
theorem agrees (v) : (wind v).Agrees overlapPatch v :=
  let e (f) : column.Over overlapPatch (high f) f :=
    fun _ hx _ hy => by rw [high_ev hx.1 hy, still hx]
  fun _ => ⟨e _, e _, e _, e _⟩

private def Cheap (a : TZ → ℝ) := ∀ x ∈ whole, a (τ x) ≤ a x

omit [PagesTheory] [Layout] [LayoutBounds] in
private theorem range {x} (hx : x ∈ whole) : 0 < ‖x.1‖ ∧ ‖x.1‖ ≤ ‖(τ x).1‖ :=
  ⟨by trop [limits_ok hx], (upper_x hx).trans (norm_zeta hx.1).ge⟩

omit [PagesTheory] [Layout] [LayoutBounds] in
private theorem cheap_pow {p} (hp : 0 ≤ p) : Cheap (decay p) :=
  fun _ hx => Real.rpow_le_rpow_of_nonpos (range hx).1 (range hx).2 (neg_nonpos.mpr hp)

omit [PagesTheory] [Layout] [LayoutBounds] in
private theorem cheap_angle : Cheap (angle (decay 1.87)) :=
  fun _ hx => mul_le_mul
    (max_le_max le_rfl (inv_anti₀ (range hx).1 (range hx).2))
    (cheap_pow (by norm_num) _ hx) (by unfold decay; positivity) (by unfold focus rad; positivity)

omit [PagesTheory] [Layout] [LayoutBounds] in
private theorem on_sky {f : 𝓡 → Sky} {a} (h : Fit f a) (c : Cheap a) :
    Fit (fun z => (high (f z) : Sky)) a :=
  (h.clm (F := Sky) (b := a ∘ τ) high upper).mono c

omit [PagesTheory] [Layout] [LayoutBounds] in
private theorem on_air {f a b} (h : AirFit f a b) (ca : Cheap a) (cb : Cheap b) :
    AirFit (fun z => air (f z)) a b :=
  ⟨on_sky h.φ ca, on_sky h.r cb, on_sky h.z cb, on_sky h.ang cb⟩

omit [PagesTheory] [Layout] [LayoutBounds] in
theorem clear {f} (h : Clear f) : Clear (fun z => air (f z)) where
  size := on_air h.size (fun _ hx => max_le_max (cheap_pow (by norm_num) _ hx) le_rfl)
    (cheap_pow (by norm_num))
  angle := by
    have e : (fun z => (air (f z)).via column.da) = fun z => air ((f z).via column.da) :=
      funext fun _ => Prod.ext (sky_da _) (Prod.ext (sky_da _) (Prod.ext (sky_da _) (sky_da _)))
    rw [e]
    exact on_air h.angle (cheap_pow (by norm_num)) cheap_angle

omit [PagesTheory] [Layout] [LayoutBounds] in
private theorem on_pow {f : 𝓡 → Base} {p} (hp : 0 ≤ p) (h : Fit f (decay p)) :
    Fit (fun z => (ground (f z) : Base)) (decay p) :=
  (h.clm (F := Base) (b := decay p ∘ τ) ground plain).mono (cheap_pow hp)

omit [PagesTheory] [Layout] [LayoutBounds] in
theorem fits {p} (h : Change.Bid p feed.pot feed.flux) :
    Change.Bid (fun z => bill (p z)) feed.pot feed.flux where
  j :=
    let b : Fit (fun _ => (beat : Base)) (fun _ => 1) := Fit.const Ticker.speedNice.plain
    (b.mul (on_pow (by norm_num) h.j)).mono (fun _ _ => (one_mul _).le)
  d₀ := on_pow (by norm_num) h.d₀
  d₁ := on_pow (by norm_num) h.d₁

end Rewind

end HarmonicTransfer.CylinderEvolution

end

end OAI.MathematicalPhysics.NavierStokes
