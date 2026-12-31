module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CylinderEvolution.Load
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhaseMemoryOperations
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.Column.Realize
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EmissionCurve.Surface
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Over
public import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.Basic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.OpVert
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.VerticalPacketOperators
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MajorantIntegralBudgets

/-!
# Rate rules and rail

The basic ingredients for estimates in the long flight. In
particular:

* On surface and vacuum, both time and axial differentiation are slow.
* In layers, differentiation along free flow is still slow.
* On localized profiles, vertical primitives gain a factor nearly as
  small as `‖t‖⁻¹`.

See `Fit` operations below, especially `along`, `total`, `mount`.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Packet

open Analysis.AsymptoticField
open scoped FastPack

variable [Scale] {X : Type} {X₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X] {a : Tile X}

theorem Pays.cjet_any {P x} {f : Packet a} {m}
    (h : Pays (.box P x) f m) (z : 0 ∈ P) (i) : JetBound P (f i) x m :=
  (h.cjet z i).mono (by split; exact le_rfl; exact h.nonneg)

/-! ## Vertical integrals preserve periodicity -/

variable [CellCap a]

variable {v : X} {f : a.Vol}

theorem lanePeriodic_iff {g : a.Qpkt} :
    Periodic ((v, 0), 0) g ↔ ∀ x ∈ a.dom, x + v ∈ a.dom → OverCell.Lane (x + v) x g g := by
  constructor
  · intro h x hx hx' y hy q hq l
    have e : ((x + v, y), q) = ((x, y), q) + ((v, 0), 0) := by simp
    rw [e]
    exact h l ⟨⟨hx, hy⟩, hq⟩ (e ▸ show ((x + v, y), q) ∈ a.qSlab.dom from ⟨⟨hx', hy⟩, hq⟩)
  · rintro h l ⟨⟨x, y⟩, q⟩ hx hx'
    rw [show ((x, y), q) + ((v, 0), 0) = ((x + v, y), q) by simp]
    exact h x hx.1.1 hx'.1.1 _ hx.1.2 _ hx.2 l

theorem periodic_totalV (h : ∀ b i, Periodic ((v, 0), 0) (f b i)) : Periodic v (totalV f) :=
  fun l _ hx hx' => OverCell.totalV hx' hx
    (fun b i => lanePeriodic_iff.mp (h b i) _ hx hx') l

theorem periodic_mount (h : ∀ b i, Periodic ((v, 0), 0) (f b i)) (b i) :
    Periodic ((v, 0), 0) (mount f b i) :=
  lanePeriodic_iff.mpr fun _ hx hx' => OverCell.mount hx' hx
    (fun c j => lanePeriodic_iff.mp (h c j) _ hx hx') b i

theorem Periodic.liftV {g : Packet a} (h : Periodic v g) (b i) :
    Periodic ((v, 0), 0) (liftV g b i) := by
  rw [liftV_apply]
  exact (h.fst 0).fst 0

variable [Frame X] {p : 𝓡}

private theorem axial {g : a.Qpkt} :
    ZPeriodic p g ↔ Periodic ((p • Frame.ez, 0), 0) g := by
  simp [ZPeriodic, Frame.ez_prod]

theorem zPeriodic_totalV (h : ∀ b i, ZPeriodic p (f b i)) : ZPeriodic p (totalV f) :=
  periodic_totalV (fun b i => axial.mp (h b i))

theorem zPeriodic_mount (h : ∀ b i, ZPeriodic p (f b i)) (b i) :
    ZPeriodic p (mount f b i) :=
  axial.mpr (periodic_mount (fun c j => axial.mp (h c j)) b i)

theorem ZPeriodic.liftV {g : Packet a} (h : ZPeriodic p g) (b i) :
    ZPeriodic p (liftV g b i) :=
  axial.mpr (Periodic.liftV h b i)

end HarmonicTransfer.Packet

namespace HarmonicTransfer.CylinderEvolution
open Analysis.AsymptoticField Memory FiberEquations
open scoped FastPack FastFlight

variable [Scale] [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props]

/-! ## Limits used throughout the long solver -/

/-- View a surface profile on all layers. -/
abbrev layers (a : TZ → ℝ) (p : Site) := a p.pos

/-- A loss on microscopic (in `Nscl`) scale. -/
abbrev loss := Real.exp 1e50

/-- Cost with inverse-time gain. -/
abbrev slow (x : TZ) := loss / ‖x.1‖

/-- Some bounds to take along for scale inequalities in flight. -/
abbrev limits (x : TZ) :=
  scalePowerNorm 0.001 ≤ ‖x.1‖ ∧ ‖x.1‖ ≤ scalePowerNorm 1.0000001 ∧
    1 ≤ rad x ∧ rad x ≤ scalePowerNorm 1.0000001

lemma limits_ok {x : TZ} (hx : x ∈ whole) : limits x :=
  ⟨by trop [lower_x hx],
    by trop [upper_x hx],
    EmissionCurve.one_le_r x.2,
    by trop [EmissionCurve.r_le x.2]⟩

lemma limits_site {p : Site} (hp : p.Valid) : limits p.pos :=
  limits_ok hp.1

namespace Fit

theorem pad {f : 𝓡 → Base} {a b} (hf : Fit f a) (h : ∀ x, limits x → a x ≤ b x) :
    Fit f b :=
  hf.mono fun x hx => h x (limits_ok hx)

theorem padL [Layout] [LayoutBounds] {f : 𝓡 → Fleet} {a b} (hf : Fit f a)
    (h : ∀ p : Site, limits p.pos → a p ≤ b p) :
    Fit f b :=
  hf.mono fun p hp => h p (limits_site hp)

theorem padC {f : 𝓡 → Sky} {a b} (hf : Fit f a) (h : ∀ x, limits x → a x ≤ b x) :
    Fit f b :=
  hf.mono fun x hx => h x (limits_ok hx)

end Fit

/-!
## Horizontal operations and lifts
-/

section

theorem slow_pos {x} (hx : x ∈ whole) : 0 < slow x := by trop [limits_ok hx]

namespace Plain

variable {f : Base} {a : TZ → ℝ} (h : Plain f a)
include h

theorem da : Plain (Packet.da f) a :=
  ⟨(Packet.da_star _).symm.trans (congrArg _ h.real), h.periodic.da,
    fun v => (h.pays v).da⟩

theorem pd (d) (hd : ‖d‖ ≤ 1) :
    Plain (Packet.pd d f) (fun x => slow x * a x) := by
  refine ⟨(Packet.pd_star ..).symm.trans (congrArg _ h.real), h.periodic.pd _, ?_⟩
  intro x v
  exact (h.pays v).pd_cost (chart.dir_zero _) (slow_pos v)
    (fun t ht => (mem_dir v).mpr (by rw [norm_smul]; trop [limits_ok v, hd, ht]))

theorem dt : Plain (page.dt f) (fun x => slow x * a x) :=
  h.pd Frame.et (by simp [Frame.et_base, Prod.norm_def])

theorem dx : Plain (page.dx f) (fun x => slow x * a x) :=
  h.pd Frame.ez (by simp [Frame.ez_base, Prod.norm_def])

theorem lift [Layout] [LayoutBounds] [Differential] : Aboard whole (liftV f) (layers a) where
  real := by
    funext b i
    exact ((vert_liftV b i).star _).symm.trans (by rw [h.real])
  periodic := h.periodic.liftV
  pays hs := by
    rw [liftV_apply]
    exact (((h.pays hs.2.1.1).liftY hs.2.1.2).liftQ hs.2.2).to_mem _

end Plain

variable [Layout] [LayoutBounds] [Differential]

theorem cruise_aboard : Aboard whole cruise (fun _ => loss) where
  real := by funext b i; exact (Itin.lab b i).star_proto
  periodic b i := (Itin.lab b i).periodic_proto _
  pays {s} hs := by
    refine ((Packet.Pays.proto chart s.atlas hs.2).to_mem _).mono ?_
    trop [s.atlas.speed s.q hs.2.2]

omit [EmissionCurve.Props] [Differential] in
theorem along_apply (f : Fleet) (b i) :
    reel.along page f b i = (Itin.lab b i).free (f b i) :=
  along_cruise f b i

namespace Aboard

variable {U : Set TZ} {f : Fleet} {a : Site → ℝ} (h : Aboard U f a)
include h

omit [Differential] in
theorem reality (b i) : star (f b i) = f b i := congrFun (congrFun h.real b) i

omit [Differential] in
theorem da : Aboard U (page.daL f) a where
  real := by
    funext b i
    exact (Packet.da_star _).symm.trans (congrArg _ (h.reality b i))
  periodic b i := (h.periodic b i).da
  pays hs := (h.pays hs).da

theorem dx : Aboard U (page.dxL f) (fun s => loss * a s) where
  real := by
    funext b i
    exact (Packet.pd_star ..).symm.trans (congrArg _ (h.reality b i))
  periodic b i := (h.periodic b i).pd _
  pays hs := (h.pays hs).dz_mem.mono
    (mul_le_mul_of_nonneg_right (by trop []) (h.pays hs).nonneg)

omit h [EmissionCurve] [EmissionCurve.Props] [Layout] [LayoutBounds] [Differential] in
private theorem real_step {p q : win.slab.Qpkt}
    (hp : star p = p) (hq : star q = q) :
    star (Packet.dt p + q * Packet.dz p) = Packet.dt p + q * Packet.dz p := by
  simp only [star_add, star_mul', Packet.dt, Packet.dz, ← Packet.pd_star, hp, hq]

theorem along : Aboard U (reel.along page f) (fun s => slow s.pos * a s) where
  real := by funext b i; exact real_step (h.reality b i) (cruise_aboard.reality b i)
  periodic b i := ((h.periodic b i).pd _).add
    ((cruise_aboard.periodic b i).mul ((h.periodic b i).pd _))
  pays {s} hs := by
    rw [along_apply]
    refine (h.pays hs).free.mono (mul_le_mul_of_nonneg_right ?_ (h.pays hs).nonneg)
    change max (chart.τ s.pos.1) (max 1 ‖s.atlas.v s.q‖ * chart.ζ s.pos) ≤ _
    have u := hs.2.1.1
    rw [chart_τ u.1, chart_ζ u]
    trop [limits_ok u, s.atlas.speed s.q hs.2.2]

end Aboard

end

/-!
## Vacuum-column symbol properties
-/

section

open Column Filter Topology

theorem sky_zero (x) : 0 ∈ skyDir x := ⟨chart.dir_zero _, height_zero⟩

variable {a : TZ → ℝ}

theorem Plain.air {f} (h : Plain f a) : High (column.lift f) a where
  real := by
    have s : column.lift (star f) = star (column.lift f) :=
      Pack.ext fun _ => TrigonometricField.ext fun _ hx => by
        simp only [Pack.star_apply, TrigonometricField.star_apply, pkt_lift _ _ _ _ hx]
    rw [← s, h.real]
  periodic := h.periodic.fst
  pays {x} v := (h.pays v.1).fst_box (chart.dir_zero _) v (fun _ hv => hv.1)

namespace High
variable {f} (h : High f a)
include h

theorem tr : Plain (column.tr f) a where
  real :=
    let s : column.tr (star f) = star (column.tr f) := Pack.ext fun _ => rfl
    s.symm.trans (congrArg _ h.real)
  periodic := h.periodic.slice 0
  pays {x} v := (h.pays (x := (x, 0)) ⟨v, height_zero⟩).slice_box
    (sky_zero _) (fun _ hv => ⟨hv, height_zero⟩)

theorem da : High (Packet.da f) a :=
  ⟨(Packet.da_star _).symm.trans (congrArg _ h.real), h.periodic.da,
    fun v => (h.pays v).da⟩

theorem pd (d) {cost : TZ → ℝ}
    (hd : ∀ x ∈ whole, 0 < cost x ∧ ∀ t : 𝓡, ‖t‖ ≤ (cost x)⁻¹ → t • d ∈ skyDir x) :
    High (Packet.pd d f) (fun x => cost x * a x) :=
  ⟨(Packet.pd_star ..).symm.trans (congrArg _ h.real), h.periodic.pd _,
    fun v => (h.pays v).pd_cost (sky_zero _) (hd _ v.1).1 (hd _ v.1).2⟩

theorem dt : High (column.dt f) (fun x => slow x * a x) := by
  refine h.pd (Frame.et, 0) (fun x hx => ⟨slow_pos hx, fun t ht => ?_⟩)
  rw [Prod.smul_mk, smul_zero]
  refine ⟨(mem_dir hx).mpr ?_, height_zero⟩
  rw [norm_smul, Frame.et_base, Prod.norm_def, norm_one, norm_zero]
  trop [limits_ok hx, ht]

theorem dh : High (column.dh f) (fun x => loss * a x) := by
  refine h.pd (cost := fun _ => loss) (0, 1) (fun x _ => ⟨Real.exp_pos _, fun t ht => ?_⟩)
  rw [Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]
  exact ⟨chart.dir_zero x, show ‖t‖ < reach by trop [ht]⟩

end High

theorem high_height : High column.H (fun _ => 1) := by
  rw [pkt_H]
  let f := (Column.fld win.slab Frame.et Frame.ez 0).H
  have e {x} (hx : x ∈ win.slab.sky.dom) : f x = x.2 := fld_H _ _ _ hx
  change High (Pack.single 0 f) _
  constructor
  · have s : star f = f := TrigonometricField.ext fun _
      hx => by rw [TrigonometricField.star_apply, e hx, star_ofReal]
    rw [Pack.star_single, s, neg_zero]
  · refine Packet.periodic_single _ (TrigonometricField.zPeriodic_iff.mpr fun _ hx hy => ?_)
    rw [e hx, e hy, Prod.snd_add, add_zero]
  · intro x hx
    refine Packet.Pays.single_zero hx (.box ?_)
    have j := (PositiveOrderJetBound.id (x := x) (sky_zero x.1) (Set.Subset.refl _)).snd
    have k : JetBound (skyDir x.1) Prod.snd x reach :=
      PositiveOrderJetBound.cjet (j.mono (fun t h => (show ‖t‖ < reach from h).le)) (le_of_lt hx.2)
    exact ((k.mono (show reach ≤ 1 by trop [])).ofReal).congr
      (eventually_of_mem (win.slab.sky.isOpen.mem_nhds hx) fun _ => e)

end

/-!
## Completing the rate rules

The remaining profiles for differential operations constant in the
disc parameter come from symbol estimates on the frozen wall.
-/

theorem stamp {F : TrigonometricField win.slab} {f A} (h : EmissionCurve.Stamp F f A) :
    Fit (fun _ => (Pack.single 0 F : Base)) (fun x => A x.2) := by
  refine Fit.const (show Plain _ _ from ?_)
  refine ⟨by rw [Pack.star_single, h.star, neg_zero], Packet.periodic_single _ h.periodic, ?_⟩
  intro x hx
  refine Packet.Pays.single_zero hx (.box ((h.jet hx).mono_set ?_))
  rw [chart_dir hx]
  exact fun _ hd => le_trans hd.2 (stretch_lt hx.1).le

private theorem stamp₁ {F : TrigonometricField win.slab} {f A} (h : EmissionCurve.Stamp F f A)
    {a : TZ → ℝ} (k : ∀ x : TZ, A x.2 / EmissionCurve.span ≤ a x) :
    Fit (fun _ => (Packet.dz (Pack.single 0 F) : Base)) a := by
  rw [Packet.pd_single]
  exact (stamp h.dz).mono (fun x _ => k x)

private theorem stamp₂ {F : TrigonometricField win.slab} {f A}
    (h : EmissionCurve.Stamp (TrigonometricField.dz (TrigonometricField.dz F)) f A)
    {a : TZ → ℝ} (k : ∀ x : TZ, A x.2 ≤ a x) :
    Fit (fun _ => (Packet.dz (Packet.dz (Pack.single 0 F)) : Base)) a := by
  rw [Packet.dz, Packet.pd_single, Packet.pd_single]
  exact (stamp h).mono (fun x _ => k x)

namespace Fit

theorem dt {f a} : Fit f a → Fit (fun z => page.dt (f z)) (fun x => slow x * a x) :=
  fun h => h.clm page.dt Plain.dt

theorem dx {f a} : Fit f a → Fit (fun z => page.dx (f z)) (fun x => slow x * a x) :=
  fun h => h.clm page.dx Plain.dx

theorem da {f a} : Fit f a → Fit (fun z => page.da (f z)) a :=
  fun h => h.clm page.da Plain.da

theorem air {f a} : Fit f a → Fit (fun z => column.lift (f z)) a :=
  fun h => h.clm column.lift Plain.air

theorem tr {f a} : Fit f a → Fit (fun z => column.tr (f z)) a :=
  fun h => h.clm column.tr High.tr

theorem dtC {f a} : Fit f a → Fit (fun z => column.dt (f z)) (fun x => slow x * a x) :=
  fun h => h.clm column.dt High.dt

theorem dh {f a} : Fit f a → Fit (fun z => column.dh (f z)) (fun x => loss * a x) :=
  fun h => h.clm column.dh High.dh

variable [Layout] [LayoutBounds]

theorem daL {f a} : Fit f a → Fit (fun z => page.daL (f z)) a :=
  fun h => h.clm page.daL Aboard.da

variable [Differential]

theorem lift {f a} : Fit f a → Fit (fun z => page.lift (f z)) (layers a) :=
  fun h => h.clm page.lift (fun p => Plain.lift p)

theorem dxL {f a} : Fit f a → Fit (fun z => page.dxL (f z)) (fun p => loss * a p) :=
  fun h => h.clm page.dxL Aboard.dx

theorem along {f a} : Fit f a →
    Fit (fun z => reel.along page (f z)) (fun p => slow p.pos * a p) :=
  fun h => h.clm (page.dtL + (ContinuousLinearMap.mul 𝓒 _ reel.free).comp page.dxL) Aboard.along

end Fit

theorem height_fit : Fit (fun _ => column.H) (fun _ => 1) :=
  Fit.const high_height

variable [Layout] [LayoutBounds]

theorem R_fit : Fit (fun _ => reel.wall.R) rad :=
  stamp (EmissionCurve.stamp_R _)

theorem Change.Sheet.F {c : Change} (k : Sheet c) :
    Plain c.current (fun x => rad x * M x) :=
  (R_fit.mul (Fit.const k.2.2)).earn 0 (by simp)

theorem ri_fit : Fit (fun _ => reel.ri) (fun x => (rad x)⁻¹) :=
  stamp (EmissionCurve.stamp_ri _)

theorem gi_fit : Fit (fun _ => reel.gi) (fun _ => 1) :=
  stamp (EmissionCurve.stamp_gi _)

theorem invsq_rep : ∃ x : 𝓡, ‖x‖ = 1 ∧ reel.invsq = algebraMap 𝓡 𝓒 x :=
  ⟨(EmissionCurve.c ^ 2)⁻¹, by rw [norm_inv, norm_pow,
    EmissionCurve.speed_norm, one_pow, inv_one], rfl⟩

theorem dxR_fit : Fit (fun _ => page.dx reel.wall.R) (fun _ => 1) :=
  stamp₁ (EmissionCurve.stamp_R _) (fun x => by trop [EmissionCurve.r_le x.2])

theorem dxZ_fit : Fit (fun _ => page.dx reel.wall.Z) (fun _ => 1) :=
  stamp₁ (EmissionCurve.stamp_Z _) (fun _ => by trop [])

theorem ddR_fit : Fit (fun _ => page.dx (page.dx reel.wall.R))
    (fun x => rad x * scalePowerNorm (-1.999999)) :=
  stamp₂ (EmissionCurve.stamp_R _).dz.dz (fun _ => by trop [])

theorem ddZ_fit : Fit (fun _ => page.dx (page.dx reel.wall.Z))
    (fun x => rad x * scalePowerNorm (-1.999999)) :=
  stamp₂ (EmissionCurve.stamp_ddZ _) (fun _ => by trop [])

theorem nr_fit : Fit (fun _ => reel.wall.nr) (fun _ => 1) :=
  stamp (EmissionCurve.stamp_nr _)

theorem nz_fit : Fit (fun _ => reel.wall.nz) (fun _ => 1) :=
  stamp (EmissionCurve.stamp_nz _)

theorem dxnr_fit : Fit (fun _ => page.dx reel.wall.nr) (fun x => (rad x)⁻¹) :=
  stamp₁ (EmissionCurve.stamp_nr _)
    (fun x => by trop [EmissionCurve.r_le x.2, EmissionCurve.one_le_r x.2])

theorem dxnz_fit : Fit (fun _ => page.dx reel.wall.nz) (fun x => (rad x)⁻¹) :=
  stamp₁ (EmissionCurve.stamp_nz _)
    (fun x => by trop [EmissionCurve.r_le x.2, EmissionCurve.one_le_r x.2])

theorem free_fit [Differential] : Fit (fun _ => reel.free) (fun _ => loss) :=
  Fit.const cruise_aboard

omit [EmissionCurve] [EmissionCurve.Props] [Layout] [LayoutBounds] in
private theorem flat (f : TrigonometricField win.slab) : page.da (Pack.single 0 f) = 0 :=
  (Packet.da_single ..).trans (by simp)

section
omit [EmissionCurve.Props]

theorem da_R : page.da reel.wall.R = 0 := flat _
theorem da_Z : page.da reel.wall.Z = 0 := flat _
theorem da_nr : page.da reel.wall.nr = 0 := flat _
theorem da_nz : page.da reel.wall.nz = 0 := flat _
theorem da_ri : page.da reel.ri = 0 := flat _
theorem da_gi : page.da reel.gi = 0 := flat _

theorem da_g : page.da (reel.wall.g page.dx 0) = 0 :=
  (congrArg _ (EmissionCurve.wall_g win.slab)).trans (flat _)

end

open EmissionCurve in
theorem level : reel.Level page where
  round := ⟨.of_eq da_R, .of_eq da_Z, .of_eq da_nr, .of_eq da_nz⟩
  static :=
    have h {f : TrigonometricField win.slab}
      (hf : TrigonometricField.dt f = 0) : Packet.dt (Pack.single 0 f) = 0 :=
      (Packet.pd_single ..).trans ((congrArg _ hf).trans (Pack.single_zero 0))
    ⟨.of_eq (h (stamp_R _).dt), .of_eq (h (stamp_Z _).dt),
     .of_eq (h (stamp_nr _).dt), .of_eq (h (stamp_nz _).dt)⟩
  ri := wall_R_mul_ri _
  gi := wall_g_mul_gi _
  invsq := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective 𝓡 𝓒)).mpr
    (inv_ne_zero (pow_ne_zero _ c_ne))
  metric := by
    change algebraMap 𝓡 𝓒 ((c ^ 2)⁻¹) •
      (Packet.dz (EmissionCurve.wall win.slab).R ^ 2 +
        Packet.dz (EmissionCurve.wall win.slab).Z ^ 2) = 1
    rw [wall_arclength, IsScalarTower.algebraMap_smul, Algebra.smul_def, ← map_mul,
      inv_mul_cancel₀ (pow_ne_zero _ c_ne), map_one]
  free d := by
    funext b i
    cases d
    · exact (Itin.lab b i).dt_proto
    · exact (Itin.lab b i).dz_proto
    · exact (Itin.lab b i).da_proto

/-!
## Mixing budget

At fixed horizontal position, the concentration window for the
mass profile is repeated in q. We get an inverse-time integral gain,
by applying a sector estimate along the phase line. The number of
wraps may be large in the padded lanes (larger slope); it is important
to keep the slope factor in changing variables.
-/

open Classical in
/-- Profile improvement off stripe (written as a single exponential
so its positivity is plain). -/
abbrev ink (p : Site) :=
  Real.exp (if Localized p then 0 else Ex.N * (-1000))

abbrev concentrated (a : TZ → ℝ) (p : Site) := ink p * a p.pos

lemma ink_le (p : Site) : ink p ≤ 1 := by
  unfold ink
  split <;> trop []

section

open Set

variable {x : TZ} (hx : x ∈ whole) (b : Block) (i : Strip) (y : 𝓡)

include hx

theorem ink_budget :
    Budget qBand.lo qBand.hi (fun q => ink ⟨b, i, x, y, q⟩) (decay 0.9999 x) := by
  let a := Itin.lab b i
  let d := -(x.1 * a.μ)
  let c := x.2 - x.1 * a.offset
  have time := limits_ok hx
  have hd : ‖x.1‖ ≤ ‖d‖ := by
    rw [show ‖d‖ = ‖x.1‖ * ‖a.μ‖ by simp [d]]
    rcases a.slope with h | h <;> trop [time, h]
  have hn : d ≠ 0 := norm_pos_iff.mp (by trop [time, hd])
  let R := ‖L0‖ ^ 2
  have r : 0 < R := by trop []
  have sectors := (Budget.sectors EmissionCurve.per_pos.le qBand.lo qBand.hi c hn r).const_mul r.le
  have stray := Budget.const qBand.lo qBand.hi (show 0 ≤ scalePowerNorm (-1000) by trop [])
  refine ((sectors.max stray).mono ?_).of_le ?_
  · trop [time, hd, EmissionCurve.norm_per, show ‖qBand.hi - qBand.lo‖ ≤ 1 from qBand.norm_len]
  · intro q _
    dsimp only [ink]
    split
    · rename_i h
      obtain ⟨stripe, small⟩ := h
      have aff : a.v q = a.μ * q + a.offset := (a.affine q stripe).self_of_nhds
      change ‖cbar EmissionCurve.per (x.2 - x.1 * a.v q)‖ ≤ R at small
      rw [aff, show x.2 - x.1 * (a.μ * q + a.offset) = c + q * d by dsimp only [c, d]; ring] at small
      exact le_max_of_le_left (by rw [max_eq_left small, Real.exp_zero, mul_inv_cancel₀ r.ne'])
    · exact le_max_right ..

end

/-!
## Concentration gain for vertical integration

On the surface and in the layer, full-lane integration now pays
the mixing gain. The partial lane term in the layer is paid instead
by lane width.
-/

variable [Theory]

namespace Mixing

open Packet

private theorem local_gain {x : TZ} (hx : x ∈ whole) (f : Fleet) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ b i, ∀ y ∈ yBand.dom, ∀ q ∈ qBand.dom,
      Pays (chart.key (Itin.lab b i) ((x, y), q)) (f b i) (ink ⟨b, i, x, y, q⟩ * a)) :
    Pays (chart.box x) (totalV f) (decay 0.9999 x * a) ∧
    ∀ b i, ∀ y ∈ yBand.dom, ∀ q ∈ qBand.dom,
      Pays (chart.key (Itin.lab b i) ((x, y), q)) (mount f b i) (decay 0.9999 x * a) := by
  let g := decay 0.9999 x * a
  have cg := chart_good hx.1
  have ng : 0 ≤ g := mul_nonneg (by trop [limits_ok hx]) ha
  have sumQ (b) (y) (hy : y ∈ yBand.dom) (s : Finset Strip) :
      Pays (chart.boxY (x, y)) (∑ i ∈ s, intQ (f b i)) g :=
    .sum (by exact ⟨hx, hy⟩) ng s (fun i _ =>
      .intQ_budget cg (h b i y hy) ((ink_budget hx b i y).mul_const ha))
  have eff (b) (y) (hy : y ∈ yBand.dom) :
      Pays (chart.boxY (x, y)) (effV f b) g := by
    rw [effV_apply, effY_apply, totalQ_apply]
    exact .emY (fun y hy => sumQ b y hy _) hy
  have len (b : Block) : ‖b.len‖ * g ≤ g :=
    mul_le_of_le_one_left ng (yBand.norm_le b.len_mem)
  have sumY (s : Finset Block) : Pays (chart.box x) (∑ b ∈ s, intY b (effV f b)) g :=
    .sum hx ng s (fun b _ => (Pays.intY (eff b) b).mono (len b))
  constructor
  · rw [totalV_apply, totalY_apply]
    exact sumY _
  intro b i y hy q hq
  have sy : Pays (chart.boxY (x, y)) (startY b (effV f)) g := by
    rw [startY_apply]
    exact ((sumY _).liftY hy).add_same ((Pays.lowY (eff b) b hy).mono (len b))
  have sq : Pays (chart.key (Itin.lab b i) ((x, y), q)) (startQ i (f b)) a := by
    rw [startQ_apply]
    refine ((((sumQ b y hy _).liftQ hq).to_mem _).mono ?_).add_same
      (.priQ cg (fun t ht => (h b i y hy t ht).mono
        (mul_le_of_le_one_left ha (ink_le _))) i hq)
    exact mul_le_of_le_one_left ha (by trop [limits_ok hx])
  rw [mount_apply]
  exact ((sy.liftQ hq).to_mem _).add_same
    ((sq.smul_real eta).mono
      (mul_le_mul_of_nonneg_right (by trop [limits_ok hx]) ha))

theorem gains {f : Fleet} {a} (h : Aboard whole f (concentrated a))
    (ha : ∀ x, limits x → 0 ≤ a x) :
    Plain (totalV f) (fun x => decay 0.9999 x * a x) ∧
    Aboard whole (mount f) (layers (fun x => decay 0.9999 x * a x)) := by
  have k (x) (hx : x ∈ whole) := local_gain hx f (ha x (limits_ok hx))
    (fun b i y hy q hq => h.pays (s := ⟨b, i, x, y, q⟩) ⟨hx, ⟨hx, hy⟩, hq⟩)
  exact ⟨
    { real := (vert_totalV.star f).symm.trans (congrArg totalV h.real)
      periodic := zPeriodic_totalV h.periodic
      pays := fun hx => (k _ hx).1 },
    { real := by
        funext b i
        exact ((vert_mount b i).star f).symm.trans
          (congrArg (fun g => mount g b i) h.real)
      periodic := zPeriodic_mount h.periodic
      pays := fun hs => (k _ hs.1).2 _ _ _ hs.2.1.2 _ hs.2.2 }⟩

end Mixing

namespace Fit

theorem total {f a} : Fit f (concentrated a) → (∀ x, limits x → 0 ≤ a x) →
    Fit (fun z => page.total (f z)) (fun x => decay 0.9999 x * a x) :=
  fun h ha => h.clm page.total (fun hf => (Mixing.gains hf ha).1)

theorem mount {f a} : Fit f (concentrated a) → (∀ x, limits x → 0 ≤ a x) →
    Fit (fun z => page.mount (f z)) (layers (fun x => decay 0.9999 x * a x)) :=
  fun h ha => h.clm page.mount (fun hf => (Mixing.gains hf ha).2)

end Fit

namespace FastFlight

/-- Discharge the simple scale inequalities by tropical arithmetic,
using `limits` on the flight. -/
scoped macro "toll" : tactic =>
  `(tactic| (intro x hx; trop [hx]))

end FastFlight

end HarmonicTransfer.CylinderEvolution

end

end OAI.MathematicalPhysics.NavierStokes
