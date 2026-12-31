module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board.RadioEcho
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.WrapCloth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Slot
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Patch
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior

open scoped Names

open_stabilization_methods

/-!
# Folding in a clipped tail

Use the clipped tail on the band, the raw tail everywhere else. Insert in
the moving chart; undo the motion correction for Eulerian variations.
Here are ordinary identities on the core sector, on unchanged regions
(including collars) and across echoes.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section
open scoped SmoothBranching.FilterAll SmoothBranching.Ultra.Grow

section
namespace Board
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Topology SmoothBranching.Ultra Branching.Wedge SmoothBranching.Wedge Set Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {θ : Turf}

section Definitions

variable (B : Board θ)

/-- Tail splicing, in slot-aligned coordinates. -/
def tuck (d : ℝ) (h h₀ : TenField) : TenField :=
  open Classical in B.S.band.piecewise (B.capsule.trim d h h₀) h

variable (K d e : ℝ) (r dr : Parade θ)

/-- New tail as an Eulerian field. -/
def fold : TenField :=
  B.tuck d (B.long r K) (B.short r.l) ∘ B.unX ∘ r.l.Z

def dfold (y : Sp) :=
  B.tuck e (B.dlong r dr K) (B.dshort r.l dr.l) (B.unX (r.l.Z y)) -
    fderiv ℝ (B.fold K d r) y (dr.l.ξ (r.l.Z y))

/-- New remainder (field minus cusp). -/
def plain := r.l.under + B.fold K d r

def dplain := dr.l.under + B.dfold K d e r dr

/-- New field. -/
def fresh := B.plain K d r + r.cusp

def dfresh := B.dplain K d e r dr + dr.cusp

/-- Clipped tail, on the sector. -/
def tuckCore := B.capsule.trim d (B.long r K) (B.short r.l)

def dtuckCore := B.capsule.trim e (B.dlong r dr K) (B.dshort r.l dr.l)

end Definitions

section Ordinary
variable {B : Board θ} {K d e : ℝ} {r dr : Parade θ} {x y a : Sp}

lemma fold_pull (hf : B.Fitted r.l) (x) :
    B.fold K d r (r.l.Y x) = B.tuck d (B.long r K) (B.short r.l) (B.unX x) := by
  simp only [fold, Function.comp_apply, hf.left _]

lemma fold_follow (hf : B.Fitted r.l) (x) :
    r.l.follow dr.l (B.fold K d r) (B.dfold K d e r dr) x =
      B.tuck e (B.dlong r dr K) (B.dshort r.l dr.l) (B.unX x) := by
  rw [Lilt.follow, along, dfold, hf.left, sub_add_cancel]

section
open Classical
variable {h h₀ : TenField}

lemma tuck_band (ha : a ∈ B.S.band) :
    B.tuck d h h₀ a = B.capsule.trim d h h₀ a :=
  piecewise_eq_of_mem _ _ _ ha

lemma tuck_off (ha : a ∉ B.S.band) :
    B.tuck d h h₀ a = h a :=
  piecewise_eq_of_notMem _ _ _ ha

lemma tuck_same (he : h a = h₀ a) : B.tuck d h h₀ a = h a := by
  by_cases ha : a ∈ B.S.band
  · rw [tuck_band ha, B.capsule.trim_eq_of_eq he]
  · exact tuck_off ha

lemma tuck_sector (he : EqOn h h₀ B.S.lower) (ha : a ∈ B.S.domain) :
    B.tuck d h h₀ a = B.capsule.trim d h h₀ a := by
  by_cases hlo : a ∈ B.S.lower
  · rw [B.capsule.trim_eq_of_eq (he hlo), tuck_same (he hlo)]
  · exact tuck_band ⟨ha, hlo⟩

end

/-! ## Sector agreement -/

namespace Axle

variable (b : B.Axle)
include b

lemma fold_sector (hf : B.Fitted r.l)
    (hl : EqOn (B.long r K) (B.short r.l) B.S.lower) (ha : a ∈ B.S.domain) :
    B.fold K d r (r.l.Y (B.X a)) = B.tuckCore K d r a := by
  rw [fold_pull hf, b.unX_X, tuck_sector hl ha]
  rfl

lemma dfold_sector (hf : B.Fitted r.l)
    (hl : EqOn (B.dlong r dr K) (B.dshort r.l dr.l) B.S.lower) (ha : a ∈ B.S.domain) :
    r.l.follow dr.l (B.fold K d r) (B.dfold K d e r dr) (B.X a) =
      B.dtuckCore K e r dr a := by
  rw [fold_follow hf, b.unX_X, tuck_sector hl ha]
  rfl

variable [Cusp.Engine]
variable (hf : B.Fitted r.l)
variable (hl : EqOn (B.long r K) (B.short r.l) B.S.lower)
include hf hl

lemma wave_fresh (hc : B.capsule.cusp (B.full r) = r.cusp) :
    EqOn (B.capsule.wave (B.full r) (B.tuckCore K d r))
      (B.fresh K d r) (B.sectorAt r.l) := by
  rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
  simp only [fresh, plain, Pi.add_apply, b.fold_sector hf hl ha]
  have hs : (B.full r).stem = _ := B.packet_stem ..
  have he : r.l.Y (B.X a) = (B.full r).chart a := b.Y_sector hf ha
  rw [he, B.capsule.wave_chart _ (hf.ok _), hc, hs, Pi.add_apply]
  abel

lemma dwave_fresh (hv : B.FitVar r.l dr.l)
    (hl' : EqOn (B.dlong r dr K) (B.dshort r.l dr.l) B.S.lower)
    (hc : B.capsule.dcusp (B.full r) (B.fullVar dr) = dr.cusp)
    (hd : ∀ y ∈ B.now r.l, DifferentiableAt ℝ (B.fold K d r) y) :
    EqOn (B.capsule.dwave (B.full r) (B.fullVar dr)
      (B.tuckCore K d r) (B.dtuckCore K e r dr)) (B.dfresh K d e r dr) (B.sectorAt r.l) := by
  let g := B.full r
  let v := B.fullVar dr
  have hy {a} (ha : a ∈ B.S.domain) : r.l.Y (B.X a) = g.chart a := b.Y_sector hf ha
  rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
  have hg : B.tuckCore K d r =ᶠ[𝓝 a] B.fold K d r ∘ g.chart := by
    filter_upwards [b.sector_valid.isOpen_domain.eventually_mem ha] with _ h
    rw [Function.comp_apply, ← hy h, b.fold_sector hf hl h]
  have hs : v.stem = _ := B.pvar_stem ..
  have hm : dr.l.ξ (B.X a) = v.move a := b.pvar_sector hv ha dr.pages
  have hw : g.walk v (B.tuckCore K d r) a =
      fderiv ℝ (B.fold K d r) (g.chart a) (v.move a) := by
    rw [Capsule.Packet.walk, hg.fderiv_eq]
    exact Capsule.Packet.walk_comp_chart v (hf.frame_cd.differentiable (by simp) _) hf.ok
      (hd _ (b.sectorAt_sub (b.chart_sectorAt hf ha)))

  rw [hy ha, B.capsule.dwave_chart _ _ _ (hf.ok _), hs, hc, Pi.sub_apply, hw,
      ← b.dfold_sector (d := d) hf hl' ha, Lilt.follow, along, hy ha, hm]
  simp only [dfresh, dplain, Pi.add_apply]
  abel

end Axle

/-! ## Unchanged regions -/

def tuckOff (B : Board θ) (d : ℝ) : Set Sp :=
  {x | B.unX x ∉ B.S.band ∨ 2 * d ≤ B.S.ρ (B.tag.coord x)}

namespace Axle

variable (b : B.Axle)
include b

omit b in
lemma tuck_eq (hd : 0 < d) (hx : x ∈ B.tuckOff d) (h h₀ : TenField) :
    B.tuck d h h₀ (B.unX x) = h (B.unX x) := by
  by_cases ha : B.unX x ∈ B.S.band
  · rw [tuck_band ha]
    exact B.capsule.trim_eq_left hd _ _ (by rw [B.sp_unX]; exact hx.resolve_left (not_not.mpr ha))
  · exact tuck_off ha

lemma tuckOff_chip (hx : x ∉ B.chip) : x ∈ B.tuckOff d :=
  .inl fun h => hx (b.sector_chip (b.mem_sector.mpr h.1))

lemma fold_unchanged (hf : B.Fitted r.l)
    (ht : B.tuck d (B.long r K) (B.short r.l) (B.unX x) = B.long r K (B.unX x)) :
    B.fold K d r (r.l.Y x) = r.u K (r.l.Y x) - r.cusp (r.l.Y x) - r.l.under (r.l.Y x) := by
  rw [fold_pull hf, ht]
  simp [long, tail, b.X_unX x]

lemma fresh_unchanged (hf : B.Fitted r.l)
    (ht : B.tuck d (B.long r K) (B.short r.l) (B.unX x) = B.long r K (B.unX x)) :
    B.fresh K d r (r.l.Y x) = r.u K (r.l.Y x) := by
  rw [fresh, plain, Pi.add_apply, Pi.add_apply, b.fold_unchanged hf ht]
  abel

lemma fresh_off (hf : B.Fitted r.l) (hd : 0 < d) (hx : x ∈ B.tuckOff d) :
    B.fresh K d r (r.l.Y x) = r.u K (r.l.Y x) :=
  b.fresh_unchanged hf (tuck_eq hd hx ..)

lemma dfresh_unchanged (hr : B.Showtime r) (hx : x ∈ B.E)
    (hf : B.fresh K d r =ᶠ[𝓝 (r.l.Y x)] r.u K)
    (ht : B.tuck e (B.dlong r dr K) (B.dshort r.l dr.l) (B.unX x) =
      B.dlong r dr K (B.unX x)) :
    B.dfresh K d e r dr (r.l.Y x) = r.du dr K (r.l.Y x) := by
  have hy : r.l.Y x ∈ B.now r.l := ⟨x, hx, rfl⟩
  have hg : B.fold K d r =ᶠ[𝓝 (r.l.Y x)] r.u K - r.cusp - r.l.under := by
    filter_upwards [hf] with _ h
    rw [Pi.sub_apply, Pi.sub_apply, ← h, fresh, plain, Pi.add_apply, Pi.add_apply]
    abel
  have hu := (hr.cd_u (K := K) hy).differentiableAt (by simp)
  have hc := (hr.cd_cusp hy).differentiableAt (by simp)
  rw [dfresh, dplain, Pi.add_apply, Pi.add_apply, dfold, hr.scroll.lilt.fit.left, ht,
    hg.fderiv_eq, fderiv_sub (hu.sub hc) (hr.scroll.lilt.lit.under.differentiable (by simp) _),
    fderiv_sub hu hc]
  simp only [dlong, dTail, Function.comp_apply, b.X_unX x, Pi.sub_apply, Lilt.follow, along,
    sub_apply]
  abel

lemma fresh_germ (hf : B.Fitted r.l) (hd : 0 < d) (hx : B.tuckOff d ∈ 𝓝 x) :
    B.fresh K d r =ᶠ[𝓝 (r.l.Y x)] r.u K := by
  filter_upwards [hf.Z_cd.continuous.continuousAt.eventually
    (show B.tuckOff d ∈ 𝓝 (r.l.Z (r.l.Y x)) by rwa [hf.left])] with y hy
  simpa only [hf.right _] using b.fresh_off (K := K) hf hd hy

lemma dfresh_off (hr : B.Showtime r) (hx : x ∈ B.E)
    (hd : 0 < d) (he : 0 < e) (hdx : B.tuckOff d ∈ 𝓝 x) (hex : x ∈ B.tuckOff e) :
    B.dfresh K d e r dr (r.l.Y x) = r.du dr K (r.l.Y x) :=
  b.dfresh_unchanged hr hx (b.fresh_germ hr.scroll.lilt.fit hd hdx) (tuck_eq he hex ..)

variable (hr : B.Showtime r) (hw : B.Shine 2 r.l r.w)
include hr hw

lemma fresh_collar (ha : a ∈ B.collar) :
    B.fresh K d r (r.l.Y (B.X a)) = r.u K (r.l.Y (B.X a)) := by
  apply b.fresh_unchanged hr.scroll.lilt.fit
  rw [b.unX_X]
  rcases ha with ha|ha
  · exact tuck_off (fun hh => hh.2 ha)
  · exact tuck_same (hr.long_top b hw ha.1 ha.2 K)

lemma dfresh_collar {dil : Duo (Parade θ)} {z : ℂ} {i : Bool}
    (g : B.ShowtimePair r.l z dil) (hd : B.Shine 2 r.l (dil i).w)
    (ha : a ∈ B.collar) :
    B.dfresh K d e r (dil i) (r.l.Y (B.X a)) = r.du (dil i) K (r.l.Y (B.X a)) := by
  apply b.dfresh_unchanged hr (b.collar_E ha)
  · exact b.eventually_at_Y_X hr.scroll.lilt.fit
      ((b.collar_open.eventually_mem ha).mono fun _ hy => b.fresh_collar hr hw hy)
  · rw [b.unX_X]
    rcases ha with ha|ha
    · exact tuck_off (fun hh => hh.2 ha)
    · exact tuck_same (hr.dlong_top b hw g hd ha.1 ha.2 K)

omit hr hw

lemma fresh_quiet (hf : B.Fitted r.l)
    (hg : EqOn (r.u K) r.l.g (B.now r.l)) (hc : r.cusp = r.l.cusp) :
    EqOn (B.fresh K d r) (r.u K) (B.now r.l) := by
  rintro _ ⟨x, hx, rfl⟩
  apply b.fresh_unchanged hf
  exact tuck_same (by simp [long, short, tail, b.X_unX, hg ⟨_, hx, rfl⟩, hc])

/-! ## Echo -/

variable {z : ℂ} {F G : Duo TenField}

local notation:max "echoes" z:arg => Repeats z (tx B.P 0)

lemma echo_tuck (hf : echoes z (B.X ⁻¹' B.E) F) (hg : echoes z (B.X ⁻¹' B.E) G) :
    echoes z (B.X ⁻¹' B.E) (fun i => B.tuck d (F i) (G i)) := by
  have ht : echoes z (B.X ⁻¹' B.E) (fun i => B.capsule.trim d (F i) (G i)) :=
    hf.sub ((hf.sub hg).smul (by intros; rw [sp_add, sp_tx, add_zero]))
  intro a ha
  have he : a + tx B.P 0 ∈ B.S.band ↔ a ∈ B.S.band := by
    simpa only [b.mem_band, ← b.X_add, b.unX_X] using b.band_per (B.X a)
  by_cases h : a ∈ B.S.band
  · simp only [tuck_band h, tuck_band (he.mpr h)]
    exact ht a ha
  · simp only [tuck_off h, tuck_off (mt he.mp h)]
    exact hf a ha

lemma echo_unfold (hr : B.Showtime r) (hf : echoes z (B.X ⁻¹' B.E) F) :
    echoes z (B.now r.l) (fun i => F i ∘ B.unX ∘ r.l.Z) := by
  refine hf.comp ?_ ?_
  · intro y hy
    rw [mem_preimage, Function.comp_apply, b.X_unX]
    exact hr.scroll.lilt.fit.mem_now.mp hy
  · intro y _
    simp only [Function.comp_apply, hr.scroll.lilt.Z_add, b.unX_add]

include hr

lemma echo_fold : echoes 1 (B.now r.l) (fun _ => B.fold K d r) :=
  b.echo_unfold hr (b.echo_tuck (b.echo_long hr) (b.echo_short hr.scroll.lilt))

lemma echo_plain : echoes 1 (B.now r.l) (fun _ => B.plain K d r) :=
  (hr.scroll.lilt.echo.under.mono (subset_univ _)).add (b.echo_fold hr)

lemma echo_fresh : echoes 1 (B.now r.l) (fun _ => B.fresh K d r) :=
  (b.echo_plain hr).add (hr.echo_cusp.mono (subset_univ _))

variable {dil : Duo (Parade θ)} (g : B.ShowtimePair r.l z dil)
include g

lemma echo_dfold : echoes z (B.now r.l) (fun i => B.dfold K d e r (dil i)) :=
  (b.echo_unfold hr (b.echo_tuck (b.echo_dlong hr g)
      (b.echo_dshort hr.scroll.lilt g.scroll.lilt))).sub
    ((g.scroll.lilt.echo.ξ.comp (fun _ _ => trivial) (fun y _ => hr.scroll.lilt.Z_add y)).apply_clm
      (fderiv_periodicOn (b.isOpen_now hr.scroll.lilt.fit)
        (repeats_one_diag.mp (b.echo_fold hr))))

lemma echo_dplain : echoes z (B.now r.l) (fun i => B.dplain K d e r (dil i)) :=
  (g.scroll.lilt.echo.under.mono (subset_univ _)).add (b.echo_dfold hr g)

lemma echo_dfresh : echoes z (B.now r.l) (fun i => B.dfresh K d e r (dil i)) :=
  (b.echo_dplain hr g).add (g.echo_cusp.mono (subset_univ _))

end Axle

/-! ## Outside the microscopic region -/

lemma Axle.tuckOff_germ (b : B.Axle) {d : Hy ℝ} (hd : d ≺ 1)
    {x : Hy Sp} (hx : 1 ≲ ‖B.tag.coord x‖) :
    Ev (B.tuckOff d ∈ 𝓝 x) := by
  have hl : Ev (0 < ‖B.tag.coord x‖) := by
    by_contra h
    have hg : Ev (‖B.tag.coord x‖ = 0) := (ev_not.mpr h).mono fun h =>
      le_antisymm (le_of_not_gt h) (norm_nonneg _)
    have hh : ‖B.tag.coord x‖ ≺ 1 := by ugrow [hg]
    exact hh hx
  suffices hu : Ev (∀ y, ‖B.tag.coord x‖ < 2 * ‖B.tag.coord y‖ → y ∈ B.tuckOff d) by
    filter_upwards [hl, hu] with _ hl hu
    exact mem_of_superset ((continuous_const.mul b.coord_cd.continuous.norm).continuousAt.eventually
      (lt_mem_nhds (lt_mul_of_one_lt_left hl (by norm_num : (1:ℝ) < 2)))) fun y => hu y
  refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
  by_cases hb : Ev (B.unX y ∈ B.S.band)
  · let ℓ : Hy Lens := B.focus (B.unX y)
    have he : Ev (B.Uses ℓ) := hb.mono fun h => .inr ⟨_, h, rfl⟩
    have hr := b.r_lower he (by
      simp only [ℓ, focus_x, b.X_unX]
      ugrow [hx, hy])
    have hg : Ev (2 * d < ℓ.r) := by ugrow [hd, hr, he.mono (fun h => b.r_pos h)]
    exact hg.mono fun h => .inr (by rw [← B.sp_unX]; exact h.le)
  exact (ev_not.mpr hb).mono fun h => .inl h

end Ordinary

/-! ## Families, sector and germ agreements -/

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable [Cusp.Engine]

structure Pleat (B : Board θ) (φ : Scalar) (U : Set P)
    (r : Hy (P → Parade θ)) (m : Hy (P → EnvFn)) (d : Hy ℝ) : Prop where
  axle : B.Axle
  bright : B.Bright φ
  medium : B.Medium U (fun p => (r p).l)
  roll : B.Roll φ U (fun p => (r p).toScroll)
  trim : B.Trim U r
  press : B.Press U (fun p => (r p).toScroll) m
  accurate : B.Accurate U r m
  play : Ev (∀ p ∈ U, B.capsule.cusp (B.full (r p)) = (r p).cusp)
  lock : Ev (∀ p ∈ U, EqOn (m p) B.τ.tip.env (B.sectorAt (r p).l))
  cut : B.Cut U r d

structure PleatD (B : Board θ) (z : Hy ℂ) (U : Set P)
    (r : Hy (P → Parade θ)) (m : Hy (P → EnvFn)) (d : Hy ℝ)
    (dr : Hy (P → Duo (Parade θ))) (dm : Hy (P → Duo EnvFn)) (q : Hy (P → Duo TenField))
    (e : Hy ℝ) : Prop where
  unit : ‖z‖ ≐ 1
  medium : B.MediumPair z U (fun p => (r p).l) (fun p i => (dr p i).l)
  roll : B.RollPair z U (fun p => (r p).toScroll) (fun p i => (dr p i).toScroll)
  trim : B.TrimPair z U r dr
  press : B.PressPair z U (fun p => (r p).toScroll) (fun p i => (dr p i).toScroll) m dm q
  accurate : B.AccuratePair z U r dr m dm q
  play : Ev (∀ p ∈ U, ∀ i, B.capsule.dcusp (B.full (r p)) (B.fullVar (dr p i)) = (dr p i).cusp)
  lock : Ev (∀ p ∈ U, ∀ i, EqOn (dm p i) 0 (B.sectorAt (r p).l))
  target : Ev (∀ p ∈ U, Repeats z (tx B.P 0) univ (q p))
  order : Ev (d ≤ e)
  cut (i) : B.CutVar z U r (fun p => dr p i) e (fun p => q p i)

variable {B : Board θ}
variable {φ : Scalar} {U : Set P} {r : Hy (P → Parade θ)} {m : Hy (P → EnvFn)}
variable {z : Hy ℂ} {dr : Hy (P → Duo (Parade θ))}
variable {dm : Hy (P → Duo EnvFn)} {q : Hy (P → Duo TenField)} {d e : Hy ℝ}
variable (h : B.Pleat φ U r m d)
variable (g : B.PleatD z U r m d dr dm q e)
variable {p : Hy P} (hp : Ev (p ∈ U))

local notation "β" => B.ω.poly
local notation "K" => B.ω.K

namespace Pleat

include h

lemma openU : IsOpen U := eventually_const.mp h.medium.ready.region.open_

lemma valid : θ.Valid := h.medium.ready.valid

lemma showtime : Ev (∀ p ∈ U, B.Showtime (r p)) :=
  h.trim.showtime h.roll

lemma freeze (hp : Ev (p ∈ U)) :
    B.Pleat φ U (fun _ => r p) (fun _ => m p) d where
  axle := h.axle
  bright := h.bright
  medium := h.medium.freeze hp h.medium.ready.region
  roll := h.roll.freeze hp
  trim := h.trim.freeze hp
  press := h.press.freeze hp
  accurate := h.accurate.freeze hp
  play := (h.play.and hp).mono fun h _ _ => h.1 p h.2
  lock := (h.lock.and hp).mono fun h _ _ => h.1 p h.2
  cut := h.cut.freeze hp h.cut.ready.region

lemma pos : Ev (0 < d) := h.cut.torque.pos

lemma tiny : d ≺ 1 := fun hn => h.cut.torque.tiny ((β).of_bound hn)

lemma sector : Ev (∀ p ∈ U, EqOn (B.fold K d (r p) ∘ (r p).l.Y ∘ B.X)
    (B.tuckCore K d (r p)) B.S.domain) := by
  filter_upwards [h.showtime, h.cut.torque.low.lower, h.cut.torque.high.lower]
    with _ hs h₁ h₂ p hp a ha
  exact h.axle.fold_sector (hs p hp).scroll.lilt.fit ((h₁ p hp).trans (h₂ p hp).symm) ha

end Pleat

namespace PleatD

include g

lemma showtime : Ev (∀ p ∈ U, B.ShowtimePair (r p).l z (dr p)) :=
  g.trim.showtime g.roll

lemma pos : Ev (0 < e) := (g.cut false).torque.pos

lemma tiny : e ≺ 1 := fun hn => (g.cut false).torque.tiny ((β).of_bound hn)

end PleatD

namespace Pleat

include h g

lemma dsector (i : Bool) :
    Ev (∀ p ∈ U, EqOn
      ((r p).l.follow (dr p i).l (B.fold K d (r p)) (B.dfold K d e (r p) (dr p i)) ∘ B.X)
      (B.dtuckCore K e (r p) (dr p i)) B.S.domain) := by
  filter_upwards [h.showtime, (g.cut i).torque.low.lower, (g.cut i).torque.high.lower]
    with _ hs h₁ h₂ p hp a ha
  exact h.axle.dfold_sector (hs p hp).scroll.lilt.fit ((h₁ p hp).trans (h₂ p hp).symm) ha

end Pleat

/-! ## Defects -/

section
omit [Cusp.Engine]

variable (B : Board θ)

def miss (k d : ℝ) (r : Parade θ) (m : EnvFn) :=
  ress m (B.fresh k d r)

def dmiss (k d e : ℝ) (r dr : Parade θ) (m dm : EnvFn) (q : TenField) :=
  dRess m dm (B.fresh k d r) (B.dfresh k d e r dr) - q

end

namespace Pleat
open scoped VacuumCollapse.Extensions.Matrix

include h

lemma wave :
    Ev (∀ p ∈ U, EqOn (B.capsule.wave (B.full (r p)) (B.tuckCore K d (r p)))
      (B.fresh K d (r p)) (B.sectorAt (r p).l)) := by
  filter_upwards [h.showtime, h.play, h.cut.torque.low.lower, h.cut.torque.high.lower]
    with _ hs hc h₁ h₂ p hp
  exact h.axle.wave_fresh (hs p hp).scroll.lilt.fit ((h₁ p hp).trans (h₂ p hp).symm) (hc p hp)

lemma sector_miss :
    Ev (∀ p ∈ U, EqOn ((B.miss K d (r p) (m p) ∘ (r p).l.Y) ∘ B.X)
      (B.capsule.F (B.full (r p)) (B.tuckCore K d (r p))) B.S.domain) := by
  filter_upwards [h.showtime, h.lock, h.wave] with _ hs hl hw p hp
  exact (h.axle.F_wave (hs p hp).scroll.lilt.fit (hl p hp) (hw p hp)).symm

include g

lemma sector_dmiss
    (hd : Ev (∀ p ∈ U, ∀ y ∈ B.now (r p).l, DifferentiableAt ℝ (B.fold K d (r p)) y))
    (i : Bool) :
    Ev (∀ p ∈ U, EqOn
      ((r p).l.follow (dr p i).l (B.miss K d (r p) (m p))
        (B.dmiss K d e (r p) (dr p i) (m p) (dm p i) (q p i)) ∘ B.X)
      (B.capsule.dF (B.full (r p)) (B.fullVar (dr p i)) (B.tuckCore K d (r p))
        (B.dtuckCore K e (r p) (dr p i)) - q p i ∘ (r p).l.Y ∘ B.X) B.S.domain) := by
  filter_upwards [hd, h.showtime, h.lock, h.wave, g.showtime, g.lock, g.play,
    h.cut.torque.low.lower, h.cut.torque.high.lower,
    (g.cut i).torque.low.lower, (g.cut i).torque.high.lower]
    with _ hd hs hl hw gs gl gc h₁ h₂ g₁ g₂ p hp
  have hf := (hs p hp).scroll.lilt.fit
  have hv := (gs p hp).scroll.lilt.fit i
  exact (h.axle.dF_wave hf (hl p hp) (hw p hp) hv (gl p hp i)
    (h.axle.dwave_fresh hf ((h₁ p hp).trans (h₂ p hp).symm) hv
      ((g₁ p hp).trans (g₂ p hp).symm) (gc p hp i) (hd p hp)) _).symm

omit g

lemma fit : Ev (∀ p ∈ U, B.Fitted (r p).l) :=
  h.showtime.mono fun hs p hp => (hs p hp).scroll.lilt.fit

lemma motion (b : Budget) : B.Motion b U (fun p => (r p).l) :=
  ⟨h.openU, h.fit,
    fun p hp x => (h.roll.lilt.ξ p hp x).mono_budget (Budget.base_le _),
    fun p hp x => (h.roll.lilt.ζ p hp x).mono_budget (Budget.base_le _)⟩

variable {x : Hy Sp}

/-- A neighborhood condition in reference coordinates. -/
lemma current_near (hp : Ev (p ∈ U)) {T : Hy (Set Sp)} (ht : Ev (T ∈ 𝓝 x)) :
    Ev (∀ᶠ w in 𝓝 (p, (r p).l.Y x), w.1 ∈ U ∧ (r w.1).l.Z w.2 ∈ T) := by
  have hc := ((h.motion .base).jet_ζ hp ((r p).l.Y x) 0).cd
  filter_upwards [h.fit, hp, ht, hc] with _ hf hp ht hc
  exact (continuousAt_fst.eventually (h.openU.eventually_mem hp)).and
    ((continuousAt_snd.add hc.continuousAt).eventually
      (show T ∈ 𝓝 ((r p).l.Z ((r p).l.Y x)) by rwa [(hf p hp).left]))

lemma raw (hp : Ev (p ∈ U)) (hc : 1 ≲ ‖B.tag.coord x‖) :
    Ev ((fun w => B.fresh K d (r w.1) w.2)
      =ᶠ[𝓝 (p, (r p).l.Y x)] fun w => (r w.1).u K w.2) := by
  filter_upwards [h.current_near hp (h.axle.tuckOff_germ h.tiny hc), h.fit, h.pos]
    with _ hn hf hd
  filter_upwards [hn] with w hw
  simpa only [(hf _ hw.1).right _] using h.axle.fresh_off («K» := K) (hf _ hw.1) hd hw.2

include g in
lemma raw_d (hp : Ev (p ∈ U)) (hx : Ev (x ∈ B.E)) (hc : 1 ≲ ‖B.tag.coord x‖) (i : Bool) :
    Ev ((fun w => B.dfresh K d e (r w.1) (dr w.1 i) w.2)
      =ᶠ[𝓝 (p, (r p).l.Y x)] fun w => (r w.1).du (dr w.1 i) K w.2) := by
  filter_upwards [h.current_near hp (hx.mono h.axle.isOpen_E.mem_nhds),
    h.current_near hp ((h.axle.tuckOff_germ h.tiny hc).mono (fun t => interior_mem_nhds.mpr t)),
    h.current_near hp (h.axle.tuckOff_germ g.tiny hc), h.showtime, h.pos, g.pos]
    with _ hn hd he hs h₁ h₂
  filter_upwards [hn, hd, he] with w hw hd he
  simpa only [(hs _ hw.1).scroll.lilt.fit.right _] using
    h.axle.dfresh_off («K» := K) (dr := dr w.1 i) (hs _ hw.1) hw.2 h₁ h₂
      (mem_interior_iff_mem_nhds.mp hd.2) he.2

omit h [Cusp.Engine] [NormedSpace ℝ P] in
private lemma slice {α : Type} {f g : P × Sp → α} {w : P × Sp}
    (he : f =ᶠ[𝓝 w] g) :
    (fun y => f (w.1, y)) =ᶠ[𝓝 w.2] (fun y => g (w.1, y)) :=
  (continuousAt_const.prodMk_nhds continuousAt_id).eventually he

lemma raw_miss (hp : Ev (p ∈ U)) (hc : 1 ≲ ‖B.tag.coord x‖) :
    Ev ((fun w => B.miss K d (r w.1) (m w.1) w.2)
      =ᶠ[𝓝 (p, (r p).l.Y x)] fun w => ress (m w.1) ((r w.1).u K) w.2) := by
  filter_upwards [h.raw hp hc] with _ he
  filter_upwards [eventually_eventually_nhds.mpr he] with _ hw
  rw [miss, ress, ress, WJ.j2_congr (slice hw)]

include g in
lemma raw_dmiss (hp : Ev (p ∈ U)) (hx : Ev (x ∈ B.E)) (hc : 1 ≲ ‖B.tag.coord x‖) (i : Bool) :
    Ev ((fun w => B.dmiss K d e (r w.1) (dr w.1 i) (m w.1) (dm w.1 i) (q w.1 i) w.2)
      =ᶠ[𝓝 (p, (r p).l.Y x)] fun w =>
        dRess (m w.1) (dm w.1 i) ((r w.1).u K) ((r w.1).du (dr w.1 i) K) w.2 - q w.1 i w.2) := by
  filter_upwards [h.raw hp hc, h.raw_d g hp hx hc i] with _ he hd
  filter_upwards [eventually_eventually_nhds.mpr he, eventually_eventually_nhds.mpr hd] with _ hw hd
  rw [dmiss, Pi.sub_apply, dRess, dRess, WJ.j2_congr (slice hw), WJ.j2_congr (slice hd)]

lemma j_echo (hd : Ev (∀ p ∈ U, ∀ y ∈ B.now (r p).l,
    ContDiffAt ℝ 2 (B.fresh K d (r p)) y)) :
    Ev (∀ p ∈ U, ∀ y ∈ B.now (r p).l,
      WJ.j2 (B.fresh K d (r p)) (y + tx B.P 0) = WJ.j2 (B.fresh K d (r p)) y) := by
  filter_upwards [h.showtime, hd] with _ hs hd p hp
  exact repeats_one_diag.mp ((h.axle.echo_fresh (hs p hp)).j2
    (h.axle.isOpen_now (hs p hp).scroll.lilt.fit) (fun _ => hd p hp))

lemma miss_echo (hd : Ev (∀ p ∈ U, ∀ y ∈ B.now (r p).l,
    ContDiffAt ℝ 2 (B.fresh K d (r p)) y)) :
    Ev (∀ p ∈ U, ∀ y ∈ B.now (r p).l,
      B.miss K d (r p) (m p) (y + tx B.P 0) = B.miss K d (r p) (m p) y) := by
  filter_upwards [h.j_echo hd, h.accurate.echo] with _ hj hm p hp y hy
  simp only [miss, ress, hm p hp y, hj p hp y hy]

open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

include g in
lemma dmiss_echo
    (hd : Ev (∀ p ∈ U, ∀ y ∈ B.now (r p).l, ContDiffAt ℝ 2 (B.fresh K d (r p)) y))
    (gd : Ev (∀ p ∈ U, ∀ i, ∀ y ∈ B.now (r p).l,
      ContDiffAt ℝ 2 (B.dfresh K d e (r p) (dr p i)) y)) :
    Ev (∀ p ∈ U, Repeats z (tx B.P 0) (B.now (r p).l)
      (fun i => B.dmiss K d e (r p) (dr p i) (m p) (dm p i) (q p i))) := by
  filter_upwards [h.showtime, g.showtime, gd, h.j_echo hd, h.accurate.echo,
    g.accurate.echo, g.target] with _ hs gs gd hj hm gm gq p hp
  have hg := (h.axle.echo_dfresh (hs p hp) (gs p hp)).j2
    (h.axle.isOpen_now (hs p hp).scroll.lilt.fit) (gd p hp)
  refine ((((gm p hp).mono (subset_univ _)).prodMk hg).apply_clm
      (L := fun x => fderiv ℝ EAlg.Reduced.form.resid (m p x, WJ.j2 (B.fresh K d (r p)) x)) ?_).sub
    ((gq p hp).mono (subset_univ _))
  exact fun y hy => by rw [hm p hp y, hj p hp y hy]

end Pleat

end Board
end

/-!
# Exterior estimates for the clipped tails and equation errors

Away from the red ray the raw fields and defects are smooth to all
standard orders (in particular, no cost of high-order unzooming here).
The clipping correction vanishes identically there. On the core sector
we use the high weight after clipping, and the corresponding clipped
residual estimates; thus we really can take many more derivatives than
the order of decay of the cusp.
-/

section
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Topology SmoothBranching.Ultra Branching.Wedge SmoothBranching.Wedge Set Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open Function (uncurry)

/-! ## Strict jet estimates -/

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

def Frail (b : Budget) (k : ℕ) (a : Hy ℝ) (f : Hy (E → F)) (x : Hy E) :=
  Ev (ContDiffAt ℝ k f x) ∧ jnorm k f x ≺[b] a

namespace Frail

variable {b : Budget} {j k : ℕ} {a w : Hy ℝ} {f g : Hy (E → F)} {x y : Hy E}

lemma of_jet (hf : JetAt b k w f x) (hw : w ≺[b] a) : Frail b k a f x :=
  ⟨hf.cd, fun h => hw (h.trans hf.bound)⟩

lemma smaller (h : Frail b k a f x) : ∃ w : Hy ℝ, w ≺[b] a ∧ JetAt b k w f x :=
  ⟨_, h.2, h.1, .rfl⟩

lemma mono (h : Frail b k w f x) (ha : w ≲[b] a) : Frail b k a f x :=
  ⟨h.1, fun hn => h.2 (ha.trans hn)⟩

lemma jet (h : Frail b k a f x) : JetAt b k a f x := ⟨h.1, h.2.bound⟩

lemma of_le (h : Frail b k a f x) (hle : j ≤ k) : Frail b j a f x :=
  let ⟨_, hw, hf⟩ := h.smaller
  of_jet (hf.of_le (.of_forall hle)) hw

lemma congr (h : Frail b k a f x) (he : Ev (g =ᶠ[𝓝 x] f)) : Frail b k a g x :=
  let ⟨_, hw, hf⟩ := h.smaller
  of_jet (hf.congr he) hw

lemma congr_point (h : Frail b k a f x) (he : Ev (x = y)) : Frail b k a f y :=
  let ⟨_, hw, hf⟩ := h.smaller
  of_jet (hf.congr_point he) hw

lemma comp_centered {f : Hy (E → F)} {g : Hy (F → G)} (h : Frail b k a g (f x))
    (hf : JetAt b k 1 (fun z => f z - f x) x) : Frail b k a (fun z => g (f z)) x :=
  let ⟨_, hw, hg⟩ := h.smaller
  of_jet (hg.comp_centered hf (.const k)) hw

lemma combined {w' : Hy ℝ} (hw : w ≺[b] a) (hw' : w' ≺[b] a) :
    ∃ c : Hy ℝ, c ≺[b] a ∧ w ≲[b] c ∧ w' ≲[b] c := by
  by_cases h : w ≲[b] w'
  · exact ⟨_, hw', h, .rfl⟩
  · exact ⟨_, hw, .rfl, Budget.StrictBound.bound h⟩

lemma add (h : Frail b k a f x) (h' : Frail b k a g x) : Frail b k a (f + g) x :=
  let ⟨_, hw, hf⟩ := h.smaller
  let ⟨_, hw', hg⟩ := h'.smaller
  let ⟨_, hc, h₁, h₂⟩ := combined hw hw'
  of_jet ((hf.mono h₁).add (hg.mono h₂)) hc

lemma sub (h : Frail b k a f x) (h' : Frail b k a g x) : Frail b k a (f - g) x :=
  let ⟨_, hw, hf⟩ := h.smaller
  let ⟨_, hw', hg⟩ := h'.smaller
  let ⟨_, hc, h₁, h₂⟩ := combined hw hw'
  of_jet ((hf.mono h₁).sub (hg.mono h₂)) hc

lemma shrink (h : Frail b k a f x) (b' : Budget) (hb : b' ≤ b) :
    Frail b' k a f x := ⟨h.1, fun hn => h.2 (hn.mono hb)⟩

lemma base (h : Frail b k a f x) : Frail .base k a f x :=
  h.shrink _ (Budget.base_le _)

end Frail

namespace Board

variable {P R : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable [NormedAddCommGroup R] [NormedSpace ℝ R]
variable {θ : Turf} {B : Board θ}

namespace Motion

variable {b : Budget} {U : Set P} {p : Hy P} {x : Hy Sp}
  {l dl : Hy (P → Lilt θ)} {a v w : Hy ℝ} {k : ℕ} {f g : Hy (P → Sp → R)}

lemma frail (hm : B.Motion b U l) (hp : Ev (p ∈ U))
    (h : Frail b k a (fun u => f u.1 ((l u.1).Y u.2)) (p, x)) :
    Frail b k a (uncurry f) (p, (l p).Y x) :=
  let ⟨_, hw, hf⟩ := h.smaller
  Frail.of_jet (hm.euler hp hf) hw

lemma frail_d (hm : B.Motion b U l) (hp : Ev (p ∈ U))
    (h : Frail b (k+1) v (fun u => f u.1 ((l u.1).Y u.2)) (p, x))
    (hd : Frail b k a (fun u => (l u.1).follow (dl u.1) (f u.1) (g u.1) u.2) (p, x))
    (hv : JetAt b k w (fun u => (dl u.1).ξ u.2) (p, x))
    (ha : v * w ≲[b] a) :
    Frail b k a (uncurry g) (p, (l p).Y x) := by
  obtain ⟨v', hv', hf⟩ := h.smaller
  obtain ⟨a', ha', hg⟩ := hd.smaller
  have hs : v' * w ≺[b] a := by ugrow [hv', ha', ha]
  obtain ⟨_, hc, h₁, h₂⟩ := Frail.combined hs ha'
  exact Frail.of_jet (hm.euler_d hp hf (hg.mono h₂) hv h₁) hc

lemma frailA (hm : B.Motion b U l) (hp : Ev (p ∈ U)) {f : Hy (P → Pad → R)} {t : Hy ℝ}
    (h : Frail b k a (fun u => f u.1 ((l u.1).YA u.2)) (p, x, t)) :
    Frail b k a (uncurry f) (p, (l p).Y x, t) :=
  let ⟨_, hw, hf⟩ := h.smaller
  Frail.of_jet (hm.eulerA hp hf) hw

lemma frailA_d (hm : B.Motion b U l) (hp : Ev (p ∈ U)) {f g : Hy (P → Pad → R)} {t : Hy ℝ}
    (h : Frail b (k+1) v (fun u => f u.1 ((l u.1).YA u.2)) (p, x, t))
    (hd : Frail b k a (fun u => (l u.1).followA (dl u.1) (f u.1) (g u.1) u.2) (p, x, t))
    (hv : JetAt b k w (fun u => (dl u.1).ξ u.2) (p, x))
    (ha : v * w ≲[b] a) :
    Frail b k a (uncurry g) (p, (l p).Y x, t) := by
  obtain ⟨v', hv', hf⟩ := h.smaller
  obtain ⟨a', ha', hg⟩ := hd.smaller
  have hs : v' * w ≺[b] a := by ugrow [hv', ha', ha]
  obtain ⟨_, hc, h₁, h₂⟩ := Frail.combined hs ha'
  exact Frail.of_jet (hm.eulerA_d hp hf (hg.mono h₂) hv h₁) hc

end Motion

/-! ## Convenient context for estimates -/

lemma Bright.sound (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] {φ : Scalar}
    (hb : B.Bright φ) (U : Set P) :
    B.Sound .base 1 1 U 0 (fun _ => φ) where
  flat p _ x hx := by
    simpa [fee] using! jet_const_family p (hb.1 x hx)
  band p _ x hx := by
    simpa [feeBand, fee] using! jet_const_family p (hb.2 x hx)

lemma feePos (B : Board θ) (z : Hy ℂ) (x : Hy Sp) : Ev (0 < B.fee z x) :=
  .of_forall (Real.exp_pos _)

variable [Cusp.Engine]

variable {φ : Scalar} {U : Set P} {r : Hy (P → Parade θ)} {m : Hy (P → EnvFn)}
variable {z : Hy ℂ} {dr : Hy (P → Duo (Parade θ))}
variable {dm : Hy (P → Duo EnvFn)} {q : Hy (P → Duo TenField)} {d e : Hy ℝ}
variable (h : B.Pleat φ U r m d)
variable (g : B.PleatD z U r m d dr dm q e)
variable {p : Hy P} {x : Hy Sp} (hp : Ev (p ∈ U)) (hx : Ev (x ∈ B.E))
variable (hc : 1 ≲ ‖B.tag.coord x‖)

local notation "β" => B.ω.poly
local notation "K" => B.ω.K
local notation "px" => (p, x)
local notation "py" => (p, Lilt.Y (Scroll.l (Parade.toScroll (r p))) x)
local notation "fareX" => B.fee z x

include g in
lemma PleatD.jet_dξ (hp : Ev (p ∈ U)) (x : Hy Sp) (b : Budget) (i : Bool) :
    AllJetAt b (B.fee z x) (fun u => (dr u.1 i).l.ξ u.2) (p, x) := by
  simpa only [one_mul] using!
    ((g.roll.lilt i).ξ p hp x).mono_budget (Budget.base_le b)

namespace Pleat

variable {b : Budget} {k : ℕ}

include h hp

lemma current {f : Hy (P → Sp → R)}
    (hf : JetAt b k 1 (fun u => f u.1 ((r u.1).l.Y u.2)) px) :
    JetAt b k 1 (uncurry f) py :=
  (h.motion b).euler hp hf

include g in
lemma current_d {i : Bool} {f df : Hy (P → Sp → R)}
    (hf : JetAt b (k+1) 1 (fun u => f u.1 ((r u.1).l.Y u.2)) px)
    (hg : JetAt b k fareX (fun u => (r u.1).l.follow (dr u.1 i).l (f u.1) (df u.1) u.2) px) :
    JetAt b k fareX (uncurry df) py :=
  (h.motion b).euler_d hp (dl := fun t => (dr t i).l) hf hg (g.jet_dξ hp x b i k)
    (.of_ev_eq (.of_forall (one_mul _)))

variable [FiniteDimensional ℝ P]

include hx hc

lemma ref_deg :
    AllJetAt .base 1 (fun u => (r u.1).l.g ((r u.1).l.Y u.2)) px := by
  intro k
  simpa [fee] using! h.axle.soft_jet h.roll.lilt.g h.roll.lilt.under hp hx k (.inl hc)

lemma jet_g : AllJetAt .base 1 (fun u => (r u.1).l.g u.2) py :=
  fun k => h.current hp (f := fun t => (r t).l.g) (h.ref_deg hp hx hc k)

include g in
lemma jet_dg (i : Bool) : AllJetAt .base fareX (fun u => (dr u.1 i).l.g u.2) py := by
  intro k
  refine h.current_d g hp (i := i) (f := fun t => (r t).l.g)
    (df := fun t => (dr t i).l.g) (h.ref_deg hp hx hc _) ?_
  simpa only [one_mul] using!
    h.axle.soft_jet (g.roll.lilt i).g (g.roll.lilt i).under hp hx k (.inl hc)

/-! ### Phase -/

lemma phase_ref :
    AllJetAt B.ω.slim B.ω.a (fun u => (r u.1).w.φ ((r u.1).l.Y u.2) - φ u.2) px := by
  intro k
  simpa [fee] using! h.axle.sound_jet h.roll.phase hp hx k (.inl hc)

lemma phase_base :
    AllJetAt .base 1 (fun u => (r u.1).w.φ ((r u.1).l.Y u.2)) px := by
  intro k
  have hb : JetAt .base k 1 (fun u => φ u.2) px := by
    simpa [fee] using! h.axle.sound_jet (h.bright.sound P U) hp hx k (.inl hc)
  have hg := Frail.of_jet (a := 1) (h.phase_ref hp hx hc k)
    (fun hn => B.ω.a_sub (hn.mono B.ω.slim_le))
  exact (hg.base.jet.add hb).congr (.of_forall (.of_forall fun _ => (sub_add_cancel ..).symm))

lemma jet_phase : AllJetAt .base 1 (fun u => (r u.1).w.φ u.2) py :=
  fun k => h.current hp (f := fun t => (r t).w.φ) (h.phase_base hp hx hc k)

section
include g

lemma jet_dphase (i : Bool) : AllJetAt .base fareX (fun u => (dr u.1 i).w.φ u.2) py := by
  intro k
  refine h.current_d g hp (i := i) (f := fun t => (r t).w.φ)
    (df := fun t => (dr t i).w.φ) (h.phase_base hp hx hc _) ?_
  have hs : B.ω.a * fareX ≺[B.ω.slim] fareX := by
    ugrow [B.feePos z x, B.ω.a_sub, B.ω.slim_le]
  exact (Frail.of_jet (h.axle.sound_jet (g.roll.phase i) hp hx k (.inl hc)) hs).base.jet

/-- Sharper phase estimate when the twist has unit norm and the variation
in slots has an extra amplitude gain. -/
lemma sharp_dphase (i : Bool) (hz : Ev (‖z‖ = 1))
    (hv : AllJetAt B.ω.slim B.ω.a (fun u => (dr u.1 i).l.ξ u.2) px) :
    AllJetAt B.ω.slim B.ω.a (fun u => (dr u.1 i).w.φ u.2) py := by
  have hs : B.ω.a * fareX ≲[B.ω.slim] B.ω.a := by
    apply Budget.Bound.of_ev_eq
    filter_upwards [hz] with _ hz
    simp [fee, fare, rate, hz]
  intro k
  exact (h.motion _).euler_d hp (dl := fun t => (dr t i).l)
    (f := fun t => (r t).w.φ) (g := fun t => (dr t i).w.φ)
    ((h.phase_base hp hx hc _).mono_budget (Budget.base_le _))
    ((h.axle.sound_jet (g.roll.phase i) hp hx k (.inl hc)).mono hs)
    (hv k) (.of_ev_eq (.of_forall (one_mul _)))

end

/-! ### Amplitude -/

lemma amp_ref (t : Hy ℝ) :
    AllJetAt B.ω.slim B.ω.a (fun u => (r u.1).w.amp ((r u.1).l.YA u.2)) (p, x, t) := by
  intro k
  simpa [fee] using! h.axle.soundA_jet h.roll.amp hp hx t k (.inl hc)

lemma jet_amp (t : Hy ℝ) :
    AllJetAt B.ω.slim B.ω.a (fun u => (r u.1).w.amp u.2) (p, (r p).l.Y x, t) :=
  fun k => (h.motion _).eulerA hp (f := fun t => (r t).w.amp) (h.amp_ref hp hx hc t k)

include g in
lemma jet_damp (i : Bool) (t : Hy ℝ) :
    AllJetAt B.ω.slim (B.ω.a * fareX) (fun u => (dr u.1 i).w.amp u.2) (p, (r p).l.Y x, t) :=
  fun k => (h.motion _).eulerA_d hp (dl := fun t => (dr t i).l)
    (f := fun t => (r t).w.amp) (g := fun t => (dr t i).w.amp)
    (h.amp_ref hp hx hc t _) (h.axle.soundA_jet (g.roll.amp i) hp hx t k (.inl hc))
    (g.jet_dξ hp x _ i k) .rfl

/-! ### Negligible errors -/

omit hc

lemma wing (k : ℕ) (hc : 1 ≲ ‖B.tag.coord x‖ ∨ (k : ℝ) ≤ B.baseDrop) :
    Frail β k 1 (fun u => (r u.1).plus.wing u.2) py := by
  obtain ⟨a, -, ha, hw⟩ := h.trim.wing
  exact (h.motion _).frail hp (f := fun t => (r t).plus.wing)
    (Frail.of_jet (h.axle.sound_jet hw hp hx k hc) (by simpa [fee] using! ha))

include g in
private lemma negligible_d {f df : Hy (P → Sp → R)} {n : ℝ} {i : Bool}
    (hc : 1 ≲ ‖B.tag.coord x‖ ∨ ((k+1 : ℕ) : ℝ) ≤ n)
    (hf : ∃ a : Hy ℝ, Ev (0 < a) ∧ a ≺[β] 1 ∧
      B.Sound β a 1 U n (fun t => f t ∘ (r t).l.Y))
    (hdf : ∃ a : Hy ℝ, Ev (0 < a) ∧ a ≺[β] 1 ∧
      B.Sound β a z U n (fun t => (r t).l.follow (dr t i).l (f t) (df t))) :
    Frail β k fareX (uncurry df) py := by
  obtain ⟨a, -, ha, hw⟩ := hf
  obtain ⟨a', -, ha', hw'⟩ := hdf
  refine (h.motion β).frail_d (dl := fun t => (dr t i).l) (v := 1) hp (f := f) ?_ ?_
    (g.jet_dξ hp x _ i k) (.of_ev_eq (.of_forall (one_mul _)))
  · exact Frail.of_jet (h.axle.sound_jet hw hp hx _ hc) (by simpa [fee] using! ha)
  · exact Frail.of_jet (h.axle.sound_jet hw' hp hx k
      (hc.imp_right fun hn => le_trans (Nat.cast_le.mpr k.le_succ) hn))
      (by ugrow [ha', B.feePos z x])

include g in
lemma dwing (i : Bool) (k : ℕ) (hc : 1 ≲ ‖B.tag.coord x‖ ∨ ((k+1 : ℕ) : ℝ) ≤ B.baseDrop) :
    Frail β k fareX (fun u => (dr u.1 i).plus.wing u.2) py :=
  h.negligible_d g hp hx hc (f := fun t => (r t).plus.wing)
    (df := fun t => (dr t i).plus.wing) (i := i) h.trim.wing (g.trim.wing i)

include hc

lemma away_miss (k : ℕ) :
    Frail β k 1 (fun u => B.miss K d (r u.1) (m u.1) u.2) py := by
  obtain ⟨a, -, ha, hw⟩ := h.accurate.err
  exact ((h.motion _).frail hp (f := fun t => ress (m t) ((r t).u K))
    (Frail.of_jet (h.axle.sound_jet hw hp hx k (.inl hc)) (by simpa [fee] using! ha))).congr
      (h.raw_miss hp hc)

include g in
lemma away_dmiss (i : Bool) (k : ℕ) :
    Frail β k fareX
      (fun u => B.dmiss K d e (r u.1) (dr u.1 i) (m u.1) (dm u.1 i) (q u.1 i) u.2) py :=
  (h.negligible_d g hp hx (.inl hc) (i := i)
      (f := fun t => ress (m t) ((r t).u K))
      (df := fun t => dRess (m t) (dm t i) ((r t).u K) ((r t).du (dr t i) K) - q t i)
      h.accurate.err (g.accurate.err i)).congr
    (h.raw_dmiss g hp hx hc i)

end Pleat

/-! ## Evaluating fast waves -/

omit [Cusp.Engine] in
private lemma amp_theta {a : Hy ℝ} {y : Hy Pad} {b : Budget} {f : Hy (P → Pad → R)}
    (h : AllJetAt b a (uncurry f) (p, y)) :
    AllJetAt b a (fun u => WJ.dTheta (f u.1) u.2) (p, y) := by
  have hd := h.fderiv.clm_apply_const (c := (0, 0, 1)) (.const _)
  simp only [one_mul] at hd
  refine hd.congr ((h 1).cd.mono fun hc =>
    (hc.eventually (by simp)).mono fun u hu => ?_)
  have hg := (hu.differentiableAt (by simp)).hasFDerivAt.comp
    (f := fun y => (u.1, y)) u.2 ((hasFDerivAt_const ..).prodMk (hasFDerivAt_id _))
  exact DFunLike.congr_fun hg.fderiv _

namespace Pleat

variable [FiniteDimensional ℝ P]
include h hp hx hc

private lemma eval_fast {f : Hy (P → Pad → R)} {a : Hy ℝ}
    (hf : ∀ t : Hy ℝ, AllJetAt β a (uncurry f) (p, (r p).l.Y x, t)) :
    AllJetAt β a (fun u => f u.1 (WJ.angle (r u.1).w.φ K⁻¹ u.2)) py := by
  let i : Hy (P × Sp → ℝ) := fun u => K⁻¹⁻¹ * (r u.1).w.φ u.2
  have hk : ‖K⁻¹⁻¹‖ ≲[β] 1 := by ugrow [B.ω.K_poly]
  have hi : AllJetAt β 1 i py :=
    ((AllJetAt.const hk).smul
      ((h.jet_phase hp hx hc).mono_budget (Budget.base_le _))).mono
        (.of_ev_eq (.of_forall (one_mul _)))
  have hz : AllJetAt β 1 (fun u => u - py) py := Ride.centered_id
  exact (hf (i py)).comp_centered (x := py) (f := fun u => (u.1, u.2, i u))
    (hz.fst.prodMk (hz.snd.prodMk (hi.sub (.const hi.val))))

private lemma amp_poly (t : Hy ℝ) :
    AllJetAt β 1 (fun u => (r u.1).w.amp u.2) (p, (r p).l.Y x, t) :=
  ((h.jet_amp hp hx hc t).mono_budget (B.ω.slim_le.trans B.ω.sub_le)).mono B.ω.a_poly.1

lemma jet_fast : AllJetAt β 1 (fun u => (r u.1).w.fast K u.2) py := by
  have hm := h.eval_fast hp hx hc (f := fun t => (r t).w.amp) (h.amp_poly hp hx hc)
  have hk : ‖K⁻¹‖ ≲[β] 1 := by ugrow [B.ω.K_poly]
  exact ((AllJetAt.const hk).smul hm).mono (.of_ev_eq (.of_forall (one_mul _)))

include g in
lemma jet_dfast (i : Bool) :
    AllJetAt β fareX (fun u => (r u.1).w.dfast (dr u.1 i).w K u.2) py := by
  have hm := h.eval_fast hp hx hc (f := fun t => (dr t i).w.amp) (fun t =>
    (h.jet_damp g hp hx hc i t).mono_budget (B.ω.slim_le.trans B.ω.sub_le))
  have hd := h.eval_fast hp hx hc (f := fun t => WJ.dTheta (r t).w.amp)
    (fun t => amp_theta (f := fun t => (r t).w.amp) (h.amp_poly hp hx hc t))
  have hφ := (h.jet_dphase g hp hx hc i).mono_budget (Budget.base_le β)
  have hk : ‖K⁻¹‖ ≲[β] 1 := by ugrow [B.ω.K_poly]
  exact (((AllJetAt.const hk).smul hm).mono (by ugrow [B.ω.a_poly])).add
    ((hφ.smul hd).mono (.of_ev_eq (.of_forall (mul_one _))))

lemma away_u : AllJetAt β 1 (fun u => B.fresh K d (r u.1) u.2) py := by
  have hg := (h.jet_g hp hx hc).mono_budget (Budget.base_le β)
  have hf := h.jet_fast hp hx hc
  exact ((hg.add hf).add (fun k => (h.wing hp hx k (.inl hc)).jet)).congr (h.raw hp hc)

include g in
lemma away_du (i : Bool) :
    AllJetAt β fareX (fun u => B.dfresh K d e (r u.1) (dr u.1 i) u.2) py := by
  have hg := (h.jet_dg g hp hx hc i).mono_budget (Budget.base_le β)
  have hf := h.jet_dfast g hp hx hc i
  exact ((hg.add hf).add (fun k => (h.dwing g hp hx i k (.inl hc)).jet)).congr (h.raw_d g hp hx hc i)

end Pleat

/-! ## Access to playback bounds -/

omit [Cusp.Engine] in
lemma Axle.tag_lipschitz (b : B.Axle) {x y : Hy Sp} {C : ℝ}
    (hx : Ev (‖sp x‖ ≤ C)) (hy : Ev (‖sp y‖ ≤ C)) :
    ‖B.tag.coord x - B.tag.coord y‖ ≲ ‖x - y‖ := by
  let L : Sp →ₗ[ℝ] V 3 := ⟨⟨sp, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have hv : Convex ℝ {v : Sp | ‖sp v‖ ≤ C} := by
    simpa only [Metric.closedBall, dist_zero_right] using!
      (convex_closedBall 0 C).linear_preimage L
  refine Budget.bound_base.mp (segment_lipschitz fun z hz => b.coord_jet _ (C := C) ?_ 1)
  filter_upwards [hx, hy, hz] with _ hx hy hz using hv.segment_subset hx hy hz

namespace Pleat

include h hp

lemma Z_lipschitz (x y : Hy Sp) : ‖(r p).l.Z x - (r p).l.Z y‖ ≲ ‖x - y‖ := by
  have hs : ‖(r p).l.ζ x - (r p).l.ζ y‖ ≲ ‖x - y‖ :=
    Budget.bound_base.mp (segment_lipschitz fun z _ => jet_slice ((h.motion .base).jet_ζ hp z) 1)
  refine Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_) (.add .rfl hs)
  exact .of_forall fun [UIdx] => by
    simpa only [Lilt.Z, Pi.add_apply, id_eq, add_sub_add_comm x _ y] using
      norm_add_le (x - y) ((r p).l.ζ x - (r p).l.ζ y)

include hx hc in
lemma off_lower :
    1 ≲ ‖(r p).l.Y x - (B.full (r p)).i.tip ((r p).l.Y x 0)‖ := by
  let a : Hy Sp := tx (x 0) 0
  have hb : Ev (sp a ∈ B.M.box B.tag) := .of_forall (by intro; rw [sp_tx]; exact h.axle.zero_box)
  have he := h.axle.tag_lipschitz (hx.mono h.axle.E_sp)
    (hb.mono fun hb => h.axle.chip_sp (h.axle.X_box_chip hb))
  simp only [h.axle.tag_X, a, sp_tx, sub_zero] at he
  refine (hc.trans he).trans ?_
  refine Bound.trans (.of_abs_le ?_)
    (h.Z_lipschitz hp ((r p).l.Y x) ((B.full (r p)).i.tip ((r p).l.Y x 0)))
  filter_upwards [hb, h.fit, hp] with _ hb hf hp
  have hf := hf p hp
  have hg : (r p).l.Y (B.X a) = (B.full (r p)).i.tip ((r p).l.Y x 0) := by
    rw [h.axle.Y_box hf hb, hf.Y_time, Frame.chart_tx]
    rfl
  rw [← hg, hf.left, hf.left]

variable [Capsule.ForwardAPI]
variable {y : Hy Sp}

omit [Capsule.ForwardAPI] in
lemma cusp_germ (y : Hy Sp) :
    Ev ((fun u => (r u.1).cusp u.2) =ᶠ[𝓝 (p, y)] fun u =>
      B.capsule.cusp (B.full (r u.1)) u.2) := by
  filter_upwards [hp, h.play] with _ hp he
  exact (continuousAt_fst.eventually (h.openU.eventually_mem hp)).mono fun _ hw =>
    congrFun (he _ hw).symm _

lemma cusp (y : Hy Sp) :
    JetAt β (θ.S - 40 : ℕ) 1 (fun u => (r u.1).cusp u.2) (p, y) :=
  (h.cut.ready.forward.ripple.global_ p hp y).congr (h.cusp_germ hp y)

lemma cusp_away (hs : Ev (‖sp y‖ ≤ 0.5))
    (he : 1 ≲ ‖y - (B.full (r p)).i.tip (y 0)‖) :
    AllJetAt β 1 (fun u => (r u.1).cusp u.2) (p, y) :=
  (h.cut.ready.forward.ripple.away p hp y hs ((β).of_bound he)).congr (h.cusp_germ hp y)

section
include g

omit [Capsule.ForwardAPI] in
lemma dcusp_germ (i : Bool) (y : Hy Sp) :
    Ev ((fun u => (dr u.1 i).cusp u.2) =ᶠ[𝓝 (p, y)] fun u =>
      B.capsule.dcusp (B.full (r u.1)) (B.fullVar (dr u.1 i)) u.2) := by
  filter_upwards [hp, g.play] with _ hp he
  exact (continuousAt_fst.eventually (h.openU.eventually_mem hp)).mono fun _ hw =>
    congrFun (he _ hw i).symm _

lemma dcusp (i : Bool) (y : Hy Sp) :
    JetAt β (θ.S - 40 : ℕ) (B.fee z y) (fun u => (dr u.1 i).cusp u.2) (p, y) :=
  ((h.cut.ready.forwardD (g.cut i).variation).ripple.global_ p hp y).congr
    (h.dcusp_germ g hp i y)

lemma dcusp_away (i : Bool) (hs : Ev (‖sp y‖ ≤ 0.5))
    (he : 1 ≲ ‖y - (B.full (r p)).i.tip (y 0)‖) :
    AllJetAt β (B.fee z y) (fun u => (dr u.1 i).cusp u.2) (p, y) :=
  ((h.cut.ready.forwardD (g.cut i).variation).ripple.away p hp y hs
    ((β).of_bound he)).congr (h.dcusp_germ g hp i y)

end

omit [Capsule.ForwardAPI] in
lemma Y_fee (z : Hy ℂ) (x : Hy Sp) :
    Ev (B.fee z ((r p).l.Y x) = B.fee z x) := by
  filter_upwards [h.fit, hp] with _ hf hp
  rw [fee, (hf p hp).Y_time, fee]

omit [Capsule.ForwardAPI] in
lemma Y_sp (hx : Ev (x ∈ B.E)) : Ev (‖sp ((r p).l.Y x)‖ ≤ 0.5) := by
  filter_upwards [h.fit, hp, hx] with _ hf hp hx
  exact (h.axle.now_sp (hf p hp) ⟨_, hx, rfl⟩).trans (by norm_num)

omit [Capsule.ForwardAPI] in
lemma under (y : Hy Sp) :
    AllJetAt .base 1 (fun u => (r u.1).l.under u.2) (p, y) :=
  (h.cut.ready.stem p hp y (.of_forall trivial)).congr
    (.of_forall (.of_forall fun u => congrFun (B.packet_stem (r u.1).l _).symm _))

include g in
omit h [Capsule.ForwardAPI] in
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board.PleatD.under (i : Bool) (y : Hy Sp) :
    AllJetAt .base (B.fee z y) (fun u => (dr u.1 i).l.under u.2) (p, y) :=
  ((g.medium.variation i).stem p hp y (.of_forall trivial)).congr
    (.of_forall (.of_forall fun u => congrFun (B.pvar_stem (dr u.1 i).l _).symm _))

include hx hc

variable [FiniteDimensional ℝ P]

lemma away_fold :
    AllJetAt β 1 (fun u => B.fold K d (r u.1) u.2) py :=
  (((h.away_u hp hx hc).sub
    (h.cusp_away hp (h.Y_sp hp hx) (h.off_lower hp hx hc))).sub
      ((h.under hp _).mono_budget (Budget.base_le _))).congr
    (.of_forall (.of_forall fun u => by
      simp [fresh, plain]))

include g in
lemma away_dfold (i : Bool) :
    AllJetAt β fareX (fun u => B.dfold K d e (r u.1) (dr u.1 i) u.2) py :=
  have hy := h.Y_fee hp z x
  have hc' := h.dcusp_away g hp i (h.Y_sp hp hx) (h.off_lower hp hx hc)
  (((h.away_du g hp hx hc i).sub (hc'.mono (.of_ev_eq hy))).sub
      (((g.under hp i _).mono (.of_ev_eq hy)).mono_budget (Budget.base_le _))).congr
    (.of_forall (.of_forall fun u => by
      simp [dfresh, dplain]))

end Pleat

/-! ## The core sector -/

namespace Pleat

variable {b : Budget} {k : ℕ}

include h hp

variable (hs : Ev (B.unX x ∈ B.S.domain))

include hx hs

lemma from_slot {f g : Hy (P → Sp → R)} {a : Hy ℝ}
    (he : Ev (∀ p ∈ U, EqOn (f p ∘ B.X) (g p) B.S.domain))
    (hg : JetAt b k a (uncurry g) (p, B.unX x)) :
    JetAt b k a (uncurry f) px := by
  have hg' : JetAt b k a (fun u => f u.1 (B.X u.2)) (p, B.unX x) :=
    hg.congr (filter_all _ =>
      ((h.openU.prod h.axle.sector_valid.isOpen_domain).eventually_mem ⟨¡hp, ¡hs⟩).mono
        fun _ ht => (¡he) _ ht.1 ht.2)
  have hz : AllJetAt b 1 (fun u => u - px) px := Ride.centered_id
  have hz' := jet_const_family p (h.axle.unX_jet b (hx.mono h.axle.E_sp))
  exact (hg'.comp_centered (x := px) (f := fun u => (u.1, B.unX u.2))
    ((hz.fst.prodMk hz') k) (.const k)).congr
    (.of_forall (.of_forall fun u => by simp [uncurry, h.axle.X_unX]))

lemma from_slot_frail {f g : Hy (P → Sp → R)} {a : Hy ℝ}
    (he : Ev (∀ p ∈ U, EqOn (f p ∘ B.X) (g p) B.S.domain))
    (hg : Frail b k a (uncurry g) (p, B.unX x)) :
    Frail b k a (uncurry f) px :=
  let ⟨_, ha, hf⟩ := hg.smaller
  Frail.of_jet (h.from_slot hp hx hs he hf) ha

variable [Capsule.ClipAPI]

lemma core_fold (hk : k ≤ θ.prominence + 4) :
    JetAt β k 1 (fun u => B.fold K d (r u.1) ((r u.1).l.Y u.2)) px :=
  h.from_slot hp hx hs (f := fun p => B.fold K d (r p) ∘ (r p).l.Y) h.sector
    (h.cut.trimmed.high.jet (.of_forall h.openU) h.axle.sector_valid.wvalid k
      (.of_forall (by intro; exact_mod_cast hk)) hp hs)

include g in
lemma core_dfold (hk : k ≤ θ.prominence) (i : Bool) :
    JetAt β k fareX (fun u => B.dfold K d e (r u.1) (dr u.1 i) u.2) py := by
  refine h.current_d g hp (f := fun t => B.fold K d (r t))
    (df := fun t => B.dfold K d e (r t) (dr t i)) (i := i)
    (h.core_fold hp hx hs (by omega)) ?_
  exact h.from_slot hp hx hs (h.dsector g i)
    ((h.cut.trimmedD (g.cut i) g.order).high.jet (.of_forall h.openU) h.axle.sector_valid.wvalid k
      (.of_forall (by intro; exact_mod_cast hk)) hp hs)

lemma core_miss (hk : k ≤ θ.prominence - 10) :
    Frail β k 1 (fun u => B.miss K d (r u.1) (m u.1) ((r u.1).l.Y u.2)) px := by
  have ht := h.cut.trimmed.close p hp _ hs
  dsimp only at ht
  simp only [Pi.sub_apply, Pi.zero_apply, sub_zero] at ht
  exact h.from_slot_frail hp hx hs h.sector_miss (Frail.of_le ht hk)

omit hs
variable [Capsule.ForwardAPI] [FiniteDimensional ℝ P]

lemma jet_fold (hk : k ≤ θ.prominence + 4) :
    JetAt β k 1 (fun u => B.fold K d (r u.1) u.2) py := by
  by_cases hc : 1 ≲ ‖B.tag.coord x‖
  · exact h.away_fold hp hx hc k
  exact h.current hp (f := fun t => B.fold K d (r t))
    (h.core_fold hp hx (h.axle.tiny_sector (hx.mono fun t => t.1) hc) hk)

include g in
lemma jet_dfold (hk : k ≤ θ.prominence) (i : Bool) :
    JetAt β k fareX (fun u => B.dfold K d e (r u.1) (dr u.1 i) u.2) py := by
  by_cases hc : 1 ≲ ‖B.tag.coord x‖
  · exact h.away_dfold g hp hx hc i k
  exact h.core_dfold g hp hx (h.axle.tiny_sector (hx.mono fun t => t.1) hc) hk i

omit [Capsule.ForwardAPI] in
lemma frail_miss (hk : k ≤ θ.prominence - 10) :
    Frail β k 1 (fun u => B.miss K d (r u.1) (m u.1) u.2) py := by
  by_cases hc : 1 ≲ ‖B.tag.coord x‖
  · exact h.away_miss hp hx hc k
  exact (h.motion _).frail hp (f := fun t => B.miss K d (r t) (m t))
    (h.core_miss hp hx (h.axle.tiny_sector (hx.mono fun t => t.1) hc) hk)

omit hx

variable {y : Hy Sp}

omit [Capsule.ForwardAPI] [Capsule.ClipAPI] [FiniteDimensional ℝ P] in
lemma now_pull (hy : Ev (y ∈ B.now (r p).l)) :
    ∃ x : Hy Sp, Ev (x ∈ B.E) ∧ Ev ((p, (r p).l.Y x) = (p, y)) ∧ Ev (x 0 = y 0) := by
  refine ⟨(r p).l.Z y, ?_, ?_, ?_⟩
  · exact filter_all _ => ((¡h.fit) p ¡hp).mem_now.mp ¡hy
  · exact filter_all _ => congrArg _ (((¡h.fit) p ¡hp).right y)
  · exact filter_all _ => ((¡h.fit) p ¡hp).Z_time y

omit hp in
lemma diff_fold : Ev (∀ p ∈ U, ∀ y ∈ B.now (r p).l, DifferentiableAt ℝ (B.fold K d (r p)) y) := by
  refine ev_forall.mpr fun p => ev_imp.mpr fun hp => ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
  obtain ⟨x, hx, he, -⟩ := h.now_pull hp hy
  exact ((h.jet_fold hp hx (k := 1) (by omega)).congr_point he).cd.mono fun hc =>
    (hc.differentiableAt (by simp)).comp y ((differentiableAt_const _).prodMk differentiableAt_id)

include hx g in
lemma frail_dmiss (hk : k + 1 ≤ θ.prominence - 10) (i : Bool) :
    Frail β k fareX
      (fun u => B.dmiss K d e (r u.1) (dr u.1 i) (m u.1) (dm u.1 i) (q u.1 i) u.2) py := by
  by_cases hc : 1 ≲ ‖B.tag.coord x‖
  · exact h.away_dmiss g hp hx hc i k
  have hs := h.axle.tiny_sector (hx.mono fun t => t.1) hc
  refine (h.motion β).frail_d (dl := fun t => (dr t i).l) hp
    (f := fun t => B.miss K d (r t) (m t))
    (g := fun t => B.dmiss K d e (r t) (dr t i) (m t) (dm t i) (q t i))
    (h.core_miss hp hx hs hk) ?_ (g.jet_dξ hp x _ i k) (.of_ev_eq (.of_forall (one_mul _)))
  exact h.from_slot_frail hp hx hs (h.sector_dmiss g h.diff_fold i)
    (Frail.of_le ((h.cut.trimmedD (g.cut i) g.order).close p hp _ hs) (by omega))

omit hp

/-! ## Summary -/

lemma grain_plain (hk : k ≤ θ.prominence + 4) :
    Grain β U (fun p => B.now (r p).l) 1 k (fun p => B.plain K d (r p)) := by
  intro p hp y hy
  obtain ⟨x, hx, he, -⟩ := h.now_pull hp hy
  exact ((h.under hp y k).mono_budget (Budget.base_le _)).add ((h.jet_fold hp hx hk).congr_point he)

include g in
lemma grain_dplain (hk : k ≤ θ.prominence) (i : Bool) :
    Grain β U (fun p => B.now (r p).l) (fare B.P z) k
      (fun p => B.dplain K d e (r p) (dr p i)) := by
  intro p hp y hy
  obtain ⟨x, hx, he, ht⟩ := h.now_pull hp hy
  exact ((g.under hp i y k).mono_budget (Budget.base_le _)).add
    (((h.jet_dfold g hp hx hk i).congr_point he).mono (.of_ev_eq (ht.mono (congrArg _))))

omit [Capsule.ForwardAPI] in
lemma grain_miss (hk : k ≤ θ.prominence - 10) :
    ∃ c : Hy ℝ, c ≺[β] 1 ∧ Ev (0 < c) ∧ Grain β U (fun p => B.now (r p).l)
      (fun _ => c * 1) k (fun p => B.miss K d (r p) (m p)) := by
  refine Grain.smaller (A := 1) (fun p hp y hy => ?_)
  obtain ⟨x, hx, he, -⟩ := h.now_pull hp hy
  have ht := (h.frail_miss hp hx hk).congr_point he
  exact ⟨ht.1, .inr ht.2⟩

include g in
lemma grain_dmiss (hk : k + 1 ≤ θ.prominence - 10) (i : Bool) :
    ∃ c : Hy ℝ, c ≺[β] 1 ∧ Ev (0 < c) ∧ Grain β U (fun p => B.now (r p).l)
      (fun t => c * fare B.P z t) k
      (fun p => B.dmiss K d e (r p) (dr p i) (m p) (dm p i) (q p i)) := by
  refine Grain.smaller (fun p hp y hy => ?_)
  obtain ⟨x, hx, he, ht⟩ := h.now_pull hp hy
  have hf := ((h.frail_dmiss g hp hx hk i).congr_point he).mono (a := B.fee z y)
    (.of_ev_eq (ht.mono (congrArg _)))
  exact ⟨hf.1, .inr hf.2⟩

end Pleat
end Board
end

/-!
# Smallness estimates and safety of the clipped exterior

For the fast estimate, pass to a lens and there contract again by the
inverse oscillation frequency. In that scale the wave has jointly bounded
jets (with the lens weight and fast amplitude prefactor). Returning to
unscaled spacetime charges one inverse contracted radius per derivative;
the lens weight absorbs even the worst-case lens-radius losses. This gives
the desired estimate back on ordinary balls zoomed at the inverse frequency,
without any separation condition between frequency and red-ray distance.
-/

namespace Board
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Topology SmoothBranching.Ultra Branching.Wedge SmoothBranching.Wedge Set Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {θ : Turf}

/-! ## Isotropic contraction -/

section Shrink

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {b : Budget} {a s : Hy ℝ} {f : Hy (E → F)} {x : Hy E}

private def dil (s : ℝ) (x v : E) := x + s⁻¹ • v

@[simp] private lemma dil_zero (s : ℝ) (x : E) : dil s x 0 = x := by simp [dil]

private lemma d_dil (hd : Ev (ContDiffAt ℝ 1 f x)) (s : Hy ℝ) :
    Ev (∀ᶠ v in 𝓝 (0:E), HasFDerivAt (fun v => f (dil s x v))
      (s⁻¹ • fderiv ℝ f (dil s x v)) v) := by
  filter_upwards [hd] with i hh
  unfold dil
  have h : ContDiffAt ℝ 1 (fun v => f (x + s⁻¹ • v)) 0 :=
    ContDiffAt.comp (f := dil s x) _ (by simpa)
      (contDiffAt_const.add (contDiffAt_id.const_smul _))
  filter_upwards [h.eventually (by decide)] with v hv
  rw [← fderiv_comp_add_left, ← fderiv_comp_smul]
  exact (hv.differentiableAt (by decide)).hasFDerivAt

private lemma dil_jet {k : ℕ}
    (hf : ∀ j : ℕ, j ≤ k → JetAt b j (a * s ^ j) f x) :
    JetAt b k a (fun v => f (dil s x v)) 0 := by
  induction k generalizing F a with
  | zero =>
    refine .of_order_zero ((hf 0 le_rfl).cd.mono fun h => ?_) ?_
    · exact ContDiffAt.comp (f := dil s x) _ (by simpa)
        (contDiffAt_const.add (contDiffAt_id.const_smul _))
    · simpa using (hf 0 le_rfl).val
  | succ k ih =>
    have hd : JetAt b k (a*s) (fun v => fderiv ℝ f (dil s x v)) 0 :=
      ih (fun j hj => by
        simpa only [pow_succ', ← mul_assoc] using! (hf (j+1) (by omega)).fderiv)
    exact ((hd.const_smul (c := s⁻¹) .rfl).mono (by ugrow [])).of_hasFDerivAt
      (by simpa using (hf 0 (Nat.zero_le _)).val)
      (d_dil (by simpa using (hf 1 (by omega)).cd) s)

private lemma dil_phase (hs : 1 ≲[b] s) (hf : AllJetAt b 1 f x) :
    AllJetAt b s⁻¹ (fun v => f (dil s x v) - f x) 0 := by
  intro k
  have hd : JetAt b k 1 (fun v => fderiv ℝ f (dil s x v)) 0 :=
    dil_jet (fun j _ => (hf.fderiv j).mono (by simpa using hs.pow j))
  refine (((hd.const_smul (c := s⁻¹) .rfl).mono (.of_ev_eq (.of_forall (mul_one _)))).of_hasFDerivAt
    ?_ ?_).of_le (.of_forall (Nat.le_succ _))
  · simp only [dil_zero, sub_self, norm_zero]; exact .zero
  · exact (d_dil (f := f) (by simpa using (hf 1).cd) s).mono fun h =>
      h.mono fun _ hv => hv.sub_const _

private lemma dil_ride (hs : Ev (0 < s)) (hs' : 1 ≲[b] s) (x : Hy E) :
    Ride b 1 s (fun _ => dil s x) 0 := by
  let I := ContinuousLinearMap.id ℝ E
  have hI : ‖I‖ ≲[b] 1 := .const _
  refine Ride.affine x (L := s⁻¹ • I) (M := s • I) ?_ ?_ ?_ hs'
  · simp only [norm_smul]; ugrow [hs', hI]
  · simp only [norm_smul]; ugrow [hI]
  · exact hs.mono fun h => ContinuousLinearMap.ext fun _ => inv_smul_smul₀ h.ne' _

end Shrink

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable [Cusp.Engine]
variable {B : Board θ}
variable {φ : Scalar} {U : Set P} {r : Hy (P → Parade θ)} {m : Hy (P → EnvFn)}
variable {z : Hy ℂ} {dr : Hy (P → Duo (Parade θ))}
variable {dm : Hy (P → Duo EnvFn)} {q : Hy (P → Duo TenField)} {d e : Hy ℝ}
variable (h : B.Pleat φ U r m d)
variable (g : B.PleatD z U r m d dr dm q e)
variable {p : Hy P} {x : Hy Sp} (hp : Ev (p ∈ U)) (hx : Ev (x ∈ B.E))
variable (hc : 1 ≲ ‖B.tag.coord x‖)

local notation "β" => B.ω.poly
local notation "K" => B.ω.K
local notation "px" => (p, x)
local notation "py" => (p, Lilt.Y (Scroll.l (Parade.toScroll (r p))) x)
local notation "fareX" => B.fee z x
local notation "τ" => B.ω.sub
local notation "a₀" => B.ω.a

namespace Pleat
open SmoothBranching.Ultra.Extensions
open scoped SmoothBranching.Ultra.UPar

variable {ℓ : Hy Lens} (he : Ev (B.Uses ℓ))

include h hp he

private lemma cam_phase :
    AllJetAt τ 1 (fun u => (r u.1).w.φ ((r u.1).l.Y (ℓ.cam u.2))) (p, ℓ.dot) := by
  have hg := (h.roll.phase.uses hp he).mono_budget B.ω.slim_le
  have hf := ((h.bright.sound P U).uses hp he).mono_budget (Budget.base_le τ)
  simp [fee] at hg hf
  exact ((hg.mono B.ω.a_sub.bound).add hf).congr
    (.of_forall (.of_forall fun _ => (sub_add_cancel ..).symm))

variable [FiniteDimensional ℝ P]

private lemma cam_fast (k : ℕ) :
    JetAt τ k ((K⁻¹ * a₀ * K ^ k) * ℓ.r ^ (B.baseDrop - k))
      (fun u => (r u.1).w.fast K u.2) (p, (r p).l.Y ℓ.x) := by
  have hk := B.ω.K_sub.bound
  let v : Hy (P × Sp → P × Sp) := dil K (p, ℓ.dot)
  let t : Hy (P × Sp → ℝ) := fun u =>
    K⁻¹⁻¹ * (r (v u).1).w.φ ((r (v u).1).l.Y (ℓ.cam (v u).2))
  have ht : AllJetAt τ 1 (fun u => t u - t 0) 0 :=
    ((((dil_phase hk (h.cam_phase hp he)).const_smul (c := K) .rfl).mono
      (by ugrow [])).congr (.of_forall (.of_forall fun u => by simp [t, v, mul_sub])))
  have hv : AllJetAt τ 1 (fun u => v u - v 0) 0 := by
    have hz : AllJetAt τ 1 (fun u : P × Sp => u) 0 := .id (.const _)
    exact ((hz.const_smul (c := K⁻¹) .rfl).mono (by ugrow [hk])).congr
      (.of_forall (.of_forall fun _ => by simp [v, dil]))
  have ha := (h.roll.amp.uses hp he (t 0)).mono_budget B.ω.slim_le
  simp [fee] at ha
  have ha' := ((ha.congr_point ?_).comp_centered
    (x := 0) (f := fun u => ((v u).1, (v u).2, t u))
    (hv.fst.prodMk (hv.snd.prodMk ht))).const_smul (c := K⁻¹) .rfl
  · have hm := (h.axle.warp_rest 1 (h.motion τ) hp he).joint
    have heq : Ev ((p, ℓ.dot) = v 0) := .of_forall (dil_zero ..).symm
    have hi := Ride.comp (hm.congr_point heq) (dil_ride B.ω.K_pos hk _)
    refine ((hi.raw_base (f := fun u => (r u.1).w.fast K u.2) ha' k).mono
      (.of_ev_eq ?_)).congr_point ?_
    · filter_upwards [he] with i hℓ
      rw [Real.rpow_sub (h.axle.r_pos hℓ), Real.rpow_natCast, mul_pow K, inv_pow,
        div_eq_mul_inv]
      ring
    · exact .of_forall (by intro; simp only [Function.comp_apply, dil_zero]; rfl)
  · exact .of_forall (by intro; simp [v])

omit he
include hx

lemma fast_cd (k : ℕ) :
    Ev (ContDiffAt ℝ k (fun u => (r u.1).w.fast K u.2) py) := by
  obtain ⟨_, he, hx⟩ := exists_lens hx
  exact ((h.cam_fast hp he k).congr_point (hx.mono fun h => by rw [h])).cd

lemma fast_raw {k : ℕ} (hk : (k : ℝ) ≤ B.baseDrop) :
    JetAt τ k (K⁻¹ * a₀ * K ^ k) (fun u => (r u.1).w.fast K u.2) py := by
  obtain ⟨ℓ, he, hx⟩ := exists_lens hx
  have hr : ℓ.r ^ (B.baseDrop - k) ≲ 1 := .of_abs_le (he.mono fun he => by
    rw [abs_of_pos (Real.rpow_pos_of_pos (h.axle.r_pos he) _), abs_one]
    exact Real.rpow_le_one (h.axle.r_pos he).le (h.axle.r_le he) (sub_nonneg.mpr hk))
  exact ((h.cam_fast hp he k).congr_point (hx.mono fun h => by rw [h])).mono (by ugrow [hr])

lemma fast_zoom {k : ℕ} (hk : (k : ℝ) ≤ B.baseDrop) :
    JetAt τ k (K⁻¹ * a₀) (fun u => (r p).w.fast K ((r p).l.Y x + K⁻¹ • u)) 0 := by
  apply dil_jet (f := (r p).w.fast K)
  intro j hj
  have hj' : (j : ℝ) ≤ B.baseDrop := (Nat.cast_le.mpr hj).trans hk
  have hi : JetAt τ j 1 (fun u => (p, u) - py) ((r p).l.Y x) := by
    simp only [Prod.mk_sub_mk, sub_self]
    exact JetAt.zero.prodMk (Ride.centered_id j)
  exact (h.fast_raw hp hx hj').comp_centered (f := fun u => (p, u)) hi (.const _)

omit hx

omit hp [FiniteDimensional ℝ P] in
private lemma focus_tiny (hc : ‖B.tag.coord x‖ ≺ 1) :
    (B.focus (B.unX x)).r ≲ ‖B.tag.coord x‖ := by
  have h0 : Near (𝓝 0) (B.tag.coord x) :=
    near_nhds_iff.mpr (by simpa)
  have hd : ContDiff ℝ 1 B.S.ρ := h.axle.sector_valid.weights.contDiff_rho.comp contDiff_sp
  have hz : B.S.ρ 0 = 0 := by simp [Sector.ρ]
  have hc' := (((hd.differentiable (by decide) 0).isBigO_sub.comp_tendsto h0.tendsto).norm_right)
  refine Bound.of_big ?_
  change (fun _ => B.S.ρ (sp (B.unX x))) =O[uf] _
  simpa only [← h.axle.tag_X, h.axle.X_unX, hz, sub_zero, Function.comp_def] using hc'

omit hp [FiniteDimensional ℝ P] in
lemma amp_lower :
    Ev (∀ p ∈ U, ∀ a ∈ B.S.lower, ∀ t, (r p).w.amp ((r p).l.Y (B.X a), t) = 0) := by
  filter_upwards [h.roll.shine zero_lt_one] with _ hh p hp a ha
  exact hh p hp _ (h.axle.sector_sub ⟨a, h.axle.sector_valid.lower_subset ha, rfl⟩)
    (fun hg => h.axle.low ha hg.2.1)

omit [FiniteDimensional ℝ P] in
lemma fast_germ_low (hs : Ev (B.unX x ∈ B.S.lower)) :
    Ev ((fun u => (r u.1).w.fast K u.2) =ᶠ[𝓝 py] 0) := by
  have ht := h.current_near hp (T := B.unX ⁻¹' B.S.lower) (hs.mono fun hs =>
    (h.axle.sector_valid.isOpen_lower.preimage h.axle.unX_cd.continuous).mem_nhds hs)
  filter_upwards [ht, h.amp_lower, h.fit] with _ ht hh hf
  filter_upwards [ht] with u hu
  have ha := hh u.1 hu.1 _ hu.2
  rw [h.axle.X_unX, (hf _ hu.1).right] at ha
  exact (congrArg (K⁻¹ • ·) (ha _)).trans (smul_zero _)

include hx

lemma fast_tiny {k n : ℕ} (hk : (5:ℝ) * k + n ≤ B.baseDrop)
    (hc : ‖B.tag.coord x‖ ≲ a₀) :
    JetAt .base k (a₀ ^ n) (fun u => (r u.1).w.fast K u.2) py := by
  have hc' : ‖B.tag.coord x‖ ≺ 1 := by ugrow [hc, B.ω.a_sub]
  by_cases hs : Ev (B.unX x ∈ B.S.lower)
  · exact JetAt.zero.congr (h.fast_germ_low hp hs)
  let ℓ : Hy Lens := B.focus (B.unX x)
  have he : Ev (B.Uses ℓ) :=
    ((h.axle.tiny_sector (hx.mono fun t => t.1) hc').and (ev_not.mpr hs)).mono
      fun h => uses_focus h
  refine (Frail.of_jet (h.cam_fast hp he k) ?_).base.jet.congr_point
    (.of_forall (by intro; simp [ℓ, focus_x, h.axle.X_unX]))
  have hh : ℓ.r ^ (B.baseDrop - k) ≲ a₀ ^ (4*k + n) := by
    refine Bound.trans (.of_abs_le ?_) (((h.focus_tiny hc').trans hc).pow (4*k+n))
    filter_upwards [he] with i he
    rw [abs_of_pos (Real.rpow_pos_of_pos (h.axle.r_pos he) _)]
    apply le_trans _ (le_abs_self _)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (h.axle.r_pos he) (h.axle.r_le he)
      (by push_cast; linarith only [hk])
  have heq : Ev (a₀ ^ (4*k + n) = (K ^ k)⁻¹ * a₀ ^ n) :=
    B.ω.a_pow.mono fun he => by rw [pow_add, pow_mul, he, inv_pow]
  have hp' : Ev (0 < a₀ ^ n) := B.ω.a_pos.mono (pow_pos · n)
  ugrow [hh, heq, hp', B.ω.a_sub, B.ω.K_sub]

/-! ## No appreciable change at ordinary orders -/

omit hx

omit h hp [Cusp.Engine] [FiniteDimensional ℝ P] in
lemma gauge_power (pos : Ev (0 < d)) (tiny : d ≺[β] 1)
    {c : ℝ} (hc : 0 < c) : d ^ c ≺[β] 1 := by
  intro hn
  obtain ⟨n, hn'⟩ := exists_nat_gt (1 / c)
  apply tiny
  have hb : (d ^ c)^n ≲ d := by
    apply Bound.of_abs_le
    have hg : Ev (d < 1) :=
      (near_zero_iff.mpr tiny.strict).tendsto.eventually (gt_mem_nhds zero_lt_one)
    filter_upwards [hg, pos] with _ hg hp
    rw [← Real.rpow_mul_natCast hp.le, abs_of_pos hp, abs_of_pos (Real.rpow_pos_of_pos hp _)]
    exact Real.rpow_le_self_of_le_one hp.le hg.le ((div_le_iff₀' hc).mp hn'.le)
  exact (show 1 ≲[β] (d ^ c)^n by simpa using hn.pow n).trans ((β).of_bound hb)

omit hp [FiniteDimensional ℝ P] in
lemma gauge_tiny {c : ℝ} (hc : 0 < c) : d ^ c ≺[β] 1 :=
  gauge_power h.pos h.cut.torque.tiny hc

omit [FiniteDimensional ℝ P] in
lemma cuspBright : Cusp.Bright θ B.S.r := by
  suffices hh : Ev (Cusp.Bright θ B.S.r) from eventually_const.mp hh
  filter_upwards [h.cut.ready.rates, h.cut.ready.well, hp] with i hr hw hp
  change Cusp.Bright θ B.capsule.S.r
  rw [← hr p hp]
  exact (hw p hp).bright

omit [FiniteDimensional ℝ P] in
lemma lead : B.baseDrop ≤ B.capsule.lead := by
  have hs := (abs_lt.mp (h.cuspBright hp).near).1
  have h₀ := (h.axle.sector_valid.α 0).2
  have h₁ := (h.axle.sector_valid.α 1).2
  have hS : (1000:ℝ) < θ.S := by upar at h.valid.tower
  unfold Turf.Splan at hs
  change 0.94 * _ ≤ B.S.r.s - 1/2 - (B.S.r.α 0 + B.S.r.α 1)/2
  linarith only [hs, h₀, h₁, hS]

variable [Capsule.ClipAPI] {k : ℕ}
include hx

omit [FiniteDimensional ℝ P] in
lemma change_film (hs : Ev (B.unX x ∈ B.S.domain)) (hk : (k : ℝ) ≤ B.baseDrop) :
    Frail β k 1 (fun u => (B.fresh K d (r u.1) - (r u.1).u K) ((r u.1).l.Y u.2)) px := by
  have hα : 0 < θ.α := by unfold Turf.α; positivity
  have hk' := (hk.trans (h.lead hp)).trans
    (le_add_of_nonneg_right (show 0 ≤ 0.1 * θ.α by positivity))
  have hj := h.cut.trimmed.change.jet (.of_forall h.openU) h.axle.sector_valid.wvalid k
    (.of_forall hk') hp hs
  refine h.from_slot_frail hp hx hs (f := fun p => (B.fresh K d (r p) - (r p).u K) ∘ (r p).l.Y)
    ?_ (Frail.of_jet hj ?_)
  · filter_upwards [h.sector] with i he p hp a ha
    have hg := he p hp ha
    simp only [Function.comp_apply] at hg
    change _ = B.tuckCore K d (r p) a - B.long (r p) K a
    simp only [Function.comp_apply, Pi.sub_apply, fresh, plain, Pi.add_apply, hg, long, tail]
    abel
  · simpa using h.gauge_tiny (show 0 < 0.01 * θ.α by positivity)

omit [FiniteDimensional ℝ P] in
lemma change_tiny (hk : (k : ℝ) ≤ B.baseDrop) :
    Frail β k 1 (fun u => B.fresh K d (r u.1) u.2 - (r u.1).u K u.2) py := by
  by_cases hc : 1 ≲ ‖B.tag.coord x‖
  · exact (Frail.of_jet JetAt.zero (w := 0) (by ugrow [])).congr
      ((h.raw hp hc).mono fun he => he.mono fun _ hu => sub_eq_zero.mpr hu)
  have hs := h.axle.tiny_sector (hx.mono fun t => t.1) hc
  refine (h.motion _).frail (f := fun p => B.fresh K d (r p) - (r p).u K) hp ?_
  exact h.change_film hp hx hs hk

lemma eval_tiny (hk : (k : ℝ) ≤ B.baseDrop) :
    Frail β k 1 (fun u => B.fresh K d (r u.1) u.2 -
      ((r u.1).l.g u.2 + (r u.1).w.fast K u.2)) py := by
  refine ((h.change_tiny hp hx hk).add (h.wing hp hx k (.inr hk))).congr
    (.of_forall (.of_forall fun _ => ?_))
  simp [Parade.u, ← sub_sub]

lemma diff_small :
    Frail .base 1 1 (fun u => B.fresh K d (r u.1) u.2 - (r u.1).l.g u.2) py := by
  have hk : ((1:ℕ) : ℝ) ≤ B.baseDrop := by unfold baseDrop; upar at h.valid.tower
  have hf := Frail.of_jet (a := 1) (h.fast_raw hp hx hk) (by ugrow [B.ω.a_sub])
  refine (((h.eval_tiny hp hx hk).base).add hf.base).congr
    (.of_forall (.of_forall fun _ => ?_))
  simp [← sub_sub]

omit hx hp

lemma safe : Ev (∀ p ∈ U, ∀ y ∈ B.now (r p).l, EAlg.Reduced.Good (B.fresh K d (r p) y)) := by
  obtain ⟨S, hc, hgood, hv⟩ := h.roll.valid
  refine ev_forall.mpr fun p => ev_imp.mpr fun hp => ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
  obtain ⟨x, hx, he⟩ := h.now_pull hp hy
  obtain ⟨w, hw, hj⟩ := ((h.diff_small hp hx).congr_point he.1).smaller
  have hd : Near (𝓝 0) (B.fresh K d (r p) y - (r p).l.g y) := by
    apply near_nhds_iff.mpr
    simp only [dist_zero_right]
    ugrow [hj.val, hw]
  obtain ⟨c, hc, hg⟩ := hc.exists_near (x := (r p).l.g y) (filter_all _ => (¡hv) p ¡hp y ¡hy)
  have hf : Near (𝓝 c) (B.fresh K d (r p) y) := by
    simpa using! hd.tendsto.add hg.tendsto
  exact hf.tendsto.eventually (EAlg.Reduced.isOpen_good.eventually_mem (hgood c hc))

end Pleat
end Board

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior
