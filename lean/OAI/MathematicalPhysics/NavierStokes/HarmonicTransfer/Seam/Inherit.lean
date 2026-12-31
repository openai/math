module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.QuietBankFreezing
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Gap.RestorationCriterion
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Gap.Exterior
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Cavity.Vacuum
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.GapPlatform
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Gap.RibbonSeparationPrinciple

/-!
# Vacuum inheritance at the quiet seam

Paper II A14. Transfer the actual exterior vacuum (and its two
branch continuations) off the old quiet reference to one off the
new frozen rail. Change units at the same time. This uses
'refilling' on a fixed ribbon defined by geometry only.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Seam
open Analysis.AsymptoticField Slot Gap Set
open scoped Matrix

variable [Scale] [Params] [MovingLoop] [MovingLoop.Wind] [Floe]

/-- Chart point of new collar → chart point of old collar. -/
def coord (y : AsymptoticVector3) : AsymptoticVector3 := ![ξ (y 0), y 1, oldHeight (y 0) (y 2)]

/-- Closed ribbon swept by the recentering, in old chart coordinates. -/
def ribbon : Set AsymptoticVector3 := {y | y 2 ∈ uIcc 0 (h₀ (y 0))}

def anchor (y : AsymptoticVector3) : AsymptoticVector3 := Gap.chart ((ChargingGeometry.calm, 0), y)

/-- From slot units to terminal units. -/
def convert (z : 𝓡 × AsymptoticVector3) : 𝓡 × AsymptoticVector3 :=
  (z.1 / (rStar * vStar), vStar⁻¹ • z.2)

/-!
## Taking samples for the inherited exterior

The sample at an old point is taken either on the old exterior,
or on the appropriate branch of the ribbon swept between the
old reference cut and the new frozen rail.
-/

namespace Inheritance

def face (y : AsymptoticVector3) : Side := if 0 ≤ h₀ (y 0) then .inner else .outer

open Classical in
def sample (v : AsymptoticVector3 → 𝓡 × AsymptoticVector3)
    (w : Side → AsymptoticVector3 → 𝓡 × AsymptoticVector3)
    (x : AsymptoticVector3) : 𝓡 × AsymptoticVector3 :=
  if hx : x ∈ anchor '' ribbon then
    w (face hx.choose) hx.choose
  else v x

end Inheritance

/-- Sample the quiet vacuum to supply exterior values in terminal
units. The sampling locations depend on space only. -/
def below (v : AsymptoticVector3 → 𝓡 × AsymptoticVector3)
    (w : Side → AsymptoticVector3 → 𝓡 × AsymptoticVector3)
    (x : AsymptoticVector3) : 𝓡 × AsymptoticVector3 :=
  convert (Inheritance.sample v w (rStar • x))

/-- Transfer both exterior and branches through recentering and unit change. -/
def heritage (π : Gap.Panel → Gap.Panel) (V : Vacuum) : Vacuum :=
  (fun s => below (slice V.1 (π s.1)) (fun i => slice (V.2 i) (π s.1)) s.2,
   fun i s => convert (V.2 i (π s.1, coord s.2)))

namespace Inheritance

-- Use uniform seam-geometry context in stretches of this file,
-- including on intermediate estimates that don't need all its hypotheses.

omit [Params] in
theorem sample_far {x} (hx : x ∉ anchor '' ribbon) (v w) :
    sample v w x = v x := dite_eq_right hx

omit [Params] in
theorem sample_near {x} (hx : x ∈ anchor '' ribbon) :
    ∃ y ∈ ribbon, anchor y = x ∧ ∀ v w, sample v w x = w (face y) y :=
  ⟨_, hx.choose_spec.1, hx.choose_spec.2, fun _ _ => dite_eq_left hx⟩

open MovingLoop Room
variable {p : Gap.Panel}

omit [Params] [Floe] in
theorem stands (hp : RestAt p.1 ChargingGeometry.calm) (y) :
    Gap.chart (p, y) = anchor y := by
  simp only [Gap.chart, anchor, MovingLoop.chart, hp.Y, hp.nu]

omit [Params] [Floe] in
theorem holds {t} (hp : RestAt t ChargingGeometry.calm) (x) :
    width (t, x) = width (ChargingGeometry.calm, x) := by
  simp only [width, hp.g, show r (t, x) = r
    (ChargingGeometry.calm, x) from congrArg Prod.fst (hp.Y _)]

variable [Room] [EmissionCurve] [Iced]

omit [Floe] [EmissionCurve] [Iced] in
theorem depth (x) :
    ‖width (ChargingGeometry.calm, x)‖ = Real.exp (-0.1) * ‖r (ChargingGeometry.calm, x)‖ := by
  rw [norm_width, weight, ite_eq_right
    (by norm_num [ChargingGeometry.calm, ChargingGeometry.join]), mul_one]

theorem tiny (x) : ‖h₀ x‖ < ‖width (ChargingGeometry.calm, x)‖ := by
  rw [depth]
  exact (Iced.freeze.jet x).norm.trans_lt
    (mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr (by norm_num [Ex.N])) (r_norm_pos _))

theorem ribbon_width {y} (hy : y ∈ ribbon) :
    |y 2| < width (ChargingGeometry.calm, y 0) := by
  have z := (abs_zero (α := 𝓡)).trans_lt (width_pos (ChargingGeometry.calm, y 0))
  have h := col_abs_lt (width_pos _).le (tiny (y 0))
  exact abs_lt.mpr (ordConnected_Ioo.uIcc_subset (abs_lt.mp z) (abs_lt.mp h) hy)

theorem ribbon_size {y} (hy : y ∈ ribbon) : ‖anchor y‖ ≤ 1 :=
  (Gap.range (wide_lt (tube_sub (tube_iff.mpr
    ⟨mem_univ (ChargingGeometry.calm, 0), ribbon_width hy⟩)))).1

end Inheritance
end HarmonicTransfer.Seam

end

/-!
## Transfer at the quiet seam

1. On the quiet family of collars, `sample` refills from the
   reference cut to a cut at `h₀`.
2. Change units from slot to terminal.
3. Change chart coordinates, restricting to a smaller tube that
   is now centered on the rail.
-/

noncomputable section

namespace HarmonicTransfer.Seam.Inheritance

open Analysis.AsymptoticField Slot Gap Set Filter
open scoped Matrix Topology

variable [Scale] [Params]

public theorem regular : Regular Seam.convert :=
  ((RegularOn.id.fst).div (.const _) (fun _ _ =>
    (mul_pos rStar_pos vStar_pos).ne')).prod ((RegularOn.const _).smul RegularOn.id.snd)

@[expose] public def via (f : AsymptoticVector3 → AsymptoticVector3) (s : Spot) : Spot := (s.1, f s.2)

theorem harmonic {X f : AsymptoticVector3 → AsymptoticVector3}
    {φ : AsymptoticVector3 → 𝓡} {v : AsymptoticVector3 → AsymptoticVector3} {x}
    (h : LayerPotential.HarmonicAt X φ v (f x))
    (hf : RegularAt f x) (hX : RegularAt X (f x)) (hφ : RegularAt φ (f x)) (hv : RegularAt v (f x)) :
    LayerPotential.HarmonicAt (fun y => rStar⁻¹ • X (f y))
      (fun y => φ (f y) / (rStar * vStar)) (fun y => vStar⁻¹ • v (f y)) x := by
  have d (a) : HasRegularDerivAlongAt x a f (dirDerivWithin univ a f x) := ⟨hf, rfl⟩
  have ds {g : AsymptoticVector3 → AsymptoticVector3} (hg : RegularAt g (f x)) (u : 𝓡) (a) :
      dirDerivWithin univ a (fun y => u • g (f y)) x =
        u • dirDerivWithin univ (dirDerivWithin univ a f x) g (f x) := by
    rw [(hg.comp hf).cdr.dirDerivWithin_const_smul u, ((d a).after _ hg).eqn]
  have dx := ds hX rStar⁻¹
  have dp a := (((d a).after _ hφ).div_const (rStar * vStar)).eqn
  have dv := ds hv vStar⁻¹
  constructor
  · intro a
    rw [dp, dx, h.grad, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        div_eq_mul_inv, mul_inv_rev]
    ring
  · intro a b
    simp only [dv, dx, smul_dotProduct, dotProduct_smul]
    rw [h.symm]
  · intro a b c
    simp only [dv, dx, map_smul, LinearMap.smul_apply, smul_dotProduct, dotProduct_smul,
      ← smul_add, h.cyclic, smul_zero]

public theorem transport {X Y : Spot → AsymptoticVector3} {U D : Set Spot} {v : Water}
    (h : Fluid X D v) (ho : IsOpen D) (hr : RegularOn X D)
    (f : AsymptoticVector3 → AsymptoticVector3) (hf : Regular f) (hm : MapsTo (via f) U D)
    (eq : ∀ s ∈ U, ∀ x, X (s.1, f x) = rStar • Y (s.1, x)) :
    Fluid Y U (fun s => Seam.convert (v (via f s))) := by
  refine ⟨regular.after (h.reg.comp (RegularOn.id.fst.prod (hf.after RegularOn.id.snd)) hm), ?_⟩
  intro p x hx
  have id : slice Y p = fun y => rStar⁻¹ • slice X p (f y) := by
    funext y
    have e : X (p, f y) = _ := eq _ hx y
    rw [slice, slice, e, inv_smul_smul₀ rStar_pos.ne']
  rw [id]
  have hd : (p, f x) ∈ D := hm hx
  have hd' := ho.mem_nhds hd
  have r : RegularAt (fun y => (p, y)) (f x) := (RegularAt.const _).prod .id
  have rv := (h.reg.regAt hd').comp r
  exact harmonic (h.harm hd) (hf.regAt univ_mem) ((hr.regAt hd').comp r) rv.fst rv.snd

omit [Params] in
theorem pull {C : Collar} (h : C.Valid)
    {B} (hb : OpenRep B) {π} (hp : RegularOn π B) (hm : MapsTo π B C.base) :
    (C.pull π B).Valid := by
  have level {l} (hl : C.Level l) : (C.pull π B).Level (fun s => l (π s.1, s.2)) :=
    ⟨hl.ni.comp ((hp.ni.comp NearlyInternalOn.id.fst (fun _ hx => hx.1)).prod NearlyInternalOn.id.snd)
      (fun _ hx => ⟨hm hx.1, trivial⟩), fun hx => hl.per (hm hx)⟩
  have m : MapsTo (fun s => (π s.1, s.2)) (C.pull π B).tube C.tube :=
    fun _ hx => ⟨hm hx.1, hx.2⟩
  exact {
    open_base := hb
    per_pos := h.per_pos
    center := ⟨level h.center.toLevel, fun hx => h.center.near (hm hx)⟩
    width := level h.width
    reg := h.reg.comp ((hp.comp RegularOn.id.fst (fun _ hx => hx.1)).prod RegularOn.id.snd) m
    nonsing := fun hx => h.nonsing (m hx)
    chart_eq_iff := fun hx hy => h.chart_eq_iff (m hx) (m hy)
  }

open MovingLoop
variable [MovingLoop] [Wind] [Room] [Floe] [EmissionCurve] [Iced]


omit [Room] in
public theorem coord_regular : Regular Seam.coord := by
  have ri (i) : Regular (fun y : AsymptoticVector3 => y i) := RegularOn.id.apply i
  apply RegularOn.pi
  intro i
  fin_cases i
  · exact regular_ξ.after (ri 0)
  · exact ri 1
  · exact ((RegularOn.const rStar).mul (ri 2)).add (regular_shift.after (ri 0))

variable {p : Gap.Panel}

omit [Room] in
public theorem coord_chart (hp : RestAt p.1 ChargingGeometry.calm) (y : AsymptoticVector3) :
    Gap.chart (p, Seam.coord y) = rStar • EmissionCurve.chart y := by
  rw [stands hp]
  change rev _ (MovingLoop.chart ((_, ξ (y 0)), oldHeight _ _)) = _
  rw [chart_ξ]
  let x := EmissionCurve.meridian (y 0) (y 2)
  change rev (y 1) (rStar • x) = rStar • rev (y 1) x
  funext i
  fin_cases i
  exacts [mul_assoc .., mul_assoc .., rfl]

theorem coord_tube (hp : RestAt p.1 ChargingGeometry.calm)
    (y : AsymptoticVector3) (hy : |y 2| < EmissionCurve.width) :
    |Seam.coord y 2| < width (p.1, Seam.coord y 0) := by
  rw [holds hp]
  let x := ξ (y 0)
  apply col_abs_lt (width_pos (ChargingGeometry.calm, x)).le
  refine um_add_lt (x := rStar * y 2) ?_ (tiny x)
  have h := norm_le_of_abs_le hy.le
  rw [EmissionCurve.width, norm_cpowN] at h
  rw [depth, norm_mul, mul_comm]
  exact (mul_le_mul h (Room.r_lower _) (norm_nonneg _) (Real.exp_nonneg _)).trans_lt
    (mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr (by norm_num)) (r_norm_pos _))

def old (B : Set Gap.Panel) (π : Gap.Panel → Gap.Panel) := (reference univ).pull π B
def cut : Height := fun s => h₀ s.2.1
def read (W : Vacuum) : Water :=
  fun s => sample (slice W.1 s.1) (fun i => slice (W.2 i) s.1) s.2

@[expose] public def quiet (B : Set Gap.Panel) (π : Gap.Panel → Gap.Panel) : Prop :=
  ∀ p ∈ B, RestAt (π p).1 ChargingGeometry.calm

variable {B : Set Gap.Panel} {π : Gap.Panel → Gap.Panel}

theorem on_sheet (q : quiet B π) (hp : p ∈ B) {y} (hy : y ∈ ribbon) :
    (p, y) ∈ (old B π).tube := by
  refine ⟨hp, ?_⟩
  change |y 2 - 0| < width ((π p).1, y 0)
  rw [sub_zero, holds (q p hp)]
  exact ribbon_width hy

theorem is_cut (q : quiet B π) : (old B π).Cut cut where
  ni := Iced.freeze.reg.ni.after NearlyInternalOn.id.snd.fst
  per _ hw := eq_of_periodic zero_lt_one Iced.freeze.reg.ni Iced.freeze.periodic hw.1
  near hp z := (on_sheet q hp (y := Gap.coord z _) right_mem_uIcc).2

omit [Params] [MovingLoop] [Wind] [Room] [EmissionCurve] [Iced] in
theorem face_ok {y} (hy : y ∈ ribbon) (he : y 2 ≠ h₀ (y 0)) :
    onSide (face y) (h₀ (y 0)) (y 2) := by
  change _ ∈ uIcc _ _ at hy
  unfold face
  split
  next h =>
    rw [uIcc_of_le h] at hy
    exact hy.2.lt_of_ne he
  next h =>
    rw [uIcc_of_ge (le_of_not_ge h)] at hy
    exact hy.1.lt_of_ne he.symm

theorem fill (q : quiet B π) (h : (old B π).Valid) {W} (g : (old B π).Good W) :
    (old B π).GoodAt cut (read W, W.2) := by
  have hc := is_cut q
  obtain ⟨v, hv⟩ := h.refill g hc
  have eq : EqOn (read W) v ((old B π).outside cut) := by
    rintro ⟨p, x⟩ hx
    have pt (y) : (old B π).chart (p, y) = anchor y := stands (q p hx.1) _
    unfold read
    by_cases hx' : x ∈ anchor '' ribbon
    · obtain ⟨y, hy, rfl, hw⟩ := sample_near hx'
      have hy' := on_sheet q hx.1 hy
      have e : (p, anchor y) = (old B π).move (p, y) := Prod.ext rfl (pt y).symm
      have ne := (h.move_outside_iff hc hy').mp (e ▸ hx)
      dsimp
      rw [hw, e]
      exact (hv.good.agree hy' (face_ok hy ne)).symm
    · dsimp
      rw [sample_far hx']
      refine (h.eq_beyond g hc hv ⟨hx.1, ?_⟩).symm
      exact fun z a ha he => hx' ⟨Gap.coord z a, ha, (pt _).symm.trans he⟩
  exact {
    physical := hv.good.physical.congr (h.open_outside hc).isOpen eq
    branch := hv.good.branch
    per := hv.good.per
    agree := fun {i} _ hs hi => by
      refine (eq ((h.move_outside_iff hc hs).mpr ?_)).trans (hv.good.agree hs hi)
      cases i
      · exact ne_of_lt hi
      · exact ne_of_gt hi
  }

omit [Room] in
theorem zero_coord (x a : 𝓡) :
    Seam.coord (Gap.coord (arctic x, a) 0) = Gap.coord (x, a) (h₀ x) := by
  change ![ξ (arctic x), a, rStar * 0 + h₀ (ξ (arctic x))] = _
  rw [ξ_arctic, mul_zero, zero_add]
  rfl

theorem tube_old (q : quiet B π) :
    MapsTo (via Seam.coord) (EmissionCurve.collar B).tube (old B π).tube := by
  rintro ⟨p, y⟩ hy
  have ht : |y 2 - 0| < EmissionCurve.width := hy.2
  refine ⟨hy.1, ?_⟩
  change |Seam.coord y 2 - 0| < _
  rw [sub_zero] at *
  exact coord_tube (q p hy.1) y ht

omit [Room] in
theorem outside_old (q : quiet B π) :
    MapsTo (via (fun x => rStar • x))
      ((EmissionCurve.collar B).outside 0) ((old B π).outside cut) := by
  rintro ⟨p, x⟩ hx
  refine ⟨hx.1, ?_⟩
  rintro ⟨z, a⟩ e
  apply hx.2 (arctic z, a)
  apply smul_right_injective _ rStar_pos.ne'
  change rStar • EmissionCurve.chart (Gap.coord (arctic z, a) 0) = _
  rw [← coord_chart (q p hx.1), zero_coord]
  exact e

omit [Room] [EmissionCurve] [Iced] in
theorem points {i} {y : AsymptoticVector3} (hi : onSide i 0 (y 2)) :
    onSide i (h₀ (Seam.coord y 0)) (Seam.coord y 2) := by
  change onSide _ _ (rStar * y 2 + shift (y 0))
  cases i
  · exact add_lt_of_neg_left _ (mul_neg_of_pos_of_neg rStar_pos hi)
  · exact lt_add_of_pos_left _ (mul_pos rStar_pos hi)

omit [Room] in
theorem emissionCurve_valid (hb : OpenRep B) : (EmissionCurve.collar B).Valid := by
  have : EmissionCurve.Props := by rw [Iced.rail]; exact Iced.frozen.props
  exact EmissionCurve.Track.valid hb

public theorem good {A V} (hb : OpenRep B) (hp : RegularOn π B)
    (hm : MapsTo π B A) (q : quiet B π) (v : (reference A).Good V) :
    (EmissionCurve.collar B).Good (heritage π V) := by
  have h : (old B π).Valid := pull (Gap.valid .univ) hb hp (mapsTo_univ ..)
  have g := fill q h (Collar.Good.pull (C := reference A) hm hp v)
  have eq {p} (hp : p ∈ B) y :
      (old B π).chart (p, Seam.coord y) = rStar • (EmissionCurve.collar B).chart (p, y) :=
    coord_chart (q p hp) y
  refine {
    physical := transport g.physical (h.open_outside (is_cut q)).isOpen RegularOn.id.snd _
      ((RegularOn.const _).smul .id) (outside_old q) (fun _ _ _ => rfl)
    branch := fun i => transport (g.branch i) h.open_tube.isOpen h.reg _ coord_regular
      (tube_old q) (fun _ hs => eq hs.1)
    per := ?_
    agree := ?_
  }
  · intro i p x y hx hy hw he
    have e := ((emissionCurve_valid hb).chart_eq_iff hx hy).mpr ⟨hw, he⟩
    have em : (old B π).chart (p, Seam.coord x) = (old B π).chart (p, Seam.coord y) := by
      rw [eq hx.1, eq hy.1, e]
    have hx' := tube_old q hx
    have hy' := tube_old q hy
    obtain ⟨hw', he'⟩ := (h.chart_eq_iff hx' hy').mp em
    exact congrArg Seam.convert (g.per i hx' hy' hw' he')
  · rintro i ⟨p, y⟩ hy hi
    change Seam.convert (read (pullVac π V) (p, rStar • (EmissionCurve.collar B).chart (p, y))) = _
    rw [← eq hy.1]
    exact congrArg Seam.convert (g.agree (tube_old q hy) (points hi))

public theorem decay {A} {V : Vacuum} (hm : MapsTo π B A) (hv : Decays A V.1) :
    Decays B (heritage π V).1 := by
  intro p hp
  have hr : Tendsto (fun x : AsymptoticVector3 => ‖rStar • x‖) (Bornology.cobounded _) atTop := by
    simp only [norm_smul]
    exact tendsto_norm_cobounded_atTop.const_mul_atTop (norm_pos_iff.mpr rStar_pos.ne')
  have h := ((hv _ (hm hp)).comp (tendsto_norm_atTop_iff_cobounded.mp hr)).const_smul vStar⁻¹
  rw [smul_zero] at h
  refine h.congr' ?_
  filter_upwards [hr.eventually (eventually_gt_atTop 1)] with x hx
  have far : rStar • x ∉ anchor '' ribbon := by
    rintro ⟨y, hy, e⟩
    exact hx.not_ge (e ▸ ribbon_size hy)
  simp only [heritage, below, sample_far far]
  rfl

end HarmonicTransfer.Seam.Inheritance

end

/-!
## Quiet vacuum carried below the rail

Rigidity and estimates for the inherited physical values from the
bank solver family, in terminal units; cf. Paper II A14.
-/

@[expose] public noncomputable section

namespace HarmonicTransfer.Seam

open Analysis.AsymptoticField LayerCharging LayerCharging.BankJump Cavity Slot
open scoped FastPack

variable [Scale] [Params] [FarApart] [MovingLoop] [MovingLoop.Wind] [Floe] [Reference]

def under (a : Offer) (t : 𝓡) : Pool :=
  below (site a t).1 (site a t).2

end HarmonicTransfer.Seam

end

/-!
## Velocity bounds and rigidity below the rail

In the solver family, we can read these properties directly at
the sample points of the inherited exterior. In particular, no
accommodation is needed for moving cuts in this calculation.
-/

noncomputable section
namespace HarmonicTransfer.Seam.Inheritance
open Analysis.AsymptoticField LayerCharging LayerCharging.BankJump Cavity Slot MovingLoop Set
open scoped FastPack

variable [Scale] [Params] [FarApart] [MovingLoop] [Wind] [Room]
variable [Floe] [EmissionCurve] [Iced] [BankJump] [Reference] [RefGood]


def water (a : Offer) (w : 𝓡) : Pool :=
  sample (site a w).1 (site a w).2

variable {t : 𝓡}

omit [BankJump] [RefGood] in
/-- Sampling either in the old exterior, or in the branch. -/
theorem locate (hq : RestAt t ChargingGeometry.calm) (x : AsymptoticVector3) :
    (exterior t x ∧ ∀ a w, water a w x = (site a w).1 x) ∨
    ( ∃ i y, Wide t y ∧ ∀ a w, water a w x = (site a w).2 i y) := by
  by_cases hx : x ∈ anchor '' ribbon
  · obtain ⟨y, hy, rfl, e⟩ := sample_near hx
    refine .inr ⟨ face y, y, ?_, fun _ _ => e _ _⟩
    have hb := ribbon_width hy
    rw [← holds hq] at hb
    exact hb.trans (Gap.width_lt _)
  · refine .inl ⟨?_, fun _ _ => sample_far hx _ _⟩
    intro z he
    exact hx ⟨Gap.coord z 0, left_mem_uIcc, by simpa [anchor, Gap.center_chart, hq.Y] using he⟩

public theorem rig (s) (ht : t ∈ hours.dom) (hq : RestAt t ChargingGeometry.calm) (x) :
    RigOn (fun a => under a t x) {a | Valid s a} := by
  have h : RigOn (fun a => water a t (rStar • x)) {a | Valid s a} := by
    rcases locate hq (rStar • x) with ⟨hx, e⟩ | ⟨i, y, hy, e⟩
    · simpa only [e] using RefGood.rig s ht hx
    · simpa only [e] using RefGood.branch_rig s i ht hy
  change RigOn (fun a => Seam.convert (water a t (rStar • x))) _
  simp only [Seam.convert, div_eq_mul_inv]
  exact (h.fst.mul (.const _)).prodMk ((RigOn.const _).smul h.snd)

variable {s : Bool} {a : Offer}

omit [Room] [Floe] [EmissionCurve] [Iced] in
theorem bound (ha : Valid s a) : Bounds s 1 (window 1) (family (fun _ => a)) :=
  (RefGood.joint (R := 1) (c := cpowN 1) (a := fun _ => a) (slow := s)
    zero_lt_one (by rw [norm_cpowN]; simp) (Disc.const a) (fun _ _ => ha) Subset.rfl).toBounds

public theorem vel (ha : Valid s a) (ht : t ∈ hours.dom) (hq : RestAt t ChargingGeometry.calm) (x) :
    ‖(under a t x).2‖ ≤ scalePowerNorm (-0.99) / ‖vStar‖ := by
  change ‖vStar⁻¹ • (water a t (rStar • x)).2‖ ≤ _
  rw [norm_smul, norm_inv, mul_comm, ← div_eq_mul_inv]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  have hp : (t, 0) ∈ window 1 := ⟨ht, by simp⟩
  rcases locate hq (rStar • x) with ⟨hx, e⟩ | ⟨i, y, hy, e⟩
  · rw [e]
    exact ((bound ha).vel hp hx (norm_pos_iff.mpr rStar_pos.ne') (fun _ => Room.r_lower _)).norm.trans
      (div_le_self (Real.exp_nonneg _) (one_le_pow₀ (le_max_left ..)))
  · rw [e]
    exact ((bound ha).tube_vel i hp hy).norm

end HarmonicTransfer.Seam.Inheritance

end

end OAI.MathematicalPhysics.NavierStokes
