module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.FourthRaysForce
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdFillEquipment
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeOpenSky
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LinValid
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ThirdWedgeUncutAlbumAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorPullAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Fixed
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.SolverFrame
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Ixt

/-!
# Working with points on installed tapes

Package local results (including diffraction and ruling calibration)
for all regions. In particular
`OnTape.outside` uses the transverse transfer estimate from `OpenSky`:
gives a strong gradient gain away from a tiny waist window.

Shared helpers for propagation and optics. Use `TapeAt R x l q`
when point x has address q on lens l of region R's tapes:
x in world coordinates, q in the tape box.

* `decode` back to tape coordinates
* `frameMap` from world tangents to tape components
* `graft`, `render` for world tensors assembled from tape fields
* germ formulas for the address and field, including at the box edge

To go under the filter use `TapeSight`.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

noncomputable section
open scoped Dominance
set_option autoImplicit false

section
namespace Ep

open Ribbon Kit

/-- Properties per lens and region. -/
structure OnTape [Epoch] (R : Region) (l : ℋ Kit.Lens) : Prop extends Fill.Rig R l where
  ok : Ev l.Ok
  sky : OpenSky l (R.path l) (R.tapes l)
  sharp : Sharp l (uSeedOn tuned l)
  calibration : Calibrated l (R.path l) (R.tapes l) (Sharp l (uSeedOn tuned l))
  force : (R.test l).Force (R.tapes l) (R.fields l)

def RealForce [Epoch] : Prop := ∀ R (l : ℋ Kit.Lens), Ev l.Ok → OnTape R l

section
variable [Epoch] {R : Region} {l : ℋ Kit.Lens} (h : OnTape R l)
local notation "T" => R.test l

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Region.path_case [Cur] (R : Region) (l : Kit.Lens) : (R.path l).c = R.roster l := by
  cases R <;> rfl

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Region.test_r (R : Region) (l : ℋ Kit.Lens) [Cur] : (R.test l).s.r = shutter := by
  cases R <;> rfl

include h

lemma OnTape.valid : (T).Valid := h.product.test

lemma OnTape.geometry : (T).Geometry R.reed.p (fun _ => R.tapes l) := h.product.geometry

lemma OnTape.outside {x : ℋ (X 4)} (hx : (T).In x)
    (distant : Ev ((T).s.ℓ ^ (0.995 : ℝ) ≤ ‖xx x‖ ∨ (T).s.B ^ (-0.1 : ℝ) ≤ |x 3|))
    (i : Fin 4) :
    K.g.Dom (pd i (R.fields l).p x)
      (((T).s.d (x 3)) ^ 100 * (T).s.B ^ (-0.1 : ℝ)) := by
  apply h.force.calm x hx _ i
  rw [Ev.or_iff] at distant ⊢
  refine distant.imp id fun h3 => ?_
  have t : ordinary.Dom (min 1 |x 3|) ‖(R.tapes l).transfer (T).s (x 0) (x 3)‖ :=
    h.sky.transfer (h.valid.axis_in hx)
  dominance only [t, h3, h.valid.sep]

lemma OnTape.mild {x : ℋ (X 4)} (hx : (T).In x)
    (distant : Ev ((T).s.ℓ ^ (0.995 : ℝ) ≤ ‖xx x‖ ∨ shutter ^ 20 ≤ |x 3|))
    (i : Fin 4) :
    K.g.Dom (pd i (R.fields l).p x)
      (((T).s.d (x 3)) ^ 100 * (T).s.B ^ (-0.1 : ℝ)) := by
  apply h.outside hx _ i
  rw [Ev.or_iff] at distant ⊢
  refine distant.imp id fun h3 => ?_
  simp only [← @Region.test_r _ R l] at h3
  dominance only [h3, h.valid.sep]

end

end Ep
end

open Cyl Ribbon Filter Topology ER
open Kit (Lens)

variable [Epoch]

namespace Region
variable [Cur] (R : Region) (l : Lens)

def decode (x : X 4) :=
  (R.tapes l).back (R.master x - (R.roster l).offset)

/-- Co-frame matrix from world coordinates into tape frame. -/
def frameMap (x : X 4) : Mat 4 :=
  ((R.tapes l).frm (decode R l x)).inv.mm (jac R.master x)

def render (p : TenF) (x : X 4) : Mat 4 :=
  (R.roster l).tape (decode R l x) • Mat.pull (unpack (p (decode R l x))) (frameMap R l x)

/-- Write tapered field from original frame to world coordinates. -/
def graft (p : Lens → TenF) : X 4 → Mat 4 :=
  tensor (R.bring (R.roster.write R.tapes (fun j => (R.tapes j).push (p j))))

/-- Combined edge + carrier. -/
def combined (l : Lens) (q : X 4) : Ten ℝ :=
  (R.fields l).q q (q 0 / (R.roster l).s.lam + 0)

omit [Epoch] [Cur] in
lemma bringing (p : TenF) {x : X 4} (hw : R.projects x) :
    tensor (R.bring p) x = Mat.pull (tensor p (R.master x)) (jac R.master x) := by
  cases R
  · simp [Region.bring, Region.master]
  · simp [Region.bring, Region.master]
  change _ ∧ _ at hw
  simp only [Region.bring, tensor, ite_eq_left hw, pullTen, Region.master]
  exact unpack_inFrame ..

omit [Epoch] [Cur] in
lemma proj_nhds {x : X 4} (hw : R.projects x) :
    (∀ᶠ z in 𝓝 x, R.projects z) ∧ ContinuousAt R.master x := by
  cases R
  · exact ⟨.of_forall fun _ => trivial, continuousAt_id⟩
  · exact ⟨.of_forall fun _ => trivial, continuousAt_id⟩
  exact ⟨continuous_rad.continuousAt (isOpen_Ioo.mem_nhds hw),
    (cross_cAt (k := 0) hw.1).continuousAt⟩

lemma projected_off (sound : R.roster.Sound R.tapes) {x : X 4}
    (proj : R.projects x) (off : x ∉ R.seen) (p : Lens → TenF) :
    graft R p =ᶠ[𝓝 x] 0 := by
  have g := Album.Sound.absent sound (z := R.master x) (fun h => off ⟨proj, h⟩)
    (fun j => (R.tapes j).push (p j))
  obtain ⟨near, cont⟩ := proj_nhds R proj
  filter_upwards [near, cont.eventually g] with y yp hg
  rw [graft, bringing _ _ yp, tensor, hg]
  exact Mat.zero_pull _

lemma off_value (sound : R.roster.Sound R.tapes) {x : X 4}
    (off : x ∉ R.seen) (p : Lens → TenF) : graft R p x = 0 := by
  by_cases proj : R.projects x
  · exact (projected_off _ sound proj off p).eq_of_nhds
  cases R
  · exact (proj trivial).elim
  · exact (proj trivial).elim
  · change ¬ (_ ∧ _) at proj
    simp only [graft, tensor, Region.bring, ite_eq_right proj]
    rfl

lemma playback_off (sound : R.roster.Sound R.tapes) {x : X 4} (off : x ∉ R.seen) :
    tensor R.playback x = 0 :=
  off_value R sound off (combined R)

end Region

namespace Ep

open Region

lemma roster_ok (R : Region) [Cur] (l : Lens) : l ∈ R.roster.active ↔ l.Ok := by
  cases R <;> rfl

lemma roster_s (R : Region) (l : ℋ Lens) [Cur] : (R.roster l).s = (R.test l).s := by
  cases R <;> rfl

lemma roster_offset (R : Region) [Cur] (l : Lens) : (R.roster l).offset = (album l).offset := by
  cases R <;> rfl

lemma offset_time (R : Region) [Cur] (l : Lens) : (R.roster l).center = l.t := by cases R <;> rfl

/-- Ordinary point has a tape address and album is sound. -/
structure TapeSight [Cur] (R : Region) (x : X 4) (l : Lens) (q : X 4) : Prop where
  projects : R.projects x
  ok : l.Ok
  place : R.roster.place R.tapes l q = R.master x
  mem : q ∈ (R.roster l).box
  sound : R.roster.Sound R.tapes

namespace TapeSight
variable [Cur] {R : Region} {x q : X 4} {l : Lens}

lemma get (hx : x ∈ R.seen) (sound : R.roster.Sound R.tapes) :
    ∃ l q, TapeSight R x l q := by
  obtain ⟨l, o, q, m, e⟩ := Set.mem_iUnion₂.mp hx.2
  exact ⟨l, q, hx.1, (roster_ok _ _).mp o, e, m, sound⟩

variable (s : TapeSight R x l q)
include s

lemma active : l ∈ R.roster.active := (roster_ok _ _).mpr s.ok

lemma foot : R.master x ∈ R.roster.foot R.tapes l := ⟨q, s.mem, s.place⟩

lemma seen : x ∈ R.seen := ⟨s.projects, Set.mem_iUnion₂.mpr ⟨l, s.active, s.foot⟩⟩

lemma unique {l' : Lens} {q' : X 4} (z : TapeSight R x l' q') : l = l' :=
  s.sound.spaced.apart s.active z.active s.foot z.foot

lemma at_emb : R.master x - (R.roster l).offset = (R.tapes l).emb q :=
  (eq_sub_of_add_eq s.place).symm

lemma address : R.decode l x = q := by
  rw [decode, s.at_emb]
  exact (s.sound.pocket _ s.active).left _ s.mem

lemma germ :
    ContinuousAt (R.decode l) x ∧
    ∀ᶠ z in 𝓝 x, R.roster.place R.tapes l (R.decode l z) = R.master z := by
  have c := (proj_nhds R s.projects).2
  have poc := s.sound.pocket _ s.active
  have shift : Tendsto (fun y => R.master y - (R.roster l).offset) (𝓝 x)
      (𝓝 ((R.tapes l).emb q)) := by
    rw [← s.at_emb]
    exact (c.sub continuousAt_const).tendsto
  have tr := (tendsto_const_nhds (x := ())).prodMk_nhds shift
  constructor
  · rw [ContinuousAt, s.address, ← poc.left q s.mem]
    exact ((poc.back _ s.mem).tendsto.comp tr :)
  filter_upwards [tr.eventually (poc.right q s.mem)] with y e
  exact eq_sub_iff_add_eq.mp e

lemma read_graft (p : Lens → TenF) :
    graft R p =ᶠ[𝓝 x] render R l (p l) := by
  have g := Album.Sound.here s.sound s.active s.mem (fun j => (R.tapes j).push (p j))
  rw [s.place] at g
  obtain ⟨near, cont⟩ := proj_nhds R s.projects
  filter_upwards [near, cont.eventually g] with y yp hg
  rw [graft, bringing _ _ yp, tensor, hg]
  unfold render frameMap
  rw [Mat.pull_mm, ← Mat.smul_pull]
  congr 1
  change (_ : ℝ) • unpack (inFrame _ _) = _
  rw [unpack_inFrame]
  rfl

lemma playback :
    tensor R.playback =ᶠ[𝓝 x] render R l (R.combined l) :=
  s.read_graft R.combined

lemma local_sight {p : Lens → TenF} (on : ¬ R.graft p =ᶠ[𝓝 x] 0) :
    ∀ᶠ y in 𝓝 x, TapeSight R y l (R.decode l y) := by
  obtain ⟨d, g⟩ := s.germ
  rw [ContinuousAt, s.address] at d
  have i : q ∈ _root_.interior (R.roster l).box := by
    by_contra f
    apply on
    refine (s.read_graft p).trans ?_
    have z := Case.tape_germ_zero (s.sound.legit.r _ s.active) (s.sound.legit.width _ s.active) f
    filter_upwards [d.eventually z] with y yz
    rw [render, yz, Pi.zero_apply, zero_smul]; rfl
  filter_upwards [(proj_nhds R s.projects).1, g, d.eventually (mem_interior_iff_mem_nhds.mp i)]
    with y p g m
  exact ⟨p, s.ok, g, m, s.sound⟩

end TapeSight

/-- Tape address at which we have the installed tape results. -/
structure TapeAt (R : Region) (x : ℋ (X 4)) (l : ℋ Lens) (q : ℋ (X 4)) : Prop where
  sight : Ev (TapeSight R x l q)
  tape : OnTape R l

namespace TapeAt
open scoped Price
variable {R : Region} {x q : ℋ (X 4)} {l : ℋ Lens}

lemma get (hx : Ev (x ∈ R.seen)) (i : Fill.Installed R) (f : RealForce) :
    ∃ l q, TapeAt R x l q := by
  have s : Ev (∃ l q, TapeSight R x l q) :=
    i.sound.mp (hx.mono fun h => TapeSight.get h)
  simp only [Ev.exists_iff] at s
  obtain ⟨l, q, s⟩ := s
  exact ⟨_, _, s, f _ _ (s.mono fun h => h.ok)⟩

section
open scoped EvRW
variable (a : TapeAt R x l q)
include a

lemma projects : Ev (R.projects x) :=
  a.sight.mono fun h => h.projects

lemma ok : Ev (l.Ok) :=
  a.sight.mono fun h => h.ok

lemma place : Ev (R.roster.place R.tapes l q = R.master x) :=
  a.sight.mono fun h => h.place

lemma mem : Ev (q ∈ (R.roster l).box) :=
  a.sight.mono fun h => h.mem

lemma seen : Ev (x ∈ R.seen) :=
  a.sight.mono fun h => h.seen

lemma address : Ev (R.decode l x = q) :=
  a.sight.mono fun h => h.address

lemma playback : Ev (tensor R.playback =ᶠ[𝓝 x] render R l (R.combined l)) :=
  a.sight.mono fun h => h.playback

lemma trace : Ev (traceEmb l (R.tapes l) R.rulingSide q = x) := by
  evt [a.place, a.projects] with e p
  unfold Album.place at e
  rw [roster_offset] at e
  rw [traceEmb, e]
  cases R
  · rfl
  · rfl
  · exact cross_cross (s := .outer) p

lemma inside : (R.test l).In q := by
  have m := a.mem
  simp only [← Region.path_case] at m
  refine ⟨m.mono fun h => h.1, 0, ?_⟩
  simp only [Nat.cast_zero, zero_add, div_one]
  exact m.mono fun h => h.2

lemma valid : (R.test l).Valid := a.tape.valid

lemma on : On (R.path l) q :=
  a.inside.1.and (a.inside.time.lo_le.and (a.valid.le_hi a.inside.time))

lemma footprint :
    Footprint (R.path l) R.loom (q 3) (R.roster.place R.tapes l q) := by
  simp only [Album.place, ← Region.path_case]
  exact a.tape.product.footprint a.on

lemma near : Fleck (R.master x) ((R.path l).line (q 3)) := by
  unfold Fleck
  evrw [← a.place]
  exact a.footprint.near

lemma point : Ev (∀ᶠ z in 𝓝 q, Tube.PointOK (R.test l).s (R.tapes l) z) := by
  evt [a.tape.geometry.point q a.inside] with h
  exact (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually h

lemma loom : Ev (tensor (R.bring R.loom.G) x = nullGram.pull (R.frameMap l x)) := by
  have base : Ev ((R.tapes l).base = (R.loom.center (R.path l).c.center).ambient) :=
    a.tape.product.drawn.base.mono fun h => h 0
  evt [base, a.sight, a.point] with b s h
  have id : tensor R.loom.G (R.master x) = (R.tapes l).base.metric ((R.tapes l).emb q) := by
    rw [b, path_case, ← s.place]; rfl
  have pt := h.self_of_nhds
  rw [bringing _ _ s.projects, id, frameMap, s.address, ← pt.frame, Mat.pull_mm,
    Mat.pull_inv_cancel _ pt.frame_det]

end

lemma rad_line (a : TapeAt exterior x l q) :
    Ev (1.49 ≤ rad x + rad ((exterior.path l).line (q 3))) := by
  have d : Ev (‖exterior.master x - (exterior.path l).line (q 3)‖ < 0.001) := by
    have n := a.near
    unfold Fleck at n
    dominance only [n, show (0 : ℝ) < 0.001 by norm_num]
  evt [a.projects, d] with p near
  have h := (abs_le.mp (Fixed.rad_lip (exterior.master x) ((exterior.path l).line (q 3)))).2
  rw [show rad (exterior.master x) = _ from rad_cross p] at h
  price only [near, h]

lemma clearance (cal : Calibration) (a : TapeAt exterior x l q) : Ev (0.19 ≤ rad x) := by
  obtain ⟨_, _, sch⟩ := cal.schedule
  evt [sch, a.ok, a.footprint.range, a.rad_line] with sch ok rng line
  have b : rad ((exterior.path l).line (q 3)) ≤ 1.3 := (sch l ok).compact _ rng
  price only [b, line]

end TapeAt

lemma roster_scales (R : Region) (l : ℋ Lens) :
    let S : ℋ Span := (R.test l).s
    Ev (S.r = shutter) ∧ Ev (S.B = diffB) ∧ Ev (S.R0 = R0) ∧
      Ev (H.val ^ (-0.98 : ℝ) ≤ S.ℓ) ∧ Ev (S.ℓ ≤ H.val ^ (-0.80 : ℝ)) := by
  have p : ∀ [Cur], (R.test l).s = ribbonSpan (lensPrice l.track) := by
    intro; cases R <;> rfl
  dsimp only
  simp only [p]
  refine ⟨Ev.all rfl, Ev.all rfl, Ev.all rfl, ?_⟩
  rw [← Ev.and_iff]
  evt []
  apply And.intro <;> apply Real.rpow_le_rpow_of_exponent_le H.one_lt.le <;>
    unfold lensPrice <;> split <;> norm_num

end Ep

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
