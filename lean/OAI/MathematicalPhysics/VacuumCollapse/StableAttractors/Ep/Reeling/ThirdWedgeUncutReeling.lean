module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutLedger
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Studio.ThirdWedgeUncutClimateGeometry
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeWorkshop
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.SplitGood
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Atlas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeTariff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.SplitMaps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRimsGeom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Spool
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LinValid
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ThirdLensTurn
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymFamily
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.OffsetFits
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcImplicit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcXSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymSlope
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcOnFiber
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeCenter

/-!
# Reel assembly: support, scale comparisons and movement

First part of the proof of ReelAPI. Use the survey of individual tapes to
place them together, well inside the wedge and away from reads. Develop
geometry and arithmetic at one site on a tape; prove that we can move between
tape, comoving, and Eulerian coordinates at the required costs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Reeling

set_option autoImplicit false
open scoped Accelerate

@[expose] public section
noncomputable section

open scoped Dominance EvRW Price VDom

open Ribbon Wedge Reel Studio
open Set Filter Topology Function

/-- Epoch context for reel estimates. -/
class Coast [Epoch] [Ladder] : Prop extends Climate where
  shop : Workshop
  atlas : ∃ C : ℝ, Ev (Kit.Atlas C)

variable [Epoch] {n : ℕ}

abbrev G := K.g

section Survey
variable [Ladder] [Coast]

theorem roll_ok {R : ℋ ℝ} (h : Ev (RI ≤ R ∧ R ≤ RSolver)) : (roll R).Ok := by
  apply Coast.shop.striped
  evt [Tariff.caps, h] with a h
  exact ⟨((a.1.trans a.2.1).le.trans h.1), h.2⟩

variable {r : Reel n} {l : ℋ Kit.Lens}

theorem survey (h : r.Valid) (hl : Ev l.Ok) :
    (r.reed l).InnerProduct (rail l) (r.seed l) :=
  Coast.shop.inner hl (h.inner hl) (h.seed hl)

end Survey

/-- Site on one tape (we allow labels in the full `Test.In` domain;
`boxed` is the assembly box). Notation guide:

* reel `r`, lens `i`, rail `A`, case `c`, center time `τ`, test `T`
* tape label `y`, tape time `t`, tape depth `d`
* tube plot `g`, per-lens host (loom) plot `v`
* plot base `p`, working rate `R`, parameter costs `pc` at tape time
* Eulerian point `e` (`z` on the centered clock)
* aligned `x` (using pose of `v p`), corresponding depth `D`
* shell `ρ` where `active`, comoving point `u` (tape box).
  Here time is absolute; `u` is *not* the canonical `S.boxPt`:
  there may be an offset-induced dilation. -/
structure Site (n : ℕ) where
  r : Reel n
  hr : r.Valid
  i : ℋ Kit.Lens
  ok : Ev i.Ok
  y : ℋ (X 4)
  inside : (r.test i).In y

namespace Site

variable (s : Site n)

abbrev T := s.r.test s.i
abbrev p : ℋ (X n) := s.r.p
abbrev R : ℋ ℝ := s.r.R

abbrev A : ℋ Rail := rail s.i
abbrev c : ℋ Case := album s.i
abbrev τ : ℋ ℝ := s.i.t
abbrev σ : ℋ Span := s.c.s

abbrev t : ℋ ℝ := s.y 3
abbrev d : ℋ ℝ := s.σ.d s.t
abbrev cold := Frost s.A s.t

abbrev pc : ℋ (X n) := s.T.w s.t

abbrev g : ℋ (X n → Tube) := s.r.tube s.i
abbrev z : ℋ (X 4) := (s.g s.p).emb s.y
abbrev e : ℋ (X 4) := s.z + s.c.offset
abbrev v : ℋ (X n → Loom) := s.r.L s.i
abbrev x : ℋ (X 4) := (s.v s.p).back s.e

abbrev D : ℋ ℝ := depth rates s.τ (s.x 0)
abbrev S : ℋ Slow := (roll s.R).slow
abbrev active : Prop := Ev (s.x ∈ s.S.active)
abbrev ρ : ℋ ℝ := s.S.ρ s.x

abbrev boxed := Ev (s.y ∈ s.c.box)

abbrev reed := s.r.reed s.i

theorem covered (h : s.boxed) : s.r.On s.i s.y s.e :=
  ⟨s.ok, h, Ev.all rfl⟩

theorem d_pos : Ev (0 < s.d) := .all (Real.exp_pos _)
theorem warm (h : ¬ s.cold) : G.Dom (1 : ℋ ℝ) s.d := not_not.mp h

variable [Ladder] [Coast]

theorem okS : (roll s.R).Ok := roll_ok s.hr.cap
theorem good : GoodSlow G s.S := s.okS.good Climate.rim

theorem product : s.reed.InnerProduct s.A (s.r.seed s.i) :=
  survey s.hr s.ok

theorem label : Labelled s.i := Coast.shop.per s.ok

theorem draw : s.reed.Drawn s.A (s.r.seed s.i) s.g := s.product.drawn
theorem geo : s.T.Geometry s.p s.g := s.product.geometry
theorem valid : s.T.Valid := s.product.test
theorem point : ScaleGeom.Point s.T s.p s.g s.y := s.product.ready.point _ s.inside

omit [Coast] in
theorem modest : Modest s.R := .of_R s.hr.cap
theorem one_R : Ev (1 ≤ s.R) := s.okS.one_le

theorem width_pos : Ev (0 < s.σ.width) := s.valid.width_pos
theorem r_pos : Ev (0 < s.σ.r) := s.valid.r_pos

theorem range : Ev (s.t ∈ Icc s.σ.lo s.c.hi) :=
  (InTime.lo_le s.inside.2).and (s.valid.le_hi s.inside.2)

theorem here : Ep.On s.A s.y := s.inside.1.and s.range

theorem d_bd : G.Dom s.d 1 := s.valid.d_bd s.inside.2

theorem foot : Footprint s.A (s.v s.p) s.t s.e := s.product.footprint s.here

theorem fits : FitsCase s.A s.t s.e s.x := (s.product.placed s.here).2.1

theorem inward : Ev (s.x ∈ interior s.S.wedge ∧ s.x ∈ s.S.punct) :=
  s.fits.aligned.mono fun h => ⟨interior_mono inter_subset_left h, (interior_subset h).2⟩

theorem placed : s.reed.Placed s.A s.g s.y := s.draw.here s.here

theorem pc_cover (j : Fin n) :
    G.Dom (s.pc j) (s.r.pc s.i (s.e 0) j) :=
  (s.placed.cost j).2

theorem plume : Plumed s.R s.p s.pc (fun q => (s.v q).pose) (s.x 0) Mask.simple := by
  refine ⟨s.modest, ?_⟩
  have a : s.reed.Pose (s.e 0) := (s.product.placed s.here).1
  refine Gauge.Sym.cost a ?_
  rintro (j | _)
  · exact (s.placed.cost j).1
  · exact .refl

theorem chart : Ev ((s.v s.p).chart s.x = s.e) := Clear.right (x := s.e) s.plume.clear

/-- Nominal line stays away from the FIR read patch; so does the tape. -/
theorem not_patch : Ev (s.e ∉ readPatch) := by
  obtain ⟨C, a⟩ := Coast.atlas
  have hC := Ev.const_iff.mp (a.mono fun h => h.pos)
  obtain ⟨h, line⟩ := s.label.line _ s.range
  have f : Fleck s.e (s.A.line s.t) := s.foot.near
  have d : Ev (dist (s.A.line s.t) s.e < C⁻¹) := by
    simpa only [dist_eq_norm] using f.symm.ev (inv_pos.mpr hC)
  evt [h.ok, h.has, a, line, d] with ok has a l d
  change s.A.line s.t = _ at l
  rw [l] at d
  exact fun m => d.not_ge ((a.flight ok).fir has s.e m)

/-- Clock depth comparison also when the point is warm. -/
theorem depth_pair : G.Dom s.d s.D ∧ G.Dom s.D s.d := by
  change G.Dom _ (s.σ.d (s.z 0 + s.τ - s.τ)) ∧ G.Dom (s.σ.d (s.z 0 + s.τ - s.τ)) _
  simp only [add_sub_cancel_right]
  have a : ordinary.Dom (s.z 0 - s.t) 1 := s.placed.time
  have b : ordinary.Dom (s.t - s.z 0) 1 := by simpa only [neg_sub] using a.neg
  exact ⟨s.valid.d_near b, s.valid.d_near a⟩

theorem mast (h : s.cold) : Ev (s.t ≤ s.A.mast) := by
  obtain ⟨c, a⟩ := s.label.mast
  have b : Ev (s.t < c) :=
    Frost.lt h (.all Climate.rate.pos.le) cv_const.dom cv_const.dom
  exact (b.and a).mono fun e => e.1.le.trans e.2.1

theorem tail (h : s.cold) : s.reed.Tail s.A (s.r.seed s.i) s.g s.y :=
  s.draw.tail s.here (s.mast h)

/-- Deep position of y in absolute-clock tape-centered comoving coordinates. -/
abbrev den : ℋ (X 4) := s.reed.fwd s.A s.g s.p s.y + s.c.offset

theorem ices (h : s.cold) : Ices s.A s.den s.x :=
  (s.product.placed s.here).2.2.1 h

theorem active_of (h : s.cold) : s.active := (s.ices h).active

theorem deep (h : s.cold) : ¬ K.Lo 0 ‖(drum 100).rel s.x‖ := by
  dominance only [(s.ices h).deep]

theorem shell_cold (h : s.cold) : G.Dom s.d s.ρ ∧ G.Dom s.ρ s.d := by
  have a : ordinary.Dom s.D s.ρ := (s.ices h).shell
  have b : ordinary.Dom s.ρ s.D := (s.ices h).shell'
  constructor
  · exact s.depth_pair.1.trans (by dominance only [a])
  · exact Gauge.Dom.trans (by dominance only [b]) s.depth_pair.2

theorem active_in (h : s.active) : Ev (s.x ∈ s.S.active ∩ s.S.punct) :=
  h.and (s.inward.mono fun h => h.2)

/-- Comparability with canonical depth, on the active set. -/
theorem shell_pair (h : s.active) : G.Dom s.d s.ρ ∧ G.Dom s.ρ s.d := by
  by_cases c : s.cold
  · exact s.shell_cold c
  have hi : Ev (s.ρ ∈ Ioc (0 : ℝ) 1) :=
    (s.good.active_pos.and (s.active_in h)).mono fun e => e.1 _ e.2
  have lo : K.Lo 0 (s.S.rel s.x) := s.fits.warm c
  exact ⟨s.d_bd.trans (s.good.rho_large h (by dominance only [lo])),
    Gauge.Dom.trans (by vdom [hi]) (s.warm c)⟩

theorem stripe (h : s.cold) : Ev (s.S.wid s.x = s.σ.ℓ) := (s.ices h).stripe

/-- In the 95 wedge we never see a tape's outgoing cutoff. -/
theorem early (h : Ev (s.x ∈ (drum 95).wedge)) :
    Ev (s.t ≤ s.c.hi - 2 * s.σ.width) := by
  by_contra b
  have e : Fleck s.t s.c.hi := by
    have f : Fleck s.σ.width 0 := Tariff.width
    refine Fleck.of_not_lo ?_
    vdom [s.range, b, Fleck.zero_iff.mp f]
  obtain ⟨C, rim⟩ := Climate.rim.point
  have z : Ev False := by
    evt [s.fits.endpt e, h, rim] with n m r
    have pair := r.drum_pair lv95 (show (97 : ℝ) ∈ levels by constructor <;> norm_num) (by norm_num)
    exact n.2 (pair.wedge m).1
  exact Ev.const_iff.mp z

end Site

section Support
variable {r : Reel n} {i : ℋ Kit.Lens} {y e : ℋ (X 4)}
  {L : ℋ (X n → Loom)} {pc : ℋ (ℝ → X n)}

/-- Turn a covered point into a site. -/
def visit (h : r.Valid) (m : r.On i y e) : Site n where
  r := r
  hr := h
  i := i
  ok := m.ok
  y := y
  inside := m.test_in

variable [Ladder] [Coast]

omit [Coast] in
/-- The common pose plot. -/
theorem center_plume (h : r.Valid) (a : r.Center L pc) (t : ℋ ℝ) :
    Plumed r.R r.p (pc t) (fun q => (L q).pose) t Mask.simple :=
  ⟨.of_R h.cap, a.pose t⟩

omit [Coast] [Ladder] in
theorem back_eq (s : Site n) (a : s.r.Center L pc) :
    Ev ((L s.p).back s.e = s.x) := by
  unfold Site.x Loom.back
  evt [a.shared s.ok] with er
  change (s.v s.p).pose = (L s.p).pose at er
  rw [er]

theorem aligned_eq (s : Site n) (a : s.r.Center L pc) {x : ℋ (X 4)}
    (he : Ev (s.e = (L s.p).chart x)) :
    Ev (s.x = x) := by
  evrw [← back_eq s a, he]
  exact (center_plume s.hr a (x 0)).clear.left

private theorem foot_on (h : r.Valid)
    (ok : Ev i.Ok) (m : Ev (e ∈ album.foot (r.tubes r.p) i)) :
    ∃ t, Footprint (rail i) (r.L i r.p) t e := by
  obtain ⟨y, hy⟩ := Ev.exists_iff.mp m
  obtain ⟨b, he⟩ := Ev.and_iff.mp hy
  let s := visit h (show r.On i y e from ⟨ok, b, he⟩)
  have he : Ev (s.e = e) := he
  refine ⟨s.t, s.foot.range, (Fleck.of_eq (he.mono fun he => he.symm)).trans s.foot.near, ?_⟩
  intro u
  refine (Fleck.of_eq ?_).trans (s.foot.ice u)
  evt [he]
  rw [← he]
  rfl

private theorem sound (h : r.Valid) (a : r.Center L pc) :
    Ev (album.SoundAt r.tubes r.p) := by
  have pocket : Ev (∀ i ∈ album.active,
      Album.PocketAt (album i) (r.tube i) r.p) :=
    Ev.forall_iff.mpr (fun _ => Ev.imp_iff.mpr fun ok => (survey h ok).pocket)
  have bound : Ev (∀ i ∈ album.active, ∀ y ∈ (album i).box,
      |(r.tube i r.p).emb y 0| < album.radius) := by
    simp only [Ev.forall_iff, Ev.imp_iff]
    intro i ok y b
    let s := visit h (show r.On i y (album.place (r.tubes r.p) i y) from ⟨ok, b, .all rfl⟩)
    evt [s.product.short s.here] with m
    exact (norm_le_pi_norm _ _).trans_lt m
  have apart : Ev (∀ i ∈ album.active, ∀ j ∈ album.active,
      ∀ e ∈ album.foot (r.tubes r.p) i, e ∈ album.foot (r.tubes r.p) j → i = j) := by
    simp only [Ev.forall_iff, Ev.imp_iff]
    intro i hi j hj e mi mj
    obtain ⟨t, fi⟩ := foot_on h hi mi
    obtain ⟨u, fj⟩ := foot_on h hj mj
    apply Coast.shop.segregated.apart hi hj fi fj
    evt [a.shared hi, a.shared hj] with bi bj
    exact bi.trans bj.symm
  evt [Coast.shop.legit, bound, apart, pocket] with h b d p
  exact ⟨h, ⟨b, fun _ hi _ hj _ => d _ hi _ hj _⟩, p⟩

/-- At a common pose base, all the tapes fit together. Sound writing:
well-behaved charts with disjoint coverage. Placement inside
the wedge, out of the read patch, avoiding the under-zone;
away from the outgoing cutoff when observed in the 95 wedge. -/
theorem support (h : r.Valid) (a : r.Center L pc) : r.Support L where
  sound := sound h a
  patch := by
    simp only [Set.disjoint_left, Ev.forall_iff]
    refine fun e => Ev.imp_iff.mpr fun m => ?_
    obtain ⟨i, y, hy⟩ := r.cover_iff.mp m
    let s := visit h hy
    have he : Ev (s.e = e) := hy.place
    evrw [← he]
    exact s.not_patch
  under := by
    refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun u => ?_
    rw [Ev.not_iff, r.cover_iff]
    rintro ⟨i, y, hy⟩
    let s := visit h hy
    evrw [← aligned_eq s a hy.place] at u
    exact Ev.not_iff.mp s.fits.not_under u
  valid _ hi := (survey h hi).test
  inside m := by
    obtain ⟨i, y, hy⟩ := r.cover_iff.mp m
    let s := visit h hy
    evrw [← aligned_eq s a hy.place]
    exact s.inward
  untapered m b :=
    let s := visit h m
    s.early (by evrw [aligned_eq s a m.place]; exact b)

end Support

/-! ## Tariffs used in the movements

`iso` is the slow floor, `fast` the isotropic fast ceiling.
In between, tape `slow` (or comoving `two`) has the anisotropic
surcharge for the two transverse derivatives; tape `edge` and `core`
allow further surcharge up to inverse stripe width; all three
keep the clock cheap (hence fit within `dash`).
-/

abbrev Cap := X 4
abbrev flat (a : ℝ) : Cap := fun _ => a

section
omit [Epoch]
variable {ι : Type}

/-- Componentwise cost comparison. -/
def Cheaper (a b : ℋ (ι → ℝ)) := ∀ i, G.Dom (a i) (b i)
scoped infix:50 " ≼ " => Cheaper

namespace Cheaper
variable {a b c : ℋ (ι → ℝ)} {r s : ℋ ℝ}

theorem refl : a ≼ a := fun _ => .refl
theorem trans (h : a ≼ b) (i : b ≼ c) : a ≼ c := fun _ => (h _).trans (i _)

theorem mul (h : a ≼ b) (g : G.Dom r s) : r • a ≼ s • b := fun _ => g.mul (h _)

theorem more (g : G.Dom (1 : ℋ ℝ) r) : a ≼ r • a := by
  simpa only [one_smul] using (refl (a := a)).mul g

theorem sum {κ : Type} {a' b' : ℋ (κ → ℝ)} (h : a ≼ b) (g : a' ≼ b') :
    Sum.elim a a' ≼ Sum.elim b b' :=
  fun i => match i with
  | .inl j => h j
  | .inr j => g j

end Cheaper
end

abbrev fast : ℋ Cap := flat speed

namespace Site
variable (s : Site n)

abbrev iso : ℋ Cap := flat s.R
abbrev slow : ℋ Cap := s.σ.slow s.R s.y
abbrev two : ℋ Cap := twoCap rates s.d s.R s.σ.ℓ
abbrev edge : ℋ Cap := s.σ.edge s.R s.y
abbrev core : ℋ Cap := s.σ.core s.R

/-- Soft time costs on tape. -/
abbrev dash : ℋ Cap := ixt speed (fun _ => speed) s.R

/-- Soft time costs on comoving labels. -/
abbrev run : ℋ Cap := X.cons s.R (fun _ => speed)

/-- Eulerian costs. -/
abbrev rush : ℋ Cap := flat (speed / s.d)

abbrev rc : ℋ ℝ := s.σ.rc s.y
abbrev rh : ℋ ℝ := s.σ.rh s.y

variable [Ladder] [Coast]

omit [Coast] in
theorem speed_R : G.Dom s.R speed := by
  unfold speed
  dominance only [s.modest.hi]

omit [Ladder] [Coast] in
theorem ℓ_bounds : H.Lo (-0.98) s.σ.ℓ ∧ H.Bd (-0.8) s.σ.ℓ := by
  have t := Tariff.lens (a := s.i.track)
  exact ⟨Tariff.waist_lo t, Tariff.waist_bd t⟩

omit [Coast] in
theorem lam_speed : G.Dom s.σ.lam⁻¹ speed := by
  change G.Dom (diffB * s.σ.ℓ ^ 2)⁻¹ speed
  unfold speed
  dominance only [s.ℓ_bounds]

theorem W : G.Dom (1 : ℋ ℝ) (s.σ.W s.R s.y) :=
  s.modest.lo.trans (s.valid.W s.y).2.1

theorem iso_slow : s.iso ≼ s.slow :=
  fun i => (s.valid.caps s.inside.2 i).2.2.1

theorem slow_edge : s.slow ≼ s.edge :=
  fun i => (s.valid.caps s.inside.2 i).2.2.2.1

theorem edge_core : s.edge ≼ s.core :=
  fun i => (s.valid.caps s.inside.2 i).2.2.2.2.1

omit [Coast] in
theorem core_dash : s.core ≼ s.dash := by
  have h : G.Dom s.σ.ℓ⁻¹ speed := by
    unfold speed; dominance only [s.ℓ_bounds]
  rintro i
  cases i using tx_cases
  · exact s.speed_R
  · simpa only [core, Span.core, dash, ixt_tx]
  · exact .refl

theorem slow_dash : s.slow ≼ s.dash :=
  s.slow_edge.trans (s.edge_core.trans s.core_dash)

omit [Coast] in
theorem dash_fast : s.dash ≼ fast := by
  intro i
  cases i using tx_cases
  · exact .refl
  · simp only [dash, ixt_tx]
    exact .refl
  · exact s.speed_R

omit [Coast] in
theorem iso_run : s.iso ≼ s.run :=
  fun i => Fin.cases Gauge.Dom.refl (fun j => by simp only [run, X.cons_succ]; exact s.speed_R) i

theorem slow_d : s.slow ≼ s.d⁻¹ • s.iso := by
  intro i
  change G.Dom (s.slow i) (s.d⁻¹ * s.R)
  have a : G.Dom (s.slow i * s.σ.par s.y i) s.R :=
    (s.valid.caps s.inside.2 i).2.2.2.2.2.1
  have b : G.Dom s.d (s.σ.par s.y i) :=
    (s.valid.par s.inside.2 i).2.2
  dominance only [a, b, s.d_pos]

theorem slow_warm (h : ¬ s.cold) : s.slow ≼ s.iso := by
  refine s.slow_d.trans fun i => ?_
  change G.Dom (s.d⁻¹ * s.R) s.R
  dominance only [s.warm h]

omit [Coast] [Ladder] in
private theorem two_eq (i : Fin 4) : ∃ j, Ev (s.two i = s.slow j) := by
  refine Fin.cases ⟨0, .all rfl⟩ (fun j => Fin.cases ⟨0, .all rfl⟩ (fun k => ?_) j) i
  refine ⟨tx k, ?_⟩
  evt []
  rw [two, twoCap_succ_succ, slow, Span.slow, Span.cap, ixt_tx, min_comm]
  rw [tVec, show (1 / 2 : ℝ) = 0.5 by norm_num]
  rfl

theorem iso_two : s.iso ≼ s.two := by
  intro i
  obtain ⟨j, e⟩ := s.two_eq i
  evrw [e]
  exact s.iso_slow j

theorem two_warm (h : ¬ s.cold) : s.two ≼ s.iso := by
  intro i
  obtain ⟨j, e⟩ := s.two_eq i
  evrw [e]
  exact s.slow_warm h j

theorem ρ_pos (h : s.active) : Ev (0 < s.ρ) := s.good.rho_pos (s.active_in h)

theorem cap_iff (h : s.active) : s.two ≼ s.S.cap s.x ∧ s.S.cap s.x ≼ s.two := by
  by_cases c : s.cold
  · have lp : Ev (0 < s.σ.ℓ) := s.valid.ℓ_pos
    have step {x y : ℋ ℝ} (px : Ev (0 < x)) (py : Ev (0 < y)) (le : G.Dom y x) :
        twoCap rates x s.R s.σ.ℓ ≼ twoCap rates y s.R s.σ.ℓ := by
      refine fun i => Fin.cases Gauge.Dom.refl (fun j => Fin.cases Gauge.Dom.refl (fun k => ?_) j) i
      simp only [twoCap_succ_succ, tVec]
      dominance only [le, px, py, (Climate.rate.weights k).2, s.one_R, lp]
    constructor <;> intro i <;> unfold Slow.cap <;> evrw [s.stripe c]
    · exact step s.d_pos (s.ρ_pos h) (s.shell_pair h).2 i
    · exact step (s.ρ_pos h) s.d_pos (s.shell_pair h).1 i
  · refine ⟨(s.two_warm c).trans (s.good.cap_lo (s.active_in h)), Cheaper.trans ?_ s.iso_two⟩
    intro i
    apply (s.good.cap_hi (s.active_in h) i).trans
    change G.Dom (s.R / Real.sqrt s.ρ) s.R
    dominance only [s.warm c, s.shell_pair h, s.ρ_pos h]

theorem xx_bd : G.Dom (xx s.y) 1 := s.valid.xx_bd s.inside
theorem rc_size : Ev (0 < s.rc) ∧ G.Dom s.rc 1 :=
  let a := s.valid.rc s.inside
  ⟨a.1, a.2.1⟩

theorem rh_bd : G.Dom s.rh 1 := (s.valid.rh s.inside).2.1

/-- Collar analysis: at early-enough wedge sites, the only possible
obstructions to being clear are subdued by depth or localization. -/
theorem collar (h : Ev (s.x ∈ (drum 95).wedge)) (u : Ev (¬ s.c.Clear s.y)) :
    K.Negl s.d ∨ ¬ K.Lo 0 s.rc := by
  by_cases n : Ev (s.c.Narrow s.y)
  · left
    have a : Ev (s.t ∈ Icc s.σ.lo (s.σ.lo + s.σ.width)) := by
      evt [s.range, s.early h, n, u] with r e n u
      exact ⟨r.1, le_of_not_ge fun b => u ⟨n, b, e⟩⟩
    have b : Ev (s.σ.width ≤ 1) := by
      change Ev (R0 ^ (-0.1:ℝ) ≤ 1)
      dominance only
    have f : ordinary.Dom (s.t - s.σ.lo) 1 := by vdom [a, b]
    have k : G.Dom s.d (s.σ.d s.σ.lo) := s.valid.d_near f
    have m : K.Negl (s.σ.d s.σ.lo) := s.valid.good.lo_deep
    dominance only [k, m]
  · right
    let z : ℋ ℝ := max (|s.y 0| - shutter) 0 + ‖xx s.y‖
    have a : Ev (R0 ^ (-0.1:ℝ) / 2 ≤ z) := by
      have b : Ev (R0 ^ (-0.1:ℝ) ≤ shutter) := by
        dominance only [show Ev (0 < shutter) from s.r_pos]
      have c : Ev (¬ (|s.y 0| ≤ 4 * shutter ∧ ‖xx s.y‖ ≤ R0 ^ (-0.1:ℝ) / 2)) := Ev.not_iff.mpr n
      unfold z
      evt [b, c, show Ev (0 < shutter) from s.r_pos] with b c r
      price only [b, c, r, norm_nonneg (xx s.y)]
    change ¬ K.Lo 0 (1 + R0 ^ (0.25 : ℝ) * z)⁻¹
    dominance only [a]

end Site

/-! ## Moves

A small vocabulary for composition of the many observer changes. Include
destination point (matching eventually), so that composition is simple.
Two modes: Shift (plain), Move (with plots).
-/

section
omit [Epoch]

variable {E F H : Type} {ι κ γ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Axes F κ]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Pointed change of coordinates, unplotted. -/
structure Shift (f : ℋ (E → F)) (x : ℋ E) (y : ℋ F)
    (a : ℋ (ι → ℝ)) (b : ℋ (κ → ℝ)) : Prop where
  here : Ev (f x = y)
  fits : G.Fits ⊤ f x a b

/-- Pointed change of coordinates, in a plot with fixed parameter fees. -/
structure Move (p : ℋ (X n)) (f : ℋ (X n → E → F)) (x : ℋ E) (y : ℋ F)
    (c : ℋ (X n)) (a : ℋ (ι → ℝ)) (b : ℋ (κ → ℝ)) : Prop where
  here : Ev (f p x = y)
  fits : G.Fits ⊤ (uncurry f) (p, x) (Sum.elim c a) b Mask.simple.left

/-- Plotted symbol at all orders (simple words in the parameter axes). -/
def Jet (p : ℋ (X n)) (f : ℋ (X n → E → H)) (x : ℋ E)
    (c : ℋ (X n)) (a : ℋ (ι → ℝ)) (t : ℋ ℝ) :=
  G.Sym ⊤ (uncurry f) (p, x) (Sum.elim c a) t Mask.simple.left

variable {x : ℋ E} {y : ℋ F} {z : ℋ H} {p : ℋ (X n)}
  {a a' : ℋ (ι → ℝ)} {b b' : ℋ (κ → ℝ)} {d : ℋ (γ → ℝ)}
  {c c' : ℋ (X n)} {r t : ℋ ℝ}

namespace Shift
variable {f g : ℋ (E → F)}

theorem change (h : Shift f x y a b) (ha : a ≼ a') (hb : b' ≼ b) :
    Shift f x y a' b' := ⟨h.here, (h.fits.cost_left ha).cost_right hb⟩

theorem comp [Axes H γ] [Fintype κ] {g : ℋ (F → H)}
    (hg : Shift g y z b d) (hf : Shift f x y a b) :
    Shift (fun u => g (f u)) x z a d := by
  have h := And.intro hg.here hg.fits
  evrw [← hf.here] at h
  exact ⟨h.1, h.2.comp hf.fits⟩

theorem congr (hf : Shift f x y a b) (h : Ev (g =ᶠ[𝓝 x] f)) :
    Shift g x y a b :=
  ⟨(hf.here.and h).mono fun e => e.2.eq_of_nhds.trans e.1, hf.fits.congr h⟩

theorem id : Shift (fun x => x) x x a a := ⟨.all rfl, .id⟩

theorem add_const {v z : ℋ E} (h : Ev (x + v = z)) :
    Shift (fun y => y + v) x z a a :=
  ⟨h, .add .id (.const _)⟩

theorem sub_const {v z : ℋ E} (h : Ev (x - v = z)) :
    Shift (fun y => y - v) x z a a :=
  ⟨h, .sub .id (.const _)⟩

theorem lift [Fintype ι] (h : Shift f x y a b) :
    Move p (fun _ => f) x y c a b :=
  ⟨h.here, h.fits.comp (f := Prod.snd) .snd_proj⟩

theorem drift {v : ℋ (F → H)} [Fintype κ] (h : Shift f x y a b)
    (hv : G.Drift ⊤ v y b t) : G.Drift ⊤ (fun z => v (f z)) x a t := by
  evrw [← h.here] at hv
  exact hv.comp h.fits

theorem germ {B : ℋ (F → Prop)} (h : Shift f x y a b) (e : Ev (∀ᶠ z in 𝓝 y, B z)) :
    Ev (∀ᶠ z in 𝓝 x, B (f z)) := by
  evt [h.here, h.fits.uc.continuous, e] with k c e
  rw [← k] at e
  exact c.eventually e

end Shift

variable {f g : ℋ (X n → E → F)}

namespace Move

theorem change (h : Move p f x y c a b) (hc : c ≼ c') (ha : a ≼ a') (hb : b' ≼ b) :
    Move p f x y c' a' b' := ⟨h.here, (h.fits.cost_left (hc.sum ha)).cost_right hb⟩

theorem charge (h : Move p f x y c a b) (hc : c ≼ c') :
    Move p f x y c' a b := h.change hc .refl .refl

theorem ramp (h : Move p f x y c a b) (hr : G.Dom (1 : ℋ ℝ) r) :
    Move p f x y (r • c) (r • a) (r • b) := by
  refine ⟨h.here, (h.fits.ramp hr).cost_left ?_⟩
  rintro (_ | _) <;> exact .refl

theorem congr (hf : Move p f x y c a b)
    (h : Ev (uncurry g =ᶠ[𝓝 (p, x)] uncurry f)) :
    Move p g x y c a b :=
  ⟨(hf.here.and h).mono fun e => e.2.eq_of_nhds.trans e.1, hf.fits.congr h⟩

theorem comp [Axes H γ] [Fintype κ] {g : ℋ (X n → F → H)}
    (hg : Move p g y z c b d) (hf : Move p f x y c a b) :
    Move p (fun q v => g q (f q v)) x z c a d := by
  have h := And.intro hg.here hg.fits
  evrw [← hf.here] at h
  exact ⟨h.1, h.2.comp_mask (g := uncurry g) (b := Mask.base) (f := fun v : X n × E => (v.1, f v.1 v.2))
    (Gauge.Fits.fst_proj.prodMk hf.fits) (Gauge.Tied.fst.prodMk .untagged)⟩

/-- Pre-compose a germ equality with a move. -/
theorem germ (h : Move p f x y c a b) {B : ℋ (X n × F → Prop)}
    (he : Ev (∀ᶠ z in 𝓝 (p, y), B z)) :
    Ev (∀ᶠ z in 𝓝 (p, x), B (z.1, f z.1 z.2)) := by
  evt [h.here, h.fits.uc.continuous, he] with e k he
  rw [← e] at he
  exact (continuousAt_fst.prodMk k).eventually he

theorem base (hf : Move p f x y c a b) : Shift (f p) x y a b :=
  ⟨hf.here, .of_scaled
    (hf.fits.uc.comp (f := fun v => (p, v)) ((UCAt.const p).prod (UCAt.of_ev (.all contDiffAt_id))))
    fun i => (hf.fits.scaled i).onFiber⟩

/-- The base fit may offer better (e.g. anisotropic) prices at destination.
Given the (possibly coarser) plotted fit, prolong that advantage to plots
by paying a factor on parameters only: a word hitting the parameters
absorbs the surcharge at destination. Pure spatial words see only the base. -/
theorem upgrade (hf : Move p f x y c a b) (base : Shift (f p) x y a' b')
    (hr : G.Dom (1 : ℋ ℝ) r) (ha : a ≼ a') (hb : b' ≼ r • b) :
    Move p f x y (r • c) a' b' := by
  refine ⟨hf.here, hf.fits.uc, fun w j nw lw mw => ?_⟩
  by_cases mix : ∃ i, Sum.inl i ∈ w
  · obtain ⟨i, hi⟩ := mix
    obtain ⟨l, v, rfl⟩ := List.append_of_mem hi
    have k (u) := Gauge.Dom.list_prod u (fun i _ => (Cheaper.more (a := c) hr).sum ha i)
    have step : G.Dom (b' j) (r * b j) := hb j
    have h := hf.fits.bound _ j nw lw mw
    simp only [List.map_append, List.map_cons, Sum.elim_inl, List.prod_append, List.prod_cons,
      Pi.smul_apply, smul_eq_mul] at h ⊢
    dominance +defeq only [k l, k v, step, h]
  · obtain ⟨l, rfl⟩ : ∃ l : List ι, w = l.map Sum.inr := by
      refine ⟨w.filterMap Sum.getRight?, ?_⟩
      rw [List.map_filterMap]
      exact List.filterMap_some.symm.trans (List.filterMap_congr
        (fun | .inl _, h => (mix ⟨_, h⟩).elim | .inr _, _ => rfl))
    have nl : l ≠ [] := by simpa using nw
    simp only [List.map_map]
    refine (base.fits.bound l j nl le_top).congr ?_
    evt [hf.fits.uc l.length le_top] with h
    exact congrArg (fun z => b' j * Axes.coord j z) (pds_right l h)

end Move

namespace Jet
variable {u v : ℋ (X n → E → H)}

theorem congr (h : Jet p u x c a t)
    (hv : Ev (uncurry v =ᶠ[𝓝 (p, x)] uncurry u)) :
    Jet p v x c a t := Gauge.Sym.congr h hv

theorem size (h : Jet p u x c a t) (h' : G.Dom t r) :
    Jet p u x c a r := h.mono h'

theorem cost (h : Jet p u x c a t) (hc : c ≼ c') (ha : a ≼ a') :
    Jet p u x c' a' t := Gauge.Sym.cost h (hc.sum ha)

theorem pull [Fintype κ] {v : ℋ (X n → F → H)}
    (h : Jet p v y c b t) (f₁ : Move p f x y c a b) :
    Jet p (fun q z => v q (f q z)) x c a t := by
  unfold Jet at h
  evrw [← f₁.here] at h
  exact h.fiber (g := uncurry f) f₁.fits

end Jet
end

section Comparison
omit [Epoch]

variable {E F H ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  {u v : ℋ (E → F)} {x : ℋ E} {a : ℋ (ι → ℝ)} {m : Mask ι}
  {l : F} {φ : F → H}

/-- A power-small symbol comparison survives any smooth operation. -/
theorem compare_small {b : ℋ ℝ}
    (e : G.Sym ⊤ (fun x => u x - v x) x a b m)
    (small : ¬ K.Lo 0 b) (h : G.Drift ⊤ v x a 1 m)
    (cv : Cv (v x) l) (reg : CAt ⊤ φ l) :
    G.Sym ⊤ (fun x => φ (u x) - φ (v x)) x a b m := by
  refine e.compare_cv ?_ h ?_ cv (reg.lower le_top)
  · simpa only [sub_add_cancel] using (e.drift.mono (by dominance only [small])).add h
  · have d : Fleck (u x) (v x) := Fleck.of_not_lo (by dominance only [small, e.val])
    exact d.cv_of cv

end Comparison

/-! ## Routes

Map dictionary (all base points from the site; arrows in both directions):

* comoving u ⇄ aligned x: car, uncar
* tape y ⇄ lab e: lab, read
* tape y ⇄ comoving u: pack, unpack
* comoving u ⇄ lab e: boat, haul

To center a comoving point subtract `τ` on the clock.
Comoving coordinates here are with *absolute* clock.
-/

namespace Site
variable (s : Site n)

abbrev car : ℋ (X 4 → X 4) := com Cyl.focus rates s.τ
abbrev uncar : ℋ (X 4 → X 4) := uncom Cyl.focus rates s.τ

abbrev u : ℋ (X 4) := s.uncar s.x

abbrev lab : ℋ (X n → X 4 → X 4) := fun q y => (s.g q).emb y + s.c.offset

abbrev read : ℋ (X n → X 4 → X 4) := fun q e => (s.g q).back (e - s.c.offset)

abbrev pack : ℋ (X n → X 4 → X 4) := fun q => s.uncar ∘ (s.v q).back ∘ s.lab q

abbrev unpack : ℋ (X n → X 4 → X 4) := fun q => s.read q ∘ (s.v q).chart ∘ s.car

/-! ### Recentering -/

theorem pack_fwd [Cur] (q y) :
    s.pack q y = s.reed.fwd s.A s.g q y + s.c.offset :=
  s.A.unmap_center (s.v q) ((s.g q).emb y)

theorem unpack_bwd [Cur] (q u) :
    s.unpack q u = s.reed.bwd s.A s.g q (u - s.c.offset) := by
  obtain ⟨u, rfl⟩ : ∃ v, u = v + s.c.offset := ⟨_, (sub_add_cancel _ _).symm⟩
  rw [add_sub_cancel_right]
  change (s.g q).back ((s.v q).chart (s.A.toAligned (u + s.A.c.offset)) - s.A.c.offset) = _
  rw [Rail.map_center, add_sub_cancel_right]
  rfl

theorem u_den [Cur] : s.u = s.den := s.pack_fwd s.p s.y

variable [Ladder] [Coast]

theorem radius : Ev (Cyl.rad s.e ≤ 0.3) := by
  obtain ⟨C, a⟩ := Climate.rim.point
  evt [a, s.fits.master] with a m
  exact (a.work 99 (by constructor <;> norm_num)).small m

theorem spatial (i : Fin 3) : G.Dom (s.x i.succ - Cyl.focus i) 1 := by
  have h : G.Dom (s.x - s.e) 1 := (Clear.offset (x := s.e) s.plume.clear .back).val
  have a : G.Dom (s.x i.succ - s.e i.succ) 1 :=
    h.clm (Axes.coord i.succ)
  have b : Ev (‖s.e i.succ‖ ≤ 0.3) :=
    s.radius.mono fun h => (norm_le_pi_norm (X.tail s.e) i).trans ((norm_le_len _).trans h)
  vdom [a, b]

/-! ### Comoving shifts

Price of the uncomoving map: rather than charging spatial derivatives
more, one can decrease the destination fees uniformly by d.
-/

private theorem weights (i : Fin 3) : wt rates i ∈ Icc (0 : ℝ) 1 :=
  Ioc_subset_Icc_self (Climate.rate.weights.wt_mem i)

theorem clock_bd : G.Dom s.D 1 := s.depth_pair.2.trans s.d_bd

theorem roll_car : Shift s.car s.u s.x s.iso s.iso :=
  ⟨.all (com_uncom ..),
    com_fits_flat weights s.spatial s.clock_bd s.modest.lo⟩

theorem roll_uncar : Shift s.uncar s.x s.u s.iso (s.d • s.iso) := by
  refine ⟨.all rfl,
    uncom_fits_flat weights s.spatial s.clock_bd s.modest.lo ?_ (fun _ => ?_)⟩
  · change G.Dom (s.d * s.R) s.R
    dominance only [s.d_bd]
  · change G.Dom (s.d * s.R) (s.R * s.D)
    dominance only [s.depth_pair]

theorem roll_uncar_warm (h : ¬ s.cold) : Shift s.uncar s.x s.u s.iso s.iso :=
  s.roll_uncar.change .refl (.more (s.warm h))

theorem v_forward : Move s.p (fun q => (s.v q).chart) s.x s.e s.pc s.iso s.iso :=
  ⟨s.chart, s.plume.fits .fwd⟩

theorem v_back : Move s.p (fun q => (s.v q).back) s.e s.x s.pc s.iso s.iso :=
  ⟨.all rfl, Plumed.fits (x := s.e) s.plume .back⟩

/-! ### Tape changes -/

omit [Ladder] [Coast] in
theorem recent {cap : ℋ Cap} :
    Shift (fun z => z + s.c.offset) s.z s.e cap cap :=
  .add_const (.all rfl)

omit [Ladder] [Coast] in
theorem uncent {cap : ℋ Cap} :
    Shift (fun e => e - s.c.offset) s.e s.z cap cap :=
  .sub_const (.all (add_sub_cancel_right ..))

omit [Ladder] [Coast] in
private theorem patch {f g : ℋ (X n → X 4 → X 4)} (h : s.reed.Patch s.A f g s.y) :
    Move s.p f s.y (f s.p s.y) s.pc s.iso s.iso ∧
    Move s.p g (f s.p s.y) s.y s.pc s.iso s.iso := by
  have c (i) : G.Dom (s.iso i * s.R⁻¹) 1 := by
    change G.Dom (s.R * s.R⁻¹) 1; dominance only
  exact ⟨⟨.all rfl, h.fw.high.fits c⟩,
    h.left.mono (fun e => e.self_of_nhds),
    (h.right _ (.all (by intro; exact (dist_self _).le.trans (sq_nonneg _)))).1.high.fits c⟩

omit [Ladder] [Coast] in
private theorem recenter {a b : ℋ Cap}
    (f : Move s.p (s.reed.fwd s.A s.g) s.y (s.reed.fwd s.A s.g s.p s.y) s.pc a b)
    (g : Move s.p (s.reed.bwd s.A s.g) (s.reed.fwd s.A s.g s.p s.y) s.y s.pc b a) :
    Move s.p s.pack s.y s.u s.pc a b ∧
    Move s.p s.unpack s.u s.y s.pc b a := by
  constructor
  · refine ((Shift.add_const (v := s.c.offset) (.all s.u_den.symm)).lift.comp f).congr ?_
    exact .all (Eventually.of_forall fun _ => s.pack_fwd _ _)
  · refine (g.comp (Shift.sub_const (v := s.c.offset) ?_).lift).congr ?_
    · evt []; rw [s.u_den, den, add_sub_cancel_right]
    · exact .all (Eventually.of_forall fun _ => s.unpack_bwd _ _)

/-- Warm: basic laboratory motions are isotropic, already via the draw patch. -/
theorem mild (h : ¬ s.cold) :
    Move s.p s.lab s.y s.e s.pc s.iso s.iso ∧
    Move s.p s.read s.e s.y s.pc s.iso s.iso := by
  obtain ⟨a, b⟩ := s.patch (s.draw.patch s.here h)
  exact ⟨s.recent.lift.comp a, b.comp s.uncent.lift⟩

/-- Basic pack/unpack motion: isotropic at the working rate. -/
theorem basic :
    Move s.p s.pack s.y s.u s.pc s.iso s.iso ∧
    Move s.p s.unpack s.u s.y s.pc s.iso s.iso := by
  by_cases c : s.cold
  · obtain ⟨a, b⟩ := s.patch (s.tail c).patch
    exact s.recenter a b
  obtain ⟨a, b⟩ := s.mild c
  exact ⟨(s.roll_uncar_warm c).lift.comp (s.v_back.comp a),
    (b.comp s.v_forward).comp s.roll_car.lift⟩

/-- Same, with anisotropic transverse surcharge. -/
theorem stripe_motion :
    Move s.p s.pack s.y s.u s.pc s.slow s.two ∧
    Move s.p s.unpack s.u s.y s.pc s.two s.slow := by
  by_cases c : s.cold
  · have h := s.tail c
    exact s.recenter ⟨.all rfl, h.fits.1⟩ ⟨(s.patch h.patch).2.here, h.fits.2⟩
  exact ⟨s.basic.1.change .refl s.iso_slow (s.two_warm c),
    s.basic.2.change .refl s.iso_two (s.slow_warm c)⟩

/-! ### Returning to the lab -/

abbrev boat (L : ℋ (X n → Loom)) : ℋ (X n → X 4 → X 4) :=
  fun q => (L q).chart ∘ s.car

abbrev haul : ℋ (X n → X 4 → X 4) :=
  fun q => s.uncar ∘ (s.v q).back

theorem boat_move :
    Move s.p (s.boat s.v) s.u s.e s.pc s.iso s.iso :=
  s.v_forward.comp s.roll_car.lift

theorem haul_move :
    Move s.p s.haul s.e s.u s.pc s.iso (s.d • s.iso) :=
  s.roll_uncar.lift.comp s.v_back

theorem boat_haul :
    Ev (∀ᶠ z in 𝓝 (s.p, s.e), s.boat s.v z.1 (s.haul z.1 z.2) = z.2) := by
  simp only [boat, haul, comp_apply, car, uncar, com_uncom]
  have h := Plumed.right (x := s.e) s.plume
  exact h

theorem haul_boat :
    Ev (∀ᶠ z in 𝓝 (s.p, s.u), s.haul z.1 (s.boat s.v z.1 z.2) = z.2) := by
  evt [(s.roll_car.lift (c := s.pc)).germ s.plume.left] with h
  filter_upwards [h] with z h
  change (s.v z.1).back (s.boat s.v z.1 z.2) = s.car z.2 at h
  exact (congrArg s.uncar h).trans (uncom_com ..)

theorem read_lab :
    Ev (∀ᶠ z in 𝓝 (s.p, s.y), s.read z.1 (s.lab z.1 z.2) = z.2) := by
  evt [s.geo.point s.y s.inside] with h
  filter_upwards [h] with z h
  rw [read, lab, add_sub_cancel_right]
  exact h.back

theorem lab_read :
    Ev (∀ᶠ z in 𝓝 (s.p, s.e), s.lab z.1 (s.read z.1 z.2) = z.2) := by
  have m := (s.uncent (cap := s.iso)).lift (p := s.p) (c := s.pc)
  evt [m.germ (s.geo.rightInv s.y s.inside)] with h
  filter_upwards [h] with z h
  change (s.g z.1).emb (s.read z.1 z.2) = z.2 - s.c.offset at h
  rw [lab, h, sub_add_cancel]

theorem boat_pack :
    Ev (∀ᶠ z in 𝓝 (s.p, s.y), s.boat s.v z.1 (s.pack z.1 z.2) = s.lab z.1 z.2) := by
  evt [(s.geo.emb s.y s.inside).continuous, s.boat_haul] with c h
  exact (continuousAt_fst.prodMk (c.add_const s.c.offset)).eventually h

theorem unpack_haul :
    Ev (∀ᶠ z in 𝓝 (s.p, s.e), s.unpack z.1 (s.haul z.1 z.2) = s.read z.1 z.2) :=
  s.boat_haul.mono fun h => h.mono fun _ => congrArg (s.read _)

theorem unpack_pack :
    Ev (∀ᶠ z in 𝓝 (s.p, s.y), s.unpack z.1 (s.pack z.1 z.2) = z.2) := by
  evt [s.boat_pack, s.read_lab] with a b
  exact (a.and b).mono fun _ h => (congrArg (s.read _) h.1).trans h.2

theorem pack_unpack :
    Ev (∀ᶠ z in 𝓝 (s.p, s.u), s.pack z.1 (s.unpack z.1 z.2) = z.2) := by
  evt [s.boat_move.germ s.lab_read, s.haul_boat] with a b
  exact (a.and b).mono fun _ h => (congrArg (s.haul _) h.1).trans h.2

theorem high_d : G.Dom (1 : ℋ ℝ) s.d⁻¹ := by
  dominance only [s.d_bd, s.d_pos]

abbrev toll (c : ℋ (X n)) : ℋ (X n) := (speed / s.d) • c

omit [Coast] [Ladder] in
theorem speed_lo : G.Dom (1 : ℋ ℝ) speed := by
  unfold speed; dominance only

theorem toll_lo : G.Dom (1 : ℋ ℝ) (speed / s.d) := by
  dominance only [speed_lo, s.high_d]

theorem iso_rush : G.Dom s.R (speed / s.d) := by
  dominance only [s.speed_R, s.high_d]

omit [Coast] in
private theorem accelerate' {f : ℋ (X n → X 4 → X 4)} {x y : ℋ (X 4)}
    {c : ℋ (X n)} {a : ℋ ℝ} {b b' : ℋ Cap}
    (h : Move s.p f x y c s.iso b) (ha : G.Dom s.R a) (hb : b' ≼ (a / s.R) • b) :
    Move s.p f x y (a • c) (flat a) b' := by
  have r : G.Dom (1 : ℋ ℝ) (a / s.R) := by dominance only [ha, s.modest.lo]
  refine (h.ramp r).change ?_ ?_ hb <;> intro i <;>
    simp only [iso, flat, Pi.smul_apply, smul_eq_mul] <;>
    dominance only [s.modest.lo]

omit [Coast] in
theorem accelerate {f : ℋ (X n → X 4 → X 4)} {x y : ℋ (X 4)} {c : ℋ (X n)} {a : ℋ ℝ}
    (h : Move s.p f x y c s.iso s.iso) (ha : G.Dom s.R a) :
    Move s.p f x y (a • c) (flat a) (flat a) := by
  refine s.accelerate' h ha fun i => ?_
  change G.Dom a (a / s.R * s.R)
  dominance only [s.modest.lo]

theorem unpack_fast :
    Move s.p s.unpack s.u s.y (speed • s.pc) fast fast :=
  s.accelerate s.basic.2 s.speed_R

/-- Return from the lab at spatial speed/d to tape at speed. -/
theorem read_fast : Move s.p s.read s.e s.y (s.toll s.pc) s.rush fast := by
  have h : Move s.p s.haul s.e s.u (s.toll s.pc) s.rush fast := by
    refine s.accelerate' s.haul_move s.iso_rush (fun i => ?_)
    change G.Dom speed (speed / s.d / s.R * (s.d * s.R))
    dominance only [s.d_pos, s.one_R]
  have c : speed • s.pc ≼ s.toll s.pc := .mul .refl (by dominance only [s.high_d])
  exact ((s.unpack_fast.charge c).comp h).congr
    (s.unpack_haul.mono fun e => e.mono fun _ => Eq.symm)

/-! ### Changing pose

Same pose at base, possibly very different variations (even when
their germs around the tape are governed by the same equation).
We only use forward pose moves.
-/

/-- The new pose plot: shared at base, with fees `c` also covering
those of the original pose plot. -/
structure Guest (L : ℋ (X n → Loom)) (c : ℋ (X n)) : Prop where
  cover : s.pc ≼ c
  shared : Ev ((s.v s.p).pose = (L s.p).pose)
  forward : Move s.p (fun q => (L q).chart) s.x s.e c s.iso s.iso

theorem guest {L : ℋ (X n → Loom)} {pc : ℋ (ℝ → X n)}
    (b : s.boxed) (a : s.r.Center L pc) (paid : s.r.Paid pc s.e) :
    s.Guest L (pc (s.x 0)) := by
  refine ⟨fun j => (s.pc_cover j).trans (paid (s.covered b) j), a.shared s.ok,
    ?_, (center_plume s.hr a (s.x 0)).fits .fwd⟩
  evt [a.shared s.ok, s.chart] with h k
  rw [Loom.chart, ← h]
  exact k

theorem frozen : s.Guest (fun _ => s.v s.p) s.pc :=
  ⟨.refl, .all rfl, s.v_forward.base.lift⟩

abbrev warp (L : ℋ (X n → Loom)) : ℋ (X n → X 4 → X 4) :=
  fun q => s.haul q ∘ s.boat L q

abbrev openBox (L : ℋ (X n → Loom)) : ℋ (X n → X 4 → X 4) :=
  fun q => s.read q ∘ s.boat L q

namespace Guest
variable {s} {L : ℋ (X n → Loom)} {c : ℋ (X n)} (h : s.Guest L c)
include h

omit [Ladder] [Coast] in
theorem same : Ev (s.boat L s.p = s.boat s.v s.p) := by
  evt [h.shared] with e
  unfold Site.boat Loom.chart
  rw [e]

theorem boat : Move s.p (s.boat L) s.u s.e c s.iso s.iso :=
  h.forward.comp s.roll_car.lift

/-- Deterioration d borne solely by the plot costs. -/
theorem warp_move :
    Move s.p (s.warp L) s.u s.u (s.d⁻¹ • c) s.iso s.iso := by
  have low : Move s.p (s.warp L) s.u s.u c s.iso (s.d • s.iso) :=
    (s.haul_move.charge h.cover).comp h.boat
  have d : s.iso ≼ s.d⁻¹ • (s.d • s.iso) := by
    intro i
    simp only [Pi.smul_apply, smul_eq_mul]
    dominance only [s.d_pos]
  refine low.upgrade (Shift.id.congr ?_) s.high_d .refl d
  evt [h.same, s.haul_boat] with e k
  unfold Site.warp
  rw [e]
  exact (continuousAt_const.prodMk continuousAt_id).eventually k

/-- Unpack at isotropic cost even after changing pose.
Crucially, absorb the `d` loss of `haul` already at the level of
`warp`, before passing through `unpack` (avoid a loss per derivative). -/
theorem open_move :
    Move s.p (s.openBox L) s.u s.y (s.d⁻¹ • c) s.iso s.iso := by
  refine ((s.basic.2.charge (h.cover.trans (.more s.high_d))).comp h.warp_move).congr ?_
  evt [h.boat.germ s.unpack_haul] with k
  exact k.mono fun _ => Eq.symm

omit [Coast] [Ladder] in
private theorem shift {a b : ℋ Cap} (f : Shift (s.unpack s.p) s.u s.y a b) :
    Shift (s.openBox L s.p) s.u s.y a b :=
  f.congr (h.same.mono fun e => Eventually.of_forall fun _ =>
    congrArg (s.read _) (congrFun e _))

theorem open_slow :
    Move s.p (s.openBox L) s.u s.y ((s.d⁻¹ ^ 2) • c) s.two s.slow := by
  simp only [sq, mul_smul]
  exact h.open_move.upgrade (h.shift s.stripe_motion.2.base) s.high_d s.iso_two s.slow_d

theorem open_fast : Move s.p (s.openBox L) s.u s.y (s.toll c) fast fast := by
  simp only [toll, div_eq_mul_inv, mul_smul]
  exact s.accelerate h.open_move s.speed_R

theorem open_run (f : Shift (s.unpack s.p) s.u s.y s.run s.dash) :
    Move s.p (s.openBox L) s.u s.y (s.toll c) s.run s.dash := by
  simp only [toll, div_eq_mul_inv, mul_smul]
  refine h.open_move.upgrade (h.shift f) speed_lo s.iso_run (s.dash_fast.trans fun i => ?_)
  change G.Dom speed (speed * s.R)
  dominance only [s.one_R]

end Guest

/-! ### Canonical shells -/

private theorem shell {t v : ℋ ℝ} (a : ℋ Cap)
    (h : G.Dom (depth rates t (s.x 0)) (depth rates v (s.x 0))) :
    Shift (fun p => uncom Cyl.focus rates v (com Cyl.focus rates t p))
      (uncom Cyl.focus rates t s.x) (uncom Cyl.focus rates v s.x) a a :=
  ⟨.all (congrArg _ (com_uncom ..)), uncom_com_fits weights h⟩

abbrev unbox : ℋ (X 4 → X 4) := uncom Cyl.focus rates (s.S.offset s.x)

/-- The two comoving boxes (tape and canonical) differ just
by a dilation in spatial coordinates, with factors of order one. -/
theorem rebox (h : s.active) (a : ℋ Cap) :
    Shift (s.unbox ∘ s.car) s.u (s.S.boxPt s.x) a a ∧
    Shift (s.uncar ∘ s.S.boxMap s.x) (s.S.boxPt s.x) s.u a a := by
  have e : Ev (depth rates (s.S.offset s.x) (s.x 0) = s.ρ) := s.good.offset (s.active_in h)
  refine ⟨s.shell _ ?_, s.shell _ ?_⟩ <;> evrw [e]
  · exact s.depth_pair.2.trans (s.shell_pair h).1
  · exact (s.shell_pair h).2.trans s.depth_pair.1

/-! ### Unplotted routes -/

theorem route_warm (h : ¬ s.cold) :
    Shift ((s.v s.p).back ∘ s.lab s.p) s.y s.x s.slow s.iso ∧
    Shift (s.read s.p ∘ (s.v s.p).chart) s.x s.y s.iso s.slow := by
  obtain ⟨a, b⟩ := s.mild h
  exact ⟨(s.v_back.base.comp a.base).change s.iso_slow .refl,
    (b.base.comp s.v_forward.base).change .refl (s.slow_warm h)⟩

theorem route_active (h : s.active) :
    Shift (s.unbox ∘ (s.v s.p).back ∘ s.lab s.p) s.y (s.S.boxPt s.x) s.slow (s.S.cap s.x) ∧
    Shift (s.read s.p ∘ (s.v s.p).chart ∘ s.S.boxMap s.x)
      (s.S.boxPt s.x) s.y (s.S.cap s.x) s.slow := by
  have c := s.cap_iff h
  constructor
  · refine (((s.rebox h _).1.comp s.stripe_motion.1.base).change .refl c.2).congr ?_
    exact .all (Eventually.of_forall fun _ => congrArg s.unbox (com_uncom ..).symm)
  · refine ((s.stripe_motion.2.base.comp (s.rebox h _).2).change c.1 .refl).congr ?_
    evt []
    exact Eventually.of_forall fun _ =>
      congrArg (fun x => s.read s.p ((s.v s.p).chart x)) (com_uncom ..).symm

/-! ### Soft time price deep in the tail

The tail geometry gives the map in the opposite direction, pack.
There its spatial output is given to high accuracy by the original
plane map, with *no* dependence on the tape clock. Compose, freezing
that clock slot on a second pass; the two plane main terms cancel
exactly. Then return by the basic, isotropic motion. This way no
higher inverse-mapping estimates are needed.
-/

abbrev soft := s.active ∧ Ev (s.ρ ≤ H.val ^ (-(1000/α)))

abbrev err : ℋ ℝ := s.d ^ (0.1 * rates.α 0)

theorem soft_cold (h : s.soft) : s.cold := by
  change ¬ G.Dom (1 : ℋ ℝ) s.d
  dominance only [s.shell_pair h.1, h.2, s.ρ_pos h.1]

theorem err_bd (h : s.soft) : G.Dom s.err speed⁻¹ := by
  have k := Climate.rate.near 0
  change |rates.α 0 - α| < α ^ 3 at k
  unfold err speed
  have p : 0.05 * α ≤ 0.1 * rates.α 0 := by price only [k]
  have d : H.Bd (-(1000/α)) s.d := by dominance only [s.shell_pair h.1, h.2, s.ρ_pos h.1]
  have m : G.Dom (s.d ^ (0.1 * rates.α 0)) (s.d ^ (0.05 * α)) := by
    dominance only [p, s.d_pos, s.d_bd]
  refine m.trans ?_
  dominance only [d, s.d_pos]

abbrev first : ℋ (X 4 → Ray.Phase 3) :=
  fun y => (s.r.seed s.i s.p).label (y 0)

abbrev moved : ℋ (X 4 → Ray.Phase 3) :=
  s.reed.moving s.A (s.r.seed s.i) s.p

abbrev sheet : ℋ (X 4 → X 3) :=
  fun y => plane (s.first y) (xx y)

private theorem short : Ev (|s.y 0| ≤ 16 * s.A.c.s.r) := by
  evt [s.inside.1, s.r_pos] with h pos
  exact h.1.trans (mul_le_mul_of_nonneg_right (by norm_num) pos.le)

private theorem sheet_base :
    ∃ l, Cv (s.first s.y, xx s.y) l ∧ CAt ⊤ (uncurry plane) l := by
  have a : ordinary.Dom (s.first s.y) 1 :=
    ((s.hr.seed s.ok).base.compact _ s.short).1.fst.val
  have b : ordinary.Dom (xx s.y) 1 := by
    have k : Ev (‖xx s.y‖ ≤ R0 ^ (-0.1:ℝ)) := s.inside.1.mono fun h => h.2
    dominance only [k]
  obtain ⟨l, cv⟩ := (a.prodMk b).exists_cv
  have k : l.1.2 0 = -1 :=
    cv.mem_closed (s := {z | z.1.2 0 = -1})
      (isClosed_eq (by fun_prop) continuous_const) (.all rfl)
  refine ⟨l, cv, ?_⟩
  unfold uncurry plane
  have h := ne_of_eq_of_ne k (by norm_num : (-1:ℝ) ≠ 0)
  unfold CAt dotProduct
  fun_prop

theorem tail_shape (h : s.cold) :
    Ev (∀ᶠ y in 𝓝 s.y,
      s.pack s.p y 0 = y 3 + s.τ ∧ X.tail (s.pack s.p y) = plane (s.moved y) (xx y)) := by
  evt [(s.tail h).map] with a
  filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually a] with y g
  have e : s.reed.fwd s.A s.g s.p y = X.cons (y 3) (plane (s.moved y) (xx y)) := g.1
  rw [s.pack_fwd, e]
  exact ⟨rfl, by simp [Case.offset]⟩

/-- Compare the moving sheet with its sheet at launch. -/
private theorem sheet_error (h : s.soft) :
    G.Sym ⊤ (fun y => X.tail (s.pack s.p y) - s.sheet y) s.y s.iso speed⁻¹ := by
  have t := s.tail (s.soft_cold h)
  have d : G.Sym ⊤ (fun y => s.moved y - s.first y) s.y s.iso speed⁻¹ :=
    t.correction.high.onFiber.mono (s.err_bd h)
  have f : G.Drift ⊤ s.first s.y s.iso 1 :=
    ((s.hr.seed s.ok).base.high _ s.short).fst.fst.drift.comp (x := s.y)
      (f := fun y => y 0) (Gauge.Fits.id.coord (0 : Fin 4))
  have g : G.Drift ⊤ xx s.y s.iso 1 :=
    .pi fun i => Gauge.Drift.coord_self (tx i) (by simpa only [one_mul] using! s.modest.lo)
  have k : G.Sym ⊤ (fun y => (s.moved y, xx y) - (s.first y, xx y)) s.y s.iso speed⁻¹ :=
    d.prodMk ((Gauge.Sym.zero).congr (.all (Eventually.of_forall fun _ => sub_self _)))
  obtain ⟨l, cv, reg⟩ := s.sheet_base
  refine (compare_small k (by unfold speed; dominance only) (f.prodMk g) cv reg).congr ?_
  evt [s.tail_shape (s.soft_cold h)] with a
  exact a.mono fun _ h => congrArg (· - _) h.2

private abbrev fixClock : ℋ (X 4 → X 4) :=
  fun y i => if i = 3 then s.t else y i

omit [Coast] [Ladder] in
private theorem fixClock_iso : Shift s.fixClock s.y s.y s.iso s.iso := by
  refine ⟨.all (funext fun i => by by_cases e : i = 3 <;> simp [fixClock, e, t]),
    .pi fun i => ?_⟩
  unfold fixClock
  split
  · exact .const _
  · exact Gauge.Fits.id.coord i

omit [Coast] [Ladder] in
private theorem sheet_fix [Cur] (y) : s.sheet (s.fixClock y) = s.sheet y := by
  have e : xx (s.fixClock y) = xx y := by ext i; fin_cases i <;> rfl
  rw [sheet, sheet, e]
  rfl

private theorem twist (h : s.soft) :
    Shift (fun z => s.pack s.p (s.fixClock (s.unpack s.p z))) s.u s.u s.run fast := by
  have f := s.basic.2.base.change s.iso_run .refl
  have g := s.fixClock_iso.comp f
  refine ⟨(s.basic.1.base.comp g).here, .of_inv fun i => Fin.cases ?_ (fun j => ?_) i⟩
  · refine (Gauge.Drift.const (s.t + s.τ)).congr ?_
    evt [g.germ (s.tail_shape (s.soft_cold h))] with e
    exact e.mono fun _ h => h.1
  · have c : G.Drift ⊤ (fun z => z j.succ) s.u s.run speed⁻¹ :=
      Gauge.Drift.coord_self j.succ (by simp only [run, X.cons_succ]; dominance only [speed_lo])
    have d := (s.sheet_error h).drift
    refine ((((g.drift d).sub (f.drift d)).apply j).add c).congr ?_
    evt [s.pack_unpack] with e
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually e] with z a
    change s.pack s.p (s.unpack s.p z) = z at a
    rw [sheet_fix, a, sub_sub_sub_cancel_right]
    exact (sub_add_cancel _ _).symm

/-- Soft clock motion: unpack fast in space, slow in time.
`twist` first returns to the tape with clock artificially stopped;
this suffices since tape clock fee itself is slow. -/
theorem soften (h : s.soft) : Shift (s.unpack s.p) s.u s.y s.run s.dash := by
  have f := s.basic.2.base.change s.iso_run .refl
  have g : Shift (fun z => s.fixClock (s.unpack s.p z)) s.u s.y s.run s.dash := by
    refine ((s.unpack_fast.base.comp (s.twist h)).change .refl s.dash_fast).congr ?_
    have a : Ev (∀ᶠ y in 𝓝 s.y, y = s.unpack s.p (s.pack s.p y)) := by
      evt [s.unpack_pack] with e
      exact ((continuousAt_const.prodMk continuousAt_id).eventually e).mono fun _ => Eq.symm
    exact (s.fixClock_iso.comp f).germ a
  refine ⟨f.here, .pi fun i => ?_⟩
  by_cases e : i = 3
  · subst i; exact f.fits.coord 3
  · exact (g.fits.coord i).congr (.all (Eventually.of_forall fun _ => (ite_eq_right e).symm))

end Site

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Reeling
