module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward.WaveWBaseWardKTransfer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.WBaseDetuneTripleAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward.WaveWBaseWardKDoseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward.WaveWBaseWardKDriveAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIQuartic
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyKmanBridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationRender

/-!
# Gauge alignment, cubic obstruction and drive response

## Aligning detuned families

Start with the canonical pair of metric coefficients. Match to the target
one order at a time using gauge primitives, preserving phase and cost.
The compact gauges for the first and second orders combine directly into
a single polynomial change of coordinates. This sets up a comparison
through third order and the calculation of the cubic obstruction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open ZoomCalc Filter
open Ext FG WAction
open Collar (V4 M4 z put tail)
open scoped Matrix
open Slide Pack Wave Wave.Lab Ultra

lemma Fabric.diffVac [Zoom] [Cal.ZoomTheory] {u v : Disk K K}
    (f : Fabric u) (g : Fabric v)
    (e : ∀ x ∈ kTube, WAction.dN kZ kBg u x = WAction.dN kZ kBg v x) :
    Adjust.Vac (u-v) := by
  intro x hx
  exact ((dN_slot kZ kBg x).sub (f.nice hx) (g.nice hx)).trans (sub_eq_zero.mpr (e x hx))

namespace Align

variable [Request] [Design] [Block] [Loom]

abbrev Change := Phase → VF

structure ThinWing (p : ℝ) (δ : K) (X : Change) : Prop extends Wing p X where
  color (θ) : VColor δ (X θ)
  phase : Phase.Per X

structure Mosaic (p : ℝ) (δ : K) (h : LabTen) : Prop where
  tile (θ) : Tile p δ (h θ)
  bill : Bill p (-p) (Function.uncurry h) (Belt Phase)
  phase (x) (hx : x ∈ kTube) : Phase.Per (fun θ => h θ x)

variable {p q : ℝ} {δ : K} {X Y : Change} {h j h' j' : LabTen}

lemma ThinWing.mono (w : ThinWing p δ X) (e : p ≤ q) : ThinWing q δ X :=
  ⟨⟨(w.bill.weaken e).mono (neg_le_neg e),
    fun t => ((w.slice t).mono e).compact⟩, w.color, w.phase⟩

lemma ThinWing.warp (w : ThinWing p δ X) : Warp p X where
  regular := w.bill.reg
  price θ x := w.bill.price (θ, x) trivial
  per :=
    ⟨fun x _ _ _ h => congrFun (w.phase _ _ h) x,
      fun θ t y _ => (w.color θ).period t y⟩
  compact := w.compact
  invert θ := (w.color θ).invert

lemma Mosaic.pos (m : Mosaic p δ h) : 0 < p := (m.tile 0).pos

lemma Mosaic.mono (m : Mosaic p δ h) (e : p ≤ q) : Mosaic q δ h :=
  ⟨fun θ => (m.tile θ).mono e, (m.bill.weaken e).mono (neg_le_neg e), m.phase⟩

lemma mosaic_of_lead [KmanTheory] (a : LeadingField p h) (hp : 0 < p)
    (c : ∀ θ, Color δ (h θ)) : Mosaic (3*p) δ h := by
  have b := (Bill.of_belt a.regular hp.le
    (fun _ e => a.price _ _ e.2)).weaken (show p ≤ 3*p by linarith)
  exact ⟨fun θ => ⟨by linarith, c θ, b.slice (fun _ e => ⟨trivial, e⟩),
    (a.normal θ).symm, (a.normal θ).quiet,
    fun x hx hz => a.radial _ _ hx
      (hz.trans (mon_strictAnti.antitone (by linarith)))⟩, b, a.phase⟩

structure SetPair (p : ℝ) (h j : LabTen) : Prop where
  fst : Mosaic p (-1) h
  snd : Mosaic p 1 j
  lin (θ) : Adjust.Vac (h θ)
  quad (θ) : vacuumPair (h θ) (j θ)

lemma SetPair.mono (a : SetPair p h j) (e : p ≤ q) : SetPair q h j :=
  ⟨a.fst.mono e, a.snd.mono e, a.lin, a.quad⟩

structure Hitch (p : ℝ) (X Y : Change) (h j h' j' : LabTen) : Prop where
  left : SetPair p h j
  right : SetPair p h' j'
  odd : ThinWing p (-1) X
  even : ThinWing p 1 Y
  one (θ) : Represents (X θ) (h' θ - h θ)
  two (θ) : Set.EqOn (to2 (X θ) (Y θ) (h θ) (j θ)) (j' θ) kTube

variable [Cal.ZoomTheory]

lemma Mosaic.sub (m : Mosaic p δ h) (n : Mosaic p δ j) : Mosaic p δ (h-j) :=
  ⟨fun θ => (m.tile θ).sub (n.tile θ), m.bill.sub n.bill,
    fun _ hx _ _ b => congrArg₂ (· - ·) (m.phase _ hx _ _ b) (n.phase _ hx _ _ b)⟩

section Solve
variable [Collar.Theory] [Hyp.ZoomAPI] [FG.Theory] [ArcTheory] [KmanTheory] [Hyp.API]
  [WCart.FluxTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]

lemma Mosaic.solve (m : Mosaic p δ h) (sq : δ^2 = 1)
    (k : ∀ θ, Primitive.Key p (h θ)) :
    ∃ X, ThinWing (4*p) δ X ∧ ∀ θ, Represents (X θ) (h θ) :=
  ⟨_, ⟨Primitive.paint_wing m.pos.le m.bill k sq,
    fun θ => (k θ).paint_color sq (m.tile θ).color,
    fun _ _ b => (k _).paint_congr (k _) (fun _ hx => m.phase _ hx _ _ b)⟩,
    fun θ => (k θ).paint_represents sq (m.tile θ).color⟩

variable [WAction.Theory] [CurlbackTheory] [TT.KTheory]

lemma hitch (a : SetPair p h j) (b : SetPair p h' j')
    (ph : Phase.Per h) (pj : Phase.Per j)
    (c : ∀ θ, cornerK (h' θ) = cornerK (h θ)) (le : 64*p ≤ q) :
    ∃ X Y, Hitch q X Y h j h' j' := by
  have hp := a.fst.pos
  obtain ⟨X, w, r⟩ := (b.fst.sub a.fst).solve (by norm_num) (fun θ => by
    have f := (b.fst.tile θ).fabric
    have g := (a.fst.tile θ).fabric
    apply ((b.fst.tile θ).sub (a.fst.tile θ)).key_of_corner
      (f.diffVac g fun x hx => (b.lin θ x hx).trans (a.lin θ x hx).symm)
    funext x; rw [f.corner_sub g, c, sub_self]; rfl)
  let l := a.mono (show p ≤ 4*p by linarith)
  let J θ := to2 (X θ) 0 (h θ) (j θ)
  have m : Mosaic (4*(4*p)) 1 J := by
    refine ⟨fun θ => (l.fst.tile θ).second (l.snd.tile θ) (w.slice θ) .zero
      (w.color θ) .zero, ?_, ?_⟩
    · rw [← neg_mul]
      exact (bill_to2 w.toWing .zero l.fst.pos.le l.fst.bill l.snd.bill).weaken (by linarith)
    · intro x _ θ k hk
      dsimp [J]
      rw [ph _ _ hk, pj _ _ hk, w.phase _ _ hk]
  have v θ : vacuumPair (h' θ) (J θ) :=
    (l.fst.tile θ).shift_pair (l.snd.tile θ) (w.slice θ) (w.color θ)
      (a.lin θ) (a.quad θ) (b.fst.tile θ).fabric (r θ)

  have d := (b.snd.mono (by linarith)).sub m
  obtain ⟨Y, u, s⟩ := d.solve (by norm_num) (fun θ =>
    (d.tile θ).key_of_even ((b.snd.tile θ).fabric.diffVac (m.tile θ).fabric
      fun x hx => add_right_cancel ((b.quad θ x hx).trans (v θ x hx).symm)))
  have w := w.mono (show _ ≤ q by linarith)
  have u := u.mono (show _ ≤ q by linarith)
  refine ⟨X, Y, a.mono (by linarith), b.mono (by linarith), w, u, r, ?_⟩
  intro θ x hx
  rw [to2_update (w.slice θ) (u.slice θ) ((a.fst.tile θ).nice hx), s θ x hx]
  exact add_sub_cancel _ _

end Solve

variable [OptNorm] {x : Phase → WallOsc} {σ : Speed} {g : K → LabTen}
  {u : LabTen} {Λ : WallTen}

omit [Cal.ZoomTheory] in
lemma familyArc (a : FreeArc p σ x g) : Canon.Family p x where
  ok θ := ⟨a.pos.le, a.wave_pos θ, a.wave_band θ, a.wave_price θ⟩
  lifts := a.wave_lifts
  hol θ := by
    rw [kBall_eq_disc]
    intro f hf s z
    exact a.wave_hol _ z hf s

omit [Cal.ZoomTheory] in
lemma right [KmanTheory] (t : FreeTriple p σ x h j u Λ) (hp : 0 < p) :
    SetPair (3*p) h j :=
  ⟨mosaic_of_lead t.first hp (fun θ => .of_odd
    (t.first.normal θ) (t.odd θ) (t.first.inv θ)),
   mosaic_of_lead t.second hp (fun θ => .of_even
    (t.second.normal θ) (t.even θ) (t.second.inv θ)),
   fun θ => (t.vacuum θ).one, fun θ => (t.vacuum θ).two⟩

lemma seedArc [KmanTheory] (a : FreeArc p σ x g)
    (t : FreeTriple p σ x h j u Λ) (θ) : Canon.Seed p (x θ) :=
  ⟨(familyArc a).ok θ, a.pos, fun r w => by
    have m := (right t a.pos).fst.tile θ
    rw [← t.corner]
    exact m.fabric.corner_flip m.fabric .mirror rfl _ _
      (Gate.mirror_tx _) (m.color .mirror) w⟩

omit [Request] [Design] [Block] [Loom] [Cal.ZoomTheory] [OptNorm] in
lemma cost_ok (hp : 0 < p) :
    3*p ≤ Canon.cost p ∧ 64 * Canon.cost p ≤ 10^60*p := by
  unfold Canon.cost Canon.gap
  constructor <;> linarith

variable [KmanTheory] [ArcTheory] [TransferTheory] [TT.KTheory] [TT.Theory]
  [SecNorm] [SecMetric] [MetricTheory] [BridgeTheory] [FockTheory] [SchAPI] [FourierTheory]

lemma left (a : FreeArc p σ x g)
    (t : FreeTriple p σ x h j u Λ) :
    SetPair (Canon.cost p) (Canon.h ∘ x) (Canon.j2 ∘ x) := by
  let f := familyArc a
  have tiles θ := (seedArc a t θ).tiles
  choose v s c using fun θ => Canon.cube (f.ok θ) (Canon.rep_sample (a.wave_pos θ))
  have ph (F : WallOsc → Disk K K) y (_ : y ∈ kTube) :
      Phase.Per (fun θ => F (x θ) y) :=
    fun θ l b => congrArg (fun z => F z y) (a.per θ l b)
  exact ⟨⟨fun θ => (tiles θ).1,
    f.joint_h.restrict (Set.subset_univ _), ph Canon.h⟩,
    ⟨fun θ => (tiles θ).2,
    (((Bill.const Canon.price_half).smul f.joint_j).zL.restrict (Set.subset_univ _)), ph Canon.j2⟩,
    fun θ y hy => ((c θ).eqs y hy).lin,
    fun θ y hy => ((c θ).eqs y hy).quad⟩

variable [Collar.Theory] [Hyp.ZoomAPI] [FG.Theory] [Hyp.API]
  [WCart.FluxTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
  [CurlbackTheory] [WAction.Theory]

lemma hitchArc (a : FreeArc p σ x g) (t : FreeTriple p σ x h j u Λ) :
    ∃ X Y, Hitch (10^60*p) X Y (Canon.h ∘ x) (Canon.j2 ∘ x) h j :=
  hitch (left a t) ((right t a.pos).mono (cost_ok a.pos).1)
    (fun θ l b => congrArg Canon.h (a.per θ l b)) (fun θ l b => congrArg Canon.j2 (a.per θ l b))
    (fun θ => (t.corner θ).trans (Canon.corner_h ((familyArc a).ok θ)).symm)
    (cost_ok a.pos).2

theorem makeAlignTheory [FreeArcTheory] : AlignTheory where
  align {p σ x g} a := by
    obtain ⟨u, t⟩ := FreeArcTheory.triple a
    obtain ⟨X, Y, h⟩ := hitchArc a t
    refine ⟨X, Y, h.odd.warp, h.even.warp, fun θ => ⟨_, _,
      Canon.medPair ((familyArc a).ok θ) (by linarith [a.pos, cost_ok a.pos]), ?_⟩⟩
    intro y hy
    have al := aligned (h.odd.slice θ) (h.even.slice θ)
      ((h.left.fst.tile θ).nice hy) ((h.left.snd.tile θ).nice hy)
    rw [Tile.shift_one (h.odd.slice θ) (h.even.slice θ) (h.one θ) hy,
      h.two θ hy] at al
    simpa only [Function.comp_apply, Canon.j2, smul_smul, one_div,
      mul_inv_cancel₀ (two_ne_zero' K), one_smul] using al

end Align

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ward.Align.makeAlignTheory

/-! ### Paying the cubic fee -/

namespace Dose

open Align

section
variable [Zoom]

lemma combo [TT.KTheory] (a b : K) {x y} (i : Pos x) (j : Pos y) :
    Pos (a • x + b • y) ∧ ∀ t, Grav.kWallReal (a • x + b • y) t =
      a • Grav.kWallReal x t + b • Grav.kWallReal y t := by
  have mv (a : K) {u} (h : Pos u) : SoftZ (a • u) := h.1.const_smul a
  refine ⟨⟨(mv a i).add (mv b j), (i.2.smul _).add (j.2.smul _)⟩, fun t => ?_⟩
  have m (a : K) {u} (h : Pos u) : Grav.kWall (a • u) = a • Grav.kWall u := by
    simpa only [algebraMap_smul] using TT.KTheory.wall_smul (algebraMap K KC a) h.1
  unfold Grav.kWallReal
  rw [TT.KTheory.wall_add (mv a i) (mv b j), m a i, m b j]
  ext
  simp
  ring

variable [OptNorm]

lemma secular_pair [BridgeTheory] [FockTheory] [SecNorm] [SecMetric] [MetricTheory]
    [QuarticTheory] {x s y : WallOsc} {a : Hy GravOsc}
    (r : Canon.Rep x a) (o : Pos s) (f : Canon.Rep s (rl4 a)) (hy : Pos y) :
    kip2 y s = 24 * KC.I * KC.ofK (K.real qOpt) * B x x y x := by
  have j := Canon.rep_sample hy
  exact (j.toRapLift.reads_kip2 f.toRapLift hy.1 o.1).eq
    ((((Reads.ofNat 24).mul .I).mul (Reads.real _).ofK).mul
      (reads_B r.toRapLift r.toRapLift j.toRapLift r.toRapLift))
    ((r.state.and j.state).mono fun h => by
      have q : (qOpt : ℂ) ≠ 0 := by exact_mod_cast OptNorm.pos.ne'
      rw [rl4, MetricTheory.diagonal h.1 h.2]
      field_simp; ring)

omit [OptNorm] in
lemma balance (d q : K) (hq : q ≠ 0) (w z b : KC)
    (e : (4*q) • z + (-(1/6) : K) • (24 * KC.I * KC.ofK q * b) =
      2 * KC.I * KC.ofK d * w) :
    KC.ofK (-d / (2*q)) * w = b + KC.I * z := by
  let F := algebraMap K KC
  have q' : F q ≠ 0 := (map_ne_zero F).mpr hq
  rw [KC.ofK, map_div₀, map_neg, map_mul, map_ofNat, div_mul_eq_mul_div]
  apply (div_eq_iff (mul_ne_zero two_ne_zero q')).mpr
  simp only [Algebra.smul_def, KC.ofK, map_mul, map_neg, map_div₀, map_one, map_ofNat] at e
  linear_combination -KC.I/2 * e +
    (-(2 : KC) * F q * b - F d * w) * KC.I_sq

end

theorem makeDoseTheory [Request] [Design] [Block] [Loom] [OptNorm] [Cal.ZoomTheory]
    [KmanTheory] [ArcTheory] [TransferTheory] [TT.KTheory] [TT.Theory]
    [SecNorm] [SecMetric] [MetricTheory] [BridgeTheory] [FockTheory] [SchAPI] [FourierTheory]
    [Collar.Theory] [Hyp.ZoomAPI] [FG.Theory] [Hyp.API]
    [WCart.FluxTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
    [CurlbackTheory] [WAction.Theory]
    [FreeArcTheory] [QuarticTheory] [KDriveTheory] : DoseTheory where
  drive_two := FreeArcTheory.drive_two
  fee {p σ x g} a {θ y z} hy hz hw := by
    let q := K.real qOpt
    obtain ⟨u, t⟩ := FreeArcTheory.triple a
    have fu : Fabric (u θ) := ⟨t.smooth θ, t.symm θ⟩
    obtain ⟨X, Y, h⟩ := hitchArc a t
    have l := h.left.fst.tile θ
    have m := h.left.snd.tile θ
    have c := h.odd.slice θ
    have d := h.even.slice θ
    have i := (familyArc a).ok θ
    have r := Canon.rep_sample i.pos
    obtain ⟨v, s, b⟩ := Canon.cube i r

    -- Adjusted canonical solution through cubic.
    let V := to3 (X θ) (Y θ) (Canon.h (x θ)) (Canon.j2 (x θ)) v
    have fv : Fabric V := l.frame3 m b.fabric c d
    have eqs := l.shift_eqs m b.fabric c d (h.odd.color θ) (h.even.color θ) b.eqs
      (h.right.fst.tile θ).fabric (h.one θ) (h.right.snd.tile θ).fabric (h.two θ)
    have germ (r) (w : KS2) : V =ᶠ[Cal.hood (put r w.1)] v := wall_to3 c d r w

    -- Difference solves a linear boundary drive problem.
    have driven : KDriven (u θ - V) (driveCoef 3 σ g θ) := by
      refine ⟨(fu.sub fv).smooth, (fu.sub fv).symm, ⟨_, mon_pos (10^60*p+1), ?_⟩,
        fu.diffVac fv ?_, ?_⟩
      · intro x hx hb
        have lt : kZ x < mon (10^60*p) :=
          hb.trans_lt (mon_strictAnti (by linarith))
        have same : V x = v x := (to_collar c d lt _ _ _).2.2
        rw [RadialVar, Pi.sub_apply, same, Matrix.sub_mulVec,
            b.radial x hx (hb.trans (mon_strictAnti.antitone (by linarith [a.pos]))),
            t.radial _ x hx (hb.trans (mon_strictAnti.antitone (by linarith [a.pos]))), sub_zero]
      · intro x hx
        exact add_right_cancel (add_right_cancel
          (((t.vacuum θ).three x hx).trans ((eqs x hx).cube trivial).symm))
      · intro ⟨r, w⟩
        have wl : FG.wall V r w.1 = 0 := by
          rw [← coef_zero, coef_germ (fv.nice (put_tube r w)) (germ r w), coef_zero]
          exact b.wall (r, w)
        rw [FG.wall, gamma, pack_sub]
        exact (show FG.wall (u θ) r w.1 - FG.wall V r w.1 = _ by rw [wl, sub_zero, t.wall])
    have vc r w : cornerK V (r, w) = cornerK v (r, w) :=
      congrArg (atf w.1) (coef_germ (fv.nice (put_tube r w)) (germ r w) 3)

    obtain ⟨pos, wall⟩ := combo (4*q) (-(1/6)) hz b.pos
    have e := KDriveTheory.formula (u θ - V)
      (t.signal.smooth.right (a := θ) (fun _ _ => trivial))
      (fun x => let l := t.signal.atf θ x; ⟨⟨l.1, l.2.2⟩, l.2.1⟩) (t.signal.time θ) driven pos (fun r w => by
        rw [fu.corner_sub fv, fu.corner_sub fv, vc, vc,
            sub_sub_sub_comm, t.increment, b.increment, wall, neg_smul]
        rw [show Grav.kWallReal z = turnWall _ _ θ from hw, sub_eq_add_neg]) y hy
    rw [kip2_add_right, kip2_real_right, kip2_real_right,
      secular_pair r b.pos b.rep hy] at e
    exact balance _ q ((map_ne_zero _).mpr OptNorm.pos.ne') _ _ _ e

end Dose

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ward.Dose.makeDoseTheory

end

/-!
## Linear drive response

The boundary normalization identity tested against any incoming
oscillator is inherited from the real-world drive calculation:

* Lift the prescribed wall data to a real drive, preserving periodicity
  and angular trace-freeness. Its derivative bounds have tame slope
  (use a space-time peak of the norm in a period).
* Transfer the real solution back. It has periodic plus secular form,
  with boundary-work formula for the secular slope.
* Any other solution differs by a free one, hence has the same increment
  of the angular trace-free corner, by curl-back.
* Identify the slope from that increment by wall injectivity.
-/

section
open ZoomCalc Filter
open Ext FG WAction
open Collar (V4 M4 z put tail)
open scoped Matrix
open Ultra Pack Transfer Canon MeasureTheory
open scoped Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Elementwise

namespace Drive
open SmoothBranching.Extensions
open scoped Extensions.Matrix

open Collar (M3)

sb_fix_matrix

def clamp (w : V 3) : Mat 3 3 →L[ℝ] Mat 3 3 :=
  LinearMap.toContinuousLinearMap
    ⟨⟨atf w, atf_add w⟩, fun r a => atf_smul w r a⟩

lemma cd_clamp : ContDiff ℝ ∞ clamp := by
  refine contDiff_clm_apply_iff.mpr fun A => ?_
  let p (w : V 3) := Collar.proj w
  let b w := p w * ((2 : ℝ)⁻¹ • (A + Aᵀ)) * p w
  have u : ContDiff ℝ ∞ p :=
    contDiff_const.sub (SmoothBranching.contDiff_matrix.mpr fun i j =>
      (contDiff_apply ℝ _ i).mul (contDiff_apply ℝ _ j))
  have v : ContDiff ℝ ∞ b := (u.matrix_mul contDiff_const).matrix_mul u
  have t : ContDiff ℝ ∞ (fun w => (b w).trace) :=
    .sum fun i _ => SmoothBranching.contDiff_matrix.mp v i i
  exact v.sub ((t.div_const 2).smul u)

lemma cm_clamp : Cm cyl ∞ (fun x => clamp x.2.1) :=
  (sph.cm_incl.comp (cd_snd (sph.reg _ _))).postcomp cd_clamp

private lemma le_top' (k : ℕ) : (k : ℕ∞ω) ≤ ∞ := by
  rw [← WithTop.coe_natCast, WithTop.coe_le_coe]
  exact le_top

def rectify (f : RWall) : RWall := fun x => clamp x.2.1 (f x)

lemma realDrive {f : RWall} (h : Cm cyl ∞ f) (p : RSec.wallShift (2*Real.pi) f = f) :
    RealDrive (rectify f) where
  smooth := cm_clamp.clm_apply h
  per := funext fun x => congrArg (clamp x.2.1) (congrFun p x)
  symm x := (isATF_atf x.2.2 (f x)).1.1
  angular x := (isATF_atf x.2.2 (f x)).2
  tf x := (isATF_atf x.2.2 (f x)).1.2

lemma tame_rectify [Zoom] {f : Hy RWall} (h : TameB f Set.univ) :
    TameB (rectify f) Set.univ := by
  intro x hx y r k
  obtain ⟨e, m⟩ := h hx r k
  have a := cm_clamp.of_le (le_top' k)
  obtain ⟨c, _, b⟩ := BCyl.isCylFrame.frNorm_bound_stationary isCompact_univ
    (fun _ _ => a _) (fun _ _ => rfl)
  refine ⟨e.mono fun h => (a y).clm_apply h, ((Moderate.const (2^k*c)).mul m).of_bound
    (.of_le (.of_forall frNorm_nonneg) (e.mono fun h => ?_))⟩
  exact (BCyl.isCylFrame.frame.frNorm_clm_apply (a y) h).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (b _ trivial) (by positivity)) frNorm_nonneg)

lemma peak {f : RWall} (h : RealDrive f) (k : ℕ) :
    ∃ x : cyl, x.1 ∈ Set.Icc 0 (2*Real.pi) ∧ ∀ y, bNorm k f y ≤ bNorm k f x := by
  have a := (h.smooth.of_le (le_top' k)).continuous_frNorm BCyl.isCylFrame.frame
  obtain ⟨x, inBox, max⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMaxOn
    ((Set.nonempty_Icc.mpr Real.two_pi_pos.le).prod Set.univ_nonempty) a.continuousOn
  refine ⟨x, inBox.1, ?_⟩
  rintro ⟨t, v⟩
  have P : Function.Periodic (fun t => bNorm k f (t, v)) (2*Real.pi) := by
    intro t
    exact (BCyl.isCylFrame.frNorm_shift (2*Real.pi) k f (t, v)).symm.trans
      (congrArg (fun u => bNorm k u (t, v)) h.per)
  obtain ⟨m, hm⟩ := (existsUnique_add_zsmul_mem_Ico Real.two_pi_pos t 0).exists
  rw [zero_add] at hm
  exact (P.zsmul m t).symm.trans_le (max ⟨⟨hm.1, hm.2.le⟩, trivial⟩)

variable [Zoom] {f : Hy RWall}

lemma read_peak (h : Ev (RealDrive f)) (k : ℕ) :
    ∃ x : KCyl, ∃ y : Hy cyl, Reads x y ∧ Ev (∀ z, bNorm k f z ≤ bNorm k f y) := by
  obtain ⟨y, m⟩ := ev_exists.mp (h.mono fun h => peak h k)
  have a : Moderate y.1 := (Moderate.const _).of_bound
    (.of_le (m.mono fun h => h.1.1) (m.mono fun h => h.1.2))
  obtain ⟨_, r⟩ := a.exists_value
  exact ⟨_, y, r.pair (KSph.reads_of y.2), m.mono And.right⟩

variable {Λ : KCyl → M3 K}

lemma price (h : Ev (RealDrive f)) (m : ModelsOn Λ f Set.univ)
    (t : TameB f Set.univ) : ∃ q, Price q Λ := by
  obtain ⟨x, y, r, b⟩ := read_peak h 0
  obtain ⟨c, a⟩ := (t trivial r 0).2.exists_value
  obtain ⟨q, d⟩ := exists_price c
  refine ⟨q, fun z => (m trivial (.rep z)).price_norm_iff.mpr
    (Tick.of_le (a.price_iff.mp d) (norm_nonneg _)
      (b.mono fun hy => (norm_le_frNorm ..).trans (hy _)))⟩

variable [KBridgeTheory]

lemma sharp {p} (hp : 0 ≤ p) (g : RegularZ p Λ Set.univ)
    (h : Ev (RealDrive f)) (m : ModelsOn Λ f Set.univ)
    (t : TameB f Set.univ) :
    ∃ q, ∀ k : ℕ, Tick (q-k*p) (bSup k f Set.univ) := by
  obtain ⟨q, P⟩ := price h m t
  refine ⟨q, fun k => ?_⟩
  obtain ⟨x, y, r, b⟩ := read_peak h k
  have rate := (t.mono (Set.subset_univ _)).rate (m.mono (Set.subset_univ _)) hp
    (g.hol x trivial) (fun z _ => P z)
  exact Tick.of_le (rate mem_kBall r k).2 frSup_nonneg
    (b.mono fun b => frSup_le frNorm_nonneg (fun z _ => b z))

lemma lift (g : SmoothZ Λ Set.univ) (atf : ∀ x, IsATF x.2.1 (Λ x))
    (per : ∀ t v j, IntK j → Λ (t+2*K.pi*j, v) = Λ (t, v)) :
    ∃ f : Hy RWall, Ev (RealDrive f) ∧ ModelsOn Λ f Set.univ ∧
      ∃ p q, ∀ k : ℕ, Tick (q-k*p) (bSup k f Set.univ) := by
  obtain ⟨p, g⟩ := g
  obtain ⟨F, m, t, c⟩ := bBridge.exists_model g
  have u : (Set.univ : Set KCyl) ⊆ kThick p Set.univ := subset_kThick
  have cl : ClosedPeriodTime (Set.univ : Set KCyl) := fun _ _ _ _ _ => trivial
  let f : Hy RWall := rectify (periodizeTime F)
  have h : Ev (RealDrive f) := .of_forall (realDrive (c.periodizeTime (sph.reg _ _))
    (funext fun x => periodizeTime_period F x.1 x.2))
  have d := (m.mono u).periodizeTime cl (fun t v _ => per t v)
  have a : ModelsOn Λ f Set.univ := fun x hx y r => by
    rw [← (atf x).atf_eq]
    exact reads_atf (show Reads x.2.1 y.2.1 from r.snd) (d hx r)
  exact ⟨f, h, a, _, sharp (le_max_right p _) (g.weaken (le_max_left ..)) h a
    (tame_rectify (TameB.periodizeTime (t.mono u) cl))⟩

section
variable [SecNorm] [SecMetric] [MetricTheory] [TransferTheory] [BridgeTheory] [FockTheory]

omit [KBridgeTheory] in
lemma response {p q} (h : Ev (RealDrive f))
    (b : ∀ k : ℕ, Tick (q-k*p) (bSup k f Set.univ)) :
    ∃ U K' : Hy RDisk, ∃ Z : Hy GravOsc, Ev (Response f U K' Z) ∧
      Cast (glaze U) U ∧ Cast (glaze K') K' ∧ ∃ z, Pos z ∧ Canon.Rep z Z := by
  obtain ⟨C, _, m⟩ := MetricTheory.real_drive
  obtain ⟨U, s⟩ := ev_exists.mp (h.mono m)
  obtain ⟨G, s⟩ := ev_exists.mp s
  obtain ⟨Z, s⟩ := ev_exists.mp s
  have d := s.mono And.left
  have b' (k : ℕ) (x : Hy (V 4)) :
      Tick ((q-10^30*p)-k*(10^30*p)) (jnorm k U x + jnorm k G x + spn k Z) := by
    rw [show (q-10^30*p)-k*(10^30*p) = q-loss k*p by rw [loss_spec]; ring]
    exact ((b _).mul_left (C k)).of_le
      (add_nonneg (add_nonneg (jnorm_nonneg ..) (jnorm_nonneg ..)) (spn_nonneg ..))
      (s.mono fun s => s.2 k x)
  let p' := 10^30*p
  refine ⟨U, G, Z, d,
    cast_glaze (rateDisk (p := p') (q := q-p') (d.mono fun d => d.good_u.smooth) ?_),
    cast_glaze (rateDisk (p := p') (q := q-p') (d.mono fun d => d.good_k.smooth) ?_),
    exists_pos (p := p') (q := q-p') (d.mono Response.state) ?_⟩
  · exact fun k x => (b' k x).of_le (jnorm_nonneg ..)
      (.of_forall (le_add_of_le_of_nonneg (le_add_of_nonneg_right (jnorm_nonneg ..)) (spn_nonneg ..)))
  · exact fun k x => (b' k x).of_le (jnorm_nonneg ..)
      (.of_forall (le_add_of_le_of_nonneg (le_add_of_nonneg_left (jnorm_nonneg ..)) (spn_nonneg ..)))
  · exact fun k => (b' k 0).of_le (spn_nonneg ..)
      (.of_forall (le_add_of_nonneg_left (add_nonneg (jnorm_nonneg ..) (jnorm_nonneg ..))))

end

lemma reads_ip [RenderIntegrationTheory] [TT.Theory] [TT.KTheory]
    {y : WallOsc} {Y : Hy GravOsc}
    (h : Ev (RealDrive f)) (m : ModelsOn Λ f Set.univ)
    (r : RapLift y Y) :
    Reads (wwip (Grav.kWall y) (fun x => (Λ x).map KC.ofK)) (wallIP (Grav.wall Y) f) := by
  let i : Hy (cyl → ℂ) :=
    fun x => ((Grav.wall Y x)ᴴ * (f x).map Complex.ofReal).trace
  have c : Ev (Continuous i) := (h.and r.rapid).mono fun ⟨w, p⟩ => by
    have a : Continuous (Grav.wall Y) :=
      (TT.Theory.cm_trace (TT.Theory.free_graviton p)).continuous
    exact (a.matrix_conjTranspose.matrix_mul
      (w.smooth.continuous.matrix_map Complex.continuous_ofReal)).matrix_trace
  have d : Ev (Continuous (fun t => ∫ v, i (t, v) ∂area2)) :=
    c.mono fun h => by
      simpa only [setIntegral_univ] using
        (continuous_parametric_integral_of_continuous (μ := area2)
          (f := fun t v => i (t, v)) h isCompact_univ)
  refine reads_boxZ_k .zero ((Reads.ofNat 2).mul (.real _)) ?_ (d.mono fun h => h.intervalIntegrable ..)
  intro t _ x hx
  apply reads_kArea _ (c.mono fun h =>
    (h.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  intro v _ w hw
  have a := TT.KTheory.models_wall r trivial (hx.pair hw)
  have b := m trivial (hx.pair hw)
  beta_reduce
  rw [kip_matrix, Finset.sum_comm]
  simp only [i, Function.comp_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  exact .sum fun j _ => .sum fun i _ => by
    rw [kip_kc]
    exact (a.entry i j).conj.mul (b.entry i j).ofK

section

omit [KBridgeTheory]
variable {u v : Disk K K}

lemma fabric (a : KDriven u Λ) : Fabric u :=
  ⟨a.smooth, a.symm⟩

variable [Cal.ZoomTheory] [Collar.Theory]

lemma radial (a : KDriven u Λ) (t) (w : KS2) : RadialVar3 u t w.1 := by
  apply radialVar3_side w.2 ((fabric a).nice (put_tube t w))
  obtain ⟨ε, g, h⟩ := a.radial
  obtain ⟨p, l⟩ := exists_mon_lt g
  exact ((Slide.z_collar (x := put t w.1) ((z_put_zero t w).trans_lt (mon_pos p)) |>.filter_mono
    inf_le_left).and tube_side).mono fun _ b => h _ b.2 (b.1.trans l).le

lemma diff [CurlbackTheory] (a : KDriven u Λ) (b : KDriven v Λ) : Receives (u-v) := by
  have f := fabric a
  have g := fabric b
  refine CurlbackTheory.free_real (f.sub g).smooth (f.sub g).symm ?_ ?_ ?_
  · intro x hx
    rw [dN, (dT_slot ..).sub (f.nice hx) (g.nice hx)]
    exact sub_eq_zero.mpr ((a.vacuum x hx).trans (b.vacuum x hx).symm)
  · intro t w
    exact (radial a t w).sub (radial b t w)
      (f.nice (put_tube t w)) (g.nice (put_tube t w))
  · intro t w
    rw [FG.wall, gamma, pack_sub]
    exact sub_eq_zero.mpr ((a.wall (t, w)).trans (b.wall (t, w)).symm)

end

end Drive

open Drive

theorem makeKDriveTheory [SecNorm] [SecMetric] [MetricTheory] [TransferTheory]
    [BridgeTheory] [FockTheory] [KBridgeTheory] [Cal.ZoomTheory] [Collar.Theory]
    [CurlbackTheory] [TT.KTheory] [TT.Theory] [RenderIntegrationTheory] :
    KDriveTheory where
  formula {_ Λ z} u s a p g x inc y hy := by
    obtain ⟨f, h, m, _, _, b⟩ := Drive.lift s a p
    obtain ⟨U, G, Z, e, fu, fk, n, o, r⟩ := response h b
    have d : Drift (glaze U) (glaze G) U G :=
      ⟨fu, fk, e.mono Response.good_u, e.mono Response.good_k⟩
    have t : KDriven (aff (glaze U) (glaze G)) Λ := by
      refine ⟨d.fabric.smooth, d.fabric.symm, ⟨_, mon_pos _, d.radial⟩, ?_, ?_⟩
      · intro x hx
        obtain ⟨X, q, v⟩ := inTube hx
        exact (d.cast.d1 q).eq .zero ((e.and v).mono fun h => h.1.vac X h.2)
      · intro x
        obtain ⟨X, q⟩ := exists_reads x
        exact (d.wall x).trans
          ((fu.reads_wall q.fst (show Reads x.2.1 X.2.1 from q.snd)).eq (m trivial q)
            (e.mono fun h => congrFun h.wall X))
    have eq : z = n := by
      refine TT.KTheory.wallReal_inj x o ?_
      funext ⟨t', w⟩
      have q := (Drive.diff g t).increment t' w
      simp only [(fabric g).corner_sub (fabric t)] at q
      rw [← inc, ← fk.corner r.toRapLift (e.mono Response.corner), ← d.increment]
      exact sub_eq_sub_iff_sub_eq_sub.mp q
    rw [eq]
    have j := rep_sample hy
    exact (j.toRapLift.reads_kip2 r.toRapLift hy.1 o.1).eq
      ((((Reads.ofNat 2).mul .I).mul (Reads.real _).ofK).mul (reads_ip h m j.toRapLift))
      ((e.and j.state).mono fun b => b.1.work b.2)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ward.makeKDriveTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward
