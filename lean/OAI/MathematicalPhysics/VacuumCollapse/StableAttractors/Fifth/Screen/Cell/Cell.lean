module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen.RetKit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBdRewriteMatrix
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvLip
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcNeglExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcPolyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthAffine
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Ret.Energy
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PS.Local
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BranchAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Cx
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Glass.GlassAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.PlaneAPI

/-!
# Reading single modes on the print slice

The conormal solution after the transition is a single wave in
the sense of the packet WKB tests. Locally linearize the phase and
apply Packet locally where tangent demodulation has moderate cap.
On the print slice the phase is *actually linear*
and so branch data agree pointwise with our spatial stencil formulas,
better suited to estimates at full symbol regularity.

From `RetKit` towards `PlateKit`. The organizing concept for these estimates
is `Cell` (single mode, single slice basepoint). Milestones:

* `out_eq`: the Packet branch matches our slice formula.
* `droppable`: demodulation preserves enough symbol control on packet boxes.
* `principal`: freeze the reader (`reader_lead`) and apply to
  the principal Ret output.
* `pulse`: the wave fits the Packet test.
* `wave`: Cauchy reconstruction for this mode.

`Focal` continues with variation and assembly.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen

set_option autoImplicit false

noncomputable section

open scoped Dominance

open Ep (K l FilmKit tplDrive)
open ER Packet Canon PS
open scoped Matrix Matrix.Norms.Elementwise
open scoped Accelerate

/-! ## Helpers -/

namespace Cell

variable {x : ℋ (X 3)}

theorem restrict {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℋ (X 4 → E)} {d a : ℝ} (hf : K.Sym d a f (X.cons 0 x)) :
    K.Sym d a (fun y => f (X.cons 0 y)) x := by
  have g : K.Wander d (-d) (fun y => X.cons 0 y) x :=
    (SymbolEst.Linear.cons
      (Gauge.Drift.const _ : K.Wander d (-d) (fun _ => (0 : ℝ)) x)
      (Gauge.Drift.kid _ : K.Wander d (-d) id x)).mono (by dominance only)
  exact g.kthen hf

theorem exp_add (r t : ℝ) : Ret.expi (r+t) = Ret.expi r * Ret.expi t := by
  simp [Ret.expi, mul_add, Complex.exp_add]

theorem exp_bd (y : ℋ ℝ) : K.Bd 0 (Ret.expi y) := .of_le (.all (by simp [Ret.expi]))

variable [Epoch] {c : Tint}

theorem play_real [Cur] {ι κ : Type} [Fintype ι] [Fintype κ]
    (c : Tint) (k : X 3) (a : MatSym ι κ) (u : X 3 → κ → ℂ) (r : ℝ) (x : X 3) :
    play c k a (r • u) x = r • play c k a u x := by
  simpa only [Complex.coe_smul] using play_smul c k a u (r : ℂ) x

theorem out_play [Cur] (q : Seat c) (k : X 3) (b : Glyph) (v : Low) (i : ℤ) (x : X 3) :
    q.out k b v i x = factor k • play c k (reader c v i) (fun z => q.H k b v i (X.cons 0 z)) x := rfl

theorem slice_out (hx : Here x) : Ret.Out (X.cons 0 x) :=
  ⟨Scale.Bd.zero.cons hx, by simp only [X.cons_zero]; exact Scale.Bd.zero⟩

theorem principal_eq [Cur] (q : Seat c) (a : ℂ) :
    physical (cx ((refGlass c).topB vertex) *ᵥ
      ((a * q.scalar) • fun j => (q.ref.dust q.xy j : ℂ))) = a • q.M := by
  rw [Matrix.mulVec_smul, Seat.M, smul_smul]
  funext i
  simp only [physical, Pi.smul_apply, Seat.pol, Trio.pol, Matrix.mulVec, dotProduct,
    Glass.tt, Matrix.submatrix_apply, id, cx, Matrix.of_apply, Complex.ofReal_sum,
    Complex.ofReal_mul]

end Cell

/-! ## Setup -/

variable [Epoch] {c : Tint}
variable {q : ℋ (Seat c)} {k : ℋ (X 3)} {b : ℋ Glyph} {x : ℋ (X 3)}

/-- Single emission mode and slice basepoint. -/
public structure Cell (q : ℋ (Seat c)) (k : ℋ (X 3)) (b : ℋ Glyph) (x : ℋ (X 3)) : Prop
    extends Shot q k b where
  here : Here x

namespace Cell
open scoped BdRewrite EvRW Price

variable (s : Cell q k b x)
include s

public theorem move {y : ℋ (X 3)} (hy : Here y) : Cell q k b y := ⟨s.toShot, hy⟩

public theorem region : Region q.page (x, k) := ⟨s.here, s.wide⟩

/-- Temporal frequency for tangent demodulation at the basepoint. -/
@[expose] public def time (_s : Cell q k b x) [Cur] : ℝ :=
  -ell k * (refGlass c).ham (X.cons 0 x, Aim.dir k)

public theorem factor_bd : K.Bd (-c.x/2) (factor k) := by
  unfold factor
  dominance only [s.wide.ell_mag, s.wide.ell_pos]

variable [Ladder] [Ep.Photo]

public abbrev P := s.region.patch

public theorem self : s.P.spot (X.cons 0 x) := Scale.Bd.sub_diag

variable {y : ℋ (X 4)}

public theorem out_here (hy : s.P.spot y) : Ret.Out y :=
  (slice_out s.here).near (c := 0.63*c.r) (by price only [gaps c]) (by rw [← neg_mul]; exact hy)

/-! ## Restricting the plane formulas -/

/-- A slice amplitude agrees with a spacetime one upon restriction
and multiplication by the frequency normalization. -/
public abbrev Matches (_s : Cell q k b x) {ι : Type}
    (u : ℋ (X 3 → ι → ℂ)) (w : ℋ (CF ι)) :=
  ∀ z : ℋ (X 3), Here z → Ev (u z = factor k • w (X.cons 0 z))

section
variable {ι κ : Type} [Fintype κ]
    {z : ℋ (X 3)} {u v : ℋ (X 3 → κ → ℂ)}

omit s [Ep.Photo] in
theorem play_eq (hz : Here z) (a : ℋ (MatSym ι κ))
    (h : ∀ z : ℋ (X 3), Here z → Ev (u z = v z)) :
    Ev (play c k a u z = play c k a v z) := by
  let t : ℋ (Fin (cloud K).card → X 3) :=
    fun i => z + K.val ^ (-(0.7*c.r)) • (cloud K).s i
  have e : Ev (∀ i, u (t i) = v (t i)) := by
    refine Ev.forall_dep.mpr fun i => h (t i) ?_
    exact hz.add (((K.pow_mag _).bd.smul (bd_s K i)).mono (by price only [gaps c]))
  evt [e] with he
  unfold play Plan.prod
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (fun y => _ • Join.m _ y) (he i)

theorem play_run [Cur] (a : Symbol ι κ) (v : CF κ) (z : X 3) :
    play c k (fun y => a (slice y)) (fun y => v (X.cons 0 y)) z =
      s.P.run a v (X.cons 0 z) := by
  have e (r : X 3) : X.cons 0 (z + Dim.lift r) = X.cons 0 z + Dim.lift (n := 4) r :=
    Dim.lift_add (n := 4) z r
  simp only [play, Patch.run, Plan.prod, e]
  rfl

variable {s}

public theorem Matches.run [Fintype ι] {w : ℋ (CF κ)}
    (h : s.Matches u w) (a : ℋ (Symbol ι κ)) :
    s.Matches (play c k (fun y => a (slice y)) u) (s.P.run a w) := by
  intro z hz
  refine (play_eq (c := c) (k := k) (v := factor k • (fun y => w (X.cons 0 y)))
    hz (fun y => a (slice y)) h).mono ?_
  intro _ e
  simpa only [play_real, s.play_run] using e

omit [Ladder] [Ep.Photo] in
theorem Matches.negl {w w' : ℋ (CF κ)} (h : s.Matches u w)
    (h' : s.Matches v w') (d : K.Negl (w (X.cons 0 x) - w' (X.cons 0 x))) :
    K.Negl (u x - v x) := by
  evrw [h _ s.here, h' _ s.here]
  exact s.factor_bd.modt.smul_negl_sub d

end

variable [RetKit]

omit s in
abbrev down [Cur] (q : Seat c) (k : X 3) (u : CT) (z : X 3) : Ten ℂ :=
  factor k • Ret.demod (q.front k) u (X.cons 0 z)

theorem down_eq (u : ℋ CT) : s.Matches (down q k u) (s.P.drop s.time u) := by
  intro z hz
  evt [foot_slice c s.wide.dir_here hz, s.wide.smul_dir] with h e
  unfold down
  congr 1
  change Ret.expi (-(ell k * phi c (Aim.dir k, X.cons 0 z))) • _ =
    Ret.expi (-(X.cons s.time k ⬝ᵥ X.cons 0 z)) • _
  rw [phi, h, X.dot_cons, mul_zero, zero_add, dotProduct_comm k]
  congr 3
  change ell k • (z ⬝ᵥ Aim.dir k) = _
  rw [← dotProduct_smul, e]

theorem out_eq (v : ℋ Low) (i : ℋ ℤ) :
    s.Matches (q.out k b v i) (s.P.out s.time (lens c v i) (q.U k b v i)) := by
  intro z hz
  simp only [out_play, ← play_real]
  exact (s.down_eq _).run ((scope c).read (lens c v i) 1) z hz

public abbrev LowMatch {ι : Type} (A : ℋ (Low → X 3 → ι → ℂ)) (B : ℋ (Low → CF ι)) :=
  ∀ v : ℋ Low, s.Matches (A v) (B v)

public theorem phys_eq (i : ℋ ℤ) :
    s.LowMatch (fun v z => physical (q.out k b v i z))
      (fun v => s.P.outY s.time (lens c v i) (q.U k b v i)) :=
  fun v z hz => (s.out_eq v i z hz).mono fun e => congrArg physical e

public theorem con_eq (i : ℋ ℤ) :
    s.LowMatch (fun v z => constraint (q.out k b v i z))
      (fun v => s.P.outC s.time (lens c v i) (q.U k b v i)) :=
  fun v z hz => (s.out_eq v i z hz).mono fun e => congrArg constraint e

theorem restore (u : ℋ CT) {a : ℋ (Ten ℂ)} (h : K.Negl (down q k u x - a)) :
    K.Negl (factor k • u (X.cons 0 x) - ex (x ⬝ᵥ k) • a) := by
  refine ((exp_bd (x ⬝ᵥ k)).modt.smul_negl_sub h).congr ?_
  evt [s.down_eq u x s.here] with e
  rw [e]
  change _ • factor k • Ret.expi (-(X.cons s.time k ⬝ᵥ X.cons 0 x)) • _ - _ = _
  rw [X.dot_cons, mul_zero, zero_add, dotProduct_comm k, smul_comm _ (factor k), smul_smul,
    ← exp_add, add_neg_cancel]
  simp [Ret.expi, ex]

/-! ## Tangent demodulation

After stripping the tangent plane wave, the residual phase has
spatial-temporal gradient vanishing at the basepoint.
Thus even at frequency `ell k`, the small packet-test box
buys enough on its first derivative to get cap `.63*c.r`
for the exponential (`rem_phase`).
-/

abbrev phase (_s : Cell q k b x) [Cur] : X 4 → ℝ :=
  (q.front k).phase

theorem tangent :
    Ev (X.cons s.time k = ell k • Ret.grad s.phase (X.cons 0 x)) := by
  have g := grad_phi_event c ((s.here.around.pair s.wide.dir_here).pair Around.refl)
  evt [g, s.wide.smul_dir] with h hk
  simp only [event_zero] at h
  change Ret.grad s.phase (X.cons 0 x) =
    Ray.cov (metric c (event c ((x, Aim.dir k), 0))) 0 (track c ((x, Aim.dir k), 0)).2 at h
  rw [h, track_zero, event_zero, time, Glass.ham, ref_metric]
  simp only [Ray.cov, ← X.cons_smul, hk, neg_mul, mul_neg]

theorem rem_phase (hy : s.P.spot y) : K.Sym (0.63*c.r) 0
    (fun z => Ret.expi (ell k * s.phase z - z ⬝ᵥ X.cons s.time k)) y := by
  have h (z : ℋ (X 4)) (hz : K.Bd (-0.63*c.r) (z - X.cons 0 x)) :
      K.Wander Ep.z (c.x + -Ep.z) (ell k • s.phase) z :=
    ((phase_sends c s.wide.dir_here).glide (Here.around (s.out_here hz).1)).ksmul s.wide.ell_mag.bd
  refine ((affine_near (a := X.cons s.time k) h ?_ hy ?_ ?_ ?_).kcis :)
  · evt [s.tangent] with e
    intro i
    rw [e, pd, fderiv_const_smul_field]
    rfl
  all_goals price only [gaps c]

public theorem droppable {ι : Type} [Fintype ι] {u : ℋ (CF ι)} {d : ℝ}
    (hu : ∀ y : ℋ (X 4), s.P.spot y →
      K.Sym c.h d (Ret.demod (q.front k) u) y) :
    s.P.Amp d (s.P.drop s.time u) := by
  intro y hy
  have h := (s.rem_phase hy).ksmul₀
    ((hu y hy).kcost (by price only [gaps c]))
  refine h.congr ?_
  exact .all (.of_forall fun z => by
    change Ret.expi (- (X.cons s.time k ⬝ᵥ z)) • u z =
      Ret.expi (ell k * s.phase z - z ⬝ᵥ X.cons s.time k) •
        Ret.expi (- (ell k * s.phase z)) • u z
    rw [smul_smul, ← exp_add, sub_add_eq_add_sub, add_neg_cancel, zero_sub, dotProduct_comm])

variable {v : ℋ Low}

theorem amp (hv : Low.Good v) (i : ℋ ℤ) :
    s.P.Amp 5000 (s.P.drop s.time (q.U k b v i)) :=
  s.droppable fun _ hy => (RetKit.base s.toShot).sym hv i (s.out_here hy)

/-! ## Freezing the reader; nominal principal term -/

variable [Ep.FlightFilm]

section
omit [RetKit]

theorem work (i : ℋ ℤ) : Ev (Ep.fromPrint c.sender i (X.cons 0 x) ∈ Ep.work 55) := by
  evt [(FilmKit.widen (s.region.print c.sender)).inside _ s.region.patch_self.1] with h
  exact h _

theorem anchor_close :
    K.Bd (-0.7*l)
      ((refGlass c).view (X.cons 0 x, Aim.dir k) - (refGlass c).view vertex) := by
  have h : K.Bd (-0.7*l)
      ((refGlass c).optic (X.cons 0 x) - (refGlass c).optic (X.cons 0 0)) :=
    cap_close (f := fun y => (refGlass c).optic (X.cons 0 y))
      s.here.around here_zero.around
      fun y hy => restrict (FilmKit.nominal 0 ((s.move hy.here).work 0)).fst
  rw [X.cons_zero_zero] at h
  exact h.prodMk (s.wide.dir_close.mono (by price))

theorem nominal_close (hv : Low.Good v) (i : ℋ ℤ) :
    K.Bd (-1.008)
      ((lens c v i).view (X.cons 0 x, Aim.dir k) -
        (refGlass c).view (X.cons 0 x, Aim.dir k)) := by
  have h := (FilmKit.diff c.sender i (hv.lf.set_sym (by price) _ (s.work i))).kval
  have h' : K.Bd (-1.008)
      ((lens c v i).optic (X.cons 0 x) - (refGlass c).optic (X.cons 0 x)) := by
    apply h.fst.congr
    evt [FilmKit.data] with d
    simp only [Pi.sub_apply, d.base _ i]
    rfl
  exact h'.prodMk (y := Aim.dir k - Aim.dir k) Scale.Bd.sub_diag

theorem vertex_close (hv : Low.Good v) (i : ℋ ℤ) :
    K.Bd (-0.7*l) ((lens c v i).view (X.cons 0 x, Aim.dir k) - (refGlass c).view vertex) := by
  exact ((s.nominal_close hv i).mono (by price)).sub_tri s.anchor_close

end

/-- Freeze a homogeneous glass function by proximity of views
at normalized frequency and regularity at the limit. -/
theorem freeze (hv : Low.Good v) (i : ℋ ℤ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} {f : Glass → Z4 → E} (hf : Glass.OfPoint r f)
    {z : ℋ Z4} {d : ℝ}
    (h : K.Bd d ((lens c v i).view (X.cons 0 x, Aim.dir k) - (refGlass c).view z))
    (hd : d < 0) :
    K.Bd d ((ell k ^ r)⁻¹ • f (lens c v i) (X.cons 0 x, k) - f (refGlass c) z) := by
  obtain ⟨u, hu, gu⟩ := Anchor.valid c
  have ha : Cv ((refGlass c).view vertex) u := by simpa [vertex, norm_pole] using hu
  have a := ha.perturb_bd (s.vertex_close hv i) (by price)
  have hz := a.perturb_bd h.sub_flip hd
  refine (h.post_cv ((hf.reg gu).lower le_top) a hz).congr ?_
  evt [a.ev (Glass.good_near gu), FilmKit.data, s.wide.smul_dir, s.wide.ell_pos]
    with p D e hk
  have g := Glass.good_view.mp (p (D.row _ _ v.lf _))
  have dil := hf.dil g hk
  rw [e] at dil
  rw [dil, inv_smul_smul₀ (Real.rpow_pos_of_pos hk _).ne', hf.raw, hf.raw]

theorem root (hv : Low.Good v) (i : ℋ ℤ) :
    K.Bd (0.82*c.r) (s.time + (lens c v i).ham (X.cons 0 x, k)) := by
  have d := s.freeze hv i Glass.ham_ofPoint (s.nominal_close hv i) (by norm_num)
  refine ((s.wide.ell_mag.bd.mul d).mono (by price only [gaps c])).congr ?_
  evt [s.wide.ell_pos] with h
  rw [time, Real.rpow_one, mul_sub, smul_eq_mul, mul_inv_cancel_left₀ h.ne']
  ring

theorem top (hv : Low.Good v) (i : ℋ ℤ) :
    K.Bd (-0.7*l)
      (factor k • (lens c v i).topB (X.cons 0 x, k) - (refGlass c).topB vertex) := by
  simpa only [factor, Real.sqrt_eq_rpow] using
    s.freeze hv i Glass.topB_ofPoint (s.vertex_close hv i) (by price)

set_option backward.isDefEq.respectTransparency.types false in
theorem reader_lead (hv : Low.Good v) (i : ℋ ℤ) :
    K.Bd (-0.7*l)
      (factor k • reader c v i (x, k) - cx ((refGlass c).topB vertex)) := by
  have e : K.Bd (1/2*c.x - 0.79*c.r)
      (reader c v i (x, k) - cx ((lens c v i).topB (X.cons 0 x, k))) := by
    have h : K.Bd (0.03*c.r) (1 : ℋ ℝ) :=
      (K.const_bd _).mono (by price only [gaps c])
    exact Scale.Bd.of_dom ((s.region.fits hv i).lead_read.error h _ s.region.patch_self).val
  bdrew [e] only [s.factor_bd, gaps c]
  simpa only [map_sub, map_smul] using! Scale.Bd.of_dom ((s.top hv i).dom.clm cxL)

theorem principal_out (i : ℋ ℤ) (hx : Near q.page x) :
    K.Bd (-0.1*l)
      (q.out k b (scene c) i x - cx ((refGlass c).topB vertex) *ᵥ
        ((b x * q.scalar) • fun j => (q.ref.dust q.xy j : ℂ))) := by
  have g := reader_pane q.page (RetKit.scene_good c) i
  have hlead := g.play_lead s.wide s.here
    (fun z dz => restrict ((RetKit.coat s.toShot).nom i
      (slice_out (s.here.shift_fine dz))))
  have hnom := ((RetKit.coat s.toShot).nom i (slice_out s.here)).kval
  have hpr := (RetKit.coat s.toShot).principal i hx
  have ha := s.factor_bd.smul (g.bound s.region)
  simp only [out_play]
  bdrew [hlead] only [s.factor_bd, gaps c]
  simp only [← Matrix.smul_mulVec]
  open scoped ActualSize MatrixEst in
    bdrew [← s.reader_lead (RetKit.scene_good c) i, ← hpr] only [hnom, ha]
  exact .sub_diag

public theorem principal (i : ℋ ℤ) (hx : Near q.page x) :
    K.Bd (-0.1*l) (q.y k b i x - b x • q.M) := by
  simp only [← principal_eq]
  exact Scale.Bd.pi fun j => (s.principal_out i hx).coord (.y j)

/-! ## Packet tests and Cauchy reconstruction -/

theorem pulse (hv : Low.Good v) (i : ℋ ℤ) :
    s.P.Pulse s.time (lens c v i) (q.U k b v i) where
  fits := s.region.fits hv i
  root := s.root hv i
  amp := ⟨_, s.amp hv i⟩
  wave _ hy := (RetKit.base s.toShot).homogeneous hv i (s.out_here hy)

public theorem arc {v : ℋ (ℝ → Low)} (hv : LowArc v) (i : ℋ ℤ) :
    s.P.PulseArc s.time (fun t => lens c (v t) i) (fun t => q.U k b (v t) i) where
  arc := s.region.arc hv i
  pulse t ht := s.pulse (hv.good t ht) i
  amp := ⟨_, fun t ht => s.amp (hv.good t ht) i⟩
  plot _ hy := (RetKit.base s.toShot).plot hv i (s.out_here hy).slab

theorem displacement (hv : Low.Good v) (i : ℋ ℤ) :
    K.Negl (down q k (q.U k b v i) x - q.lifted k b v i x) :=
  (s.down_eq _).negl
    ((s.out_eq v i).run ((scope c).lift (lens c v i) 1))
    ((s.pulse hv i).displacement _ s.self)

theorem speed (hv : Low.Good v) (i : ℋ ℤ) :
    K.Negl (down q k (pd 0 (q.U k b v i)) x -
      play c k (velocity c v i) (q.lifted k b v i) x) := by
  refine Scale.Negl.trans ?_ ((velocity_pane _ hv i).play_congr s.wide s.here
    (fun _ dy => (s.move (s.here.shift_fine dy)).displacement hv i))
  exact (s.down_eq _).negl
    ((s.down_eq _).run ((scope c).vel (lens c v i) 1))
    ((s.pulse hv i).velocity _ s.self)

omit s in
public theorem wave (hs : Shot q k b) (hv : Low.Good v) (i : ℋ ℤ) :
    ModeWave q k b v i where
  sol := (RetKit.base hs).sol hv i
  reg := (RetKit.base hs).reg hv i
  val {x} hx := by
    have t : Cell _ _ _ _ := ⟨hs, hx⟩
    exact t.restore _ (t.displacement hv i)
  vel {x} hx := by
    have t : Cell _ _ _ _ := ⟨hs, hx⟩
    exact t.restore _ (t.speed hv i)

public theorem con (i : ℋ ℤ) :
    K.Bd (-1.94*Ep.b) (constraint (q.out k b (scene c) i x)) := by
  have h := (s.pulse (RetKit.scene_good c) i).constraint
    (fun _ hy => (RetKit.coat s.toShot).con i (s.out_here hy)) _ s.self
  evrw [s.con_eq i (scene c) x s.here]
  exact (s.factor_bd.smul h).mono (by price only [gaps c])

/-! ## Regularity, plot tests and covariance -/

omit [RetKit] in
theorem read_regular (hv : Low.Good v) (i : ℋ ℤ) {d : ℝ} {u : ℋ CT}
    (hu : ∀ y : ℋ (X 4), Ret.Out y → K.Sym c.h d u y) :
    K.Sym c.h d (fun y => factor k • play c k (reader c v i) (fun z => u (X.cons 0 z)) y) x := by
  have g := (reader_pane _ hv i).play_sym s.wide s.here
    (fun z dz => restrict (hu _ (slice_out (s.here.shift_fine dz))))
  exact ((Gauge.Sym.kconst s.factor_bd).ksmul g).kmono (by price)

public theorem sym {d : ℝ} (hv : ModePrice c @v d) (i : ℋ ℤ) :
    K.Sym c.h d (q.out k b v i) x := by
  cases hv with
  | nominal =>
    exact s.read_regular (RetKit.scene_good c) i fun _ => (RetKit.coat s.toShot).nom i
  | general hv a ha cost =>
    exact s.read_regular hv i fun _ => (RetKit.base s.toShot).cost hv i a ha cost

public theorem transfer (hc : c = .act) (hv : Low.Good v) (i : ℋ ℤ)
    {r : ℋ ℝ} (hr : K.Bd 500 r) (p : ℝ) (hp : 0 ≤ p)
    (close : ∀ j : ℋ Spout, Ev (∃ s ∈ q.aim.slots, q.aim.loom s = .late j) →
      K.Pays p (v.drive j i - r • tplDrive j i)) :
    K.Bd (60-p) (q.out k b v i x - r • q.out k b (v.lf, tplDrive) i x) := by
  refine (s.read_regular hv i fun _ =>
    (RetKit.base s.toShot).transfer hc hv i hr p hp close).kval.congr ?_
  evt []
  let cut (u : CT) := fun z => u (X.cons 0 z)
  change factor k • play c k (reader c v i)
    (cut (q.H k b v i) - r • cut (q.H k b (v.lf, tplDrive) i)) x = _
  rw [play_sub, play_real, smul_sub, smul_comm (factor k) r]
  rfl

omit s in
public theorem tune (hq : Seated q) {m : PlotKind} {k : ℋ (ℝ → X 3)}
    (hk : Tune q.page m k) {b : ℋ (ℝ → Glyph)} (hb : InkPath c m b)
    (hv : Low.Good v) (i : ℋ ℤ) (hx : Here x) :
    K.Plot m (fun t => q.out (k t) (b t) v i x) := by
  simp only [out_play]
  apply hk.rsqrt_plot.smul
  exact play_plot
    (fun _ du => (reader_pane _ hv i).plot (hk.shift du) hx)
    (fun y dy => RetKit.tune hq hk hb hv i (slice_out (hx.shift_fine dy)))

public theorem plot {v : ℋ (ℝ → Low)} (hv : LowArc v) (i : ℋ ℤ) :
    K.Plot .arc (fun t => q.out k b (v t) i x) := by
  simp only [out_play]
  apply (Scale.Plot.const_bd s.factor_bd).smul
  refine play_plot
    (fun _ du => reader_plot hv i ⟨s.here, (s.wide.tune.shift du).base⟩) ?_
  intro y dy
  exact (Scale.Plot.const_bd (exp_bd _)).smul
    ((RetKit.base s.toShot).plot hv i (slice_out (s.here.shift_fine dy)).slab)

public theorem sync [Ep.PrintKit] {v' : ℋ Low} (hv : Low.Good v) (hv' : Low.Good v')
    {τ : Ep.RefTime} (lf : τ.Agrees Ep.lfView v.lf v'.lf)
    (drive : c = .act → LowDrive.Sync τ v.drive v'.drive)
    {i : ℋ ℤ} (hi : τ.has (Ep.mark i)) :
    K.Negl (q.out k b v i x - q.out k b v' (i + τ.epochs) x) := by
  have hm := play_congr_left s.wide s.here (fun _ => reader_sync hv hv' lf hi)
    (v := fun y => q.H k b v i (X.cons 0 y))
    (fun _ dy => ((RetKit.base s.toShot).sym hv i (slice_out (s.here.shift_fine dy))).kval)
  have ht := (reader_pane _ hv' (i + τ.epochs)).play_congr s.wide s.here
    (v := fun y => q.H k b v i (X.cons 0 y))
    (v' := fun y => q.H k b v' (i + τ.epochs) (X.cons 0 y))
    (fun _ dy => (exp_bd _).modt.smul_negl_sub ((RetKit.base s.toShot).sync hv hv' lf drive hi
      (slice_out (s.here.shift_fine dy)).slab))
  exact s.factor_bd.modt.smul_negl_sub (hm.trans ht)

end Cell

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen
