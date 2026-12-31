module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway.Hero.Player
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Perch

/-!
# Keyway Credit: one sleeve

The interior formal object on one sleeve is a legacy Solo
line for each slot (ADS F.C12). These lines give both charges
of the invoice; the optical charge also involves raw operators
already paid out in Signals.

To verify the Solo lines, we do not solve again: we get
* exact formal density from the full book in Account;
* amplitudes and lift regularity from Signals;
* fixed point laws from Player.

For the last item we have to engineer the windows of every
required mode: this is where the boosted geometry and phases
of the sleeve get used. In particular we must see that the
reference tunings in the proper steps, *including opposites*,
work exactly.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway.Hero

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc E.Engine E.Engine.Butterfly
open scoped Classical FastAdd

variable [Zoom]

/-!
## Payment on one sleeve
-/

section

open Head Lyre Solo
open scoped Matrix

variable [Request] [Design] [Forecast] [E.Size]
variable {m : Menu} {n : ℕ}

structure Show (m : Menu) (n : ℕ) extends Studio m n where
  p : toStudio.podium

namespace Show
variable (s : Show m n)

abbrev c := s.p.s
abbrev band := s.g.band s.y.b s.c
abbrev θ := s.angle s.p
abbrev boost := s.lens s.p
abbrev window := Tape.window s.y.b

/-- The actual projected packet. Use the held-back book through the sleeve. -/
def track (t : K) : Mount.Track n :=
  fun I z => (s.boost z).metric (s.lot.tab I s.p.σ (s.θ t, s.p.hit z))

abbrev strip := s.lane s.p s.track
abbrev l := s.strip.line
abbrev series (t) := s.lot.book s.p.σ (s.θ t)
abbrev safe (t z) := s.lot.safe s.p.σ (s.θ t) (s.p.hit z)

lemma rotated (t I z) :
    (s.l t).series (MI.mark I) z = (∏ _ ∈ I, (1:KC)) •
      (s.boost z).metric (s.series t (MI.mark I) (s.p.hit z)) := by
  rw [Line.series, Series.squarefree_mark, series, Batch.book_mark, Finset.prod_const_one, one_smul]
  rfl

variable [Pen.Press]

/-- Sleeve optics. -/
structure Lit : Prop where
  ready : s.Ready
  split : s.Split
  room : s.p.Room s.post
  shiny : s.Shiny s.p
  fits {z} : z ∈ s.c.D → Boost.Fits s.boost s.p.hit z
  bg {z} : z ∈ s.c.D →
    s.c.bg z = (s.boost z).metric (s.nominal s.p.σ (s.p.hit z))
  vol {z} : z ∈ s.c.D →
    s.c.μ z = (s.boost z).volume (s.lot.vol s.p.σ (s.p.hit z))
  cosmo {z} : z ∈ s.c.D → s.c.Λ = (s.boost z).cosmo s.oracle.Λ
  dab : s.p.Dab s.ink s.c

namespace Lit
variable {s} (h : s.Lit)
include h

lemma scene : s.c.Good := h.room.setup.ready.scene

lemma tau : s.y.b.tau ≠ 0 := h.room.setup.ready.reg.tau.ne_zero

lemma band [ArcTheory] : s.band.Good s.c := s.g.bandGood h.room.setup.ready s.hue

lemma pitch [ArcTheory] [ElemTheory] {t} (ht : t ∈ s.window) :
    (s.l t).Pitch s.c s.band := h.room.setup.reel.pitch s.g ht ..

variable [ButterflyTheory] [RawTheory] [Axis.Theory] [Cal.ZoomTheory]
variable [EE.Theory] [Solo.FolioTheory]
variable {z : K4}

lemma flux (hz : z ∈ s.c.D) (t I) :
    (s.l t).F s.c I z = (s.boost z).charge (s.lot.net I s.p.σ (s.θ t, s.p.hit z)) := by
  rw [Line.F, Line.density, Line.vol, h.cosmo hz,
    (h.fits hz).density_form (h.ready.lot.book_metric s.p.σ (s.θ t) _) (fun _ => 1)
      (fun J _ => Filter.Eventually.of_forall (s.rotated t J)) _ (h.vol hz),
    Finset.prod_const_one, one_smul]
  simp only [Batch.net, Batch.safe, Coffer.form_density]

lemma upper (hz : z ∈ s.c.D) (t I) :
    (s.l t).up I z = s.p.plate.scale •
      ((s.boost z).j⁻¹ * (s.safe t z).upper I * ((s.boost z).j⁻¹)ᵀ) := by
  rw [Line.up, (h.fits hz).upper_form (h.ready.lot.book_metric s.p.σ (s.θ t) _) (fun _ => 1)
      (fun J _ => Filter.Eventually.of_forall (s.rotated t J)),
    Finset.prod_const_one, one_smul, safe, Batch.safe, Coffer.form_upper]
  rfl

lemma flash : s.Flash s.p s.track := by
  intro d u r I t
  rintro ⟨z, w⟩ hz
  obtain ⟨x, hx, m⟩ := r.room
  have ez : z ∈ s.c.D := s.p.r.stable hx (m hz.1)
  let v := ((s.boost z).J⁻¹)ᵀ *ᵥ w
  have e : ((s.boost z).j⁻¹)ᵀ *ᵥ Pole.vu w = Pole.vu v := by
    rw [Boost.Frame.j_inv]
    funext i
    change _ = (algebraMap K KC) (∑ j, ((s.boost z).J⁻¹)ᵀ i j * w j)
    simp only [map_sum, map_mul]
    rfl
  change _ * Score.form ((s.safe t z).upper I) v = Pole.quad ((s.l t).up I z) w
  rw [h.upper ez, Pole.quad, Matrix.smul_mulVec, dotProduct_smul,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, e, smul_eq_mul]
  congr 1
  unfold Score.form
  refine Finset.sum_congr rfl (fun i _ => ?_)
  change _ = (v i:KC) * ∑ j, (s.safe t z).upper I i j * (v j:KC)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ac_rfl

variable [HullTheory] [FourierTheory] [IntegrationTheory] [BoilerTheory] [GenericTheory]

lemma energy (hz : z ∈ s.c.D) :
    (s.boost z).charge (s.lot.invoice.1 s.p.σ (s.p.hit z)) =
      ((s.y.b.tau:KC) * s.c.n^2) • s.strip.mean s.c z := by
  rw [← h.ready.lot.net_mean, Clock.mean, (h.ready.net ..).avg s.p h.tau]
  have sc : ∀ X : KM, s.y.b.tau • X = (s.y.b.tau:KC) • X := by
    intro X; ext i j : 1; exact KC.smul_def ..
  rw [sc, map_smul]
  rw [Lane.mean, Lane.avg, integralZ_csmul, smul_smul,
    mul_inv_cancel_right₀ (pow_ne_zero 2 h.scene.n.ne_zero)]
  change _ = _ • ∫ᶻ t in _.._, (s.l t).F _ _ _
  simp only [h.flux hz]
  exact congrArg (_ • ·) (map_integralZ_c _ _ (s.boost z).charge)

lemma viewed [ArcTheory] (ma : s.frame.Master) :
    s.Viewed s.p s.g s.ink s.track s.lot.invoice :=
  h.ready.viewed ma _ _ h.tau (h.ready.clean h.split h.room) h.flash

end Lit
end Show

end

/-!
## Quality of the projection
-/

section

open Head Lyre Solo
open scoped Matrix

variable [Request] [Design] [Forecast] [E.Size]
variable {m : Menu} {n : ℕ}

namespace Show
variable (s : Show m n)

abbrev dressLine (t) := (s.l t).factor s.c

lemma phase_price (t I z) : ExactPrice 0 ((s.l t).phase I z) := by
  change ExactPrice 0 (s.p.reel.wave s.g t I z)
  rw [Reel.wave_sum]; exact .phase _

lemma proper {I} (hi : Proper I) (t z) :
    (s.l t).Y I z = (s.boost z).metric ((s.o I).y s.p.σ (s.θ t, s.p.hit z)) := by
  change (s.boost z).metric (s.lot.tab I _ _) = _
  rw [Batch.tab_proper _ hi]

lemma wiped {I} (hi : Proper I) (t z) :
    (s.l t).y s.c I z =
      (s.c.enh I)⁻¹ • (s.boost z).metric
        (star (s.dress s.p t I z) • (s.o I).y s.p.σ (s.θ t, s.p.hit z)) := by
  have e : star (s.dress s.p t I z) = ((s.l t).phase I z)⁻¹ :=
    eq_inv_of_mul_eq_one_left (s.p.reel.wave_unit ..)
  rw [Line.y, s.proper hi, e, map_smul, smul_smul, Line.factor, mul_inv_rev]

variable [Pen.Press]

namespace Lit
variable {s} (h : s.Lit)
include h

lemma dress_ne (t I z) : s.dressLine t I z ≠ 0 :=
  mul_ne_zero (s.phase_price t I z).ne_zero (h.scene.enh_ne I)

lemma phase (t I) : LiftsOn ((s.l t).phase I) s.c.D := by
  unfold Line.phase
  induction I using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact .const _
  | insert i I hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h.room.setup.reel.liftsTheta s.g (.const t) .id i).mul ih

lemma strip (t I) : LiftsOn (fun z => (s.dressLine t I z)⁻¹) s.c.D :=
  ((h.phase t I).mul (.const _)).inv (fun _ _ => h.dress_ne t I _)

variable [ButterflyTheory]

lemma joint [RawTheory] (I) :
    LiftsOn (fun x => s.track x.1 I x.2) (s.window ×ˢ s.c.D) :=
  h.shiny.pull LiftsOn.id.snd (fun _ hx => hx.2)
    (((LiftsOn.id.fst.post (s.angle_lifts s.p)).pair
      (h.shiny.hit.comp LiftsOn.id.snd (fun _ hx => hx.2))).post
        (h.ready.lot.tab_width I s.p.σ).lifts)

variable [Axis.Theory] [GenericTheory] [HullTheory] [FourierTheory] [IntegrationTheory]

lemma width {I} (hi : Proper I) {t} (ht : t ∈ s.window) : s.p.r.Covers ((s.l t).y s.c I) := by
  intro z hz x ax mx
  have w := (h.ready.y I).wipe h.ready h.split h.room hi ht hz ax mx
  have j : Arc (fun b => (s.boost (x b)).j) := fun i k => (h.room.jac hz ax mx i k).ofK
  have j' : Arc (fun b => (s.boost (x b)).jᵀ) := fun i k => j k i
  simp only [s.wiped hi, Boost.Frame.metric_apply]
  exact (Arc.const _).smul' ((Arc.const (((Keyway.unit s.y:KC)^2)⁻¹)).smul' ((j'.mul w).mul j))

variable [ArcTheory] [BoilerTheory] [RawTheory]

lemma quality {I} (hi : Proper I) {t} (ht : t ∈ s.window) :
    ∃ p, Quality s.c.D s.c.R s.c.w p ((s.l t).y s.c I) := by
  obtain ⟨a, pa⟩ := exists_price ((s.c.enh I)⁻¹)
  obtain ⟨b, pb⟩ := exists_price (((Keyway.unit s.y:KC)^2)⁻¹)
  obtain ⟨d, pd⟩ := h.room.jac_price
  let q := -(s.lot.B/4)
  refine ⟨-0+a+(b+(d+q+d)), h.room.narrow (h.width hi ht), ?_, ?_⟩
  · have i : LiftsOn (fun z => (t, z)) s.c.D := (LiftsOn.const t).pair .id
    have l := (h.joint I).comp i (fun _ hz => ⟨ht, hz⟩)
    change LiftsOn (s.track t I) s.c.D at l
    exact (h.strip t I).smul l
  · intro z hz
    have j : Price d (s.boost z).j :=
      price_matrix_iff.mpr fun i k => ((pd z hz).entry i k).ofK
    have k : Price d (s.boost z).jᵀ := price_matrix_iff.mpr fun i k => j.entry k i
    rw [Line.y, s.proper hi, Line.factor, mul_inv, Boost.Frame.metric_apply]
    exact ((s.phase_price t I z).low.inv.mul pa).smul (pb.smul
      ((k.matMul ((h.ready.lot.price_y (Finset.card_pos.mp hi.1)) s.p.σ _)).matMul j))

end Lit
end Show

end

/-!
## Legacy facts on a sleeve
-/

section

open Head Lyre Solo
open scoped Matrix

open SW.Rosen

abbrev ι := algebraMap K KC

lemma gauge_cast (x : K) :
    ι ∘ gauge x = gauge (ι x) := by
  funext i; fin_cases i <;> simp [gauge, vec]

lemma metric_cast (g : Mat2 K) :
    (metric g).map ι = metric (g.map ι) := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [metric, vec]

lemma smul_cast (x : K) (M : SW.Mat K) :
    (x • M).map ι = (ι x) • M.map ι :=
  Matrix.ext fun _ _ => map_mul ι ..

lemma pols_cast (g p : Mat2 K) (v : Vec2 K) (j) :
    (SW.pols (co g p v) j).map ι =
      SW.pols (co (g.map ι) (p.map ι) (ι ∘ v)) j := by
  have e : co (g.map ι) (p.map ι) (ι ∘ v) = fun i k => ι (co g p v i k) := by
    funext i k
    fin_cases k <;> simp [co, vec, Matrix.mulVec, dotProduct]
  rw [e]
  ext i k : 1
  by_cases h : j = 0 <;> simp [SW.pols, h, EE.sym, Matrix.vecMulVec]

variable [Request] [Design] [Forecast] [E.Size]
variable {m : Menu} {n : ℕ}

namespace Show
variable (s : Show m n)

abbrev v := s.skin.old s.hue s.p.l

abbrev a := s.p.a
abbrev loud z := clipInv s.v.tiny (s.v.quarter (s.a z))
abbrev lower z := s.v.lower (s.a z)
abbrev upper z := s.v.upper (s.a z)
abbrev pol z := s.v.frame (s.a z)
abbrev velocity (i : Fin n) := s.y.b.vel s.g.pool (s.g.vert i)

abbrev d (t : K) (I : Finset (Fin n)) : s.Bell := ⟨s.p, I, t⟩

lemma unlit {I : Finset (Fin n)} (hi : I.card ≠ 1) (ρ t z) :
    (s.d t I).start ρ z = 0 := by
  change ((s.d t I).pad ρ).M z (s.seed I _ _) = 0
  rw [Studio.seed_off _ hi]; exact map_zero _

lemma dress_single (t i z) : s.dressLine t {i} z = s.p.reel.theta s.g t i z := by
  simp only [dressLine, Line.factor, Line.phase, Finset.prod_singleton,
    Scene.enh, Finset.card_singleton, ite_eq_right (by decide : 1 ≠ (23:ℕ)), mul_one]
  rfl

variable [Pen.Press]

structure Chair : Prop extends s.Lit where
  warp : s.a = s.v.warp
  left (z) : s.c.left z = -s.v.edge
  right (z) : s.c.right z = s.v.edge
  hinge (z) : s.c.hinge z = s.v.wing.hinge (s.a z)
  taper (z) : s.c.taper z = s.skin.kit.cut (s.p.hit z)
  lower (z) : s.c.Γ z = (s.lower z).map ι
  upper (z) : s.c.G z = (s.upper z).map ι
  pol (z) : s.c.pol z = (s.pol z).map ι
  amp (z) : s.c.amp z = ι (s.loud z)
  ν {z} : z ∈ s.c.D → s.c.ν z = ι (s.v.volume (s.a z))
  det {z} : z ∈ s.c.D →
    clipInv s.v.tiny (s.p.jac z).det = (s.p.jac z).det⁻¹

namespace Chair
variable {s} (h : s.Chair)
include h

lemma polarization (z i) : s.c.pols (s.band.v i) z = fun j =>
    (SW.pols (co (s.lower z) (s.pol z) (s.velocity i)) j).map ι := by
  rw [Scene.pols, h.lower, h.pol]
  simp only [pols_cast]; rfl

lemma plate {z} (hz : z ∈ s.c.D) (i) :
    (s.boost z).metric (s.p.toMount.plate s.g i z) =
      s.c.amp z • s.c.pols (s.band.v i) z (s.g.word i) := by
  rw [← (h.shiny.valid hz).metric_unmetric (_ • _)]
  congr 1
  rw [Boost.Frame.unmetric_apply, Boost.Frame.j_inv, h.amp, h.polarization]
  let L := clipMat s.v.tiny (s.p.jac z)
  let H := SW.pols (co (s.lower z) (s.pol z) (s.velocity i)) (s.g.word i)
  have e : L = (s.boost z).J⁻¹ := by
    change clipMat _ _ = (s.p.jac z)⁻¹
    rw [clipMat, h.det hz, Matrix.inv_def, Ring.inverse_eq_inv]
  change (((s.boost z).α ^ 2) • (Lᵀ * (s.loud z • H) * L)).map ι = _
  rw [smul_cast, Matrix.map_mul, Matrix.map_mul, smul_cast, map_pow, e]
  rfl

lemma light {z} (hz : z ∈ s.c.D) {t} (ht : t ∈ s.window) (i) :
    (s.d t {i}).start (s.dressLine t {i}) z =
      s.c.render (s.band.v i) z ((s.l t).input i z) := by
  change (s.dressLine t {i} z)⁻¹ • (s.boost z).metric (s.seed {i} _ _) = _
  have e : s.seed {i} s.p.σ (s.θ t, s.p.hit z) =
      s.dressLine t {i} z • s.p.color s.post s.g s.ink t i z • s.p.toMount.plate s.g i z := by
    rw [s.dress_single, Studio.seed_one]
    exact (h.room.setup.frame hz).contact ht h.ready.planted i
  rw [e, map_smul, inv_smul_smul₀ (h.toLit.dress_ne _ _ _),
    map_smul, h.plate hz, Scene.render, SW.writeTT, Fintype.sum_eq_single (s.g.word i)]
  · rw [← Mount.input_apply]
    exact smul_comm ..
  · intro j hj
    have : (s.l t).input i z j = 0 := by
      change s.p.input s.post s.g s.ink t i z j = 0
      simp [Mount.input, hj]
    rw [this, zero_smul]

end Chair
end Show

end

/-!
## A required mode on the dial
-/

section

open Head Lyre Solo
open scoped Matrix

variable [Request] [Design] [Forecast] [E.Size]
variable {m : Menu} {n : ℕ}

namespace Show
variable (s : Show m n)

open SW.Rosen

abbrev keynote (t I) := s.g.hard I (s.p.reel.code t)

variable [Pen.Press]

/-- A legal slot mode belonging to a proper harmonic. -/
structure Dial (t : K) (I : Finset (Fin n)) where
  chair : s.Chair
  proper : Proper I
  k : Mode m K
  duty : (s.d t I).Duty k

namespace Dial
variable {s} {t : K} {I : Finset (Fin n)} (d : s.Dial t I)

abbrev r := score d.k
abbrev w := s.skin.window d.k
abbrev A := s.skin.boost d.r
abbrev ratio : KC := s.skin.b.ratio d.r
abbrev patch := s.skin.patches d.r (whistle d.k)

lemma carry : s.g.Carries s.hue I (s.p.reel.code t) d.k := d.duty.1
lemma plays : s.g.Plays s.hue d.r I (s.p.reel.code t) := d.carry.plays d.proper
lemma anchor : d.r.anchor = s.hue := d.plays.anchor
lemma hard : d.r.hard s.hue = s.keynote t I := d.plays.hard

lemma beta : s.skin.kit.b.beta d.r = s.skin.kit.b.alpha := by
  rw [Roll.beta, d.plays.pattern]

lemma sec : d.w.secular = (s.keynote t I).sec := d.plays.sec

lemma pure (e : d.w.secular = true) : Kit.pure d.r (whistle d.k) = true := by
  change d.r.sec = true at e
  have : whistle d.k = 0 := d.carry.echoes.whistle
  simp [Kit.pure, e, d.plays.driver, this]

lemma has : s.skin.plan.Has d.k := ⟨d.duty.2.int, d.duty.2.legal⟩
lemma good : d.w.Good := d.chair.ready.issued.good d.has
lemma responds : s.skin.Responsive d.k := d.chair.ready.issued.responds d.k d.has

/-- Read at the same launch coordinates. -/
def roost (z) := (d.responds.boost.2 (s.a z)).choose

lemma warp (z) : d.A (d.roost z) = s.a z :=
  (d.responds.boost.2 (s.a z)).choose_spec

variable {z : K4}

lemma patches (hz : z ∈ s.c.D) : s.a z ∈ d.patch := by
  have c := d.chair.room
  constructor
  · unfold Kit.wing
    rw [d.anchor]
    exact c.mark hz
  · rw [d.anchor]
    refine ⟨(c.watch hz).2.1, fun ne => (ne d.carry.echoes.whistle).elim, ?_⟩
    intro j hj
    have e : j = s.hue := by
      unfold r at hj
      rw [d.carry.score] at hj
      exact s.g.played _ _ _ _ hj
    subst j; exact (c.watch hz).2.2

lemma seat (hz : z ∈ s.c.D) : d.roost z ∈ d.w.S := by
  change d.A _ ∈ d.patch
  rw [d.warp]; exact d.patches hz

lemma pos (z) : d.w.chart (d.roost z) = s.p.hit z := by
  change (s.skin.b.chart d.r.anchor).pos (d.A _) = _
  rw [d.warp, d.anchor]; rfl

lemma freq : d.w.n = s.c.n * d.ratio := by
  change (s.skin.b.freq d.r : KC) = _
  rw [Roll.freq, KC.ofK_mul, Roll.base, d.plays.pattern, d.anchor]
  exact congrArg (· * d.ratio) d.chair.room.setup.reel.n_eq.symm

lemma size : d.w.scale = ((Keyway.unit s.y:KC)^2)⁻¹ := by
  change ι ((s.skin.kit.size d.r)⁻¹) = _
  rw [Kit.size, d.beta, map_inv₀, map_pow]
  rfl

lemma jacobian (z) :
    s.skin.kit.jacobian d.r (s.skin.kit.b.jac d.r.anchor (s.a z)) = s.p.jac z := by
  rw [Kit.jacobian, Kit.stretch, d.beta, d.anchor]; rfl

lemma jac (hz : z ∈ s.c.D) : d.w.jac (d.roost z) = (s.boost z).j := by
  have e := congrArg Axis.Pixel.jac (d.responds.pixel _ (d.seat hz)).symm
  refine e.trans ?_
  change (s.skin.kit.jacobian d.r (s.skin.kit.b.jac d.r.anchor (d.A _))).map ι = _
  rw [d.warp, d.jacobian]; rfl

lemma pol (z) : s.skin.kit.frame d.r (s.a z) = s.pol z := by
  rw [Kit.frame, Kit.wing, d.anchor]; rfl

lemma upper (z) : s.skin.kit.upper d.r (s.a z) = s.upper z := by
  rw [Kit.upper, d.pol]; rfl

lemma lower (z) : s.skin.kit.lower d.r (s.a z) = s.lower z := by
  rw [Kit.lower, d.upper]; rfl

lemma quarter (z) :
    s.skin.kit.quarter d.r (s.a z) = s.v.quarter (s.a z) := by
  rw [Kit.quarter, d.lower]; rfl

lemma amp (z) : d.w.amp (d.roost z) = s.c.amp z := by
  change ι (clipInv _ (s.skin.kit.quarter d.r (d.A _))) = _
  rw [d.warp, d.quarter, d.chair.amp]; rfl

lemma vol (hz : z ∈ s.c.D) : d.w.vol (d.roost z) =
    ((s.boost z).j.det / (s.boost z).fee) * s.c.ν z := by
  let δ := (s.p.jac z).det
  have n : δ ≠ 0 := (d.chair.shiny.valid hz).det
  have e : δ⁻¹ * |δ| = δ / |δ| := by
    rw [eq_div_iff (abs_ne_zero.mpr n), mul_assoc, ← sq, sq_abs, pow_two,
      inv_mul_cancel_left₀ n]
  change ι (s.skin.kit.vol d.r (d.A _) (s.skin.kit.b.jac d.r.anchor (d.A _))) = _
  have unclipped : clipInv s.skin.kit.tiny δ = δ⁻¹ := d.chair.det hz
  rw [d.warp, Kit.vol, d.jacobian, d.quarter, unclipped, e, map_mul, map_div₀, d.chair.ν hz,
    Boost.Frame.det_j]
  rfl

lemma fits (hz : z ∈ s.c.D) (ρ : K4 → KC) (ok : ρ z ≠ 0) :
    ((s.d t I).pad ρ).Fits d.w z (d.roost z) d.ratio where
  seat := d.seat hz
  hit := d.pos _
  jac := d.jac hz
  fee := (d.chair.shiny.valid hz).fee_ne
  scale := d.size
  ratio := d.freq
  freq := d.good.n
  e := d.good.e _ (d.seat hz)
  dress := ok
  vol := d.vol hz
  taper := (congrArg (fun x => ι (s.skin.kit.cut x)) (d.pos z)).trans (d.chair.taper z).symm
  fine := KC.ofK_pow _ 2
  m := by
    change (metric (s.skin.kit.lower d.r (d.A _))).map ι = metric (s.c.Γ z)
    rw [d.warp, d.lower, d.chair.lower, metric_cast]
  u := by
    change (metric (s.skin.kit.upper d.r (d.A _))).map ι = metric (s.c.G z)
    rw [d.warp, d.upper, d.chair.upper, metric_cast]

lemma momentum (z) :
    ι ∘ s.skin.kit.p d.r (s.a z) = s.band.total s.c I z := by
  have e := s.g.total_cast s.skin.b s.c (s.upper z) z (d.chair.upper z) I
  refine Eq.trans ?_ e.symm
  rw [Kit.p, d.upper]
  unfold r
  rw [d.carry.score, s.g.model _ d.chair.room.setup.ready.ink d.proper]
  rfl

lemma p (z) : d.w.p (d.roost z) = s.band.total s.c I z := by
  change ι ∘ s.skin.kit.p d.r (d.A _) = _
  rw [d.warp, d.momentum]

lemma v (hz : z ∈ s.c.D) :
    d.w.v (d.roost z) =
      let P := s.band.total s.c I z
      if d.r.exc then (SW.sq (s.c.u z) P)⁻¹ • (s.c.u z *ᵥ P)
      else gauge (P 0)⁻¹ := by
  let M := metric (s.skin.kit.upper d.r (s.a z))
  have m : M.map ι = s.c.u z := by
    rw [Scene.u, d.chair.upper]
    unfold M; rw [metric_cast, d.upper]
  have f : s.skin.kit.Free d.r (whistle d.k) (s.a z) s.skin.fee :=
    d.responds.free _ (d.patches hz)
  dsimp only
  rw [← d.momentum, ← m]
  change ι ∘ s.skin.kit.v d.r (d.A _) = _
  rw [d.warp, Kit.v]
  split
  · let P := s.skin.kit.p d.r (s.a z)
    have q : ι (s.skin.kit.q d.r (s.a z)) = SW.sq (M.map ι) (ι ∘ P) := by
      change ι (P ⬝ᵥ M *ᵥ P) = _
      simp only [dotProduct, map_sum, map_mul, ι.map_mulVec]
      rfl
    funext i
    simp only [f.square, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀,
      q, ι.map_mulVec]
    rfl
  · rw [f.longitude (by simpa using ‹¬d.r.exc = true›), gauge_cast, map_inv₀]; rfl

lemma gauge_here (hz : z ∈ s.c.D) : d.w.v (d.roost z) = s.band.gauge I z := by
  rw [d.v hz, d.plays.exc]; rfl

end Dial
end Show

end

/-!
## Secular modes through a channel
-/

section

open Head Lyre Solo
open scoped Matrix

variable [Request] [Design] [Forecast] [E.Size]
variable {m : Menu} {n : ℕ}

namespace Show
variable (s : Show m n)

open SW.Rosen

def carrier (t I z) :=
  KC.phase (s.skin.b.song s.hue (s.keynote t I) (s.a z))

/-- Strip a vertex or its opposite by a constant times the hard phase. -/
structure Tune (t : K) (I : Finset (Fin n)) (i : Fin n) (l : KC)
    (ρ : K4 → KC) : Prop where
  sec : (s.keynote t I).sec
  vertex : (s.keynote t I).vertex = s.g.vert i
  pitch {z} : z ∈ s.c.D → s.band.total s.c I z = s.c.mom (s.band.v i) l z
  phase : ∃ C, ∀ z, ρ z = s.carrier t I z * C
  nonzero (z) : ρ z ≠ 0

namespace Dial
variable [Pen.Press] {s} {t : K} {I : Finset (Fin n)} (d : s.Dial t I)
variable {i : Fin n} {l : KC} {ρ : K4 → KC} (u : s.Tune t I i l ρ)

lemma now (z) : d.roost z 3 = z 3 := by
  have e := d.warp z
  rw [d.chair.warp] at e
  exact congrArg Prod.snd e

include d

lemma base (z x) : s.a (put z x) = ((s.a z).1, x) := by
  rw [d.chair.warp]
  apply Prod.ext
  · funext j
    rw [Lyre.View.warp_fst]
    change _ = (s.v.warp z).1 j
    rw [Lyre.View.warp_fst, put_there _ _ (Fin.castSucc_ne_last j)]
  · exact put_here z x

def rail (z : K4) := s.skin.rail d.r (whistle d.k) (d.roost z)

lemma here (z) : (d.rail z).curve (d.rail z).now = d.roost z :=
  Function.update_eq_self ..

lemma curve (z x) : (d.rail z).curve x = d.roost (put z x) := by
  change put _ _ = _
  apply d.responds.boost.1
  change d.A _ = d.A _
  rw [d.warp, d.base, ← d.warp]
  apply Prod.ext
  · funext j
    exact congrArg (_ * ·) (put_there _ _ (Fin.castSucc_ne_last j))
  · exact put_here (d.roost z) x

lemma route (z) : Pad.Route s.c (d.rail z) z where
  now := d.now z
  left := by
    change -s.skin.edge d.r.anchor = _
    rw [d.anchor, d.chair.left]; rfl
  right := by
    change s.skin.edge d.r.anchor = _
    rw [d.anchor, d.chair.right]; rfl
  switch := by
    funext x
    change (s.skin.b.wing d.r.anchor).hinge ((d.A (d.roost z)).1, x) = _
    rw [d.warp, d.anchor, d.chair.hinge, d.base]; rfl

include u

lemma secular : d.w.secular = true := d.sec.trans u.sec

lemma guided (z) : d.w.rail (d.roost z) = some (d.rail z) :=
  ite_eq_left (d.pure (d.secular u))

lemma regular : d.r.exc = false := d.responds.regular (d.secular u)

lemma velocity : s.skin.kit.vel d.r = s.velocity i := by
  have e : (s.keynote t I).pool = s.g.pool := s.g.hard_pool d.proper _
  dsimp only [Kit.vel]
  rw [d.anchor, d.hard, u.vertex, e]

variable {z : K4}

lemma pols (z) : d.w.h (d.roost z) = s.c.pols (s.band.v i) z := by
  rw [d.chair.polarization]
  funext j
  change (s.skin.kit.h d.r (d.A _) j).map ι = _
  rw [d.warp, Kit.h, d.lower, d.pol, d.velocity u]

omit [Pen.Press] d in
private lemma longitude (hz : z ∈ s.c.D) : s.band.total s.c I z 0 = l := by
  rw [u.pitch hz]
  exact mul_one _

lemma b (hz : z ∈ s.c.D) : d.w.b (d.roost z) = -l⁻¹ := by
  have e : ι (s.skin.kit.p d.r (s.a z) 0) = l :=
    (congrFun (d.momentum z) 0).trans (longitude u hz)
  change ι (-clipInv _ (s.skin.kit.p d.r (d.A _) 0)) = _
  rw [d.warp, (d.responds.free _ (d.patches hz)).longitude (d.regular u), map_neg, map_inv₀, e]

lemma sings (hz : z ∈ s.c.D) :
    ((s.d t I).pad ρ).Sings d.w z (d.roost z) d.ratio (s.band.v i) l where
  toFits := d.fits hz _ (u.nonzero z)
  mom := (d.p z).trans (u.pitch hz)
  gauge := by
    rw [d.v hz]
    dsimp only
    rw [d.regular u, ite_eq_right (by decide), longitude u hz]
  amp := d.amp z
  pol := d.pols u z
  b := d.b u hz
  fineTT := rfl

lemma e (hz : z ∈ s.c.D) : d.w.e (d.roost z) = s.carrier t I z := by
  refine (d.responds.phase (d.pure (d.secular u)) _ (d.seat hz)).trans ?_
  change s.skin.b.sing d.r true d.r.anchor (d.A _) = _
  rw [d.anchor, d.warp, Roll.sing, d.hard]; rfl

lemma factor : ∃ C, ∀ z ∈ s.c.D, ((s.d t I).pad ρ).factor d.w z (d.roost z) = C := by
  obtain ⟨C, e⟩ := u.phase
  refine ⟨C, fun z hz => ?_⟩
  change ρ z / _ = _
  rw [div_eq_iff (d.good.e _ (d.seat hz)), d.e u hz, e z, mul_comm]

end Dial
end Show

end

/-!
## Conclusion of the projection
-/

section

open Head Lyre Solo

private lemma move_congr {c : Solo.Scene} {z} (g : c.Good) (hz : z ∈ c.D)
    {y f f' : MF} (h : Set.EqOn f f' c.D) {v l} :
    nullMove c v l y f z = nullMove c v l y f' z := by
  have e : c.take (c.drive v l f) z = c.take (c.drive v l f') z := by
    unfold Slab.take
    refine congrArg₂ (· + ·) (integralZ_congr ?_) (integralZ_congr ?_)
    · rw [boxZ_set_k]
      intro t ht
      simp only [Scene.drive, h (g.slab.maps hz (.inl ht))]
    · rw [boxZ_set_k]
      intro t ht
      simp only [Scene.drive, h (g.slab.maps hz (.inr ht))]
  rw [nullMove, nullMove, h hz, e]
variable [Request] [Design] [Forecast] [E.Size]
variable {m : Menu} {n : ℕ}

namespace Show
variable (s : Show m n)

variable {t : K} {I : Finset (Fin n)} {z : K4}

def counter (t i z) :=
  s.dressLine t (rest i) z / (s.l t).payment z

lemma ordinary (hi : Proper I) (t) :
    (s.d t I).Y (s.dressLine t I) = (s.l t).y s.c I := by
  funext z
  rw [Line.y, s.proper hi]
  rfl

lemma opposite {i} (hi : Proper (rest i)) (t) :
    (s.d t (rest i)).Y (s.counter t i) = (s.l t).yOpp s.c i := by
  funext z
  rw [Line.yOpp, Line.y, s.proper hi, smul_smul]
  change (s.counter t i z)⁻¹ • (_ : KM) = _
  rw [counter, inv_div, div_eq_mul_inv]; rfl

lemma counter_eq (t i z) :
    s.counter t i z = (s.dressLine t {i} z)⁻¹ * s.c.enh (rest i) := by
  have pay : (s.l t).payment z = (s.l t).phase {i} z * (s.l t).phase (rest i) z := by
    rw [rest_eq]
    exact (Finset.prod_mul_prod_compl _ (fun j => (s.l t).theta j z)).symm
  have enh : s.c.enh {i} = 1 := by simp [Scene.enh]
  rw [counter, pay, dressLine, Line.factor, Line.factor, enh, mul_one]
  field_simp [(s.phase_price t {i} z).ne_zero, (s.phase_price t (rest i) z).ne_zero]

lemma carrier_rest (t i z) : s.carrier t (rest i) z = (s.carrier t {i} z)⁻¹ := by
  rw [carrier, keynote, Ticket.hard_rest, Roll.song_neg, KC.phase_neg]
  rfl

variable [Pen.Press]

namespace Chair
variable {s} (h : s.Chair)
include h

lemma rings (hi : Proper I) (ht : t ∈ s.window) : (s.d t I).Rings :=
  ⟨h.ready, h.split, h.room, hi, ht⟩

lemma lead (t i) : s.Tune t {i} i ((s.l t).tune i) (s.dressLine t {i}) where
  sec := (s.g.hard_single_sec ..).1
  vertex := (s.g.hard_single_sec ..).2.1
  pitch _ := Finset.sum_singleton _ _
  nonzero z := h.toLit.dress_ne _ _ z
  phase := ⟨_, fun z => (s.dress_single t i z).trans (s.p.reel.theta_song ..)⟩

lemma follow [ArcTheory] (t i) : s.Tune t (rest i) i (-(s.l t).tune i) (s.counter t i) where
  sec := (s.g.hard_rest_sec ..).1
  vertex := (s.g.hard_rest_sec ..).2.1
  nonzero z := div_ne_zero (h.toLit.dress_ne _ _ z) (s.phase_price _ _ _).ne_zero
  phase := by
    obtain ⟨C, e⟩ := (h.lead t i).phase
    refine ⟨C⁻¹ * s.c.enh (rest i), fun z => ?_⟩
    rw [s.counter_eq, e, mul_inv, s.carrier_rest, mul_assoc]
  pitch {z} hz := by
    have e : s.band.total s.c {i} z + s.band.total s.c (rest i) z = 0 := by
      rw [rest_eq]
      exact (Finset.sum_add_sum_compl {i} (s.band.mom s.c z)).trans (h.toLit.band.conserve hz)
    rw [eq_neg_of_add_eq_zero_right e, (h.lead t i).pitch hz]
    exact (neg_smul ..).symm

lemma counter_lifts (t i) : LiftsOn (fun z => (s.counter t i z)⁻¹) s.c.D := by
  simp only [counter, inv_div]
  simp only [div_eq_mul_inv]
  exact (h.toLit.phase t Finset.univ).mul (h.toLit.strip t (rest i))

variable [RawTheory] [Cal.ZoomTheory] [EE.Theory] [Solo.FolioTheory] [BoilerTheory]
variable [Axis.Theory] [ButterflyTheory]

lemma flux (hi : Proper I) (hz : z ∈ s.c.D) (t ρ) :
    (s.d t I).F ρ z = (ρ z * s.c.n^2)⁻¹ • (s.l t).F s.c I z := by
  rw [h.toLit.flux hz, h.ready.lot.net_below hi.ne_univ]
  rfl

lemma forth (hi : Proper I) (t) :
    Set.EqOn ((s.d t I).F (s.dressLine t I)) ((s.l t).f s.c I) s.c.D :=
  fun _ hz => h.flux hi hz _ _

lemma back {i} (hi : Proper (rest i)) (t) :
    Set.EqOn ((s.d t (rest i)).F (s.counter t i)) ((s.l t).fOpp s.c i) s.c.D := by
  intro z hz
  rw [h.flux hi hz, Line.fOpp, Line.f, counter, div_mul_eq_mul_div, inv_div,
    div_eq_mul_inv, smul_smul]

variable [GenericTheory] [HullTheory] [FourierTheory] [IntegrationTheory]
variable (ht : t ∈ s.window)
include ht

lemma virtual (v : Virtual I) (hz : z ∈ s.c.D) :
    (s.l t).y s.c I z =
      s.c.virtualStep z (s.band.total s.c I z) (s.band.gauge I z)
        (s.band.iq s.c I z) ((s.l t).y s.c I z) ((s.l t).f s.c I z) := by
  have e := (h.rings v.proper ht).virtual _ h.shiny (h.toLit.strip t I) hz
    (s.band.total s.c I z) (s.band.gauge I z) (fun k duty =>
      let d : s.Dial t I := ⟨h, v.proper, k, duty⟩
      ⟨d.sec.trans (s.g.hard_virtual v _), _, _,
        d.fits hz _ (h.toLit.dress_ne _ _ _), d.p z, d.gauge_here hz⟩)
  have ne := Nat.ne_of_gt v.1
  rw [s.unlit ne, zero_add, s.ordinary v.proper, h.forth v.proper _ hz] at e
  exact e

variable [TransferTheory] [FilterTheory]

omit [RawTheory] [Cal.ZoomTheory] [EE.Theory] [Solo.FolioTheory] [BoilerTheory] in
lemma resonance {i l ρ} (hi : Proper I) (u : s.Tune t I i l ρ)
    (lρ : LiftsOn (fun z => (ρ z)⁻¹) s.c.D)
    {f} (eq : Set.EqOn ((s.d t I).F ρ) f s.c.D) (hz : z ∈ s.c.D) :
    (s.d t I).Y ρ z = (s.d t I).start ρ z +
      nullMove s.c (s.band.v i) l ((s.d t I).Y ρ) f z := by
  rw [← move_congr h.toLit.scene hz eq]
  refine (h.rings hi ht).secular ρ h.shiny lρ hz _ _ ?_
  intro k duty
  let d : s.Dial t I := ⟨h, hi, k, duty⟩
  refine ⟨d.secular u, _, _, _, d.sings u hz, d.guided u z, d.here z, d.route z, ?_⟩
  intro x hx
  have hy := h.toLit.scene.slab.maps hz hx
  rw [d.curve]
  obtain ⟨_, e⟩ := d.factor u
  exact ⟨d.sings u hy, (e _ hy).trans (e _ hz).symm⟩

variable [ArcTheory] [ElemTheory]

lemma line : (s.l t).Good s.c s.band where
  band := h.toLit.band
  pitch := h.toLit.pitch ht
  input i _ hz := h.room.setup.price s.g t h.dab i hz
  input_lifts := h.room.setup.lifts s.g h.dab (.const t) .id (fun _ hz => hz)
  bg z hz := by
    change s.track t ∅ z = _
    rw [track, Batch.tab_empty, h.bg hz]; rfl
  top z _ := by
    change s.track t Finset.univ z = _
    rw [track, Batch.tab_univ, Pi.zero_apply, map_zero]
  symm I z _ := (s.boost z).metric_symm (h.ready.lot.tab_symm I _ _)
  y _ hi := h.toLit.quality hi ht
  virtual _ _ := h.virtual ht
  single i z hz := by
    have hi := h.toLit.band.singleton i
    have e := h.resonance ht hi (h.lead t i) (h.toLit.strip ..) (h.forth hi t) hz
    rw [s.ordinary hi, h.light hz ht] at e
    exact e
  opp full i z hz := by
    have ne : (rest i).card ≠ 1 := by rw [rest_card, full]; decide
    have hi := h.toLit.band.proper_rest i
    have e := h.resonance ht hi (h.follow t i) (h.counter_lifts ..) (h.back hi t) hz
    rw [s.opposite hi, s.unlit ne] at e
    have r : s.c.render (s.band.v i) z 0 = 0 := by simp [Scene.render, SW.writeTT]
    simp only [Scene.nullStep, r]
    exact e

omit ht

theorem projected : s.p.Projected s.post s.g s.ink s.track where
  good := h.room.setup.lane s.g h.dab (fun _ ht => h.line ht) h.toLit.joint
  width ht _ hi := h.toLit.width hi ht

end Chair
end Show

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway.Hero
