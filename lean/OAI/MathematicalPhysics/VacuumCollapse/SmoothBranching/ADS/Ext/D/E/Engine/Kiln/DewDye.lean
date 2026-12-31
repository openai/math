module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.DewAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.ArraySeat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.GraftVentLaw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.KilnArcherAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Screen

/-!
# Colors add under differentiation of the solver

For F.D8–10, axial transactions. Over any one of our admitted scan
schedules, with the admissibility and prices for differentiated solves,
the output at each squarefree slot has the expected color.

We compare two setups related by translation. Even for colors on
**families** of frequency labels, translation reduces to multiplication
of inputs by a constant scalar. We use translated comparisons of the exact
bare solve, not differentiated response equations or formal harmonic
balance. Thus even witness fields for optical passage obey color rules.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open ZoomCalc Raw Place Aurora
open scoped ArrayFast

variable [Request] [Design] [Forecast] [E.Size] [Place.Socket] [Zoom]
  {m : Menu} {b : Book}

namespace Dye

section
omit [Request] [Design] [Forecast] [E.Size] [Place.Socket]
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

def Angles (c : A →ₗ[K] A) (φ ψ : A) : Prop :=
  ∀ l, waveZ l ψ = waveZ (c l) φ

theorem angles_exists (c : A →ₗ[K] A) (φ : A) : ∃ ψ, Angles c φ ψ := by
  have : FiniteDimensional K A := (Cart.coord (A := A)).symm.finiteDimensional
  have surj : Function.Surjective (pairZLinear : A →ₗ[K] Module.Dual K A) := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp
    intro x y h
    exact pairZ_left_ext fun z => LinearMap.congr_fun h z
  obtain ⟨ψ, e⟩ := surj ((pairZLinear φ).comp c)
  refine ⟨ψ, fun l => congrArg KC.wave ?_⟩
  rw [pairZ_comm, pairZ_comm (c l)]
  exact LinearMap.congr_fun e l

theorem wave_eq {w w' : A} (h : ∀ φ, waveZ w φ = waveZ w' φ) : w = w' := by
  by_contra hn
  obtain ⟨φ, e⟩ := exists_waveZ_neg_one (sub_ne_zero.mpr hn)
  rw [waveZ_sub_left, h, div_self (waveZ_ne_zero _ _)] at e
  norm_num at e

variable [FourierTheory] {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

theorem frequency_rule {f : A → KM} (hl : Lifts f) (hp : PeriodicZ f)
    (c : A →ₗ[K] A) (w : A) :
    (∀ ⦃l⦄, CartInt l → fourierCoeffZ f l ≠ 0 → c l = w) ↔
      ∀ ⦃φ ψ⦄, Angles c φ ψ → ∀ x, f (x + ψ) = waveZ w φ • f x := by
  constructor
  · intro h φ ψ hφ
    apply congrFun
    apply fourierCoeffZ_inj ((LiftsOn.id.add (.const ψ)).post hl)
      (fun x t ht => by rw [add_right_comm]; exact hp _ _ ht)
      ((LiftsOn.const _).smul hl)
      (fun x t ht => by rw [hp _ _ ht])
    intro l hli
    rw [fourierCoeffZ_translate hl hp ψ hli, fourierCoeffZ_smul, hφ]
    by_cases he : fourierCoeffZ f l = 0
    · simp only [he, smul_zero]
    rw [h hli he]
  · intro h l hli he
    apply wave_eq
    intro φ
    obtain ⟨ψ, hψ⟩ := angles_exists c φ
    have e := fourierCoeffZ_translate hl hp ψ hli
    rw [funext (h hψ), fourierCoeffZ_smul, hψ] at e
    exact smul_left_injective KC he e.symm

end

variable [FourierTheory]

variable {o : Office b} {s : Show o.toJar} {τ : Season}
  {c : Label b.page →ₗ[K] Label b.page}

def Turn (k : Spool m) (u v : Packet m) : Prop :=
  ∀ a θ x, u a (θ + k, x) = v a (θ, x)

omit [FourierTheory] in
theorem regular {u} (hu : (o.house s τ).Has u) :
    Film.Regular s.canvas.w (fun z => u z.1 z.2) :=
  Canvas.HasMatrix.regular (c := s.canvas) (fun i j => (hu i j).1)

theorem color_iff {u w} (hu : (o.house s τ).Has u) :
    Color c w u ↔
      ∀ ⦃φ ψ⦄, Angles c φ ψ → Turn (pack (ψ, 0)) u (waveZ w φ • u) := by
  have hr := regular hu
  have hf d := frequency_rule (lifts_slice hr.width.lifts d) (periodic_slice hr.loop d) c w
  have he (x ψ : Label b.page) y :
      pack (x + ψ, y) = pack (x, y) + pack (ψ, 0) := by rw [← map_add]; simp
  constructor
  · intro h φ ψ hφ a θ z
    obtain ⟨⟨x, y⟩, rfl⟩ := pack.surjective θ
    rw [← he]
    exact (hf (a, y, z)).mp (fun _ hi => h (d := (a, y, z)) hi) hφ x
  · intro h d l hli hn
    apply (hf d).mpr _ hli hn
    intro φ ψ hφ x
    change u d.1 (pack (x + ψ, _), _) = _
    rw [he]
    exact h hφ ..

/-! ## Turning a packet and a solve -/

structure Twirl (k : Spool m) (x y : Fuel (Fin (G.dim m))) : Prop where
  fst : x.1 = y.1
  snd : Turn k x.2 y.2

variable {k : Spool b.page}

theorem Turn.split {u v} (h : Turn k u v) (hu : (o.house s τ).Has u) :
    Twirl k u.split v.split := by
  have em a : Clock.mean (u a) = Clock.mean (v a) := by
    have hr := regular hu
    rw [← Clock.mode_DC, ← Clock.mode_DC]
    funext x
    have hl : Lifts (fun θ => u a (θ, x)) :=
      ((LiftsOn.const a).pair (.pair .id (.const x))).post hr.width.lifts
    have e := fourierCoeffZ_translate hl (hr.loop a x) k (k := 0) .zero
    rw [waveZ_zero_left, one_smul, funext (fun θ => h a θ x)] at e
    exact e.symm
  refine ⟨funext em, fun a θ x => ?_⟩
  exact congrArg₂ (· - ·) (h a θ x) (congrFun (em a) x)

theorem Turn.spill {u v} (h : Turn k u v) (hu : (o.house s τ).Has u) :
    Twirl k (u.spill o.oracle.venue) (v.spill o.oracle.venue) :=
  ⟨congrArg (o.oracle.venue + ·) (h.split hu).fst, (h.split hu).snd⟩

open Butterfly

variable {σ : Type} [Finite σ]

omit [FourierTheory] [Place.Socket] in
theorem Twirl.affine {x y} {v v' : σ → _}
    (hx : Twirl k x y) (hv : ∀ i, Twirl k (v i) (v' i)) (z : σ → K) :
    Twirl k (affine x v z) (affine y v' z) := by
  cases nonempty_fintype σ
  simp only [Butterfly.affine, finsum_eq_sum_of_fintype]
  constructor
  · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, hx.fst, (hv _).fst]
  · intro a θ x
    simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, Pi.add_apply, Finset.sum_apply,
      Pi.smul_apply, hx.snd a θ x, (hv _).snd a θ x]

abbrev FurnaceOf (o : Office b) (t : Ret) := o.rig.furnace t

structure Wheel (o : Office b) (s : Show o.toJar) (τ : Season) (t : Ret) : Prop where
  sound : o.rig.Sound
  place : o.rig.Place .bare o.ether (o.space s τ) t

variable {t : Ret}

abbrev Match (o : Office b) (k : Spool b.page) (Y Y' : Output (Fin (G.dim b.page))) :=
  ∀ a, Y'.Match Y a a .ident Set.univ o.oracle.Ω 1 k

section
variable [VentTheory] (hw : Wheel o s τ t)
include hw

omit [FourierTheory] in
theorem Wheel.solve {x y} (h : Twirl k x y)
    (hx : (o.house s τ).Paid (FurnaceOf o t) .bare x)
    (hy : (o.house s τ).Paid (FurnaceOf o t) .bare y) :
    Match o k (o.rig.solve t .bare x) (o.rig.solve t .bare y) := by
  intro a
  refine VentTheory.solve_match hw.sound hw.place hw.place hw.sound.toWarm.servo_ident
    (Rig.check_of_opsLink hw.sound.opsLink_ident) hy hx ?_ ?_
  · intro _ _
    simp [h.fst]
  · rintro θ _ rfl x _
    simpa using h.snd a θ x

end

/-! ## A covariance test

Differentiating through the solve commutes with any comparisons respected by
the scalar reads. For scaling directions we use a simple multilinearity test,
also applicable to the derived bills.
-/

structure Paint (o : Office b) (s : Show o.toJar) (τ : Season) (t : Ret)
    (c : Label b.page →ₗ[K] Label b.page) (w : σ → Label b.page)
    (u : Packet b.page) (v : σ → Packet b.page) : Prop where
  wheel : Wheel o s τ t
  has : (o.house s τ).Has u
  has' (i) : (o.house s τ).Has (v i)
  paid : (o.house s τ).Paid (FurnaceOf o t) .bare (u.spill o.oracle.venue)
  wild (i) (z : KC) : (o.house s τ).Wild (z • v i).split
  start : Color c 0 u
  slot (i) : Color c (w i) (v i)

abbrev Readout (_o : Office b) := Output (Fin (G.dim b.page)) → KC

abbrev read (o : Office b) (t : Ret) (R : Readout o) (u : Packet b.page)
    (v : σ → Packet b.page) (I : Finset σ) :=
  variation (fun k => R (o.rig.solve t .bare k))
    (u.spill o.oracle.venue) (fun i => (v i).split) I

def LinearSlots (o : Office b) (t : Ret) (u : Packet b.page)
    (v : σ → Packet b.page) (I : Finset σ) (R : Readout o) : Prop :=
  ∀ d : σ → KC, read o t R u (fun i => d i • v i) I = (∏ i ∈ I, d i) * read o t R u v I

namespace Paint

variable [VentTheory] [Axis.Theory] {w : σ → Label b.page} {u : Packet b.page}
  {v : σ → Packet b.page} {I : Finset σ}
  (hp : Paint o s τ t c w u v)
include hp

theorem step {φ ψ} (ha : Angles c φ ψ) (R R' : Readout o)
    (h : ∀ ⦃Y Y'⦄, Match o (pack (ψ, 0)) Y Y' → R Y = R' Y')
    (hl : LinearSlots o t u v I R') :
    read o t R u v I = waveZ (∑ i ∈ I, w i) φ * read o t R' u v I := by
  have hc : waveZ (∑ i ∈ I, w i) φ = ∏ i ∈ I, waveZ (w i) φ := by
    classical
    clear hl
    induction I using Finset.induction_on with
    | empty => simp
    | insert i I hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, waveZ_add_left, ih]
  rw [hc, ← hl]
  let k := pack (ψ, 0)
  have hu : Turn k u u := by
    simpa using (color_iff hp.has).mp hp.start ha
  have hv i := (color_iff (hp.has' i)).mp (hp.slot i) ha
  have hlt := VentTheory.lit hp.wheel.sound hp.wheel.place
  obtain ⟨r, h₁, h₂⟩ := ((hlt.scale_all (fun i => show (o.house s τ).Wild (v i).split
    from one_smul KC (v i) ▸ hp.wild i 1)).and
      (hlt.scale_all (fun i => hp.wild i (waveZ (w i) φ)))).exists
  rw [read, read, variation_eq_mixed, variation_eq_mixed]
  apply mixed_congr
  filter_upwards [disc_mem_nhdsZ r] with z hz
  exact h <| hp.wheel.solve ((hu.spill hp.has).affine
    (fun i => (hv i).split (hp.has' i)) z)
      (hlt.paid_disc hp.paid h₁ hz) (hlt.paid_disc hp.paid h₂ hz)

theorem quiet (R : Readout o)
    (h : ∀ ⦃k Y Y'⦄, Match o k Y Y' → R Y = R Y')
    (hl : LinearSlots o t u v I R)
    (hw : ∑ i ∈ I, w i ≠ 0) :
    read o t R u v I = 0 := by
  obtain ⟨φ, he⟩ := exists_waveZ_neg_one hw
  obtain ⟨ψ, ha⟩ := angles_exists c φ
  have hq := hp.step ha R R (fun _ _ hy => h hy) hl
  by_contra hn
  have : (1 : KC) = -1 := mul_right_cancel₀ hn (by rw [one_mul, ← he]; exact hq)
  norm_num at this

theorem finish
    (hg : (o.house s τ).Graded (FurnaceOf o t) (mold o.rig t u v I))
    (hc : ∀ ⦃p⦄, Walk b p → ∀ ⦃J J' : Air → OH⦄,
      (∀ a, Set.EqOn (J a) (J' a) o.oracle.Ω) →
      ∀ x, arrow b J x p = arrow b J' x p)
    (hy : ∀ a z i j, LinearSlots o t u v I (·.y a z i j))
    (hf : ∀ a z i j, LinearSlots o t u v I (·.F a z i j))
    (hj : ∀ a, ∀ z ∈ o.oracle.Ω, LinearSlots o t u v I (·.J a z))
    (hv : ∀ ℓ a, ∀ z ∈ o.oracle.Ω, LinearSlots o t u v I (·.V ℓ a z))
    (hh : ∀ a θ, ∀ z ∈ o.oracle.Ω, LinearSlots o t u v I (·.H a (θ, z)))
    (hk : ∀ ℓ a θ, ∀ z ∈ o.oracle.Ω, LinearSlots o t u v I (·.G ℓ a (θ, z)))
    (ht : ∀ x, ∀ ⦃p⦄, Walk b p → ∀ i, LinearSlots o t u v I (fun Y => arrow b Y.J x p i)) :
    Dyed o c (∑ i ∈ I, w i) (mold o.rig t u v I) (ticketRet o t u v I) := by
  have jo {k Y Y'} (h : Match o k Y Y') a : Set.EqOn (Y.J a) (Y'.J a) o.oracle.Ω :=
    fun _ hz => by simpa using (h a).J hz
  have shift (φ : Label b.page) (θ : K) :
      Shift (pack (φ, 0)) (pack (0, θ)) (pack (φ, θ)) := by
    rw [Shift, ← map_add]; simp
  constructor
  · apply (color_iff hg.y.has).mpr
    intro φ ψ ha a θ x
    apply Matrix.ext
    intro i j
    exact hp.step ha (·.y a (θ + pack (ψ, 0), x) i j) _
      (fun _ _ hm => by simpa using congrFun (congrFun
        ((hm a).y (θ := θ) rfl (Set.mem_univ x)) i) j)
      (hy a (θ, x) i j)
  · apply (color_iff hg.F).mpr
    intro φ ψ ha a θ x
    apply Matrix.ext
    intro i j
    exact hp.step ha (·.F a (θ + pack (ψ, 0), x) i j) _
      (fun _ _ hm => by simpa using congrFun (congrFun
        ((hm a).F (θ := θ) rfl (Set.mem_univ x)) i) j)
      (hf a (θ, x) i j)
  · intro hn a z hz
    exact hp.quiet _ (fun _ _ _ h => jo h a hz) (hj a z hz) hn
  · intro ℓ hn a z hz
    exact hp.quiet _ (fun _ _ _ h => by simpa using (h a).V ℓ hz) (hv ℓ a z hz) hn
  · intro hn x p hq
    funext i
    exact hp.quiet _ (fun _ _ _ h => congrFun (hc hq (jo h) x) i) (ht x hq i) hn
  · rintro rfl a θ z hz φ
    exact hp.step (φ := φ) (ψ := φ) (fun _ => rfl)
      (·.H a (pack (φ, θ), z)) _ (fun _ _ h => by simpa using (h a).H (shift φ θ) hz)
      (hh a (pack (0, θ)) z hz)
  · rintro ℓ rfl a θ z hz φ
    exact hp.step (φ := φ) (ψ := φ) (fun _ => rfl)
      (·.G ℓ a (pack (φ, θ), z)) _ (fun _ _ h => by simpa using (h a).G ℓ (shift φ θ) hz)
      (hk ℓ a (pack (0, θ)) z hz)

end Paint

/-! ## Application -/

variable [VentTheory] [Axis.Theory]

theorem of_licence (L : Licence o) (hw : o.Hot) (hs : s.Valid) :
    Dye o s where
  color {τ t σ _ u v c w} hτ ht hu hpu hv hpv hzero hslot I := by
    have U : Kindling b _ u := ⟨hu, hpu⟩
    have V i : MetB _ (v i) := ⟨hv i, hpv i⟩
    have T := L.thermal hs hτ ht
    have P : Paint o s τ t c w u v :=
      { wheel := ⟨hw.sound, hw.place hs hτ (fun h => (ht h).elim)⟩
        has := hu.has
        has' := fun i => (hv i).has
        paid := T.paid U
        wild := fun i z => T.wild ((V i).smul T.stable z)
        start := hzero
        slot := hslot }
    apply P.finish (T.mold U V I).graded
    · intro p hp J J' h a
      exact T.quiver.congr hp (fun _ hz _ => h _ hz)
    · intro a z i j d
      exact congrArg (fun f => f a z i j) (T.y.rescale U V d I)
    · intro a z i j d
      exact congrArg (fun f => f a z i j) (T.F.rescale U V d I)
    · intro a z hz d
      exact (T.J a hz).rescale U V d I
    · intro ℓ a z hz d
      exact (T.V ℓ a hz).rescale U V d I
    · intro a θ z hz d
      exact (T.H a θ hz).rescale U V d I
    · intro ℓ a θ z hz d
      exact (T.G ℓ a θ hz).rescale U V d I
    · intro x p hp i d
      exact (T.arrow x hp i).rescale U V d I

end Dye

public theorem Dew.dye [FourierTheory] [VentTheory] [Axis.Theory]
    [Charter] [World] [Archery] {i z o}
    (h : Office.Honest i z o) {s : Show o.toJar} (hs : s.Valid) :
    Dye o s :=
  Dye.of_licence h.licence h.hot hs

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln
