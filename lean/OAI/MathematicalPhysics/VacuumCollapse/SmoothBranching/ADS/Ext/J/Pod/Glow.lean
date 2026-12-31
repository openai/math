module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.Wick
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDisc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysLoadOrchid

/-!
# Provision for the raw junction solves

**Part 1. Decoding the barometer at the drip**

Verification of the quiet-edge constraint in warm recovery,
`Radiance.glow`. At this stage it is an exact identity of
coefficients, before power counting.

* We open the spectral constraint at its degree in the solve,
  **before** the settle correction. This gives a series barometer
  at dial zero. In differing degree (all lower degrees agree),
  we can compute the difference of two series barometers, provided
  they take the same loads.
* At dial zero, head and lower metric jets already agree with the
  final ones. In particular, the dry metric corrections don't
  reach here. The loads even agree through this degree.
* So we must show the reading of the spectral barometer is just minus
  the constraint row of the current new metric correction (at
  this edge, with the beacon as background), up to leak.
* This is exactly what was arranged via settling. Outside the
  central gap, only soft profiles remain, so the physical field at
  this degree uses ordinary derivatives, no modulation. It is
  easy to pass the constraint equations on this degree's quiet
  responses through sums over ink and beat, and they are still true
  on the final solution as MID fixes do not affect this region.

Names in `Radiance`: `actual`, `sludge` final metric and load;
`interim`, `topUp` metric and load at this step. `last`: final metric
correction in the current degree. `settlement`: equation on `last`
in wet degrees, with `deposit` = total spectral reading.
`reading`: difference with the final reading.

**Part 2. Warm solver: covariances and completion**

`Turner` proves compatibility with mirror and dye in the load and
settle calls (`hook`); invokes the solver twist theorem to conclude
symmetry of outputs; and collects all properties.

**Part 3. Providers for Raw**

`VaultTheory`, `ColdTheory`, `PodTheory`, in that order.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-! ## Part 1. Decoding the barometer at the drip -/

section

open ZoomCalc
open scoped ZoomCalc.Tablet FastAdd ComplexConjugate

variable [Zoom]

open Classical Flame
set_option synthInstance.maxSize 1000

/-! ### Passing ordinary metric jets through total -/

namespace Radiance
open scoped XPay

abbrev Mat := Matrix (Fin 4) (Fin 4) KC
abbrev Three := Mat × (Fin 4 → Mat) × (Fin 4 → Fin 4 → Mat)

def triple (f : MF) (X : K4) : Three :=
  (f X, EE.Spot.dm f X, EE.Spot.ddm f X)

theorem oz {A : Type} (μ : MeasureZ A) (f : A → Mat) (j k) :
    (integralZ μ f) j k = ∫ᶻ a, f a j k ∂μ :=
  map_integralZ μ f (Matrix.entryLinearMap K KC j k)

section
variable {A B : Type} [Reps A B] {t : ℝ}

structure Choir (t : ℝ) (f : A → MF) : Prop where
  lifts : Lifts (Function.uncurry f)
  uniform (a) : UniformZ t (f a)

variable [IntegrationTheory] (μ : MeasureZ A) [μ.Finite] {f : A → MF}

theorem Choir.integrate [GenericTheory] (h : Choir t f) :
    UniformZ t (fun X => ∫ᶻ a, f a X ∂μ) :=
  ⟨LiftsOn.integralZ_finite ((LiftsOn.id.snd.pair LiftsOn.id.fst).post h.lifts),
    fun X => hol_integralZ (fun a _ => (h.uniform a).hol X)
      (fun Y _ => ((LiftsOn.id.pair (.const Y)).post h.lifts).integrableZ)⟩

theorem Choir.triple_eq [ArcTheory] [TransferTheory] [FilterTheory]
    (h : Choir t f) (X) :
    triple (fun Y => ∫ᶻ a, f a Y ∂μ) X = (∫ᶻ a, triple (f a) X ∂μ) := by
  have hol j k X a (_ : a ∈ μ.set) := ((h.uniform a).entry j k).hol X
  have lift j k X Y (_ : Y ∈ disc t X) : IntegrableZ (fun a => f a Y j k) μ :=
    (((LiftsOn.id.pair (.const Y)).post h.lifts).entry j k).integrableZ
  have d (i j k X) :
      Cal.D i (fun Y => ∫ᶻ a, f a Y j k ∂μ) X =
        ∫ᶻ a, Cal.D i (fun Y => f a Y j k) X ∂μ :=
    (hasDifZ_integralZ_hol (f := fun Y a => f a Y j k) (hol j k X)
      (lift j k X) (.disc _ _) _).difZ
  unfold triple
  rw [integralZ_pair, integralZ_pair]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext i
    ext j k : 1
    simp only [integralZ_apply, oz, EE.Spot.dm, Matrix.of_apply, d]
  · funext l i
    ext j k : 1
    simp only [integralZ_apply, oz, EE.Spot.ddm, EE.Spot.dm, Matrix.of_apply, d]
    exact (hasDifZ_integralZ_hol (f := fun X a => Cal.D i (fun Y => f a Y j k) X)
      (fun a _ => (((h.uniform a).entry j k).difZ_dir _).hol X)
      (fun Y _ => integrableZ_difZ_hol (f := fun Y a => f a Y j k) (hol j k Y)
        (lift j k Y) (.disc _ _) _) (.disc _ _) _).difZ

end

def operator (G : Rest) (X : K4) (j : Fin 4) : Three →ₗ[KC] KC where
  toFun a :=
    2 * (EE.linDensity (G.lam : KC) (G.mu X) (G.gc X) (G.gc X)⁻¹
      (EE.Spot.dm G.gc X) (EE.Spot.ddm G.gc X) a.1 a.2.1 a.2.2 * G.gc X) 2 j
  map_add' := by
    rintro ⟨x,y,z⟩ ⟨u,v,w⟩
    simp only [Prod.fst_add, Prod.snd_add]
    rw [(EE.linDensity_linear ..).add, add_mul, Matrix.add_apply, mul_add]
  map_smul' := by
    rintro r ⟨x,y,z⟩
    simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
    rw [(EE.linDensity_linear ..).smul, smul_mul_assoc, Matrix.smul_apply, mul_smul_comm]

theorem sound (G : Rest) (f X j) :
    Soft.row G f X j = operator G X j (triple f X) :=
  rfl

theorem Choir.row [IntegrationTheory] [ArcTheory] [TransferTheory] [FilterTheory]
    {A B : Type} [Reps A B] (μ : MeasureZ A) [μ.Finite] {t} {f : A → MF} (h : Choir t f)
    (G X j) :
    Soft.row G (fun Y => ∫ᶻ a, f a Y ∂μ) X j =
      ∫ᶻ a, Soft.row G (f a) X j ∂μ := by
  rw [sound, h.triple_eq μ]
  exact map_integralZ _ _ ((operator G X j).restrictScalars K)

theorem triple_zero (X) : triple 0 X = 0 := by
  unfold triple
  refine Prod.ext rfl (Prod.ext (funext fun i => Matrix.ext fun a b => ?_)
    (funext fun i => funext fun j => Matrix.ext fun a b => ?_)) <;>
    simp [EE.Spot.ddm, EE.Spot.dm, Cal.D_zoom]

variable [Request] [Design] [Forecast]
variable {s : Stage} {b : Book} {c : Chamber} {R : Drive s b}
variable {w : ℝ} {d : Degree (Stamp c)} {m : Ink b.Wave} {i : Beat}
variable {X : K4}

/-- Neighborhood of the drip. -/
abbrev Far (s : Stage) := (Soft.gap s (2.5 * s.w))ᶜ

variable (M : Prism.MapLaw s b)

section
include M

theorem far_core (hx : X ∈ Far s) : X ∉ Soft.core s :=
  fun h => hx (M.core_gap (by xpay []) h)

theorem far_D {f g : K4 → KC} (h : Set.EqOn f g (Far s)) (j) :
    Set.EqOn (Cal.D j f) (Cal.D j g) (Far s) := by
  intro X hx
  rw [Cal.D_zoom, Cal.D_zoom]
  refine difZ_congr (Filter.eventually_of_mem (disc_mem_nhdsZ s.bandR) ?_) _
  intro Y hy
  apply h
  intro hY
  apply hx
  apply M.gap_disc (by xpay []) hY
  rw [mem_disc, ← neg_sub]
  exact (mem_disc.mp hy).neg

theorem triple_far {f g : MF} (h : Set.EqOn f g (Far s)) (hx : X ∈ Far s) :
    triple f X = triple g X := by
  have k a b : Set.EqOn (fun Y => f Y a b) (fun Y => g Y a b) (Far s) :=
    fun _ hy => by dsimp; rw [h hy]
  refine Prod.ext (h hx) (Prod.ext (funext fun i => Matrix.ext fun a b =>
    far_D M (k a b) i hx) (funext fun i => funext fun j => Matrix.ext fun a b =>
    far_D M (far_D M (k a b) j) i hx))

end

abbrev roll (s : Stage) {b : Book} (f : Ink b.Wave → Beat → MF) (m : Ink b.Wave) : MF :=
  fun Y => ∫ᶻ i, f m i Y ∂s.beats

abbrev crowd (b : Book) (c : Chamber) := Ink.countZ b.Wave (cap c)

section
variable [PrismTheory] [BarkTheory] (W : R.Warm c w)
include W

theorem soft_far {f} (h : Tine s b m i f) (hx : X ∈ Far s) (ne : f X ≠ 0) :
    Live s b m i ∧ SoftInk b m := by
  have a := h.live (fun z => ne (congrFun z X))
  refine ⟨a, ?_⟩
  by_contra hard
  apply ne
  ext j k : 1
  by_contra nz
  have B := W.valid.bark.matrix.mp h.toCane j k
  have M := W.valid.laws.toMapLaw
  exact far_core M hx (M.hard_support a hard B nz).1

variable {f : Data c b} (p : Plate s R.row w 1 d (f 1 d))
include p

theorem ring_far (hd : d.size ≤ s.shelves) :
    Set.EqOn (R.ringOut c f d) (fun X => ∫ᶻ m, roll s (f 1 d) m X ∂crowd b c) (Far s) := by
  intro Y hy
  refine Recovery.total_congr (fun m _ i _ => ?_)
  by_cases z : f 1 d m i Y = 0
  · rw [z, smul_zero]
  obtain ⟨l, soft⟩ := soft_far W (p.tine W.row.width hd m i) hy z
  simp [Recovery.plume, Speed.phase, Speed.rate,
    W.speed.clean m (W.valid.laws.soft_clear l soft), Stage.synth]

omit W [PrismTheory] [BarkTheory] in
theorem beat_choir (m) : Choir (era s) (f 1 d m) :=
  ⟨((LiftsOn.const m).pair .id).post p.lifts, p.uniform m⟩

variable [IntegrationTheory] [GenericTheory]

omit W [PrismTheory] [BarkTheory] in
theorem ink_choir : Choir (era s) (roll s (f 1 d)) :=
  ⟨LiftsOn.integralZ_finite ((LiftsOn.id.fst.fst.pair
      (LiftsOn.id.snd.pair LiftsOn.id.fst.snd)).post p.lifts),
    fun m => (beat_choir p m).integrate _⟩

variable [ArcTheory] [TransferTheory] [FilterTheory]

theorem triple_ring (hd : d.size ≤ s.shelves) (hx : X ∈ Far s) :
    triple (R.ringOut c f d) X =
      Recovery.total s b (cap c) (fun m i => triple (f 1 d m i) X) := by
  rw [triple_far W.valid.laws.toMapLaw (ring_far W p hd) hx,
    (ink_choir p).triple_eq (crowd b c)]
  exact integralZ_congr fun m _ => (beat_choir p m).triple_eq ..

theorem row_ring (hd : d.size ≤ s.shelves) (hx : X ∈ Far s) (G j) :
    Soft.row G (R.ringOut c f d) X j =
      ∫ᶻ m, Soft.row G (roll s (f 1 d) m) X j ∂crowd b c := by
  rw [sound, triple_far W.valid.laws.toMapLaw (ring_far W p hd) hx, ← sound]
  exact (ink_choir p).row ..

end

/-! ### Wet degrees: per-ink settlement is exact on ordinary fields -/

include M in
theorem shift [GenericTheory] {V W : Type} [AddCommGroup V] [Module K V] [Prices V] [Arcs V]
    [Cart V] [Reps V W] [AddCommGroup W] [Module ℝ W] [RepsCart V W] {f g : Beat → V}
    (hf : LiftsOn f s.beats.set) (live : ∀ i, f i ≠ 0 → Live s b m i)
    (e : ∀ i, f i = g (tone b m i)) :
    integralZ s.beats f = integralZ s.beats g := by
  have mem {i} (t : Soft.Tick s i) : i ∈ s.beats.set :=
    t.mem_beats (by xpay s.weight_pos [])
  refine s.counts_beats.reindex s.counts_beats (e := tone b m) hf (.add .id (.const _))
    (fun _ _ _ _ h => add_right_cancel h) (fun i _ _ => e i) ?_ ?_
  · intro i _ out
    by_contra ne
    exact out (mem (M.tick_tone (live _ ne)))
  · intro k _ out
    obtain ⟨i, rfl⟩ := Drive.tone_rep b m k
    rw [← e]
    by_contra ne
    exact out ⟨i, mem (live _ ne).tick, rfl⟩

include M in
theorem castback {f : K4 → KC} (cane : b.Cane s m (s.sound i) f)
    (live : f ≠ 0 → Live s b m i) (ex : X 2 = drip s) :
    f X = ph (Soft.lab s (tone b m i)) (X 0) (X 1) 0 * f (section4 (drip s) (X 3)) := by
  let y := section4 (drip s) (X 3)
  have eq : y + shift4 (X 0) (X 1) 0 = X := by
    funext j
    fin_cases j <;> simp [shift4, y, section4, ex]
  have g := cane.flo y (X 0) (X 1) 0 .zero
  rw [eq] at g
  change _ = _ * f y
  rw [g, smul_eq_mul]
  by_cases z : f y = 0
  · simp [z]
  have l := live (fun h => z (congrFun h y))
  have soft : SoftInk b m :=
    by_contra fun hard => drip_core M rfl (M.hard_support l hard cane z).1
  rw [Soft.lab, ← M.soft_freq l soft]
  rfl

theorem wished [PrismTheory] [GenericTheory] {f p t} (h : R.WickIn w c f p d t)
    (ex : X 2 = drip s) (j) :
    (∫ᶻ i, -R.gaugeMeter c f p j d m i X ∂s.beats) =
      Soft.strikeSeal s (R.wish c f p d m) X j := by
  have M := h.valid.laws.toMapLaw
  rw [Soft.strikeSeal, integralZ_apply]
  refine shift M (m := m)
    ((((LiftsOn.const m).pair (.pair .id (.const X))).post (h.meter j).lifts).neg)
    (fun i ne => h.meter_live (j := j)
      (fun z => (neg_ne_zero.mp ne) (congrFun z X))) ?_
  intro i
  rw [Pi.smul_apply, smul_eq_mul, Drive.wish_tone,
    castback M ((h.meter j).bit m i).cane h.meter_live ex, mul_neg]

theorem no_token (wet : ¬ d.Dry) (t) : d ≠ Degree.ofToken t := by
  rintro rfl; simp at wet

theorem stub (R : Drive s b) (wet : ¬ d.Dry) (e) :
    (R.stove c).stub e d = (R.stove c).through e d := by
  simp [Drive.stub, Drive.exterior, no_token wet]
  rfl

theorem blank (R : Drive s b) (wet : ¬ d.Dry) (e) : R.soFar c d e d = 0 :=
  sub_eq_zero.mpr (((R.stove c).prior_top e d).trans (stub R wet e))

abbrev shadow (R : Drive s b) (c : Chamber) (d : Degree (Stamp c)) (m : Ink b.Wave) :=
  Drive.chord ((R.stove c).tide d) m + R.offer c d m

abbrev load (R : Drive s b) (c : Chamber) (d : Degree (Stamp c)) (j : Fin 4) :=
  R.gaugeMeter c (R.soFar c d) (R.poured c d) j d

abbrev last (R : Drive s b) (c : Chamber) (d : Degree (Stamp c)) :=
  R.ringOut c (R.coal c) d

def deposit (R : Drive s b) (c : Chamber) (d : Degree (Stamp c)) (X : K4) (j : Fin 4) :=
  Recovery.total s b (cap c) fun m i => load R c d j m i X

section
variable [BarkTheory] [PrismTheory] [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
  [ProfileTheory] [GenericTheory] [LoaderTheory]
  [RecipeTheory] [IntegrationTheory] [AmberTheory] [CargoTheory] [BookTheory]
  (W : R.Warm c w) (Q : Quiver s b)
include W Q

theorem final_cut : (R.stove c).Cut w (R.tree c).g :=
  (W.service Q).cut _ le_rfl

theorem final_plate (d) : Plate s R.row w 1 d (R.coal c 1 d) :=
  W.coal_plate (final_cut W Q) ..

variable (hd : d.size ≤ cap c) (wet : ¬ d.Dry)
include hd wet

theorem stitch_far (hx : X ∈ Far s) (m i) :
    R.coal c 1 d m i X = shadow R c d m (tone b m i) X := by
  have H := (W.service Q).ready hd
  let E := R.stove c
  change E.run (cap c) 1 d m i X - E.through 1 d m i X = _
  rw [H.final_fill hd, Engine.fill, stub R wet]
  simp only [E, Drive.stitch, no_token wet, false_and, ite_false, add_zero,
    Pi.add_apply, add_sub_cancel_left]
  have B := W.valid.laws.bound (lens s d)
    ((H.draft 1).tine W.row.width (hd.trans W.fit) m i)
  refine Eq.trans (b := E.draft (E.prior d) 1 d m i X) ?_ ?_
  · by_contra ne
    have M := W.valid.laws.toMapLaw
    exact far_core M hx (M.core_lane ((B.support _ (Ne.symm ne)).le.trans (by norm_num)))
  rw [Engine.draft, ite_eq_left rfl, Drive.chord_tone]
  change E.tide d m i X + E.tideCorrection d m i X = _
  rw [R.use_offer wet]
  congr 1
  split
  · rfl
  · by_contra ne
    exact ‹¬ SoftInk b m› (soft_far W ((W.lit Q hd wet).tine) hx ne).2

theorem melody (m) :
    Set.EqOn (roll s (R.coal c 1 d) m) (Soft.strikeChord s (shadow R c d m)) (Far s) := by
  intro Y hy
  have p := final_plate W Q d
  refine shift W.valid.laws.toMapLaw
    ((((LiftsOn.const m).pair (.pair .id (.const Y))).post p.lifts))
    (fun i ne => (p.tine W.row.width (hd.trans W.fit) m i).live
      (fun z => ne (congrFun z Y))) (stitch_far W Q hd wet hy m)

theorem settlement :
    ∃ leak, ∀ X : K4, X 2 = drip s → ∀ j,
      Soft.row (R.beacon c) (last R c d) X j =
        -deposit R c d X j + if j = 1 then leak else 0 := by
  have h := W.lit Q hd wet
  choose leak e using fun m => (h.lights m).equation
  refine ⟨integralZ (crowd b c) leak, fun X ex j => ?_⟩
  have hx := drip_far ex
  have row (m) : Soft.row (R.beacon c) (roll s (R.coal c 1 d) m) X j =
      -(∫ᶻ i, load R c d j m i X ∂s.beats) + if j = 1 then leak m else 0 := by
    rw [sound, triple_far W.valid.laws.toMapLaw (melody W Q hd wet m) hx,
      ← sound, ← integralZ_neg]
    unfold load
    rw [wished h ex]
    exact e m X ex j
  rw [row_ring W (final_plate W Q d) (hd.trans W.fit) hx, integralZ_congr (fun m _ => row m),
    integralZ_add, integralZ_neg]
  split
  · rfl
  · rw [integralZ_zero]
    rfl

end

/-! ### Change of barometer at a degree -/

open Series

section
omit [Request] [Design] [Forecast]

variable {σ : Type} [Finite σ]

def leaf (v : Three) : Sheet KC :=
  Sheet.insert ⟨v.1, v.2.1, v.2.2⟩

abbrev Fiber (σ : Type) := Sheet (Series σ KC)
abbrev Drop (σ : Type) := Matrix (Fin 4) (Fin 4) (Series σ KC)
abbrev cut (a : Fiber σ) (d : MI σ) := a.map (fun f => f d)

structure Sprout (G : Rest) (X : K4) (a : Fiber σ) : Prop where
  head : cut a 0 = spotBase G X
  lam {k} : k ≠ 0 → a.lam k = 0
  di {k} : k ≠ 0 → a.di k = 0
  base {k} : k ≠ 0 → a.base k = 0

theorem bar_eq (a : Fiber σ) (p : Drop σ) (j d) :
    a.barometer p j d =
      2 * ((mat a.den + mat p) * mat a.g) d 2 j := by
  rw [← Sheet.density_eq, Sheet.barometer, ← mat_add, ← mat_mul, two_mul, two_mul]
  rfl

variable {G : Rest} {a a' : Fiber σ} {p p' : Drop σ}
variable (st : (spotBase G X).Start)
variable (vac : EE.Spot.density (G.lam : KC) G.mu G.gc X = 0)
include st vac

theorem sprout_head (h : Sprout G X a) (hp : mat p 0 = 0) (u : σ) (j) :
    a.barometer p j 0 = 0 := by
  have e : Sheet.Step (MI.basis u) (spotBase G X) a a :=
    ⟨st.metric, st.inverse, st.volume, h.head, rfl, rfl, rfl, fun _ => rfl⟩
  have z : mat a.den 0 = 0 := (e.den (MI.basis_ne_zero _)).head.trans vac
  rw [bar_eq]
  simp [z, hp]

theorem response {n : MI σ} (hn : n ≠ 0) (f : MF)
    (h : Sprout G X a) (h' : Sprout G X a')
    (hp : mat p 0 = 0) (drops : ∀ k ≤ n, mat p k = mat p' k)
    (lower : ∀ k < n, cut a k = cut a' k)
    (first : cut a n = leaf (triple f X)) (last : cut a' n = leaf 0)
    (j) :
    a.barometer p j n - a'.barometer p' j n = Soft.row G f X j := by
  have head := h.head.trans h'.head.symm
  have e : Sheet.Step n (spotBase G X) a a' := {
    metric := st.metric
    inverse := st.inverse
    volume := st.volume
    head := h.head
    lam := by
      ext k : 1
      by_cases z : k = 0
      · rw [z]; exact congrArg (·.lam) head
      rw [h.lam z, h'.lam z]
    di := by
      ext k : 1
      by_cases z : k = 0
      · rw [z]; exact congrArg (·.di) head
      rw [h.di z, h'.di z]
    base := by
      ext k : 1
      by_cases z : k = 0
      · rw [z]; exact congrArg (·.base) head
      rw [h.base z, h'.base z]
    agree := lower _ }
  have den : Change n (mat a.den) (mat a'.den) 0 (G.L f X) := by
    have t := e.den hn
    refine ⟨t.agree, t.head.trans vac, t.diff.trans ?_⟩

    change (spotBase G X).lin ((cut a n).g - (cut a' n).g)
      ((cut a n).dg - (cut a' n).dg) ((cut a n).ddg - (cut a' n).ddg) = _
    rw [first, last]
    change (spotBase G X).lin (_ - 0) (_ - 0) (_ - 0) = _
    rw [sub_zero, sub_zero, sub_zero]
    rfl
  have g : Change n (mat a.g) (mat a'.g) (G.gc X) (mat a.g n - mat a'.g n) :=
    ⟨fun _ hk => congrArg (·.g) (lower _ hk), congrArg (·.g) h.head, rfl⟩
  have l : Change n (mat p) (mat p') 0 0 :=
    ⟨fun _ hk => drops _ (le_of_lt hk), hp, sub_eq_zero.mpr (drops n le_rfl)⟩
  have r := ((den.add l).mul hn g).diff
  rw [add_zero, zero_mul, add_zero, zero_add] at r
  rw [Soft.row, bar_eq, bar_eq, ← mul_sub, ← Matrix.sub_apply, r]

end

/-! ### Opening spectral tables at dial zero -/

open Fire

abbrev bark (R : Drive s b) (c : Chamber) (f : Data c b) (X : K4) : Fiber (Tag (Stamp c)) :=
  ((R.lamp c f).encode s).atDials X 0

abbrev sap (s : Stage) (c : Chamber) (p : Data c b) (X : K4) : Drop (Tag (Stamp c)) :=
  ((Drive.gas c p).map (send s)).map (mapRing (Sheet.sample X 0))

theorem origin [GenericTheory] {k n : ℕ} {F : Cellar b} (hk : k ≤ n) (hn : n ≤ s.shelves)
    (h : Stocked s b k F) (X : K4) :
    spool s b F 0 X = Recovery.total s b n (fun m i => F m i X) := by
  unfold spool Ghost.synth Recovery.total
  simp [trill, Ghost.ph]
  refine Ink.limit_countZ hn
    (LiftsOn.integralZ_finite
      ((LiftsOn.id.fst.pair (LiftsOn.id.snd.pair (.const X))).post h.lifts))
    (fun m _ hm => ?_)
  have z : F m = 0 := by_contra fun ne => hm.not_ge ((h.card ne).trans hk)
  simp [z]

omit [Request] [Design] [Forecast] in
theorem leaf_zero {r} (h : Glance r) : r (leaf 0) = 0 := by
  cases h <;> rfl

theorem read_total {r} (h : Glance r) (f : Ink b.Wave → Beat → Three) (n) :
    r (leaf (Recovery.total s b n f)) =
      Recovery.total s b n (fun m i => r (leaf (f m i))) := by
  cases h <;>
    simp only [leaf, Sheet.insert, Recovery.total, oz, integralZ_apply, fst_integralZ, snd_integralZ,
      integralZ_zero]

theorem internal_zero (R : Drive s b) (f : Data c b) (r)
    (hr : ∀ v : Three, r (leaf v) = 0) (z : d ≠ 0) :
    spool s b (ray R c f r d) 0 X = 0 := by
  have eq : ray R c f r d = 0 := by
    funext m
    rw [ray, ite_eq_right z]
    split
    · rfl
    funext i Y
    exact hr (triple (f 1 d m i) Y)
  rw [eq, spool_zero]; rfl

theorem bark_dry (R : Drive s b) (f : Data c b) (dry : d.Dry) (hz : d ≠ 0) :
    cut (bark R c f X) d = leaf 0 := by
  refine Glance.map (u := ray R c f) _ (fun F => spool s b (F d) 0 X) ?_
  intro r hr
  have z : ray R c f r d = 0 :=
    funext fun m => by simp [ray, dry, hz]
  rw [z, spool_zero, leaf_zero hr]
  rfl

section
variable [ProfileTheory] [ArcTheory] [ElemTheory] [TransferTheory]
  [FilterTheory] [LoaderTheory] [GenericTheory] [BarkTheory]

theorem bark_sprout (W : R.Warm c w) (f) (X) :
    Sprout (R.beacon c) X (bark R c f X) where
  head := by
    have h := lamp_sample W f X 0
    have z : forward s (0 : Dials).2 = 0 := by
      funext j; fin_cases j <;> simp [forward, shift4]
    rw [z, add_zero] at h
    exact h
  lam := internal_zero R f (·.lam) (fun _ => rfl)
  di := internal_zero R f (·.di) (fun _ => rfl)
  base := internal_zero R f (·.base) (fun _ => rfl)

variable {f p : Data c b} (H : Fuel R w c f p)

include H in
theorem bark_wet [PrismTheory] [IntegrationTheory]
    (hd : d.size ≤ cap c) (wet : ¬ d.Dry) (hx : X ∈ Far s) :
    cut (bark R c f X) d = leaf (triple (R.ringOut c f d) X) := by
  refine Glance.map (u := ray R c f) _ (fun F => spool s b (F d) 0 X) ?_
  intro r hr
  rw [triple_ring H.warm (H.first d) (hd.trans H.warm.fit) hx, read_total hr,
    origin hd H.warm.fit (H.tint_ray hr d).toStocked]
  have z : d ≠ 0 := by rintro rfl; simp at wet
  refine Recovery.total_congr fun m _ i _ => ?_
  rw [ray, ite_eq_right z, ite_eq_right wet]
  rfl

end

omit [Zoom] [Request] [Design] [Forecast] in
theorem recode_bar {σ A B : Type} [Finite σ] [CommRing A] [CommRing B]
    [Algebra ℚ A] [Algebra ℚ B] (φ : A →+* B) (a : Sheet (Series σ A)) (p j) :
    mapRing φ (a.barometer p j) =
      (a.recode φ).barometer (p.map (mapRing φ)) j := by
  have h : a.density.map (mapRing φ) = (a.recode φ).density := by
    rw [Sheet.density_eq, Sheet.density_eq]
    exact Sheet.recode_den ..
  rw [Sheet.barometer, map_mul, map_ofNat, RingHom.map_matrix_mul,
    Matrix.map_add _ (_root_.map_add (mapRing φ)), h]
  rfl

theorem dial (R : Drive s b) (c : Chamber) (f p j X d) :
    R.reading c f p j d 0 X =
      (bark R c f X).barometer (sap s c p X) j d :=
  congrArg (fun z : Series _ KC => z d) (recode_bar (Sheet.sample X 0) _ _ j)

section
variable [ProfileTheory] [ArcTheory] [ElemTheory] [TransferTheory]
  [FilterTheory] [LoaderTheory] [GenericTheory] [BarkTheory]
variable {f p : Data c b} (H : Fuel R w c f p)
include H

theorem sap_val [PrismTheory] (hd : d.size ≤ cap c) (hx : X ∈ Far s) :
    mat (sap s c p X) d = R.ringOut c p d X := by
  have hz := hd.trans H.warm.fit
  rw [ring_far H.warm (H.second d hd) hz hx]
  ext j k : 1
  change spool s b (Drive.gas c p j k d) 0 X = _
  rw [origin hd H.warm.fit (H.flare.gas j k d hz)]
  simp only [roll, oz, Drive.gas, cord, Matrix.of_apply, ite_eq_left hd]
  rfl

theorem payment [RecipeTheory] [IntegrationTheory] (hd : d.size ≤ cap c) (X j) :
    (bark R c f X).barometer (sap s c p X) j d =
      Recovery.total s b (cap c) (fun m i => R.gaugeMeter c f p j d m i X) := by
  have h := (H.ship_color j).1 d (hd.trans H.warm.fit)
  rw [← dial, ← h.spool]
  exact origin hd H.warm.fit h.stocked X

end

/-! ### Final comparison -/

abbrev actual (R : Drive s b) (c : Chamber) := R.flame c (R.coal c)
abbrev sludge (R : Drive s b) (c : Chamber) := R.sparks c (R.fuelLoad c)

theorem actual_sprout (R : Drive s b) (c : Chamber) (X) :
    Sprout (R.beacon c) X (actual R c X) where
  head := (R.flame_coef ..).trans (ite_eq_left rfl)
  lam z := congrArg (·.lam) ((R.flame_coef ..).trans (ite_eq_right z))
  di z := congrArg (·.di) ((R.flame_coef ..).trans (ite_eq_right z))
  base z := congrArg (·.base) ((R.flame_coef ..).trans (ite_eq_right z))

theorem actual_val (R : Drive s b) (z : d ≠ 0) :
    cut (actual R c X) d = leaf (triple (last R c d) X) :=
  (R.flame_coef ..).trans (ite_eq_right z)

abbrev interim (R : Drive s b) (c : Chamber) (d : Degree (Stamp c)) :=
  bark R c (R.soFar c d)

abbrev topUp (R : Drive s b) (c : Chamber) (d : Degree (Stamp c)) :=
  sap s c (R.poured c d)

theorem mute (R : Drive s b) (c : Chamber) {p d} (hp : p 1 d = 0) :
    R.ringOut c p d = 0 := by
  unfold Drive.ringOut
  rw [hp]
  exact funext fun _ => Recovery.hoist_zero ..

theorem lower (R : Drive s b) (hd : d.size ≤ cap c) (k) (hk : k < d) (e) :
    R.coal c e k = R.soFar c d e k :=
  congrArg (· - R.through e k) ((R.stove c).final_vs_prior hd e k hk)

variable [BarkTheory] [PrismTheory] [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
  [ProfileTheory] [GenericTheory] [LoaderTheory]
  [RecipeTheory] [IntegrationTheory] [AmberTheory] [CargoTheory] [BookTheory]
  (W : R.Warm c w) (Q : Quiver s b)
include W Q

theorem shadow_fuel (hd : d.size ≤ cap c) :
    Fuel R w c (R.soFar c d) (R.poured c d) :=
  W.fuel ((W.service Q).prior_cut hd)

theorem dry_zero (dry : d.Dry) (hx : X ∈ Far s) :
    triple (last R c d) X = 0 := by
  rw [← triple_zero X]
  refine triple_far W.valid.laws.toMapLaw ?_ hx
  intro Y hy
  change Recovery.hoist s _ _ _ _ = 0
  rw [← Recovery.hoist_zero s (cap c) R.speed Y]
  refine Recovery.hoist_congr (fun m _ i _ => ?_)
  by_contra ne
  exact hy (gap_nesting (radius_dry s dry _).1 ((final_cut W Q).short 1 d m i |>.gap ne))

theorem hp (X) :
    mat (sludge R c X) 0 = 0 := by
  change R.ringOut c (R.fuelLoad c) 0 X = 0
  rw [mute R c ((W.fuel (final_cut W Q)).dry _ (by simp) (by simp))]; rfl

theorem drops (hd : d.size ≤ cap c) (hx : X ∈ Far s) (k) (hk : k ≤ d) :
    mat (sludge R c X) k = mat (topUp R c d X) k := by
  have e : R.fuelLoad c 1 k = R.poured c d 1 k :=
    R.spill_causal (fun l hl => lower R hd l (hl.trans_le hk)) 1
  rw [topUp, sap_val (shadow_fuel W Q hd) ((MI.size_mono hk).trans hd) hx]
  exact congrArg (fun f => Recovery.hoist s _ R.speed f X) e

theorem slices (hd : d.size ≤ cap c) (hx : X ∈ Far s) (k) (hk : k < d) :
    cut (actual R c X) k = cut (interim R c d X) k := by
  by_cases hz : k = 0
  · rw [hz, interim, (actual_sprout ..).head, (bark_sprout W _ _).head]
  rw [actual_val R hz, interim]
  by_cases dry : k.Dry
  · rw [dry_zero W Q dry hx, bark_dry R _ dry hz]
  rw [bark_wet (shadow_fuel W Q hd) ((MI.size_mono hk.le).trans hd) dry hx, last,
    Drive.ringOut, Drive.ringOut, lower R hd k hk]

theorem zero_here (hd : d.size ≤ cap c) (hx : X ∈ Far s) (hz : d ≠ 0) :
    cut (interim R c d X) d = leaf 0 := by
  by_cases dry : d.Dry
  · exact bark_dry R _ dry hz
  rw [interim, bark_wet (shadow_fuel W Q hd) hd dry hx,
    mute R _ (blank R dry _), triple_zero]

theorem dry_deposit (hd : d.size ≤ cap c) (dry : d.Dry) (hz : d ≠ 0) (X j) :
    deposit R c d X j = 0 := by
  have z (m i) : load R c d j m i = 0 := by
    by_contra ne
    exact hz ((((shadow_fuel W Q hd).meter (hd.trans W.fit) j).bit m i).support ne |>.wet dry)
  simp [deposit, z]

theorem reading (hd : d.size ≤ cap c) (hz : d ≠ 0) (ex : X 2 = drip s) (j) :
    (actual R c X).barometer (sludge R c X) j d - deposit R c d X j =
      Soft.row (R.beacon c) (last R c d) X j := by
  have e : (interim R c d X).barometer (topUp R c d X) j d = deposit R c d X j :=
    payment (shadow_fuel W Q hd) hd X j
  rw [← e]
  have hx := drip_far ex
  exact response (burns W X) (W.alive.fieldLive.density_zero (W.still_water ex))
    hz _ (actual_sprout ..) (bark_sprout W ..)
    (hp W Q X) (drops W Q hd hx) (slices W Q hd hx) (actual_val R hz)
    (zero_here W Q hd hx hz) j

theorem glow : R.Glow c (R.coal c) (R.fuelLoad c) := by
  intro d hd
  by_cases hz : d = 0
  · subst d
    refine ⟨0, fun X ex j => ?_⟩
    rw [ite_self]
    exact sprout_head (burns W X) (W.alive.fieldLive.density_zero (W.still_water ex))
      (actual_sprout ..) (hp W Q X) (.inl .thru) j
  by_cases dry : d.Dry
  · refine ⟨0, fun X ex j => ?_⟩
    rw [ite_self]
    have r := reading W Q hd hz ex j
    rw [dry_deposit W Q hd dry hz, sub_zero, sound,
      dry_zero W Q dry (drip_far ex), map_zero] at r
    exact r
  obtain ⟨leak, h⟩ := settlement W Q hd dry
  refine ⟨leak, fun X ex j => ?_⟩
  have r := reading W Q hd hz ex j
  rw [h X ex, add_comm, ← sub_eq_add_neg] at r
  exact sub_left_inj.mp r

end Radiance

end

/-! ## Part 2. Warm solver: covariances and completion -/

section

open ZoomCalc
open scoped ZoomCalc.Tablet FastAdd ComplexConjugate

variable [Zoom] [Request] [Design] [Forecast]

open Classical Fire Flame
set_option synthInstance.maxSize 1000

namespace Turner

variable {s : Stage} {b : Book} {c : Chamber} {R R' : Drive s b}
  (t : Hue (Stamp c) b)
variable {w : ℝ} {m : Ink b.Wave} {d : Degree (Stamp c)}

/-! ### Barometer -/

def paint (m : Ink b.Wave) : KC →ₗ[K] KC where
  toFun := t.act m
  map_add' x y := by cases t <;> simp [Hue.act, mul_add]
  map_smul' r x := by cases t <;> simp [Hue.act]; simp [Algebra.smul_def]

theorem no_ink (m) : t.ink m = 0 ↔ m = 0 := by
  rw [← Hue.map_atom]
  simp [-Hue.map_atom]

theorem light (s : Stage) (g : K4 → KC) (i X) :
    Drive.light s b g (t.note i) X = t.act 0 (Drive.light s b g i X) := by
  cases t
  · exact avg_conj _ _ _
  · simp [Hue.act, Hue.note]

theorem color [ArcTheory] [TransferTheory] [FilterTheory]
    {r} {f g : MF} (h : Glance r) (u : UniformZ w f) (e : ∀ X j k, g X j k = t.act m (f X j k)) (X) :
    r (.insert (spotJet g X)) = t.act m (r (.insert (spotJet f X))) := by
  have D (j : Fin 4) {f g : K4 → KC} (p : UniformZ w f) (h : ∀ X, g X = t.act m (f X)) (X) :
      Cal.D j g X = t.act m (Cal.D j f X) := by
    rw [show g = _ from funext h]
    exact (p.holAt X).difZ_linear (paint t m) _
  cases h
  · exact e ..
  · exact D _ (u.entry _ _) (fun _ => e ..) X
  · exact D _ ((u.entry _ _).difZ_dir _) (D _ (u.entry _ _) (fun _ => e ..)) X
  all_goals exact (paint t m).map_zero.symm

variable {t}

theorem spectrum [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
    [ProfileTheory] [BarkTheory] [LoaderTheory] [GenericTheory]
    [RecipeTheory] [NatureTheory]
    (ht : t.Works) {f p f' p'}
    (h : Fuel R w c f p) (h' : Fuel R' w c f' p') (e : R.G = R'.G)
    (hf : t.HoldsTo (cap c) f f') (hp : t.HoldsTo (cap c) p p') (j) :
    t.Paired (cap c) (R.gaugeMeter c f p j) (R'.gaugeMeter c f' p' j) := by
  let r : Route s (Stamp c) (Stamp c) b b :=
    ⟨ht.face, _, t.atom, _, h.stage, t.atom_inj, NatureTheory.customs h.stage h.warm.fit ht⟩
  have go {n u v} : r.Trades n u v ↔ t.Paired (cap c) u v := by
    unfold Route.Trades
    dsimp only [r]
    simp only [Hue.map_atom]
    rfl
  refine go.mp (r.meter h.flare h'.flare r.zero ?_ ?_ j)
  · refine Glance.pairs (u := ray R c f) (v := ray R' c f') ?_
    intro a ha
    refine go.mpr (fun d hd m i X => ?_)
    have q : t.index d = 0 ↔ d = 0 := by
      nth_rw 1 [← t.index_zero]
      exact ht.involutive.injective.eq_iff
    simp only [ray, q, no_ink, ht.dry]

    split
    · split
      · subst m
        unfold bulb Drive.beacon
        rw [← e]
        exact light ..
      · exact (paint t m).map_zero.symm
    · split
      · exact (paint t m).map_zero.symm
      · exact color t ha ((h.first d).uniform m i) (hf 1 d hd m i) X
  · intro a b'
    refine go.mpr (fun d hd m i X => ?_)
    simp only [Drive.gas, cord, Matrix.of_apply, ht.size, ite_eq_left hd]
    exact hp 1 d hd m i X a b'

/-! ### Settle -/

def Duet (t : Hue (Stamp c) b) (m : Ink b.Wave) (f g : Soft.Chord) :=
  ∀ l X j k, g (t.note l) X j k = t.act m (f l X j k)

theorem settle {h h' f f' G η x g u v op}
    (spec : Soft.SettleSpec s G η x g u v op)
    (input : Soft.SettleIn s x h f)
    (chord : Duet t m h h') (wish : ∀ l a j, f' (t.note l) a j = t.act m (f l a j)) :
    Duet t m (op h f) (op h' f') := by
  cases t with
  | mirror p =>
    have left : h' = Soft.conjChord h := by
      funext l X
      ext j k : 1
      simpa only [Hue.note, neg_neg] using! chord (-l) X j k
    have right : f' = Soft.conjSeal f := by
      funext l a j
      simpa only [Hue.note, neg_neg] using! wish (-l) a j
    rw [left, right, spec.conjugate input]
    intro l X j k
    rw [Soft.conjChord, Hue.note, neg_neg]
    rfl
  | dye a =>
    let z := (m.map a).prod
    have left : h' = z • h :=
      funext fun l => funext fun X => Matrix.ext (chord l X)
    have right : f' = z • f := funext fun l => funext fun v => funext (wish l v)
    rw [left, right, spec.smul _ input]
    exact fun _ _ _ _ => rfl

theorem tail [PrismTheory] {f f' p p' v v'}
    (h : R.WickIn w c f p d v) (ht : t.Works) (e : R.G = R'.G)
    (sea : t.Plates v v')
    (meter : ∀ j m i X, R'.gaugeMeter c f' p' j (t.index d) (t.ink m) (t.note i) X =
      t.act m (R.gaugeMeter c f p j d m i X)) :
    t.Plates (R.wick c f p d v) (R'.wick c f' p' (t.index d) v') := by
  intro m i X j k
  have tone' (i) : t.note (tone b m i) = tone b (t.ink m) (t.note i) := by
    cases t
    · exact (h.valid.laws.tone_flip m i).symm
    · rfl
  have soft : SoftInk b (t.ink m) ↔ SoftInk b m := by
    cases t
    · exact Prism.softInk_flip
    · rfl
  simp only [Drive.wick, ht.dry, ite_eq_right h.wet, Drive.lit, ht.lens, ← e, ← tone']
  refine settle (t := t) (m := m) h.spec (h.input m) ?_ ?_ _ _ _ _
  · intro l Y a b'
    obtain ⟨i, rfl⟩ := Drive.tone_rep b m l
    rw [tone', Drive.chord_tone, Drive.chord_tone, soft]
    split
    · exact sea ..
    · exact (paint t m).map_zero.symm
  · intro l a j
    obtain ⟨i, rfl⟩ := Drive.tone_rep b m l
    rw [tone', Drive.wish_tone, Drive.wish_tone]
    simp only [meter]
    exact (map_neg (paint t m) _).symm

/-! ### Through entries -/

theorem mirror_ok (W : R.Warm c w) : (Warm.mir c (b := b)).Works := by
  obtain ⟨_, _, ticket⟩ := W.ticket
  exact ticket.blank.flipStamp_twice

theorem mirror_through (W : R.Warm c w) (real : R.row.Real) :
    (Warm.mir c).Holds R.through R.through := by
  let t : Hue (Stamp c) b := Warm.mir c
  have ok : t.Works := mirror_ok W
  intro e d m i X j k
  change R.through e (t.index d) (t.ink m) (-i) X j k = conj _
  have eq : (t.index d = 0 ↔ d = 0) := by
    nth_rw 1 [← t.index_zero]
    exact ok.involutive.injective.eq_iff
  have tok (u) : t.index d = Degree.ofToken u ↔ d = Degree.ofToken u := by
    nth_rw 1 [← t.index_token u]
    exact ok.involutive.injective.eq_iff
  simp only [Drive.through, Pi.add_apply, Matrix.add_apply, map_add,
    Drive.constant_def, Drive.active_def, Drive.exterior, eq, tok, no_ink, neg_eq_zero]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_ <;> split
  · exact (KC.conj_ofK _).symm
  · simp
  · exact congrArg (fun r => r.reset X j k) real.symm
  · simp
  · simpa only [Row.conjugate, neg_neg] using!
      congrArg (fun r => r.thru e (-i) X j k) real.symm
  · simp

theorem dye_through (R : Drive s b) (c : Chamber) (a : Atom b → KC) :
    (Hue.dye a (σ := Stamp c)).Holds R.through (R.dye a).through := by
  intro e d m i X j k
  change R.through e d m i X j k = (m.map a).prod * _
  by_cases hm : m = 0
  · subst m; simp
  · rw [R.through_nonempty e d hm]
    simp

theorem coal (e : t.Holds R.through R'.through) {g g'} (h : t.Holds g g') :
    t.Holds (R.coalOf g) (R'.coalOf g') := by
  intro s d m i X j k
  simp only [Drive.coalOf, Pi.sub_apply, Matrix.sub_apply, h s d m i, e s d m i]
  exact (map_sub (paint t m) _ _).symm

theorem coal_to (e : t.Holds R.through R'.through) {g g'} (h : t.Holds g g') :
    t.HoldsTo (cap c) (R.coalOf g) (R'.coalOf g') :=
  fun s d _ => coal e h s d

theorem warm_dye [NatureTheory] (W : R.Warm c w) {a} (ha : Lifts a) :
    (R.dye a).Warm c w := by
  let k : Scale b := ⟨a, fun _ => 1, 1, 1, 1⟩
  have e : k.act R.row = (R.dye a).row := by
    simp [Scale.act, k, Drive.dye, Row.dye]
  have h := (NatureTheory.actions W.stage W.book).scale W.row k ha
  rw [e] at h
  exact ⟨⟨W.toValid, h⟩, W.speed, W.ticket, W.loader⟩

abbrev Plays (t : Hue (Stamp c) b) (R R' : Drive s b) (k : ℕ) :=
  let E := R.stove c
  let E' := R'.stove c
  Amber.Plays s c t (E.load (E.run k)) (E.ward (E.run k))
    (E'.load (E'.run k)) (E'.ward (E'.run k))

variable [BarkTheory] [PrismTheory] [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
  [ProfileTheory] [GenericTheory] [LoaderTheory]
  [RecipeTheory] [IntegrationTheory] [AmberTheory] [CargoTheory] [BookTheory] [NatureTheory]
  (W : R.Warm c w) (Q : Quiver s b)
include W Q

theorem hook (W' : R'.Warm c w) (ht : t.Works) (e : R.G = R'.G)
    (thru : t.Holds R.through R'.through)
    (plays : ∀ k ≤ cap c, t.Holds ((R.stove c).run k) ((R'.stove c).run k) →
      Plays t R R' k) :
    t.Hook (R.stove c) (R'.stove c) (cap c) where
  load k hk h := (plays k hk h).spill
  ward h := (plays _ le_rfl h).rotor
  mop d hd := by
    dsimp only
    intro h _ _ p sea
    have hd' : (t.index d).size ≤ cap c := by rwa [ht.size]
    by_cases dry : d.Dry
    · rw [((W.service Q).ready hd).pier.mop_dry dry,
        ((W'.service Q).ready hd').pier.mop_dry ((ht.dry d).mpr dry)]
      exact fun m _ _ _ _ => (paint t m).map_zero.symm
    exact tail (W.lit Q hd dry) ht e sea (fun j =>
      spectrum ht (Radiance.shadow_fuel W Q hd) (Radiance.shadow_fuel W' Q hd')
        e (coal_to thru h) p j d hd)

omit [NatureTheory] in
theorem built : (R.stove c).Built w (cap c) :=
  (W.service Q).built Q.fuse

theorem reflecting (real : R.row.Real) :
    (Warm.mir c).Holds (R.coal c) (R.coal c) ∧
      ∀ d m i, d.size ≤ cap c →
        Mirror s (R.tree c) (R.tree c) d ((Warm.mir c (b := b)).index d) m i := by
  have o := mirror_ok W
  have thru := mirror_through W real
  have play := hook W Q W o rfl thru (fun k hk h =>
    (W.amber ((W.service Q).cut k hk)).mirror (coal_to thru h))
  have b := built W Q
  obtain ⟨e, m⟩ := (NatureTheory.twists b).mirror c.silent.flipStamp o b rfl real.symm play
  exact ⟨coal thru e, m⟩

theorem natural : Warm.Natural R c w where
  real h := (reflecting W Q h).1
  mirror h := (reflecting W Q h).2
  dye_valid := warm_dye W
  dye a ha := by
    have W' := warm_dye W ha
    have thru := dye_through R c a
    refine (NatureTheory.twists (built W Q)).dye a ha (built W' Q) rfl rfl
      (hook W Q W' ha rfl thru ?_)
    exact fun k hk h => (W.amber ((W.service Q).cut k hk)).dye a
      (W'.bundle ((W'.service Q).cut k hk)) ha (coal_to thru h)
  dry := (NatureTheory.twists (built W Q)).dry

theorem done [Soft.Edge] [PaletteTheory] : Warm.Warrant R c w where
  toVault := (W.service Q).vault Q.fuse
  bundle := W.bundle (Radiance.final_cut W Q)
  amber := W.amber (Radiance.final_cut W Q)
  toNatural := natural W Q
  toWallet := PaletteTheory.warm (W.wax Q) W
  glow := Radiance.glow W Q
  story := W.story Q

end Turner

/-! ## Part 3. Providers for Raw -/

private theorem prepare [BarkTheory]
    (s : Stage) (b : Book) (hs : s.Valid) (hb : b.Valid s) : Quiver s b where
  split h := (hb.bark hs).vec.mp h
  fuse := fun h => (hb.bark hs).vec.mpr h

variable [PrismTheory] [CargoTheory] [∀ [Zoom], RecipeTheory] [BarkTheory]
  [BookTheory] [GenericTheory] [IntegrationTheory] [ArcTheory] [ElemTheory] [ProfileTheory]

omit [Zoom] in
theorem makeVaultTheory : VaultTheory where
  built v := v.kiln_service.built (prepare _ _ v.stage v.book).fuse

variable [TransferTheory] [FilterTheory] [NatureTheory] [PaletteTheory] [Soft.Edge]

omit [Zoom] in
theorem makeColdTheory [WF.GroceryTheory] [PlaneTheory] [Soft.Brief] [Soft.Pins] :
    ColdTheory where
  handbook := cold_handbook
  sound {_ s b π r w} h v :=
    let ok : (Drive.mk π r).Valid w := ⟨h, v⟩
    let Q := prepare s b h.stage h.book
    let V := ok.kiln_service.vault Q.fuse
    let ice : Palette.Ice s b := ⟨panel .., fun hv => hv.kiln_service.cache Q.fuse⟩
    { toVault := V
      angle := ok.angle V
      toWallet := PaletteTheory.cold ice ok
      natural := NatureTheory.natural h v }

omit [Zoom] in
theorem makePodTheory [LoaderTheory] [AmberTheory] :
    PodTheory where
  warrant W := Turner.done W (prepare _ _ W.stage W.book)
  thru := thru_pledge

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.Pod.makeVaultTheory
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.Pod.makeColdTheory
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.Pod.makePodTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod
