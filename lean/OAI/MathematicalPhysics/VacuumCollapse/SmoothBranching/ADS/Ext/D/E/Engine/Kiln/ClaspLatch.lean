module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.ClaspCodec

/-!
# Clasp laws

The packet cabin is closed under the calculus on its channels, with
point costs, and works jointly in liftable families, commuting with
table sums. There is also a companion codec with compact transactions.
The assembly contract is separate, to avoid dragging high level
hypotheses into the proofs of these facts.

`Clasp` is for use in all positive stages of a given calendar;
`Latch` for use at one fixed stage. Basic linearity lemmas do not need
a stage.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open ZoomCalc Place Aurora
open scoped Classical ZoomCalc.Tablet

variable [Request] [Design] [Forecast] [E.Size] [Place.Socket] [Zoom]

variable {b : Book} (o : Office b) (e : Age)

def handle : ℝ := 10000*o.wide

structure Stop (L : Packet b.page → Packet b.page) : Prop where
  closed {f} : Cabin o e f → Cabin o e (L f)
  met {f} : Cabin o e f → f.Met (o.hearth e) → (L f).Met (o.hearth e)
  here {f X q} : Cabin o e f → Here X q f → Here X (q - handle o) (L f)
  lift {σ R : Type} [Reps σ R] [Tabular σ] {f : σ → Packet b.page} :
    (∀ t, Cabin o e (f t)) → LiftsPacket f → LiftsPacket (L ∘ f)
  tab {σ R : Type} [Reps σ R] [Tabular σ] {f : σ → Packet b.page} :
    (∀ t, Cabin o e (f t)) → LiftsPacket f → L (packetSum f) = packetSum (L ∘ f)

/-- Scalar mask criterion on occupied poses. -/
structure Mask (f : Packet b.page) (g : K4 → KC) : Prop where
  lift : Lifts g
  move {v v' φ} : Dance b v v' φ → ∀ {d : PixelSite} {l}, CartInt l → d.1 = v →
    f.seats d l ≠ 0 → g (φ.pos d.2.2) = g d.2.2
  arc {v ξ p} : (e.showing o.toJar).Pose v ξ p → ∀ {t}, t ∈ delta →
    ∀ {l}, CartInt l → f.seats (o.toJar.field (v t) (ξ t) (p t)) l ≠ 0 →
    Arc (fun u => g (b.ann.pocketChart (p u)))

/-- Collect just the positive offsets. -/
def cents (f : Packet b.page) (ζ : b.vault.set) : Packet b.page :=
  if 0 < ζ.val.val then tone o ζ.val.val f else 0

/-- Laws at one valid age. -/
structure Latch : Prop where
  valid : e.Valid b
  channel_neg (u : Code b.page K) : channel (-u) = channel u
  late : e.stage = .late
  zero : Cabin o e 0
  add {f g} : Cabin o e f → Cabin o e g → Cabin o e (f + g)
  smul {f} : Cabin o e f → ∀ z : KC, Cabin o e (z • f)
  tab {σ R : Type} [Reps σ R] [Tabular σ] {f : σ → Packet b.page} :
    (∀ t, Cabin o e (f t)) → LiftsPacket f → Cabin o e (packetSum f)
  out_tab {σ R : Type} [Reps σ R] [Tabular σ] {f : σ → Packet b.page} :
    (∀ t, Cabin o e (f t)) → LiftsPacket f → ∀ d l,
    (packetSum f).seats d l = ∫ᶻ t, (f t).seats d l ∂tabZ σ
  closed {f : ℕ → Packet b.page} {g} : (∀ i, Cabin o e (f i)) → Convs f g → Cabin o e g

  /-- At d, the permitted seat formulas suffice on lattice. -/
  out_keep {f} : Cabin o e f → ∀ k d {l}, CartInt l →
    (keep k f).seats d l = if channel l.1 ∈ k then f.seats d l else 0
  out_pick {f} : Cabin o e f → ∀ l' d {l}, CartInt l →
    (pick l' f).seats d l = if l = l' then f.seats d l else 0
  out_tt {f} : Cabin o e f → ∀ d {l}, CartInt l →
    (tt o f).seats d l = fig o false d.2.2 l.1 (f.seats d l)
  out_pay {f} : Cabin o e f → ∀ d {l}, CartInt l →
    (pay o f).seats d l = fig o true d.2.2 l.1 (f.seats d l)
  out_tone {f} : Cabin o e f → ∀ {ζ}, IntK ζ → ∀ d {l}, CartInt l →
    (tone o ζ f).seats d l = pitch o ζ f.seats d l
  out_center {f} : Cabin o e f → ∀ d {l}, CartInt l →
    (center f).seats d l =
      if l = 0 then (∫ᶻ θ, f.seats (d.1, θ, d.2.2) 0 ∂unitZ) else 0
  ext {f g} : Cabin o e f → Cabin o e g →
    (∀ d, ∀ l, CartInt l → f.seats d l = g.seats d l) → f = g
  here_seat {f} : Cabin o e f → ∀ X q, Here X q f →
    ∀ a θ l, Price q (f.seats (a, θ, X) l)
  here {f} : Cabin o e f → ∀ X q,
    (∀ a θ l, CartInt l → Price q (f.seats (a, θ, X) l)) → Here X (q - handle o) f
  center_center {f} : Cabin o e f → center (center f) = center f
  out_companion {f} : Cabin o e f → ∀ d l, (companion f).seats d l = (f.seats d (-l)).map star
  pure_tone {f} : Cabin o e f → ∀ {ζ}, IntK ζ → PureTone o (tone o ζ f) ζ
  tone_of {f} : Cabin o e f → ∀ {ζ}, IntK ζ → PureTone o f ζ →
    ∀ {η}, IntK η → tone o η f = if η = ζ then keep .ret f else 0
  clock_keep {f} : Cabin o e f → ∀ k a {w}, CartInt w → ∀ X,
    Clock.mode (keep k f a) w X =
      if channel (eh w) ∈ k then Clock.mode (f a) w X else 0
  clock_tt {f} : Cabin o e f → ∀ a {w}, CartInt w → ∀ X,
    Clock.mode (tt o f a) w X = fig o false X (eh w) (Clock.mode (f a) w X)
  clock_pay {f} : Cabin o e f → ∀ a {w}, CartInt w → ∀ X,
    Clock.mode (pay o f a) w X = fig o true X (eh w) (Clock.mode (f a) w X)
  clock_tone {f} : Cabin o e f → ∀ {ζ}, IntK ζ → ∀ a {w}, CartInt w → ∀ X,
    Clock.mode (tone o ζ f a) w X =
      if channel (eh w) ∈ Kin.ret then
        fourierCoeffZ (fun t => Clock.mode (f (a + Pi.single 1 (2*K.pi/b.mz*t))) w X)
          (coin o X (eh w) / b.mz + ζ)
      else 0

  base_shift {f} : Cabin o e f → keep .core f = f → ∀ ζ, PureTone o f ζ ↔
    ∀ a w X z, f a (w, (Rotate.Iso.az 0 z).pos X) =
      KC.phase ((ζ * b.mz)*z) • (Rotate.Iso.az 0 z).mat (f a (w, X))

  tt_tt {f} : Cabin o e f → tt o (tt o f) = tt o f
  tt_pay {f} : Cabin o e f → tt o (pay o f) = pay o f
  met_center {f} : Cabin o e f → (center f).Met (o.hearth e)
  met_tt {f} : Cabin o e f → tt o f = f → keep .core f = 0 → f.Met (o.hearth e)

  tt_companion {f} : Cabin o e f → tt o (companion f) = companion (tt o f)
  pay_companion {f} : Cabin o e f → pay o (companion f) = companion (pay o f)
  tone_companion {f} : Cabin o e f → ∀ {ζ}, IntK ζ →
    tone o ζ (companion f) = companion (tone o (-ζ) f)
  tt_tone {f} : Cabin o e f → ∀ {ζ}, IntK ζ → tt o (tone o ζ f) = tone o ζ (tt o f)
  pay_tone {f} : Cabin o e f → ∀ {ζ}, IntK ζ → pay o (tone o ζ f) = tone o ζ (pay o f)
  center_tone {f} : Cabin o e f → ∀ {ζ}, IntK ζ → center (tone o ζ f) = tone o ζ (center f)

  lift_pick {σ R : Type} [Reps σ R] [Tabular σ]
    {l : σ → Label b.page} {f : σ → Packet b.page} :
    (∀ t, CartInt (l t)) → Lifts l → (∀ t, Cabin o e (f t)) → LiftsPacket f →
      LiftsPacket (fun t => pick (l t) (f t))
  lift_tone {σ R : Type} [Reps σ R] [Tabular σ]
    {ζ : σ → K} {f : σ → Packet b.page} :
    (∀ t, IntK (ζ t)) → Lifts ζ → (∀ t, Cabin o e (f t)) → LiftsPacket f →
      LiftsPacket (fun t => tone o (ζ t) (f t))

  tone_bound {f} : Cabin o e f → keep (.host e.j) f = f → ∀ {ζ}, IntK ζ →
    tone o ζ f ≠ 0 → Price (-b.dayT e.t) (ζ*b.cashUnit)
  tones {f} : Cabin o e f →
    packetSum (fun ζ : b.vault.set => tone o ζ.val.val f) = keep .ret f

  cents_lift {f} : Cabin o e f → LiftsPacket (cents o f)
  positive {f} : Cabin o e f → companion f = f →
    packetSum (cents o f) + companion (packetSum (cents o f)) = off o f
  mask {f g} : Cabin o e f → Mask o e f g → Cabin o e (fun a z => g z.2 • f a z)

  center_law : Stop o e center
  companion_law : Stop o e companion
  off_law : Stop o e (off o)
  tt_law : Stop o e (tt o)
  pay_law : Stop o e (pay o)
  keep_law (k) : Stop o e (keep k)
  pick_law (l) : Stop o e (pick l)
  tone_law {ζ} : IntK ζ → Stop o e (tone o ζ)

/-- Geometric part. In particular, arbitrary Penrose and sky
representatives through the booth wax. -/
structure Pin (p : Pod o.toJar) : Prop where
  right : p.Right
  choke {d} : p.Reaches d → Age.Choke o.a p.n.date.val d.2.2
  active {d} : p.Reaches d → (p.age.showing o.toJar).Active d p.c p.n.job
  active_iff {d} : p.Reaches d ↔ (p.age.showing o.toJar).Active d p.c p.n.job ∧
    o.a.OnNode p.c ((o.a.lensAt p.c).back (o.toJar.here p.c d)) (b.py p.width) p.n
  shutter {d ξ k} : p.Reach d ξ k → b.Shutter k
  reach_iff {v ξ k} : k ∈ o.a.window p.c →
    (p.Reach (o.toJar.field v ξ k) ξ k ↔ p.Wax (p.atBooth v ξ k))
  test {z} : p.Wax z →
    let r := p.test z
    p.Reach r.1 r.2.1 r.2.2 ∧ p.atBooth r.1.1 r.2.1 r.2.2 = z
  transver {d k} : p.Reaches d → k ∈ o.a.window p.c →
    b.ann.pocketChart k = d.2.2 → p.Reach d (o.toJar.beat d) k

abbrev BoothSymm (f : Booth → KM) : Prop := ∀ z, (f z).IsSymm

structure Case (p : Pod o.toJar) (k : Form) : Prop where
  pin : Pin o p
  cover {f} : p.Ready f → BoothSymm f → Packs o p 0 (roll o p k f)
  open_pack {f} : Packs o p 0 f → p.Ready (read o p k f)
  open_symm {f} : Packs o p 0 f → BoothSymm (read o p k f)
  reach {f} : Packs o p 0 f → ∀ {d ξ v}, p.Reach d ξ v →
    k.toGlass o.a p.c v (f.seats d 0) =
      KC.phase (p.phase ξ (b.fly d.1 v)) • read o p k f (p.atBooth d.1 ξ v)
  reach_pack {f} : Packs o p 0 f → ∀ {d ξ v}, p.Reach d ξ v →
    f.seats d 0 = (baseEnvelope o p k).carry o p d ξ v (read o p k f)
  read_roll {f} : p.Ready f → BoothSymm f → read o p k (roll o p k f) = f
  roll_read {f} : Packs o p 0 f → roll o p k (read o p k f) = f
  roll_price {f} : p.Ready f → BoothSymm f → ∀ {q}, Price q f →
    Price (q - handle o) (roll o p k f)
  read_price {f} : Packs o p 0 f → ∀ {q}, Price q f → Price (q - handle o) (read o p k f)
  read_companion {f} : Packs o p 0 f →
    read o p.turn k (companion f) = fun z => (read o p k f z).map star

structure File (p : Pod o.toJar) (r : Ray b.page) (x : Chit b.page K) : Prop where
  pin : Pin o p
  title : p.Title r x
  cart : CartInt (p.stem r x).word
  channel : channel (p.stem r x).code = .ray r
  admissible {d} : p.Reaches d → (p.age.showing o.toJar).Admits d (p.stem r x).word
  cover {f} : p.Ready f → Packs o p (p.stem r x).word (rollTT o p r x f)
  open_pack {f} : Packs o p (p.stem r x).word f → p.Ready (readTT o p r x f)
  reach {f} : Packs o p (p.stem r x).word f → ∀ {d ξ v}, p.Reach d ξ v →
    (o.vignette.view d.2.2 (p.stem r x).code).label (f.seats d (p.stem r x).word) =
      KC.phase (p.phaseTT r x ξ (b.fly d.1 v)) • readTT o p r x f (p.atBooth d.1 ξ v)
  reach_pack {f} : Packs o p (p.stem r x).word f → ∀ {d ξ v}, p.Reach d ξ v →
    f.seats d (p.stem r x).word =
      (rayEnvelope o p r x).carry o p d ξ v (readTT o p r x f)
  met {f} : Packs o p (p.stem r x).word f → Packet.Met (o.hearth p.age) f
  read_roll {f} : p.Ready f → readTT o p r x (rollTT o p r x f) = f
  roll_read {f} : Packs o p (p.stem r x).word f → rollTT o p r x (readTT o p r x f) = f
  roll_price {f} : p.Ready f → ∀ {q}, Price q f → Price (q - handle o) (rollTT o p r x f)
  read_price {f} : Packs o p (p.stem r x).word f → ∀ {q}, Price q f →
    Price (q - handle o) (readTT o p r x f)
  read_companion {f} : Packs o p (p.stem r x).word f →
    readTT o p.turn r (-x) (companion f) = star (readTT o p r x f)

/-- Varying the pod parameters (fixed node). -/
structure Coil {σ R : Type} [Reps σ R] (n : Node b.page) (p : σ → Pod o.toJar) :
    Prop where
  cell : Lifts fun s => (p s).c
  cash : Lifts fun s => (p s).ζ
  node (s) : (p s).n = n
  right (s) : (p s).Right

structure Looped {σ R : Type} [Reps σ R] (p : σ → Pod o.toJar) : Prop where
  read_lift {f : σ → Packet b.page} :
    (∀ s, Packs o (p s) 0 (f s)) → LiftsPacket f → ∀ k,
    Lifts (Function.uncurry fun s => read o (p s) k (f s))
  roll_lift {f : σ → Booth → KM} :
    (∀ s, (p s).Ready (f s)) → (∀ s, BoothSymm (f s)) →
    Lifts (Function.uncurry f) → ∀ k, LiftsPacket (fun s => roll o (p s) k (f s))
  readTT_lift {r} {x : σ → Chit b.page K} : (∀ s, (p s).Title r (x s)) → Lifts x →
    ∀ {f}, (∀ s, Packs o (p s) ((p s).stem r (x s)).word (f s)) → LiftsPacket f →
    Lifts (Function.uncurry fun s => readTT o (p s) r (x s) (f s))
  rollTT_lift {r} {x : σ → Chit b.page K} : (∀ s, (p s).Title r (x s)) → Lifts x →
    ∀ {f}, (∀ s, (p s).Ready (f s)) → Lifts (Function.uncurry f) →
    LiftsPacket (fun s => rollTT o (p s) r (x s) (f s))

structure Clasp : Prop where
  latch {e : Age} : e.Valid b → e.stage = .late → Latch o e
  widen {e e' : Age} : e.Valid b → e.stage = .late → e'.Valid b →
    e.Widens e' → ∀ {f}, Cabin o e f → Cabin o e' f
  pin {p : Pod o.toJar} : p.Right → Pin o p
  box {p : Pod o.toJar} : p.Right → ∀ k, Case o p k
  file {p : Pod o.toJar} : p.Right → ∀ {r x}, p.Title r x → File o p r x
  looped {σ R : Type} [Reps σ R] [Tabular σ] {n} {p : σ → Pod o.toJar} :
    Coil o n p → Looped o p

/-! ## Linearity

These lemmas do not even require cabin membership (transport is by
linear extension off the class of fields on which our integrals are
used analytically).
-/

section
variable {m : Menu}

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

theorem linear_seats : IsLinearMap KC (Packet.seats (m := m)) where
  map_add _ _ := seat_add _ _
  map_smul c _ := seat_smul _ c

theorem linear_publish : IsLinearMap KC (publish (m := m)) where
  map_add s t := funext fun a => funext fun z => congrFun (printFilm_add s t) (a, z)
  map_smul c s := funext fun a => funext fun z => congrFun (printFilm_smul s c) (a, z)

omit [Place.Socket] in
theorem linear_center : IsLinearMap KC (center (m := m)) where
  map_add f g :=
    funext fun a => funext fun z => congrFun (Clock.mean_add (f a) (g a)) z.2
  map_smul c f := by
    funext a z
    have h := Clock.mean_map (fun _ => c • LinearMap.id) (f a) z.2
    change Clock.mean (fun u => c • f a u) z.2 = c • Clock.mean (f a) z.2 at h ⊢
    exact h

private theorem linear_change {g : PixelSite → Label m → KM → KM}
    (h : ∀ d l, IsLinearMap KC (g d l)) :
    IsLinearMap KC (fun f : Packet m => publish (fun d l => g d l (f.seats d l))) :=
  Axis.linear_comp linear_publish (Axis.linear_comp (f := Packet.seats)
    (h := fun s d l => g d l (s d l))
    ⟨fun _ _ => funext fun d => funext fun l => (h d l).map_add _ _,
     fun _ _ => funext fun d => funext fun l => (h d l).map_smul _ _⟩ linear_seats)

omit [Request] [Design] [Forecast] [E.Size] [Place.Socket] in
private theorem linear_ite (p : Prop) [Decidable p] :
    IsLinearMap KC (fun v : KM => if p then v else 0) := by
  split
  · exact LinearMap.id.isLinear
  · exact Axis.linear_zero

theorem linear_keep (k : Kin m) : IsLinearMap KC (keep k) :=
  linear_change fun _ l => linear_ite (channel l.1 ∈ k)

theorem linear_pick (l : Label m) : IsLinearMap KC (pick l) :=
  linear_change fun _ l' => linear_ite (l' = l)

section
omit [Request] [Design] [Forecast] [E.Size] [Place.Socket]

private theorem sandwich (a b : KM) (s : KC) :
    IsLinearMap KC (fun y : KM => s • (a * y * b)) where
  map_add x y := by simp only [mul_add, add_mul, smul_add]
  map_smul c x := by rw [mul_smul_comm, smul_mul_assoc, smul_comm]

theorem linear_assess (p : Axis.Pixel KC) : IsLinearMap KC (assess p) := by
  open scoped Matrix in
  have h (i) := Axis.linear_comp (SW.lin_pair (p.h i)) (sandwich p.ijac p.ijacᵀ (↑|p.jac.det.re|))
  exact ⟨fun x y => funext fun i => (h i).map_add x y,
         fun c x => funext fun i => (h i).map_smul c x⟩

end

omit [Place.Socket] in
theorem linear_fig (stress : Bool) (X : K4) (u : Code b.page K) :
    IsLinearMap KC (fig o stress X u) := by
  unfold fig
  let p := o.vignette.view X u
  cases channel u
  · exact LinearMap.id.isLinear
  · cases stress
    · exact Axis.linear_comp (h := p.emit) p.linear_emit p.linear_label
    · exact Axis.linear_comp (h := p.emit) p.linear_emit (linear_assess p)
  · exact Axis.linear_zero

theorem linear_tt : IsLinearMap KC (tt o) :=
  linear_change fun d l => linear_fig o false d.2.2 l.1

theorem linear_pay : IsLinearMap KC (pay o) :=
  linear_change fun d l => linear_fig o true d.2.2 l.1

omit [Place.Socket] in
theorem linear_pitch (ζ : K) : IsLinearMap KC (pitch o ζ) where
  map_add s t := by
    funext d l
    simp only [pitch, Pi.add_apply]
    split
    · exact fourierCoeffZ_add _ _ _
    · exact (add_zero _).symm
  map_smul c s := by
    funext d l
    simp only [pitch, Pi.smul_apply]
    split
    · exact fourierCoeffZ_smul _ _ _
    · exact (smul_zero _).symm

theorem linear_tone (ζ : K) : IsLinearMap KC (tone o ζ) :=
  Axis.linear_comp linear_publish (Axis.linear_comp (linear_pitch o ζ) linear_seats)

theorem linear_off : IsLinearMap KC (off o) :=
  ((linear_keep (m := b.page) .ret).mk' _ - (linear_tone o 0).mk' _).isLinear

omit [Place.Socket] in
theorem linear_companion : IsLinearMap K (companion (m := m)) where
  map_add f g := by
    funext a z i j
    exact star_add (f a z i j) (g a z i j)
  map_smul c f := by
    funext a z i j
    exact (starLinearEquiv K (A := KC)).map_smul c (f a z i j)

omit [Place.Socket] in
theorem companion_companion (f : Packet m) : companion (companion f) = f := by
  funext a z i j; exact star_star _

omit [Place.Socket] in
theorem companion_smul (c : KC) (f : Packet m) :
    companion (c • f) = star c • companion f := by
  funext a z i j; exact star_smul c _

omit [Place.Socket] in
theorem linear_packetSum {σ R : Type} [Reps σ R] [Tabular σ] :
    IsLinearMap KC (packetSum (σ := σ) (m := m)) where
  map_add _ _ := funext fun _ => funext fun _ => integralZ_add _ _ _
  map_smul c f := by
    funext a z
    have h := map_integralZ (tabZ σ) (fun t => f t a z) (c • LinearMap.id)
    exact h.symm

omit [E.Size] [Place.Socket] in section
variable (k : Form) (a : Atlas b) (c : a.Cell) (v : KV 4)

theorem linear_toGlass : IsLinearMap KC (k.toGlass a c v) := by
  cases k <;> exact sandwich _ _ _

theorem linear_fromGlass : IsLinearMap KC (k.fromGlass a c v) := by
  cases k <;> exact sandwich _ _ _

end

variable (p : Pod o.toJar)

namespace Envelope
variable {A : Type} [AddCommGroup A] [Module KC A] (s : Envelope b.page A)

omit [Place.Socket] in
theorem linear_carry (h : ∀ k, IsLinearMap KC (s.mount.pack k)) (d ξ k) :
    IsLinearMap KC (s.carry o p d ξ k) where
  map_add f g := by simp only [carry, Pi.add_apply, (h k).map_add, smul_add]
  map_smul c f := by simp only [carry, Pi.smul_apply, (h k).map_smul]; exact smul_comm ..

omit [Place.Socket] in
theorem linear_slots (h : ∀ k, IsLinearMap KC (s.mount.pack k)) :
    IsLinearMap KC (s.slots o p) where
  map_add f g := by
    funext d l
    simp only [slots, Pi.add_apply]
    split_ifs
    · exact (s.linear_carry o p h d _ _).map_add f g
    all_goals exact (add_zero _).symm
  map_smul c f := by
    funext d l
    simp only [slots, Pi.smul_apply]
    split_ifs
    · exact (s.linear_carry o p h d _ _).map_smul c f
    all_goals exact (smul_zero _).symm

theorem linear_push (h : ∀ k, IsLinearMap KC (s.mount.pack k)) :
    IsLinearMap KC (s.push o p) :=
  Axis.linear_comp linear_publish (s.linear_slots o p h)

theorem linear_pull (h : ∀ k, IsLinearMap KC (s.mount.unpack k)) :
    IsLinearMap KC (s.pull o p) where
  map_add f g := by
    funext z
    simp only [pull, Pi.add_apply, linear_seats.map_add, smul_add, (h _).map_add]
    split <;> simp only [add_zero]
  map_smul c f := by
    funext z
    simp only [pull, Pi.smul_apply, linear_seats.map_smul]
    split
    · rw [smul_comm, (h _).map_smul]
    · exact (smul_zero _).symm

end Envelope

variable (k : Form) (r : Ray b.page) (x : Chit b.page K)

theorem linear_roll : IsLinearMap KC (roll o p k) :=
  (baseEnvelope o p k).linear_push o p fun _ => linear_fromGlass ..

theorem linear_read : IsLinearMap KC (read o p k) :=
  (baseEnvelope o p k).linear_pull o p fun _ => linear_toGlass ..

theorem linear_rollTT : IsLinearMap KC (rollTT o p r x) :=
  (rayEnvelope o p r x).linear_push o p fun _ => Axis.Pixel.linear_emit _

theorem linear_readTT : IsLinearMap KC (readTT o p r x) :=
  (rayEnvelope o p r x).linear_pull o p fun _ => Axis.Pixel.linear_label _

end

section
attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable {m : Menu}

@[simp] theorem seats_zero : Packet.seats (m := m) 0 = 0 := linear_seats.map_zero

@[simp] theorem publish_zero : publish (m := m) 0 = 0 := linear_publish.map_zero

omit [Place.Socket] in
@[simp] theorem center_zero : center (m := m) 0 = 0 := linear_center.map_zero

omit [Place.Socket] in
@[simp] theorem companion_zero : companion (m := m) 0 = 0 := linear_companion.map_zero

@[simp] theorem keep_zero (k : Kin m) : keep k 0 = 0 := (linear_keep k).map_zero

@[simp] theorem pick_zero (l : Label m) : pick l 0 = 0 := (linear_pick l).map_zero

omit [Place.Socket] in
@[simp] theorem fig_zero (stress X u) : fig o stress X u 0 = 0 :=
  (linear_fig ..).map_zero

@[simp] theorem tt_zero : tt o 0 = 0 := (linear_tt o).map_zero

@[simp] theorem pay_zero : pay o 0 = 0 := (linear_pay o).map_zero

@[simp] theorem tone_zero (ζ) : tone o ζ 0 = 0 := (linear_tone o ζ).map_zero

@[simp] theorem off_zero : off o 0 = 0 := (linear_off o).map_zero

variable (p : Pod o.toJar) (k : Form) (r : Ray b.page) (x : Chit b.page K)

@[simp] theorem roll_zero : roll o p k 0 = 0 := (linear_roll ..).map_zero

@[simp] theorem read_zero : read o p k 0 = 0 := (linear_read ..).map_zero

@[simp] theorem rollTT_zero : rollTT o p r x 0 = 0 := (linear_rollTT ..).map_zero

@[simp] theorem readTT_zero : readTT o p r x 0 = 0 := (linear_readTT ..).map_zero

end

end

/-!
# Channel calculus

Consequences of the latch laws for use with the operators of
`Clasp.Cabin`. E.g., commuting the projections through the
keep-by-date operations, and preserving support and cost
(in the latter case with the handle fee).
-/

open ZoomCalc Place Aurora
open scoped Classical

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable [Request] [Design] [Forecast] [E.Size] [Place.Socket] [Zoom]
variable {b : Book} {o : Office b} {e : Age}

/-! ## Basic algebra -/

omit [Place.Socket] in
theorem center_companion {m : Menu} (f : Packet m) :
    center (companion f) = companion (center f) := by
  funext a z
  exact (map_integralZ unitZ (fun w => f a (w,z.2))
    (starLinearEquiv K (A := KC)).toLinearMap.mapMatrix).symm

omit [Place.Socket] in
theorem companion_packetSum {σ R : Type} [Reps σ R] [Tabular σ] {m : Menu}
    (f : σ → Packet m) :
    companion (packetSum f) = packetSum (companion ∘ f) := by
  funext a z
  exact map_integralZ (tabZ σ) (fun t => f t a z)
    (starLinearEquiv K (A := KC)).toLinearMap.mapMatrix

section
variable {L : Packet b.page → Packet b.page} (h : Stop o e L)
include h

theorem Stop.price {f} (hf : Cabin o e f) {p : ℝ} (hp : Price p f) :
    Price (p - handle o) (L f) :=
  fun a z => h.here hf (fun i w => hp i (w,z.2)) a z.1

/-- Locality follows from point prices. -/
theorem Stop.origin {f} (hf : Cabin o e f) {a z} (hne : L f a z ≠ 0) :
    ∃ i w, f i (w,z.2) ≠ 0 := by
  by_contra! hn
  exact hne (zero_of_price fun p => by
    rw [← add_sub_cancel_right p (handle o)]
    exact h.here hf (X := z.2) (fun i w => by rw [hn]; exact .zero) a z.1)

end

section
variable (h : Latch o e)
variable {f g : Packet b.page}
include h

theorem Latch.neg (hf : Cabin o e f) : Cabin o e (-f) := by
  simpa only [neg_one_smul] using h.smul hf (-1)

theorem Latch.sub (hf : Cabin o e f) (hg : Cabin o e g) : Cabin o e (f - g) :=
  sub_eq_add_neg f g ▸ h.add hf (h.neg hg)

/-! ## Lattice operations -/

variable (hf : Cabin o e f)
include hf
variable (k m : Kin b.page)

theorem Latch.keep_inter : keep k (keep m f) = keep (k ∩ m) f := by
  refine h.ext ((h.keep_law _).closed ((h.keep_law _).closed hf)) ((h.keep_law _).closed hf) ?_
  intro d l hl
  rw [h.out_keep ((h.keep_law _).closed hf) _ _ hl, h.out_keep hf _ _ hl,
    h.out_keep hf _ _ hl]
  by_cases hk : channel l.1 ∈ k <;> simp only [Set.mem_inter_iff, hk, true_and, false_and,
    ite_true, ite_false]

theorem Latch.keep_comm : keep k (keep m f) = keep m (keep k f) := by
  rw [h.keep_inter hf, h.keep_inter hf, Set.inter_comm]

theorem Latch.keep_keep : keep k (keep k f) = keep k f := by
  rw [h.keep_inter hf, Set.inter_self]

theorem Latch.keep_union (hd : Disjoint k m) :
    keep (k ∪ m) f = keep k f + keep m f := by
  refine h.ext ((h.keep_law _).closed hf)
    (h.add ((h.keep_law _).closed hf) ((h.keep_law _).closed hf)) ?_
  intro d l hl
  rw [linear_seats.map_add, Pi.add_apply, Pi.add_apply,
    h.out_keep hf _ _ hl, h.out_keep hf _ _ hl, h.out_keep hf _ _ hl]
  by_cases hk : channel l.1 ∈ k
  · rw [ite_eq_left hk, ite_eq_right (Set.disjoint_left.mp hd hk), ite_eq_left (Set.mem_union_left m hk), add_zero]
  simp only [Set.mem_union, hk, false_or, ite_false, zero_add]

theorem Latch.keep_eq : keep k f = f ↔
    ∀ d l, CartInt l → f.seats d l ≠ 0 → channel l.1 ∈ k := by
  constructor
  · intro he d l hl hne
    rw [← he, h.out_keep hf _ _ hl] at hne
    exact of_not_not fun hn => hne (ite_eq_right hn)
  · intro hs
    refine h.ext ((h.keep_law _).closed hf) hf fun d l hl => ?_
    rw [h.out_keep hf _ _ hl]
    split
    · rfl
    · exact (not_ne_iff.mp (mt (hs d l hl) ‹_›)).symm

theorem Latch.keep_univ : keep .univ f = f :=
  (h.keep_eq hf _).mpr fun _ _ _ _ => Set.mem_univ _

theorem Latch.keep_empty : keep ∅ f = 0 := by
  refine h.ext ((h.keep_law _).closed hf) h.zero fun d l hl => ?_
  rw [h.out_keep hf _ _ hl, seats_zero, ite_eq_right (Set.notMem_empty _)]
  rfl

theorem Latch.keep_compl : keep kᶜ f = f - keep k f :=
  eq_sub_of_add_eq (by rw [← h.keep_union hf _ _ disjoint_compl_left, Set.compl_union_self,
    h.keep_univ hf])

theorem Latch.keep_of {k m} (hs : keep k f = f) (hin : k ⊆ m) : keep m f = f :=
  (h.keep_eq hf _).mpr fun d l hl hn => hin ((h.keep_eq hf _).mp hs d l hl hn)

theorem Latch.keep_out {k m} (hs : keep k f = f) (hd : Disjoint k m) : keep m f = 0 := by
  rw [← hs, h.keep_comm hf, h.keep_inter hf, Set.disjoint_iff_inter_eq_empty.mp hd,
    h.keep_empty hf]

theorem Latch.tt_keep : tt o (keep k f) = keep k (tt o f) := by
  refine h.ext (h.tt_law.closed ((h.keep_law _).closed hf))
    ((h.keep_law _).closed (h.tt_law.closed hf)) fun d l hl => ?_
  rw [h.out_tt ((h.keep_law _).closed hf) _ hl, h.out_keep hf _ _ hl,
    h.out_keep (h.tt_law.closed hf) _ _ hl, h.out_tt hf _ hl]
  split
  · rfl
  · exact fig_zero ..

theorem Latch.keep_core_tt : keep .core (tt o f) = keep .core f := by
  refine h.ext ((h.keep_law _).closed (h.tt_law.closed hf)) ((h.keep_law _).closed hf)
    fun d l hl => ?_
  rw [h.out_keep (h.tt_law.closed hf) _ _ hl, h.out_keep hf _ _ hl, h.out_tt hf _ hl]
  split
  · rename_i hk
    unfold fig
    rw [show channel l.1 = .base from hk]
  · rfl

theorem Latch.keep_ret_tt : keep .ret (tt o f) = tt o f := by
  refine (h.keep_eq (h.tt_law.closed hf) _).mpr fun d l hl => ?_
  rw [h.out_tt hf _ hl]
  unfold fig
  cases channel l.1
  · exact fun _ => .inl rfl
  · exact fun _ => .inr ⟨_, rfl⟩
  · exact fun hn => (hn rfl).elim

theorem Latch.pay_keep : pay o (keep k f) = keep k (pay o f) := by
  refine h.ext (h.pay_law.closed ((h.keep_law _).closed hf))
    ((h.keep_law _).closed (h.pay_law.closed hf)) fun d l hl => ?_
  rw [h.out_pay ((h.keep_law _).closed hf) _ hl, h.out_keep hf _ _ hl,
    h.out_keep (h.pay_law.closed hf) _ _ hl, h.out_pay hf _ hl]
  split
  · rfl
  · exact fig_zero ..

theorem Latch.keep_core_pay : keep .core (pay o f) = keep .core f := by
  refine h.ext ((h.keep_law _).closed (h.pay_law.closed hf)) ((h.keep_law _).closed hf)
    fun d l hl => ?_
  rw [h.out_keep (h.pay_law.closed hf) _ _ hl, h.out_keep hf _ _ hl, h.out_pay hf _ hl]
  split
  · rename_i hk
    unfold fig
    rw [show channel l.1 = .base from hk]
  · rfl

theorem Latch.keep_ret_pay : keep .ret (pay o f) = pay o f := by
  rw [← h.tt_pay hf, h.keep_ret_tt (h.pay_law.closed hf)]

theorem Latch.companion_keep : companion (keep k f) = keep k (companion f) := by
  refine h.ext (h.companion_law.closed ((h.keep_law _).closed hf))
    ((h.keep_law _).closed (h.companion_law.closed hf)) fun d l hl => ?_
  rw [h.out_companion ((h.keep_law _).closed hf), h.out_keep hf _ _ hl.neg,
    h.out_keep (h.companion_law.closed hf) _ _ hl, h.out_companion hf,
    Prod.fst_neg, h.channel_neg]
  split
  · rfl
  · exact Matrix.map_zero _ (star_zero _)

theorem Latch.keep_core_center : keep .core (center f) = center f := by
  refine (h.keep_eq (h.center_law.closed hf) _).mpr fun d l hl => ?_
  rw [h.out_center hf _ hl]
  split
  · subst l; exact fun _ => by
      change channel (0 : Code b.page K) = .base
      exact ite_eq_left rfl
  · exact fun he => (he rfl).elim

theorem Latch.center_keep : center (keep k f) = keep k (center f) := by
  refine h.ext (h.center_law.closed ((h.keep_law _).closed hf))
    ((h.keep_law _).closed (h.center_law.closed hf)) fun d l hl => ?_
  rw [h.out_center ((h.keep_law _).closed hf) _ hl,
    h.out_keep (h.center_law.closed hf) _ _ hl, h.out_center hf _ hl]
  split
  · subst l
    simp only [h.out_keep hf _ _ hl]
    split
    · rfl
    · exact integralZ_zero _
  · exact (ite_self _).symm

/-! ## Offset projections -/

section
variable {ζ : K} (hz : IntK ζ)
include hz

theorem Latch.tone_keep : tone o ζ (keep k f) = keep k (tone o ζ f) := by
  refine h.ext ((h.tone_law hz).closed ((h.keep_law _).closed hf))
    ((h.keep_law _).closed ((h.tone_law hz).closed hf)) fun d l hl => ?_
  rw [h.out_tone ((h.keep_law _).closed hf) hz _ hl,
    h.out_keep ((h.tone_law hz).closed hf) _ _ hl, h.out_tone hf hz _ hl]
  simp only [pitch, h.out_keep hf _ _ hl]
  split
  · split
    · rfl
    · exact fourierCoeffZ_zero _
  · exact (ite_self _).symm

theorem Latch.keep_ret_tone : keep .ret (tone o ζ f) = tone o ζ f := by
  refine (h.keep_eq ((h.tone_law hz).closed hf) _).mpr fun d l hl => ?_
  rw [h.out_tone hf hz _ hl]
  exact fun hn => of_not_not fun hnr => hn (ite_eq_right hnr)

theorem Latch.pure_iff : PureTone o f ζ ↔ tone o ζ f = keep .ret f := by
  constructor
  · intro hh; rw [h.tone_of hf hz hh hz, ite_eq_left rfl]
  · intro hx l hl hk d t
    have w := h.pure_tone hf hz hl hk d t
    rwa [hx, h.out_keep hf _ _ hl, h.out_keep hf _ _ hl, ite_eq_left hk, ite_eq_left hk] at w

theorem Latch.off_pure (hp : PureTone o f ζ) :
    off o f = if ζ = 0 then 0 else keep .ret f := by
  unfold off
  rw [h.tone_of hf hz hp .zero]
  simp only [eq_comm (a := (0 : K)) (b := ζ)]
  split
  · exact sub_self _
  · exact sub_zero _

theorem Latch.pure_tt (hp : PureTone o f ζ) : PureTone o (tt o f) ζ := by
  rw [h.pure_iff (h.tt_law.closed hf) hz, ← h.tt_tone hf hz,
    (h.pure_iff hf hz).mp hp, h.tt_keep hf]

theorem Latch.pure_pay (hp : PureTone o f ζ) : PureTone o (pay o f) ζ := by
  rw [h.pure_iff (h.pay_law.closed hf) hz, ← h.pay_tone hf hz,
    (h.pure_iff hf hz).mp hp, h.pay_keep hf]

end

theorem Latch.off_eq_zero : off o f = 0 ↔ PureTone o f 0 := by
  rw [h.pure_iff hf .zero, off, sub_eq_zero, eq_comm]

theorem Latch.off_keep : off o (keep k f) = keep k (off o f) := by
  unfold off
  rw [(linear_keep k).map_sub, h.tone_keep hf k .zero, h.keep_comm hf]

theorem Latch.keep_ret_off : keep .ret (off o f) = off o f := by
  unfold off
  rw [(linear_keep _).map_sub, h.keep_ret_tone hf .zero, h.keep_keep hf]

theorem Latch.tt_off : tt o (off o f) = off o (tt o f) := by
  unfold off
  rw [(linear_tt o).map_sub, h.tt_keep hf, h.tt_tone hf .zero]

theorem Latch.pay_off : pay o (off o f) = off o (pay o f) := by
  unfold off
  rw [(linear_pay o).map_sub, h.pay_keep hf, h.pay_tone hf .zero]

theorem Latch.center_off : center (off o f) = off o (center f) := by
  unfold off
  rw [linear_center.map_sub, h.center_keep hf, h.center_tone hf .zero]

theorem Latch.off_companion : off o (companion f) = companion (off o f) := by
  unfold off
  rw [linear_companion.map_sub, h.companion_keep hf, h.tone_companion hf .zero, neg_zero]

theorem Latch.off_off : off o (off o f) = off o f := by
  rw [show off o f = keep .ret f - tone o 0 f from rfl,
    (linear_off _).map_sub, h.off_keep hf, h.keep_ret_off hf,
    (h.off_eq_zero ((h.tone_law .zero).closed hf)).mpr (h.pure_tone hf .zero), sub_zero]
  rfl

/-- Going back to sky seats after TT payment, when we already know the tone. -/
theorem Latch.off_pay_of_pure {ζ} (hz : IntK ζ) (hne : ζ ≠ 0) (hp : PureTone o f ζ) :
    off o (pay o f) = pay o f := by
  rw [h.off_pure (h.pay_law.closed hf) hz (h.pure_pay hf hz hp), ite_eq_right hne, h.keep_ret_pay hf]

end

section
variable {ζ : K} {f g : Packet b.page}

namespace PureTone

theorem zero : PureTone o 0 ζ := by
  intro l _ _ d t
  simp only [seats_zero, Pi.zero_apply, smul_zero]

theorem add (hf : PureTone o f ζ) (hg : PureTone o g ζ) : PureTone o (f + g) ζ := by
  intro l hl hk d t
  simp only [linear_seats.map_add, Pi.add_apply, hf hl hk, hg hl hk, smul_add]

theorem smul (hf : PureTone o f ζ) (z : KC) : PureTone o (z • f) ζ := by
  intro l hl hk d t
  simp only [linear_seats.map_smul, Pi.smul_apply, hf hl hk]
  exact smul_comm ..

end PureTone

theorem seats_mask {m : Menu} (y : Packet m) (a : K4 → KC) (d : PixelSite) (l : Label m) :
    Packet.seats (fun v z => a z.2 • y v z) d l = a d.2.2 • y.seats d l := by
  simp only [Packet.seats, seat, fourierCoeffZ_smul]

theorem PureTone.mask (hf : PureTone o f ζ) (a : K4 → KC) :
    PureTone o (fun v z => a z.2 • f v z) ζ := by
  intro l hl hk d t
  rw [seats_mask, seats_mask, hf hl hk]
  exact smul_comm ..

variable (h : Latch o e) (hf : Cabin o e f)
include h hf

theorem Latch.pure_keep (hp : PureTone o f ζ) (k) : PureTone o (keep k f) ζ := by
  intro l hl hk d t
  rw [h.out_keep hf _ _ hl, h.out_keep hf _ _ hl]
  split
  · exact hp hl hk _ _
  · exact (smul_zero _).symm

theorem Latch.pure_pick (hp : PureTone o f ζ) (l') : PureTone o (pick l' f) ζ := by
  intro l hl hk d t
  rw [h.out_pick hf _ _ hl, h.out_pick hf _ _ hl]
  split
  · exact hp hl hk _ _
  · exact (smul_zero _).symm

theorem Latch.tt_pick (l') : tt o (pick l' f) = pick l' (tt o f) := by
  refine h.ext (h.tt_law.closed ((h.pick_law _).closed hf))
    ((h.pick_law _).closed (h.tt_law.closed hf)) fun d l hl => ?_
  rw [h.out_tt ((h.pick_law _).closed hf) _ hl, h.out_pick hf _ _ hl,
    h.out_pick (h.tt_law.closed hf) _ _ hl, h.out_tt hf _ hl]
  split
  · rfl
  · exact fig_zero ..

end

theorem tt_mask (f : Packet b.page) (g : K4 → KC) :
    tt o (fun a z => g z.2 • f a z) = fun a z => g z.2 • tt o f a z := by
  funext a z
  simp only [tt, seats_mask, (linear_fig ..).map_smul]
  exact synthZ_smul _ _ _

/-! ## Reading through table sums -/

section
variable (h : Latch o e)
variable {σ R : Type} [Reps σ R] [Tabular σ] {f : σ → Packet b.page}
variable (hf : ∀ t, Cabin o e (f t)) (lf : LiftsPacket f)
variable (p : Pod o.toJar)

include h hf lf

theorem Latch.pull_tab {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Module KC A] [IsScalarTower K KC A] (s : Envelope b.page A)
    (lin : ∀ k, IsLinearMap KC (s.mount.unpack k)) (z : Booth) :
    s.pull o p (packetSum f) z = ∫ᶻ t, s.pull o p (f t) z ∂tabZ σ := by
  simp only [Envelope.pull]
  split
  · rw [h.out_tab hf lf]
    let test := p.test z
    let fee := KC.phase (-s.fee test.2.1 (b.fly test.1.1 test.2.2))
    let L := ((lin test.2.2).mk' _).comp (fee • (LinearMap.id : KM →ₗ[KC] KM))
    exact map_integralZ _ _ (L.restrictScalars K)
  · exact (integralZ_zero _).symm

theorem Latch.read_tab (k : Form) (z : Booth) :
    read o p k (packetSum f) z = ∫ᶻ t, read o p k (f t) z ∂tabZ σ :=
  h.pull_tab hf lf p (baseEnvelope o p k) (fun _ => linear_toGlass ..) z

theorem Latch.readTT_tab (r x) (z : Booth) :
    readTT o p r x (packetSum f) z = ∫ᶻ t, readTT o p r x (f t) z ∂tabZ σ :=
  h.pull_tab hf lf p (rayEnvelope o p r x) (fun _ => Axis.Pixel.linear_label _) z

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln
