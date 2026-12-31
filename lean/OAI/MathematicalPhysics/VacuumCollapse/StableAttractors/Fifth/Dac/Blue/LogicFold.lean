module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Blue.LogicRow
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Blue.Route
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarRegAPI

/-!
# Product blocks

* Tile: the pointwise gate, with optional modulation handled.
* Fold: the n-way multiplication block, by relay + tile. Will use
  both for high narrow-factor multiplicity in smoothing and
  to raise to each odd degree in the grating.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Blue

set_option autoImplicit false

open scoped EvRW

open Scale
open Ep (K RefTime)
open Relay (topCap Light)
open scoped Relay

variable [Epoch]

/-!
## Screen tiles

Straight transmission; supplied lower modulation pulled
off from the result of the row action. Thus we get a pared
cubic operation, pointwise in the central calculation,
with logical frames.
-/

structure Tile where
  job : Job
  key : Addr
  frame : Mat 3
  tone : X 3

namespace Tile
open Relay (dt)
open Job (Trio cubic)

section
variable (t : Tile)

def scene := t.job.scene t.key

/-- Constant coefficient of screen response. -/
def load : ℂ := screenGain t.scene straight

def src (i : Fin 3) : End :=
  ⟨t.job.src t.key i, (spotFrame t.scene i).mm t.frame⟩

def dst : End :=
  ⟨t.job.dst t.key, t.frame⟩

def port (i : Fin 3) := t.job.leaf t.key i

def amp (i : Fin 3) := (t.job.feed (t.port i)).amp

variable [Cur]

/-- Modulation pulled off (for actual comparison, put modulation back). -/
def op (f : LF) (k : ℤ) (x : Trio) : Profile :=
  spin (-t.tone) (t.job.act t.key f k x)

def pump (i : Fin 3) := t.job.fuel (t.port i)

/-- Central color of pump in slot i, pulled to logical coordinates. -/
def stamp (i : Fin 3) : Scalar :=
  fun y => t.job.goal (t.port i) ((t.src i).frame.mv y)

end

structure Lit (A : Audience) (E : Mode) (t : ℋ Tile) : Prop
    extends Job.Key A t.job t.key where
  framed : Framed t.frame
  tx_here : Ev (t.job.tx = straight)
  phase_here : Ev (t.job.phase t.key = modulate t.scene t.tone)
  price : Ev (t.job.targetGain = Ep.χ/2)
  bd : K.Bd E.d t.tone

def Pump (t : ℋ Tile) (i : Fin 3) :=
  Ev (t.port i ∈ t.job.pumps)

section
variable (t : Tile)

def flash := t.scene.out.screen dt

omit [Epoch] in
theorem event (i : Fin 3) (y : X 3) :
    t.job.atLeaf t.key i (t.flash.mv y) = (spotFrame t.scene i).mv y := by
  simp only [spotFrame, Mat.mm_mv]
  rfl

omit [Epoch] in
theorem slot (i : Fin 3) (y : X 3) :
    t.job.atLeaf t.key i (t.flash.mv (t.frame.mv y)) = (t.src i).frame.mv y := by
  rw [event, src]
  simp only [Mat.mm_mv]

omit [Epoch] in
theorem expose_ray (h : t.scene.Ok) (y : X 3) :
    t.job.atRay t.key (t.flash.mv y) = y :=
  h.out.proj_screen dt y

theorem slope [Cur] (h : t.scene.Ok)
    (hp : t.job.phase t.key = modulate t.scene t.tone)
    (y : X 3) (p : X 4) (r : ℝ) :
    (t.job.phase t.key).eval (p + r • t.flash.mv y) - (t.job.phase t.key).eval p =
      r * (t.tone ⬝ᵥ y) := by
  have d := Label.dot_screen (dt_ray h.out).ne' y
  rw [hp, modulate, Quad4.screen_eval, Quad4.screen_eval]
  simp only [flash, dotProduct_add, dotProduct_smul, d, smul_zero, add_zero]
  rw [dotProduct_comm _ ((t.scene.out.screen dt).mv y), Mat.dot_tp_mv,
    h.out.proj_screen]
  ring

theorem color_eq [Cur] (h : t.scene.Ok)
    (ht : t.job.tx = straight)
    (hp : t.job.phase t.key = modulate t.scene t.tone)
    (he : t.job.gate.mismatch t.key = (t.job.phase t.key).eval)
    (x : Trio) (y : X 3) :
    wave (-t.tone) (t.frame.mv y) * t.job.spot t.key x (t.frame.mv y) =
      t.load * cubic (fun i => (t.src i).socket.pos (x i) ((t.src i).frame.mv y)) := by
  have he' (v : X 3) :
      Complex.exp (Complex.I * t.job.gate.mismatch t.key (t.flash.mv v)) =
        wave t.tone v := by
    have u := t.slope h hp v 0 1
    have h0 : (t.job.phase t.key).eval 0 = 0 := by
      rw [hp, modulate, Quad4.screen_eval]
      simp
    rw [one_smul, zero_add, h0, sub_zero, one_mul] at u
    rw [he, u, wave, mul_comm]
  rw [Job.spot_eq, Job.density, ht, straight_back]
  change wave _ _ * (t.scene.out.screenCoeff dt *
    (hue t.scene straight * Complex.exp (Complex.I * t.job.gate.mismatch t.key
      (t.flash.mv (t.frame.mv y))) *
      t.job.bundle t.key _ (t.flash.mv (t.frame.mv y)))) = _
  rw [he']
  simp only [Job.bundle, slot, Job.sample]
  let c := cubic (fun i => (t.src i).socket.pos (x i) ((t.src i).frame.mv y))
  change _ * (_ * (_ * c)) = t.load * c
  unfold load screenGain
  linear_combination t.scene.out.screenCoeff dt * hue t.scene straight * c *
    wave_cancel t.tone (t.frame.mv y)

end

namespace Lit
variable {E : Mode} {A : Audience} {t : ℋ Tile} (H : Lit A E t)
include H

theorem scene_fixed : Fixed t.scene :=
  ((H.fixed_shape.map₂ H.fixed_label fun s l => s.collision l).map₂
    (H.fixed_key H.mem) (fun f => f))

theorem load_fixed : Fixed t.load :=
  H.scene_fixed.map (screenGain · straight)

variable [Ladder]

theorem good : Ev t.scene.Ok := by
  evt [H.gate.clear.collisions_ok, H.mem] with h hk
  exact h _ hk

theorem slot_framed (i : Fin 3) : Framed (t.src i).frame := by
  refine ⟨?_, H.scene_fixed.map₂ H.framed.fixed (fun c => (spotFrame c i).mm)⟩
  evt [H.good, H.framed.positive] with h f
  exact (frame_spot h i).mm f

variable [Shop]

omit [Shop] in
theorem screen_row : SingleScreen E.d t.job.gate t.key dt := by
  have f := H.scene_fixed.map (fun c => c.out.proj.tp)
  refine ⟨H.toValid.screen, 0, _, f.bd.mv₀ H.bd, ?_⟩
  evt [H.phase_eq, H.phase_here] with he hp
  rw [he, hp]
  rfl

variable {f : ℋ LF} {P : Pairing E} {T : Trail E} {R : Performance E A}
  {k k' : ℋ ℤ} {x y : ℋ Trio}

theorem ball (hf : GoodLF E f) (k : ℋ ℤ)
    (hx : ∀ i : Fin 3, Ball E E.d (t.src i).socket (x i)) :
    Ball E E.d t.dst.socket (t.op f k x) :=
  (H.screen hf H.price H.screen_row k hx).ball.wave H.bd.neg

theorem pure (hf : GoodLF E f) (k : ℋ ℤ)
    {φ : ℋ (Fin 3 → Scalar)}
    (hx : ∀ i : Fin 3, Pure E E.d (t.src i) (x i) (φ i)) :
    Pure E E.d t.dst (t.op f k x) (fun y => t.load * cubic (fun i => φ i y)) := by
  have s := H.screen hf H.price H.screen_row k (fun i => (hx i).ball)
  have o := s.pure ⟨(hx 0).neg, (hx 1).neg⟩ t.frame
  refine (o.wave H.bd.neg).change ?_
  intro z
  have a (i : Fin 3) := (hx i).echo z
  apply ((Echo.same H.load_fixed.bd).mul
    (((a 0).mul (a 1)).mul (a 2).conj)).err.congr
  evt [H.good, H.tx_here, H.phase_here, H.phase_eq] with h ht hp he
  simp only [Pi.sub_apply, t.color_eq h ht hp he]
  rfl

variable {v : ℋ (X 3)}

theorem flying (hv : Velocity T.kind E.v v)
    (k : ℋ ℤ) {c : ℋ (ℝ → Trio)}
    (hx : ∀ i : Fin 3, Flying T E.d (t.src i) v (fun s => c s i)) :
    Flying T E.d t.dst v (fun s => t.op (T.f s) k (c s)) := by
  refine ⟨fun s hs => H.ball (T.good s hs) k (fun i => (hx i).ball s hs), ?_⟩
  have l := hv.mv H.framed.fixed.bd
  have m := l.mv (H.scene_fixed.map (fun q => q.out.screen dt)).bd
  change Velocity _ _ (t.flash.mv (t.frame.mv v)) at m
  refine H.traveling E.dtop m ?_ ((H.bd.dot l.fine.bd).modt) ?_ k
    (fun s hs i => (hx i).ball s hs) ?_
  · evt [H.good, H.tx_here] with h ht
    rw [t.expose_ray h, ht]
    exact Mat.one_mv _
  · evt [H.good, H.phase_here] with h hp
    exact t.slope h hp _
  · intro i
    simp only [Tile.slot]
    exact (hx i).travels

omit [Shop] [Ladder] in
private theorem near (p : ℋ (X 3)) (i : Fin 3)
    (hp : K.Bd (-E.d) (p - t.frame.mv P.point)) :
    K.Bd (-E.d) (t.job.atLeaf t.key i (t.flash.mv (t.job.tx.back p)) -
      (t.src i).frame.mv P.point) := by
  have f := H.scene_fixed.map (fun c => spotFrame c i)
  apply (f.bd.mv₀ hp).congr
  evt [H.tx_here] with ht
  rw [event, ht, straight_back, Mat.mv_sub, ← Mat.mm_mv]
  rfl

theorem twins (hs : Shift P k k') {u : ℋ (Fin 3 → ℂ)}
    (hx : ∀ i : Fin 3, Twins P E.d (t.src i) k (u i) (x i) (y i)) :
    Twins P E.d t.dst (k+δ) (cubic u) (t.op P.f k x) (t.op P.g k' y) := by
  have bd (i) := (hx i).bd
  refine Twins.wave
    ⟨(H.screen P.left H.price H.screen_row k (fun i => (hx i).left)).ball,
      (H.screen P.right H.price H.screen_row k' (fun i => (hx i).right)).ball,
      Job.cubic_bd bd, fun hk p hp => ?_⟩
    H.bd.neg
  have time := Relay.has_pred hk (clock.mono fun c => c.legal.1)
  refine H.probe E.dtop hs hk (fun i => (hx i).left) (fun i => (hx i).right) bd
    Finset.univ (fun i h => (h (Finset.mem_univ _)).elim) p ?_
  intro i _ z hz he _
  by_contra h
  obtain ⟨v, hv, hn⟩ := H.spot P.left H.screen_row hz h i
  apply hn
  evrw [he]
  apply (hx i).touch time v
  change K.Bd _ (v - t.job.atLeaf _ _ (t.flash.mv _)) at hv
  simpa only [sub_add_sub_cancel] using hv.add (H.near p i hp)

/-! ### Explicit slot form -/

section
variable {x₀ x₁ x₂ y₀ y₁ y₂ : ℋ Profile} {u₀ u₁ u₂ : ℋ ℂ}

theorem pure₃ (hf : GoodLF E f) (k : ℋ ℤ)
    {φ₀ φ₁ φ₂ : ℋ Scalar}
    (h₀ : Pure E E.d (t.src 0) x₀ φ₀)
    (h₁ : Pure E E.d (t.src 1) x₁ φ₁)
    (h₂ : Pure E E.d (t.src 2) x₂ φ₂) :
    Pure E E.d t.dst (t.op f k ![x₀, x₁, x₂])
      (fun y => t.load * (φ₀ y * φ₁ y * star (φ₂ y))) := by
  refine H.pure (φ := ![φ₀, φ₁, φ₂]) hf k fun i => ?_
  fin_cases i; exact h₀; exact h₁; exact h₂

theorem flying₃ (hv : Velocity T.kind E.v v)
    (k : ℋ ℤ) {x₀ x₁ x₂ : ℋ (ℝ → Profile)}
    (h₀ : Flying T E.d (t.src 0) v x₀)
    (h₁ : Flying T E.d (t.src 1) v x₁)
    (h₂ : Flying T E.d (t.src 2) v x₂) :
    Flying T E.d t.dst v (fun s => t.op (T.f s) k ![x₀ s, x₁ s, x₂ s]) := by
  refine H.flying (c := fun s => ![x₀ s, x₁ s, x₂ s]) hv k fun i => ?_
  fin_cases i; exact h₀; exact h₁; exact h₂

theorem twins₃ (hs : Shift P k k')
    (h₀ : Twins P E.d (t.src 0) k u₀ x₀ y₀)
    (h₁ : Twins P E.d (t.src 1) k u₁ x₁ y₁)
    (h₂ : Twins P E.d (t.src 2) k u₂ x₂ y₂) :
    Twins P E.d t.dst (k+δ) (u₀*u₁*star u₂)
      (t.op P.f k ![x₀, x₁, x₂]) (t.op P.g k' ![y₀, y₁, y₂]) := by
  refine H.twins hs (u := ![u₀, u₁, u₂]) fun i => ?_
  fin_cases i; exact h₀; exact h₁; exact h₂

theorem ticket₃ {i : Fin 3} (hp : Pump t i)
    (h₀ : Seen R E.d (t.src 0).socket k x₀)
    (h₁ : Seen R E.d (t.src 1).socket k x₁)
    (h₂ : Seen R E.d (t.src 2).socket k x₂) :
    let z : ℋ Profile := spin t.tone (t.op R.r.lf k ![x₀, x₁, x₂])
    Ball E E.d t.dst.socket z ∧ Job.Ticket t.job R.r k t.key z := by
  let x : ℋ Trio := ![x₀, x₁, x₂]
  have hx (i : Fin 3) : Seen R E.d (t.src i).socket k (x i) := by
    fin_cases i; exact h₀; exact h₁; exact h₂
  simp only [op, spin_out]
  exact ⟨(H.screen R.good H.price H.screen_row k (fun i => (hx i).ball)).ball, H.test E.dtop ⟨i, hp⟩ hx⟩

theorem deliver₃ {i : Fin 3} (hp : Pump t i) (ht : Ev (t.tone = 0))
    (only : Ev (t.job.gate.rowsFor (t.job.shape.out t.key) = {t.key}))
    (h₀ : Seen R E.d (t.src 0).socket k x₀)
    (h₁ : Seen R E.d (t.src 1).socket k x₁)
    (h₂ : Seen R E.d (t.src 2).socket k x₂) :
    Delivered R E.d t.dst.socket (k+δ) (t.op R.r.lf k ![x₀, x₁, x₂]) := by
  have q := H.ticket₃ hp h₀ h₁ h₂
  evrw [ht] at q
  simp only [spin_zero] at q
  exact ⟨q.1, H.settle_one R.plays H.mem only q.2⟩

end

section
variable {i : Fin 3} (hi : Pump t i)
include hi

theorem stamp : Cal (t.amp i) (t.stamp i) :=
  (H.cal hi).mv (H.slot_framed i)

theorem pump_pure (hf : GoodLF E f) (k : ℋ ℤ) :
    Pure E E.d (t.src i) (t.pump i f k) (t.stamp i) :=
  H.toArmed.pure hi hf k _

theorem pump_flying (hv : Velocity T.kind E.v v) (k : ℋ ℤ) :
    Flying T E.d (t.src i) v (fun s => t.pump i (T.f s) k) :=
  H.flight hi (hv.mv (H.slot_framed i).fixed.bd) k

theorem pump_twins (hs : Shift P k k') :
    Twins P E.d (t.src i) k 1 (t.pump i P.f k) (t.pump i P.g k') :=
  H.toArmed.twins hi hs _

theorem pump_seen (R : Performance E A) (k : ℋ ℤ) :
    Seen R E.d (t.src i).socket k (t.pump i R.r.lf k) :=
  H.seen hi R k

end

end Lit

/-! ### One-input through tile, used in fork and join -/

def forward [Cur] (t : Tile) (f : LF) (k : ℤ) (x : Profile) :=
  t.op f k ![x, t.pump 1 f k, t.pump 2 f k]

def mask [Cur] (t : Tile) (y : X 3) :=
  t.load * (t.stamp 1 y * star (t.stamp 2 y))

/-- A tile forwarding a signal (in slot zero) between named ends. -/
structure Through (A : Audience) (E : Mode) (t : ℋ Tile)
    (e e' : ℋ End) (c : ℂ) : Prop extends Lit A E t where
  inEnd : Ev (t.src 0 = e)
  outEnd : Ev (t.dst = e')
  one : Pump t 1
  two : Pump t 2
  tuned : Ev (t.load * (t.amp 1 * star (t.amp 2)) = c)

namespace Through
variable [Ladder] [Shop] {E : Mode} {A : Audience} {t : ℋ Tile}
    {e e' : ℋ End} {c : ℂ} (H : Through A E t e e' c)
include H

theorem cal : Cal c t.mask := by
  have q := ((H.stamp H.one).mul (H.stamp H.two).conj).scale H.load_fixed
  evrw [H.tuned] at q
  exact q

variable {f : ℋ LF} {P : Pairing E} {T : Trail E} {R : Performance E A}
    {k k' : ℋ ℤ} {x y : ℋ Profile}

theorem pure (hf : GoodLF E f) (k : ℋ ℤ)
    {φ : ℋ Scalar} (hx : Pure E E.d e x φ) :
    Pure E E.d e' (t.forward f k x) (t.mask * φ) := by
  evrw [← H.inEnd] at hx
  evrw [← H.outEnd]
  have q := H.pure₃ hf k hx (H.pump_pure H.one hf k) (H.pump_pure H.two hf k)
  have he : Ev (t.mask * φ = fun y =>
      t.load * (φ y * t.stamp 1 y * star (t.stamp 2 y))) := by
    evt []
    funext y
    rw [Pi.mul_apply, mask]
    ring
  evrw [he]
  exact q

theorem flying {v : ℋ (X 3)} (hv : Velocity T.kind E.v v)
    (k : ℋ ℤ) {x : ℋ (ℝ → Profile)}
    (hx : Flying T E.d e v x) :
    Flying T E.d e' v (fun s => t.forward (T.f s) k (x s)) := by
  evrw [← H.inEnd] at hx
  evrw [← H.outEnd]
  exact H.flying₃ hv k hx (H.pump_flying H.one hv k) (H.pump_flying H.two hv k)

theorem twins (hs : Shift P k k') {z : ℋ ℂ} (hx : Twins P E.d e k z x y) :
    Twins P E.d e' (k+δ) z (t.forward P.f k x) (t.forward P.g k' y) := by
  evrw [← H.inEnd] at hx
  evrw [← H.outEnd]
  have h := H.twins₃ hs hx (H.pump_twins H.one hs) (H.pump_twins H.two hs)
  simp only [star_one, mul_one] at h
  exact h

theorem ticket (hx : Seen R E.d e.socket k x) :
    let z : ℋ Profile := spin t.tone (t.forward R.r.lf k x)
    Ball E E.d t.dst.socket z ∧ Job.Ticket t.job R.r k t.key z := by
  evrw [← H.inEnd] at hx
  exact H.ticket₃ H.one hx (H.pump_seen H.one R k) (H.pump_seen H.two R k)

theorem deliver
    (only : Ev (t.job.gate.rowsFor (t.job.shape.out t.key) = {t.key}))
    (hx : Seen R E.d e.socket k x) :
    Delivered R E.d e'.socket (k+δ) (spin t.tone (t.forward R.r.lf k x)) := by
  obtain ⟨b, q⟩ := H.ticket hx
  evrw [← H.outEnd]
  exact ⟨b, H.settle_one R.plays H.mem only q⟩

end Through
end Tile

theorem unmodulated [Cur] (c : Collision 3) : chirp = modulate c 0 := by
  simp [chirp, modulate]

/-! ## Fold

Finish an n-fold product synchronously n·D ticks after inputs
(or as specified by destination timing). Base: direct route.
Step: suffix combining first n and last. Route the last signal
directly to the combining tile; multiply, then restore.
-/

namespace Fold

section
variable [Cur]

def tile (d : Fold) : Tile := ⟨d.combine, [], unit, 0⟩

def binary (d : Fold) (f : LF) (k : ℤ) (x y : Profile) :=
  d.tile.op f k ![x, y, d.tile.pump 2 f k]

def factor (d : Fold) (y : X 3) :=
  d.tile.load * star (d.tile.stamp 2 y)

/-- Central multiplier. -/
def mask (d : Fold) : ℕ → Scalar
  | 0 => 0
  | n+1 =>
    if n = 0 then d.direct.mask
    else (d.restore n).mask * d.factor * mask (d.sub n) n * (d.last n).mask

/-- Pared operation. -/
def eval (d : Fold) : ℕ → LF → ℤ → (ℕ → Profile) → Profile
  | 0, _, _, _ => 0
  | n+1, f, k, x =>
    if n = 0 then d.direct.pass f k (x 0)
    else
      (d.restore n).pass f (k+n*D+δ) (d.binary f (k+n*D)
        (eval (d.sub n) n f k x)
        ((d.last n).pass f k (x n)))

end

/-- Fold semantics on nonempty list of signals. -/
structure Good (A : Audience) (E : Mode) (d : ℋ Fold) (n : ℕ) : Prop where
  cal : Cal 1 (d.mask n)
  pure {f : ℋ LF} (hf : GoodLF E f) (k : ℋ ℤ)
      {x : ℋ (ℕ → Profile)} {φ : ℋ (ℕ → Scalar)}
      (hx : ∀ i < n, Pure E E.d (d.src i) (x i) (φ i)) :
    Pure E E.d d.dst (d.eval n f k x) (d.mask n * ∏ i ∈ Finset.range n, φ i)
  flying {T : Trail E} {v : ℋ (X 3)} (hv : Velocity T.kind E.v v)
      (k : ℋ ℤ) {x : ℋ (ℝ → ℕ → Profile)}
      (hx : ∀ i < n, Flying T E.d (d.src i) v (fun t => x t i)) :
    Flying T E.d d.dst v (fun t => d.eval n (T.f t) k (x t))
  twins {P : Pairing E} {k k' : ℋ ℤ} (hs : Shift P k k')
      {z : ℋ ℂ} {x y : ℋ (ℕ → Profile)}
      (hx : ∀ i < n, Twins P E.d (d.src i) k z (x i) (y i)) :
    Twins P E.d d.dst (k+d.ticks) (z^n)
      (d.eval n P.f k x) (d.eval n P.g k' y)
  deliver {R : Performance E A} {k : ℋ ℤ} {x : ℋ (ℕ → Profile)}
      (hx : ∀ i < n, Given R E.d (d.src i).socket k (x i)) :
    Delivered R E.d d.dst.socket (k+d.ticks) (d.eval n R.r.lf k x)

open Relay (model)

section
variable [Cur] (d : Fold) (n : ℕ)

theorem scene : d.tile.scene = model := single_scene ..

theorem in0 : d.tile.src 0 = (d.sub n).dst := by
  unfold Tile.src
  rw [scene]
  change (⟨_, (modelFrame 0).mm unit⟩ : End) = _
  rw [unit, Mat.mm_one]; rfl

theorem in1 : d.tile.src 1 = (d.last n).dst := by
  unfold Tile.src
  rw [scene]
  change (⟨_, (modelFrame 1).mm unit⟩ : End) = _
  rw [unit, Mat.mm_one]; rfl

theorem timed (k : ℤ) : k + n*D + δ + (d.restore n).ticks = k + d.ticks := by
  simp only [restore]; omega

end

variable {E : Mode} {A : Audience} {d : ℋ Fold} {n : ℕ}

private theorem calibrated [Ladder] [Shop] (h : Tile.Lit A E d.tile) (p : Tile.Pump d.tile 2) :
    Cal 1 d.factor := by
  have q := (h.stamp p).conj.scale h.load_fixed
  have e : Ev (d.tile.load * star (d.tile.amp 2) = 1) := by
    evt []
    rw [Tile.load, scene]
    change _ * star (star _) = _
    rw [star_star]
    exact mul_inv_cancel₀ (screen_ne model_ok straight_ok)
  evrw [e] at q
  exact q

variable [Ladder] [Shop]

private theorem unit_step (q : Route.Armed A d.direct) : Good A E d 1 where
  cal := by
    unfold mask
    exact q.cal
  pure hf k _ _ hx := by
    simp only [eval, mask, ite_true, Finset.range_one, Finset.prod_singleton]
    exact q.pure hf k (hx 0 (by decide))
  flying hv k _ hx := by
    simp only [eval, ite_true]
    exact q.flying hv k (hx 0 (by decide))
  twins hs _ _ _ hx := by
    simp only [eval, ite_true, pow_one]
    exact q.twins hs (hx 0 (by decide))
  deliver hx := by
    simp only [eval, ite_true]
    exact q.deliver (hx 0 (by decide))

private theorem step (hn : n ≠ 0) (ih : Good A E (d.sub n) n)
    (last : Route.Armed A (d.last n))
    (h : Tile.Lit A E d.tile) (pump : Tile.Pump d.tile 2)
    (restore : Route.Armed A (d.restore n)) :
    Good A E d (n+1) where
  cal := by
    simp only [mask, ite_eq_right hn]
    simpa only [one_mul] using ((restore.cal.mul (calibrated h pump)).mul ih.cal).mul last.cal
  pure hf k _ _ hx := by
    simp only [eval, mask, ite_eq_right hn]
    have l := ih.pure hf k (fun i hi => hx i (Nat.lt_succ_of_lt hi))
    have r := last.pure hf k (hx n (Nat.lt_succ_self _))
    evrw [← Ev.all (d.in0 n)] at l
    evrw [← Ev.all (d.in1 n)] at r
    have o := restore.pure hf (k+n*D+δ)
      (h.pure₃ hf (k+n*D) l r (h.pump_pure pump hf (k+n*D)))
    refine o.change (fun y => ?_)
    apply Bd.zero.congr
    evt []
    rw [Finset.prod_range_succ]
    simp only [Pi.sub_apply, Pi.mul_apply, factor]
    ring
  flying hv k _ hx := by
    simp only [eval, ite_eq_right hn]
    have l := ih.flying hv k (fun i hi => hx i (Nat.lt_succ_of_lt hi))
    have r := last.flying hv k (hx n (Nat.lt_succ_self _))
    evrw [← Ev.all (d.in0 n)] at l
    evrw [← Ev.all (d.in1 n)] at r
    exact restore.flying hv _
      (h.flying₃ hv _ l r (h.pump_flying pump hv _))
  twins hs _ _ _ hx := by
    simp only [eval, ite_eq_right hn, pow_succ]
    have l := ih.twins hs (fun i hi => hx i (Nat.lt_succ_of_lt hi))
    have r := last.twins hs (hx n (Nat.lt_succ_self _))
    evrw [← Ev.all (d.in0 n)] at l
    evrw [← Ev.all (d.in1 n)] at r
    have add := hs.add (n*D)
    have q := restore.twins (add.add δ)
      (h.twins₃ add l r (h.pump_twins pump add))
    simp only [timed, star_one, mul_one] at q
    exact q
  deliver {R} {k} {_} hx := by
    simp only [eval, ite_eq_right hn]
    have l := ih.deliver (fun i hi => hx i (Nat.lt_succ_of_lt hi))
    have r := last.deliver (hx n (Nat.lt_succ_self _))
    have q := h.deliver₃ pump (Ev.all rfl) Job.mono_only l.seen r.seen
      (h.pump_seen pump R _)
    evrw [← Ev.all (d.timed n k)]
    exact restore.deliver q.given

theorem good (h : Staged A (d.plan n)) (hn : 0 < n) : Good A E d n := by
  induction n, hn using Nat.le_induction generalizing d with
  | base =>
    simp only [plan, ite_true] at h
    exact unit_step h.route
  | succ n hn ih =>
    simp only [plan, ite_eq_right (Nat.ne_of_gt hn)] at h
    let key := h.left.right.job.mono_key
    have lit : Tile.Lit A E d.tile := {
      toKey := key
      framed := framed_const frame_unit
      tx_here := Ev.all rfl
      phase_here := Ev.all (unmodulated _)
      price := Ev.all rfl
      bd := Bd.zero
    }
    exact step (Nat.ne_of_gt hn) (ih h.left.left.left) h.left.left.right.route
      lit (key.pumps 2) h.right.route

end Fold

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Blue
