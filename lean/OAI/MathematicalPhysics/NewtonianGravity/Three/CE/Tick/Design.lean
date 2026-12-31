module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CE.TickSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CE.Bridge
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CK.SeatBounds
public import OAI.MathematicalPhysics.NewtonianGravity.PowerBound
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Fast
import OAI.MathematicalPhysics.NewtonianGravity.Three.KnobTac
import OAI.MathematicalPhysics.NewtonianGravity.Three.ProgramNC
import OAI.MathematicalPhysics.NewtonianGravity.Three.Macro.Expand
import OAI.MathematicalPhysics.NewtonianGravity.Three.Interpolation
import OAI.MathematicalPhysics.NewtonianGravity.Three.Exact

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CE.Tick

open Filter NC Mask Two Final
open CC (Packet)
open scoped FastNormed FastCore

/-!
## Tick kit

Inputs to the nominal tick construction at fixed knobs and ROM. Below we
supply these inputs, paying also for the deck and its segmentation into
the packet blocks ("pre" and "post") and the calibrated reset.

Thus the tick construction itself deals only with the slot paths. `Kit.Here`
is the package of properties at one row (setting and size), enough for
soundness. Prediction also uses the uniform hypotheses in `Kit.Valid`.
-/

@[expose] public section

section Deck

variable {D : Dim} {A : CB.Alphabet D.d} {E : CB.Engine A} (k : Knobs)

/-- Reset address. -/
abbrev middle (n : ℕ) := Use.tick.off k n

/-- Post-block address. -/
def after (R : ResetPlan E) (j : Job D) : ℕ :=
  middle k j.n + (R.ops j).length

def addr (R : ResetPlan E) (post : Bool) (j : Job D) : ℕ :=
  bif post then after k R j else 0

def tokens (R : ResetPlan E) (post : Bool) (j : Job D) : ℕ :=
  bif post then span k j.n - after k R j else middle k j.n

end Deck

structure Kit (D : Dim) where
  A : CB.Alphabet D.d
  E : CB.Engine A
  he : E.Spec
  k : Knobs
  strong : k.Strong
  S : Setup D
  l : Lab E
  rom : ℕ
  packet : CC.Packet
  c : Row D → Controller (Cmd D.d)
  R : ResetPlan E
  paths : Bool → Priv D → State → Macro.StrictPath E

attribute [instance] Kit.strong

namespace Kit

variable {D : Dim} (B : Kit D) (i : Row D)

abbrev M := machine B.k B.c i

abbrev ctx := Setting.ctx B.S B.k

abbrev p : Priv D := ⟨i.1, B.rom, i.2⟩

abbrev reset := B.R.run (B.p i)

abbrev path (post) := B.paths post (B.p i)

abbrev value := B.packet.value i.1

abbrev a := ref B.l B.k i

abbrev o : Loc D.d := (B.a i, 0)

abbrev g := B.l.g i.1

abbrev track := B.l.track true i.1

abbrev h := B.k.h i.1

abbrev reach := Packet.reach B.k i.1

abbrev δ := CC.δ B.k i.1

abbrev P (e : ℝ) := scaleL i.1 ^ e

abbrev X (q : ℝ) := P i (q * B.k.A)

abbrev b (j : ℕ) := P i (B.k.lo j)

abbrev r (j : ℕ) := P i (-B.k.lo j)

def slots (post) := tokens B.k B.R post (B.p i).job * B.E.time (B.k.width i.1)

structure Here : Prop where
  -- Calibration and footprint
  rv : B.R.Valid B.S B.k .tick i.1 (B.p i)
  trace : B.R.Trace B.l B.k .tick (B.p i)
  room : after B.k B.R (B.p i).job ≤ span B.k i.1
  post_pos : 0 < B.slots i true
  short (post) : B.slots i post ≤ B.b i 31500
  machine : (B.M i).OK (Mask.arity (Cmd D.d))
  -- Packet properties
  value (x) : |B.value i x| ≤ 1
  erasable (x) : ∃ g, ABound 1 g 0 1 ∧
    ∀ s, B.value i (CC.deletion B.k i.1 s x) = g (Mask.mute (B.δ i ^ 2) s)
  prePost (post x) : (B.M i).Valid x →
    B.packet.ExactPath B.E B.k (B.p i) false post
      (addr B.k B.R post (B.p i).job) (tokens B.k B.R post (B.p i).job)
      (B.M i) x (B.path i post x)
  locality (post ptr j) : j < B.slots i post →
    ∃ C, C ≤ B.b i 45000 ∧ Packet.Locality B.k i.1 (B.M i) C (B.path i post) ptr j
  -- Seat, bridge and laboratory
  seats : CK.SeatBounds B.E B.k i.1
  bridge : ∃ δ, B.r i 45000 ≤ δ ∧ Bridge.Transfers B.l B.k δ i.1
  through : B.l.ThroughBounds B.k i.1
  calm : Calm B.l B.k i.1
  close : dist (B.a i) B.l.ref ≤ B.X i (-1.0399)
  -- Background estimates
  hb : PowBase (scaleL i.1) (B.k.lo 50000)
  tiny : B.δ i ≤ B.r i 39000
  rad : B.r i 45000 ≤ B.l.rad
  spin : ‖B.l.j‖ ≤ B.b i 45000
  bil : ‖Prim.bil (0 : Rn D.d)‖ ≤ B.b i 45000

structure Valid : Prop where
  here : ∀ᶠ i in B.ctx.l, B.Here i
  lab : B.l.Good B.k
  plan : B.R.Spec B.S B.l B.k .tick
  packet : B.packet.Good B.k
  runsPath {α : Type} {C : Ctx α} {q} : Ext B.ctx C q →
    ∀ (post) {x}, Runs .nc C x →
      (∀ᶠ j in C.l, (B.M (q j)).Valid (x j)) →
      Macro.RunsPath (.rate (B.k.lo 31600)) C (fun j => B.path (q j) post (x j))

def Solvable : Prop :=
  ∃ T, Family B.l B.k B.S B.M T ∧ Hatches B.l B.k B.S B.packet B.rom B.M T

end Kit

end

/-!
## Instructions and specialization

Fill the tick lane by putting the pre-block at address 0, then
the calibrated reset, then the post-block up through the last address
of the lane. At this stage the ROM is still an input. When loading holds,
we get valid inputs to the nominal tick construction.
-/

namespace Kit

variable {D : Dim} {A : CB.Alphabet D.d} {E : CB.Engine A}
    {k : Knobs} {S : Setup D} {l : Lab E} {R : ResetPlan E}

/-! ### Lengths -/

private theorem base (k : Knobs) :
    ∀ᶠ n in atTop, PowBase (scaleL n) (k.lo 50000) := by
  filter_upwards [eventually_gt_atTop 0, big (k.lo_pos 50000) 2] with n hn hb
  exact ⟨one_lt_pow₀ one_lt_two hn.ne', hb⟩

private theorem room {j : Job D} (h : (R.ops j).length ≤ span k j.n / 16) :
    after k R j ≤ span k j.n ∧
    ∀ post, middle k j.n ≤ tokens k R post j := by
  have : middle k j.n + after k R j ≤ span k j.n := by
    change span k j.n / 4 + (span k j.n / 4 + _) ≤ _
    omega
  refine ⟨(Nat.le_add_left ..).trans this, fun post => ?_⟩
  cases post
  · exact le_rfl
  · exact Nat.le_sub_of_add_le this

private theorem token_le (post) (j : Job D) : tokens k R post j ≤ span k j.n := by
  cases post
  · exact Nat.div_le_self _ _
  · exact Nat.sub_le ..

private theorem plenty [k.Strong] (hr : R.Spec S l k .tick) (post) :
    ∀ᶠ j in (Job.ctx D).l, k.stripLen j.n ≤ tokens k R post j := by
  filter_upwards [hr.short, (Job.tendsto D).eventually (base k)] with j hj hb
  refine le_trans ((Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr ?_) ((room hj).2 post)
  unfold Knobs.stripLen
  suffices (2 : ℝ) ^ ⌈k.lo 32400 * j.n⌉₊ * 4 ≤ 2 ^ k.width j.n by
    exact_mod_cast this
  unfold Knobs.width
  power_bound hb [pow_ceil_le (k.lo_pos 32400).le j.n] [le_pow_ceil k.ν j.n]
  · positivity
  · cost

private theorem short (B : Kit D) (ht : B.E.K * B.k.ν < B.k.lo 31900) :
    ∀ᶠ i in B.ctx.l, ∀ post, B.slots i post ≤ B.b i 31500 := by
  have hv := (B.k.rate_width.nsmul B.E.K).size_two_pow.eventually_lt_exp
    (Setting.tendsto_ctx B.S B.k) ht
  have ht := Setting.tendsto_ctx B.S B.k
  filter_upwards [ht.eventually (base B.k), hv,
      (B.k.tendsto_width.comp ht).eventually (eventually_ge_atTop B.E.min)]
    with i hb hv hw post
  have h₁ : (tokens B.k B.R post (B.p i).job : ℝ) ≤ P i B.k.ν * 2 := by
    refine (Nat.cast_le (α := ℝ)).mpr (token_le post _) |>.trans ?_
    rw [span, Nat.cast_pow, Nat.cast_ofNat]
    exact pow_ceil_le (B.k.lo_pos _).le i.1
  have h₂ : (B.E.time (B.k.width i.1) : ℝ) ≤ B.b i 31900 :=
    (Nat.cast_le.mpr (B.he.time_le _ hw)).trans hv.le
  rw [slots, Nat.cast_mul]
  power_bound hb [h₁, h₂]
  · positivity
  · positivity
  · cost

/-! ### The two blocks -/

/-- Packet compiler outputs. -/
private structure Block (S : Setup D) (k : Knobs)
    (P : Packet) (c : Row D → Controller (Cmd D.d))
    (R : ResetPlan E) (post : Bool)
    (ops : Job D → List (CB.Op A)) (path : Priv D → State → Macro.StrictPath E)
    (C : ℝ) : Prop where
  index : Index .nc (Job.ctx D) ops
  length : ∀ᶠ j in (Job.ctx D).l, (ops j).length = tokens k R post j
  runs {α : Type} {G : Ctx α} {p} : Ext (Priv.ctx S k) G p →
    ∀ {x}, Runs .nc G x →
      (∀ᶠ j in G.l, (machine k c ((p j).n, (p j).s)).Valid (x j)) →
      Macro.RunsPath (.rate (k.lo 31600)) G (fun j => path (p j) (x j))
  loaded : ∀ᶠ p in (Priv.ctx S k).l,
    Macro.Deck E (p.job.boot k) false (addr k R post p.job) (ops p.job) →
      let M := machine k c (p.n, p.s)
      (∀ x, M.Valid x →
          P.ExactPath E k p false post (addr k R post p.job) (tokens k R post p.job)
            M x (path p x)) ∧
      ∀ ptr j, j < tokens k R post p.job * E.time (k.width p.n) →
        Packet.Locality k p.n M C (path p) ptr j

private theorem blocks [k.Strong] (hr : R.Spec S l k .tick)
    {P : Packet} (hp : P.Compiles E k)
    {c} (hc : Output (Setting.ctx S k) k Cmd.blank Cmd.hatch c)
    (post) :
    ∃ ops path C, Block S k P c R post ops path C := by
  have hn : Runs .nc (Job.ctx D) Job.n := Runs.n (C := Job.ctx D)
  have hs : Runs .nc (Job.ctx D) (fun j => span k j.n) := by
    have : (Job.ctx D).Poly Job.n := IsPoly.self
    unfold span
    nc
  have hm : Runs .nc (Job.ctx D) (fun j => middle k j.n) := hs.div (.const 4)
  have ha : Runs .nc (Job.ctx D) (after k R) := hm.add hr.index.length
  have ha' : Runs .nc (Job.ctx D) (addr k R post) := by
    cases post
    · exact Runs.const 0
    · exact ha
  have hn' : Runs .nc (Job.ctx D) (tokens k R post) := by
    cases post
    · exact hm
    · exact hs.sub ha
  obtain ⟨ops, path, C, hix, hl, hr, _, hd⟩ :=
    hp S false post _ _ _ ha' hn' (plenty hr post) (hc.lift (Priv.ext_setting S k))
  exact ⟨ops, path, C, hix, hl, hr, hd⟩

private def combine (R : ResetPlan E) (ops : Bool → Job D → List (CB.Op A)) (j : Job D) :=
  (ops false j ++ R.ops j) ++ ops true j

variable {B : Kit D} {ops : Bool → Job D → List (CB.Op B.A)} {C : Bool → ℝ}

private abbrev Blocks (B : Kit D) (ops : Bool → Job D → List (CB.Op B.A)) (C : Bool → ℝ) :=
  ∀ z, Block B.S B.k B.packet B.c B.R z (ops z) (B.paths z) (C z)

/-- Loaded instructions split into their three parts. -/
private theorem deck (hr : B.R.Spec B.S B.l B.k .tick) (blocks : Blocks B ops C)
    (h : Macro.Loads B.E B.k false (combine B.R ops) B.rom) :
    ∀ᶠ j in (Job.ctx D).l, j.rom = B.rom →
      B.R.Loaded B.k .tick j ∧
      ∀ z, Macro.Deck B.E (j.boot B.k) false (addr B.k B.R z j) (ops z j) := by
  filter_upwards [hr.short, (blocks false).length, (blocks true).length, h]
    with j hshort hpre hpost h hj
  change (ops false j).length = middle B.k j.n at hpre
  have hlen : 0 + (ops false j ++ B.R.ops j).length = after B.k B.R j := by
    rw [zero_add, List.length_append, hpre, after]
  unfold combine at h
  have hall := h hj (by
    rw [List.length_append, ← zero_add (ops false j ++ B.R.ops j).length, hlen, hpost]
    exact (Nat.add_sub_of_le (room hshort).1).le)
  refine ⟨?_, ?_⟩
  · have hb := hall.left.right
    rw [hpre, zero_add] at hb
    exact hb
  · intro z
    cases z
    · exact hall.left.left
    · have hb := hall.right
      rw [hlen] at hb
      exact hb

/-! ### Assembly -/

private theorem eventually_lower {u : ℝ} (k : Knobs) (hu : 0 < u) :
    ∀ᶠ n in atTop, scaleL n ^ (-k.lo 45000) ≤ u := by
  filter_upwards [big (k.lo_pos 45000) u⁻¹] with n h
  rw [Real.rpow_neg (by positivity)]
  exact (inv_le_comm₀ (by positivity) hu).mpr h

private theorem valid
    (hr : B.R.Spec B.S B.l B.k .tick)
    (blocks : Blocks B ops C)
    (hd : Macro.Loads B.E B.k false (combine B.R ops) B.rom)
    (ht : B.E.K * B.k.ν < B.k.lo 31900)
    (htiny : B.k.lo 39000 ≤ B.k.lo 14500 / B.k.K)
    (hl : B.l.Good B.k)
    (he : B.l.ref.2 = B.S.w.1)
    (hp : B.packet.Good B.k)
    (hc : Output B.ctx B.k Cmd.blank Cmd.hatch B.c)
    (seats : CK.Seats B.E B.k) :
    B.Valid := by
  have e : Ext (Priv.ctx B.S B.k) B.ctx B.p := Priv.fromSetting ..
  refine ⟨?_, hl, hr, hp, fun e' post => (blocks post).runs (e.trans e')⟩
  obtain ⟨δ, hδ, bridge⟩ := Bridge.transfers B.he hl
  obtain ⟨_, _, _, bounds⟩ := hl.bounds
  have en := Setting.tendsto_ctx B.S B.k
  have ep := e.tendsto
  have ej := ((Priv.ext_job B.S B.k).trans e).tendsto
  have pos := B.k.lo_pos 45000
  filter_upwards [
      ej.eventually hr.short, ej.eventually (deck hr blocks hd), ej.eventually (plenty hr true),
      ep.eventually (Priv.good B.S B.k), ep.eventually hr.trace,
      ep.eventually (eventually_all.mpr fun z => (blocks z).loaded),
      (B.k.tendsto_width.comp en).eventually (eventually_ge_atTop B.E.min),
      en.eventually hp.bound, en.eventually hp.erasable, hc.ok,
      en.eventually seats, en.eventually bridge,
      en.eventually (eventually_lower _ hδ),
      en.eventually bounds, en.eventually hl.calm, short B ht, en.eventually (base B.k),
      en.eventually (eventually_all.mpr fun z => big pos (C z)),
      en.eventually (eventually_lower _ hl.rad),
      en.eventually (big pos ‖B.l.j‖), en.eventually (big pos ‖Prim.bil (0 : Rn D.d)‖)]
    with i hshort deck enough hi trace paths wide value erasable ok seats bridge dlow
      bounds calm footprint hb hC rad spin bil
  obtain ⟨dr, dz⟩ := deck rfl
  refine {
    rv := ⟨rfl, hi, dr⟩
    trace := trace dr
    room := (room hshort).1
    post_pos := Nat.mul_pos (lt_of_lt_of_le (Nat.two_pow_pos _) enough) (B.he.time_pos _ wide)
    short := footprint
    machine := ok.prog.toMealy _
    value, erasable
    prePost := fun z => (paths z (dz z)).1
    locality := fun z ptr j hj => ⟨C z, hC z, (paths z (dz z)).2 _ _ hj⟩
    seats
    bridge := ⟨δ, dlow, bridge⟩
    through := bounds.through
    calm
    close := ?_
    hb
    tiny := Real.rpow_le_rpow_of_exponent_le hb.one_lt.le (neg_le_neg htiny)
    rad, spin, bil
  }
  rw [a, ref, Prod.dist_eq, he]
  exact max_le (by rw [Lab.j, dist_self]; positivity) hi.setting.mass

/-- Reduction to the valid-kit problem. -/
public theorem compile (solve : ∀ {D} (B : Kit D), B.Valid → B.Solvable)
    (calib : CalibrationTheorem) :
    Contract := by
  intro D A E bands spec
  have budget : ∀ᶠ k : Knobs in hierarchy,
      E.K * k.ν < k.lo 31900 ∧ k.lo 39000 ≤ k.lo 14500 / k.K := by knobs
  filter_upwards [calib E bands spec, CK.eventually_seats spec, Knobs.eventually_strong, budget]
  rintro k hcal seat strong ⟨ht, htiny⟩ S l hl he P hp pkt c hc
  obtain ⟨R, hr⟩ := hcal S l hl he .tick
  choose ops path C block using blocks hr pkt hc
  refine ⟨combine R ops, ((block false).index.append hr.index).append (block true).index, ?_⟩
  intro rom hd
  let B : Kit D := ⟨A, E, spec, k, strong, S, l, rom, P, c, R, path⟩
  exact solve B (valid hr block hd ht htiny hl he hp hc seat)

end Kit

public section

/-!
## Design of the nominal tick

The calibrated region has seat-to-seat offset map on level W offsets.
Across it, the packet sits in a position translation by its value (at
the live scale). This conjugates the calibrated `core` by a translation,
giving `level`. Passing to h-units and removing whole turns gives the
comparison error.

This accounting uses calibration *with* the slot biases of both packet
blocks. In individual slot formulas we also keep track of which blocks have
actually executed. Thus to enter the reset we right-multiply by the pre-bias
(and the packet translation); to enter the post-block we use `level` but
cancel off the post-bias. The post-block then applies the commanded shear,
at the end having paid all biases.

We prove here that the path pieces match and give overall the command times
the comparison error, in h-units with the turns restored.
-/

namespace Kit

variable {D : Dim} (B : Kit D) (i : Row D)

@[expose] section

/-! ### Arrows -/

def shift (v : ℝ) : Arr D.d :=
  (Packet.trans (B.k.live i.1 * v)).arr (B.l.s i.1)

def level (v : ℝ) : Arr D.d :=
  (B.shift i v)⁻¹ * (B.reset i).core * B.shift i v

abbrev U : Arr D.d :=
  unit D.d (B.l.s i.1) (B.h i)

abbrev sym : Prim D.d :=
  symmetric D.d (hScale (B.l.s i.1) (B.h i))

abbrev laps : ℤ := (B.reset i).laps

def comparison : Comparison D where
  map v := (whole (B.laps i))⁻¹ * ((B.U i)⁻¹ * (B.level i v * B.U i))
  response := (B.reset i).response
  laps := B.laps i

/-- Bias for one packet block. -/
abbrev bias (post) := drift B.l true i.1 (B.slots i post)

/-- Right factor for reset. -/
def enter (v) := B.bias i false * B.shift i v

/-- Right factors for pre and post packets. -/
def feed (post : Bool) (v) :=
  bif post then (B.bias i true)⁻¹ * B.level i v else 1

abbrev place := B.packet.place B.E B.k (B.p i)

abbrev flag := Packet.flag (B.M i)

def start (x) := (B.place i false 0 (B.flag i x) x).arr (B.l.s i.1)

def arrival (x) :=
  (B.place i ((B.M i).emit x).isHatch 0 (B.flag i x) x).arr (B.l.s i.1)

/-! ### Trails -/

abbrev bare (post x) := Bridge.convert B.l true i.1 (B.path i post x)

def side (post x) :=
  (B.bare i post x).right (B.feed i post (B.value i x))

def middleTrail (v) := (B.reset i).trail.right (B.enter i v)

def trail (x) :=
  (B.side i false x).append ((B.middleTrail i (B.value i x)).append (B.side i true x))

abbrev index := B.R.long (B.p i)

abbrev rlen := (B.reset i).trail.len

def middleRead (v) :=
  readout (B.g i) ((B.middleTrail i v).loc (B.index i)) (B.o i)

open scoped Classical in
def matched : PC D.d :=
  if hf : B.R.Full B.l B.k (B.p i) then hf.match_near.choose else 0

def book : Book D where
  cmp := B.comparison i
  len := B.slots i false + (B.rlen i + B.slots i true)
  long := B.slots i false + B.index i
  longRead := (B.matched i, (B.middleRead i 0).2)

def tick : Data B.E :=
  ⟨B.book i, B.trail i, B.value i, B.start i, B.arrival i⟩

end

/-! ### Exact identities -/

theorem h_pos : 0 < B.h i := grain_pos _ _

theorem join (x) (hne : (B.M i).emit x ≠ Cmd.hatch) : B.start i x = B.arrival i x := by
  rw [arrival, Cmd.isHatch, decide_eq_false hne]; rfl

theorem hatches :
    Hatches B.l B.k B.S B.packet B.rom B.M B.tick := by
  refine Eventually.of_forall fun j x _ he => ?_
  change B.start j x = _ ∧ B.arrival j x = _
  rw [arrival, start, flag, Packet.flag, he]
  exact ⟨rfl, rfl⟩

/-- The hatch bit controls lane change at the boundary. -/
private theorem place_span (x) :
    (B.place i false (span B.k i.1) (B.flag i x) x).arr (B.l.s i.1) =
      B.arrival i x := by
  unfold arrival place Packet.place seat
  let b := (B.p i).job.boot B.k
  rw [show span B.k i.1 = 2 ^ b.width from rfl, Macro.seam_end]
  unfold flag Packet.flag
  cases ((B.M i).emit x).isHatch <;> simp

private theorem bias_commute (post) (a) : Commute (B.bias i post) a :=
  drift_commute ..

private theorem action_unit (c) :
    (Packet.action B.k i.1 c).arr (B.l.s i.1) * B.U i =
      B.U i * command B.l B.k i.1 c :=
  arr_rescale (c.good _).real _ (B.h_pos i).ne'

private theorem level_unit (v) :
    B.level i v * B.U i =
      B.U i * (whole (B.laps i) * (B.comparison i).map v) := by
  simp only [comparison, mul_inv_cancel_left]

namespace Here

variable {B i} (g : B.Here i)
include g

private theorem extra :
    B.R.extra B.l B.k .tick (B.p i).job = B.bias i false * B.bias i true := by
  unfold bias
  rw [← drift_add, slots, slots, ← add_mul]
  have hr := g.room
  unfold after at hr
  have : tokens B.k B.R false (B.p i).job + tokens B.k B.R true (B.p i).job =
      span B.k i.1 - (B.R.ops (B.p i).job).length := by
    change middle B.k i.1 + (span B.k i.1 - (middle B.k i.1 + _)) = _
    change middle B.k i.1 + _ ≤ _ at hr
    omega
  rw [this]
  rfl

theorem seat (lane off mem) : CK.PlaceBound B.k i.1
    (CE.seat B.E B.k (B.p i) lane off mem) :=
  g.seats.seat (B.p i) rfl lane off mem

theorem place_good (lane off mem x) :
    (B.place i lane off mem x).Good :=
  (g.seat ..).good.mul (Packet.trans_good _)

private theorem place_split (lane off mem x) :
    (B.place i lane off mem x).arr (B.l.s i.1) =
      (CE.seat B.E B.k (B.p i) lane off mem).arr (B.l.s i.1) * B.shift i (B.value i x) :=
  Lift.arr_mul _ (g.seat ..).good.real (Packet.trans_good _).real

variable {x} (hx : (B.M i).Valid x)
include hx

theorem path_len (post) : (B.path i post x).len = B.slots i post :=
  (g.prePost post _ hx).length

private theorem side_len (post) : (B.side i post x).len = B.slots i post :=
  g.path_len hx post

theorem trail_len : (B.trail i x).len = (B.book i).len := by
  rw [trail, Trail.append_len, Trail.append_len, g.side_len hx, g.side_len hx]
  rfl

theorem path_start (post) :
    (B.path i post x).start = B.place i false (addr B.k B.R post (B.p i).job)
      (bif post then 0 else B.flag i x) x :=
  (g.prePost post _ hx).start

private theorem pre_stop :
    (B.path i false x).stop = B.place i false (middle B.k i.1) 0 x := by
  rw [← zero_add (middle B.k i.1)]
  exact (g.prePost false _ hx).stop

private theorem post_stop :
    (B.path i true x).stop =
      B.place i false (span B.k i.1) (B.flag i ((B.M i).step x)) ((B.M i).step x) *
        Packet.action B.k i.1 ((B.M i).emit x) := by
  rw [← Nat.add_sub_of_le g.room]
  exact (g.prePost true _ hx).stop

theorem post_arr :
    (B.path i true x).stop.arr (B.l.s i.1) =
      B.arrival i ((B.M i).step x) *
        (Packet.action B.k i.1 ((B.M i).emit x)).arr (B.l.s i.1) := by
  rw [g.post_stop hx, Lift.arr_mul _ (g.place_good ..).real
    (CC.Live.good_action ..).real, B.place_span]

private theorem pre_end :
    (B.side i false x).stop = (B.middleTrail i (B.value i x)).start := by
  rw [side, Trail.right_stop, bare, Bridge.convert_stop, Bool.cond_true, g.path_len hx, feed,
    Bool.cond_false, mul_one, g.pre_stop hx, g.place_split, middleTrail, Trail.right_start]
  have hs : (B.reset i).trail.start = _ := g.trace.calibrated.start
  rw [hs, enter]
  exact (B.bias_commute i false _).left_comm _

theorem middle_end :
    (B.middleTrail i (B.value i x)).stop = (B.side i true x).start := by
  have hs : (B.reset i).trail.stop = B.R.dst B.l B.k .tick (B.p i) *
      _ * (B.reset i).core := g.trace.calibrated.stop
  rw [middleTrail, Trail.right_stop, hs, g.extra, mul_inv_rev, enter, side, Trail.right_start,
    bare, Bridge.convert_start, Bool.cond_true, g.path_start hx, g.place_split, feed, level]
  simp only [mul_assoc, Bool.cond_true]
  rw [(B.bias_commute i false (B.reset i).core).symm.left_comm, inv_mul_cancel_left,
    (B.bias_commute i true (B.shift i _)).inv_left.symm.left_comm, mul_inv_cancel_left]
  rfl

theorem pre_end' :
    (B.side i false x).stop =
      ((B.middleTrail i (B.value i x)).append (B.side i true x)).start := by
  rw [g.pre_end hx, Trail.append_start _ _ (g.middle_end hx)]

theorem trail_start : (B.trail i x).start = B.start i x := by
  rw [trail, Trail.append_start _ _ (g.pre_end' hx), side, Trail.right_start, feed, Bool.cond_false,
    mul_one, bare, Bridge.convert_start, Bool.cond_true, g.path_start hx]
  rfl

theorem trail_stop :
    (B.trail i x).stop * B.U i =
      B.arrival i ((B.M i).step x) * B.U i * command B.l B.k i.1 ((B.M i).emit x) *
        whole (B.laps i) * (B.comparison i).map (B.value i x) := by
  rw [trail, Trail.append_stop, Trail.append_stop, side, Trail.right_stop, bare,
    Bridge.convert_stop, g.path_len hx, Bool.cond_true, feed, Bool.cond_true]
  rw [show drift B.l true i.1 (B.slots i true) = B.bias i true from rfl,
    (B.bias_commute i true _).eq, mul_assoc _ (B.bias i _), mul_inv_cancel_left, g.post_arr hx,
    mul_assoc, B.level_unit, ← mul_assoc, mul_assoc _ _ (B.U i), B.action_unit]
  simp only [mul_assoc]

end Here
end Kit

/-!
## Slot indexing

Using the lengths alone, split slot indices into three regions. Each has
a bare block trail and a right adapter depending only on packet value.
-/

namespace Kit

variable {D : Dim}

/-- `none`: calibrated reset. `some post`: pre- or post-block. -/
abbrev Zone := Option Bool

variable (B : Kit D) (i : Row D)

@[expose] section

def raw (z : Zone) (x) :=
  z.elim (B.reset i).trail (fun post => B.bare i post x)

def adapter (z : Zone) :=
  z.elim (B.enter i) (B.feed i)

/-- Definitional common form of `middleTrail` and `side`. -/
def piece (z x) :=
  (B.raw i z x).right (B.adapter i z (B.value i x))

def len (z : Zone) :=
  z.elim (B.rlen i) (B.slots i)

/-- Region and index within. Also used at the last boundary after all slots. -/
def cut (j : ℕ) : Zone × ℕ :=
  let q := j - B.slots i false
  if j < B.slots i false then (some false, j)
  else if q < B.rlen i then (none, q)
  else (some true, q - B.rlen i)

end

variable {B i} {j : ℕ} {z : Zone} {s : ℕ}

theorem cut_end (h : B.cut i j = (z, s)) (hj : j ≤ (B.book i).len) :
    s ≤ B.len i z := by
  dsimp only [cut] at h
  change j ≤ B.slots i false + (B.rlen i + B.slots i true) at hj
  split at h
  · cases h
    exact Nat.le_of_lt ‹_›
  split at h
  · cases h
    exact Nat.le_of_lt ‹_›
  cases h
  change _ ≤ B.slots i true
  omega

theorem cut_slot (h : B.cut i j = (z, s)) (hj : j < (B.book i).len) :
    s < B.len i z := by
  dsimp only [cut] at h
  split at h
  · cases h
    assumption
  split at h
  · cases h
    assumption
  cases h
  change _ < B.slots i true
  change j < B.slots i false + (B.rlen i + B.slots i true) at hj
  omega

namespace Here

variable (g : B.Here i)
include g

theorem index_lt : B.index i < B.rlen i :=
  (g.trace.full rfl).lt

theorem long_lt : (B.book i).long < (B.book i).len := by
  change B.slots i false + B.index i < B.slots i false + (B.rlen i + B.slots i true)
  have := g.index_lt
  omega

theorem cut_long : B.cut i (B.book i).long = (none, B.index i) := by
  dsimp only [cut, book]
  rw [Nat.add_sub_cancel_left, ite_eq_right (Nat.not_lt_of_ge (Nat.le_add_right ..)),
    ite_eq_left g.index_lt]

theorem long_iff (h : B.cut i j = (z, s)) :
    j = (B.book i).long ↔ z = none ∧ s = B.index i := by
  constructor
  · rintro rfl
    rw [g.cut_long, Prod.mk.injEq] at h
    exact ⟨h.1.symm, h.2.symm⟩
  · rintro ⟨rfl, rfl⟩
    dsimp only [cut] at h
    split at h
    · cases h
    split at h
    · rw [Prod.mk.injEq] at h
      change j = B.slots i false + B.index i
      omega
    · cases h

theorem len_eq {x} (hx : (B.M i).Valid x) (z) :
    (B.raw i z x).len = B.len i z := by
  cases z with
  | none => rfl
  | some post => exact g.path_len hx post

variable {x} (hx : (B.M i).Valid x)
include hx

private theorem cut_data (h : B.cut i j = (z, s)) :
    (B.trail i x).tag j = (B.raw i z x).tag s ∧
    (B.trail i x).loc j = (B.piece i z x).loc s := by
  dsimp only [trail, Trail.append]
  rw [g.side_len hx]
  rw [show (B.middleTrail i (B.value i x)).len = B.rlen i from rfl]
  dsimp only [cut] at h
  split at h
  · rename_i hj
    cases h
    rw [ite_eq_left hj, ite_eq_left hj]
    exact ⟨rfl, rfl⟩
  rename_i hj
  rw [ite_eq_right hj, ite_eq_right hj]
  split at h
  · rename_i hs
    cases h
    rw [ite_eq_left hs, ite_eq_left hs]
    exact ⟨rfl, rfl⟩
  · rename_i hs
    cases h
    rw [ite_eq_right hs, ite_eq_right hs]
    exact ⟨rfl, rfl⟩

theorem tag (h : B.cut i j = (z, s)) :
    (B.trail i x).tag j = (B.raw i z x).tag s := (g.cut_data hx h).1

theorem loc (h : B.cut i j = (z, s)) :
    (B.trail i x).loc j = (B.piece i z x).loc s := (g.cut_data hx h).2

theorem long_tag (j) (hj : j < (B.trail i x).len) :
    (B.trail i x).tag j = Lab.special B.E ↔ j = (B.book i).long := by
  rw [g.trail_len hx] at hj
  obtain ⟨z, s, h⟩ : ∃ z s, B.cut i j = (z, s) := ⟨_, _, rfl⟩
  rw [g.tag hx h, g.long_iff h]
  cases z with
  | none =>
    exact (g.trace.special s (cut_slot h hj)).trans ⟨fun h => ⟨rfl, h.2⟩, fun h => ⟨rfl, h.2⟩⟩
  | some post =>
    exact ⟨fun h => (by cases h), fun h => by cases h.1⟩

end Here
end Kit

end
end OAI.MathematicalPhysics.NewtonianGravity.Three.CE.Tick
