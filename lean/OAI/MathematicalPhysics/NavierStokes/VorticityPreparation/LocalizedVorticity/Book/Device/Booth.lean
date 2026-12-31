module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Book.Renew
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.TilePassenger
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Cord
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.ShieldStatement

/-!
# Interacting at a booth

Start with a caged Spark tile: the sleeve around an arithmetic
interaction includes a workspace for sleeping unrelated packets.
Fire the **whole** tile on a palette where only the transmitters
are bright; estimate the receiver outputs even though the warehouse
may be marked too (known dark range). This is the `Trial` here.

Fixing encoding profiles, we use a pilot run. Receiver and workspace
slots at inlet just get unit scalars; transmitter lights bounded.
Fire in transparency (mark zero on dark buses). This fixes the
emission and receiver gain, **without** any proxy input. Meanwhile
*predict* a unit output for each sleeping slot, just as a function
of environment and proxy; **without** any transmitter signal.

With proxy matching and inlet scalars for receiver and sleeping
slots also specified (potentially huge), this rule predicts the
buffer output packets. We justify the shadow with these anchors:
the payload change vs pilot scales the dark outputs exactly; we
actually predict by proxy for the sleeping slots, covered by the
tiny estimate; for shadow perturbations, use the Trial estimates
and palette principle. Thus **even as sleepers are being operated
on by the luminous velocity, their entire scalar semantics uses
proxy only**.

In the second half add a reset to return to scalar cut. State also
the Engine interface shared with mixture steps; their synthesis is
in `Issue`.
-/

open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open scoped FastVector

namespace VorticityPreparation.LocalizedVorticity.Book
open Set SDK
open scoped Finance Fees

variable {ι κ : Type}

namespace Device

@[elab_as_elim]
theorem inlet {p : X[ι, κ] → Prop} (dark : ∀ j, p (fetch j)) (lit : ∀ i, p (eye i))
    (j) : p j := by
  cases j with
  | inl i => exact Pair.split (p := fun j => p (.inl j)) (fun i => dark (.inl i)) lit i
  | inr j => exact dark (.inr j)

/-- The transmitters get the lights; **all other** slots get unit
input for reading their gains. -/
def pilot (l : ι → ℂ) : X[ι, κ] → ℂ := Sum.elim (pair 1 l) 1

theorem base (l) (j : Y[ι, κ]) : pilot l (fetch j) = 1 := by cases j <;> rfl

theorem lamp (l) (i : ι) : pilot l (eye (κ := κ) i) = l i := rfl

def dark : X[ι, κ] → Bool := Sum.elim (pair (fun _ => true) (fun _ => false)) (fun _ => true)

abbrev tag (s : ℂ) : X[ι, κ] → ℂ := Palette.mark dark s

theorem dark_fetch (j : Y[ι, κ]) : dark (fetch j) = true := by cases j <;> rfl

theorem tag_fetch (s) (j : Y[ι, κ]) : tag s (fetch j) = s := by cases j <;> rfl

theorem tag_eye (s) (i : ι) : tag s (eye (κ := κ) i) = 1 := rfl

theorem tag_budget {B s} (hB : 1 ≤ B) (hs : ‖s‖ ≤ B) :
    Volume B (tag s : X[ι, κ] → ℂ) := by
  intro j
  induction j using inlet
  · rw [tag_fetch]; exact hs
  · rw [tag_eye, norm_one]; exact hB

theorem tag_tests {m} : Tests m (fun _ => tag 0 : ℂ → X[ι, κ] → ℂ) := by
  intro j
  induction j using inlet
  · simp only [tag_fetch]; exact Test.zero
  · simp only [tag_eye]; exact Test.one

theorem pilot_volume {l} (h : Volume 5 l) : Volume 5 (pilot l : X[ι, κ] → ℂ) := by
  intro j
  induction j using inlet
  · rw [base, norm_one]; norm_num
  · exact h _

theorem pilot_tests {m l} (h : Tests m l) :
    Tests m (fun z => pilot (l z) : ℂ → X[ι, κ] → ℂ) := by
  intro j
  induction j using inlet
  · simp only [base]; exact Test.one
  · exact h _

/-- Fix all parameters at a booth. -/
structure Booth (c : Caps) (E : ℝ) (x : Pair ι → R3) (y : ι → R3) (z : κ → R3) where
  A : Set R3
  S : MotionSchedule
  ok : Spark.Caged c E A x y z S

variable {c : Caps} {E : ℝ} {x : Pair ι → R3} {y : ι → R3} {z : κ → R3}

namespace Booth
variable (b : Booth c E x y z)

abbrev T := Spark.full c E x y z b.S

theorem allows (_b : Booth c E x y z) : c.Allows E := _b.ok.aboard.allows

theorem src (i) : b.T.src i = i := by cases i <;> rfl

abbrev emitted (e f s) := b.T.emit c e f (tag s)
abbrev out (e f s) := b.T.out c e f (tag s)

def store (e q) (j : κ) := Shield.saved c b.S b.A e q ((c.cut E z).port j) ((c.cell E).regRad)

def product (c : Caps) (f : X[ι, κ] → VF) (i : ι) :=
  Spark.act (fun j => c.reg.read (f (.inl j))) i

/-- With mark zero, know the carrier and predict that sleepers
are near their proxy evolution. -/
structure Transparent (e f) : Prop where
  radiant : Radiant c E b.S e (b.emitted e f 0)
  near {q} : c.Proxy b.S.I q → EqOn q (c.proxyOf (b.emitted e f 0)) b.S.J →
    ∀ j, SupLe (b.out e f 0 (.inr j) - b.store e q j (f (.inr j))) (Shield.tiny c * fuel E)

structure Trial (e f s) : Prop where
  safe : b.T.Safe c e f (tag s)
  sup (j) : SupLe (b.out e f s j) c.high
  receives (i) : Low.Target c E (b.out e f s (.inl i)) (product c f i)
  transparent : s = 0 → b.Transparent e f

variable [money : License c]

theorem saves (j : κ) :
    Shield.SaveLaw c b.S b.A ((c.cut E z).port j) ((c.cell E).regRad) :=
  money.kit.save b.ok.aboard.stage (b.ok.aboard.ok.shape j)

private theorem transparent [Fintype ι] {e e' f}
    (hf : Fueled c E f)
    (h : Sleeve.Travel c E (Spark.solo c E x y b.S) b.A (c.cut E z) e e' f (tag 0))
    (hs : (Spark.solo c E x y b.S).Fires c e' (f ∘ Sum.inl) (tag (κ := κ) 0 ∘ Sum.inl) E) :
    b.Transparent e f := by
  obtain ⟨eqa, eq⟩ := h.unchanged (fun _ => rfl)
  subst e'
  change b.emitted _ _ _ = _ at eq
  constructor
  · have seat : b.A ⊆ c.pay.seat := money.round.symm ▸ b.ok.outer
    rw [eq]
    exact (hs.light b.allows).radiant money.kit.toKit b.ok.ready
      (b.ok.aboard.stage.performs.seat c seat)
      b.allows h.breeze (hf.comp _).has (fun i => (b.ok.aboard.within i).trans seat)
  · intro q hq hqe j
    rw [eq] at hqe
    rw [store, (b.saves j).congr h.breeze hq.wide h.breeze h.proxy
      (hf.packet _) (eqOn_refl _ _) (eqOn_refl _ _) hqe]
    have hg := h.near (j := j) (hf.sup _)
    dsimp only at hg
    rw [show (Spark.solo c E x y b.S).score = b.S from rfl,
      show (c.cut E z).rad j = (c.cell E).regRad from rfl] at hg
    unfold out T Spark.full
    exact hg

variable [Fintype ι] [Fintype κ]

theorem trial {e f s} (he : c.Cool E b.S.I e) (hf : Fueled c E f) (hs : ‖s‖ ≤ wick c) :
    b.Trial e f s := by
  have ha := b.allows
  have ht : Volume (wick c) (tag s : X[ι, κ] → ℂ) := tag_budget (by finance) hs
  obtain ⟨e', he', h⟩ := b.ok.travel he hf ht (tag_eye s)
  obtain ⟨hF, near⟩ := b.ok.played he' (hf.comp Sum.inl)
    (α := tag (κ := κ) s ∘ Sum.inl) (fun _ => ht _) (tag_eye s)
  have safe : b.T.Safe c e f (tag s) :=
    hf.safe ha (by rw [T, Spark.full_A]; exact hf.has)
      (he.spring (B := ∅) ha) ht h.fired
  have receive i : Low.Target c E (b.out e f s (.inl i)) (product c f i) := by
    have pk := (money.kit.receipt b.ok.safe safe).has
    rw [Spark.full_B] at pk
    refine Low.target ha (pk _) ?_ ?_
    · unfold out
      rw [h.active]
      exact near i
    · rw [product, Spark.act, norm_mul]
      pay [ha, hf.read ha (.inl (tx i)), hf.read ha (.inl (rx i))]
  refine ⟨safe, ?_, receive, ?_⟩
  · intro j
    cases j with
    | inl i => exact (receive i).budget ha
    | inr j => exact (h.bound (j := j) (hf.sup _)).mono (by finance [ha])
  · rintro rfl
    exact b.transparent hf h hF

/-! ## Pilot and unit predictions -/

abbrev run (e f l) := b.emitted e (encode f (pilot l)) 0
abbrev actual (e f l) := b.out e (encode f (pilot l)) 0

def multiply (e f l i) := b.actual e f l (.inl i)

def sleep (e) (f : X[ι, κ] → VF) (q j) := b.store e q j (f (.inr j))

/-- Unit predictions on all slots. -/
def predict (e f l q) := Sum.elim (b.multiply e f l) (b.sleep e f q)

section
variable {e : Env} {f : X[ι, κ] → VF} {q : ℝ → VF} {l : ι → ℂ}
variable (init : Initialized c E b.S e f)
include init

theorem play (hl : Volume 5 l) : b.Trial e (encode f (pilot l)) 0 :=
  b.trial (init.mild.cool b.allows)
    (encode_fueled b.allows init.profiles (pilot_volume hl))
    (by rw [norm_zero]; finance)

theorem multiply_target (hl : Volume 5 l) (i) :
    Low.Target c E (b.multiply e f l i) (l i) := by
  have hr := (b.play init hl).receives i
  rw [product, Spark.act, encode_read init.profiles, encode_read init.profiles] at hr
  rw [← one_mul (l i)]
  exact hr

omit [Fintype ι] [Fintype κ] in
theorem breeze : Shield.Breeze c b.S.I e :=
  (init.mild.spring (B := ∅) b.allows).breeze b.allows

omit [Fintype ι] [Fintype κ] in
theorem sleep_target (hq : c.Proxy b.S.I q) (j) :
    Low.Target c E (b.sleep e f q j) 1 := by
  have ha := b.allows
  have he := b.breeze init
  have hf := init.profiles (.inr j)
  have hp := (Caps.canon_profile ha money.reg).packet
  unfold sleep store
  have hs := b.saves j
  refine Low.target ha (hs.saves he hq.wide hf.packet (hf.sup ha money.reg)).packet
    ?_ (by rw [norm_one]; pay [ha])
  rw [Near, one_smul]
  exact (hs.near he hq.wide hf.packet hp hf.near money.reg.jets).mono (by pay [ha])

theorem accurate (hl : Volume 5 l) (hq : c.Proxy b.S.I q) (j) :
    Low.Target c E (b.predict e f l q j) (Sum.elim l 1 j) := by
  cases j
  · exact b.multiply_target init hl _
  · exact b.sleep_target init hq _

variable (hl : Volume 5 l)
include hl

theorem near (hq : c.Proxy b.S.I q) (eq : EqOn q (c.proxyOf (b.run e f l)) b.S.J) (j) :
    SupLe (b.actual e f l j - b.predict e f l q j) (Shield.tiny c * fuel E) := by
  cases j with
  | inl i =>
    change SupLe (_ - b.actual e f l _) _
    rw [sub_self]
    exact SupLe.zero.mono (mul_nonneg (Real.exp_pos _).le (by pay [b.allows]))
  | inr j =>
    have h := ((b.play init hl).transparent rfl).near hq eq j
    have hx : encode f (pilot l) (.inr j) = f (.inr j) := one_smul ℂ _
    simp only [actual, predict, Sum.elim_inr, sleep]
    rw [← hx]
    exact h

omit init hl [Fintype ι] [Fintype κ] in
theorem marked (j) : ‖tag 0 (b.T.src j)‖ * b.T.A.fee j ≤ c.fee E := by
  rw [src, T, Spark.full_A]
  exact mul_le_of_le_one_left (by finance [b.allows] : 0 ≤ c.fee E)
    (tag_budget le_rfl (by simp) j)

theorem radiant : Radiant.Plain c E b.S e (b.run e f l) := by
  have ha := b.allows
  have h := b.play init hl
  have safe := h.safe
  refine ⟨(h.transparent rfl).radiant, ?_, ?_⟩
  · change SupLe (LocalizedVorticity.run _ _ _ _ b.T.score.a) _
    rw [run_start]
    have hf := encode_fueled ha init.profiles (pilot_volume hl)
    exact (b.ok.safe.inlet.loose.sup_load safe.has (by pay [ha]) hf.sup
      (α := tag 0 ∘ b.T.src) b.marked (by finance [ha])).mono (by finance [ha])
  · have hr := (money.kit.receipt b.ok.safe safe).residual
    have eq : tag 0 ∘ b.T.dst = 0 := funext fun j => tag_fetch 0 j
    rw [Tile.result, eq, Board.load_zero_mark, sub_zero] at hr
    exact hr.mono (by finance)

theorem pace {k B} (hk : k ≤ c.depth) (hB : 1 ≤ B) (hp : Pace b.S.I k B e.w)
    (hf : ∀ j, Jets k (c.tax k ^ 2 * B) (f j)) :
    Pace b.S.I k (c.tax k ^ 10 * B) (b.run e f l) := by
  have ht := (money.kit.receipt b.ok.safe (b.play init hl).safe)
  refine (ht.pace (D := c.tax k ^ 3 * B) hk (by pay [hB])
    ((hp.mono Ico_subset_Icc_self).weaken (by pay [hB])) ?_
    (fun j => (b.marked j).trans (by finance [b.allows]))).weaken (by pay [hB])
  exact fun j => ((hf j).const_smul (pilot l j)).weaken (by pay [hB, pilot_volume hl j])

end

variable {m : Mode} {e : ℂ → Env} {f : ℂ → X[ι, κ] → VF} {l : ℂ → ι → ℂ}

theorem test_play (ht : Testing c E b.S m e f) (tl : Tests m l)
    (hl : ∀ w ∈ disk, Volume 5 (l w)) :
    TestTape m b.S.I (fun w => b.run (e w) (f w) (l w)) ∧
    ∀ i, TestVF m (fun w => b.multiply (e w) (f w) (l w) i) := by
  have h := money.kit.tests (T := b.T) b.ok.safe ht.env
    (encode_test ht.profile (pilot_tests tl)) tag_tests
    (fun w hw => (b.play (ht.point w hw) (hl w hw)).safe)
  unfold multiply actual out
  exact ⟨h.1, fun i => h.2 (.inl i)⟩

omit [Fintype ι] [Fintype κ] in
theorem test_sleep {q} (ht : Testing c E b.S m e f) (tq : TestTape m b.S.I q)
    (hq : ∀ w ∈ disk, c.Proxy b.S.I (q w)) (j) :
    TestVF m (fun w => b.sleep (e w) (f w) (q w) j) :=
  (b.saves j).test (fun w hw => b.breeze (ht.point w hw)) (fun w hw => (hq w hw).wide)
    (fun w hw => ((ht.point w hw).profiles _).packet)
    (fun w hw => ((ht.point w hw).profiles _).sup b.allows money.reg)
    ht.env tq (ht.profile _)

/-! ## Shadowing the prediction -/

variable {e : Env} {f : X[ι, κ] → VF} {l : ι → ℂ} {v : X[ι, κ] → ℂ}
variable [KernelTheory] [Chamber.ViscousTheory]
variable (init : Initialized c E b.S e f) (hl : Volume 5 l) (eye_eq : ∀ i, v (eye i) = l i)
include init hl eye_eq

/-- Discard/restore all dark inputs. No output is on a transmitter bus. -/
theorem payload :
    b.emitted e (encode f v) 0 = b.run e f l ∧
    b.out e (encode f v) 0 = encode (b.actual e f l) (v ∘ fetch) := by
  have sf := (b.play init hl).safe
  have pass := sf.fired.passenger b.ok.safe sf.calm
  have eq : b.T.inp c (encode f v) (tag 0) = b.T.inp c (encode f (pilot l)) (tag 0) := by
    refine b.T.inp_lit c ?_
    intro j
    rw [src]
    induction j using inlet
    · rw [tag_fetch]; exact fun h => (h rfl).elim
    · intro _
      rw [encode, encode, lamp, eye_eq]
  refine ⟨b.T.emit_congr c e eq, ?_⟩

  funext j
  change _ = v (fetch j) • b.actual e f l j
  unfold actual out
  rw [Tile.out_pull, Tile.out_pull, eq]
  refine pass.bus_smul sf.has _ ?_
  intro i
  rw [src]
  rintro rfl
  change encode _ _ (fetch j) = _ • encode _ _ (fetch j)
  rw [encode, encode, base, one_smul]

variable (hv : Volume (Low.cap c) v)
include hv

omit [KernelTheory] [Chamber.ViscousTheory] in
theorem tube_trial {e' p s}
    (t : Palette.Tube c b.T.score b.T.A (dark ∘ b.T.src) e (encode f v) e' p s) :
    b.Trial e' p s := by
  have ha := b.allows
  have has := t.has
  rw [T, Spark.full_A] at has
  refine b.trial (init.mild.cool_nudge ha t.bias) ⟨has, ?_⟩ t.cap
  have hb := encode_sup (u := v) ha init.profiles
  intro j
  induction j using inlet with
  | dark i =>
    have hd : (dark ∘ b.T.src) (fetch i) = true := by rw [Function.comp_apply, src, dark_fetch]
    exact (t.dark_bound hd (hb _)).mono (by finance [ha, hv (fetch i)])
  | lit i =>
    have hd : (dark ∘ b.T.src) (eye i) = false := by rw [Function.comp_apply, src]; rfl
    exact (t.bright_bound hd (hb _)).mono (by rw [eye_eq]; pay [ha, hl i])

theorem actual_shadow :
    Shadow c b.S b.T.A b.T.B e (encode f v) (encode (b.actual e f l) (v ∘ fetch))
      (b.run e f l) (c.u 900) (c.u 35000) := by
  obtain ⟨a, d⟩ := b.payload init hl eye_eq
  rw [← a, ← d]
  have h : b.T.A.Has (encode f v) := by rw [T, Spark.full_A]; exact encode_isPacket init.profiles
  refine ((show b.T.Ready c from b.ok.safe).source (d := dark) money.kit.toKiln
    init.mild.toRegular h ?_).shadow
  intro e' p s t
  have g := b.tube_trial init hl eye_eq hv t
  exact ⟨g.safe, g.sup⟩

/-- Shadow to the predicted buffer packets, with pilot emission. -/
theorem shadow {q} (hq : c.Proxy b.S.I q)
    (eq : EqOn q (c.proxyOf (b.run e f l)) b.S.J) :
    Shadow c b.S (c.cut E (Sum.elim x z)) (buffer c E (Sum.elim y z))
      e (encode f v) (encode (b.predict e f l q) (v ∘ fetch))
      (b.run e f l) (c.u 900 * 2) (c.u 35000) := by
  have h := b.actual_shadow init hl eye_eq hv
  rw [T, Spark.full_A, Spark.full_B] at h
  refine h.post (Cord.gap _ (by norm_num) ?_)
  intro j
  have tiny : Shield.tiny c ≤ (c.u 11000)⁻¹ := by
    rw [Shield.tiny, Caps.u, ← Real.exp_neg, Real.exp_le_exp, neg_le_neg_iff]
    push_cast
    pay
  simp only [encode, Function.comp_apply, ← smul_sub]
  exact ((b.near init hl hq eq j).smul _).mono (by
    norm_num
    finance [tiny, b.allows, hv (fetch j)])

end Booth
end Device
end VorticityPreparation.LocalizedVorticity.Book

/-!
## Local binary gate

Slot `eye i` (transmitter) is operand 1, slot `wall i`
(receiver) is operand 2. This is the middle operation of
a book mix or multiplication, with semantics in scalar cuts.

* For mix, simply a weave.
* For product, a booth followed by reset. We can predict
  a factor value at each slot, to be multiplied by operand 2
  (which can be enormous), from a modest array of lights.
  The light at the transmitter must match operand 1 for shadow.
  Meanwhile, idle wires have their gain predictions knowing proxy,
  **regardless** of lights. Thus the data here already has the
  intended dependence patterns of gain semantics.

For the heater price we assume good input jets on this step.
-/

namespace VorticityPreparation.LocalizedVorticity.Book
open Set SDK
open scoped Finance Fees

variable {c : Caps} {E : ℝ}

namespace Device

inductive Op
| mix (a b : ℝ)
| mul

variable {ι κ : Type}

abbrev wall (i : ι) : X[ι, κ] := fetch (.inl i)

abbrev side (d : Bool) : ι → X[ι, κ] := if d then wall else eye

/-- Local gears: operation on slots for `ι`; save idle slots `κ`. -/
structure Hub (ι κ : Type) where
  arm : Bool → ι → ℂ
  factor : (ι → ℂ) → ι → ℂ
  save : κ → ℂ

def run (o : Op) (m : Hub ι κ) (l : ι → ℂ) (v : X[ι, κ] → ℂ) : Y[ι, κ] → ℂ :=
  Sum.elim
    (match o with
     | .mix a b => fun i =>
        a * (m.arm false i * v (eye i)) + b * (m.arm true i * v (wall i))
     | .mul => fun i => m.factor l i * v (wall i))
    (fun j => m.save j * v (.inr j))

structure Hub.Accurate (E : ℝ) (m : Hub ι κ) : Prop where
  arm (d i) : ‖m.arm d i - 1‖ ≤ Mid.err E
  factor {l} : Volume 5 l → ∀ i, ‖m.factor l i - l i‖ ≤ Mid.err E
  save (j) : ‖m.save j - 1‖ ≤ Mid.err E

structure Hub.Tested (m : Mode) (d : ℂ → Hub ι κ) (l : ℂ → ι → ℂ) : Prop where
  arm (a) : Tests m (fun z => (d z).arm a)
  factor : Tests m (fun z => (d z).factor (l z))
  save : Tests m (fun z => (d z).save)

structure Engine (ι κ : Type) extends Tip (Y[ι, κ]) where
  hub : Env → (X[ι, κ] → VF) → (ℝ → VF) → Hub ι κ
  emit : Env → (X[ι, κ] → VF) → (ι → ℂ) → ℝ → VF

/-- Engine guarantee; as for shelf solvers, except prices for constituents
and inlet jet requirement for emission pace. -/
structure Drives (c : Caps) (E : ℝ) (x : X[ι, κ] → R3) (y : Y[ι, κ] → R3)
    (o : Op) (U : Engine ι κ) : Prop extends Polished c E U.toTip where
  accuracy {e f q} : Initialized c E U.score e f → c.Proxy U.score.I q →
    (U.hub e f q).Accurate E
  radiant {e f l} : Initialized c E U.score e f → Volume 5 l →
    Radiant.Plain c E U.score e (U.emit e f l)
  pace {e f l k B} : Initialized c E U.score e f → Volume 5 l →
    k ≤ c.depth → 1 ≤ B → Pace U.score.I k B e.w →
    (∀ i, Jets k (c.tax k ^ 2 * B) (f i)) →
    Pace U.score.I k (c.tax k ^ 10 * B) (U.emit e f l)
  test_hub {m e f l q} : Testing c E U.score m e f →
    TestTape m U.score.I q → (∀ z ∈ disk, c.Proxy U.score.I (q z)) →
    Tests m l → (∀ z ∈ disk, Volume 5 (l z)) →
    Hub.Tested m (fun z => U.hub (e z) (f z) (q z)) l
  test_emit {m e f l} : Testing c E U.score m e f →
    Tests m l → (∀ z ∈ disk, Volume 5 (l z)) →
    TestTape m univ (fun z => U.emit (e z) (f z) (l z))
  dark_hub : o ≠ .mul → ∀ e f q, U.hub e f q = U.hub e f 0
  dark_emit : o ≠ .mul → ∀ e f l, U.emit e f l = 0
  shadow {e f l q v} : Initialized c E U.score e f → Volume 5 l →
    Exposure c U.score q (U.emit e f l) →
    Volume (Mid.cap c) v → (o = .mul → ∀ i, v (eye i) = l i) →
    Models c E U.score x y e f (U.profile e) v (run o (U.hub e f q) l v)
      (U.emit e f l) (Mid.price c) (Mid.cost c)

/-! ## Mul -/

variable {x : Pair ι → R3} {y : ι → R3} {z : κ → R3}

def spark (b : Booth c E x y z) (R : Reset Y[ι, κ]) : Engine ι κ where
  toTip := R.toTip.pre b.S
  hub e f q := {
    arm _ _ := 1
    factor l i := R.read e (.inl i) (b.multiply e f l i)
    save j := R.read e (.inr j) (b.sleep e f q j) }
  emit e f l := splice b.S.b (b.S.I.indicator (b.run e f l)) 0

namespace SparkPlug

variable [Fintype ι] [Fintype κ] [License c]
variable {b : Booth c E x y z} {R : Reset Y[ι, κ]}
variable (consec : Consecutive b.S R.score) (reset : Low.Restores c E (Sum.elim y z) R)
include consec reset

section
variable {e : Env} {f : X[ι, κ] → VF} {q : ℝ → VF}
variable (init : Initialized c E (b.S.seq R.score) e f)
include init

variable {l : ι → ℂ} {v : X[ι, κ] → ℂ}

theorem through_reset (hl : Volume 5 l) (hq : c.Proxy b.S.I q) (hv : Volume (Mid.cap c) v) :
    Shadow c R.score (buffer c E (Sum.elim y z)) (c.cut E (Sum.elim y z)) e
      (encode (b.predict e f l q) (v ∘ fetch))
      (encode (R.profile e) (run .mul ((spark b R).hub e f q) l v))
      0 (c.u 900) (c.u 49000) := by
  have ht := b.accurate (init.left consec) hl hq
  have he := init.mild.mono consec.right_subset
  have eq : run .mul ((spark b R).hub e f q) l v =
      fun j => R.read e j (encode (b.predict e f l q) (v ∘ fetch) j) := by
    funext j
    rw [encode, reset.smul he (ht j).packet, mul_comm]
    cases j <;> rfl
  rw [eq]
  exact reset.shadow he (fun j => (ht j).packet.smul _) fun j =>
    ((ht j).sup.smul _).mono (by rw [Function.comp_apply]; finance [b.allows, hv (fetch j)])

end

theorem drives [KernelTheory] [Chamber.ViscousTheory]
    (hR : c.Length (R.score.b - R.score.a)) :
    Drives c E (Sum.elim x z) (Sum.elim y z) .mul (spark b R) where
  toPolished := reset.toPolished.pre consec
  accuracy init hq := by
    have k := init.left consec
    have he := init.mild.mono consec.right_subset
    have bound : E ^ (-0.023 : ℝ) ≤ Mid.err E := by pay [b.allows]
    constructor
    · intro d i
      change ‖(1 : ℂ) - 1‖ ≤ _
      rw [sub_self, norm_zero]; pay [b.allows]
    · intro l hl i
      exact ((b.multiply_target k hl i).accuracy b.allows reset he _).trans bound
    · intro j
      have t := b.sleep_target k (hq.mono consec.left_subset) j
      exact (t.accuracy b.allows reset he _).trans bound
  radiant init hl := by
    have h := b.radiant (init.left consec) hl
    exact (h.congr (eqOn_refl ..) (eqOn_refl ..) (fun _ ht => indicator_of_mem ht _)).seq
      (.zero hR (by pay [b.allows])) consec.eq
  pace init hl hk hb hp hf :=
    pace_splice consec.eq
      ((b.pace (init.left consec) hl hk hb (hp.mono consec.left_subset) hf).congr
        (fun _ ht => indicator_of_mem ht _))
      (pace_zero (by pay [hb]))
  test_hub ht tq hq tl hl := by
    have k := ht.left consec
    have right := ht.mono (T := R.score) consec.right_subset
    have hp w hw := (hq w hw).mono consec.left_subset
    constructor
    · exact fun _ _ => Test.one
    · intro i
      have valid w hw := b.multiply_target (k.point w hw) (hl w hw) i
      exact reset.test_read right.env ((b.test_play k tl hl).2 i) right.mild
        (fun w hw => (valid w hw).packet) (fun w hw => (valid w hw).sup) (.inl i)
    · intro j
      have valid w hw := b.sleep_target (k.point w hw) (hp w hw) j
      exact reset.test_read right.env (b.test_sleep k (tq.mono consec.left_subset) hp j) right.mild
        (fun w hw => (valid w hw).packet) (fun w hw => (valid w hw).sup) (.inr j)
  test_emit ht tl hl :=
    tape_glue (tape_box (b.test_play (ht.left consec) tl hl).1) TestTape.zero _
  dark_hub h := (h rfl).elim
  dark_emit h := (h rfl).elim
  shadow {e f l q v} init hl hq hv eye_ok := by
    change Exposure _ _ _ (splice _ _ _) at hq
    have left := consec.expose_left hq
    have box : EqOn (b.S.I.indicator (b.run e f l)) (b.run e f l) b.S.J :=
      fun _ ht => indicator_of_mem (Ico_subset_Icc_self ht) _
    have shadow := b.shadow (init.left consec) hl (eye_ok rfl)
      (hv.mono (by finance)) left.proxy
      (left.eq.trans (fun _ ht => congrArg c.project (box ht)))
    exact ((shadow.congr box).seq (through_reset consec reset init hl left.proxy hv) consec.eq).mono
      (by finance) (by finance)

end SparkPlug

variable [Fintype ι] [Fintype κ] [money : License c]

theorem spark_issue [KernelTheory] [Chamber.ViscousTheory]
    {l : Reel} {D P : Bay} {a d}
    (s : Cranes c l) (hd : D.valid c l E)
    (hx : Spark.Scene c l E D P x y z)
    (ht : Steps (Low.tick c) 1 a d) :
    ∃ U, Drives c E (Sum.elim x z) (Sum.elim y z) .mul U ∧
      Paid c (D.Area l) a d U.score := by
  obtain ⟨t, R, hb, hR, hr, hq⟩ := Low.appoint s hd hx.output ht
  obtain ⟨S, hp, ok⟩ := hx.supply s hd hb
  let b : Booth c E x y z := ⟨_, S, ok⟩
  rw [← hq.1, ← hq.2.1] at hR
  exact ⟨spark b R, SparkPlug.drives (hp.consecutive hq) hr hR, hp.seq hq⟩

end Device

end VorticityPreparation.LocalizedVorticity.Book

end

end OAI.MathematicalPhysics.NavierStokes
