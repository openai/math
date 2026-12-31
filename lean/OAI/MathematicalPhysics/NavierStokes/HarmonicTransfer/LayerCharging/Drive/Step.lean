module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.Drive.Anchor
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.Continuous
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# One through iteration

The charging step's formulas and the setup to analyze it.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.LayerCharging.Drive

open Analysis.AsymptoticField Set Filter Topology
open MovingLoop
open scoped FastPack

section Song

/-!
## Intermediate charging fields

Paper II A4+A6: one through iteration takes an input load, trial
inner velocity trace, and trial Hamiltonian coefficients on the
stack. We will update those coefficients; the trace will be
updated on the outside of the solve.

Here we package the qualitative properties we will maintain along
the way: symbol rates, stability on the front blocks (before the
reserve), seam matching and analytic dependence. Quantitative
estimates are separate.
-/

variable [Scale] [Params] [FarApart] [MovingLoop] [Choir] [Protocol]

abbrev Staff := Stack Coeff

structure Input where
  load : Load
  trace : Trace
  staff : Staff

structure Legal (slow red : Bool) (i : Input) : Prop where
  valid : Valid slow red i.load
  trial : Trial slow i.trace
  draft (b s) : Draft slow (dial b s) (i.staff b s)

structure Linked (i j : Input) : Prop where
  stress : i.load.1 = j.load.1
  front : SameFront i.load.2 j.load.2
  trace : i.trace = j.trace
  staff : SameFront i.staff j.staff

structure Curve (slow red : Bool) (i : 𝓡 → Input) : Prop where
  legal (z) : ‖z‖ < 1 → Legal slow red (i z)
  load : Disc (fun z => (i z).load)
  trace : Disc (fun z => (i z).trace)
  staff : Disc (fun z => (i z).staff)

abbrev Line := Input → Chorus

/-- Desired stability of a stack field in the through iteration. -/
structure Song (f : Line) : Prop where
  voice {slow red i} : Legal slow red i → ∀ b s, Voice slow (dial b s) (f i b s)
  seam {slow red i} : Legal slow red i → ∀ {F G}, Kiss F G →
    SeamCo F G (F.pick i.staff) (G.pick i.staff) →
    Seam F G (F.pick (f i)) (G.pick (f i))
  front {i j} : Linked i j → SameFront (f i) (f j)
  disc {slow red i} : Curve slow red i → ∀ b s, Disc (fun z => f (i z) b s)

variable {slow red : Bool} {i j : Input} {p : 𝓡 → Input} {f g : Line}

/-! ### Operations on songs -/

namespace Curve

variable (h : Curve slow red p)
include h

theorem triple (b s) : Disc (fun z => (p z).staff b s) :=
  (h.staff.apply b).apply s

end Curve

namespace Song

theorem chorus (hf : Song f) (h : Curve slow red p) : Disc (fun z => f (p z)) :=
  Disc.pi fun b => Disc.pi fun s => hf.disc h b s

theorem a : Song (fun i b s => (i.staff b s).a) where
  voice h b s := (h.draft b s).voice.1
  seam _ _ _ _ hs := hs.1
  front h b hb s := congrArg Co.a (h.staff b hb s)
  disc h b s := (h.triple b s).fst

theorem b : Song (fun i b s => (i.staff b s).b) where
  voice h b s := (h.draft b s).voice.2.1
  seam _ _ _ _ hs := hs.2.1
  front h b hb s := congrArg Co.b (h.staff b hb s)
  disc h b s := (h.triple b s).snd.fst

variable [Wind] [Room]

section

omit [Wind] [Room]

theorem neg (hf : Song f) : Song (fun i b s => -f i b s) where
  voice h b s := (hf.voice h b s).neg
  seam h _ _ hk hs := (hf.seam h hk hs).neg
  front h b hb s := congrArg Neg.neg (hf.front h b hb s)
  disc h b s := (hf.disc h b s).neg

theorem add (hf : Song f) (hg : Song g) : Song (fun i b s => f i b s + g i b s) where
  voice h b s := (hf.voice h b s).add (hg.voice h b s)
  seam h _ _ hk hs := (hf.seam h hk hs).add (hg.seam h hk hs)
  front h b hb s := congrArg₂ (· + ·) (hf.front h b hb s) (hg.front h b hb s)
  disc h b s := (hf.disc h b s).add (hg.disc h b s)

theorem sub (hf : Song f) (hg : Song g) : Song (fun i b s => f i b s - g i b s) := by
  simp only [sub_eq_add_neg]; exact hf.add hg.neg

theorem smul (hf : Song f) (a : 𝓡) : Song (fun i b s => a • f i b s) where
  voice h b s := (hf.voice h b s).smul _
  seam h _ _ hk hs := (hf.seam h hk hs).smul _
  front h b hb s := congrArg (a • ·) (hf.front h b hb s)
  disc h b s := (Disc.const a).smul (hf.disc h b s)

end

theorem inner (u : Trace → Skin)
    (hu : ∀ {slow t}, Trial slow t → Clean slow (u t))
    (du : ∀ {slow red p}, Curve slow red p → Disc (fun z => u (p z).trace)) :
    Song (fun i _ _ => sing (u i.trace)) where
  voice h _ _ := .sing (hu h.trial)
  seam _ _ _ hk _ := .sing hk _
  front h _ _ _ := congrArg (sing ∘ u) h.trace
  disc h _ _ := Disc.cmap (du h) sing

theorem fixed {u : Skin} (hu : ∀ {slow}, Clean slow u) : Song (fun _ _ _ => sing u) :=
  inner (fun _ => u) (fun _ => hu) (fun _ => Disc.const _)

theorem one : Song (fun _ _ _ => 1) := by rw [← sing_one]; exact fixed .one

theorem radius : Song (fun _ _ _ => sing radius) := fixed .radius

theorem invR : Song (fun _ _ _ => sing invR) := fixed .invR

theorem c0 : Song (fun i _ _ => sing i.trace.1) :=
  inner Prod.fst Trial.tan (fun h => h.trace.fst)

theorem g0 : Song (fun i _ _ => sing i.trace.2) :=
  inner Prod.snd Trial.flux (fun h => h.trace.snd)

variable [Play] [Riff] [PlayPrice]

theorem mul (hf : Song f) (hg : Song g) : Song (fun i b s => f i b s * g i b s) where
  voice h b s := (hf.voice h b s).mul (hg.voice h b s)
  seam h _ _ hk hs := Seam.mul hk
    (hf.voice h ..).toClearEcho (hg.voice h ..).toClearEcho
    (hf.voice h ..).toClearEcho (hg.voice h ..).toClearEcho
    (hf.seam h hk hs) (hg.seam h hk hs)
  front h b hb s := congrArg₂ (· * ·) (hf.front h b hb s) (hg.front h b hb s)
  disc h b s := (hf.disc h b s).mul (hg.disc h b s)

theorem sq (hf : Song f) : Song (fun i b s => f i b s ^ 2) := by
  simp only [pow_two]; exact hf.mul hf

theorem stress : Song (fun i b s => i.load.1 • call (thread b s)) where
  voice _ b s := (Voice.call (PlayPrice.thread_clear _ b s)).smul _
  seam _ _ _ hk _ := (Seam.call (PlayPrice.thread_seam hk)).smul _
  front h _ _ _ := congrArg (· • _) h.stress
  disc h _ _ := h.load.fst.smul (Disc.const _)

end Song

/-! ### Momentum and through operations -/

section

variable [Wind] [Play] [Riff] [Meter]

def notes (i : Input) (b s) :=
  playOn i.load (cal i.trace) b s (i.staff b s)

def key (i : Input) (b s) := (notes i b s).phase

/-- Through primitive from the innermost strip. -/
def takeUp (f : Line) (i : Input) : Chorus := roll (key i) (f i)

/-- Corresponding total: outer bank value of `takeUp`. -/
def cash (f : Line) (i : Input) : Skin := pay (key i) (f i)

/-- Total lifted arclength derivative. -/
def bar (f : Line) (i : Input) (b s) :=
  spine (dial b s) (notes i b s).k (f i b s)

omit [Choir] [Protocol] [Riff]

theorem Linked.notes (h : Linked i j) : SameFront (notes i) (notes j) := by
  intro b hb s
  rw [Drive.notes, Drive.notes, playOn, playOn, h.front _ hb, h.trace, h.staff _ hb]

theorem Linked.key (h : Linked i j) : SameFront (key i) (key j) :=
  fun b hb s => congrArg Note.phase (h.notes b hb s)

end

variable [Wind] [Room] [Meter] [MeterLaw]

namespace Curve

variable (h : Curve slow red p)
include h

theorem cal : Disc (fun z => cal (p z).trace) :=
  cal_rig slow h.trace (fun _ hz => (h.legal _ hz).trial)

theorem origin : Disc (fun z => origin (p z).trace) :=
  origin_rig slow h.trace (fun _ hz => (h.legal _ hz).trial)

theorem tape : Disc (fun z => tape (p z).trace) :=
  tape_rig slow h.trace (fun _ hz => (h.legal _ hz).trial)

end Curve

namespace Song

theorem yi : Song (fun i _ _ => sing (origin i.trace)) :=
  inner origin (fun h => (origin_stamp h).clean) Curve.origin

end Song

namespace Legal

theorem ticket (h : Legal slow red i) (b s) :
    Ticket slow red i.load (cal i.trace) b s (i.staff b s) :=
  ⟨h.valid, (cal_sub h.trial).trans (by trop []), h.draft b s⟩

end Legal

variable [Play] [Riff] [PlayPrice]

namespace Legal

theorem price (h : Legal slow red i) (b s) : Price slow red b s (notes i b s) :=
  (h.ticket b s).price

theorem seam_notes (h : Legal slow red i) {F G} (hk : Kiss F G)
    (hs : SeamCo F G (F.pick i.staff) (G.pick i.staff)) :
    SeamNote F G (F.pick (notes i)) (G.pick (notes i)) :=
  (h.ticket ..).seam (h.ticket ..) hk hs

end Legal

namespace Curve

variable (h : Curve slow red p)
include h

theorem notes (b s) : Note.Disc (fun z => notes (p z) b s) :=
  PlayPrice.play_disc h.load h.cal (h.triple b s) (fun _ hz => (h.legal _ hz).ticket b s)

theorem key : Disc (fun z => key (p z)) :=
  Disc.pi fun b => Disc.pi fun s => (h.notes b s).phase

end Curve

namespace Song

theorem u : Song (fun i b s => (notes i b s).u) where
  voice h b s := (h.price b s).u
  seam h _ _ hk hs := (h.seam_notes hk hs).1
  front h b hb s := congrArg Note.u (h.notes b hb s)
  disc h b s := (h.notes b s).u

theorem D : Song (fun i b s => (notes i b s).D) where
  voice h b s := (h.price b s).D
  seam h _ _ hk hs := (h.seam_notes hk hs).2
  front h b hb s := congrArg Note.D (h.notes b hb s)
  disc h b s := (h.notes b s).D

theorem meter {u} (hf : Song f) (hg : Song g)
    (spot : ∀ {slow red i}, Legal slow red i → ∀ b s,
      StageSpot slow (dial b s) (f i b s) (g i b s))
    (hu : Symbol u) :
    Song (fun i b s => meter u (f i b s) (g i b s)) where
  voice h b s := (spot h b s).voice hu
  seam h _ _ hk hs := Seam.meter hk (spot h ..) (spot h ..) hu
    (hf.seam h hk hs) (hg.seam h hk hs)
  front h b hb s := congrArg₂ (LayerCharging.meter _) (hf.front h b hb s) (hg.front h b hb s)
  disc h b s := meter_disc hu (hf.disc h b s) (hg.disc h b s)
    (fun _ hz => spot (h.legal _ hz) b s)

theorem bar (hf : Song f) : Song (bar f) where
  voice h b s := (hf.voice h b s).spine (h.price b s).k
  seam h _ _ hk hs := (hf.seam h hk hs).spine hk
    (hf.voice h ..).toClearEcho (hf.voice h ..).toClearEcho _ _
  front h b hb s := by rw [Drive.bar, Drive.bar, hf.front h b hb, h.notes b hb]
  disc h b s := (Disc.cmap (hf.disc h b s) strideE).add
    ((Disc.cmap (h.notes b s).k call).mul (Disc.cmap (hf.disc h b s) (dial b s).rot))

theorem rollable (hf : Song f) (h : Legal slow red i) :
    Rollable slow (key i) (f i) :=
  ⟨fun b s => (h.price b s).tuned, hf.voice h⟩

variable [RiffLaw]

theorem takeUp (hf : Song f) : Song (takeUp f) where
  voice h := (hf.rollable h).voice_roll
  seam h _ _ hk hs := (hf.rollable h).seam_roll hk (hf.seam h hk hs)
  front h := (hf.front h).roll h.key
  disc h b s := ((disc_roll h.key (hf.chorus h)
    (fun _ hz => hf.rollable (h.legal _ hz))).apply b).apply s

theorem disc_cash (hf : Song f) (h : Curve slow red p) : Disc (fun z => cash f (p z)) :=
  disc_pay h.key (hf.chorus h) (fun _ hz => hf.rollable (h.legal _ hz))

end Song

end Song

section Due

/-!
## Charging through integrals

Paper II A4+A6. The budget for an integrand is a width budget times
up to two powers of a local speed budget. These budgets include
the weight on the expanding disk; they are especially sharp on
the tail because of the extra thinness there (which also depends
on speed). Combined with exact stability on the front blocks, we
use this to compare totals.
-/

/-- Speed floor. This will also cover the small loss paying for
normal flux / radius squared. -/
abbrev floorCost := scalePowerNorm 0.002

/-- Total budget (per unit weight), at speed degree k. -/
abbrev fare (k : ℕ) := thin * vmax ^ k

/-- Comparison budget (from tail strips). -/
abbrev delta (red : Bool) := scalePowerNorm 0.005 * purse red

theorem floor_ge : 1 ≤ floorCost := by trop []
theorem floor_le : floorCost ≤ vmax := by trop []
theorem fare_pos (k) : 0 < fare k := mul_pos (Real.exp_pos _) (pow_pos (Real.exp_pos _) _)
theorem fare_y : fare 0 = thin := by rw [fare, pow_zero, mul_one]
theorem fare_slip : fare 1 ≤ slip := by trop []
theorem fare_max : fare 2 ≤ scalePowerNorm (-0.998) := by trop []
theorem fare_small {k} (hk : k ≤ 2) : fare k ≤ 1 :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ vmax_ge hk)
    (show 0 ≤ thin from Real.exp_nonneg _)).trans (fare_max.trans (by trop []))

theorem delta_pos (red) : 0 < delta red := mul_pos (Real.exp_pos _) (purse_positive red)

theorem gain_tariff (b) : gain b ≤ tariff b := by unfold gain tariff; split <;> trop []

section Tokens

variable [Scale] [Params] [FarApart]
variable {d : Dial} {x : PlainPt} {f g : Echo} {M N : ℝ} {b : Block}

theorem mul_tv (h : Token d x f (tariff b) M) (k : Token d x g veer N) :
    Token d x (f * g) (tariff b) (M * N) :=
  h.mul_le k (by unfold tariff; split <;> trop []) le_rfl (by unfold tariff; split <;> trop [])

theorem mul_ts (h : Token d x f (tariff b) M) (k : Token d x g sticker N) :
    Token d x (f * g) (tariff b) (M * N) :=
  mul_tv h (k.weaken sticker_le_veer le_rfl)

theorem mul_st (h : Token d x f sticker M) (k : Token d x g (tariff b) N) :
    Token d x (f * g) (tariff b) (M * N) := by
  rw [mul_comm, mul_comm M]
  exact mul_ts k h

end Tokens

variable [Scale] [Params] [FarApart] [MovingLoop] [Choir] [Protocol] [Wind] [Play] [Meter]

/-- Local budget at a given q (holding uniformly along that slice).
`m` pays for the width before the weight factor. -/
structure Slice (i : Input) (b : Block) (s : Strip) (x : PlainPt) (m v : ℝ) : Prop where
  mem : x ∈ plain.dom
  pos : 0 < m
  floor : floorCost ≤ v
  all : ∀ y ∈ plain.dom, y.2 = x.2 → NoteCost b s (notes i b s) y m v

/-- Charge for a source (through integrand). -/
structure Due (k : ℕ) (f : Line) : Prop extends Song f where
  degree : k ≤ 2
  token {slow red i} : Legal slow red i → ∀ {b s x m v}, Slice i b s x m v →
    Token (dial b s) x (f i b s) (tariff b) (weight (point x) * m * v ^ k)

variable {slow red : Bool} {i j : Input} {k : ℕ} {f : Line}
  {b : Block} {s : Strip} {x : PlainPt} {m v : ℝ}

omit [Protocol] in
theorem Slice.here (h : Slice i b s x m v) : NoteCost b s (notes i b s) x m v :=
  h.all _ h.mem rfl

omit [Protocol] in
theorem Slice.one_le (h : Slice i b s x m v) : 1 ≤ v :=
  floor_ge.trans h.floor

variable [Room] [Riff] [PlayPrice] [MeterLaw]

namespace Legal

variable (h : Legal slow red i)
include h

theorem uniform (b s) (hx : x ∈ plain.dom) : Slice i b s x thin vmax :=
  ⟨hx, Real.exp_pos _, floor_le, fun _ hy _ => (h.price b s).cost _ hy⟩

theorem tail (s) (hb : ¬ b < .reserve) (hx : x ∈ plain.dom) :
    ∃ m v, Slice i b s x m v ∧ m * v ^ 2 ≤ delta red := by
  obtain ⟨v, hv, -, all⟩ := (h.price b s).tail hb _ hx.2
  have vp : 0 < v := one_pos.trans_le hv
  refine ⟨purse red * scalePowerNorm 0.001 / v ^ 2, v * floorCost, ⟨hx, ?_, ?_, fun y hy e => ?_⟩, ?_⟩
  · exact div_pos (mul_pos (purse_positive red) (Real.exp_pos _)) (pow_pos vp 2)
  · exact le_mul_of_one_le_left (zero_le_one.trans floor_ge) hv
  · exact ⟨(all y hy e).u.mono (le_mul_of_one_le_right vp.le floor_ge), (all y hy e).D⟩
  · trop [hv, purse_positive red]

theorem bar_token {a c m w : ℝ} (hf : Song f) (hx : x ∈ plain.dom)
    (ht : ∀ y ∈ plain.dom, y.2 = x.2 →
      Token (dial b s) y (f i b s) a (weight (point y) * m * w))
    (hc : a ≤ c) (hc' : b < .reserve → a * scalePowerNorm 1.001 ≤ c) :
    Token (dial b s) x (bar f i b s) c (weight (point x) * m * w) := by
  refine (hf.voice h ..).spine_token ?_ (h.price _ _).k_le hc
    (if hb : b < .reserve then Or.inr (hc' hb) else Or.inl (PlayPrice.bare_tail b s hb))
  intro z hz
  have hp : point x ∈ skin.dom := hx.1.1
  simp only [Frame.setZ_prod, Frame.setZ_base]
  rw [← (z_near slow hp hz).weight_eq hp]
  exact ht _ ⟨⟨⟨hp.1, trivial⟩, hx.1.2⟩, hx.2⟩ rfl

/-- Cost of bar on a source priced with gain. -/
theorem bar_gain {w : ℝ} (hf : Song f) (hs : Slice i b s x m v)
    (ht : ∀ y, Slice i b s y m v →
      Token (dial b s) y (f i b s) (gain b) (weight (point y) * m * w)) :
    Token (dial b s) x (bar f i b s) (tariff b) (weight (point x) * m * w) :=
  h.bar_token hf hs.mem
    (fun y hy e => ht y ⟨hy, hs.pos, hs.floor, fun _ hz e' => hs.all _ hz (e'.trans e)⟩)
    (gain_tariff b) (by intro hb; rw [gain, tariff, ite_eq_left hb, ite_eq_left hb]; trop [])

end Legal

namespace Due

variable (hf : Due k f) (h : Legal slow red i)
include hf h

theorem cost (b s) (hx : x ∈ plain.dom) :
    Token (dial b s) x (f i b s) (tariff b) (weight (point x) * fare k) := by
  rw [fare, ← mul_assoc]
  exact hf.token h (h.uniform b s hx)

theorem rough (b s) : ‖f i b s‖ ≤ scalePowerNorm 23000 := by
  apply (dial b s).norm_le
  intro x hx
  have h1 := (hf.cost h b s hx).mono (show _ ≤ 1 by
    exact (mul_le_of_le_one_left (fare_pos k).le (weight_le _)).trans (fare_small hf.degree))
  exact h1.at_le (by trop []) (by unfold tariff; split <;> trop [])

theorem tab (p b s) : Tab b s p (f i b s) (weight p * fare k) :=
  fun _ hx hp => by rw [← hp]; exact hf.cost h b s hx

theorem tail (p s) (hb : ¬ b < .reserve) :
    Tab b s p (f i b s) (weight p * delta red) := by
  rintro x hx rfl
  obtain ⟨m, v, hs, t⟩ := h.tail s hb hx
  refine (hf.token h hs).mono ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (weight_pos _).le
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hs.one_le hf.degree) hs.pos.le).trans t

variable [RiffLaw]

private theorem takeUp_strong (b s) (hx : x ∈ plain.dom) :
    Token (dial b s) x (takeUp f i b s) (scalePowerNorm (-1000000)) (weight (point x) * fare k) :=
  (hf.rollable h).token_roll (hf.tab h _) b s hx rfl

theorem inc (b s) (hx : x ∈ plain.dom) :
    Token (dial b s) x (takeUp f i b s) sticker (weight (point x) * fare k) :=
  (hf.takeUp_strong h b s hx).weaken (by trop []) le_rfl

theorem bar_inc (b s) (hx : x ∈ plain.dom) :
    Token (dial b s) x (bar (takeUp f) i b s) sticker (weight (point x) * fare k) := by
  rw [← mul_one (weight (point x) * _)]
  refine h.bar_token (a := scalePowerNorm (-1000000)) hf.toSong.takeUp hx ?_
    (by trop []) (by intro; trop [])
  intro y hy _
  rw [mul_one]
  exact hf.takeUp_strong h b s hy

theorem income : Stamp slow .passage (cash f i) (fare k) where
  clean := (hf.rollable h).clean_pay
  bound p hp := (hf.rollable h).pay_le (hf.tab h p) hp

theorem comparison (h' : Legal slow red j) (l : Linked i j) :
    Stamp slow .passage (cash f i - cash f j) (delta red) where
  clean := (hf.income h).clean.sub (hf.income h').clean
  bound p hp := by
    rw [TrigonometricField.sub_apply, cash, cash]
    exact (hf.rollable h).pay_sub_le (hf.rollable h') l.key (hf.front l)
      (mul_nonneg (weight_pos _).le (delta_pos _).le)
      (fun _ s => hf.tail h p s) (fun _ s => hf.tail h' p s) hp

end Due

end Due

section Step

/-!
## The charging step

An iteration of the solve. Velocity reconstruction through the layer
and production of new Hamiltonian coefficients. See Paper II A4.6 and
"Increments containing a width" in A6.

The step uses the current trial coefficients for solving for the
momentum and density (boxed up as `play`), and to form the coordinate
velocity. All through increments are charged to width (or a first
arclength derivative thereof) and at most two speed factors, except
for a local stress term. The iteration will itself converge on a
rigid box; we don't need an explicit grading in powers of thickness.
-/

variable [Scale] [Params] [FarApart] [MovingLoop] [Wind]
  [Choir] [Protocol] [Play] [Riff] [Meter]

abbrev density : Line := fun i b s => (notes i b s).D

/-- Graph in area coordinates. -/
def graphY : Line :=
  fun i b s => sing (origin i.trace) + takeUp density i b s

def slope : Line := bar graphY

def hat (f : Off → 𝓡) : Line :=
  fun i b s => meter f (graphY i b s) (slope i b s)

def drift : Line :=
  fun i b s => sing radius ^ 2 * hat vHat i b s

/-- Tangential induced coordinate velocity: total minus wind contribution. -/
def current : Line :=
  fun i b s => (i.staff b s).vel (notes i b s).u - drift i b s

/-! Equation (eq:A4.8). Through derivatives, marked by primes, are per
unit (global) label: differentiate in local strip coordinate q,
divide by cell pitch and strip sign. This describes their intended
meaning *after* angle specialization; here they are symbolic
expressions at independent angle. -/

def advect : Line :=
  fun i b s => density i b s * current i b s

def fluxG' : Line :=
  fun i b s => -bar advect i b s

def fluxG : Line :=
  fun i b s => sing i.trace.2 + takeUp fluxG' i b s

def transverse : Line :=
  fun i b s =>
    hat mHat i b s * current i b s +
    sing invR ^ 2 * hat nHat i b s * fluxG i b s

def psi' : Line :=
  fun i b s => density i b s * transverse i b s

def psi : Line := takeUp psi'

def corr : Line :=
  fun i b s => sing i.trace.1 + bar psi i b s

def corr' : Line := bar psi'

/-! Equation (eq:A4.9). Form the A (minus one) and B coefficients. -/

def newA : Line :=
  fun i b s => sing radius ^ 2 * hat aHat i b s

def bias : Line :=
  fun i b s => corr i b s - hat mHat i b s * fluxG i b s

def newB : Line :=
  fun i b s => drift i b s + (1 + newA i b s) * bias i b s

/-- Symbol differentiation in normalized offset and slope. -/
def hat' (f : Off → 𝓡) : Line :=
  fun i b s => sing invR ^ 2 *
    (hat (dirDerivWithin univ (0, 1, 0) f) i b s * density i b s +
     hat (dirDerivWithin univ (0, 0, 1) f) i b s * bar density i b s)

def drift' : Line :=
  fun i b s => sing radius ^ 2 * hat' vHat i b s

def newA' : Line :=
  fun i b s => sing radius ^ 2 * hat' aHat i b s

def bias' : Line :=
  fun i b s => corr' i b s -
    (hat' mHat i b s * fluxG i b s + hat mHat i b s * fluxG' i b s)

def newB' : Line :=
  fun i b s => drift' i b s +
    (newA' i b s * bias i b s + (1 + newA i b s) * bias' i b s)

/-! Form the I coefficient. Here we integrate the stress term
by parts; for the string stress profile T (including its load
factor), R T' = (R T)' - R' T. T is zero at both banks. -/

def stress : Line :=
  fun i b s => i.load.1 • call (thread b s)

def radiusNow : Line :=
  fun i b s => sing radius * hat rHat i b s

def radiusNow' : Line :=
  fun i b s => sing radius * hat' rHat i b s

def raw : Line :=
  fun i b s => -((1 / 2 : 𝓡) • (newA' i b s * (notes i b s).u ^ 2) +
    newB' i b s * (notes i b s).u)

def source : Line :=
  fun i b s => raw i b s - radiusNow' i b s * stress i b s

def newI : Line :=
  fun i b s => takeUp source i b s + radiusNow i b s * stress i b s

/-! One step produces a whole stack of reels, as well as a new staff
of coefficient triples. We will want to reach a fixed point. -/

def reels (i : Input) (b : Block) (s : Strip) : Reel where
  co := i.staff b s
  note := notes i b s
  y := graphY i b s
  z := slope i b s
  g := fluxG i b s
  psi := psi i b s
  c := corr i b s

def update (i : Input) : Staff :=
  fun b s => (newA i b s, newB i b s, newI i b s)

end Step

end HarmonicTransfer.LayerCharging.Drive

end

end OAI.MathematicalPhysics.NavierStokes
