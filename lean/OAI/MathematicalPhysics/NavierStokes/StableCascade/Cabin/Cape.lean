module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CabinSolver
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.MemoryGeometry.Workspace
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.SDKStatement
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.RadiantBasic
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Cord
import OAI.MathematicalPhysics.NavierStokes.StableCascade.MemoryGeometry.Crate


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.Cabin

open MemoryGeometry Analysis.AsymptoticField
open LocalizedVorticity SDK
open Set Metric
open scoped FastVector Finance Book.Fees

section Shared

/-! ## Storage wrappers

A board of dark lanes may be stored alongside an operation exposing
its ordinary shadow. Use SDK Flask with supplied proxy. No need
to expose operation internals.
-/

variable {c : Caps} {E : ℝ} {S : MotionSchedule} {A : Set R3} {σ : Type}

section
variable [c.Funds]

theorem bookLength {d} (hd : d ∈ Icc 0.0001 1) : Book.Length c d :=
  ⟨le_trans (by pay) hd.1, hd.2⟩

theorem duration {a b} (h : Book.Paid c A a b S) (d : Book.Length c (b - a)) :
    c.Length (S.b - S.a) := by
  rw [h.1, h.2.1]
  exact ⟨le_trans (by pay) d.1, d.2⟩

end

/-- Specification for storing board W. -/
structure Space (c : Caps) (E : ℝ) (S : MotionSchedule) (A : Set R3)
    (W : Board σ) : Prop where
  lib : c.Library
  shelf : c.Shelf A W
  allow : c.Allows E
  stage : Shield.Stage c S A
  length : c.Length (S.b - S.a)

namespace Space

variable [funds : c.Funds] {W : Board σ}

theorem of_layout {a b R} {pos : σ → R3} (lib : c.Library) (allow : c.Allows E)
    (len : Book.Length c (b - a)) (paid : Book.Paid c A a b S)
    (seat : A ⊆ c.pay.seat)
    (ok : (Terminal.stock c E pos R).OK c)
    (gap : ∀ i x, x ∈ A → 4 ≤ dist (pos i) x) :
    Space c E S A (Terminal.stock c E pos R) where
  lib := lib
  shelf :=
    { ok := ok
      clear := gap
      fee := fun _ => show c.fee E ≤ _ from by finance [allow] }
  allow := allow
  stage :=
    { performs := paid.2.2
      seat := seat.trans (by rw [funds.round]; exact closedBall_subset_closedBall funds.outer.2)
      duration := by rw [paid.1, paid.2.1]; exact len.2 }
  length := duration paid len

variable (h : Space c E S A W)
include h

variable {e : Env} {q : Tape}

theorem spring (m : c.Mild E S.I e) : c.Spring univ c.E0 S.I e :=
  (m.spring h.allow).lower (by pay) h.allow.1

theorem breeze (m : c.Mild E S.I e) : Shield.Breeze c S.I e :=
  (h.spring m).weaken (by pay) (by pay) (by pay)

omit funds in
theorem saveLaw (i : σ) : Shield.SaveLaw c S A (W.port i) (W.rad i) :=
  h.lib.save h.stage (h.shelf.ok.shape i)

theorem saved {w M} (m : c.Mild E S.I e) (p : c.Proxy S.I q)
    (has : W.Has w) (bd : ∀ i, SupLe (w i) M) (i : σ) :
    Shield.Saved c S e q (W.rad i) (w i) (W.saved c S A e q w i) M :=
  (h.saveLaw i).saves (h.breeze m) p.wide (has i) (bd i)

theorem test {m} {e : ℂ → Env} {q : ℂ → Tape} {w : ℂ → σ → VF} {M}
    (te : TestEnv m S.I e) (tq : TestTape m S.I q) (tw : ∀ i, TestVF m (fun z => w z i))
    (mild : ∀ z ∈ disk, c.Mild E S.I (e z)) (proxy : ∀ z ∈ disk, c.Proxy S.I (q z))
    (has : ∀ z ∈ disk, W.Has (w z)) (bd : ∀ z ∈ disk, ∀ i, SupLe (w z i) M)
    (i : σ) :
    TestVF m (fun z => W.saved c S A (e z) (q z) (w z) i) :=
  (h.saveLaw i).test
    (fun z hz => h.breeze (mild z hz)) (fun z hz => (proxy z hz).wide)
    (fun z hz => has z hz i) (fun z hz => bd z hz i) te tq (tw i)

theorem scale {w} (v : σ → ℂ) (m : c.Mild E S.I e) (p : c.Proxy S.I q) (has : W.Has w) :
    W.saved c S A e q (Book.encode w v) = Book.encode (W.saved c S A e q w) v :=
  funext fun i => (h.saveLaw i).smul _ (h.breeze m) p.wide (has i)

/-- Storage at the pilot level: the pilot uses a proxy without
needing the payload value v. With proxy matching and within budgets,
even very large payloads ride through, with shadow certification. -/
theorem store {ι κ : Type} [Finite ι] [Finite κ] [Finite σ]
    {L : Board ι} {B : Board κ} {x y J w u g}
    (v : σ → ℂ)
    (m : c.Mild E S.I e) (p : c.Proxy S.I q)
    (rad : Radiant c E S e J) (match_proxy : EqOn q (c.proxyOf J) S.J)
    (solo : Shadow c S L B e x y J u g) (hu : u ≤ c.u 2000) (hg : g ≤ c.u 80000)
    (li : L.OK c) (la : L.Within A)
    (bo : B.OK c) (ba : B.Apart) (fee : ∀ i, (c.u 100)⁻¹ ≤ B.fee i)
    (has : W.Has w) (bd : ∀ i, SupLe (w i) c.V) (cap : ∀ i, ‖v i‖ ≤ c.u 250) :
    Shadow c S (L.sum W) ((B.grow 2).sum (W.grow 4))
      e (Sum.elim x (Book.encode w v)) (Sum.elim y (Book.encode (W.saved c S A e q w) v))
      J (c.u 3000) (c.u 90000) (Dress c S) := by
  rw [← h.scale v m p has]
  exact h.lib.store h.stage h.length (h.spring m) (rad.weaken (by pay) h.allow.1)
    solo hu hg li la
    bo ba fee h.shelf (has.scale v) (fun i => ((bd i).smul _).mono (by finance [cap i]))
    p match_proxy

end Space

/-! ## Heater accounting

Given weather pace budget B (in the beat range),
we can bring packets heated by one operation into another,
using budget `second`. Output pace then covered by the
final bill (`tax`^100 × B; see `Arch.Event` and `Cape.fee`).
-/

abbrev second (c : Caps) (k : ℕ) (B : ℝ) := c.tax k ^ 20 * B

variable {B : ℝ} {k : ℕ} {I : Set ℝ} {J : Tape}

variable [c.Funds]

theorem bill_nonneg (b : B ∈ beat c) : 0 ≤ c.tax k ^ 100 * B := by pay [b.1]

theorem original (b : B ∈ beat c) : B ∈ Icc 1 c.high :=
  ⟨b.1, b.2.trans (by pay)⟩

theorem reheated (b : B ∈ beat c) : second c k B ∈ Icc 1 c.high :=
  ⟨by pay [b.1], by pay [b.1, b.2]⟩

theorem reheat (b : B ∈ beat c) (h : Pace I k B J) :
    Pace I k (second c k B) J :=
  h.weaken (by pay [b.1])

theorem invoice (b : B ∈ beat c) (h : Pace I k (c.tax k ^ 10 * second c k B) J) :
    Pace I k (c.tax k ^ 100 * B) J :=
  h.weaken (by pay [b.1])

/-! ## Carrying currency

Direct rate facts used when the caps are not abstract.
-/

abbrev Cash (c : Caps) (E : ℝ) : Prop :=
  1 ≤ c.N ∧ 2 ≤ c.N ^ (1e-100 : ℝ) ∧
  c.N ≤ c.E0 ^ (1e-40 : ℝ) ∧
  c.Allows E ∧ 1 ≤ c.E0 ∧ 1 ≤ c.V

theorem cash (a : c.Allows E) : Cash c E :=
  ⟨by pay, by pay, by pay, a, by pay, by pay⟩

end Shared
variable {d : Dim}

namespace Cape

variable {T : Studio d}

local notation "c" => T.caps ResponseSwitch.Phase.late
local notation "E" => T.x.Em

variable (T)

abbrev banner := Terminal.stock c E T.sign (Terminal.radius c)

abbrev sail := Terminal.board c E T.sign T.signFee (Terminal.radius c)

abbrev page := Terminal.stock c E T.corn (Terminal.radius c)

abbrev angle (i : Sign d) : Fin 3 := i.1
abbrev slope : d.Husk → R3 := Sum.elim (fun _ => 0) (tilt T)

abbrev rates :=
  Cash c E ∧ 0 < T.x.τ ∧ (c).high⁻¹ ≤ T.x.τ ∧ T.x.τ ≤ 1

variable {T}

/-! ## Placement for minus entrance and farewell -/

section
open PacketExpression Book Studio
variable [T.x.Tuned] [T.x.Grain] (p : T.Commission)

omit [T.x.Grain] in
theorem token : (c).high⁻¹ ≤ T.x.τ ∧ T.x.τ ≤ 1 := by
  refine ⟨?_, by weave⟩
  have h : Real.exp (T.x.e 266) ≤ (c).high := Capstan.exhibit T.x _ _
  weave [h]

theorem corner_aligned : Aligned (T.x.g T.x.Em) (T.x.recipient - T.slip.corner) := by
  have he : T.x.recipient - T.slip.corner = diag3 (2 * T.x.W) := by
    change _ - (T.x.recipient + diag3 (-2 * T.x.W)) = _
    ext
    simp
  rw [he]
  exact .diagonal (.dyad (by grain) (by weave) (by weave))

omit [T.x.Grain] in
theorem room : ‖T.slip.p‖ + T.slip.T * (T.reel .late).m ^ 100 < (c).outer := by
  change ‖T.x.recipient‖ + _ < _
  rw [T.x.recipient_norm]
  weave

include p

omit [T.x.Grain] in
theorem cargoCount : (T.deck.cargo .late).count ≤ T.x.lanes :=
  (p.quota.cargo T.deck .late).count.trans (by weave [T.x.lanes_ge])

theorem door : Bridge.CanAward c (T.reel .late) T.slip (c).pay.seat (T.seat .late) where
  old := p.ingress.allows
  new := p.minus.allows
  scale := by weave
  dyadic := Dyad.bits (by grain) (by weave)
  small := by weave
  token := token
  refine_i := p.ingress.refinement
  refine_m := p.minus.refinement
  pitch := by
    change Finer (T.x.h T.x.Ei * T.x.N) (T.x.g T.x.Ei)
    exact .dyad (by grain) (by weave) (by weave)
  width := by weave
  length := by weave
  aspect := by weave
  room := room
  seatA := closedBall_subset_closedBall' (by rw [dist_zero_right, add_comm]; exact room.le)
  seatB := closedBall_subset_closedBall (by weave)
  width_grid := by
    change Finer (T.x.g T.x.Em) T.x.W
    exact .dyad (by grain) (by weave) (by weave)

  cargo_inj := p.receives.injective
  cargo_dist := p.receive_dist
  cargo_grid i := by
    obtain ⟨s, _, hs⟩ := p.receives.slots
    exact ⟨_, hs i⟩
  dest i := (Mounted.ain_sub T i).symm
  regions := by
    have h : Woven _ T.slip.corner _ _ := p.ain_late.recenter corner_aligned
    obtain ⟨s, hr, hs⟩ := h.slots
    exact ⟨_, (by decide : 1 ≤ 100000).trans p.quota.lanes, T.lanes_cap,
      s, hs, hr.regions (cargoCount p)⟩
  spent := by
    refine ⟨T.x.spentCenter, 1, le_rfl, by weave, ?_, p.spentRows.bank, fun i => ?_⟩
    · exact (T.x.δ_dist _ _).trans (by weave)
    · exact le_trans (by weave) (p.cargo_far i)

theorem settle {s}
    (g : Terminal.Grid ((c).cell T.x.Em) T.x.scene (localize T.x.recipient T.husk) s)
    (hs : ∀ i, (s i).lane = Manifest.lane i) :
    Terminal.Settle s (slope T) where
  small := by
    rintro (i | i)
    · exact (norm_zero.trans_le zero_le_one)
    · exact (tilt_bound T i).trans (Bridge.Mag.offset_mem.2.le.trans (by norm_num))
  choice := by
    let cargo (i : d.Cargo .late) : d.Husk := .inr (.inl i)
    have site (i) : T.manifest.send T.x i =
        T.x.recipient + readAt (T.x.g T.x.Em) (s (cargo i)).site := by
      have he : T.manifest.send T.x i - T.x.recipient =
          point ((c).cell T.x.Em) (s (cargo i)) :=
        congrFun g.point (cargo i)
      rw [point, show (s (cargo i)).lane = 0 from hs _, offset_zero, add_zero] at he
      exact sub_eq_iff_eq_add'.mp he
    intro i j he hmod
    rw [hs, hs] at he
    rcases i with (i | i | i) <;> rcases j with (j | j | j)
    · rfl
    · exact (Nat.succ_ne_zero _ he).elim
    · rfl
    · exact (Nat.succ_ne_zero _ he.symm).elim
    · exact congrArg skew (p.stow.scan_match (site i) (site j) hmod)
    · contradiction
    · rfl
    · contradiction
    · rfl

theorem signRate : Rate c T.signFee := by
  have := p.funds .late
  apply rate_of_amp p.minus.allows
  have hi : (c).high ≤ (c).Q := (c).u_mono (by decide)
  have ht := token (T := T)
  exact ⟨((inv_anti₀ (Real.exp_pos _) hi).trans ht.1), ht.2.trans (by weave)⟩

omit p [T.x.Grain] in
theorem sailRadius : Radius c (Terminal.radius c) := ⟨by weave, by weave⟩

theorem exit_board : T.exit.OK c ∧ T.exit.Apart := by
  have b := (p.huskRows.classic (r := T.x.exitRad) ⟨by weave, by weave⟩)
  let B := Terminal.stock c T.x.Em T.husk T.x.exitRad
  have hb (i) : T.exit.port i = B.port i := by cases i <;> rfl
  have hr (i) : T.exit.rad i = B.rad i := by cases i <;> rfl
  refine ⟨⟨?_, ?_, ?_, ?_, b.ok.card⟩, ?_⟩
  · intro i; rw [hb]; exact b.ok.h i
  · intro i; rw [hr]; exact b.ok.rad i
  · intro i; rw [hb]; exact b.ok.center i
  · rintro (i | i)
    · exact signRate p
    · exact b.ok.fee (.inr i)
  · intro i j he
    rw [hb, hb, hr, hr]
    exact b.apart i j he

theorem rates_ok : rates T :=
  haveI := p.funds .late
  ⟨cash p.minus.allows, by weave, token⟩

end

open Bridge Terminal

/-! ## The two layers -/

abbrev inter : ℝ := 0.048

variable (T)

/-- The coat: screen (lining it, all dark), then expose signs. -/
structure Pair where
  lining : Night d.Husk
  outer : Day (Sign d) (Sign d)
  setup : T.Commission
  layer : Screen c E T.husk (slope T) lining
  dark : Book.Paid c (T.seat .late) start inter lining.score
  showpiece : Expose c E T.sign angle T.signFee (radius c) outer
  day : Book.Paid c T.x.exposure inter stop outer.score

theorem lined [(c).Funds] : Book.Length c (inter - start) :=
  bookLength (by constructor <;> norm_num [inter, start])

theorem timed [(c).Funds] : Book.Length c (stop - inter) :=
  bookLength (by constructor <;> norm_num [inter, stop])

variable {T}

theorem order [T.x.Tuned] [T.x.Grain] (p : T.Commission) : Nonempty (Pair T) := by
  have := p.funds .late
  have cash := rates_ok p
  have fee : T.signFee ∈ Icc ((c).fee E) (Terminal.bill c E) := by
    unfold Studio.signFee Terminal.bill Terminal.cap
    constructor <;> finance [cash]
  have input : radius c ∈ input c := ⟨by pay [cash], by pay [cash]⟩
  have hire := (p.grants .late).terminal
  have h := p.huskRows
  have s := p.signRows
  obtain ⟨_, g, hg⟩ := h.layout
  obtain ⟨j, e, he⟩ := s.layout
  have align : Ordered j angle := by
    intro i k eq
    rw [he, he] at eq
    exact Fin.ext (Nat.add_right_cancel eq)
  obtain ⟨L, l, lp⟩ := hire.screen h.allows h.fits (lined T) g (settle p g hg)
  obtain ⟨D, y, yp⟩ := hire.expose s.allows s.fits (timed T) e align fee input
  rw [globalize] at l y
  exact ⟨⟨L, D, p, l, lp.seat h.edge, y, yp.seat s.edge⟩⟩

namespace Pair

variable (P : Pair T)

/-- Result of lining, per unit. -/
abbrev inner := P.lining.out

/-- Inputs to the exposure. -/
def flag (e : Env) (f : d.Husk → VF) (η : Sign d → ℂ) :=
  Book.encode (P.inner e f ∘ Sum.inl) η

/-- Expose signs with visibility ratio β / T.x.τ.
Through carrier uses supplied proxy. -/
def solver : Cape d where
  score := P.lining.score.seq P.outer.score
  launch e f β η :=
    let x := P.flag e f η
    let z := β / T.x.τ
    ⟨splice P.lining.score.b 0 (P.outer.emission e x z), P.outer.out e x z⟩
  pilot e f q :=
    (page T).saved c P.outer.score T.x.exposure e q (P.inner e f ∘ Sum.inr)

variable {e : Env} {f : d.Husk → VF}
variable {β : ℂ} {η : Sign d → ℂ}

theorem flag_one : P.flag e f 1 = P.inner e f ∘ Sum.inl :=
  funext fun _ => one_smul ℂ _

theorem primary :
    P.solver.primary e f = P.outer.out e (P.inner e f ∘ Sum.inl) 0 := by
  change P.outer.out e (P.flag e f 1) (0 / T.x.τ) = _
  rw [flag_one, zero_div]

theorem seam : P.lining.score.b = P.outer.score.a :=
  P.dark.match_time P.day

theorem left : P.lining.score.I ⊆ P.solver.score.I :=
  MotionSchedule.left_subset P.seam P.day.le

theorem right : P.outer.score.I ⊆ P.solver.score.I :=
  MotionSchedule.right_subset P.seam P.dark.le

include P

theorem mag : Mag.Valid c := (P.setup.grants .late).mag

theorem has (a : Arranged T P.solver.score e f) (i) :
    IsPacket (radius c) (P.inner e f i) :=
  P.layer.has (a.mild.mono P.left) (a.profiles i).packet

theorem loaded (a : Arranged T P.solver.score e f) :
    (page T).Has (P.inner e f ∘ Sum.inr) :=
  fun _ => P.has a _

variable [T.x.Tuned] [T.x.Grain]

theorem cash : rates T := rates_ok P.setup

theorem allow : (c).Allows E := P.setup.minus.allows

theorem flagBoard : Solid c T.x.exposure (banner T) :=
  P.setup.signRows.classic sailRadius

theorem sailBoard : Solid c T.x.exposure (sail T) :=
  P.setup.signRows.solid (signRate P.setup) sailRadius

variable [(T.caps .late).Funds]

theorem space : Space c E P.outer.score T.x.exposure (page T) :=
  .of_layout (P.setup.library _) P.allow (timed T) P.day
    (T.inside.exposure.trans (T.inside.seat _))
    ((P.setup.huskRows.classic sailRadius).ok.map Sum.inr_injective) fun i x hx => by
      have hd : dist x T.x.led ≤ T.x.e 259 := hx
      weave [P.setup.corn_far i, dist_triangle (T.corn i) x T.x.led, hd]

/-! ### Lining -/

abbrev ceiling (y : Caps) := y.N ^ (0.0012 : ℝ)

theorem look (a : Arranged T P.solver.score e f) (i) :
    Picture c E (poses (slope T) i) (f i) (P.inner e f i) 11 :=
  P.layer.look (a.mild.mono P.left) (a.profiles i).packet ((a.profiles i).sup P.allow P.mag.toGood)

theorem bound (a : Arranged T P.solver.score e f) (i) :
    SupLe (P.inner e f i) (ceiling c) :=
  (P.look a i).norm.mono (by pay [P.cash])

theorem test_inner {m e} {f : ℂ → d.Husk → VF}
    (te : TestEnv m P.solver.score.I e) (tf : ∀ i, TestVF m (fun z => f z i))
    (a : ∀ z ∈ disk, Arranged T P.solver.score (e z) (f z)) (i) :
    TestVF m (fun z => P.inner (e z) (f z) i) :=
  P.layer.test (te.mono P.left) (tf i)
    (fun z hz => (a z hz).mild.mono P.left)
    (fun z hz => ((a z hz).profiles i).packet)
    (fun z hz => ((a z hz).profiles i).sup P.allow P.mag.toGood)

/-! ### Exposing signs -/

theorem poses (a : Arranged T P.solver.score e f) (b : ‖β‖ ≤ 1) (s : ∀ i, ‖η i‖ ≤ window T) :
    Poses c E T.sign T.signFee (radius c) P.outer e (P.flag e f η) (β / T.x.τ) where
  mild := a.mild.mono P.right
  has i := (P.has a _).smul _
  sup i := ((P.bound a _).smul _).mono (by unfold Terminal.cap; pay [P.cash, s i])
  charge := by
    unfold Charges Studio.signFee Terminal.bill Terminal.cap
    rw [norm_div, Complex.norm_of_nonneg P.cash.2.1.le]
    finance [P.cash, b]

theorem unlit (a : Arranged T P.solver.score e f) (s : ∀ i, ‖η i‖ ≤ window T) :
    Poses c E T.sign T.signFee (radius c) P.outer e (P.flag e f η) 0 := by
  simpa only [zero_div] using P.poses a (β := 0) (by simp) s

theorem unit (a : Arranged T P.solver.score e f) :
    Poses c E T.sign T.signFee (radius c) P.outer e (P.inner e f ∘ Sum.inl) 0 := by
  have hh := P.unlit a (η := 1) (fun _ => (norm_one (α := ℂ)).le.trans (by pay [P.cash]))
  simpa only [flag_one] using hh

theorem lane (a : Arranged T P.solver.score e f) (s : ∀ i, ‖η i‖ ≤ window T) (i) :
    (P.solver.launch e f 0 η).sign i = η i • P.solver.primary e f i := by
  rw [primary]
  change P.outer.out _ _ (0 / T.x.τ) _ = _
  rw [zero_div]
  exact P.showpiece.lane (P.unlit a s) (P.unit a) rfl

section
variable (a : Arranged T P.solver.score e f)
variable (b : ‖β‖ ≤ 1) (s : ∀ i, ‖η i‖ ≤ window T)

include a s in
/-- Heated inlet from the lining even without derivative estimates
on the incoming profiles. -/
theorem heated {k B} (k' : k ∈ reach c) (B' : B ∈ beat c)
    (w : Pace P.solver.score.I k B e.w) (i) :
    Jets k (second c k B) (P.flag e f η i) := by
  let j := @Sum.inl _ d.Corn i
  have silky := P.layer.silky (i := j) (a.mild.mono P.left) (a.profiles j).packet
    ((a.profiles j).sup P.allow P.mag.toGood) k'.2 (original B') (w.mono P.left)
  exact (silky.jetOn.const_smul (η i)).weaken (by finance [s i, P.cash, B'.1])

include a b s

/-- Seam emission tiny at transition to exposure, thanks to service fee there. -/
theorem inlet :
    SupLe (P.outer.emission e (P.flag e f η) (β / T.x.τ) P.outer.score.a)
      ((c).Q ^ (-0.4 : ℝ)) := by
  have o := P.poses a b s
  rw [P.showpiece.inlet o]
  apply (P.flagBoard.ok.loose.sup_load (W := (c).Q ^ (-0.8 : ℝ)) o.has _ o.sup _ _).mono
  · unfold Terminal.cap; finance [P.cash]
  · unfold Terminal.cap; pay [P.cash]
  · intro i
    change ‖β / (T.x.τ : ℂ)‖ * (c).fee E ≤ _
    rw [norm_div, Complex.norm_of_nonneg P.cash.2.1.le]
    finance [b, P.cash]
  · finance

theorem relit [KernelTheory] :
    Relit T P.solver.score e β (P.solver.launch e f β η) := by
  have o := P.poses a b s
  have rad := P.showpiece.through o
  have len := duration P.dark (lined T)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Radiant.zero len (by pay [P.cash])).seq rad P.seam
      (by simpa only [Pi.zero_apply, zero_sub] using (P.inlet a b s).neg)
  · exact ite_eq_left (sub_pos.mp len.pos)
  · change SupLe (splice _ _ _ P.outer.score.b - _) _
    rw [splice, ite_eq_right (P.seam.trans_lt rad.span).not_gt]
    exact P.showpiece.outlet o
  · rintro rfl
    change splice _ _ (P.outer.emission _ _ _) = _
    rw [zero_div, P.showpiece.zero (P.unlit a s)]
    exact funext fun _ => ite_self _
  · exact fun i => (P.showpiece.has o i).mono (show radius c ≤ T.x.exitRad by pay [P.cash])
  · exact fun i => (P.showpiece.look o (o.sup i)).norm.mono (by unfold Terminal.cap; pay [P.cash])
  · intro k B k' B' w
    exact Book.pace_splice P.seam (Book.pace_zero (bill_nonneg B'))
      (invoice B' (P.showpiece.pace o k'.2 (reheated B') (reheat B' (w.mono P.right))
        (P.heated a s k' B' w)))
  · intro k B k' B' w i
    exact (P.showpiece.silky o k'.2 (original B') (w.mono P.right) i).weaken
      (by finance [P.cash, B'.1])

end

/-! ### Calibration -/

variable {k : ℕ}

theorem visit (a : Arranged T P.solver.score e f) (i) :
    SupLe (P.inner e f i - (1 : ℂ) • target c (Terminal.poses (slope T) i))
      (E⁻¹ * 11) := by
  have near := (P.look a i).sup
  rw [(a.profiles i).read] at near
  exact near

theorem jets (a : Arranged T P.solver.score e f) (w : Dear T P.solver.score e.w k) (i) :
    Jets (k + 1) ((c).N ^ (0.011 : ℝ)) (P.inner e f i) :=
  (P.layer.sharp (a.mild.mono P.left) (a.profiles i).packet
    ((a.profiles i).sup P.allow P.mag.toGood)
    (k := k + 1) ⟨Nat.le_succ_of_le w.lo, w.hi, fun t ht => w.jet t (P.left ht)⟩).weaken
    (by pay [P.cash])

/-- Sign calibration is a two-look comparison. The second packet
is driven by the *actual* read of the first, not calibrated
to one afresh. -/
theorem sharp (a : Arranged T P.solver.score e f) (w : Dear T P.solver.score e.w k) (i) :
    Sharp T k (unitVec i.1) 0 (P.solver.primary e f i) := by
  rw [primary]
  have o := P.unit a
  have b := P.bound a (.inl i)
  have rad : radius c ≤ (c).N ^ (0.5 : ℝ) := by pay [P.cash]
  have dr : Terminal.Dear c E k P.outer.score.I e :=
    ⟨w.lo, Nat.le_of_succ_le w.hi, fun t ht => (w.jet t (P.right ht)).order (Nat.le_succ _)⟩
  refine ⟨?_, (P.showpiece.sharp o b dr).weaken (by pay [P.cash])⟩
  exact P.mag.rotated ((P.has a (.inl i)).mono rad)
    ((P.visit a (.inl i)).mono (by pay [P.cash]))
    ((P.showpiece.has o i).mono rad)
    ((P.showpiece.look o b).sup.mono (by pay [P.cash]))

/-! ### Corn storage -/

variable {q : Tape}

theorem stores (a : Arranged T P.solver.score e f) (p : (c).Proxy P.solver.score.I q) (i) :
    Shield.Saved c P.outer.score e q (radius c)
      (P.inner e f (.inr i)) (P.solver.pilot e f q i) (ceiling c) :=
  P.space.saved (a.mild.mono P.right) (p.mono P.right) (P.loaded a)
    (fun _ => P.bound a _) i

omit [(T.caps .late).Funds] in
theorem weather {u} (w : Dear T P.solver.score u k) (t) (ht : t ∈ P.outer.score.J) :
    JetBoundOn (k + 1) 2 ((c).V ^ (-0.1 : ℝ)) (u t) univ
      ((c).E0 ^ (-0.0001 : ℝ) / (c).V) :=
  (((w.jet t (P.right (Ico_subset_Icc_self ht))).order (Nat.le_succ _)).shrink
     (by pay [P.cash])).weaken (by pay [P.cash])

omit [(T.caps .late).Funds] in
theorem room : 4 * radius c ≤ T.x.exitRad := by pay [P.cash]

theorem rested (a : Arranged T P.solver.score e f) (p : (c).Proxy P.solver.score.I q) :
    Rested T P.solver.score e q (P.solver.pilot e f q) where
  has i := (P.stores a p i).packet.mono P.room
  sup i := (P.stores a p i).sup.mono (by unfold Shield.inflation; pay [P.cash])
  silky k' B' w r i := ((P.stores a p i).silky k'.2 P.space.length B'.1
    (w.mono (Ico_subset_Icc_self.trans P.right)) (r.mono (Ico_subset_Icc_self.trans P.right))
    |>.softer (by norm_num) (by norm_num)).weaken (by finance [P.cash, B'.1])
  sharp w r i := by
    have jets := P.jets a w (.inr i)
    have s := P.stores a p i
    refine ⟨?_, (s.sharp (Nat.le_of_succ_le w.hi) P.space.length (P.weather w) (P.weather r)
      jets).weaken (by pay [P.cash])⟩
    -- Screen tilted the profile and storage hardly changed it.
    have off := (tilt_bound T i).trans (Mag.offset_mem.2.le.trans (by norm_num : (0.01 : ℝ) ≤ 1))
    refine P.mag.translate (p := Terminal.poses (slope T) (.inr i))
      off (s.packet.mono (by pay [P.cash])) ?_
    exact ((s.near (jets.order (Nat.le_succ_of_le w.lo))).trans
      (P.visit a (.inr i))).mono (by pay [P.cash])

/-! ### Activation -/

section
variable {v : d.Corn → ℂ}
variable (a : Arranged T P.solver.score e f)
variable (p : (T.caps .late).Proxy P.solver.score.I q)
variable (s : ∀ i, ‖η i‖ ≤ window T) (b : ∀ i, ‖v i‖ ≤ capacity (T.caps .late))

include a s b

theorem layer_shadow :
    Shadow c P.lining.score ((c).cut E T.husk) ((banner T).sum (page T)) e
      (Book.encode f (Sum.elim η v))
      (Sum.elim (P.flag e f η) (Book.encode (P.inner e f ∘ Sum.inr) v))
      0 (Terminal.price c) (Terminal.cost c) := by
  let x := Sum.elim η v
  have bound (i) : ‖x i‖ ≤ capacity c := by
    cases i with
    | inl i => exact (s i).trans (by finance [P.cash])
    | inr i => exact b i
  have stage := P.layer.shadow (x := Book.encode f x) (a.mild.mono P.left)
    (fun i => (a.profiles i).packet.smul _)
    (fun i => (((a.profiles i).sup P.allow P.mag.toGood).smul (x i)).mono
      (by finance [bound i, P.cash]))
  have boards : (banner T).sum (page T) = stock c E T.husk (radius c) := by
    apply Board.ext <;> funext i <;> cases i <;> rfl
  have out : P.lining.out e (Book.encode f x) =
      Sum.elim (P.flag e f η) (Book.encode (P.inner e f ∘ Sum.inr) v) := by
    funext i
    refine (P.layer.smul (a.mild.mono P.left) (a.profiles i).packet _).trans ?_
    cases i <;> rfl
  rw [boards, ← out]
  exact stage

include p

theorem shadow :
    let g := P.solver.launch e f T.x.τ η
    EqOn q ((c).proxyOf g.J) P.solver.score.J →
    Shadow c P.solver.score ((c).cut E T.husk) T.exit e
      (Book.encode f (Sum.elim η v)) (cover g (P.solver.pilot e f q) v) g.J
      (Cabin.price c) (Cabin.cost c) (Dress c P.solver.score) := by
  intro g proxy
  let x := P.flag e f η
  let z := (T.x.τ : ℂ) / T.x.τ
  let stage := P.outer.emission e x z
  have charge : z = 1 := div_self (Complex.ofReal_ne_zero.mpr P.cash.2.1.ne')
  have o := P.poses a (β := T.x.τ)
    (by rw [Complex.norm_of_nonneg P.cash.2.1.le]; exact P.cash.2.2.2) s
  have within : EqOn q ((c).proxyOf stage) P.outer.score.J := by
    intro t ht
    refine (proxy ⟨le_trans (P.dark.le.trans P.seam.le) ht.1, ht.2⟩).trans ?_
    exact congrArg (c).project (ite_eq_right (P.seam.le.trans ht.1).not_gt)
  have solo : Shadow c P.outer.score (banner T) (sail T)
      e x (P.outer.out e x z) stage (Terminal.price c) (Terminal.cost c) := by
    change Poses _ _ _ _ _ _ _ x z at o
    unfold stage
    rw [charge] at o ⊢
    exact P.showpiece.shadow o
  have part := P.space.store v o.mild (p.mono P.right)
    (P.showpiece.through o) within solo
    (by finance [P.cash]) (by finance [P.cash])
    P.flagBoard.ok P.flagBoard.within
    P.sailBoard.ok P.sailBoard.apart
    (fun _ => show _ ≤ T.signFee from by unfold Studio.signFee; finance [P.cash])
    (P.loaded a) (fun _ => (P.bound a _).mono (by pay [P.cash]))
    (fun i => (b i).trans (by finance [P.cash]))
  have both := (P.layer_shadow a s b).seq_dress part P.seam
  have broaden (y) :
      Cord c (((sail T).grow 2).sum ((page T).grow 4)) T.exit y y 1 id := by
    refine Cord.enlarge c y rfl rfl ?_
    rintro (_ | _)
    · change 2 * radius c ≤ T.x.exitRad
      pay [P.cash]
    · exact P.room
  exact (both.post_tagged (broaden _) (fun dress => dress)).mono
    (by finance [P.cash]) (by finance [P.cash])

end
theorem charter [KernelTheory] : Charter T P.solver where
  paid := P.dark.seq (P.day.seat T.inside.exposure)
  glow a b s := P.relit a b s
  rested := P.rested
  lane := P.lane
  sharp := P.sharp
  test_glow {m e f β η} te tf tb ts a b s := by
    obtain ⟨j, sign⟩ := P.showpiece.test (te.mono P.right)
      (x := fun z => P.flag (e z) (f z) (η z))
      (fun i => (P.test_inner te tf a _).smul (ts i))
      (tb.div (Test.real T.x.τ) (fun _ _ => Complex.ofReal_ne_zero.mpr P.cash.2.1.ne'))
      (fun z hz => P.poses (a z hz) (b z hz) (s z hz))
    exact ⟨Book.tape_glue TestTape.zero j _, sign⟩
  test_pilot {m e f q} te tf tq a p i :=
    P.space.test (w := fun z => P.inner (e z) (f z) ∘ Sum.inr)
      (te.mono P.right) (tq.mono P.right) (fun _ => P.test_inner te tf a _)
      (fun z hz => (a z hz).mild.mono P.right) (fun z hz => (p z hz).mono P.right)
      (fun z hz => P.loaded (a z hz)) (fun z hz _ => P.bound (a z hz) _) i
  shadow a p s b := P.shadow a p s b
  exit_ok := (exit_board P.setup).1
  exit_apart := (exit_board P.setup).2

end Pair

theorem build [KernelTheory] [T.x.Tuned] [T.x.Grain] (p : T.Commission) :
    ∃ D, Charter T D := by
  obtain ⟨P⟩ := order p
  have := p.funds .late
  exact ⟨_, P.charter⟩

end Cape
end StableCascade.Cabin

end

end OAI.MathematicalPhysics.NavierStokes
