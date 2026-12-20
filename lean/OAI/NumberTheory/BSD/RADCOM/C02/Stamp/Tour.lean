module
public import OAI.NumberTheory.BSD.RADCOM.C02.Rhythm
public import OAI.NumberTheory.BSD.RADCOM.C02.OuterMean
public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Ticket
public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.QRC

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open Filter
open OAI.NumberTheory.HeckeWeil.T
open scoped Classical
open OAI.NumberTheory.BSD.RADCOM.Layout
open OAI.NumberTheory.BSD.RADCOM.C02
open scoped Topology

namespace OAI.NumberTheory.BSD.RADCOM.Stamp

variable {K : Type} [Field K] [CharZero K] {I : Type 1} {S : Setup K I}
  {τ : Type} {D : Decor τ} {L : Layout τ} {s : Spec S}

/-! ## Common raw quotes and volumes -/

abbrev Cold (D : Decor τ) := ∀ {L : Layout τ}, Card ℚ D L → ℝ

def Spec.Common (s : Spec S) (cold : Cold D) : Prop :=
  ∀ {L : Layout τ} (g : Card ℚ D L),
    Tendsto (fun q => (D.quote q.2 (g.map (fun a => (a : K)))).unbotD 0)
      (s.u : Filter S.Pair) (𝓝 (cold g))

def QRC.raw (r : QRC D) (cold : Cold D) (H : ℝ) : ℝ :=
  cold (r.card ℚ H) - H * Real.log (Nat.card r.r)

def QRC.rawVol (r : QRC D) (cold : Cold D) : ℝ :=
  limUnder atTop (r.raw cold)


structure Book (D : Decor τ) where
  tax : Layout τ → ℝ
  v : QRC D → ℝ

def Book.vol (b : Book D) (r : QRC D) := b.v r + b.tax r.L

structure Book.Sharp (b : Book D) (cold : Cold D) (c : Contact D) : Prop where
  tendsto_raw (r : QRC D) : Tendsto (r.raw cold) atTop (𝓝 (r.rawVol cold))
  dominates (r : QRC D) : r.rawVol cold ≤ b.vol r
  contact (t : τ) : (c.rc t).rawVol cold = b.vol (c.rc t)

/-- The modified prices give this book of volumes. The `v` here is
the local valuation; `Book.vol` gives the volume with tax. -/
structure Ribbon.Matches (r : Ribbon s D) (b : Book D) : Prop where
  tax (J L) : (r.hand J).tax L = Money.cast s.u (b.tax L)
  v (x : QRC D) : ∃ f : ℝ → ℝ, Tendsto f atTop (𝓝 (b.v x)) ∧ ∀ J, 0 < J →
    (r.hand J).q J (origin K (fun _ => x.r)) (fun _ => x.box.toGen K) =
      ↑(Money.cast s.u (f J))

/-! ## Venue -/

def Spec.mix {A : Type*} (u : Ultrafilter A) (f : A → Spec S) : Spec S where
  u := u.bind (fun a => (f a).u)
  map := by
    ext q
    change (∀ᶠ a in u, q ∈ (f a).u.map Sigma.fst) ↔ q ∈ S.u
    simp only [Spec.map, eventually_const]


def far : Ultrafilter ℕ := Ultrafilter.of atTop

variable {P : Type} {ν : P → ℝ} {R : Rhythm ν}

def _root_.OAI.NumberTheory.BSD.RADCOM.C02.Rhythm.outer (R : Rhythm ν) : Rhythm ν where
  Sample i v := OuterMean.Fiber (R.Sample i v) far
  mean i v := (OuterMean.exists_fatou far (fun _ => R.mean i v)).choose
  wt_pos := R.wt_pos
  rate := R.rate
  pos := R.pos
  fast := R.fast

/-- A world fixes the coefficient field and inner filter. -/
structure World (I : Type 1) where
  K : Type
  [field : Field K]
  [char : CharZero K]
  setup : Setup K I

attribute [instance] World.field World.char

structure Venue (R : Rhythm ν) (I : Type 1) (D : Decor τ) where
  w : ℕ → P → World I
  spec : ∀ i v, R.Sample i v → Spec (w i v).setup
  cold : Cold D

def Venue.Common (V : Venue R I D) : Prop :=
  ∀ i v j, (V.spec i v j).Common V.cold

def Venue.outer (V : Venue R I D) (i : ℕ) (v : P) (j : R.outer.Sample i v) :
    Spec (V.w i v).setup :=
  Spec.mix j.val (fun p => V.spec i v p.2)

def Venue.Towers (V : Venue R I D) :=
  ∀ i v j, Ribbon (V.outer i v j) D

variable {V : Venue R I D}


/-! ## Arithmetic patterns -/

def QRC.ticket (r : QRC D) (K : Type) [Field K] (I : Type 1) (H : ℝ) : Ticket D K I where
  L := r.L
  R := Rows.const I r.r
  H := H
  x := origin K _
  y := fun _ => r.box.toGen K

inductive Pattern (A E : Type 1)
  | fixed (a : A) (H : ℝ) (pos : 0 < H)
  | move (e : E) (t j : ℕ)

/-- Schedule of comparisons. `budget i e` is the final cost for the
readout inequality on query `e` at scale change from i to i+1.
`penalty i e t j` is the cost for mixed comparison on this query
before taking the limit and before multiplying by the inverse temperature.
-/
structure Tour (V : Venue R I D) (A E : Type 1) where
  clock : Clock
  constRC : A → QRC D
  ride : ∀ i v, E → Ride D (V.w i v).K I
  budget : ℕ → E → ℝ
  penalty : ℕ → E → ℕ → ℕ → ℝ

namespace Tour

variable {A E : Type 1} (T : Tour V A E)

def ticket (long : Bool) (i : ℕ) (v : P) :
    Pattern A E → Ticket D (V.w i v).K I
  | .fixed a H _ => (T.constRC a).ticket _ I H
  | .move e t j => (T.ride i v e).ticket (T.clock.J j) (T.clock.horizon long t j)

def toll (i : ℕ) : Pattern A E → ℝ
  | .fixed .. => 0
  | .move e t j => T.penalty i e t j


def phi (long : Bool) (a : ℝ) (l : List (Pattern A E)) (p : R.Beat) : ℝ :=
  Ticket.phi a (l.map (T.ticket long p.i p.v)) (V.spec p.i p.v p.j)

structure Ready [Fintype P] : Prop where
  covers (r : QRC D) :
    ∃ (b : QBox r.r (D.Let r.L)) (hb : b.Good), r.box ≤ b ∧ b ≤ r.box ∧
      ∃ a, T.constRC a = ⟨r.L, r.r, b, hb⟩
  same_layout (e : E) (i v i' v') : (T.ride i v e).L = (T.ride i' v' e).L
  valid (e : E) : ∃ b, 0 ≤ b ∧
    ∀ i v, (T.ride i v e).Valid (V.w i v).setup b
  pay (i : ℕ) (e : E) (t : ℕ) :
    Tendsto (fun j => T.clock.J j * T.penalty i e t j) atTop (𝓝 (T.budget i e))
  compare (a : ℝ) (ha : 0 < a) (l : List (Pattern A E)) (i v j) :
    T.phi true a l ⟨i+1,v,j⟩ ≤ R.avg i (T.phi false a l) + (l.map (T.toll i)).sum

/-! ## Readout -/

end Tour


structure Calibration where
  factor : ℝ → ℝ
  tends : Tendsto factor atTop (𝓝 1)
  correction : ℝ → ℝ

def Calibration.score (m : Calibration) (J x : ℝ) : ℝ :=
  J * (m.factor J * x - m.correction J)

def Ribbon.response (rb : Ribbon s D) (r : Ride D K I)
    (m : Calibration) (J t : ℝ) : ℝ :=
  m.score J ((r.ticket J t).adjusted (rb.hand (t * J)))

/-- Asymptotic response at short and long horizons reads out the negative
of the payoff. -/
structure Ribbon.Reading (rb : Ribbon s D) (r : Ride D K I)
    (m : Calibration) (payoff error : ℝ) (c : Clock) : Prop where
  short (t : ℕ) (ε : ℝ) (h : 0 < ε) :
    ∀ᶠ j in atTop, rb.response r m (c.J j) (c.T t) + payoff ≤ error / c.T t + ε
  long (t : ℕ) (ε : ℝ) (h : 0 < ε) :
    ∀ᶠ j in atTop, -ε ≤ rb.response r m (c.J j) (c.L t j) + payoff


namespace Tour

variable {A E : Type 1} (T : Tour V A E)

def Reads (tower : V.Towers) (e : E) (payoff : R.outer.Beat → ℝ) : Prop :=
  OAI.NumberTheory.RankCircuits.Mean.Bounded payoff ∧
  ∃ (m : Calibration) (error : ℝ),
    (∀ i v j, (tower i v j).Reading (T.ride i v e) m (payoff ⟨i,v,j⟩) error T.clock) ∧
    /- uniform upper bound at a fixed short horizon, to exchange limits with means -/
    (∀ t, ∃ B, ∀ᶠ n in atTop, ∀ i v j,
      (tower i v j).response (T.ride i v e) m (T.clock.J n) (T.clock.T t) ≤ B)

def Transfers [Fintype P] (tower : V.Towers) : Prop :=
  ∀ e payoff, T.Reads tower e payoff →
  ∀ i v j, R.outer.diff i v j payoff ≤ T.budget i e

end Tour

/-- Goal: choose marked prices for comparison. -/
def Transfer : Prop :=
  ∀ {P : Type} [Fintype P] [Nonempty P] {ν : P → ℝ} {R : Rhythm ν}
    {I : Type 1} {τ : Type} {D : Decor τ}
    {V : Venue R I D}, V.Common →
    ∀ {A E : Type 1} {T : Tour V A E}, T.Ready →
      ∀ c : Contact D, ∃ (b : Book D) (tower : V.Towers),
        b.Sharp V.cold c ∧ (∀ i v j, (tower i v j).Matches b) ∧ T.Transfers tower

end OAI.NumberTheory.BSD.RADCOM.Stamp
