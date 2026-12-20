module
public import OAI.NumberTheory.BSD.RADCOM.C02.Rows
public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Hand

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open Filter
open OAI.NumberTheory.HeckeWeil.T
open scoped Classical
open OAI.NumberTheory.BSD.RADCOM.Layout

open scoped Topology

namespace OAI.NumberTheory.HeckeWeil.T.Gen

/-- Quote exposing row at zero. -/
def exposed {K : Type} [Field K] {C : Tariff K} (P : Price Site C)
    (dir : Plane) (J : ℝ) {R : Type} [Finite R] (x : Gen K R) : WithBot ℝ :=
  P.score (((View.atom 0 R).prod (x.view.map (· - J • dir))).map (cloud 1))
    (x.s ∘ Prod.snd) x.tensor

end OAI.NumberTheory.HeckeWeil.T.Gen

namespace OAI.NumberTheory.BSD.RADCOM.Stamp

variable {K : Type} [Field K] [CharZero K] {I : Type 1} {S : Setup K I}
  {τ : Type} {D : Decor τ} {L : Layout τ} {s : Spec S}

/-- One contraction in an arithmetic list. -/
structure Ticket (D : Decor τ) (K : Type) (I : Type 1) where
  L : Layout τ
  R : Rows I
  H : ℝ
  x : ∀ i, Gen K (R i)
  y : ∀ i, Gen K (R i × D.Let L)

namespace Ticket

variable (t : Ticket D K I)

def card : I → Card K D t.L :=
  D.joint t.H t.x t.y

/-- Ordinary subtraction. -/
def base (i : I) {C : Tariff K} (P : Price Site C) : ℝ :=
  ((t.x i).exposed P D.dir t.H).unbotD 0

def baseCash (s : Spec S) : Money s.u :=
  Money.mk s.u (fun q => t.base q.1 q.2)


structure Valid (S : Setup K I) (b : ℝ) : Prop where
  pos : 0 < t.H
  caged : Caged S.u t.x
  live : Live S.u t.x
  close : SeqClose S t.y (origin K _) b

/-- The marked price of this contraction less its base earnings and layout tax.
For valid tickets this exists uniquely and is uniformly bounded. -/
def adjusted (h : Hand s D) : ℝ :=
  Function.invFun (Money.cast s.u) <|
    h.cash t.card - t.baseCash s - h.tax t.L

section Mixed

variable (a : ℝ) (l : List (Ticket D K I))

def layout : Layout τ := Layout.fold Ticket.L l

def mixed (i : I) {C : Tariff K} (P : Price Site C) : ℝ :=
  (D.quote P (D.mark a (D.prodList Ticket.L (fun t => t.card i) l))).unbotD 0
    - rent a (layout l)
    - (l.map fun t => t.base i P).sum

/-- Raw comparison cost on a mixed list. -/
def phi (s : Spec S) : ℝ := limUnder (s.u : Filter S.Pair) (fun q => mixed a l q.1 q.2)

end Mixed

end Ticket

/-- Moving an aligned left tensor along a ray. -/
structure Ride (D : Decor τ) (K : Type) (I : Type 1) where
  L : Layout τ
  R : Rows I
  x : ℝ → ∀ i, Gen K (R i)
  y : ∀ i, Gen K (R i × D.Let L)

namespace Ride

def ticket (r : Ride D K I) (J T : ℝ) : Ticket D K I :=
  ⟨r.L, r.R, T * J, r.x T, r.y⟩


structure Valid (r : Ride D K I) (S : Setup K I) (b : ℝ) : Prop where
  caged {t} : 0 < t → Caged S.u (r.x t)
  live {t} : 0 < t → Live S.u (r.x t)
  close : SeqClose S r.y (origin K _) b

end Ride

/-- The min-max clock.
`J j` is inverse temperature in the Busemann argument.
`T t` is the short horizon and `L t j` the long horizon.
Long horizons are used at scale/beat `i+1`, short horizons at scale/beat `i`.
Crucially the short horizon is held *fixed* while sending `j` to infinity.
-/
structure Clock where
  J : ℕ → ℝ
  T : ℕ → ℝ
  L : ℕ → ℕ → ℝ
  j_pos : ∀ j, 0 < J j
  t_pos : ∀ t, 0 < T t
  l_pos : ∀ t j, 0 < L t j
  tendsto_j : Tendsto J atTop atTop
  tendsto_t : Tendsto T atTop atTop
  tendsto_l : ∀ t, Tendsto (L t) atTop atTop

/-- `long` selects horizon. -/
def Clock.horizon (c : Clock) (long : Bool) (t j : ℕ) : ℝ :=
  if long then c.L t j else c.T t


def Ticket.marked (a : ℝ) (l : List (Ticket D K I)) (i : I) :
    Card K D (Ticket.layout l) :=
  D.mark a (D.prodList Ticket.L (fun t => t.card i) l)

def Ticket.GoodList (S : Setup K I) (l : List (Ticket D K I)) : Prop :=
  ∀ t ∈ l, ∃ b, t.Valid S b

/-- Regularity properties used by the arithmetic side.
`bounded` is uniform across prices P, not just money bounds individually
on each spectrum. -/
structure Ticket.Regular (S : Setup K I) (a : ℝ) (l : List (Ticket D K I)) : Prop where
  live : Live S.u (Ticket.marked a l)
  bounded : ∃ b : ℝ, ∀ᶠ i in S.u, ∀ P : Price Site (S.C i), |Ticket.mixed a l i P| ≤ b
  tendsto (s : Spec S) :
    Tendsto (fun q => Ticket.mixed a l q.1 q.2) (s.u : Filter S.Pair) (𝓝 (Ticket.phi a l s))

/-- Auxiliary goal. -/
def TicketRegularity : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] {I : Type 1} {S : Setup K I}
    {τ : Type} {D : Decor τ} {a : ℝ} {l : List (Ticket D K I)},
    0 < a → Ticket.GoodList S l → Ticket.Regular S a l

end OAI.NumberTheory.BSD.RADCOM.Stamp
