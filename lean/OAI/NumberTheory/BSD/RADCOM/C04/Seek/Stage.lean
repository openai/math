module
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Found
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Moments
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.ParamsLarge

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find

/-- Per-index data of common restriction. Scales *not* yet chosen. -/
structure Stage (E : Curve) (g : ℕ) extends Input E g where
  n : ℕ
  R : ℝ
  W : ℝ
  C : ℝ
  /-- Tower depth for colors of small simplices, not for points. -/
  depth : ℕ

/-- Also choose scales. -/
structure Play (E : Curve) (g : ℕ) extends Stage E g where
  j : Axis g → ℕ

variable {E : Curve} {g : ℕ}

namespace Stage
variable (s : Stage E g)

abbrev k := torStage g s.n
abbrev rational := E.rational (E.packetField s.k)
abbrev color : Color E := .single s.depth 1
abbrev deg : ℝ := s.color.degree
abbrev play (j : Axis g → ℕ) : Play E g := ⟨s, j⟩

structure Basic : Prop extends Large g s.n, s.toInput.Ok s.R s.W s.C s.k where
  depth_le : s.depth ≤ s.k
  deg_le : s.deg ≤ s.n
  Wbox : s.W ∈ Set.Icc 1 (Real.sqrt s.n)
  Rbox : s.R ∈ Set.Icc 1 (s.n : ℝ)
  cost : |s.C| ≤ s.n

end Stage

/-- One group of small simplices. The band starts are offsets from `x`. -/
@[ext (flat := false)]
structure Cluster (E : Curve) (g : ℕ) where
  x : ℝ
  P : Fin g → E.Point KB

/-- Numerical parameters. -/
def q0 (g n : ℕ) : ℝ := OAI.NumberTheory.HeckeWeil.M.Gauss.dens (T g n) / T g n

def slack (n : ℕ) : ℝ := N n ^ (-0.3 : ℝ)

def Window (n : ℕ) (z : ℝ) : Prop := |z| ≤ 0.001 * n

/-- Box body constructor (default bandwidth if invalid). -/
def region (x e h : ℝ) : Box :=
  Band.box (if he : 0 < e ∧ e ≤ 0.54 then Band.ofEll x e he.1 he.2 else default) h

/-- Split condition on levels. -/
def Split {X : Type*} [OAI.NumberTheory.HeckeWeil.AR.Flags X] (f : X) : Prop :=
  ∀ t, ∃ U, IsCompl (OAI.NumberTheory.HeckeWeil.AR.cut f t) U

namespace Play
open OAI.NumberTheory.HeckeWeil.AR
variable (s : Play E g)

structure Ready : Prop extends LargeJ s.n s.j, s.toStage.Basic

abbrev radius := ell s.W s.deg s.n s.j
abbrev Λ := lam s.n s.j
abbrev σ := sd s.n s.j
abbrev m := mass s.n s.j
abbrev q := q0 g s.n

/-- Group usable at this play. -/
def Legal (c : Cluster E g) : Prop := ∀ i, c.P i ∈ s.rational

/-- Small simplex shape in a group at normalized start offset r. -/
def shape (c : Cluster E g) (r : ℝ) : Sim E g where
  color := s.color
  box := region (c.x + r * s.radius) s.radius s.radius
  P := c.P
  c i := (v s.n s.j i.succ)⁻¹

/-- Small simplex flag. -/
def small (c : Cluster E g) (r : ℝ) : s.A.X :=
  s.S.sim (s.shape c r)

/-- Regular card, by bin and grid point number. -/
def card (c : Cluster E g) (b t : ℕ) : s.A.X :=
  s.small c (off g s.n b t)

/-- The pool of card flags. -/
def pool (deck : Finset (Cluster E g)) : Finset s.A.X := by
  classical
  exact (deck ×ˢ (Finset.range s.n ×ˢ Finset.range (grids g s.n))).image
    (fun p => s.card p.1 p.2.1 p.2.2)

/-- Also allow off-grid within bins (any offset). -/
def extra (deck : Finset (Cluster E g)) : Set s.A.X :=
  {f | ∃ c ∈ deck, ∃ b : Fin s.n, ∃ r ∈ Set.Ioc (binL s.n b) (binU s.n b),
    s.small c r = f}

/-- Normalized lift, without clipping. -/
def H (f : s.A.X) : OAI.NumberTheory.ShaFiniteness.F s.B.L :=
  dil s.Λ⁻¹ (OAI.NumberTheory.ShaFiniteness.canonical (s.G f))

abbrev hcut (f : s.A.X) (t : ℝ) : s.B.L :=
  cut (X := OAI.NumberTheory.ShaFiniteness.F s.B.L) (s.H f) t

/-- Prediction of test f at hits of small simplex a. -/
def pred (f a : s.A.X) : ℝ := pair f a / s.m

def hit (z : ℝ) (a : s.A.X) : s.B.L :=
  cut (s.G a) (s.σ * tz g s.n z)

/-- Join of all hits. -/
def peak (deck : Finset (Cluster E g)) (z : ℝ) : s.B.L :=
  (s.pool deck).sup (s.hit z)

/-- Bin price, defined using a dummy group. -/
def price (z : ℝ) : ℝ :=
  len (⨆ t : Fin (grids g s.n), s.hit z (s.card ⟨0, 0⟩ 0 t))

/-- Deck weight (using zero-strike price). -/
def weight (todo : Finset (Axis g)) : ℝ :=
  s.n * s.price 0 * ∏ i ∈ todo, K s.n s.j i

/-- Condition on a deck. -/
structure Usable (todo : Finset (Axis g)) (deck : Finset (Cluster E g)) : Prop where
  legal : ∀ c ∈ deck, s.Legal c
  many : deck.card ≤ ∏ i ∈ todo, cnt g s.n i

/-- A panel. -/
structure Panel where
  todo : Finset (Axis g)
  deck : Finset (Cluster E g)
  test : s.A.X

structure Sound (p : s.Panel) : Prop extends s.Usable p.todo p.deck where
  cap : InCap 0 1 p.test
  split : Split p.test

/-- A sufficient amount of comparisons can be made on the given flag.
The target of comparison may vary with the place. -/
def Sends (M fee : ℝ) (f : s.A.X) (target : Set s.A.X) : Prop :=
  ∃ (places : Finset (OAI.NumberTheory.RankCircuits.FinPlace s.field)) (α : OAI.NumberTheory.RankCircuits.FinPlace s.field → ℝ),
    fee * M ≤ ∑ v ∈ places, placeWeight s.field v * α v ∧
    ∀ v ∈ places, 0 < α v ∧ ∃ f' ∈ target, Close s.A v f f' (α v) (s.q ^ 3)

/-- Relative to M, lift levels are cheap. -/
def Cheap (M : ℝ) (f : s.A.X) : Prop :=
  ∀ t, s.B.ht (cut (s.G f) t) ≤ ↑(s.q ^ 3 * M * s.Λ : ℝ)

/-- Advance one step from panel p to panel r, using auxiliary flag y.
Parameter β for the current axis i. -/
structure Edge (p r : s.Panel) (i : Axis g) (β M : ℝ) (y : s.A.X) : Prop where
  mem : i ∈ p.todo
  erase : p.todo.erase i = r.todo
  pos : 0 < M
  new_cost : ∀ a ∈ s.pool r.deck, s.A.h a ≤ ↑(s.m * M * (1 + slack s.n) : ℝ)
  old : ∀ a ∈ s.pool p.deck, s.Cheap M a
  cover : ∀ a ∈ s.pool p.deck,
    s.Sends M ((1 - 4 / s.n) * v s.n s.j i) a (s.extra r.deck)
  test : s.Cheap M p.test
  carry : s.Sends M β⁻¹ p.test {f | InCap 0 1 f ∧ r.test ≤ f}
  aux : s.Cheap M y
  aux_cap : InCap 0 1 y
  aux_zero : ∀ a ∈ s.pool r.deck, s.pred y a = 0
  aux_send : s.Sends M (1 - slack s.n) y
    {f | InCap 0 1 f ∧ ∀ a ∈ s.pool r.deck, 1 - slack s.n ≤ s.pred f a}

/-- A route, certifying bounds on integrated peak gap. -/
inductive Route (β : Axis g → ℝ) : s.Panel → Prop where
  | finish {p} (good : s.Sound p) (done : p.todo = ∅)
      (pred : ∀ a ∈ s.pool p.deck, 1 - slack s.n ≤ s.pred p.test a) :
      Route β p
  | step {p r} {i : Axis g} {M y}
      (good : s.Sound p) (edge : s.Edge p r i (β i) M y)
      (next : Route β r) :
      Route β p

/-- Integrated normalized peak gap. -/
def watch (p : s.Panel) (z u : ℝ) : ℝ :=
  (∫ t in u..u+1, gap (s.peak p.deck z) (s.hcut p.test t)) / s.weight p.todo

end Play
end OAI.NumberTheory.BSD.RADCOM.Find
