module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Screen
public import OAI.NumberTheory.Langlands.BlochKato.BlowUp
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.UnitInterval

/-!
# Thermal edits and meter layouts (SR)

At one anchor, over a fixed screen. At each kit (marker configuration),
we may add:

* heat on a fraction of the horizontal vacancy;
* one leg slot, and in addition a finite family of leg slots each
  using a single private marker as meter.

Editors need not use all these features at once. Room is also left for
auxiliary meters.

We give the explicit rack of meters and lottery with N copies of each
stake. This is in preparation for the wordwise `Plan`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Analysis.Langlands

open Cal Lab EN

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {n m top : ℕ} {B : Movie K n m} {S : Roll K}

/-- One marker, for metering, with starting log radius. -/
structure Meter (top : ℕ) where
  b : Bool
  j : Shade top
  l : Fin 20
  r : ℝ

abbrev Meter.kit (n : ℕ) (M : Meter top) :=
  SR.kit n M.b M.j M.l

variable (T : Screen B S)

/-- Tones indexed by finite label, across the screen. -/
abbrev Brush (Y : T.I → ALab finiteKit) :=
  ∀ i, B.C.A (T.k i) → Tone (Y i).lab

/-- Uniform speed bound. -/
structure Brush.Limited {T : Screen B S} {Y} (t : Brush T Y) (σ : ℝ) : Prop where
  good (i g) : (t i g).Good
  speed (i g) : dist ((t i g).state (T.E i).X) 0 ≤ σ


variable {T} (a : T.R)

/-- Register with one more meter. -/
abbrev Screen.plus (T : Screen B S) (i : T.I) (a : T.R) :=
  (T.reg i a).prod (block B (T.k i))

/-- Edit queried at any venue and orientation. `fill` is the fraction of
horizontal vacancy to use. -/
structure Edit (T : Screen B S) (a : T.R) where
  fill : unitInterval
  axis : Brush T (T.reg · a)
  age : Age B.C.base.G
  rel : Brush T (T.reg · a)
  Id : Type
  [inst : Fintype Id]
  [dec : DecidableEq Id]
  meter : Id → Meter T.top
  ages : Id → Age B.C.base.G
  priv : Id → Brush T (T.plus · a)
  speed : Id → ℝ

attribute [instance] Edit.inst Edit.dec

namespace Edit

variable {a} (q : Edit T a)

/-- Edit without privates. -/
@[instance_reducible] def single (u : unitInterval)
    (t : Brush T (T.reg · a)) (f : Age B.C.base.G) (s : Brush T (T.reg · a)) : Edit T a where
  fill := u
  axis := t
  age := f
  rel := s
  Id := Empty
  meter := Empty.elim
  ages := Empty.elim
  priv := Empty.elim
  speed := Empty.elim

instance : Zero (Edit T a) := ⟨single 0 0 0 0⟩

def slotAge : Option q.Id → Age B.C.base.G
| none => q.age
| some i => q.ages i

structure Valid : Prop where
  axis : ∃ σ, q.axis.Limited σ
  rel : ∃ σ, q.rel.Limited σ
  priv (i) : (q.priv i).Limited (q.speed i)
  gentle j i g : 0 ≤ q.priv j i g
  nonneg j : 0 ≤ q.slotAge j
  short j : Surface.Short (q.slotAge j)
  disjoint : Pairwise (fun i j ↦ q.slotAge i ⊓ q.slotAge j = 0)

/-- Quadratic load of leg-private meters. -/
def tax (u v : ℝ) : ℝ :=
  ∑ i, q.speed i ^ 2 * (u * Age.H (q.ages i) + v * Age.V (q.ages i)) ^ 2

end Edit

/-- Option to append auxiliary passive meters. -/
structure Padding (top : ℕ) where
  Id : Type
  [inst : Fintype Id]
  [dec : DecidableEq Id]
  meter : Id → Meter top

attribute [instance] Padding.inst Padding.dec

abbrev Padding.none (top : ℕ) : Padding top where
  Id := Empty
  meter := Empty.elim

namespace Stakes

variable (s : Stakes) (N : ℕ+)

/-- Stake meters by side. -/
abbrev Meter := Fin (s.K + 1) × Fin (N : ℕ)

/-- Lottery choices, with two labels for vacancy (filled vs. not). -/
abbrev Ticket := s.Meter N ⊕ Bool

def w (u : unitInterval) : s.Ticket N → ℝ
| .inl (j, _) => s.π j / N
| .inr false => s.vac * (1-u)
| .inr true => s.vac * u


@[instance_reducible] def lotto (u : unitInterval) : Lottery where
  ι := s.Ticket N
  w := s.w N u
  nonneg := by
    have h : 0 ≤ s.vac := by linarith [s.vac_ge]
    rintro (⟨j,_⟩|(_|_))
    · exact div_nonneg (s.π_pos _).le (by positivity)
    · exact mul_nonneg h (sub_nonneg.mpr u.prop.2)
    · exact mul_nonneg h u.prop.1
  mass := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have cancel (j) : (N:ℝ) * (s.π j / N) = s.π j := mul_div_cancel₀ _ (by positivity)
    rw [Fintype.sum_bool]
    simp only [cancel, vac, Fin.sum_univ_eq_sum_range]
    ring

def tax (u v : ℝ) : ℝ :=
  (u^2+v^2)/N * ∑ j : Fin (s.K+1), stakeW s.C j ^ 2

end Stakes


/-- Render parameters for an experiment in one kit. -/
structure Render {T : Screen B S} (a : T.R) where
  A : Venue T
  o : Bool
  q : Edit T a
  N : ℕ+
  extra : Padding T.top

namespace Render

variable {a} (r : Render a)

abbrev Stake := r.A.s.Meter r.N

/-- Meter indices: stake (oriented), leg private, or auxiliary. -/
abbrev Tag := (Bool × r.Stake) ⊕ (r.q.Id ⊕ r.extra.Id)

abbrev stake (b : Bool) (j : r.Stake) : r.Tag := .inl (b, j)

abbrev priv (i : r.q.Id) : r.Tag := .inr (.inl i)

abbrev aux (i : r.extra.Id) : r.Tag := .inr (.inr i)

def meter : r.Tag → Meter T.top
| .inl (b, j) => ⟨r.o ^^ b, .central _, 1, 5 * j.1.val⟩
| .inr (.inl i) => r.q.meter i
| .inr (.inr i) => r.extra.meter i

/-- Lottery for side b. -/
@[instance_reducible] def L (b : Bool) :=
  r.A.s.lotto r.N (if b then 0 else r.q.fill)

def tax (u v : ℝ) : ℝ :=
  r.q.tax u v + r.A.s.tax r.N u v

end Render

/-- Meter kit. -/
abbrev meterKit (n : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : ι → Meter top) : Kit n top where
  ι := ι × Entries n
  stack := (Stack.sigma fun i => ((M i).kit n).stack).reindex (Equiv.sigmaEquivProd ..)


/-- Hidden reading notation, columnwise. -/
def blockRead {k} (M : Reel.Read B.D n m k) (y : hidden B k) : block B k :=
  (blowUp n M).mulVec y

namespace Venue

/-- Absolute side (false horizontal). -/
def read (A : Venue T) (b : Bool) (i : T.I)
    (g : B.C.A (T.k i)) : Reel.Read B.D n m (T.k i) :=
  if b then (A.pair i).ver g else (A.pair i).hor g

/-- Stake brush with private block, for any j. -/
def stake (A : Venue T) (b : Bool) (a : T.R) : Brush T (T.plus · a) :=
  fun i g => Tone.single (fun x => x.2 + blockRead (B := B) (A.read b i g) x.1.1) A.s.d

end Venue

namespace Render

open Probability.Langlands

variable {a} (r : Render a)

abbrev kit : T.R := meterKit n r.meter

abbrev array (i : T.I) : ALab finiteKit := markers B (T.k i) r.kit

/-- Full register = old register times array of meters. -/
abbrev full (i : T.I) : ALab finiteKit :=
  (T.reg i a).prod (r.array i)

/-- Covariance in meters with extra heating. -/
def cov (t : r.Tag → ℝ) : Cov.Point (r.Tag × Entries n) :=
  Cov.diag fun i => (r.meter i.1).r - t i.1

def ins (i : T.I) (y : T.W i a) (t : r.Tag → ℝ) :
    State (T.E i).X (r.full i).lab :=
  y ⊗ₑ T.chart i r.kit (r.cov t)

end Render

end OAI.NumberTheory.Langlands.BlochKato.SR
