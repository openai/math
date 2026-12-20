module
public import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Assay
public import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Ribbon
public import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Strike
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.Chart
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.Ultra
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Test
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Word
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkCols
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.FreeDefs

/-!
# Moment comparison corridor

Category-level theorem feeding a chamber trial:

* `Corridor`: stages and relaxation controls for one word, one probe plane.
* `Passage`: matched incidence (ribbon) for one trial.
* `CorridorTheorem`: then the trial works, i.e., zero mean, integrability and
cost comparison.

The word can be treated as a single object. We just need the raw regular
filtration and controls along it; neither tensors nor labels of the grades
are needed by this theorem.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11.Moment
open Sheet Energy
open scoped Topology

variable {B : Blocks} {v : Dims B} {C D : Sheet}

/-- One stage, with a finite grading of W giving W'. -/
structure Stage (C : Sheet) (v : Dims B) where
  W : C.Ob
  W' : C.Ob
  raw : Chart W.columnShell (Form v)
  gr : Chart W'.columnShell (Form v)
  e : Euler v
  γ : Type
  [finite : Finite γ]
  [order : LinearOrder γ]
  fil : C.Fil γ

attribute [instance] Stage.finite Stage.order

variable [C.Length]

structure Stage.Valid [C.Complete] (s : Stage C v) : Prop where
  rank : s.W.rk = 1
  nonempty : Nonempty s.γ
  chain : s.fil.Chain
  grade : Chart.GradeLink s.fil s.raw 0 s.gr
  total (A) : s.raw.d A = 0
  law (X : Form v) (h : 0 ≤ X) : (s.raw.test X).Law
  raw_ei (A : s.W.Col) : (s.raw.lat A).EI ((Nat.card A.I : ℝ) • s.e)
  strike (A) (X : Form v) (h : 0 ≤ X) : Strike ((s.raw.lat A).test X)

variable [UPTheory] {u : Ultrafilter ℕ} {F : (UP u (fun _ => C)).Map D}

/-- The setup common to all trials on a fixed plane. -/
structure Corridor (F : (UP u (fun _ => C)).Map D) (v : Dims B) where
  s : ℕ → Stage C v
  l : F.UPLink
  W : D.Ob
  d : Chart W.columnShell (Form v)
  e : Euler v

variable [C.Complete] [D.Length] [D.Complete] [F.PP]

structure Corridor.Valid (r : Corridor F v) : Prop where
  stage (i) : (r.s i).Valid
  src : ∀ᶠ i in u, r.l.src i = (r.s i).W'
  tgt : r.l.tgt = r.W
  e_lim : Filter.Tendsto (fun i => (r.s i).e) u (𝓝 r.e)
  tight (A : ∀ i, (r.s i).W.Col) (n : ℕ) (hA : ∀ i, Nat.card (A i).I = n)
      (X : Form v) (hX : 0 ≤ X) :
    Deg.ENet u (fun i => ((r.s i).raw.lat (A i)).test X) ∧
      Deg.ETight u (fun i => ((r.s i).raw.lat (A i)).test X)
  net (A : ∀ i, (r.s i).W'.Col) (n : ℕ) (hA : ∀ i, Nat.card (A i).I = n) :
    Deg.EINet u (fun i => (r.s i).gr.lat (A i)) (fun i => (n : ℝ) • (r.s i).e) ((n : ℝ) • r.e)
  law (X : Form v) (h : 0 ≤ X) : (r.d.test X).Law
  -- Usually d is the restriction from a larger test space.
  echo {m} {a : ∀ i, (r.s i).W'.Col} {A : r.W.Col} (h : r.l.Col m a A)
      {g : Deg D.Cut (Form v)}
      (relax : Deg.VRelax u m.Cut (fun i => (r.s i).gr.D (a i)) g)
      (X : Form v) (hX : 0 ≤ X) :
    Echo ((r.d.D A).test X) (g.test X)

structure Passage (r : Corridor F v) where
  /-- Ambient index types. -/
  Ip : Bool → Type
  In : Bool → Type
  [fp (p) : Finite (Ip p)]
  [fn (n) : Finite (In n)]
  stage : ∀ i, Ribbon C (r.s i).W.Col
  lim : Ribbon D r.W.columnShell.Free

attribute [instance] Passage.fp Passage.fn

variable {r : Corridor F v} {α : Type} [MeasurableSpace α]

/-- Decoration of a ribbon in the limit chart. -/
structure Ribbon.Decoration {S : Shell D} (R : Ribbon D S.F)
    (d : Chart S (Form v)) (T : Trial v α) : Prop where
  exact (X : Form v) (hX : 0 ≤ X) : R.Exact (d.test X)
  rank : (S.η R.Y).rk = T.rank
  large : T.Large (S.η R.Y) (d.D R.Y)
  pos : ∃ x : Bool → Form v, (∑ p, x p) = T.b ∧ ∀ p, 0 ≤ x p ∧
    (d.test (x p)).deg (R.P p) (R.a p).im = 0
  neg : ∃ x : Bool → Form v, (∑ n, x n) = T.a ∧ ∀ n, 0 ≤ x n ∧
    (d.test (x n)).deg (R.N n) (R.b n).ker = 0

structure Passage.Valid (p : Passage r) (T : Trial v α) : Prop where
  stageP (i j) : (p.stage i).P j = (r.s i).W.colsCol (p.Ip j)
  stageN (i j) : (p.stage i).N j = (r.s i).W.colsCol (p.In j)
  stage (i) (X : Form v) (h : 0 ≤ X) : (p.stage i).Exact ((r.s i).raw.test X)
  count (i) : Nat.card (p.stage i).Y.I = T.rank
  limP (j) : p.lim.P j = r.W.columnShell.embed (r.W.colsCol (p.Ip j))
  limN (j) : p.lim.N j = r.W.columnShell.embed (r.W.colsCol (p.In j))
  lim : p.lim.Decoration r.d.free T
  linkP (j) : (r.l.cols (p.Ip j)).Cut
    (fun i => ((r.s i).fil.cols (p.Ip j)).cut ((p.stage i).a j).im) (p.lim.a j).im
  linkN (j) : (r.l.cols (p.In j)).Cut
    (fun i => ((r.s i).fil.cols (p.In j)).cut ((p.stage i).b j).ker) (p.lim.b j).ker
  linkC (j k) : ∃ c : ℕ → C.Arr,
    (∀ i, ((r.s i).fil.cols (p.Ip j)).Over ((r.s i).fil.cols (p.In k))
      ((p.stage i).c j k) (c i)) ∧
    (r.l.cols (p.Ip j)).Arr (r.l.cols (p.In k)) c (p.lim.c j k)

class CorridorTheorem : Prop where
  outcome [UPTheory] {B : Blocks} {v : Dims B} {u : Ultrafilter ℕ} [FreeUl u]
      {C D : Sheet} [C.Ab] [C.Length] [C.Complete] [D.Ab] [D.Length] [D.Complete]
      {F : (UP u (fun _ => C)).Map D}
      [F.Total] [F.PP] [F.IsEquiv] [F.LengthPreserving]
      {α : Type} [MeasurableSpace α] [Nonempty α] {T : Trial v α} (ht : T.Valid)
      {r : Corridor F v} (hr : r.Valid) {p : Passage r} (hp : p.Valid T) :
      T.Outcome (T.rank • r.e)

end OAI.NumberTheory.BSD.RADCOM.C11.Moment
