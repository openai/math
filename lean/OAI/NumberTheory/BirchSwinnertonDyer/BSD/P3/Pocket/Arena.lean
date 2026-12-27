module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Shape
public import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Partial

/-!
# Slot interface

API between arithmetic on stars and the complex proof. Read slots at any
shape (full depth) and on a pool of short shapes at any sufficiently large
finite depth. Numerical losses bundled into a single fee.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Pocket
open SharedCat FM Stars Filter

structure Fielding where
  V : Finset ℝ
  b : ℝ
  L : ℝ
  fee : ℝ
  pool : Set Window

namespace Fielding
variable (y : Fielding)

structure Live (T : Shape) : Prop where
  sub : T.face ⊆ y.V
  root : T.root ∈ T.face

def Fits (T : Shape) (u : ℝ → Window) : Prop := ∀ i ∈ T.leaves, u i ∈ y.pool

structure Ok (T : Shape) (d : WithTop ℝ) : Prop extends y.Live T where
  fee : (y.fee : WithTop ℝ) ≤ d
  short : d ≠ ⊤ → T.Short y.L
  fits : d ≠ ⊤ → y.Fits T T.w

structure Layer (T : Shape) (o : ℝ → Window) (d : WithTop ℝ) : Prop extends y.Ok T d where
  over : T.Over o
  fitsO : d ≠ ⊤ → y.Fits T o

/-- Transfer budget if source depth finite. -/
structure Guards (T : Shape) (d : ℝ) (U : Shape) (e : ℝ) : Prop where
  same : T.root = U.root → e ≤ d
  diff : T.root ≠ U.root → ∀ t, U.Pos t →
    Real.exp (t U.root - t T.root) * e + y.fee ≤ d

def Pays (T : Shape) (d : WithTop ℝ) (U : Shape) (e : WithTop ℝ) : Prop :=
  d = ⊤ ∨ ∃ p q : ℝ, d = ↑p ∧ e = ↑q ∧ y.Guards T p U q

/-! The legal-shape hypotheses. -/

variable {y} {T U : Shape} {u o : ℝ → Window} {d e : WithTop ℝ}
  {s : Finset ℝ} {i : ℝ} {w : Window}

namespace Live

variable (u) in
theorem atW (h : y.Live T) : y.Live (T.atW u) := ⟨h.sub,h.root⟩
variable (i w) in
theorem set (h : y.Live T) : y.Live (T.set i w) := ⟨h.sub,h.root⟩
theorem on (h : y.Live T) (g : s ⊆ T.face) (r : T.root ∈ s) : y.Live (T.on s) :=
  ⟨g.trans h.sub,r⟩

theorem ok (h : y.Live T) : y.Ok T ⊤ :=
  ⟨h, le_top, fun n => (n rfl).elim, fun n => (n rfl).elim⟩
theorem layer (h : y.Live T) (ho : T.Over o) : y.Layer T o ⊤ :=
  ⟨h.ok, ho, fun n => (n rfl).elim⟩

end Live

theorem Fits.on (h : y.Fits T o) (g : s ⊆ T.face) : y.Fits (T.on s) o :=
  fun j hj => h j (Shape.leaves_on g hj)

namespace Ok

theorem grow (h : y.Ok T d) (g : d ≤ e) : y.Ok T e :=
  ⟨h.toLive, h.fee.trans g,
    fun n => h.short (g.trans_lt (lt_top_iff_ne_top.mpr n)).ne,
    fun n => h.fits (g.trans_lt (lt_top_iff_ne_top.mpr n)).ne⟩

theorem shrink (h : y.Ok T d) (hu : T.Over u) (f : d ≠ ⊤ → y.Fits T u) :
    y.Ok (T.atW u) d :=
  ⟨h.toLive.atW u, h.fee, fun n => (h.short n).shrink hu, f⟩

theorem set (h : y.Ok T d) (g : w ≤ T.w i) (f : d ≠ ⊤ → w ∈ y.pool) :
    y.Ok (T.set i w) d := by
  refine h.shrink (Shape.over_set g) ?_
  intro n j hj
  obtain rfl | ne := eq_or_ne j i
  · simpa using f n
  simpa [ne] using h.fits n j hj

theorem on (h : y.Ok T d) (g : s ⊆ T.face) (r : T.root ∈ s) : y.Ok (T.on s) d :=
  ⟨h.toLive.on g r, h.fee, fun n => (h.short n).on g, fun n => (h.fits n).on g⟩

theorem top (h : y.Ok T d) : y.Ok T ⊤ := h.grow le_top

end Ok

namespace Layer

theorem grow (h : y.Layer T o d) (g : d ≤ e) : y.Layer T o e :=
  ⟨h.toOk.grow g, h.over, fun n => h.fitsO (g.trans_lt (lt_top_iff_ne_top.mpr n)).ne⟩

theorem top (h : y.Layer T o d) : y.Layer T o ⊤ := h.grow le_top

theorem on (h : y.Layer T o d) (g : s ⊆ T.face) (r : T.root ∈ s) :
    y.Layer (T.on s) o d :=
  ⟨h.toOk.on g r, h.over.on g, fun n => (h.fitsO n).on g⟩

theorem drop (h : y.Layer T o d) (hi : i ∈ T.leaves) : y.Ok (T.set i (o i)) d :=
  h.toOk.set (h.over i hi) (fun n => h.fitsO n i hi)

end Layer

namespace Pays

theorem full : y.Pays T ⊤ U e := .inl rfl

theorem finite {p q : ℝ} (g : y.Guards T p U q) : y.Pays T p U q :=
  .inr ⟨_,_,rfl,rfl,g⟩

theorem same (h : T.root = U.root) (le : e ≤ d) : y.Pays T d U e := by
  cases d
  · exact full
  cases e
  · simp at le
  exact finite ⟨fun _ => WithTop.coe_le_coe.mp le, fun n => (n h).elim⟩

end Pays

end Fielding

structure Vox (C : Type*) [Category* C] [Abelian C] where
  volume : ℝ
  F : Finset ℝ ⥤ C
  Q : Shape → WithTop ℝ → C
  π (T : Shape) (d : WithTop ℝ) : F.obj T.face ⟶ Q T d

namespace Vox

variable {C : Type*} [Category* C] [Abelian C] (A : Vox C)
  {s t : Finset ℝ}

/-- Ambient module of FM elements. -/
abbrev E (s : Finset ℝ) := El (A.F.obj s)

def via (h : s ⊆ t) : A.E s →ₗ[R C] A.E t :=
  ap (A.F.map (homOfLE h))

def read (T : Shape) (d : WithTop ℝ) : A.E T.face →ₗ[R C] El (A.Q T d) :=
  ap (A.π T d)

/-- Choose the restriction by how it acts on ambient, whenever it makes sense.
We use `ε`-style choice so we don't have to drag hypotheses around. -/
def res (T : Shape) (d : WithTop ℝ) (U : Shape) (e : WithTop ℝ) :
    A.Q T d ⟶ A.Q U e :=
  @Classical.epsilon _ ⟨0⟩ fun f => ∀ (h : T.face ⊆ U.face) x,
    ap f (A.read T d x) = A.read U e (A.via h x)

/-- Ambient vanishing upon each single-leaf offset drop. -/
def Clear (T : Shape) (o : ℝ → Window) (d : WithTop ℝ) (x : A.E T.face) : Prop :=
  ∀ i ∈ T.leaves, A.read (T.set i (o i)) d x = 0

def inc (T : Shape) (o : ℝ → Window) (d : WithTop ℝ) : Subobject (A.Q T d) :=
  T.leaves.inf fun i => kernelSubobject (A.res T d (T.set i (o i)) d)

abbrev K (T : Shape) (o : ℝ → Window) (d : WithTop ℝ) : C :=
  A.inc T o d

def rk (o : ℝ → Window) (T : Shape) (d : WithTop ℝ) (U : Shape) (e : WithTop ℝ) :
    A.K T o d ⟶ A.K U o e :=
  @Classical.epsilon _ ⟨0⟩ fun f =>
    f ≫ (A.inc U o e).arrow = (A.inc T o d).arrow ≫ A.res T d U e

def raise (T : Shape) (o : ℝ → Window) (d : WithTop ℝ) (s t : Finset ℝ) :=
  A.rk o (T.on s) d (T.on t) d

variable (y : Fielding)

/-- Full-depth paste and detection. -/
structure Full : Prop where
  epi {T} (h : y.Live T) : Function.Surjective (A.read T ⊤)
  detect {s : Finset ℝ} (hs : s ⊆ y.V) {r} (hr : r ∈ s) (x : A.E s) :
    (∀ a, A.read ⟨s,r,a⟩ ⊤ x = 0) → x = 0
  dead {T} (h : y.Live T) (e : ∀ t, ¬ T.Pos t) (x : A.E T.face) : A.read T ⊤ x = 0
  path {T U} (h : y.Live T) (k : y.Live U)
    (p : T.Path U) (x : A.E T.face) :
    A.read T ⊤ x = 0 → A.read U ⊤ (A.via p.sub x) = 0
  split {T i} (h : y.Live T) (hi : i ∈ T.leaves)
    (m a b : Window) (sep : Disjoint (tsupport a) (tsupport b)) (eq : T.w i = m + a + b)
    (x : A.E T.face) :
    A.read (T.set i (m + a)) ⊤ x = 0 →
    A.read (T.set i (m + b)) ⊤ x = 0 → A.read T ⊤ x = 0

  glue {T i} (h : y.Live T) (hi : i ∈ T.leaves)
    (m a b : Window) (sep : Disjoint (tsupport a) (tsupport b)) (x y : A.E T.face)
    (eq : A.read (T.set i m) ⊤ x = A.read (T.set i m) ⊤ y) :
    ∃ z : A.E T.face, A.read (T.set i (m + a)) ⊤ z = A.read (T.set i (m + a)) ⊤ x ∧
      A.read (T.set i (m + b)) ⊤ z = A.read (T.set i (m + b)) ⊤ y

def Square (T : Shape) (o : ℝ → Window) (d : WithTop ℝ) (p s t u : Finset ℝ) : Prop :=
  IsPullback (A.raise T o d p s) (A.raise T o d p t)
    (A.raise T o d s u) (A.raise T o d t u) ∧
  IsPushout (A.raise T o d p s) (A.raise T o d p t)
    (A.raise T o d s u) (A.raise T o d t u)

structure Basic : Prop where
  b_pos : 0 < y.b
  L_pos : 0 < y.L
  one_fee : 1 ≤ y.fee
  volume_pos : 0 < A.volume
  zero_pool : 0 ∈ y.pool
  epi {T} {d : ℝ} (h : y.Ok T d) : Function.Surjective (A.read T d)
  coarsen {T} {d : ℝ} (h : y.Ok T d) (x : A.E T.face) :
    A.read T ⊤ x = 0 → A.read T d x = 0
  path {T U} {d e : ℝ} (h : y.Ok T d) (k : y.Ok U e)
    (p : T.Path U) (c : y.Guards T d U e) (x : A.E T.face) :
    A.read T d x = 0 → A.read U e (A.via p.sub x) = 0

  split {T i} {d : ℝ} (h : y.Ok T d) (hi : i ∈ T.leaves)
    (m a b : Window) (sep : Disjoint (tsupport a) (tsupport b)) (eq : T.w i = m + a + b)
    (p : m + a ∈ y.pool) (q : m + b ∈ y.pool) (base : m ∈ y.pool)
    (x : A.E T.face) :
    A.read (T.set i (m + a)) ↑(d + y.fee) x = 0 →
    A.read (T.set i (m + b)) ↑(d + y.fee) x = 0 → A.read T d x = 0
  separate {T} {d : ℝ} (h : y.Ok T d) (x : A.E T.face) :
    (∀ e : ℝ, d ≤ e → A.read T e x = 0) → A.read T ⊤ x = 0

end Vox

structure Pitch (C : Type*) [Category* C] [Abelian C] (y : Fielding)
    extends Vox C where
  full : toVox.Full y
  basic : toVox.Basic y

structure Arena (C : Type*) [Category* C] [Abelian C] [PartialLength C] (y : Fielding)
    extends Pitch C y where
  lift {T o} {d : ℝ} (h : y.Layer T o d) (x : toVox.E T.face) (hx : toVox.Clear T o d x) :
    ∃ z : toVox.E T.face, toVox.read T d z = toVox.read T d x ∧ toVox.Clear T o ⊤ z
  cost {T o} {d : ℝ} (h : y.Layer T o d) :
    FinLen (toVox.K T o d) ∧
    flen (toVox.K T o d) ≤ toVox.volume * (d * y.fee) *
      ∏ i ∈ T.leaves, (((T.w i).mass - (o i).mass) / y.b)
  fill {T u o} (h : y.Live T) (st : T.Short y.L) (ut : T.Over u) (ou : (T.atW u).Over o)
    (x : toVox.E T.face) (hx : toVox.Clear (T.atW u) o ⊤ x) :
    ∃ z : toVox.E T.face,
      toVox.read (T.atW u) ⊤ z = toVox.read (T.atW u) ⊤ x ∧ toVox.Clear T o ⊤ z
  share {T o U}
    (h : y.Live T) (k : y.Live U) (st : T.Short y.L) (su : U.Short y.L)
    (e : T.Over o) (p : T.Path U) (share : T.Share o U) (x : toVox.E T.face)
    (hx : toVox.Clear T o ⊤ x) :
    toVox.read U ⊤ (toVox.via p.sub x) = 0
  pair {T o d} (h : y.Layer T o d) (st : T.Short y.L)
    {i j : ℝ} (hi : i ∈ T.leaves) (hj : j ∈ T.leaves) (hne : i ≠ j)
    (oi : o i = 0) (oj : o j = 0)
    (ci : (T.w i).mass = y.b) (cj : (T.w j).mass = y.b) :
    toVox.Square T o d ((T.face.erase i).erase j) (T.face.erase i) (T.face.erase j) T.face

end BSD.P3.Pocket

end OAI.NumberTheory.BirchSwinnertonDyer
