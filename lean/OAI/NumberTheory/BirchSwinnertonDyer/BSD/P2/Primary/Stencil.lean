module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Show
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.World


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Subobject Filter
open scoped Classical

namespace BSD.P2.Primary

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count SharedCat

variable {σ : Scale} {F : Level}

open Real Finset
open scoped Topology

/-! ## A basis of rows on one axis -/

structure Reel where
  a : ℝ
  Label : Type
  [many : Nontrivial Label]
  A : ℕ → Type
  [fin (n) : Fintype (A n)]
  order (n) : A n ≃ Fin (Fintype.card (A n))
  J (x : Label) (n) : Matrix (A n) (A n) Qbar

namespace Reel

attribute [instance] many fin

variable (r : Reel)

def card (n) := Fintype.card (r.A n)
def num {n} (u : r.A n) := (r.order _ u).val

abbrev EndMat := ∀ n, Matrix (r.A n) (r.A n) Qbar

variable (σ F)

def Pick (y : ℝ) {n} (u : r.A n) :=
  1 ≤ y ∨ r.num u < ⌊(σ.k n : ℝ) * (r.a * y)⌋₊


def head (x : r.Label) (y : ℝ) : r.EndMat :=
  fun n ↦ .of fun u v ↦ if r.Pick σ y u then r.J x n u v else 0

def Costs (x : r.Label) (y s : ℝ) := Allowed σ F s (r.head σ x y)

structure Good : Prop where
  pos : 0 < r.a
  card : Tendsto (fun n ↦ (r.card n : ℝ) / σ.k n) σ.f (𝓝 r.a)
  allow (x : r.Label) : ∃ s : ℝ, 0 ≤ s ∧ Allowed σ F s (r.J x)
  unit (x : r.Label) : ∀ᶠ n in σ.f, (r.J x n).det ≠ 0
  free {ι : Type} [Fintype ι] (p : ι → r.Label) (y : ι → ℝ) (hp : Function.Injective p)
      (hy : 0 ≤ y) (hs : ∑ i, y i < 1) :
    ∀ᶠ n in σ.f, ∀ z : ι → r.A n → Qbar, ∃ c : r.A n → Qbar,
      ∀ i u, r.Pick σ (y i) u → (r.J (p i) n).mulVec c u = z i u


def Unimodular (p : Nat.Primes) :=
  ∀ x, ∀ᶠ n in σ.f, ∀ w : AbsPlace, w.base = .finite (ratPlace p) →
    w.abs (r.J x n).det = 1

/-- Off-diagonal divisibility estimate at a component. -/
def Contact {E : Level} (v : FPlace E) (j : ℕ) (x x' : r.Label) :=
  ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in σ.f, ∀ w : AbsPlace, w.res E = .finite v → ∀ u z,
      w.abs ((r.J x n * (r.J x' n)⁻¹) u z) ≤
        σ.rad n ε * exp (- (j : ℝ) * logPeriod v.p * ((r.num z : ℝ) - r.num u))

end Reel


/-! ## Height accounting -/

/-- A finite set used for resolving a painting. -/
abbrev Sticker := Finset Qbar

namespace Sticker

variable (s : Sticker)

def Valid (F : Level) : Prop :=
  (∀ x ∈ s, x ∈ F.toIntermediateField) ∧
  ∃ E : Level, E.toIntermediateField ≤ IntermediateField.adjoin ℚ s

def degree := Module.finrank ℚ (IntermediateField.adjoin ℚ (s : Set Qbar))

def price (k : ℕ) : ℝ := (2 + s.degree + (s.card : ℝ)) ^ k * (1 + ∑ x ∈ s, hgt x)

end Sticker


/-! ## Tensor presentation -/

structure Loom (ι : Type) (c : Coords σ) where
  reel : ι → Reel
  e (n : ℕ) : c n ≃ ∀ i, (reel i).A n

namespace Loom

variable {ι : Type} {c : Coords σ} (l : Loom ι c)

abbrev Mats := ∀ i, (l.reel i).EndMat

def tensor [Fintype ι] (J : l.Mats) : Mat c c :=
  fun n ↦ .of fun u v ↦ ∏ i, J i n (l.e n u i) (l.e n v i)

def solo [Fintype ι] (i : ι) (M : (l.reel i).EndMat) : Mat c c :=
  l.tensor (Function.update 1 i M)

abbrev ink (F : Level) : Ink ι where
  Color := F.G
  Label i := (l.reel i).Label

abbrev Pattern (F : Level) := Blob (l.ink F)

def Good (F : Level) := ∀ i, (l.reel i).Good σ F

def Match (a b : l.Pattern F) (g g' : F.G) :=
  (g ∈ a.tint ↔ g' ∈ b.tint) ∧
  (g ∈ a.tint → a.labels g = b.labels g')

def Settles (s : Sticker) (a : l.Pattern F) :=
  ∀ z z' : GQ, (∀ x ∈ s, z x = z' x) → l.Match a a (F.res z) (F.res z')

def Resolved {E : Level} (h : E ≤ F) (a : l.Pattern F) :=
  ∀ g g' : F.G, Level.restr h g = Level.restr h g' → l.Match a a g g'


/-- Maximum depth paid for (relative), for positive levels. -/
def reach (k : ℝ) : ℝ := 1 / max 1 k

def Costs (a : l.Pattern F) (s : ι → ℝ) :=
  0 ≤ s ∧ ∀ g ∈ a.tint, ∀ i,
    (l.reel i).Costs σ F (a.paint i g) (reach (a.k i)) (s i)

def bill [Fintype ι] (a : l.Pattern F) (W price : ℝ) (s : ι → ℝ) :=
  exp a.B.y * ((W + ∑ i, s i) + price * a.B.h / a.B.len)


/-! ## Local comparison -/

variable {E : Level}

inductive Jump (h : E ≤ F) (v : FPlace E) (a b : l.Pattern F) : ℝ → Prop
| translate
    (box : b.B = a.B.trans (logPeriod v.p))
    (agree : ∀ g g', Level.restr h g' = Level.restr h g * v.frobOver ℚ → l.Match a b g g') :
    Jump h v a b (exp a.B.x * a.B.h * logPeriod v.p)
| change
    (i : ι) (j : ℕ) (hj : 0 < j) (hk : 0 < a.k i)
    (hh : a.k i * a.B.h ≤ (l.reel i).a)
    (box : b.B = a.B)
    (tint : b.tint = a.tint)
    (agree : ∀ i', i' ≠ i → a.paint i' = b.paint i')
    (contact : ∀ g ∈ a.tint,
      (l.reel i).Contact σ (Level.restr h g • v) j (a.paint i g) (b.paint i g)) :
    Jump h v a b (exp a.B.x * ((l.reel i).a / a.k i) * (j * logPeriod v.p))


/-! ## Conclusion -/

variable [Fintype ι]

/-- Local reduced kernel lengths with comparison and global sum bound.
Normalized by tape width like the comparison distance. One common
reserve for every use of the original box `B`. -/
structure Reserve {X : Type*} [CompleteLattice X]
    (e : Effects X (FPlace F)) (g : Layout (l.ink F) X)
    (B : FreqBox) (W : ℝ) (r : Option Level → ℝ) where
  κ (v : FPlace F) (d : ℝ) : ℝ
  nn (v : FPlace F) {d} (hd : 0 ≤ d) : 0 ≤ κ v d
  total (T : Finset (FPlace F)) (d : FPlace F → ℝ) (hd : 0 ≤ d) :
    ∑ v ∈ T, F.mass (.finite v) * κ v (d v) ≤ B.bound .all r W / W
  similar {E : Level} (h : E ≤ F) (v : FPlace F) (v' : FPlace E)
      (hv : Level.below h (.finite v) = .finite v')
      (hu : E.Unram v.p)
      (hm : ∀ i, (l.reel i).Unimodular σ v.p)
      {a b : l.Pattern F} (ha : a.OK W) (hb : b.OK W) (hk : b.k = a.k)
      (hra : l.Resolved h a) (hrb : l.Resolved h b)
      {α} (hj : l.Jump h v' a b α)
      (hbox : a.B = B)
      {η} (hp : 0 ≤ η) (hη : 4 * κ v α ≤ α * η ^ 2) :
    e.similar (g.simplex a) (g.simplex b) v α η

structure Thread (r : Option Level → ℝ) (k : ℕ) (w : World σ F) (W : ℝ)
    (e : Effects (Subobject (w.tape c W))ᵒᵈ (FPlace F))
    (g : Layout (l.ink F) (Subobject (w.tape c W))ᵒᵈ) : Prop where
  good : g.Good W
  col (x : F.G) {B : FreqBox} (hB : B.μ ≤ W) :
    (g.col x B).ofDual = w.box c W B x
  single (x : F.G) {B : FreqBox} (hB : B.μ ≤ W)
      (p : (l.ink F).Labels) (i : ι) {y : ι → ℝ} (hy : Cube y) (hy' : ∀ i', i' ≠ i → y i' = 1)
      {V} (hV : W ≤ V) (hs : (l.reel i).Costs σ F (p i) (y i) (V - W)) :
    (g.rect x B p y).ofDual = (w.box c V B x).pull
      (w.through W V (l.solo i ((l.reel i).head σ (p i) (y i))))
  cheap {a : l.Pattern F} (ha : a.OK W)
      {t : Sticker} (ht : t.Valid F) (hd : l.Settles t a)
      {s} (hs : l.Costs a s) :
    e.cheap (g.simplex a) (l.bill a W (t.price k) s)

  kernel {B : FreqBox} (h : B.μ ≤ W) : Nonempty (l.Reserve e g B W r)

end Loom

end BSD.P2.Primary

end OAI.NumberTheory.BirchSwinnertonDyer
