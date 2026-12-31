module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.LogPrice
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.Patch
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.Projection
public import OAI.NumberTheory.Langlands.Charts.SeamDefs

/-!
# Films: finite chart rules and seams

We give the construction of priced seams as an interface requiring finite
price rules for blocks, their shifts, sewing, degeneration, sums and products.
Finite measurements are indexed by an ultrafilter. Log prices are divided by a
scale `s`, then rebated by `J log #alphabet`. Width in the sum law must be
asymptotic to `sJ`; movement by a fixed number of strands may carry a sub-scale toll.

A chart pair is just a strip (family of patches on projected spaces) satisfying an
admissibility condition. To define all operations unconditionally we close under the
operations; this is redundant for lawful films.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork

universe u
open Filter
open scoped Topology Ac

section

variable {D : Ac.{0}}

@[instance_reducible] def Panel.blank (K : Canvas D) (S : Space D) : Panel K :=
  .of K S 0 ⊥

variable {A B C E : Space D}

/-- Off-diagonal block in a padded sum, possibly either of two orientations. -/
def Mat.OffDiag (z : Mat (A.pad B) (C.pad E)) : Prop :=
  (∀ x y, z x y ≠ 0 → x.isLeft ∧ y.isRight) ∨
  (∀ x y, z x y ≠ 0 → x.isRight ∧ y.isLeft)

/-- Logarithmic block pricing data. -/
structure Tariff (D : Ac.{0}) where
  K : Canvas.{u} D
  p : ℝ → Block K → EReal
  w : ℝ → ℝ
  toll : ℕ → ℝ

/-- Finite price rules. Prices need not be assumed finite at this stage. -/
structure Tariff.Lawful [Tensor D] (T : Tariff D) : Prop where
  valid : T.K.Valid
  zero {X Y : Panel T.K} (hx : X.Good) (hy : Y.Good) {H} (hH : 0 < H) :
    T.p H ⟨X,Y,0⟩ = ⊥
  shift_lower {X Y : Panel T.K} (hx : X.Good) (hy : Y.Good) (m) (t : ℝ) {H} (hH : 0 < H) :
    T.p H ⟨X.shift t,Y,m⟩ = T.p H ⟨X,Y,m⟩ + ↑t
  shift_upper {X Y : Panel T.K} (hx : X.Good) (hy : Y.Good) (m) (t : ℝ) {H} (hH : 0 < H) :
    T.p H ⟨X,Y.shift t,m⟩ = T.p H ⟨X,Y,m⟩ + ↑(-t)
  mul {x y : Block T.K} (hx : x.Good) (hy : y.Good) {H} (hH : 0 < H) :
    T.p H (x * y) = T.p H x + T.p H y
  sum {x y : Block T.K} (hx : x.Good) (hy : y.Good) {H} (hH : 0 < H) :
    expAt (T.w H) (T.p H (x + y)) = expAt (T.w H) (T.p H x) + expAt (T.w H) (T.p H y)
  face {x y : Block T.K} (hx : x.Good) (hy : y.Good) {z} (hz : Mat.OffDiag z)
      {H} (hH : 0 < H) :
    T.p H (x+y) ≤ T.p H { (x+y) with matrix := x.matrix.pad y.matrix + z }
  sew {X Y : Panel T.K} (hx : X.Good) (hy : Y.Good)
      {S : Space D} (hs : T.K.ok S.port) (m : Mat X.space S) (n : Mat S Y.space)
      {H H'} (hH : 0 < H) (hH' : 0 < H') :
    T.p (H+H') ⟨X,Y,m ≫ₛ n⟩ ≤ T.p H ⟨X,.blank T.K S,m⟩ + T.p H' ⟨.blank T.K S,Y,n⟩
  convex {x : Block T.K} (hx : x.Good) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a+b = 1)
      {H H'} (hH : 0 < H) (hH' : 0 < H') :
    T.p (a * H + b * H') x ≤ ↑a * T.p H x + ↑b * T.p H' x
  pre {X Y Z : Panel T.K} (hx : X.Good) (hy : Y.Good) (hz : Z.Good)
      {g n} (w : Weave X Y g n) (m) {H} (hH : 0 < H) :
    T.p H ⟨X,Z,g ≫ₛ m⟩ ≤ T.p H ⟨Y,Z,m⟩ + ↑(T.toll n)
  post {X Y Z : Panel T.K} (hx : X.Good) (hy : Y.Good) (hz : Z.Good)
      {g n} (w : Weave Y Z g n) (m) {H} (hH : 0 < H) :
    T.p H ⟨X,Z,m ≫ₛ g⟩ ≤ T.p H ⟨X,Y,m⟩ + ↑(T.toll n)

end

variable {C : Ac.{0}} [Tensor C] {I : Type} {S : Specs I}

structure Film (L : LabelCat C S.sensors) where
  s : I → ℝ
  proj : (i : I) → Projection L i
  tariff : (i : I) → Tariff.{u} (proj i).D

namespace Film

abbrev U {L : LabelCat C S.sensors} (_F : Film L) : UFrame I := S.fog

variable [Rows C] {L : LabelCat C S.sensors} [L.Law] {A B : Row L.cat}
variable (F : Film L)

structure Strip (A : Row L.cat) where
  patch (i : I) : Patch (F.tariff i).K ((F.proj i).space A)

@[instance_reducible] def origin (A : Row L.cat) : F.Strip A :=
  ⟨fun _ => .origin ..⟩

def charge (A : Row L.cat) (J : ℝ) (i : I) : ℝ :=
  J * Real.log (Nat.card (A.lLab.flat i))

variable {F}

namespace Strip

def Good (x : F.Strip A) : Prop := ∀ᶠ i in F.U.f, (x.patch i).Good

def Move (x : F.Strip A) (f : Mor A.obj B.obj) (y : F.Strip B) : Prop :=
  ∃ n, ∀ᶠ i in F.U.f, (x.patch i).Move ((F.proj i).map A B f) (y.patch i) n

@[instance_reducible] def block (x : F.Strip A) (f : Mor A.obj B.obj) (y : F.Strip B) (i) :
    Block (F.tariff i).K :=
  (x.patch i).connect ((F.proj i).map A B f) (y.patch i)

def raw (x : F.Strip A) (f : Mor A.obj B.obj) (y : F.Strip B) (J : ℝ) (i : I) : EReal :=
  (F.tariff i).p (F.s i * J) (x.block f y i)

/-- Normalized log price (limit). -/
def val (x : F.Strip A) (f : Mor A.obj B.obj) (y : F.Strip B) (J : ℝ) : EReal :=
  nlim F.U F.s (charge A J) (x.raw f y J)

def Partnered (x : F.Strip A) : Prop :=
  ∀ ⦃J⦄, 0 < J → expAt J (x.val (aid _) x J) = ENNReal.ofReal A.dim

structure Admissible (x : F.Strip A) : Prop where
  good : x.Good
  partner : x.Partnered
  lower {J} (hJ : 0 < J) : x.val (aid _) (F.origin A) J < ⊤
  upper {J} (hJ : 0 < J) : (F.origin A).val (aid _) x J < ⊤

@[instance_reducible] def shift (x : F.Strip A) (t : ℝ) : F.Strip A :=
  ⟨fun i => (x.patch i).shift (F.s i * t)⟩

@[instance_reducible] def act (e : A.Iso B) (x : F.Strip A) : F.Strip B :=
  ⟨fun i => (x.patch i).act ((F.proj i).map A B e.hom) ((F.proj i).map B A e.inv)⟩

@[instance_reducible] def sum (h : A.Same B) (x : F.Strip A) (y : F.Strip B) : F.Strip h.sum :=
  ⟨fun i =>
    (x.patch i).sum (y.patch i)
      ((F.proj i).map A h.sum bip.inl)
      ((F.proj i).map B h.sum bip.inr)
      ((F.proj i).map h.sum A bip.fst)
      ((F.proj i).map h.sum B bip.snd)⟩

@[instance_reducible] def mul (x : F.Strip A) (y : F.Strip B) : F.Strip (A * B) :=
  ⟨fun i => ((x.patch i).tensor (y.patch i)).act
    ((F.proj i).mul A B).hom ((F.proj i).mul A B).inv⟩

inductive Uses : {A : Row L.cat} → F.Strip A → Prop where
  | mk {A : Row L.cat} {x : F.Strip A} : x.Admissible → Uses x
  | origin (A : Row L.cat) : Uses (F.origin A)
  | shift {A : Row L.cat} {x : F.Strip A} (hx : Uses x) (t) : Uses (x.shift t)
  | act {A B : Row L.cat} {x : F.Strip A} (hx : Uses x) (e : A.Iso B) : Uses (x.act e)
  | sum {A B : Row L.cat} {x : F.Strip A} {y : F.Strip B}
      (hx : Uses x) (hy : Uses y) (h : A.Same B) : Uses (x.sum h y)
  | mul {A B : Row L.cat} {x : F.Strip A} {y : F.Strip B}
      (hx : Uses x) (hy : Uses y) : Uses (x.mul y)

end Strip

variable (F)

structure Chart (A : Row L.cat) where
  strip : F.Strip A
  uses : strip.Uses

@[instance_reducible] def charts : Charts L.cat where
  carrier := F.Chart
  origin A := ⟨_, .origin A⟩
  shift x t := ⟨_, x.uses.shift t⟩
  act e x := ⟨_, x.uses.act e⟩
  sum h x y := ⟨_, x.uses.sum y.uses h⟩
  mul x y := ⟨_, x.uses.mul y.uses⟩

def price : F.charts.Price where
  p x f y J := (expAt J (x.strip.val f y.strip J)).toReal

def moves : F.charts.Rel where
  holds x f y := x.strip.Move f y.strip

@[instance_reducible] def Strip.Admissible.chart
    {F : Film L} {x : F.Strip A} (hx : x.Admissible) : F.charts A := ⟨x, .mk hx⟩

/-- Base category compatibility (on rows). -/
structure Fits {i : I} (P : Projection L i) (K : Canvas P.D) : Prop where
  ok (A : Row C) : K.ok (P.F A.obj)
  map (A B : Row C) (f : Mor A.obj B.obj) : K.allows (P.F.map f) 0
  mul (A B : Row C) : K.Free (P.F.mul A.obj B.obj)
  unit : K.Free P.F.unit

structure Lawful : Prop where
  tariff : ∀ᶠ i in F.U.f, (F.tariff i).Lawful
  fits : ∀ᶠ i in F.U.f, Fits (F.proj i) (F.tariff i).K
  scale (i) : 0 < F.s i
  width {J : ℝ} (hJ : 0 < J) :
    Tendsto (fun i => (F.tariff i).w (F.s i * J) / F.s i) F.U.f (𝓝 J)
  toll (n) :
    Tendsto (fun i => (F.tariff i).toll n / F.s i) F.U.f (𝓝 0)
  origin (A : Row L.cat) : (F.origin A).Partnered

/-- Seam theorem interface. Producer will prove for every lawful film. -/
structure Results : Prop where
  good : F.price.Good
  admissible {A : Row L.cat} (x : F.charts A) : x.strip.Admissible
  finite {A B : Row L.cat} (h : A.Same B) (x : F.charts A) (f : Mor A.obj B.obj)
      (y : F.charts B) {J : ℝ} (hJ : 0 < J) :
    x.strip.val f y.strip J < ⊤
  left {A B : Row L.cat} {x : F.charts A} {f} {y : F.charts B} :
    F.moves x f y → F.price.Left x f y
  right {A B : Row L.cat} {x : F.charts A} {f} {y : F.charts B} :
    F.moves x f y → F.price.Right x f y

variable {F}

theorem Results.exp_price (R : F.Results) (h : A.Same B) (x : F.charts A)
    (f : Mor A.obj B.obj) (y : F.charts B) {J : ℝ} (hJ : 0 < J) :
    expAt J (x.strip.val f y.strip J) = ENNReal.ofReal (F.price x f y J) :=
  (ENNReal.ofReal_toReal ((expAt.lt_top hJ).mpr (R.finite h x f y hJ)).ne).symm

end Film
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork
