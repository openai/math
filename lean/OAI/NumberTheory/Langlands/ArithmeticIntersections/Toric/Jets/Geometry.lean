module

public import OAI.NumberTheory.Langlands.Base.Coherent
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Jets.JetLaws
public import OAI.NumberTheory.Langlands.Shutter.Basic

/-!
# Further geometric properties of packets

Corollary API (producer: `geometry`). See `toric:packets`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Jets
open scoped Ac

variable {B : Base} {L : ℝ} (J : Jets B L)

/-- Subbox in a slot (`K ≤ I`). -/
def part (a : Shape) (I : Box L) (w : ℝ) (K : Box L) : (J.S a I w).Cut :=
  ((J.tape a).resG I K w).range

abbrev resLocal {F : LField} (v : FinPlace F) (x y : ℝ) (a : Shape) (I K : Box L) (w : ℝ) :=
  ((B.place F (.finite v)).reduce x y).map ((J.tape a).res I K w)

/-- Region `u + k*y < t`. -/
def triangle [B.Valid] (a : Shape) (I : Box L) (w : ℝ) (i : ℕ)
    (P : Site) (k t : ℝ) : (J.S a I w).Cut :=
  ⨆ h ∈ Set.Ioc 0 I.age,
    J.age a I w h ⊓ J.pkt a I w i P ((t-h)/k)

/-- Packet harmony in a slot (generic or local), relative to a subbox
or age prefix `A`, possibly `⊥`. -/
structure Harmony {C : Ac} [Abel C] {X : C}
    (m : Sb X → ℝ) (allowed : Site → Prop) (sep : Site → Site → Prop)
    (a : Shape) (M : ℕ → Site → ℝ → Sb X) (A : Sb X) : Prop where
  /-- Independence in the quotient above `A`. -/
  mds (i) (s : Finset Site) (d : Site → ℝ) :
    (∀ P ∈ s, allowed P) → (s : Set Site).Pairwise sep →
    (∑ P ∈ s, a.frac i (d P)) ≤ 1 →
    m (A ⊔ s.sup (fun P => M i P (d P))) - m A =
      (m ⊤ - m A) * ∑ P ∈ s, a.frac i (d P)
  /-- Product rule in the quotient above `A`. -/
  product (s : Finset ℕ) (P : ℕ → Site) (d : ℕ → ℝ) :
    (∀ i ∈ s, allowed (P i)) →
    m (s.inf fun i => A ⊔ M i (P i) (d i)) - m A =
      (m ⊤ - m A) * ∏ i ∈ s, a.frac i (d i)
  /-- Opposite flags. -/
  isCompl (i) {P Q} (d) : allowed P → allowed Q → sep P Q →
    IsCompl (M i P d) (M i Q (a i - d))
  /-- Shutters from this opposition respect `A` and all other axes. -/
  keeps (i) {P Q} (d)
      (hp : allowed P) (hq : allowed Q) (h : sep P Q) :
    let s : Shutter X := ⟨_, _, isCompl i d hp hq h⟩
    s.Keeps A ∧ ∀ j, j ≠ i → ∀ Z e, s.Keeps (M j Z e)

/-- Corollary properties. -/
structure Extra [B.Valid] : Prop where
  cont (a I w i P) : Continuous (J.pkt a I w i P)
  rank (a I w i P d) :
    B.R.rank (J.pkt a I w i P d).obj = (J.S a I w).rank * a.frac i d
  part_inf (a) {I K} (w i P d) : K ≤ I →
    J.part a I w K ⊓ J.pkt a I w i P d =
      ((J.tape a).resG I K w).push (J.pkt a K w i P d)
  sp_part_inf {F : LField} (v : FinPlace F) {x y} (a) {I K} (w i P d) :
    5 ≤ v.p.val → x ≤ y → K ≤ I → Site.Over P F →
    J.sp v x y (J.part a I w K) ⊓ J.sp v x y (J.pkt a I w i P d) =
      (J.resLocal v x y a I K w).push (J.sp v x y (J.pkt a K w i P d))
  harmony (a I w A) : A = ⊥ ∨ (∃ K ≤ I, A = J.part a I w K) →
    Harmony (fun U => B.R.rank U.obj) (fun _ => True) (· ≠ ·)
      a (J.pkt a I w) A
  sp_harmony {F : LField} (v : FinPlace F) {x y} (a I w A) :
    5 ≤ v.p.val → x ≤ y → A = ⊥ ∨ (∃ K ≤ I, A = J.part a I w K) →
    Harmony (fun U => (B.place F (.finite v)).len U.obj) (Site.Over · F)
      (fun P Q => Site.dist v P Q = 1)
      a (fun i P d => J.sp v x y (J.pkt a I w i P d)) (J.sp v x y A)
  pkt_triangle (a I w i P d) {k} : 0 < k →
    J.pkt a I w i P d ≤ J.triangle a I w i P k (I.age + k*d)
  /-- Triangle change, including both `k = contact/log p` and `k = 1`
  (the latter uses unramifiedness of site fields at these primes). -/
  triangle_change {F : LField} (v : FinPlace F) {x y} (a) (I : Box L) (w i)
      {P Q : Site} {k t t'} :
    5 ≤ v.p.val → x ≤ y → P.Over F → Q.Over F →
    0 < k → k * logPrime v.p ≤ Site.contact v P Q →
    k * (y - x) ≤ (t' - t) * I.band.lower * Site.contact v P Q →
    J.sp v x y (J.triangle a I w i P k t) ≤ J.sp v x y (J.triangle a I w i Q k t')


open Filter DyadRoot

/-- Cost on a finite-degree cut. -/
def expense (Y : B.R.Bundle) (U : Y.Cut) : ℝ := -(Y.d U).toReal

/-- Grid markings indexed by choices of `2^n`-th roots on axes in `s`. -/
def gridMark (s : Finset ℕ) (n : ℕ) (g : s → grid n) (i : ℕ) : Site :=
  if h : i ∈ s then .ofDyad (g ⟨i,h⟩).val else .origin

structure Costs : Prop where
  grid_sum (a) (I : Box L) (s : Finset ℕ) (n : ℕ) :
    let k := (2:ℝ) ^ n
    (∑ᶠ g : s → grid n, expense (B := B) (J.S a I I.mass)
        (J.rect a I I.mass s (gridMark s n g) (fun i => a i / k))) ≤
      (J.S a I I.mass).rank * (500 * I.band.lower *
        (I.age * (Real.log (2 / I.band.len) + Real.log (2 * k)) +
          ∑ i ∈ s, a i / k * Real.log (2 * k)))
  /-- Applies in particular to fixed torsion grids. -/
  vanish (a) (I : Box L) (w s P d) :
    Tendsto (fun x => expense (B := B) (J.S a (I.shift x) w)
      (J.rect a (I.shift x) w s P d)) atBot (nhds 0)
  site (a : Shape) (I : Box L) (w i) {d : ℝ} (F : LField) :
    0 < d → d ≤ a i →
    ∃ C : ℝ, ∀ P : Site, P.Over F →
      expense (B := B) (J.S a I w) (J.pkt a I w i P d) ≤
        B.R.rank (J.pkt a I w i P d).obj *
          (I.band.moment / I.band.len * (a i - d) * P.height + C)

class Geometry : Prop where
  extra {B : Base} [B.Valid] {L} (J : Jets B L) : J.Laws → J.Extra
  costs {B : Base} [B.Valid] {L} (J : Jets B L) : J.Laws → J.Costs

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Jets
