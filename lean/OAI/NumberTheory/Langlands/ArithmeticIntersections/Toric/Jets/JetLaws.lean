module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Jets
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.SiteLocal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Laws
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Cheap

/-!
# Laws for toric packets

Definition `toric:packets`, emitter orientation.

Core laws. Further laws (e.g. product rules locally, rules on subquotients,
full triangles) to be derived.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric
namespace Jets

open scoped Ac
variable {B : Base} {L : ℝ}

/-- Uniform quote for a rectangle of positive depths.
Includes the rank fraction. -/
def rectQuote (F : GField) (a : Shape) (I : Box L) (w : ℝ)
    (s : Finset ℕ) (P : ℕ → Site) (d : ℕ → ℝ) : ℝ :=
  a.mult * I.moment * (∏ i ∈ s, a.frac i (d i)) *
    (w + I.age * Price.rate F I.band.len +
      ∑ i ∈ s, ((a i - d i) * (P i).height +
        d i * (3 + Real.log (a i / d i))))

/-- Monomial interval decomposition of tapes. -/
structure Monomial (J : Jets B L) : Prop where
  tape (a) : (J.tape a).Laws
  mult (a) : (J.tape a).mult = a.mult
  valid {a b} (f : Slice a b) : (J.proj f).Valid
  idT (a) {w} : 0 ≤ w → (J.proj (.id a)).T w = aid _
  idS (a I w) : (J.proj (.id a)).S I w = aid _
  transT {a b c} (f : Slice a b) (g : Slice b c) {w} : 0 ≤ w →
    (J.proj f).T w ≫ₐ (J.proj g).T w = (J.proj (f.trans g)).T w
  transS {a b c} (f : Slice a b) (g : Slice b c) (I w) :
    (J.proj f).S I w ≫ₐ (J.proj g).S I w = (J.proj (f.trans g)).S I w
  splitT {a b c i} {f : Slice a b} {g : Slice a c} {w} : Slice.Split i f g → 0 ≤ w →
    (bip.lift ((J.proj f).T w) ((J.proj g).T w)).IsIso
  splitS {a b c i} {f : Slice a b} {g : Slice a c} (I w) : Slice.Split i f g →
    (bip.lift ((J.proj f).S I w) ((J.proj g).S I w)).IsIso

/-- Packets. Every flag uses all real depths with clipping. -/
structure Laws (J : Jets B L) : Prop extends J.Monomial where
  mono (a I w i P) : Monotone (J.pkt a I w i P)
  rational (a I w i P d) : (J.S a I w).Rational (J.pkt a I w i P d)
  rank (a I w s P d) :
    B.R.rank (J.rect a I w s P d).obj = (J.S a I w).rank * ∏ i ∈ s, a.frac i (d i)
  res (a) {I K} (w i P d) : K ≤ I →
    ((J.tape a).resG I K w).pull (J.pkt a I w i P d) = J.pkt a K w i P d
  rad (p a I) {u w} (i P d) : u ≤ w →
    ((J.tape a).radSG p I u w).push (J.pkt a I w i P d) = J.pkt a I u i P d
  proj {a b} (f : Slice a b) (I w i P d) :
    (J.projSG f I w).push (J.pkt a I w i P d) = J.pkt b I w i P (d - f.dropAt i P)
  left {a b c i} {f : Slice a b} {g : Slice a c} (I w) : Slice.Split i f g →
    J.pkt a I w i .origin (b i) = (J.projSG g I w).ker
  right {a b c i} {f : Slice a b} {g : Slice a c} (I w) : Slice.Split i f g →
    J.pkt a I w i .infinity (c i) = (J.projSG f I w).ker

  mds (a : Shape) (I w i) (s : Finset Site) (d : Site → ℝ) :
    (∑ P ∈ s, a.frac i (d P)) ≤ 1 →
    B.R.rank (s.sup (fun P => J.pkt a I w i P (d P))).obj =
      (J.S a I w).rank * ∑ P ∈ s, a.frac i (d P)
  sp_mds {F : LField} (v : FinPlace F) {x y}
      (a : Shape) (I w i) (s : Finset Site) (d : Site → ℝ) :
    5 ≤ v.p.val → x ≤ y → (∀ P ∈ s, P.Over F) →
    (s : Set Site).Pairwise (fun P Q => Site.dist v P Q = 1) →
    (∑ P ∈ s, a.frac i (d P)) ≤ 1 →
    (B.place F (.finite v)).len
      (s.sup (fun P => J.sp v x y (J.pkt a I w i P (d P)))).obj =
      (y - x) * ((J.S a I w).rank * ∑ P ∈ s, a.frac i (d P))
  cross {p : Nat.Primes} {j} (a) {I K} (w) {x y} (i) {P Q : Site} (d) :
    5 ≤ p.val → Cross p j I K x y → Site.Matched p j P Q →
    ((J.tape a).cross p I K w x y).push (B.P.sp p x y _ (J.pkt a K w i P d)) ≤
      B.P.sp p x y _ (J.pkt a I w i Q d)
  /-- Contact inclusion modulo an age prefix of height h. -/
  slab {F : LField} (v : FinPlace F) {x y}
      (a) (I : Box L) (w i) {P Q : Site} {h d d'} :
    5 ≤ v.p.val → x ≤ y → P.Over F → Q.Over F → 0 < Site.contact v P Q →
    0 ≤ h → h ≤ I.age →
    y - x ≤ I.band.lower * ((d' - d) * Site.contact v P Q - (I.age - h) * logPrime v.p) →
    J.sp v x y (J.pkt a I w i P d) ≤
      J.sp v x y (J.age a I w h) ⊔ J.sp v x y (J.pkt a I w i Q d')

  cheap (F : GField) (a : Shape) (I w) (s : Finset ℕ) (P : ℕ → Site) (d : ℕ → ℝ) :
    (∀ i ∈ s, (P i).Over F.toLField ∧ d i ∈ Set.Ioc 0 (a i : ℝ)) →
    -((J.S a I w).d (J.rect a I w s P d)).toReal ≤ rectQuote F a I w s P d

end Jets
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric
