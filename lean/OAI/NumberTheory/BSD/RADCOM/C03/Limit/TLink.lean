module
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Ultra
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Defs

/-!
# Torsion links

`x : L.TLink` presents torsion objects as quotients of bundles
passing to the limit. We don't assert surjectivity in general.
A key source of such links will be reduction of a bundle link at
fixed duration.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
open Sheet Filter Topology

variable {ι : Type*} [Small.{1} ι] [UPTheory]
variable {U : Ultrafilter ι} {W : ι → Coh} {V : Coh} (L : Ultra U W V)

variable {L} in
/-- Full-rank cut passing. Its subbundle passes on the same generic link. -/
structure BLink.FullCut (a : L.BLink)
    (F : ∀ i, (W i).C.Cut) (G : V.C.Cut) : Prop where
  host : ∀ᶠ i in U, F i ≤ (a.src i).full
  le : G ≤ a.tgt.full
  pass : L.Pass (fun i => (a.src i).sub (F i)) a.g (a.tgt.sub G)

/-- Validity of a quotient presentation. -/
structure Fraction (a : L.BLink)
    (X : ∀ i, (W i).C.Ob) (Y : V.C.Ob)
    (p : ∀ i, (W i).C.Arr) (q : V.C.Arr) : Prop where
  host : ∀ᶠ i in U, (W i).Tor (X i) ∧ (p i :ₒ a.src i ⟶ X i) ∧ (p i).Epi
  tor : V.Tor Y
  on : q :ₒ a.tgt ⟶ Y
  epi : q.Epi
  ker : a.FullCut (fun i => (p i).ker) q.ker

/-- A link for torsion objects via quotient presentations. -/
structure TLink where
  num : L.BLink
  src : ∀ i, (W i).C.Ob
  tgt : V.C.Ob
  p : ∀ i, (W i).C.Arr
  q : V.C.Arr
  frac : L.Fraction num src tgt p q

namespace TLink

variable {L} (x : L.TLink)

theorem ext {x y : L.TLink} (hs : x.src = y.src) (ht : x.tgt = y.tgt)
    (hn : x.num = y.num) (hp : x.p = y.p) (hq : x.q = y.q) : x = y := by
  cases x; cases y
  cases hs; cases ht; cases hn; cases hp; cases hq; rfl

theorem tor_src : ∀ᶠ i in U, (W i).Tor (x.src i) := x.frac.host.mono fun _ h => h.1
theorem tor_tgt : V.Tor x.tgt := x.frac.tor

/-- A cut and its limit, defined by pulling back to the numerator bundle. -/
structure Cut (F : ∀ i, (W i).C.Cut) (G : V.C.Cut) : Prop where
  host : ∀ᶠ i in U, F i ≤ (x.src i).full
  le : G ≤ x.tgt.full
  lift : x.num.FullCut (fun i => (x.p i).comap (F i)) (x.q.comap G)

variable (F : ∀ i, (W i).C.Cut)

/-- The cut limit. Automatically clamps to the host. -/
def cut : V.C.Cut :=
  Classical.epsilon (x.Cut (fun i => F i ⊓ (x.src i).full))

variable {x F} in
/-- The pullback subbundle link. -/
def Cut.numerator {G} (h : x.Cut F G) : L.BLink := ⟨_, _, _, h.lift.pass⟩

end TLink

/-- Places match on lines. We will get local reduction links for bundles. -/
structure Lines (v : ∀ i, (W i).Place) (w : V.Place) : Prop where
  weight : ∀ᶠ i in U, (v i).weight = w.weight
  pass (t : ℝ) : L.Pass (fun i => (v i).line t) 1 (w.line t)

namespace Lines
variable {L} {v : ∀ i, (W i).Place} {w : V.Place}

def line (p : L.Lines v w) (t : ℝ) : L.BLink :=
  ⟨_, _, _, p.pass t⟩

/-- Shift of a bundle link. -/
def shift (p : L.Lines v w) (t : ℝ) (a : L.BLink) : L.BLink := p.line t * a

end Lines

/-- Closure of presentation conditions under operations.
Part of the derived laws furnished by the Limit interface. -/
class FractionLaws : Prop where
  zero : L.Fraction 0 0 0 (fun i => (0 : (W i).C.Ob).id) (0 : V.C.Ob).id
  plus (x y : L.TLink) :
    L.Fraction (x.num.plus y.num)
      (fun i => x.src i ⊞ y.src i) (x.tgt ⊞ y.tgt)
      (fun i => x.p i ⊞ y.p i) (x.q ⊞ y.q)
  mul (x y : L.TLink) :
    L.Fraction (x.num * y.num) (x.src * y.src) (x.tgt * y.tgt)
      (x.p * y.p) (x.q * y.q)
  mul_left (a : L.BLink) (x : L.TLink) :
    L.Fraction (a * x.num) (a.src * x.src) (a.tgt * x.tgt)
      (fun i => (a.src i).id * x.p i) (a.tgt.id * x.q)
  mul_right (x : L.TLink) (a : L.BLink) :
    L.Fraction (x.num * a) (x.src * a.src) (x.tgt * a.tgt)
      (fun i => x.p i * (a.src i).id) (x.q * a.tgt.id)
  sub {x : L.TLink} {F G} (h : x.Cut F G) :
    L.Fraction h.numerator
      (fun i => (x.src i).sub (F i)) (x.tgt.sub G)
      (fun i => (x.p i).subMap ((x.p i).comap (F i)) (F i))
      (x.q.subMap (x.q.comap G) G)
  quot {x : L.TLink} {F G} (h : x.Cut F G) :
    L.Fraction x.num
      (fun i => (x.src i).quot (F i)) (x.tgt.quot G)
      (fun i => (x.src i).proj (F i) ⊚ x.p i) (x.tgt.proj G ⊚ x.q)
  red {v w} (p : L.Lines v w) {h : ℝ} (hh : 0 ≤ h) (a : L.BLink) :
    L.Fraction a
      (fun i => (v i).red h (a.src i)) (w.red h a.tgt)
      (fun i => (v i).reduce h (a.src i)) (w.reduce h a.tgt)

variable {L} [L.FractionLaws]

namespace TLink

instance : Zero L.TLink := ⟨⟨_, _, _, _, _, FractionLaws.zero⟩⟩

instance : Mul L.TLink :=
  ⟨fun x y => ⟨_, _, _, _, _, FractionLaws.mul x y⟩⟩

def plus (x y : L.TLink) : L.TLink :=
  ⟨_, _, _, _, _, FractionLaws.plus x y⟩

/-- Tensor on the left by a bundle link. -/
def mulLeft (a : L.BLink) (x : L.TLink) : L.TLink :=
  ⟨_, _, _, _, _, FractionLaws.mul_left a x⟩

/-- Tensor on the right by a bundle link. -/
def mulRight (x : L.TLink) (a : L.BLink) : L.TLink :=
  ⟨_, _, _, _, _, FractionLaws.mul_right x a⟩

def Cut.sub {x : L.TLink} {F G} (h : x.Cut F G) : L.TLink :=
  ⟨_, _, _, _, _, FractionLaws.sub h⟩

def Cut.quot {x : L.TLink} {F G} (h : x.Cut F G) : L.TLink :=
  ⟨_, _, _, _, _, FractionLaws.quot h⟩

/-- Arrow limit via graph. -/
structure Arr (x y : L.TLink) (f : ∀ i, (W i).C.Arr) (g : V.C.Arr) : Prop where
  host : ∀ᶠ i in U, f i :ₒ x.src i ⟶ y.src i
  on : g :ₒ x.tgt ⟶ y.tgt
  graph : (x.plus y).Cut (fun i => (f i).graph) g.graph

def arr (x y : L.TLink) (f : ∀ i, (W i).C.Arr) : V.C.Arr :=
  have : Nonempty V.C.Arr := ⟨x.tgt.id⟩
  Classical.epsilon (x.Arr y f)

end TLink

namespace Lines
variable {v : ∀ i, (W i).Place} {w : V.Place}

/-- Local reduction of a bundle link at a fixed duration. -/
def red (p : L.Lines v w) {h : ℝ} (hh : 0 ≤ h) (a : L.BLink) : L.TLink :=
  ⟨_, _, _, _, _, FractionLaws.red p hh a⟩

def shiftT (p : L.Lines v w) (t : ℝ) (x : L.TLink) : L.TLink :=
  x.mulLeft (p.line t)

/-- Window link. -/
def win (p : L.Lines v w) {l u : ℝ} (h : l ≤ u) (a : L.BLink) : L.TLink :=
  p.shiftT u (p.red (sub_nonneg.mpr h) a)

end Lines

variable (L) in
/-- Places match on lines *and* extended specialization. -/
structure Specializes (v : ∀ i, (W i).Place) (w : V.Place) : Prop extends L.Lines v w where
  left : ∀ᶠ i in U, (v i).Extended
  right : w.Extended
  spec {h : ℝ} (hh : 0 ≤ h) (a : L.BLink) {X Y} (hX : a.g.Cut X Y) :
    (toLines.red hh a).Cut
      (fun i => (v i).spec h (a.src i) (X i)) (w.spec h a.tgt Y)

end OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
