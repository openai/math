module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Response.Chase
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Reading
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.IArch

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Response.Chord
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.Words
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Germ.Certificate


/-!
## A marker instrument listening on a panel

For edge and ordinary seed chases we listen the same way. The window
includes a fixed panel `P` (the edge, respectively empty). The marker
panels need only be safe and armed. We automatically get readings,
split tails and compatibility with finite pin increases at all widths.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Response
open P2 Log SharedCat Short

variable {R : Realization} [R.World] {M : ModelPlan} {n : ℕ∞}
variable {α I : Type} [Finite I] [LinearOrder I]

structure Instrument (C : Catalog R M n) (b : Budget α) (B : α → AxBlock ℝ I)
    (y : Yarn α I) (P : Panel b I) (i : I) : Prop where
  tuned : Tuned C b B y
  marked : ∀ t, Chamber Set.univ (P.cons (iarch i t))

variable {C : Catalog R M n} {b : Budget α} {B : α → AxBlock ℝ I}
  {y : Yarn α I} {P : Panel b I} {i : I} (a : Instrument C b B y P i)


section
variable {u : α → ℝ}

/-- Uniform finite pin, to widen disjointly from archimedean readings. -/
def peg (i : I) (t : Span u) : Cut (Twist I (Ctrl u Pole) (Ctrl u Seam)) :=
  unaryCut i ⟨heftPole u (.finite (ratPlace ⟨2, Nat.prime_two⟩)) t.val, map_nonneg _ t.2⟩

omit [Finite I] [LinearOrder I] in
lemma width_peg (i : I) (t : Span u) : (peg i t).val.width i = t.val := by
  simp [peg,unaryCut]

end

structure Raise (i : I) (t : Span b.u) (x X : OTb b I) : Prop where
  twist : X = x + (peg i t).val

variable {s s' t p : Span b.u} {x X z Z : OTb b I}

omit [Finite I] [LinearOrder I] in
lemma Raise.le (h : Raise i t x X) : x ≤ X :=
  h.twist ▸ le_add_of_nonneg_right (peg i t).2

lemma joint {x₁ x₂ x₃ x₄ : OTb b I} {P₁ P₂ P₃ P₄ : Panel b I}
    {w : α → Wrd I}
    {f : Step R B x₁ P₁ x₂ P₂} {g : Step R B x₂ P₂ x₄ P₄}
    {h : Step R B x₁ P₁ x₃ P₃} {j : Step R B x₃ P₃ x₄ P₄} :
    f.arrow w ≫ g.arrow w = h.arrow w ≫ j.arrow w :=
  (f.arrow_trans g w).trans (h.arrow_trans j w).symm

namespace Instrument
include a

lemma chamber (s) : Chamber y.keys (P.cons (iarch i s)) :=
  (a.marked s).mono (Set.subset_univ _)


def probe (s : Span b.u) : Short.Probe y.keys P where
  shield := P.cons (iarch i s)
  chamber := a.chamber s
  sub := List.subset_cons_of_subset _ (List.Subset.refl _)

def glass (x : OTb b I) : Glass (saw R b B) (Span b.u) where
  wire := seat R B y.word x P
  mark s := seat R B y.word x (P.cons (iarch i s))
  rig s := a.tuned.rig (a.chamber s) x
  read s := (Step.sub (a.probe s).sub).arrow y.word
  clip e := (Step.stamp ((QSlot.Stamp.refl x _).cons
    (by rw [sub_self, add_zero]; exact iarch_mono i e))).arrow y.word
  read_clip _ := Step.arrow_trans ..

def up (e : x ≤ z) : (a.glass x).wire ⟶ (a.glass z).wire :=
  (Step.inc e).arrow y.word

lemma clears (s t) : (P.cons (iarch i s)).Clears (peg i t) :=
  (a.marked s).armed.heft (a.marked s).safe (Set.mem_univ _) (by simp) t

def octave (h : Raise i t x X) : Octave (saw R b B) (Span b.u) where
  lo := a.glass x
  hi := a.glass X
  rise := a.up h.le
  gain s := (a.clears s t).iso (.inc h.le) h.twist y.word
  lifted s := (a.clears s t).wash_lIso C (.inc h.le) h.twist _ _ _
  read_gain _ := by
    simp only [glass, probe, Panel.Clears.iso_hom]
    exact joint
  clip_gain _ := by
    simp only [glass, probe, Panel.Clears.iso_hom]
    exact joint


end Instrument

structure Shift (i : I) (p : Span b.u) (x z : OTb b I) : Prop where
  twist : x + (iarch i p).val = z

omit [Finite I] [LinearOrder I] in
lemma Shift.le (r : Shift i p x z) : x ≤ z :=
  r.twist ▸ le_add_of_nonneg_right (iarch i p).2

omit [Finite I] [LinearOrder I] in
lemma Shift.stripe (r : Shift i p x z) : Stripe x z P P (P.cons (iarch i p)) :=
  QSlot.Stripe.cut r.twist

omit [Finite I] [LinearOrder I] in
lemma Shift.tail (r : Shift i p x z) (e : s + p = s') :
    Stripe x z (P.cons (iarch i s)) (P.cons (iarch i s')) (P.cons (iarch i p)) :=
  QSlot.Stripe.tail r.twist ((iarch_add ..).symm.trans (congrArg _ e))

namespace Instrument
include a

lemma exact (r : Shift i p x z) :
    ExactPair (a.up r.le) ((a.glass z).read p) :=
  r.stripe.exact ((a.marked p).safe.regular R B) y.word

lemma mono (r : Shift i p x z) : Mono (a.up r.le) :=
  r.stripe.mono ((a.marked p).safe.regular R B) y.word

variable (h : Raise i t x X) (k : Raise i t z Z)
  (r : Shift i p x z) (r' : Shift i p X Z) (e : s + p = s')

def tail :
    Octave.Tail (a := a.octave h) (d := a.octave k) (a.up r.le) (a.up r'.le) s s' where
  lo := ((r.tail e).fst R B).arrow y.word
  hi := ((r'.tail e).fst R B).arrow y.word
  natural := by
    simp only [octave, glass, Panel.Clears.iso_hom]
    exact joint
  read_lo := by
    dsimp only [octave, glass, probe]
    exact joint
  read_hi := by
    dsimp only [octave, glass, probe]
    exact joint
  split := (a.tuned.split (a.chamber s) (a.chamber s') (a.chamber p) (r.tail e)
    (a.tuned.warm_all (a.marked s).safe (a.marked s).armed)).1

lemma zero (l : p ≤ s') : (a.tail h k r r' e).lo ≫ (a.glass z).clip l = 0 :=
  ((r.tail e).exact ((a.marked p).safe.regular R B) y.word).zero

end Instrument
end BSD.P4.Response

/-! ## Edge readings -/

namespace BSD.P4.Response
open P2 Log Short SharedCat

variable {R : Realization} [R.World] {M : ModelPlan} {n : ℕ∞} (C : Catalog R M n)
variable {α : Type} {b : Budget α}

/-- Unary listening via Betti at arch markers. -/
abbrev plug (w : α → Wrd Unit) : Yarn α Unit :=
  ⟨w, Germ.base w, {()}, Germ.wipe w⟩

lemma unaryInstrument {C : Catalog R M n} {w : α → Wrd Unit} {B : α → AxBlock ℝ Unit}
    (p : Germ.Boot C b B w) : Instrument C b B (plug w) .nil () where
  tuned := ⟨p.ok⟩
  marked t := ⟨Germ.safe t, Germ.armed t⟩

variable {u : α → ℝ}

namespace Scale

/-- The dual Tate word on x. -/
abbrev dual (c : Scale u) : α → Wrd Unit := fun i => Wrd.ins Double.minus () (c i)

/-- The positive Tate pair on y. -/
abbrev positive (c : Scale u) : α → Wrd Unit := fun i => Double.Y () (c i)


lemma fixed_dual (c : Scale u) : Germ.Fixed c.dual := ⟨.one, fun _ => rfl⟩
lemma fixed_positive (c : Scale u) : Germ.Fixed c.positive := ⟨.prod .one .one, fun _ => rfl⟩

/-- Signed pair and Betti wash, order positive y then dual x. -/
abbrev pair (c : Scale u) : Yarn α Ax :=
  (plug c.positive).outer (plug c.dual)

lemma tuned (c : Scale b.u) {B : α → AxBlock ℝ Ax} (hB : ∀ i, M.Allows (B i)) :
    Tuned C b B c.pair :=
  ⟨(.mul_base (.base b hB (.prod .one .one)) .one)⟩

end Scale

lemma axes (i : Ax) : i = x ∨ i = y := by
  cases i
  · exact .inl rfl
  · exact .inr rfl

lemma armed {P : Panel b Ax} {s t}
    (hx : P.Guard (iarch x s)) (hy : P.Guard (iarch y t)) :
    P.Armed Set.univ := by
  rw [iarch_eq] at hx hy
  intro i _
  rcases axes i with rfl | rfl
  · exact ⟨_,hx⟩
  · exact ⟨_,hy⟩

lemma swap_rule {p q g : Cut (OTb b Ax)} (h : FrameRule p q g) :
    (Panel.ofList [q,p]).Guard g :=
  (Panel.guard_rule h).subset (List.Perm.swap ..).subset

lemma swap_safe {p q : Cut (OTb b Ax)} (h : (Panel.ofList [p,q]).Safe) :
    (Panel.ofList [q,p]).Safe :=
  h.subperm (List.Perm.swap ..).subperm


namespace Chord

variable (e : Chord)

abbrev panel (c : Scale b.u) : Panel b Ax := .ofList [e.cut c]

lemma chamber (c : Scale b.u) (s) :
    Chamber Set.univ ((e.panel c).cons (iarch x s)) :=
  let ⟨_,h⟩ := e.guards_x c s
  ⟨swap_safe (Panel.safe_rule h),
    armed (s := s) (Panel.guard_mem (by simp)) (swap_rule h)⟩

lemma edge (c : Scale b.u) {B : α → AxBlock ℝ Ax} (hB : ∀ i, M.Allows (B i)) :
    Instrument C b B c.pair (e.panel c) x :=
  ⟨c.tuned C hB,e.chamber c⟩

/-- Edge seed on the given block domain with arbitrary scale.
Widths (times physical cutoff): x at r (large), y at v₀ (fixed).
x-marker durations (times cutoff): r−K, r+K, 3r. -/
def Seeds (U : AxBlock ℝ Ax → Prop) (v₀ K : ℝ) : Prop :=
  ∀ r : ℝ, K ≤ r →
  ∀ {β : Type} {b : Budget β}, b.Light →
  ∀ {B : β → AxBlock ℝ Ax}, (∀ i, U (B i)) →
  ∀ (hB : ∀ i, M.Allows (B i)) (c : Scale b.u)
    (s m l : Span b.u) (sm : s ≤ m),
    s.val = c.times (r-K) → m.val = c.times (r+K) → l.val = c.times (3*r) →
    ((e.edge C c hB).glass (c.initial r v₀)).Seed sm l

end Chord
end BSD.P4.Response

end OAI.NumberTheory.BirchSwinnertonDyer
