module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Msg.Bind.Head
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Aperture

/-!
# Tiles

We work with integral slots (tile = sheet with a twist), and at
a sensor with the same and also more specialized slots (nodes),
such as those given by packets.

A reel fixes the source common to all columns; we record at powers of ℓ.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
open _root_.CategoryTheory CategoryTheory P2 SharedCat Msg

variable {C : Context} {W : WX C} {m : Msg} {ℓ : Nat.Primes} {b : m.Bind ℓ}

structure Reel (W : WX C) (b : m.Bind ℓ) where
  source : Seen C.R W.b W.B
  rig : Rig (saw ..) source
  repr : rig.Represented
  k : W.α
  head : b.Head

variable (R : Reel W b)
abbrev Reel.v (n : ℕ) : W.Probe := .mk R.k ℓ n

structure Node (R : Reel W b) (n : ℕ) where
  pg : Page (R.v n).sense
  t : STw ℓ W.I

namespace Node
variable {R} {n : ℕ}

def Val (x : Node R n) (w) :=
  R.source (R.v n) ⟶ x.pg.sec x.t w

instance (x : Node R n) (w) : AddCommGroup (x.Val w) :=
  inferInstanceAs (AddCommGroup (_ ⟶ _))

def Up (x y : Node R n) := x.pg.Turn x.t y.pg y.t


namespace Up
variable {x y z : Node R n} (h : x.Up y) {w : Wrd W.I}

abbrev turn : x.pg.Turn x.t y.pg y.t := h

lemma refl (x : Node R n) : x.Up x := .up _ le_rfl

include h in
lemma via (k : y.Up z) : x.Up z := h.turn.trans k

def go : x.Val w →+ y.Val w where
  toFun a := a ≫ h.turn.hom w
  map_zero' := Limits.zero_comp
  map_add' _ _ := Preadditive.add_comp ..

@[simp]
lemma self (h : x.Up x) (a : x.Val w) : h.go a = a := by
  change a ≫ _ = a
  rw [Page.Turn.hom_self, Category.comp_id]

@[simp]
lemma chain (k : y.Up z) (a : x.Val w) :
    k.go (h.go a) = (h.via k).go a :=
  (Category.assoc ..).trans (congrArg _ (h.turn.hom_trans ..))

lemma inj (m : Mono (h.turn.hom w)) : Function.Injective (h.go (w := w)) :=
  fun _ _ => (cancel_mono (h.turn.hom w)).mp

lemma bij (m : IsIso (h.turn.hom w)) : Function.Bijective (h.go (w := w)) :=
  ⟨h.inj inferInstance,fun y => ⟨y ≫ inv (h.turn.hom w),
    (Category.assoc y (inv (h.turn.hom w)) (h.turn.hom w)).trans (by rw [IsIso.inv_hom_id, Category.comp_id])⟩⟩

lemma ker (k : y.Up z) (m : Mono (h.turn.hom w))
    (p : ExactPair (h.turn.hom w) (k.turn.hom w))
    (a : y.Val w) (e : k.go a = 0) : ∃ b, h.go b = a :=
  ⟨_,p.lift_f a e⟩

end Up

def Hears (x : Node R n) (i) := m.Ear x.pg i

abbrev Reads (x : Node R n) := m.Ch ℓ →+ x.Val 1

variable {x y : Node R n} {i : W.I} {c : ℝ}

open Classical in
def recd : x.Val (m.word i c) →+ x.Reads :=
  if e : x.Hears i then {
    toFun a := R.head.trace e a
    map_zero' := AddMonoidHom.ext (fun r => by
      change (0 : R.source _ ⟶ _) ≫ R.head.out x.pg x.t i c r = 0
      exact Limits.zero_comp)
    map_add' a b := AddMonoidHom.ext (fun r => Preadditive.add_comp _ _ _ a b (R.head.out _ _ _ _ r)) }
  else 0

lemma Hears.trace (e : x.Hears i) (a : x.Val (m.word i c)) :
    recd a = R.head.trace e a := by rw [recd,dite_eq_left e]; rfl

lemma Hears.inj (e : x.Hears i) :
    Function.Injective (recd (x := x) (i := i) (c := c)) := by
  intro a b h
  rw [e.trace,e.trace] at h
  exact R.head.ext e (fun r => DFunLike.congr_fun h r)

lemma Up.recd_go (h : x.Up y) (e : x.Hears i) (e' : y.Hears i)
    (a : x.Val (m.word i c)) (r) :
    recd (h.go a) r = h.go (recd a r) := by
  rw [e.trace, e'.trace]
  exact (Category.assoc ..).trans ((congrArg _ (R.head.turn _ _ e e' h.turn _)).trans
    (Category.assoc ..).symm)

end Node

variable {R}

structure Tile (W : WX C) where
  sh : Sheet W
  t : W.T

namespace Tile

variable (x y : Tile W)

def Up := x.sh.Turn x.t y.sh y.t

def col (R : Reel W b) (w) := R.source ⟶ x.sh.sec x.t w

def node (R : Reel W b) (n : ℕ) : Node R n :=
  ⟨x.sh.page (R.v n),(R.v n).tw W.dial x.t⟩

variable {x y} {w : Wrd W.I}

instance : AddCommGroup (x.col R w) := inferInstanceAs (AddCommGroup (_ ⟶ _))
abbrev Wrote (a : x.col R w) := R.rig.Lift (x.sh.rig x.t w) a

def here (n : ℕ) : x.col R w →+ (x.node R n).Val w where
  toFun a := a (R.v n)
  map_zero' := rfl
  map_add' _ _ := rfl

namespace Up
variable {z : Tile W} (h : x.Up y)

abbrev turn : x.sh.Turn x.t y.sh y.t := h

include h

lemma via (k : y.Up z) : x.Up z := h.turn.trans k

lemma view (R : Reel W b) (n : ℕ) : (x.node R n).Up (y.node R n) :=
  h.turn.sense _

def go (a : x.col R w) : y.col R w :=
  a ≫ h.turn.hom _

lemma write {a : x.col R w} (wa : Wrote a) : Wrote (h.go a) :=
  wa.comp (h.turn.lift _)

@[simp]
lemma here_go (a : x.col R w) (n : ℕ) :
    here n (h.go a) = (h.view R n).go (here n a) := rfl


lemma back (s : (x.sh.rig x.t w).LSE (y.sh.rig y.t w) (h.turn.hom w))
    {b : y.col R w} (wb : Wrote b) :
    ∃ a, Wrote a ∧ h.go a = b := by
  obtain ⟨g,lg,e⟩ := s.exists_sec
  exact ⟨_,wb.comp lg,(Category.assoc ..).trans (by rw [e,Category.comp_id])⟩

abbrev Iso (w) := IsIso (h.turn.ink w)

lemma undo (s : h.Iso w) {b : y.col R w} (wb : Wrote b) :
    ∃ a, Wrote a ∧ h.go a = b :=
  h.back (h.turn.iso_lift s).2 wb

lemma inj (s : h.Iso w) (R : Reel W b) (n : ℕ) :
    Function.Injective ((h.view R n).go (w := w)) :=
  ((h.view R n).bij (h.turn.iso_sense s _)).1

end Up

end Tile
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
