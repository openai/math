module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Stream
public import OAI.NumberTheory.Langlands.LatticeModifications.Tunnel
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Prism

/-!
# Waist: crossing slot films

Single year. Also covers reading after reindexing.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
open scoped Ac
open LatticeModifications LatticeModifications.Place Coat Display Yard Cloud

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {B : Backdrop} {p : Nat.Primes}
variable {m : Actual B p} (t : Timbral m)
variable (v : t.Valid)
variable (a : Band (chart p)) (c : Cabin)

variable [QLinear B.N]

/-- Parameters for a family of slot films. -/
structure Waist where
  Band_ : Band (chart p)
  base : Cabin
  recabin : Cabin
  r : recabin.Reindex base
  K : t.Pad recabin
  w : Height
  pay : ℝ
  valid : t.Valid

namespace Waist

variable {t} (s : t.Waist)

abbrev Slot := t.Exposure s.Band_ s.recabin s.K
abbrev book := t.slotBook s.valid s.Band_ s.base s.recabin s.r s.K s.w s.pay
abbrev stage := (t.slide s.Band_).rig s.recabin.V
abbrev target := (t.slotLens s.recabin)
abbrev takes (X : (t.root s.Band_ s.base).armor.B.N) : s.stage.actor.N :=
  ((t.recoreEmb s.Band_ s.base s.recabin s.r).F X).unop

omit [QLinear B.N] in
include s in
lemma regular : t.slots.Regular := (s.valid.valid s.Band_).slots.toRegular

variable (x y : s.Slot)

/-- Arrow given by a map between slot wires. -/
abbrev arc (u : (t.poolRaw s.recabin).W.Mat x.wire y.wire) : s.book.Arr y x :=
  fun X => ((x.link y s.w u).app (s.takes X)).op

abbrev rise := s.arc x y (x.cut y)
abbrev fall := s.arc x y (x.ins y)

lemma scale (X) : (s.book.glass.w x X).scale = x.scale :=
  t.slotProbe_scale s.valid s.Band_ s.base s.recabin s.r x

lemma slot_rel {X Y : (t.root s.Band_ s.base).armor.B.N}
    {f : (t.root s.Band_ s.base).armor.B.Arr X Y}
    (hf : (t.medium s.valid s.Band_ s.base s.w).ok f) :
    (s.stage.slot x).Rel s.w (X := s.takes Y) (Y := s.takes X)
      (s.stage.actor.op.W.coeff ((t.recoreEmb s.Band_ s.base s.recabin s.r).mat f) s.w).unop
      (long ((s.book.film x).sp f)).unop := by
  let n := t.nativeProbe s.valid s.Band_ s.recabin x
  apply (Spree.op_rel_op_iff
    (((s.valid.valid s.Band_).holds s.recabin.V).slot_scalar x)).mp
  change n.readout.Rel s.w _ (long (((n.before s.r).film s.w).sp f))
  rw [Probe.before_sp s.r n hf]
  exact n.rel (t.recore_ok _ _ _ _ _ hf)

lemma respects {u} (h : s.stage.Respect s.w x y u) :
    Coat.Book.Line (s.arc x y u) :=
  fun _ _ _ hf => congrArg Mor.op (h.square (s.slot_rel x hf) (s.slot_rel y hf))

variable {s x y}

lemma line_rise (h : x.Cross y s.w) : Coat.Book.Line (s.rise x y) :=
  s.respects x y <| ((s.valid.valid s.Band_).holds s.recabin.V).respect_cut s.w x y h

lemma line_fall (e : x.z = y.z) (h : ∀ i, x.t i < y.t i) : Coat.Book.Line (s.fall x y) :=
  s.respects x y <| ((s.valid.valid s.Band_).holds s.recabin.V).respect_ins s.w x y e h

variable {z : s.Slot}

lemma chain (h : x.Adds y z) : Coat.Book.Chain (s.rise y z) (s.fall x y) where
  left := line_rise (h.cross s.w)
  right := line_fall h.left h.lt
  short X :=
    let k := ShortExactA.op_iff.mpr (h.short_app s.regular s.w (s.takes X))
    ⟨k.monic,k.exact,k.epic⟩
  scale X := by rw [scale,scale,scale,h.scale s.regular,add_comm]

lemma monic (le : ∀ i, y.t i ≤ x.t i) (X) : (s.rise x y X).Monic :=
  (x.reduce y s.w (s.takes X)).monic_op.mpr (Shot.epic s.regular le s.w (s.takes X))

lemma close (pay : s.pay ≤ s.w) (h : ∀ i, y.t i ≤ x.t i) (k : y.Cross z s.pay) :
    Coat.Book.Close (s.rise x z) (s.rise x y) := by
  intro X
  apply (s.target.A.spread s.w _).le_iff_le.mp
  erw [OrderIso.map_sup, spread_range, spread_range, spread_range]
  have ht := Shot.near s.regular pay h k (s.takes X)
  have g := Sb.op_le_op.mpr ht
  rw [Sb.op_inf,Sb.op_ker,Sb.op_ker,Sb.op_ker] at g
  exact g

lemma generates (s : t.Waist) : s.book.glass.Generates := Probe.generates _ _ _

lemma cogenerates (s : t.Waist) : s.book.glass.Cogenerates := Probe.cogenerates _ _ _

open Coat.Book

abbrev up (s : t.Waist) (x y : s.Slot) : s.book.Thread y x := thread (s.rise x y)

abbrev down (s : t.Waist) (x y : s.Slot) : s.book.Thread y x := thread (s.fall x y)

theorem short (h : x.Adds y z) : Exact (s.up y z) (s.down x y) :=
  (chain h).exact s.generates

theorem via (pos : 0 < s.pay) (pay : s.pay ≤ s.w) (e : x.z = z.z)
    (i : x.Cross y s.pay) (j : y.Cross z s.pay) :
    Via (s.up x z) y := by
  obtain ⟨l,a,b,c⟩ := Shot.prolong s.regular pos pay e i j
  have k := Shot.cross_of_eq e (fun u => (j.le u).trans (i.le u)) s.w
  exact via_tunnel s.generates s.cogenerates (line_rise k)
    (line_rise c) (line_rise b) (line_rise a) (monic b.le) (monic a.le)
    (close pay b.le j) (close pay a.le i)
    (fun X => congrArg Mor.op (Shot.reduce_reduce s.regular a.le k (s.takes X)))

end Waist
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
