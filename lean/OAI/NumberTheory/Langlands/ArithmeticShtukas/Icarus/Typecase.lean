module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Spring
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Hem
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Form
public import OAI.NumberTheory.Langlands.LatticeModifications.Costume.Issuer

/-!
# Asset tickets for static navigation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open Filter LatticeModifications
open scoped Ac

open PIT Supply Cart

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script}
variable {x : Costume E S} {X Y : K} {T : Tray} {r : S.Record} {g : Grade}

structure Clasp (x : Costume E S) (X : K) (y : x.B.N) where
  frame : x.wire.Frame X y
  clear {d : ink x} : Still x d → lit x d frame.iso

abbrev Clasp.tab {y} (c : Clasp x X y) : Tab x X := ⟨_,c.frame,c.clear⟩
abbrev Tab.clasp (a : Tab x X) : Clasp x X a.aux := ⟨a.frame,a.clear⟩

lemma Chrome.smul [QLinear K] {j : x.Jacket r T} {a : Tab x X} {b : Tab x Y}
    {f : Tile E T g X Y} {m} (p : Chrome j a b f m) (q : ℚ) :
    Chrome j a b (q • f) (q • m) := by
  unfold Chrome Coat.Rep at *
  let l : a.Gear b r g →+ _ :=
    ⟨⟨fun m => m.push j.coat.i, Car.push_zero _⟩, fun _ _ => Car.push_add ..⟩
  let u : a.Cart b T g →+ _ :=
    ⟨⟨fun m => m.push j.coat.π, Car.push_zero _⟩, fun _ _ => Car.push_add ..⟩
  let v : Tile E T g X Y →+ a.Cart b T g :=
    ⟨⟨a.stamp b, Tab.mzero ..⟩, fun f g => Tab.madd _ _ f.arr g.arr⟩
  change l _ = u (v _)
  rw [map_rat_smul, map_rat_smul, map_rat_smul]
  exact congrArg _ p

namespace Press
variable (E) (T)

abbrev cash (A : Tokens) := E.src (E.currency T A)

def asset : Asset → K
  | .unit => tUnit _
  | .aux v => E.aux v
  | .coin A => (cash E T A).carrier
  | .mul a b => asset a ⊗ₒ asset b

abbrev row (d : Diagram) : Pattern K :=
  ⟨d.idx,fun t => ⟨d.g t,asset E T (d.a t)⟩⟩

variable {P : Set Tokens}

def eval [QLinear K] {a b} {g} (f : Form P g a b) :
    Tile E T g (asset E T a) (asset E T b) :=
  match f with
  | .coin A _ => wheel (cash E T A)
  | .id _ => Car.pure _ _ (aid _)
  | .zero => 0
  | .add f h => eval f + eval h
  | .smul q f => q • eval f
  | .seq f h e => (eval f).thenTo (eval h) e
  | .wl _ f => (eval f).whiskL _
  | .wr f _ => (eval f).whiskR _

abbrev engrave [QLinear K] {d d'} (f : Sketch P d d') :
    Engraving E T (row E T d) (row E T d') :=
  fun t s => eval E T (f t s)

variable {E} (x r)

/-- Issuer expanded to the proposed tray. -/
def smith : Smith (B := x.B) (x.gear r) where
  aux := (x.issuer r).aux
  coin A := spark x r (cash E T A)

lemma smith_eq (h : r.tray = T) : smith x T r = x.issuer r := by
  subst T
  unfold smith Costume.issuer
  congr 1
  funext A
  unfold spark Costume.issue
  rw [Costume.billAt, dite_eq_left rfl]
  rfl

def typecase : ∀ a, Clasp x (asset E T a) ((smith x T r).obj a)
  | .unit => (Tab.one x).clasp
  | .aux _ | .coin _ => (Tab.pure x _).clasp
  | .mul a b => ((typecase a).tab.pair (typecase b).tab).clasp

abbrev tag (a) := (typecase x T r a).tab

abbrev rowTicket (d : Diagram) : Ticket x (row E T d) :=
  ⟨fun t => tag x T r (d.a t)⟩

variable [QLinear K]
variable {x r T}

structure Cut (x : Costume E S) (r : S.Record) (T : Tray) : Prop where
  ready : x.Ready
  on : E.On
  sound : r.Sound
  tray : r.tray = T

def Plain (T : Tray) (P : Set Tokens) := ∀ A ∈ P, A ⊆ T.kit.tokens ∧ A.Plain

variable [JacketKit] [Dust.ChartKit]

namespace Cut
variable (h : Cut x r T) (j : x.Jacket r T) (v : Plain T P)
include h v

lemma gilt {a b} (f : Form P g a b) :
    Chrome j (tag x T r a) (tag x T r b) (eval E T f) ((smith x T r).eval f) := by
  induction f with
  | coin A hv =>
      rw [eval, Smith.eval]
      exact Chrome.spark (cash E T A) h.on h.ready h.sound h.tray j (v A hv).1 (v A hv).2
  | id a =>
      rw [eval, Smith.eval]
      have := Chrome.idle j (tag x T r a) (tag x T r a) (aid _)
      rw [Tab.mid] at this
      exact this
  | zero =>
      rw [eval, Smith.eval]
      exact Chrome.zero ..
  | add _ _ i k =>
      rw [eval, Smith.eval]
      exact i.add k
  | smul _ _ i =>
      rw [eval, Smith.eval]
      exact i.smul _
  | seq _ _ _ i k =>
      rw [eval, Smith.eval]
      exact i.thenTo k _
  | wl c _ i =>
      rw [eval, Smith.eval]
      exact i.whiskL (tag x T r c)
  | wr _ c i =>
      rw [eval, Smith.eval]
      exact i.whiskR (tag x T r c)

lemma engrave {d d'} (f : Sketch P d d') :
    Match j (rowTicket x T r d) (rowTicket x T r d')
      (Press.engrave E T f) ((smith x T r).paint f) :=
  fun _ _ => h.gilt j v _

end Cut

end Press

namespace Press
variable {S' : Script} {y : Costume E S'} {r' : S'.Record}

lemma agrees (a : Asset) :
    (tag x T r a).Ditto (tag y T r' a) := by
  induction a with
  | unit => exact .one
  | aux _ | coin _ => exact .pure _
  | mul _ _ i k => exact .pair i k

lemma agreesRow (d : Diagram) :
    (rowTicket x T r d).Ditto (rowTicket y T r' d) :=
  fun _ => agrees _

lemma rowPkt (h : r.tray = T) (d : Diagram) :
    (rowTicket x T r d).pkt = d.obj (x.issuer r) := by
  rw [← smith_eq x T r h]
  rfl

end Press

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus
