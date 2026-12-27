module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Form

/-!
# Wire vocabulary

All marking states of a snake triple. `Run e σ τ`: one-step
wires, including the (co)evaluation wires. For separated blocks,
`Duet.Join` specifies the necessary external comparisons.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

namespace BSD.P4.Snake

variable {T : Theme} {s : Finset ℝ}

/-- Vertex present on board `s`. -/
structure Note (s I : Finset ℝ) (x : ℝ) : Prop where
  mem : x ∈ I
  here : x ∈ s

lemma Note.l {x} (h : Note s T.L x) : Note s T.posLists x :=
  ⟨T.L_pos h.mem,h.here⟩

lemma Note.b {i} (h : Note s T.B i) : Note s T.posLists i :=
  ⟨T.B_pos h.mem,h.here⟩

/-- Marking state on `s`. -/
inductive State (T : Theme) (s : Finset ℝ)
  | vac
  | pos {x} (hx : Note s T.posLists x)
  | neg {a} (ha : Note s T.A a)
  | ba {i a} (hi : Note s T.B i) (ha : Note s T.A a)
  | al {a x} (ha : Note s T.A a) (hx : Note s T.L x)
  | tri {i a x} (hi : Note s T.B i) (ha : Note s T.A a) (hx : Note s T.L x)

/-- Arity. -/
inductive Arity
  | vac | solo | pair | tri
deriving DecidableEq

abbrev State.arity : State T s → Arity
  | .vac => .vac
  | .pos .. | .neg .. => .solo
  | .ba .. | .al .. => .pair
  | .tri .. => .tri

/-- Arity change allowed in a triangle (up to one changing step,
or snake). -/
inductive Bend : Arity → Arity → Arity → Prop
  | first {m n} : Bend m m n
  | second {m n} : Bend m n n
  | snake : Bend .solo .tri .solo

/-- One-step wires. -/
inductive Run : Edge ℝ → State T s → State T s → Prop
  | pos {u v} {hu : Note s T.posLists u} {hv : Note s T.posLists v} (lt : u < v) :
      Run (u,v) (.pos hu) (.pos hv)
  | neg {b a} {hb : Note s T.A b} {ha : Note s T.A a} (lt : a < b) :
      Run (a,b) (.neg hb) (.neg ha)
  | eta {i a} {hi : Note s T.B i} {ha : Note s T.A a} :
      Run (a,i) .vac (.ba hi ha)
  | ev {a x} {ha : Note s T.A a} {hx : Note s T.L x} :
      Run (x,a) (.al ha hx) .vac
  | baB {i a j} {hi : Note s T.B i} {ha : Note s T.A a} {hj : Note s T.B j} (lt : i < j) :
      Run (i,j) (.ba hi ha) (.ba hj ha)
  | baA {i b a} {hi : Note s T.B i} {hb : Note s T.A b} {ha : Note s T.A a} (lt : a < b) :
      Run (a,b) (.ba hi hb) (.ba hi ha)
  | alA {b x a} {hb : Note s T.A b} {hx : Note s T.L x} {ha : Note s T.A a} (lt : a < b) :
      Run (a,b) (.al hb hx) (.al ha hx)
  | alL {a x y} {ha : Note s T.A a} {hx : Note s T.L x} {hy : Note s T.L y} (lt : x < y) :
      Run (x,y) (.al ha hx) (.al ha hy)
  | triB {i a x j} {hi : Note s T.B i} {ha : Note s T.A a}
      {hx : Note s T.L x} {hj : Note s T.B j} (lt : i < j) :
      Run (i,j) (.tri hi ha hx) (.tri hj ha hx)
  | triA {i b x a} {hi : Note s T.B i} {hb : Note s T.A b}
      {hx : Note s T.L x} {ha : Note s T.A a} (lt : a < b) :
      Run (a,b) (.tri hi hb hx) (.tri hi ha hx)
  | triL {i a x y} {hi : Note s T.B i} {ha : Note s T.A a}
      {hx : Note s T.L x} {hy : Note s T.L y} (lt : x < y) :
      Run (x,y) (.tri hi ha hx) (.tri hi ha hy)
  | etaL {x i a} {hx : Note s T.L x} {hi : Note s T.B i} {ha : Note s T.A a} :
      Run (a,i) (.pos hx.l) (.tri hi ha hx)
  | evB {i a x} {hi : Note s T.B i} {ha : Note s T.A a} {hx : Note s T.L x} :
      Run (x,a) (.tri hi ha hx) (.pos hi.b)

namespace Run
variable {e : Edge ℝ} {σ τ : State T s}

/-- Both on the current set of axes and on all axes. -/
lemma places (r : Run e σ τ) : Live s e ∧ Live T.all e := by
  cases r with
  | @pos u v hu hv lt =>
    exact ⟨⟨hu.here,hv.here,lt⟩,⟨T.pos_all hu.mem, T.pos_all hv.mem,lt⟩⟩
  | @neg b a hb ha lt =>
    exact ⟨⟨ha.here,hb.here,lt⟩,⟨T.A_all ha.mem, T.A_all hb.mem,lt⟩⟩
  | @eta i a hi ha =>
    have lt := T.trio.ab ha.mem hi.mem
    exact ⟨⟨ha.here,hi.here,lt⟩,⟨T.A_all ha.mem, T.B_all hi.mem,lt⟩⟩
  | @ev a x ha hx =>
    have lt := T.trio.la hx.mem ha.mem
    exact ⟨⟨hx.here,ha.here,lt⟩,⟨T.L_all hx.mem, T.A_all ha.mem,lt⟩⟩
  | @baB i a j hi ha hj lt =>
    exact ⟨⟨hi.here,hj.here,lt⟩,⟨T.B_all hi.mem, T.B_all hj.mem,lt⟩⟩
  | @baA i b a hi hb ha lt =>
    exact ⟨⟨ha.here,hb.here,lt⟩,⟨T.A_all ha.mem, T.A_all hb.mem,lt⟩⟩
  | @alA b x a hb hx ha lt =>
    exact ⟨⟨ha.here,hb.here,lt⟩,⟨T.A_all ha.mem, T.A_all hb.mem,lt⟩⟩
  | @alL a x y ha hx hy lt =>
    exact ⟨⟨hx.here,hy.here,lt⟩,⟨T.L_all hx.mem, T.L_all hy.mem,lt⟩⟩
  | @triB i a x j hi ha hx hj lt =>
    exact ⟨⟨hi.here,hj.here,lt⟩,⟨T.B_all hi.mem, T.B_all hj.mem,lt⟩⟩
  | @triA i b x a hi hb hx ha lt =>
    exact ⟨⟨ha.here,hb.here,lt⟩,⟨T.A_all ha.mem, T.A_all hb.mem,lt⟩⟩
  | @triL i a x y hi ha hx hy lt =>
    exact ⟨⟨hx.here,hy.here,lt⟩,⟨T.L_all hx.mem, T.L_all hy.mem,lt⟩⟩
  | @etaL x i a hx hi ha =>
    have lt := T.trio.ab ha.mem hi.mem
    exact ⟨⟨ha.here,hi.here,lt⟩,⟨T.A_all ha.mem, T.B_all hi.mem,lt⟩⟩
  | @evB i a x hi ha hx =>
    have lt := T.trio.la hx.mem ha.mem
    exact ⟨⟨hx.here,ha.here,lt⟩,⟨T.L_all hx.mem, T.A_all ha.mem,lt⟩⟩

lemma live (r : Run e σ τ) : Live s e := r.places.1

lemma active (r : Run e σ τ) : Live T.all e := r.places.2

end Run

namespace State

abbrev l {x} (hx : x ∈ T.L) : State T T.L := .pos ⟨T.L_pos hx,hx⟩
abbrev a {y} (hy : y ∈ T.A) : State T T.A := .neg ⟨hy,hy⟩
abbrev b {i} (hi : i ∈ T.B) : State T T.B := .pos ⟨T.B_pos hi,hi⟩

abbrev al' {y x} (hy : y ∈ T.A) (hx : x ∈ T.L) : State T T.AL :=
  .al ⟨hy,T.A_AL hy⟩ ⟨hx,T.L_AL hx⟩

abbrev ba' {i y} (hi : i ∈ T.B) (hy : y ∈ T.A) : State T T.BA :=
  .ba ⟨hi,T.B_BA hi⟩ ⟨hy,T.A_BA hy⟩

abbrev pos' {u} (hu : u ∈ T.posLists) : State T T.all :=
  .pos ⟨hu,T.pos_all hu⟩

abbrev tri' {i y x} (hi : i ∈ T.B) (hy : y ∈ T.A) (hx : x ∈ T.L) : State T T.all :=
  .tri ⟨hi,T.B_all hi⟩ ⟨hy,T.A_all hy⟩ ⟨hx,T.L_all hx⟩

end State

/-- Native block positions for a link. `joint` is the triple block. -/
inductive Voice
  | b | a | l | ba | al | joint

abbrev Voice.axes (p : Voice) (T : Theme) :=
  match p with
  | .b => T.B
  | .a => T.A
  | .l => T.L
  | .ba => T.BA
  | .al => T.AL
  | .joint => T.all

lemma Voice.sub (p : Voice) (T : Theme) : p.axes T ⊆ T.all := by
  cases p
  · exact T.B_all
  · exact T.A_all
  · exact T.L_all
  · exact T.BA_all
  · exact T.AL_all
  · exact Finset.Subset.refl _

/-- Binary split of blocks. `bal`: BA-L, `bal'`: B-AL. -/
inductive Duet
  | ba | al | bal | bal'

namespace Duet

abbrev left : Duet → Voice
  | .ba => .b
  | .al => .a
  | .bal => .ba
  | .bal' => .b

abbrev right : Duet → Voice
  | .ba => .a
  | .al => .l
  | .bal => .l
  | .bal' => .al

abbrev out : Duet → Voice
  | .ba => .ba
  | .al => .al
  | .bal | .bal' => .joint

/-- States externally joined as needed in the snake identity. -/
inductive Join : (p : Duet) → State T (p.left.axes T) → State T (p.right.axes T) →
    State T (p.out.axes T) → Prop
  | ba {i a} (hi : i ∈ T.B) (ha : a ∈ T.A) :
      Join .ba (.b hi) (.a ha) (.ba' hi ha)
  | al {a x} (ha : a ∈ T.A) (hx : x ∈ T.L) :
      Join .al (.a ha) (.l hx) (.al' ha hx)
  | bal {i a x} (hi : i ∈ T.B) (ha : a ∈ T.A) (hx : x ∈ T.L) :
      Join .bal (.ba' hi ha) (.l hx) (.tri' hi ha hx)
  | l {x} (hx : x ∈ T.L) :
      Join .bal .vac (.l hx) (.pos' (T.L_pos hx))
  | bal' {i a x} (hi : i ∈ T.B) (ha : a ∈ T.A) (hx : x ∈ T.L) :
      Join .bal' (.b hi) (.al' ha hx) (.tri' hi ha hx)
  | b {i} (hi : i ∈ T.B) :
      Join .bal' (.b hi) .vac (.pos' (T.B_pos hi))

variable (p : Duet) (T)

lemma ahead : Ahead (p.right.axes T) (p.left.axes T) := by
  cases p
  · exact T.trio.ab
  · exact T.trio.la
  · exact T.trio.la.union_right T.trio.lb
  · exact T.trio.lb.union_left T.trio.ab

lemma disjoint : Disjoint (p.left.axes T) (p.right.axes T) :=
  (p.ahead T).disjoint.symm

lemma axes_out : p.out.axes T = p.right.axes T ∪ p.left.axes T := by
  cases p
  · rfl
  · rfl
  · exact Finset.union_assoc ..
  · rfl

lemma left_out : p.left.axes T ⊆ p.out.axes T := by
  rw [axes_out]
  exact Finset.subset_union_right

lemma right_out : p.right.axes T ⊆ p.out.axes T := by
  rw [axes_out]
  exact Finset.subset_union_left

end Duet
end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
