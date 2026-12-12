import OAI.Geometry.Skein.Lee.OrientedDiagrams

/-!
A program records cups, caps and crossings on selected strands. Color paths and the unchanged
spectator colors recover the generators of the full tangle word.
-/

namespace OAI.Geometry.Skein.LeePhase

abbrev Bit := Bool

abbrev ColorList := List Bit

def colorLists : ℕ → List ColorList
| 0 => [[]]
| n+1 => (colorLists n).flatMap fun v=>[false::v,true::v]
theorem mem_colorLists {l : ColorList} {i : ℕ} : l ∈ colorLists i ↔ l.length = i := by
 induction i generalizing l with
 | zero => simp [colorLists, List.length_eq_zero_iff]
 | succ i h => cases l with
     | nil => simp [colorLists]
     | cons a t => cases a <;> simp [colorLists,h]

inductive OpKind | cup | cap | cross (e:Bit) deriving Inhabited, DecidableEq, Repr

structure Op where
  kind : OpKind
  position : Nat
  deriving Inhabited, DecidableEq, Repr

abbrev Program := List Op

def cupOp (i : ℕ) : Op := ⟨.cup, i⟩

def crossOp (i : ℕ) (e : Bool) : Op := ⟨.cross e, i⟩

def capOp (i : ℕ) : Op := ⟨.cap, i⟩

def insertPair (w : ColorList) (p : ℕ) (b : Bit) := w.take p ++ [b, b] ++ w.drop p

def transitions (o:Op) (w:ColorList) : List (Bit × ColorList) := match o.kind with
 | .cup => [false,true].map (fun z=> (false,insertPair w o.position z))
 | .cap => if w[o.position]?.getD false == w[o.position+1]?.getD false then [(false,w.take o.position++ w.drop (o.position+2))] else []
 | .cross e =>
    let v := [false, true].map fun z => (!e, (w.take o.position ++ [z, z]) ++ w.drop (o.position+2))
    (e, w)::(if w[o.position]?.getD false == w[o.position+1]?.getD false then v else [])

structure ColorPath where
  input : ColorList
  steps : List (Bit × ColorList)
  deriving Inhabited, DecidableEq, Repr

abbrev ResolutionBits := List Bit

def outputColors (x : ColorPath) := (x.steps.getLast?.map (·.2)).getD x.input

def resolutionBits (x : ColorPath) : ResolutionBits := x.steps.map (·.1)

def tails : Program → ColorList → List (List (Bit × ColorList))
| [],_ =>[[]]
| a::q,v => (transitions a v).flatMap fun k => (tails q k.2).map (k::·)
def colorPaths (q : Program) (n : ℕ) : List ColorPath :=
  (colorLists n).flatMap (fun l => (tails q l).map (ColorPath.mk l))

lemma mem_colorPaths {q : Program} {v : ColorPath} {n : ℕ} :
    v ∈ colorPaths q n ↔ v.input ∈ colorLists n ∧ v.steps ∈ tails q v.input := by
  cases v; simp [colorPaths]

lemma outputColors_cons (r : Bit × ColorList) (k : ColorList) (v) :
    outputColors ⟨k, r::v⟩ = outputColors ⟨r.2, v⟩ := by
  cases v<;>rfl

abbrev sameBoundary (k l : ColorPath) :=
  decide (k.input = l.input ∧ outputColors k = outputColors l)

structure GaussianCoeff where
  re : ℤ
  im : ℤ
  deriving Inhabited, DecidableEq

namespace GaussianCoeff

instance : Zero GaussianCoeff := ⟨0, 0⟩

instance : Add GaussianCoeff := ⟨fun x y => ⟨x.re+y.re, x.im+y.im⟩⟩

instance : Mul GaussianCoeff := ⟨fun x y => ⟨x.re*y.re-x.im*y.im, x.im*y.re+x.re*y.im⟩⟩

def iPow (i : ℕ) : GaussianCoeff :=
  if i%4 = 0 then ⟨1, 0⟩ else if i%4 = 1 then ⟨0, 1⟩ else if i%4 = 2 then ⟨-1, 0⟩ else ⟨0, -1⟩

noncomputable def toComplex (x : GaussianCoeff) : ℂ := x.re+(x.im : ℂ)*Complex.I

@[simp] lemma toComplex_zero : toComplex 0 = 0 := by
  rw [toComplex]; change ((0 : ℤ) : ℂ)+((0 : ℤ) : ℂ)*_ = 0; simp

@[simp] lemma toComplex_add (x y : GaussianCoeff) : toComplex (x+y) = toComplex x+toComplex y := by
  unfold toComplex; change ((x.re+y.re : ℤ) : ℂ)+((x.im+y.im : ℤ) : ℂ)*_ = _; push_cast; ring

@[simp] lemma toComplex_mul (x y : GaussianCoeff) : toComplex (x*y) = toComplex x*toComplex y := by
 unfold toComplex; change ((x.re*y.re-x.im*y.im : ℤ) : ℂ)+((x.im*y.re+x.re*y.im : ℤ) : ℂ)*_ = _; push_cast; linear_combination -(x.im : ℂ)*(y.im : ℂ) * Complex.I_mul_I

lemma I_pow_four : Complex.I ^ (4 : ℕ) = 1 := by norm_num [pow_succ]

lemma I_pow_mod_four (i : ℕ) : Complex.I^i = Complex.I^(i%4) := by
 conv_lhs => rw [← Nat.mod_add_div i 4, pow_add, pow_mul, I_pow_four]
 simp

lemma toComplex_iPow (i : ℕ) : toComplex (iPow i) = Complex.I ^ i := by
 rw [I_pow_mod_four]
 have : i%4=0 ∨ i%4=1 ∨ i%4=2 ∨ i%4=3 := by omega
 rcases this with e|e|e|e<;>simp [iPow,e,toComplex,pow_succ]

end GaussianCoeff

end OAI.Geometry.Skein.LeePhase

namespace OAI.Geometry.Skein.LeePhase

open Lee Lee.Complexes Lee.Complexes.Matching Lee.Complexes.GradedSum Lee.Complexes.ChainComplex
  Lee.Tangle Lee.Tangle.Boundary Lee.Diagram Lee.Diagram.Position
open scoped Classical
open Equiv List Finset Function
noncomputable section
variable {n m k l : ℕ} {i j : ℕ} {Y : Type}

structure StrandEmbedding (m n : ℕ) (Y : Type) where
 equiv : Fin m ⊕ Y ≃ Fin n
 strictMono : StrictMono (equiv ∘ Sum.inl)

namespace StrandEmbedding
variable (p : StrandEmbedding m n Y) (q : StrandEmbedding i n Y)

abbrev core (x : Fin m) := p.equiv (.inl x)

abbrev spectator (x : Y) := p.equiv (.inr x)

variable {G : Type*}

lemma core_or_spectator (i:Fin n) : (∃x, i=p.core x) ∨ ∃ y,i=p.spectator y:= by obtain ⟨x|y,rfl⟩:=p.equiv.surjective i;exacts [.inl ⟨x,rfl⟩,.inr ⟨y,rfl⟩]

def restrictCore (x : Fin n→G) : List G := ofFn (x∘p.core)

abbrev restrictSpectators (x : Fin n→G) : Y→G := x∘p.spectator

lemma restrictCore_eq_iff {g h : Fin n→G} :
    restrictCore p g = restrictCore p h ↔ g∘p.core = h∘p.core :=
  ofFn_injective.eq_iff

lemma restrictions_eq_iff {g h : Fin n→G} :
    restrictCore p g = restrictCore p h ∧ restrictSpectators p g = restrictSpectators p h ↔ g = h :=
 ⟨fun ⟨u,v⟩=> funext fun i=> by obtain (⟨j,rfl⟩|⟨y,rfl⟩):=core_or_spectator p i;exacts [congrFun ((restrictCore_eq_iff p).mp u) j,congrFun v y],fun e=>e ▸ ⟨rfl,rfl⟩⟩

lemma length_restrictCore (x : Fin n→G) : (restrictCore p x).length = m := length_ofFn

lemma getElem?_restrictCore (x : Fin n→G) (i : Fin m) :
    (restrictCore p x)[i.val]? = some (x (p.core i)) := by
  rw [getElem?_eq_getElem (by rw [length_restrictCore]; exact i.isLt)]; simp only [restrictCore, List.getElem_ofFn, Function.comp_apply, Fin.eta]

lemma exists_extension (x : List G) (h : x.length = m) (y : Y→G) :
    ∃k : Fin n→G, restrictCore p k = x ∧ restrictSpectators p k = y := by
 rw [← ofFn_get x];
 let f : Fin m→G := x.get ∘ (finCongr h).symm; let g := Sum.elim f y
 refine ⟨g∘p.equiv.symm, ?_, funext fun i => congrArg g (p.equiv.symm_apply_apply (.inr i))⟩
 unfold restrictCore
 cases h
 apply congrArg ofFn
 funext i; exact congrArg g (p.equiv.symm_apply_apply (.inl i))

end StrandEmbedding

private lemma skip_of_lt (i : Position m) (a : Fin m) (h : a.val < i.val) :
    i.skipPair a = ⟨a.val, by omega⟩ :=
  Fin.ext (ite_eq_left h)

private lemma skip_of_ge (i : Position m) (a : Fin m) (h : i.val ≤ a.val) :
    i.skipPair a = ⟨a.val+2, by omega⟩ :=
  Fin.ext (ite_eq_right (not_lt.mpr h))

lemma ofFn_insertPair (i : Position m) (a : Fin m→Bool) (b : Bit) :
    ofFn (Position.extendColoring i a b) = insertPair (ofFn a) i.val b := by
 unfold insertPair
 have H : (ofFn a).length = m := length_ofFn
 have t:i.val ≤ m:=by omega
 have l: ((ofFn a).take i.val).length=i.val := by simp [t,H]
 suffices Q :
     ∀ x : Fin (m+2), getElem? (ofFn (Position.extendColoring i a b)) x.val = getElem? _ x.val from
   List.ext_getElem? fun k => if h : k < m+2 then Q ⟨k, h⟩ else by
    rw [getElem?_eq_none (by simp;omega), getElem?_eq_none];simp [t, H];omega
 intro x; rw [getElem?_eq_getElem (by rw [length_ofFn]; exact x.isLt), List.getElem_ofFn, Fin.eta]
 obtain rfl|rfl|⟨x,rfl⟩:= Position.cover i x
 · rw [add_top, show (top i).val = i.val from rfl, getElem?_append_left, getElem?_append_right] <;> simp [t]
 · rw [add_bot, show (bot i).val = i.val+1 from rfl, getElem?_append_left, getElem?_append_right] <;> simp [t]
 rw [add_go]; by_cases Y : x.val < i.val
 · rw [skip_of_lt i x Y]; dsimp only
   rw [getElem?_append_left (by simp [l];omega), getElem?_append_left (by rw [l]; omega), getElem?_take]
   simp [Y]
 rw [skip_of_ge i x (not_lt.mp Y)]; dsimp only
 rw [getElem?_append_right (by simp [l];omega)]
 have y:i.val+(x.val+2-(((ofFn a).take i.val)++ [b,b]).length)=x.val:= by simp [l]; omega
 rw [getElem?_drop, y];simp

lemma take_insertPair (i : Position m) (a : Fin m→Bool) (b : Bit) :
    (ofFn (Position.extendColoring i a b)).take i.val = (ofFn a).take i.val := by
 rw [ofFn_insertPair]; unfold insertPair
 have l: ((ofFn a).take i.val).length=i.val := by simp [min_eq_left (show i.val≤m by omega)]
 conv_lhs => arg 1; rw [← l]
 rw [append_assoc, List.take_left]

lemma drop_insertPair (i : Position m) (a : Fin m→Bool) (b : Bit) :
    (ofFn (Position.extendColoring i a b)).drop (i.val+2) = (ofFn a).drop i.val := by
 rw [ofFn_insertPair]; unfold insertPair
 have l: (((ofFn a).take i.val)++ [b,b]).length=i.val+2:= by simp [min_eq_left (show i.val≤m by omega)]
 conv_lhs => arg 1;rw [←l]
 rw [drop_left]

end

end OAI.Geometry.Skein.LeePhase

namespace OAI.Geometry.Skein.LeePhase

open Lee Lee.Complexes Lee.Complexes.Matching Lee.Complexes.GradedSum Lee.Complexes.ChainComplex
  Lee.Tangle Lee.Tangle.Boundary Lee.Diagram Lee.Diagram.Position
open scoped Classical
open Equiv List Function
noncomputable section
variable {n m k l : ℕ} {i j : ℕ} {Y G : Type}
section
variable (i : Position m)

lemma mem_cup_transitions (s : Fin m→Bool) (t : Bit) (v : ColorList) :
    (t, v) ∈ transitions (cupOp i.val) (ofFn s) ↔ t = false ∧ ∃z,
      ofFn (Position.extendColoring i s z) = v := by
 simp only [transitions, cupOp, mem_map, mem_cons, Prod.mk.injEq]
 constructor
 · rintro ⟨x, _, a, b⟩; exact ⟨a.symm, x, (ofFn_insertPair ..).trans b⟩
 rintro ⟨rfl, x, b⟩
 exact ⟨x, (by cases x <;> simp), rfl, (ofFn_insertPair ..).symm.trans b⟩

lemma getD_ofFn (s : Fin m→G) (x : Fin m) (v) : ((ofFn s)[x.val]?.getD v) = s x := by
 rw [getElem?_eq_getElem (by simp), List.getElem_ofFn]; rfl

lemma mem_cap_transitions (s : Fin (m+2)→Bool) (t : Bit) (v : ColorList) :
    (t, v) ∈ transitions (capOp i.val) (ofFn s) ↔ t = false ∧ s (top i) = s (bot i) ∧ v =
      ofFn (s ∘ i.skipPair) := by
 unfold transitions capOp; dsimp only
 erw [getD_ofFn (x := top i), getD_ofFn (x := bot i)]; simp only [beq_iff_eq]; by_cases h : s (top i) = s (bot i)
 · have g (s₀ : Fin m→Bool)(t0 : Bit) :
      (ofFn (Position.extendColoring i s₀ t0)).take i.val++ (ofFn (Position.extendColoring i s₀ t0)).drop (i.val+2)=ofFn s₀:= by rw [take_insertPair,drop_insertPair,take_append_drop]
   rw [ite_eq_left h]
   conv_lhs => rw [Diagram.exists_add i h]
   rw [g]; simp [h]
 simp [h]

lemma mem_cross_transitions (e : Bool) (s : Fin (m+2)→Bool) (t : Bit) (v : ColorList) :
    (t, v) ∈ transitions (crossOp i.val e) (ofFn s) ↔
 (t = e ∧ v = ofFn s) ∨ (t = (!e) ∧ s (top i) = s (bot i) ∧ ∃ z,
     ofFn (Position.extendColoring i (s∘Position.skipPair i) z) = v) := by
 unfold transitions crossOp; dsimp only
 erw [getD_ofFn (x := top i), getD_ofFn (x := bot i), List.mem_cons, Prod.mk.injEq]; simp only [beq_iff_eq]; apply or_congr Iff.rfl
 by_cases h : s (top i) = s (bot i)
 · rw [ite_eq_left h];
   have s0 := Diagram.exists_add i h
   have l:(ofFn s).take i.val=(ofFn (s ∘ Position.skipPair i)).take i.val := by nth_rw 1 [s0]; rw [take_insertPair]
   have r:(ofFn s).drop (i.val+2)=(ofFn (s ∘ Position.skipPair i)).drop i.val := by nth_rw 1 [s0]; rw [drop_insertPair]
   rw [l, r]
   simp only [h, true_and, ofFn_insertPair, mem_map, Prod.mk.injEq]
   constructor
   · rintro ⟨v, w, k, x⟩; exact ⟨k.symm, v, x⟩
   rintro ⟨k, x, e⟩; exact ⟨x, by cases x<;>simp, k.symm, e⟩
 simp [h]

end

structure InsertsPair {i k : ℕ} (g : Position i) (f : Position k)
   (u : StrandEmbedding i k Y)(v : StrandEmbedding (i+2) (k+2) Y) : Prop where
   mapFirst : v.core (top g) = top f
   mapSecond : v.core (bot g) = bot f
   mapSkip (x) : v.core (Position.skipPair g x) = Position.skipPair f (u.core x)
   mapSpectator (w : Y) : v.spectator w = Position.skipPair f (u.spectator w)

structure MarksPair (i : Position m) (f : Position k) (v : StrandEmbedding (m+2) (k+2) Y) :
    Prop where
   mapFirst : v.core (top i) = top f
   mapSecond : v.core (bot i) = bot f

namespace InsertsPair
variable {p : StrandEmbedding m k Y} {b : StrandEmbedding (m+2) (k+2) Y} {u : Position m}
  {v : Position k} (t : InsertsPair u v p b) (x : Fin (k+2)→G)
include t
lemma core_comp_skip : x ∘ Position.skipPair v ∘ p.core = x∘b.core ∘ Position.skipPair u :=
  funext fun i => congrArg x (t.mapSkip i).symm

lemma restrictSpectators_skip :
    p.restrictSpectators (x∘Position.skipPair v) = b.restrictSpectators x :=
  funext fun i => congrArg x (t.mapSpectator i).symm

lemma restrictCore_insert (s : Fin k→Bool) (Q : Bit) :
    Position.extendColoring v s Q ∘ b.core = Position.extendColoring u (s∘p.core) Q := by
 ext i
 obtain rfl|rfl|⟨x,rfl⟩:= Position.cover u i
 · exact (congrArg (Position.extendColoring v s Q) t.mapFirst).trans
     ((Position.add_top ..).trans (Position.add_top ..).symm)
 · exact (congrArg (Position.extendColoring v s Q) t.mapSecond).trans
     ((Position.add_bot ..).trans (Position.add_bot ..).symm)
 exact (congrArg (Position.extendColoring v s Q) (t.mapSkip x)).trans
   ((Position.add_go ..).trans (Position.add_go u (s∘p.core) Q x).symm)

end InsertsPair
namespace MarksPair
variable {p : StrandEmbedding (m+2) (k+2) Y} {u : Position m} {v : Position k} (t : MarksPair u v p)
include t
lemma spectator_avoids_pair (s : Y) :
    p.spectator s ≠ Position.top v ∧ p.spectator s ≠ Position.bot v := by
  rw [← t.mapFirst, ← t.mapSecond]; exact ⟨p.equiv.injective.ne (by simp), p.equiv.injective.ne (by simp)⟩

lemma other_core_avoids_pair (w : Fin m) :
    p.core (Position.skipPair u w) ≠ Position.top v ∧ p.core (Position.skipPair u w) ≠
      Position.bot v := by
  rw [← t.mapFirst, ←t.mapSecond]; exact ⟨p.equiv.injective.ne (Sum.inl_injective.ne (Position.not_top u w)), p.equiv.injective.ne (Sum.inl_injective.ne (Position.not_bot u w))⟩

omit t in
lemma exists_skip {x} (s : x ≠ Position.top v) (w : x ≠ Position.bot v) :
    ∃ y, x = Position.skipPair v y :=
  ((Position.cover v x).resolve_left s).resolve_left w

lemma restrictSpectators_replace (s : Fin (k+2)→Bool) (Q : Bit) :
   Position.extendColoring v (s ∘ Position.skipPair v) Q ∘ p.spectator = s ∘ p.spectator := by
 ext i; obtain ⟨x, h⟩ := exists_skip (t.spectator_avoids_pair i).1 (t.spectator_avoids_pair i).2
 simp [h]

lemma restrictCore_replace (s : Fin (k+2)→Bool) (Q : Bit) :
 Position.extendColoring v (s ∘ Position.skipPair v) Q ∘ p.core = Position.extendColoring u
   (s∘p.core ∘ Position.skipPair u) Q := by
 ext i; obtain rfl|rfl|⟨x,rfl⟩:= Position.cover u i
 · simp [t.mapFirst]
 · simp [t.mapSecond]
 obtain ⟨x, H⟩ := exists_skip (t.other_core_avoids_pair x).1 (t.other_core_avoids_pair x).2
 simp [H]

end MarksPair

end

end OAI.Geometry.Skein.LeePhase

namespace OAI.Geometry.Skein.LeePhase

open Function List

open Lee Lee.Complexes Lee.Complexes.GradedSum Lee.Tangle Lee.Tangle.Boundary Lee.Diagram
  Lee.Diagram.Position Lee.Complexes.ChainComplex
open Lee.BasedTangle hiding identityResolution
open scoped Matrix Classical
noncomputable section
variable {m n k l : ℕ} {Y G : Type}

abbrev strandColors (c : (boundary n).Points→G) : Fin n→G := c∘(endpointEquiv n).symm

abbrev leftColors {A B : OrientedBoundary} (w : BasedComplex A.basedBoundary B.basedBoundary)
    (s : BasedTangle.State w.complex) :
    Fin A.n→Bool :=
  strandColors (BasedTangle.leftColors s)

abbrev rightColors {A B : OrientedBoundary} (w : BasedComplex A.basedBoundary B.basedBoundary)
    (s : BasedTangle.State w.complex) :
    Fin B.n→Bool :=
  strandColors (BasedTangle.rightColors s)

variable {A B : OrientedBoundary}

def resolutionBit {A B} : (s : Step A B)→s.basedComplex.complex.gradedSum.Vertex→ Bit
| .cap ..,_ => false
| .cup ..,_ => false
| .cross ..,f => f
abbrev pointBit (s : Step A B) (x : BasedTangle.State s.basedComplex.complex) := resolutionBit s x.1

inductive RestrictedStep {Y : Type} :
    {m n : ℕ}→{A B : OrientedBoundary}→ StrandEmbedding m A.n Y → StrandEmbedding n B.n Y →
      Step A B→ Op → Type where
 | cup {m n:ℕ} {i:Position m}{v:Position n} {p:StrandEmbedding m n Y}{q:StrandEmbedding (m+2) (n+2) Y}{x y h}
    (t : InsertsPair i v p q) : RestrictedStep p q (.cup v x y h) (cupOp i.val)
 | cap {m n:ℕ} {i:Position m}{v:Position n} {p:StrandEmbedding m n Y}{q:StrandEmbedding (m+2) (n+2) Y}{x y h} (t:InsertsPair i v p q): RestrictedStep q p (.cap v x y h) (capOp i.val)
 | cross {m n:ℕ} {i:Position m}{v:Position n} {p:StrandEmbedding (m+2) (n+2) Y}{x y h}{e:Bit}(t:MarksPair i v p):RestrictedStep p p (.cross v e x y h) (crossOp i.val e)

variable (i : Position n)

private lemma cup_colors (s : BasedTangle.State (Cup i)) :
    Position.extendColoring i (Diagram.sourceColors s.snd) (Diagram.targetColors s.snd (top i)) =
      Diagram.targetColors s.snd := by
 have H := counts_pos_of_state (x := Diagram.cupResolution i) s.snd
 rw [counts_cup, cupMatrix_apply] at H
 split_ifs at H with h
 · obtain ⟨x, j⟩ := h
   rw [← j, Position.add_top]
 omega

private lemma cap_colors (s : BasedTangle.State (Cap i)) :
    Position.extendColoring i (Diagram.targetColors s.snd) (Diagram.sourceColors s.snd (top i)) =
      Diagram.sourceColors s.snd := by
 have H := counts_pos_of_state (x := Diagram.capResolution i) s.snd
 rw [counts_cap, Diagram.capMatrix, Matrix.transpose_apply, cupMatrix_apply] at H
 split_ifs at H with h
 · obtain ⟨x, j⟩ := h
   rw [← j, Position.add_top]
 omega

private lemma cross_colors (e : Bit) (k : ℤ) (s : BasedTangle.State (shiftedCrossing i e k)) :
    (s.fst = e ∧ Diagram.targetColors s.snd = Diagram.sourceColors s.snd) ∨ s.fst = (!e) ∧
      Diagram.sourceColors s.snd (top i) = Diagram.sourceColors s.snd (bot i) ∧ ∃ z,
      Position.extendColoring i (Diagram.sourceColors s.snd ∘ i.skipPair) z =
      Diagram.targetColors s.snd := by
 have k := counts_pos_of_state (x := crossingResolution i e s.fst) s.snd
 erw [counts_crossingResolution] at k
 split_ifs at k with p
 · rw [Matrix.one_apply] at k; split at k
   · exact .inl ⟨p.symm, Eq.symm ‹_›⟩
   omega
 obtain ⟨a, b, c⟩ := (turnbackMatrix_pos_iff ..).mp k
 exact Or.inr ⟨(by cases e<;>set_option backward.isDefEq.respectTransparency false in simp_all), a, _, (Eq.trans (congrArg (fun v => Position.extendColoring i v (Diagram.targetColors s.snd (top i))) c) (exists_add i b).symm)⟩

namespace RestrictedStep
variable {p : StrandEmbedding m A.n Y} {q : StrandEmbedding k B.n Y} {V : Step A B} {a : Op}
variable (o : RestrictedStep p q V a)

include o in
lemma transition (d : BasedTangle.State V.basedComplex.complex) :
    (pointBit V d, q.restrictCore (LeePhase.rightColors V.basedComplex d)) ∈
      transitions a (p.restrictCore (LeePhase.leftColors V.basedComplex d)) ∧
      p.restrictSpectators (LeePhase.leftColors V.basedComplex d) = q.restrictSpectators
      (LeePhase.rightColors V.basedComplex d) := by
 cases o with
 | @cup m n i v p q X Y h t =>
   change (false, q.restrictCore (Diagram.targetColors d.snd)) ∈ _ ∧ p.restrictSpectators
     (Diagram.sourceColors d.snd) = q.restrictSpectators (Diagram.targetColors d.snd)
   let y := Diagram.targetColors d.snd (top v); have e := cup_colors v d
   constructor
   · apply (mem_cup_transitions ..).mpr; refine ⟨rfl, y, ?_⟩
     erw [← t.restrictCore_insert (Diagram.sourceColors d.snd), StrandEmbedding.restrictCore,
         show Position.extendColoring v (Diagram.sourceColors d.snd) y =
         Diagram.targetColors d.snd from e]
   refine (Eq.trans ?_ (t.restrictSpectators_skip (Diagram.targetColors d.snd)))
   apply congrArg; funext x
   exact ((Position.add_go v _ y _).symm.trans (congrFun e _))
 | @cap m n i v p q X Y h t =>
   let s := Diagram.sourceColors d.snd; let x := Diagram.targetColors d.snd; let y := s (top v); have E : Position.extendColoring v x y = s := cap_colors v d
   have K := congrArg (fun u => u∘q.core) E; rw [t.restrictCore_insert] at K
   change (false, p.restrictCore x) ∈ transitions (capOp _) (q.restrictCore s) ∧
     q.restrictSpectators s = p.restrictSpectators x
   constructor
   · apply (mem_cap_transitions ..).mpr; rw [← K]
     refine ⟨rfl, ?_, ?_⟩
     · rw [Position.add_top, Position.add_bot]
     exact congrArg ofFn (funext (fun _ => Eq.symm (Position.add_go ..)))
   rw [← t.restrictSpectators_skip s]; apply congrArg; funext k; exact ((congrFun (Eq.symm E) _).trans (Position.add_go ..))
 | @cross m n i v p X Y h e t =>
   let y := Diagram.targetColors d.snd; let x := Diagram.sourceColors d.snd
   change (d.fst, p.restrictCore y) ∈ transitions (crossOp ..) (p.restrictCore x) ∧
     p.restrictSpectators x = p.restrictSpectators y
   rcases cross_colors v e _ d with ⟨f,g⟩|⟨f,j,k,w⟩
   · have G : y = x := g; rw [G];exact ⟨(mem_cross_transitions ..).mpr (Or.inl ⟨f, rfl⟩), rfl⟩
   change Position.extendColoring v (x ∘ _) k = y at w
   rw [←w]
   refine ⟨(mem_cross_transitions ..).mpr (.inr ⟨f, (congrArg x t.mapFirst).trans
           (j.trans (congrArg x t.mapSecond).symm), k, ?_⟩),
       (t.restrictSpectators_replace x k).symm⟩
   exact congrArg ofFn (Eq.symm (t.restrictCore_replace x k))

private lemma exists_cup_point (i : Position n) (x : Fin n→Bit) (z : Bit) :
    ∃ s : BasedTangle.State (Cup i), Diagram.sourceColors s.snd = x ∧ Diagram.targetColors s.snd =
      Position.extendColoring i x z := by
 obtain ⟨⟨s, w, b⟩⟩ := counts_pos_iff.mp (show 0 < counts (Diagram.cupResolution i) x (Position.extendColoring i x z) by rw [counts_cup, cupMatrix_apply, ite_eq_left ⟨z, rfl⟩]; norm_num); exact ⟨⟨(), s⟩, w, b⟩

private lemma exists_cap_point (i : Position n) (x : Fin (n+2)→Bit) (h : x (top i) = x (bot i)) :
    ∃ s : BasedTangle.State (Cap i), Diagram.sourceColors s.snd = x ∧ Diagram.targetColors s.snd =
      x ∘ Position.skipPair i := by
 obtain ⟨⟨s, w, b⟩⟩ := counts_pos_iff.mp (show 0 < counts (Diagram.capResolution i) x (x∘ Position.skipPair i) by rw [counts_cap, Diagram.capMatrix, Matrix.transpose_apply, cupMatrix_apply, ite_eq_left ⟨_, (exists_add i h).symm⟩]; norm_num); exact ⟨⟨(), s⟩, w, b⟩

include o in
lemma exists_point (x : Fin A.n→Bit) (z : Bit) (v : ColorList)
    (t : (z, v) ∈ transitions a (p.restrictCore x)) :
    ∃s : BasedTangle.State V.basedComplex.complex, LeePhase.leftColors V.basedComplex s = x ∧
      pointBit V s = z ∧ q.restrictCore (LeePhase.rightColors V.basedComplex s) = v := by
 cases o with
 | @cup m n i v' p q X Y h e =>
    obtain ⟨rfl, Q, u⟩ := (mem_cup_transitions ..).mp t
    obtain ⟨s, k, l⟩ := exists_cup_point v' x Q
    refine ⟨s, k, rfl, ?_⟩
    change List.ofFn (Diagram.targetColors s.snd ∘ _) = v
    rw [l, e.restrictCore_insert]; exact u
 | @cap m n i v' p q X Y h e =>
    obtain ⟨rfl, u, j⟩ := (mem_cap_transitions ..).mp t
    obtain ⟨s, k, l⟩ := exists_cap_point v' x (by rw [← e.mapFirst, ← e.mapSecond]; exact u)
    refine ⟨s, k, rfl, ?_⟩
    change List.ofFn (Diagram.targetColors s.snd ∘ _) = v
    rw [l]; exact (Eq.trans (congrArg ofFn (e.core_comp_skip x)) j.symm)
 | @cross m n i j p X Y h e R=>
    rcases (mem_cross_transitions ..).mp t with ⟨l,k⟩|⟨l,u,m,b⟩
    · obtain ⟨⟨w, a, n⟩⟩ := counts_pos_iff.mp (show 0 < counts (crossingResolution j e z) x x by rw [counts_crossingResolution, ite_eq_left l.symm, Matrix.one_apply_eq]; norm_num)
      refine ⟨⟨z, w⟩, a, rfl, ?_⟩
      change ofFn (Diagram.targetColors w∘_) = v; rw [n]; exact k.symm
    let y := Position.extendColoring j (x∘Position.skipPair j) m
    have B:x (top j)=x (bot j):=by rw [← R.mapFirst,← R.mapSecond]; exact u
    obtain ⟨⟨w, a, n'⟩⟩ := counts_pos_iff.mp (show 0 < counts (crossingResolution j e z) x y by
       rw [counts_crossingResolution,ite_eq_right (show e≠z from by simp [l]),turnbackMatrix_pos_iff];exact ⟨B,(Position.add_top ..).trans (Position.add_bot ..).symm,(funext fun i=>(Position.add_go j (x∘Position.skipPair j) m i).symm)⟩)
    refine ⟨⟨z, w⟩, a, rfl, ?_⟩; change ofFn (Diagram.targetColors w ∘ _) = v; rw [n']
    exact (Eq.trans (congrArg ofFn (R.restrictCore_replace x m)) b)

lemma unique (V : Step A B) (i j : BasedTangle.State V.basedComplex.complex)
    (f : pointBit V i = pointBit V j) (l : BasedTangle.leftColors i = BasedTangle.leftColors j)
    (r : BasedTangle.rightColors i = BasedTangle.rightColors j) :
    i = j := by
 cases V with
 | cup x y z h => exact congrArg Subtype.val ((Step.cup x y z h).orientationData.thin ⟨i,Contraction.zero _⟩ ⟨j,Contraction.zero _⟩ ⟨l,r⟩)
 | cap x y z h=> exact congrArg Subtype.val ((Step.cap x y z h).orientationData.thin ⟨i,Contraction.zero _⟩ ⟨j,Contraction.zero _⟩ ⟨l,r⟩)
 | cross=> exact CrossingStates.state_ext _ _ _ f ⟨congrArg (colour _) l,congrArg (colour _) r⟩

end RestrictedStep
end

end OAI.Geometry.Skein.LeePhase

namespace OAI.Geometry.Skein.LeePhase

open Function List

open Lee Lee.Complexes Lee.Complexes.GradedSum Lee.Tangle Lee.Tangle.Boundary Lee.Diagram
  Lee.Diagram.Position Lee.Complexes.ChainComplex
open Lee.BasedTangle hiding identityResolution
open scoped Matrix Classical
noncomputable section
variable {m n k l : ℕ} {Y G : Type} {A B C : OrientedBoundary}

inductive RestrictedWord {Y : Type} :
    {m n : ℕ}→{A B : OrientedBoundary}→ StrandEmbedding m A.n Y → StrandEmbedding n B.n Y →
      Word A B → Program → Type where
| nil {m : ℕ}{A:OrientedBoundary}(v:StrandEmbedding m A.n Y) : RestrictedWord v v (.nil A) []
| cons {m n k:ℕ}{A B C:OrientedBoundary}{p:StrandEmbedding m A.n Y}{q:StrandEmbedding n B.n Y}{r:StrandEmbedding k C.n Y} {t:Step A B}{V:Word B C}{O:Op}{W:Program} (a:RestrictedStep p q t O)(s:RestrictedWord q r V W): RestrictedWord p r (.cons t V) (O::W)

namespace RestrictedWord
variable {p : StrandEmbedding m A.n Y} {q : StrandEmbedding n B.n Y} {s : Word A B} {w : Program}
  (u : RestrictedWord p q s w)

def vertexBits {m n A B p q s w} (u: RestrictedWord (m:=m) (n:=n) (A:=A) (B:=B) (Y:=Y) p q s w) (F: s.basedComplex.complex.gradedSum.Vertex): List Bool:= match u with
 | .nil _=>[]
 | .cons (t:=t) a b=> resolutionBit t F.1::b.vertexBits F.2

def colorSteps {m n A B p q s w} (u:RestrictedWord (m:=m) (n:=n) (A:=A) (B:=B) (Y:=Y) p q s w) (F:s.basedComplex.complex.gradedSum.Vertex) (x:Matching.Coloring (s.basedComplex.complex.gradedSum.resolution F) G) : List (Bit×List G):= match u with
| .nil _ => []
| .cons (t:=t) (q:=q) a b => (resolutionBit t F.1, q.restrictCore (strandColors (Boundary.targetColors (Boundary.components x).1))):: b.colorSteps _ (Boundary.components x).2

def path (x : BasedTangle.State s.basedComplex.complex) : ColorPath :=
  ⟨p.restrictCore (LeePhase.leftColors _ x), colorSteps u x.fst x.snd⟩

def leftSpectators  (_ : RestrictedWord p q s w) (k : BasedTangle.State s.basedComplex.complex) :
    Colors Y :=
  p.restrictSpectators (LeePhase.leftColors _ k)

def rightSpectators  (_ : RestrictedWord p q s w) (k : BasedTangle.State s.basedComplex.complex) :
    Colors Y :=
  q.restrictSpectators (LeePhase.rightColors _ k)

lemma path_cons {Y A B C m n k t V p q r O W} (a:@RestrictedStep Y m n A B p q t O)
    (s:@RestrictedWord Y n k B C q r V W) (x : BasedTangle.State
      (t.basedComplex⋆V.basedComplex).complex) :
 path (.cons a s) x = ⟨ p.restrictCore (LeePhase.leftColors _ (firstState x)),
     (pointBit t (firstState x), (path s (secondState x)).input)::(path s
       (secondState x)).steps⟩ := by
 have l := (colors_comp x).1; have w := middle_eq x
 change (⟨_, (pointBit t (firstState x), q.restrictCore (LeePhase.rightColors _
         (firstState x)))::_⟩ : ColorPath) = _
 apply congrArg₂
 · exact congrArg (fun v => p.restrictCore (strandColors v)) l
 exact congrArg (fun t => (_, q.restrictCore (strandColors t)) :: _) w

lemma left_eq_right (x : BasedTangle.State s.basedComplex.complex) :
    leftSpectators u x = rightSpectators u x := by
 induction u with
 | nil v=> exact congrArg (fun k=>v.restrictSpectators (strandColors k)) (Tangle.identity_state_colors x)
 | @cons m n k A B C p q r t V O W a b ih=>
    let H := (a.transition (firstState x)).2
    refine (congrArg (fun k => p.restrictSpectators (strandColors k)) (colors_comp x).1).trans
      (H.trans ?_)
    exact (congrArg (fun k => q.restrictSpectators (strandColors k)) (middle_eq x)).trans
      ((ih (secondState x)).trans ((congrArg (fun k => r.restrictSpectators (strandColors k))
            (colors_comp x).2).symm))

lemma path_output (x : BasedTangle.State s.basedComplex.complex) :
    outputColors (path u x) = q.restrictCore (LeePhase.rightColors _ x) := by
 induction u with
 | nil v=> exact congrArg (fun k=>v.restrictCore (strandColors k)) (Tangle.identity_state_colors x)
 | @cons m n k A B C p q r t V O W a b ih =>
    erw [path_cons, outputColors_cons]; exact (ih (secondState x)).trans (congrArg (fun k => r.restrictCore (strandColors k)) (colors_comp x).2).symm

lemma colorSteps_map {E : Type} (a : E→G) (F : s.basedComplex.complex.gradedSum.Vertex)
    (x : Matching.Coloring (s.basedComplex.complex.gradedSum.resolution F) E) :
    colorSteps u _ (x.recolor a) = (colorSteps u _ x).map (Prod.map id (List.map a)) := by
 induction u with
 | nil=> rfl
 | @cons m n k A B C p q r t V O W b c ih =>
    obtain ⟨k, d⟩ := F
    erw [colorSteps, colorSteps, List.map_cons, Tangle.components_recolor]; dsimp only [id_eq, Prod.map]
    rw [ih]; congr 2
    unfold StrandEmbedding.restrictCore
    rw [List.map_ofFn]; apply congrArg ofFn
    funext i
    let j := q.core i; let x' := (Boundary.components x).1
    have l (d): Boundary.targetColors ((show Matching.Coloring _ E from x').recolor a) d=a (Boundary.targetColors x' d):= by cases d<;>rfl
    exact l ((endpointEquiv B.n).symm j)

lemma bits_path (x:BasedTangle.State s.basedComplex.complex) : resolutionBits (path u x)=u.vertexBits x.1:= by induction u with
 | nil =>rfl
 | cons a b ih=> erw [path_cons]; exact congrArg (List.cons _) (ih (secondState x))

lemma path_mem (x : BasedTangle.State s.basedComplex.complex) : path u x ∈ colorPaths w m := by
 rw [mem_colorPaths]; constructor; exact mem_colorLists.mpr (p.length_restrictCore (LeePhase.leftColors _ x))
 induction u with
 | nil V=>rw [tails,List.mem_singleton];rfl
 | @cons m n k A B C p q r t V O W a b ih =>
    erw [path_cons, tails, List.mem_flatMap]
    have H :
        (pointBit t (firstState x), (path b (secondState x)).input) ∈ transitions O
          (p.restrictCore (LeePhase.leftColors _ (firstState x))) := by
       have w :
           (path b (secondState x)).input = q.restrictCore (LeePhase.rightColors _
               (firstState x)) :=
         congrArg (fun k => q.restrictCore (strandColors k)) (middle_eq x).symm
       rw [w]; exact (a.transition (firstState x)).1
    exact ⟨_, H, List.mem_map.mpr ⟨_, ih (secondState x), rfl⟩⟩

lemma vertexBits_injective {y z : s.basedComplex.complex.gradedSum.Vertex}
    (h : vertexBits u y = vertexBits u z) :
    y = z := by
 induction u with
 | nil => exact Unit.ext _ _
 | cons a b ih =>
    obtain ⟨H, N⟩ := List.cons.inj h
    have e(A' B':OrientedBoundary)(t:Step A' B'):Injective (resolutionBit t):=by cases t <;> first | exact fun u v _=> Unit.ext u v | exact Function.injective_id
    exact Prod.ext (e _ _ _ H) (ih N)

lemma point_ext {x y : BasedTangle.State s.basedComplex.complex} (h : path u x = path u y)
    (e : leftSpectators u x = leftSpectators u y) :
    x = y := by
 induction u with
 | nil v=> exact Tangle.identity_state_eq_iff.mpr ((colorVector _).injective ((v.restrictions_eq_iff (g:= _) (h:=_)).mp ⟨congrArg ColorPath.input h, e⟩))
 | @cons m n k A B C p q r t V O W a b ih =>
   let U := path b (secondState x); let P := path b (secondState y)
   have H := e
   have g :
       p.restrictCore (LeePhase.leftColors (Word.cons t V).basedComplex x) =
         p.restrictCore (LeePhase.leftColors (Word.cons t V).basedComplex y) :=
     congrArg ColorPath.input h
   have i : BasedTangle.leftColors x = BasedTangle.leftColors y :=
     (colorVector _).injective ((p.restrictions_eq_iff (g := _) (h := _)).mp ⟨g, e⟩)
   erw [path_cons, path_cons] at h
   have A' := ColorPath.mk.inj h
   obtain ⟨u, k⟩ := List.cons.inj A'.2
   obtain ⟨l, d⟩ := Prod.mk.inj u
   have K : U = P :=
     (show ∀ x y : ColorPath, x.input = y.input→x.steps = y.steps→x = y from fun ⟨_, _⟩
         ⟨_, _⟩ h k => congrArg₂ ColorPath.mk h k) _ _ d k
   have w : rightSpectators b (secondState x) = rightSpectators b (secondState y) := by
      let c := RestrictedWord.cons a b
      change r.restrictSpectators (LeePhase.rightColors _ (secondState x)) =
        r.restrictSpectators (LeePhase.rightColors _ (secondState y))
      have M (x) :
          rightSpectators c x = r.restrictSpectators (LeePhase.rightColors _ (secondState x)) :=
        congrArg (fun k => r.restrictSpectators (strandColors k)) (BasedTangle.colors_comp x).2
      exact (M x).symm.trans (((c.left_eq_right x).symm.trans (e.trans (c.left_eq_right y))).trans
          (M y))
   have z :=
     ih K ((b.left_eq_right (secondState x)).trans (w.trans (b.left_eq_right (secondState y)).symm))
   exact BasedTangle.state_ext (RestrictedStep.unique t _ _ l
       ((BasedTangle.colors_comp x).1.symm.trans (i.trans (BasedTangle.colors_comp y).1))
       ((BasedTangle.middle_eq x).trans
         ((congrArg (BasedTangle.leftColors (X := V.basedComplex.complex)) z).trans
           (BasedTangle.middle_eq y).symm))) z

private lemma exists_point_of_input (x : ColorPath) (y : Fin A.n→Bit)
    (a : p.restrictCore y = x.input) (h : x.steps ∈ tails w x.input) :
    ∃z : BasedTangle.State s.basedComplex.complex, path u z = x ∧
      LeePhase.leftColors s.basedComplex z = y := by
 induction u generalizing x with
 | nil P =>
   rw [tails] at h
   rename_i p A
   let J := (colorVector _).symm y; let c := BasedTangle.identityResolution A.basedBoundary
   let v := Tangle.identityColoring A.basedBoundary.toBoundary J; let d := c.state v
   have s : BasedTangle.leftColors d.val = J := Tangle.source_identityColoring _
   have S : LeePhase.leftColors c.basedComplex d.val = y :=
     (congrArg (colorVector _) s).trans ((colorVector _).apply_symm_apply _)
   exact ⟨d.val, by
      obtain ⟨x, w⟩ := x
      cases List.mem_singleton.mp h;exact congrArg (fun y => ColorPath.mk y []) ((congrArg P.restrictCore S).trans a), S⟩
 | @cons m n k A B C p q r t V O W A' b ih=>

    obtain ⟨e, maps⟩ := x
    rw [tails, List.mem_flatMap] at h
    obtain ⟨⟨f, i⟩, j, g⟩ := h
    obtain ⟨w, k, d⟩ := List.mem_map.mp g
    change (f, i)::w = maps at d
    cases d
    obtain ⟨x, l, v, N⟩ := A'.exists_point y f i (by rw [a]; exact j)
    obtain ⟨s, u, H⟩ := ih ⟨i, w⟩ (LeePhase.rightColors t.basedComplex x) N k
    have L : BasedTangle.rightColors x = BasedTangle.leftColors s :=
      (colorVector _).injective H.symm
    let U := BasedTangle.glueStates x s L
    have qx : firstState U = x := first_glueStates ..
    have qs : secondState U = s := second_glueStates ..
    refine ⟨U, ?_, ((congrArg (colorVector A.n) (BasedTangle.colors_comp U).1).trans
          (show _ = _ from Eq.trans (show _ = LeePhase.leftColors t.basedComplex x from congrArg
            (LeePhase.leftColors t.basedComplex) qx) l))⟩
    erw [path_cons, qx, qs, l, a, u, v]

lemma exists_point (x : ColorPath) (y : Colors Y) (h : x ∈ colorPaths w m) :
    ∃z : BasedTangle.State s.basedComplex.complex, path u z = x ∧ u.leftSpectators z = y := by
 obtain ⟨j, a, c⟩ := p.exists_extension _ (mem_colorLists.mp (mem_colorPaths.mp h).1) y
 obtain ⟨d, z, t⟩ := exists_point_of_input u x j a (mem_colorPaths.mp h).2
 exact ⟨_, z, (congrArg p.restrictSpectators t).trans c⟩

end RestrictedWord
end

end OAI.Geometry.Skein.LeePhase

namespace OAI.Geometry.Skein.LeePhase

open Function List

def cubeHeight : Program → ResolutionBits → ℕ
| a::s,b::k=> (match a.kind with | .cross _ => b.toNat | _ => 0) + cubeHeight s k
| _,_=>0

def crossingShift : Program → ResolutionBits → ℤ
| a::s,b::k=> (match a.kind with | .cross _ => -1 - (b.toNat:ℤ) | _ =>0)+crossingShift s k
| _,_=>0

def koszulExponent : Program → ResolutionBits → ResolutionBits→ ℕ
| _::s,p::t,_::k=> p.toNat*(cubeHeight s k)*2+ koszulExponent s t k
| _,_,_=>0

def differentialEntry : Program → ColorPath → ColorPath → GaussianCoeff
| a::s,⟨p,(f,u)::g⟩,⟨q,(k,v)::l⟩ =>
   if p = q ∧ u = v then
      if f = k then GaussianCoeff.iPow (2*f.toNat) * differentialEntry s ⟨u, g⟩ ⟨v, l⟩
      else if !f && k && g==l then
        GaussianCoeff.iPow (if p[a.position]?.getD false then 0 else 1)
      else 0
   else 0
| _,_,_=>0

open Lee Lee.Complexes Lee.Complexes.GradedSum Lee.Tangle Lee.Tangle.Boundary Lee.Diagram
  Lee.Diagram.Position Lee.Complexes.ChainComplex
open Lee.BasedTangle hiding identityResolution
open scoped Matrix Classical
noncomputable section
private lemma ite_one_zero (b : Bool) : (if b then 1 else (0 : ℤ)) = (b.toNat : ℤ) := by
  cases b<;>rfl

variable {A B C : OrientedBoundary}
namespace BaseResolution

def bit {A B} : Step A B → Bit
 | .cross i e x ..=> CrossingStates.isolatedResolution i e x
 | _=>false

end BaseResolution
namespace RestrictedWord
variable {m n : ℕ} {A B : OrientedBoundary} {Y : Type} {p : StrandEmbedding m A.n Y}
  {q : StrandEmbedding n B.n Y} {v : Word A B} {w : Program}

def baseBits {A B} : (v : Word A B) → ResolutionBits
| .nil _=>[]
| .cons i t=> BaseResolution.bit i::baseBits t

def weight (k : ResolutionBits) := (k.map Bool.toNat).sum

variable (u : RestrictedWord p q v w)

lemma bidegree (j : v.basedComplex.complex.gradedSum.Vertex) :
    v.basedComplex.complex.gradedSum.h j = (cubeHeight w (u.vertexBits j) : ℤ) -
      weight (baseBits v) ∧ v.basedComplex.complex.gradedSum.q j = crossingShift w
      (u.vertexBits j)+3*(weight (baseBits v) : ℤ) := by
 induction u with
 | nil=> constructor; rfl; rfl
 | cons a b ih=>
   obtain ⟨x, i⟩ := j
   obtain ⟨U, V⟩ := ih i
   cases a with
   | @cup m n k l p q A B h t=>
     change 0+_ = (((0 : ℕ)+_ : ℕ) : ℤ)-((0+(weight _) : ℕ) : ℤ) ∧ 0+_ = (0+_)+3*((0+_ : ℕ) : ℤ)
     simp only [Int.zero_add, Nat.zero_add]; exact ⟨U, V⟩
   | @cap m n k l p q A B h t=>
     change 0+_ = (((0 : ℕ)+_ : ℕ) : ℤ)-((0+(weight _) : ℕ) : ℤ) ∧ 0+_ = (0+_)+3*((0+_ : ℕ) : ℤ)
     simp only [Int.zero_add, Nat.zero_add]; exact ⟨U, V⟩
   | @cross m n k l p X Y h e i =>
     let P := CrossingStates.crossingShift l e X; let O := ((x : Bool).toNat : ℤ); let L := (CrossingStates.isolatedResolution l e X).toNat
     have d : P = (L : ℤ) := ite_one_zero _
     have c : homologicalShift P (x : Bool) = O-P := congrArg (·-P) (ite_one_zero _)
     change homologicalShift P (x : Bool)+_ = (((x : Bool).toNat+_ : ℕ) : ℤ) - ((L+_ : ℕ) : ℤ) ∧
       (2*P-1-homologicalShift P (x : Bool))+_ = (-1-O+_) + 3*((L+_ : ℕ) : ℤ)
     rw [c, d, U, V]; unfold weight List.sum; unfold O; push_cast; constructor <;> ring

end RestrictedWord
end

end OAI.Geometry.Skein.LeePhase
