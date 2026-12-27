module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Device
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Net
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Plate
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Placing the input on a grid

Represent SIMD ternary networks (`Net3`) as devices of some prescribed
initial degree d. Each ternary gate has its own base vertex. Choose
three colors to read the three variables there. For each color the arcs
form cycles through the vertices reading each variable. We also add
pin vertices, anchor vertices through which cycles of different colors
for one variable share their data; and extend with idle conventions
to put this in regular grid format.

This file: the shape and the grid, including how to account for SIMD
displacements. We also characterize coherent arc assignments.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress

open scoped Classical

namespace Init


/-! ## Permutations for chasing labels -/

variable {B K : Type} {lab : B → K}

structure Chase (lab : B → K) where
  f : Equiv.Perm B
  stay (x) : lab (f x) = lab x
  reach (x y) : lab x = lab y → ∃ n : ℕ, (f^n) x = y

instance [Fintype B] : Nonempty (Chase lab) := by
  let s (k : K) := Finset.univ.filter fun x => lab x = k
  have mem (k x) : x ∈ s k ↔ lab x = k := by simp [s]
  choose c hc _ using fun k => (s k).exists_cycleOn
  have stay (x) : lab (c (lab x) x) = lab x :=
    (mem ..).mp ((hc _).1.1 ((mem ..).mpr rfl))
  have inj : Function.Injective (fun x => c (lab x) x) := by
    intro x y h
    change c (lab x) x = c (lab y) y at h
    have e : lab x = lab y := (stay x).symm.trans ((congrArg _ h).trans (stay y))
    rw [e] at h
    exact (c _).injective h
  let f : Equiv.Perm B := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj)
  refine ⟨⟨f,stay,fun x y h => ?_⟩⟩
  have move (n : ℕ) : lab ((f^n) x) = lab x ∧ (f^n) x = (c (lab x)^n) x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',pow_succ',Equiv.Perm.mul_apply,Equiv.Perm.mul_apply]
      refine ⟨(stay _).trans ih.1,?_⟩
      change c (lab _) _ = _
      rw [ih.1,ih.2]
  obtain ⟨n,_,hn⟩ := (hc _).exists_pow_eq ((mem _ x).mpr rfl) ((mem ..).mpr h.symm)
  exact ⟨n,(move n).2.trans hn⟩

lemma Chase.diff (c : Chase lab) (x)
    (two : ∀ k : K, ∃ x y, lab x = k ∧ lab y = k ∧ x ≠ y) : c.f x ≠ x := by
  intro fix
  have eq (y) (h : lab y = lab x) : x = y := by
    obtain ⟨n,rfl⟩ := c.reach _ _ h.symm
    clear h
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, Equiv.Perm.mul_apply,fix]; exact ih
  obtain ⟨y,z,hy,hz,ne⟩ := two (lab x)
  exact ne ((eq y hy).symm.trans (eq z hz))

lemma Chase.constant (c : Chase lab) {T : Type} (g : B → T) (hg : ∀ x, g (c.f x) = g x)
    (x y) (h : lab x = lab y) : g x = g y := by
  obtain ⟨n,rfl⟩ := c.reach x y h
  clear h
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',Equiv.Perm.mul_apply,hg]; exact ih


/-! ## The shape -/

structure Seed (p : Params) (P : Type) where
  n : Net3 p.Lanes P
  d : ℕ
  eight : 8 ≤ d

abbrev Lane (p : Params) := p.Hi × p.Low
def splice {p : Params} (l : Lane p) (o : p.Offset) : p.Lanes := (l.1,l.2,o)
def outer {p : Params} (l : p.Lanes) : Lane p := (l.1,l.2.1)

namespace Seed

variable {p : Params} {P : Type} (s : Seed p P)

/-- Gates, pins, anchors (including idle). -/
abbrev Base := s.n.T ⊕ P ⊕ (Option s.n.V × Bool)

/-- I/O coloring choices. -/
def color (i : Fin 3) : Fin s.d := i.castLE (le_trans (by decide) s.eight)

def slot (c : Fin s.d) : Fin 3 := if h : c.val < 3 then ⟨_,h⟩ else 0

@[simp] lemma slot_color (i : Fin 3) : s.slot (s.color i) = i := _root_.dite_eq_left i.isLt

def label (c : Fin s.d) : s.Base → Option s.n.V
  | .inl t => some (s.n.read t (s.slot c))
  | .inr (.inl q) => some (s.n.pin q)
  | .inr (.inr x) => x.1

/-- Address displacement at the vertex, to the word being read. -/
def shift (c : Fin s.d) : s.Base → Lane p
  | .inl t => outer ((s.n.gate t).shift (s.slot c))
  | .inr _ => 0

variable [Fintype P]

@[instance_reducible] def shape : Shape p.rLo where
  B := s.Base
  h := p.rHi
  d := s.d
  dpos := lt_of_lt_of_le (by decide) s.eight

def chase (c) : Chase (s.label c) := Classical.ofNonempty

def grid : Grid s.shape :=
  Grid.ofBase (fun c => (s.chase c).f)
    (fun c b => s.shift c b - s.shift c ((s.chase c).f b))
    fun c b => (s.chase c).diff b fun k =>
      ⟨.inr (.inr (k,false)),.inr (.inr (k,true)),rfl,rfl,by simp⟩

def pos (c : Fin s.d) (x : s.shape.Cell) : Lane p := x.2 + s.shift c x.1

lemma step_label (c x) :
    s.label c (s.grid.step c x).1 = s.label c x.1 := (s.chase c).stay _

lemma step_pos (c x) :
    s.pos c (s.grid.step c x) = s.pos c x := by
  change (_ - _ + x.2 : Lane p) + s.shift c ((s.chase c).f x.1) = x.2 + _
  rw [add_comm _ x.2, add_assoc, sub_add_cancel]

abbrev anchor (v : Option s.n.V) (l : Lane p) : s.shape.Cell :=
  (.inr (.inr (v,false)),l)

lemma chase_pos (c) {T : Type} (g : s.shape.Cell → T)
    (hg : ∀ x, g (s.grid.step c x) = g x) (x) :
    g x = g (s.anchor (s.label c x.1) (s.pos c x)) := by
  let l := s.pos c x
  let lift (b : s.Base) : s.shape.Cell := (b,l - s.shift c b)
  have fix (b) : g (lift ((s.chase c).f b)) = g (lift b) := by
    rw [← hg (lift b)]
    congr 1
    refine Prod.ext rfl ?_
    change l - _ = _ - _ + (l - _)
    abel
  let root : s.Base := .inr (.inr (s.label c x.1,false))
  have h := (s.chase c).constant (fun b => g (lift b)) fix x.1 root rfl
  have hx : lift x.1 = x := Prod.ext rfl (add_sub_cancel_right ..)
  have hr : lift root = s.anchor _ l := Prod.ext rfl (sub_zero l)
  rwa [hx,hr] at h


/-! ## Coherent assignments -/

abbrev Wires := Pack (fun _ : s.shape.Arc => p.w)

structure Coherent (z : s.Wires) : Prop where
  chase (c x) : z.get (c,s.grid.step c x) = z.get (c,x)
  anchor (v b l c c') :
    z.get (c,.inr (.inr (some v,b)),l) = z.get (c',.inr (.inr (some v,b)),l)
  idle (b l c) : z.get (c,.inr (.inr (none,b)),l) = ⟨p.w,0⟩

def value (x : s.n.Vars) (l : Lane p) : Option s.n.V → BitVec p.w
  | none => 0
  | some v => p.pack fun o => x v (splice l o)

def lift (x : s.n.Vars) : s.Wires where
  get e := ⟨_,s.value x (s.pos e.1 e.2) (s.label e.1 e.2.1)⟩
  len _ := rfl

def restrict (z : s.Wires) : s.n.Vars :=
  fun v l => p.pack.symm
    (bitsAt _ (z.get (s.color 0,s.anchor (some v) (outer l)))) l.2.2

lemma lift_coherent (x) : s.Coherent (s.lift x) where
  chase c l := by simp only [lift,s.step_label,s.step_pos]
  anchor _ _ _ _ _ := rfl
  idle _ _ _ := rfl

lemma lift_inj : Function.Injective s.lift := by
  refine Function.LeftInverse.injective (g:=s.restrict) fun x => ?_
  funext v l
  simp [restrict,lift,value,label,pos,shift,anchor,outer,splice]

lemma lift_range (z) (h : s.Coherent z) : z ∈ Set.range s.lift := by
  have atRoot (l c v) : (⟨_, s.value (s.restrict z) l v⟩ : Msg) = z.get (c,s.anchor v l) := by
    cases v with
    | none => exact (h.idle ..).symm
    | some v =>
      refine Eq.trans ?_ (h.anchor v false l (s.color 0) c)
      simp only [value,restrict,outer,splice,Prod.mk.eta]
      rw [Equiv.apply_symm_apply]
      exact bitsAt_ok (z.len _)
  refine ⟨s.restrict z, Pack.ext fun e => ?_⟩
  exact (atRoot _ e.1 _).trans
    (s.chase_pos _ (fun x => z.get (e.1,x)) (h.chase _) e.2).symm

abbrev socket (q : P) (l : Lane p) : s.shape.Cell := (.inr (.inl q),l)

lemma lift_pin (x q l c) :
    (s.lift x).get (c,s.socket q l) =
      ⟨_,p.pins (s.n.pins x) (q,l.1) l.2⟩ := by
  simp only [lift,socket,pos,shift,add_zero]
  rfl

abbrev site (t : s.n.T) (l : Lane p) : s.shape.Cell := (.inl t,l)

lemma lift_site (x t l i o) :
    p.pack.symm (bitsAt _ ((s.lift x).get (s.color i,s.site t l)))
      (o + ((s.n.gate t).shift i).2.2) =
      x (s.n.read t i) (splice l o + (s.n.gate t).shift i) := by
  simp only [lift,site,pos,label,shift,value,slot_color,bitsAt_pair,Equiv.symm_apply_apply]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Init.Seed
