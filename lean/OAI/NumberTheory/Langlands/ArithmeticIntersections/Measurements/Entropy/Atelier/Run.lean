module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Kaleid.Hall
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Machine

/-!
# Batched side plans for resolution

Use as pad keys a sufficiently large set so further plans
can use fresh pads. Hence an ambient label space. No requirement
of causal dependence: deliver the batch all at once, unused
pads can freeze at any setting.

Tallies are logarithmic for bounds, but literal for entropy loss.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Atelier

open Kaleid Kaleid.Air Film Plan Filter
open Real (log exp)
set_option autoImplicit false
variable {O : Type} [CommRing O] {P : Params O}

structure Job (P : Params O) where
  μ : ℝ
  M : ℝ
  pos : 0 < μ
  le : μ ≤ 1
  big : 1 ≤ M

def Job.cone (j : Job P) := Cone.broad j.big

structure GoodSize (j : Job P) (g : ℝ) : Prop where
  large : 100 ≤ g
  amp : P.box.factor ≤ exp g
  fine : exp (-g) ≤ j.μ/2

lemma GoodSize.up {j : Job P} {g r} (h : GoodSize j g) (l : g ≤ r) : GoodSize j r :=
  ⟨h.large.trans l, h.amp.trans (Real.exp_le_exp.mpr l), (Real.exp_le_exp.mpr (neg_le_neg l)).trans h.fine⟩


def frame : Frame ℤ where
  Index := Unit
  coord := {
    toFun := fun x _ => x
    invFun := fun f => f ()
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl }

lemma frame_dim : Fintype.card frame.Index = 1 := Fintype.card_unit

/-- reuse pads and sides from Plan; extra params don't matter. -/
def keying : Params ℤ := ⟨frame,2,.inl rfl,1,Nat.one_pos,0⟩
abbrev Domain := Base keying
abbrev Pic (P : Params O) (X : Type) := Base P X → O
abbrev Request (P : Params O) := Side P

structure Theatre (j : Job P) (X : Type) where
  tube : Tube
  ev : Pic P X →+* Air tube
  rises x : Rises tube (ev x)
  hand x : Hand j.μ tube (ev x)
  quiet : Subring (Pic P X)
  bisect {x y i a b} (h : x ∈ quiet)
    (l : Palm tube i a b (ev y))
    (r : Palm tube i a (!b) (ev (x-y))) : y ∈ quiet

structure State (j : Job P) (X : Type) where
  keys : Finset Key
  sees : Theatre j X → Prop

variable {j : Job P} {X : Type}

instance : Preorder (State j X) where
  le S T := S.keys ⊆ T.keys ∧ ∀ t, T.sees t → S.sees t
  le_refl _ := ⟨le_rfl, fun _ => id⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1,fun _ => (h.2 _).comp (k.2 _)⟩


def keep (c : Cut) : Bool :=
  match c.dir with
  | .plus => false
  | .minus => true

@[simp] lemma keep_rev (c : Cut) : keep c.rev = !keep c := by
  rcases c with ⟨_,_|_,_⟩ <;> rfl

def Pass (t : Theatre j X) (s : Request P X) :=
  Palm t.tube s.cut.chart s.cut.r (keep s.cut) (t.ev s.x)

structure Cable (S : State j X) (r : ℝ) (x : Pic P X) : Prop where
  nn : 0 ≤ r
  bound : P.box.Bound x r
  quiet t : S.sees t → x ∈ t.quiet
  clip t : S.sees t → ∀ i, Box t.tube i (-r) r (t.ev x)

variable {S T U : State j X} {g r c : ℝ}

namespace Cable
variable {x y : Pic P X}

lemma grow (h : Cable S g x) (l : S ≤ T) : Cable T g x :=
  ⟨h.nn,h.bound,fun t => (h.quiet _).comp (l.2 t),fun t => (h.clip _).comp (l.2 t)⟩

lemma more (h : Cable S g x) (l : g ≤ r) : Cable S r x :=
  ⟨h.nn.trans l,h.bound.mono l,h.quiet, fun t ht i =>
    ⟨(h.clip t ht i).1.above (neg_le_neg l),(h.clip t ht i).2.below l⟩⟩

lemma zero (l : 0 ≤ r) : Cable S r 0 :=
  ⟨l,.zero l,fun _ _ => zero_mem _,fun _ _ _ => by rw [map_zero]; exact ⟨.zero,.zero⟩⟩


lemma neg (h : Cable S g x) : Cable S g (-x) :=
  ⟨h.nn,h.bound.neg, fun t ht => neg_mem (h.quiet t ht), fun t ht i => by
    rw [map_neg]
    exact ⟨(h.clip t ht i).1.neg,(h.clip t ht i).2.neg⟩⟩

lemma add (h : Cable S g x) (k : Cable S r y) : Cable S (g+r) (x+y) :=
  ⟨add_nonneg h.nn k.nn,h.bound.add k.bound, fun t ht => add_mem (h.quiet t ht) (k.quiet t ht),
    fun t ht i => by
      rw [map_add]
      have a := (h.more (le_add_of_nonneg_right k.nn)).clip t ht i
      have b := (k.more (le_add_of_nonneg_left h.nn)).clip t ht i
      exact ⟨a.1.add b.1,a.2.add b.2⟩⟩

lemma sub (h : Cable S g x) (k : Cable S r y) : Cable S (g+r) (x-y) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

lemma mul (h : Cable S (exp g) x) (k : Cable S (exp g) y)
    (l : GoodSize j g) : Cable S (exp (g+g+g)) (x*y) := by
  have a : exp g ≤ exp (g+g+g) := Real.exp_le_exp.mpr (by linarith [l.large])
  refine ⟨by positivity,h.bound.mul_exp l.amp k.bound, fun t ht =>
    mul_mem (h.quiet t ht) (k.quiet t ht), fun t ht i => ?_⟩
  rw [map_mul]
  have u := (h.more a).clip t ht i
  have v := (k.more a).clip t ht i
  exact ⟨u.1.mul v.1,u.2.mul v.2⟩

end Cable

structure Run (S T : State j X) (c g : ℝ) : Prop where
  grow : S ≤ T
  pads : ∀ k ∈ T.keys, k ∉ S.keys → Cable T (exp g) (pad k)
  sides : ∃ l : Multiset (Request P X),
    (l.map (Side.fee j.M)).sum + credit P S.keys ≤ credit P T.keys + c*j.cone.arch ∧
    (∀ t, S.sees t → (∀ s ∈ l, Pass t s) → T.sees t) ∧
    (∀ s ∈ l, |s.cut.r| ≤ exp g ∧ Cable T (exp g) s.x)


namespace Run

lemma up (h : Run S T c g) (l : g ≤ r) : Run S T c r := by
  have l := Real.exp_le_exp.mpr l
  obtain ⟨p,f,e,b⟩ := h.sides
  exact ⟨h.grow,fun _ a b => (h.pads _ a b).more l, p,f,e,
    fun _ i => ⟨(b _ i).1.trans l,(b _ i).2.more l⟩⟩

lemma paid {d} (h : Run S T c g) (l : c ≤ d) : Run S T d g := by
  obtain ⟨p,f,e,b⟩ := h.sides
  exact ⟨h.grow,h.pads,p,f.trans (by gcongr; exact j.cone.arch_pos.le),e,b⟩

lemma nil (l : 0 ≤ c) : Run S S c g :=
  ⟨le_rfl,fun _ h k => (k h).elim,0,by simpa using mul_nonneg l j.cone.arch_pos.le, fun _ h _ => h, by simp⟩

lemma seq {d} (h : Run S T c g) (k : Run T U d g) : Run S U (c+d) g := by
  obtain ⟨p,f,e,b⟩ := h.sides
  obtain ⟨q,z,a,r⟩ := k.sides
  refine ⟨h.grow.trans k.grow,?_,p+q,?_,fun t ht v => ?_,?_⟩
  · intro i u s
    by_cases t : i ∈ T.keys
    · exact (h.pads _ t s).grow k.grow
    · exact k.pads _ u t
  · rw [Multiset.map_add, Multiset.sum_add]; linarith
  · exact a t (e t ht (fun _ m => v _ (by simp [m]))) (fun _ m => v _ (by simp [m]))

  · intro s m
    rcases Multiset.mem_add.mp m with m|m
    · exact ⟨(b _ m).1, (b _ m).2.grow k.grow⟩
    · exact r _ m

end Run

lemma batch {I : Type} {p : I → State j X → Prop} {s : Finset I}
    (h : ∀ i ∈ s, ∀ T ≥ S, ∃ U, Run T U c g ∧ ∀ W ≥ U, p i W) :
    ∃ T, Run S T (s.card*c) g ∧ ∀ W ≥ T, ∀ i ∈ s, p i W := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨_,.nil (by simp),by simp⟩
  | @insert i s hi ih =>
    obtain ⟨T,r,e⟩ := ih fun x hx => h _ (by simp [hx])
    obtain ⟨U,l,u⟩ := h i (by simp) T r.grow
    refine ⟨U, (r.seq l).paid ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    intro W w x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact u W w
    · exact e W (l.grow.trans w) x hx

end Atelier

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
