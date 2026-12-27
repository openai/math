module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Glasses.Stereo

/-!
# The three-axis diagram
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Timepiece.Escapement.Glasses

open P2 SharedCat Strand
open scoped Cut

variable {I : Type} {p : Nat.Primes}

def Strand.glint : Strand p → Glint p
  | loose s => s.val
  | live x => x.g

def Strand.mark : Strand p → Option (Pin p)
  | loose _ => none
  | live x => some x.pin

theorem Strand.glint_mono : Monotone (glint (p := p)) := by
  rintro (_|_) (_|_) h
  · exact h
  · exact h
  · exact h.elim
  · exact h.up

theorem Strand.lower {s t : Strand p} (h : s ≤ t) {d} (e : s.mark = some d) :
    ∃ f, t.mark = some f ∧ s.glint.1 - d.val ≤ t.glint.1 - f.val := by
  cases s <;> cases e
  cases t with
  | loose _ => exact h.elim
  | live _ => exact ⟨_, rfl, h.lo.1⟩

open Absolute (T Stop stamp)

/-- Three labelled axes and root depth. -/
structure Tripod (I : Type) (p : Nat.Primes) where
  i : I
  j : I
  k : I
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k
  all (u : I) : u = i ∨ u = j ∨ u = k
  depth : Stop p

namespace Tripod

variable (T₀ : Tripod I p)

def flip : Tripod I p :=
  ⟨T₀.i, T₀.k, T₀.j, T₀.ik, T₀.ij, T₀.jk.symm,
    fun u => (T₀.all u).imp_right Or.symm, T₀.depth⟩

def root : Cut (T I p) :=
  unaryCut T₀.i (stamp T₀.depth)

def wt (j : I) (g : Glint p) : T I p :=
  Twist.unary j g.1 + Twist.pair j T₀.i g.2

def tw (d : RefinedPole p) (g r : Glint p) : T I p :=
  T₀.wt T₀.j g + (T₀.wt T₀.k r + Twist.unary T₀.i d)

theorem flip_tw (d : RefinedPole p) (r g : Glint p) :
    T₀.flip.tw d r g = T₀.tw d g r :=
  add_left_comm ..

theorem wt_mono (j : I) : Monotone (T₀.wt j) :=
  fun _ _ h => add_le_add (Twist.unary_mono _ h.1) (Twist.pair_mono _ _ h.2)

theorem tw_mono {d d' g g' r r'} (h : d ≤ d') (hj : g ≤ g') (hk : r ≤ r') :
    T₀.tw d g r ≤ T₀.tw d' g' r' :=
  add_le_add (T₀.wt_mono _ hj)
    (add_le_add (T₀.wt_mono _ hk) (Twist.unary_mono _ h))

variable (d : RefinedPole p) (g r : Glint p)

theorem tw_sub (a : RefinedPole p) :
    T₀.tw d g r - Twist.unary T₀.j a = T₀.tw d (g.1 - a, g.2) r := by
  simp [tw, wt]
  abel

theorem tw_pole : (T₀.tw d g r).pole T₀.j = g.1 := by
  classical
  simp [tw, wt, T₀.ij.symm, T₀.jk]

theorem tw_link : (T₀.tw d g r).seam T₀.j T₀.i = g.2 := by
  classical
  simp [tw, wt, SeamTuple.pair_apply, T₀.ij.symm, T₀.jk]

theorem tw_reflect {g g'} (h : T₀.tw d g r ≤ T₀.tw d g' r) : g ≤ g' := by
  constructor
  · simpa only [tw_pole] using h.1 T₀.j
  · simpa only [tw_link] using h.2 T₀.j T₀.i

theorem tw_width [Finite I] :
    (T₀.tw d g r).width T₀.j = width g := by
  simp [tw, wt, width, T₀.ij.symm, T₀.jk, Twist.width_pair_left]

variable [LinearOrder I]

def stack (a b : Option (Pin p)) : List (Cut (T I p)) :=
  match a, b with
  | none, none => [T₀.root]
  | some u, none => [unaryCut T₀.j u, T₀.root]
  | none, some v => [unaryCut T₀.k v, T₀.root]
  | some u, some v => if T₀.j < T₀.k then
      [unaryCut T₀.j u, unaryCut T₀.k v, T₀.root]
    else [unaryCut T₀.k v, unaryCut T₀.j u, T₀.root]

theorem flip_stack (b a) : T₀.flip.stack b a = T₀.stack a b := by
  cases a <;> cases b
  · rfl
  · rfl
  · rfl
  rcases lt_or_gt_of_ne T₀.jk with h | h <;>
    simp [stack, flip, root, h, not_lt.mpr h.le]

theorem mem_stack {a b c} :
    c ∈ T₀.stack a b ↔ c = T₀.root ∨
      (∃ u, a = some u ∧ c = unaryCut T₀.j u) ∨ (∃ v, b = some v ∧ c = unaryCut T₀.k v) := by
  cases a <;> cases b <;> simp [stack]
  all_goals first | exact or_comm | split <;> simp [or_comm, or_left_comm, or_assoc]

def scene (s r : Strand p) : Folio (T I p) :=
  ⟨T₀.stack s.mark r.mark, T₀.tw d s.glint r.glint⟩

theorem flip_scene (r s) : T₀.flip.scene d r s = T₀.scene d s r := by
  rw [scene, scene, flip_stack, flip_tw]

theorem mono {d d' s s' r r'} (h : d ≤ d') (hj : s ≤ s') (hk : r ≤ r') :
    T₀.scene d s r ≤ T₀.scene d' s' r' := by
  let g := glint_mono hj
  let f := glint_mono hk
  refine ⟨T₀.tw_mono h g f, ?_⟩
  change ∀ c ∈ T₀.stack s.mark r.mark, ∃ c' ∈ T₀.stack s'.mark r'.mark,
    T₀.tw d _ _ - c.val ≤ T₀.tw d' _ _ - c'.val
  simp only [mem_stack]
  rintro c (rfl | ⟨u, e, rfl⟩ | ⟨v, e, rfl⟩)
  · exact ⟨_, .inl rfl, sub_le_sub_right (T₀.tw_mono h g f) _⟩
  · obtain ⟨u', e', l⟩ := lower hj e
    refine ⟨_, .inr (.inl ⟨_, e', rfl⟩), ?_⟩
    rw [coe_unaryCut, coe_unaryCut, tw_sub, tw_sub]
    exact T₀.tw_mono h ⟨l, g.2⟩ f
  · obtain ⟨v', e', l⟩ := lower hk e
    refine ⟨_, .inr (.inr ⟨_, e', rfl⟩), ?_⟩
    rw [← flip_tw, ← flip_tw T₀, coe_unaryCut, coe_unaryCut]
    rw [show T₀.k = T₀.flip.j from rfl, tw_sub, tw_sub]
    exact T₀.flip.tw_mono h ⟨l, f.2⟩ g

variable {C : Type*} [Category* C] [Abelian C] [Finite I] (X : Sh I (T I p) C)

def render (y z : Live p) (f : RefinedPole p → Strand p → Strand p → Folio (T I p))
    (h : ∀ {d d' s s' r r'}, d ≤ d' → s ≤ s' → r ≤ r' → f d s r ≤ f d' s' r') :
    Stereo (RefinedPole p) p C where
  y := y
  z := z
  obj d s r := (f d s r).val X
  arr g i j := Folio.restrict X (h g i j)
  arr_refl _ _ _ := Folio.Sends.res_self _
  arr_comp _ _ _ _ _ _ := Folio.Sends.res_comp _ _

def arena (y z : Live p) :=
  render X y z (fun d => T₀.scene d) T₀.mono

theorem flip_arena (z y : Live p) : T₀.flip.arena X z y = (T₀.arena X y z).flip := by
  have aux (f g : RefinedPole p → Strand p → Strand p → Folio (T I p)) (hf hg)
      (e : f = g) : render X z y f hf = render X z y g hg := by cases e; rfl
  exact aux (fun d => T₀.flip.scene d) (fun d r s => T₀.scene d s r) T₀.flip.mono
    (fun h k l => T₀.mono h l k)
    (by funext d r s; exact flip_scene ..)

end Tripod

end BSD.P3.Timepiece.Escapement.Glasses

end OAI.NumberTheory.BirchSwinnertonDyer
