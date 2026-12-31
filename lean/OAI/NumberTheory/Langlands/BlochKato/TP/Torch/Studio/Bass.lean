module

public import Mathlib.Algebra.Group.Hom.End
public import Mathlib.Basic.Finite.Defs
import Mathlib.Tactic.Choose

/-!
# List systems

Additive groups of lists at varying arities, admitting reindexing.
We only need internal arities (families of nonempty finite sets)
and internal reindexing; no axioms for composition or identities are
needed here. The useful feature of this perspective is that a natural
transformation on lists is determined on tautological lists, when
working in the label model below.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Studio

structure Pool where
  seq : ℕ → Type
  [finite (n) : Finite (seq n)]
  [nonempty (n) : Nonempty (seq n)]

instance : CoeFun Pool (fun _ => ℕ → Type) := ⟨Pool.seq⟩
attribute [instance] Pool.finite Pool.nonempty

abbrev Reach (i j : Pool) := ∀ n, i n → j n

structure Bass where
  seq : Pool → Type
  [group (i) : AddCommGroup (seq i)]
  play {i j} : Reach i j → seq j →+ seq i

instance : CoeFun Bass (fun _ => Pool → Type) := ⟨Bass.seq⟩
attribute [instance] Bass.group

structure Tune (A B : Bass) where
  atI {i} : A i →+ B i
  play {i j} (r : Reach i j) (x : A j) : atI (A.play r x) = B.play r (atI x)

namespace Tune

variable {A B C D : Bass}

@[ext] lemma ext {f g : Tune A B} (h : ∀ i (x : A i), f.atI x = g.atI x) : f = g := by
  cases f; cases g
  congr
  funext i
  exact AddMonoidHom.ext (h i)

def id (A : Bass) : Tune A A where
  atI := .id _
  play _ _ := rfl

def comp (g : Tune B C) (f : Tune A B) : Tune A C where
  atI := g.atI.comp f.atI
  play _ _ := by rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, f.play, g.play]

lemma id_comp (f : Tune A B) : (id B).comp f = f := rfl

lemma comp_id (f : Tune A B) : f.comp (id A) = f := rfl

lemma comp_assoc (h : Tune C D) (g : Tune B C) (f : Tune A B) :
    h.comp (g.comp f) = (h.comp g).comp f := rfl

instance : Zero (Tune A B) := ⟨{
  atI := 0
  play _ _ := (map_zero _).symm }⟩

instance : Add (Tune A B) where
  add f g := {
    atI := f.atI + g.atI
    play _ _ := by rw [AddMonoidHom.add_apply, f.play, g.play,
      AddMonoidHom.add_apply, map_add] }

instance : Neg (Tune A B) where
  neg f := {
    atI := -f.atI
    play _ _ := by rw [AddMonoidHom.neg_apply, f.play, AddMonoidHom.neg_apply, map_neg] }


instance : AddCommGroup (Tune A B) where
  zero_add f := ext fun _ x => zero_add (f.atI x)
  add_zero f := ext fun _ x => add_zero (f.atI x)
  add_comm f g := ext fun _ x => add_comm (f.atI x) (g.atI x)
  add_assoc f g h := ext fun _ x => add_assoc (f.atI x) (g.atI x) (h.atI x)
  neg_add_cancel f := ext fun _ x => neg_add_cancel (f.atI x)
  nsmul := nsmulRec
  zsmul := zsmulRec

lemma comp_add (f : Tune B C) (g h : Tune A B) :
    f.comp (g + h) = f.comp g + f.comp h :=
  ext fun _ x => map_add f.atI (g.atI x) (h.atI x)

lemma add_comp (f g : Tune B C) (h : Tune A B) :
    (f + g).comp h = f.comp h + g.comp h := rfl

lemma comp_zero (f : Tune B C) : f.comp (0 : Tune A B) = 0 :=
  ext fun _ _ => map_zero f.atI

lemma zero_comp (f : Tune A B) : (0 : Tune B C).comp f = 0 := rfl

def Mono (f : Tune A B) : Prop := ∀ i, Function.Injective (f.atI (i := i))
def Epi (f : Tune A B) : Prop := ∀ i, Function.Surjective (f.atI (i := i))
def Bij (f : Tune A B) : Prop := f.Mono ∧ f.Epi


variable {f : Tune A B}

lemma Mono.cancel (hf : f.Mono) {g h : Tune C A}
    (he : f.comp g = f.comp h) : g = h :=
  ext fun _ x => hf _ (congrArg (fun t : Tune C B => t.atI x) he)

lemma Epi.cancel (hf : f.Epi) {g h : Tune B C}
    (he : g.comp f = h.comp f) : g = h :=
  ext fun i x => by
    obtain ⟨x, rfl⟩ := hf i x
    exact congrArg (fun t : Tune A C => t.atI x) he

lemma Mono.factor (hf : f.Mono) (g : Tune C B)
    (h : ∀ i (x : C i), ∃ y, f.atI y = g.atI x) :
    ∃ k : Tune C A, f.comp k = g := by
  choose l hl using h
  let k₀ (i : Pool) : C i →+ A i :=
    AddMonoidHom.mk' (l i) fun x y =>
      hf i (by rw [map_add, hl, hl, hl, map_add])
  let k : Tune C A := {
    atI := k₀ _
    play {i j} r x := hf i (by
      change f.atI (l i _) = f.atI (A.play r (l j _))
      rw [hl, f.play, hl, g.play]) }
  exact ⟨k, ext hl⟩

lemma Epi.factor (hf : f.Epi) (g : Tune A C)
    (h : ∀ i (x : A i), f.atI x = 0 → g.atI x = 0) :
    ∃ k : Tune B C, k.comp f = g := by
  choose l hl using (show f.Epi from hf)
  let m i x := g.atI (l i x)
  have hm (i) (x : A i) : m i (f.atI x) = g.atI x :=
    sub_eq_zero.mp (by unfold m; rw [← map_sub]; apply h; rw [map_sub, hl, sub_self])
  let k₀ (i : Pool) : B i →+ C i :=
    AddMonoidHom.mk' (m i) fun x y => by
      obtain ⟨x, rfl⟩ := hf i x
      obtain ⟨y, rfl⟩ := hf i y
      rw [← map_add, hm, hm, hm, map_add]
  let k : Tune B C := {
    atI := k₀ _
    play {i j} r x := by
      change m i _ = C.play r (m j _)
      obtain ⟨x, rfl⟩ := hf j x
      rw [← f.play, hm, hm, g.play] }
  exact ⟨k, ext hm⟩

lemma Bij.exists_inv (hf : f.Bij) :
    ∃ g : Tune B A, f.comp g = id B ∧ g.comp f = id A := by
  obtain ⟨g, hg⟩ := hf.1.factor (id B) fun i x => hf.2 i x
  exact ⟨g, hg, hf.1.cancel (by rw [comp_assoc, hg]; rfl)⟩

def Bij.inv (hf : f.Bij) : Tune B A := hf.exists_inv.choose

lemma Bij.inv_comp (hf : f.Bij) : hf.inv.comp f = id A :=
  hf.exists_inv.choose_spec.2

lemma Bij.comp_inv (hf : f.Bij) : f.comp hf.inv = id B :=
  hf.exists_inv.choose_spec.1


lemma Bij.comp {g : Tune B C} (hg : g.Bij) (hf : f.Bij) :
    (g.comp f).Bij :=
  ⟨fun i => (hg.1 i).comp (hf.1 i), fun i => (hg.2 i).comp (hf.2 i)⟩

lemma Bij.symm (hf : f.Bij) : hf.inv.Bij := by
  have hl (i) : Function.LeftInverse (f.atI (i := i)) hf.inv.atI :=
    fun x => congrArg (fun t : Tune B B => t.atI x) hf.comp_inv
  have hr (i) : Function.RightInverse (f.atI (i := i)) hf.inv.atI :=
    fun x => congrArg (fun t : Tune A A => t.atI x) hf.inv_comp
  exact ⟨fun i => (hl i).injective, fun i => (hr i).surjective⟩

lemma Epi.section_of_kernel (hf : f.Epi) (p : Tune A A)
    (hp : f.comp p = 0)
    (hk : ∀ i (x : A i), f.atI x = 0 → p.atI x = x) :
    ∃ s, f.comp s = id B := by
  obtain ⟨s, hs⟩ := hf.factor (id A + -p) (fun i x h => by
    change x + -p.atI x = 0
    rw [hk i x h, add_neg_cancel])
  refine ⟨s, hf.cancel ?_⟩
  rw [← comp_assoc, hs]
  refine ext (fun i x => ?_)
  have hx : f.atI (p.atI x) = 0 :=
    congrArg (fun t : Tune A B => t.atI x) hp
  change f.atI (x + -p.atI x) = f.atI x
  rw [map_add, map_neg, hx, neg_zero, add_zero]

end Tune

end Studio
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
