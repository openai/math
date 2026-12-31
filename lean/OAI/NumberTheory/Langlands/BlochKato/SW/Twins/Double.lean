module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Guard
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
# Swapping cables

Gate on tape with extra marker strip. Also padded with one more
passive marker strip for the office ghost. Exact fixed-point lemma when
two strips have invariant joint state.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open _root_.MeasureTheory Filter Cal Probability.Langlands.Cov _root_.Matrix
open scoped Classical Topology ComplexOrder Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius
open EN Lab Assay
open scoped RealInnerProductSpace
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1} {T : Type} {H : Hall B T} [Fintype T]
  {r : Roll K} {k : ℕ}

namespace Twins

variable (B) (T) (k)
abbrev Twin := (DeckTape B T k).prod (DeckTape B T k)
abbrev Stack := (Tape B T k).prod (DeckTape B T k)
abbrev Ghost := (Tape B T k).prod (Twin B T k)

variable {B T k}

def side (s : Finset (Cable T)) (a b : DeckTape B T k) : DeckTape B T k :=
  fun i => if i.1 ∈ s then b i else a i

@[simp] lemma side_apply (s) (a b : DeckTape B T k) (i) :
    side s a b i = if i.1 ∈ s then b i else a i := rfl

lemma invol (s) (a b : DeckTape B T k) :
    side s (side s a b) (side s b a) = a := by
  funext i
  by_cases i.1 ∈ s <;> simp [*]

variable (B k)
def send (s : Finset (Cable T)) : Gate (Twin B T k) (Twin B T k) where
  toEquiv := {
    toFun z := (side s z.1 z.2, side s z.2 z.1)
    invFun z := (side s z.1 z.2, side s z.2 z.1)
    left_inv _ := Prod.ext (invol ..) (invol ..)
    right_inv _ := Prod.ext (invol ..) (invol ..)
  }
  isMap' := trivial

def switch (s : Finset (Cable T)) : Gate (Stack B T k) (Stack B T k) :=
  (Gate.assoc ..).trans (((Gate.refl _).prod (send B k s)).trans (Gate.assoc ..).symm)

def tell (s : Finset (Cable T)) : Gate (Ghost B T k) (Ghost B T k) :=
  (Gate.assoc ..).symm.trans (((switch B k s).prod (Gate.refl _)).trans (Gate.assoc ..))

variable {B k}

lemma switch_symm (B : Movie K n 1) (k) (s : Finset (Cable T)) :
    (switch B k s).symm = switch B k s := rfl

lemma switch_apply (s) (x : Stack B T k) : switch B k s x =
    ((x.1.1,side s x.1.2 x.2),side s x.2 x.1.2) := rfl

lemma tell_apply (s) (x : Ghost B T k) : tell B k s x =
    ((x.1.1,side s x.1.2 x.2.1),side s x.2.1 x.1.2,x.2.2) := rfl

lemma flips : Flips (tell (T:=T) B k) := by
  constructor
  · refine Gate.ext fun x => ?_
    rw [tell_apply]
    refine Prod.ext (Prod.ext rfl ?_) (Prod.ext ?_ rfl) <;>
      dsimp only <;> funext <;> simp
  · intro i
    refine Gate.ext fun x => ?_
    rw [Gate.trans_apply,tell_apply,tell_apply]
    exact Prod.ext (Prod.ext rfl (invol ..)) (Prod.ext (invol ..) rfl)
  · intro s i
    refine Gate.ext fun x => ?_
    simp only [Gate.trans_apply,tell_apply]
    refine Prod.ext (Prod.ext rfl ?_) (Prod.ext ?_ rfl) <;>
      dsimp only <;> funext j <;> simp only [side_apply] <;> split_ifs <;> rfl
  · intro _ s i hi
    refine Gate.ext fun x => ?_
    simp only [Gate.trans_apply,tell_apply]
    refine Prod.ext (Prod.ext rfl ?_) (Prod.ext ?_ rfl) <;>
      dsimp only <;> funext j <;> by_cases e : j.1 = i <;> simp [e,hi]

variable {G : Geo finiteKit}

def Stable (z : State G (DeckTape B T k)) :=
  ∀ c : Cable T, push (send B k {c}) (z ⊗ₑ z) = z ⊗ₑ z

lemma stable_zero : Stable (0 : State G (DeckTape B T k)) :=
  fun _ => by rw [zero_tens_zero,push_zero]

lemma Stable.swaps {z : State G (DeckTape B T k)} (h : Stable z) :
    Swaps (tell (T:=T) B k) z := by
  refine ⟨flips, Gate.ext fun x => ?_, ?_⟩
  · rw [tell_apply,Gate.shuffle_apply]
    refine Prod.ext (Prod.ext rfl ?_) (Prod.ext ?_ rfl) <;>
      exact funext fun j => ite_eq_left (Finset.mem_univ j.1)
  · intro c y
    rw [tell,push_trans,push_assoc_symm,push_trans,push_prod,push_refl,switch,
      push_trans,push_assoc,push_trans,push_prod,push_refl,h c,push_assoc_symm,push_assoc]

/-- Distance from switched state after passive extension. -/
def delta (c : Cable T) (x : State G (Tape B T k)) :=
  dist (x ⊗ₑ 0) (push (tell B k {c}) (x ⊗ₑ 0))

lemma delta_stack (c) (x : State G (Tape B T k)) :
    delta c x = dist (x ⊗ₑ 0) (push (switch B k {c}) (x ⊗ₑ 0)) := by
  rw [delta,← zero_tens_zero, tell,push_trans,push_assoc_symm,push_trans,push_prod,push_refl,
    ← push_assoc, dist_push,dist_tens_tens_right]

lemma delta_passive (c : Cable T) (x : State G (Voice B k)) :
    delta c (x ⊗ₑ 0) = 0 := by
  rw [delta, ← zero_tens_zero G (DeckTape B T k) (DeckTape B T k),
    stable_zero.swaps.fixes, dist_self]

end Twins

end OAI.NumberTheory.Langlands.BlochKato.SW
