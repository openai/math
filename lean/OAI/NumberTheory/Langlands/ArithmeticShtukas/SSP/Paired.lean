module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.GateOps
public import OAI.Probability.Langlands.Amal.Tuple
public import OAI.NumberTheory.Langlands.BiproDefs
public import Mathlib.Data.Fintype.BigOperators
import OAI.NumberTheory.Langlands.AcReassociation
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.Active.ActiveBasic

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP

open Probability.Langlands

/-!
## Rank pairing

Pairing registers equality of ranks of word tests. `Natural` says actions
can slide through active coefficients from the source.
-/

open scoped Ac
variable {A B C : Ac.{0}} [Tensor A] [Tensor B] [Tensor C]
  {S T R : Store.{0}} (W : Stock A S) {V : Stock B T} {U : Stock C R}
  {Λ I J : Type} [Fintype I] [Fintype J] {X Y Z : A}

def line (x : Λ → Shelf W) (X : A) (w : List Λ) : W.arr X X :=
  action W ((⟨_,x⟩ : Amal.Tuple Λ W.C).word w) X

theorem action_seq (x y : Shelf W) (X) :
    action W (x ≫ₐ y) X = action W x X ≫ₐ action W y X := by
  apply (W.F.map_isIso (tLUnit X).hom_isIso).cancel_left.mp
  rw [into_action, raₐ% into_action, into_action, W.A.wr_seq, Mor.seq_assoc]

theorem line_nil (x : Λ → Shelf W) (X) : line W x X [] = aid _ := by
  apply (W.F.map_isIso (tLUnit X).hom_isIso).cancel_left.mp
  rw [line, into_action, Amal.Tuple.word, Active.wr_aid, Mor.seq_aid,Mor.aid_seq]

theorem line_cons (x : Λ → Shelf W) (X) (l) (w) :
    line W x X (l::w) = action W (x l) X ≫ₐ line W x X w := by
  unfold line; rw [Amal.Tuple.word, action_seq]

theorem line_append (x : Λ → Shelf W) (X) (w w') :
    line W x X (w++w') = line W x X w ≫ₐ line W x X w' := by
  induction w with
  | nil => rw [List.nil_append,line_nil,Mor.aid_seq]
  | cons l w h => rw [List.cons_append,line_cons,line_cons,h,Mor.seq_assoc]

namespace Gate

variable {W} (g : Gate W V) (x y : Λ → Shelf V)

def run (w : I → List Λ) (f : I → W.arr X Y) : V.arr (g.j X) (g.j Y) :=
  ∑ i, line V x (g.j X) (w i) ≫ₐ g.map (f i)

def Natural : Prop :=
  ∀ ⦃X Y⦄ (l : Λ) (f : W.arr X Y),
    action V (x l) (g.j X) ≫ₐ g.map f = g.map f ≫ₐ action V (x l) (g.j Y)

structure Paired : Prop where
  left : g.Natural x
  right : g.Natural y
  test {I : Type} [Fintype I] (w : I → List Λ) {X Y} (f : I → W.arr X Y) :
    (len V.C).rk (g.run x w f) = (len V.C).rk (g.run y w f)

theorem map_sum (s : Finset Λ) (f : Λ → W.arr X Y) :
    g.map (∑ i ∈ s, f i) = ∑ i ∈ s, g.map (f i) :=
  g.see.map_sum (X := W.on X) (Y := W.on Y) s f

theorem map_neg (f : W.arr X Y) : g.map (-f) = - g.map f :=
  g.see.map_neg (X := W.on X) (Y := W.on Y) f

theorem map_line (z : Λ → Shelf W) (X : A) (w) :
    g.map (line W z X w) = line V (fun l => g.send (z l)) (g.j X) w := by
  induction w with
  | nil => rw [line_nil,line_nil,map_aid]
  | cons _ _ h => rw [line_cons,line_cons,map_seq,map_action,h]

theorem map_rank [W.Sound] [V.Sound] (f : W.arr X Y) :
    (len V.C).rk (g.map f) = (len W.C).rk f :=
  let f' : Mor (W.on X) (W.on Y) := f
  (g.see_scales.rk_eq f').trans (W.realize_scales.rk_eq f').symm

theorem map_run (k : Gate V U) (w : I → List Λ) (f : I → W.arr X Y) :
    k.map (g.run x w f) = (g.seq k).run (fun l => k.send (x l)) w f := by
  unfold run; simp only [map_sum,map_seq,map_line]; rfl

variable {g x y}

theorem Natural.line_slide (h : g.Natural x) (w) (f : W.arr X Y) :
    line V x (g.j X) w ≫ₐ g.map f = g.map f ≫ₐ line V x (g.j Y) w := by
  induction w with
  | nil => rw [line_nil,line_nil,Mor.aid_seq,Mor.seq_aid]
  | cons _ _ e => rw [line_cons,line_cons,Mor.seq_assoc,e,raₐ% h _ f]

theorem Natural.pre (h : g.Natural x) (a : Gate U W) :
    (a.seq g).Natural x := fun _ _ l f => h l (a.map f)

theorem Paired.pre (h : g.Paired x y) (a : Gate U W) :
    (a.seq g).Paired x y :=
  ⟨h.left.pre a, h.right.pre a, fun w _ _ f => h.test w (fun i => a.map (f i))⟩

theorem Natural.post (h : g.Natural x) (k : Gate V U) :
    (g.seq k).Natural (fun l => k.send (x l)) := by
  intro X Y l f
  have e := congrArg k.map (h l f)
  rw [map_seq,map_seq,map_action,map_action] at e
  exact e

theorem Paired.post [V.Sound] [U.Sound] (h : g.Paired x y) (k : Gate V U) :
    (g.seq k).Paired (fun l => k.send (x l)) (fun l => k.send (y l)) :=
  ⟨h.left.post k, h.right.post k, by
    intro I _ w X Y f
    rw [← map_run, ← map_run, map_rank, map_rank, h.test]⟩

variable (g x)

theorem run_const (f : W.arr X Y) :
    g.run x (fun _ : Unit => []) (fun _ => f) = g.map f := by
  simp [run,line_nil]

theorem run_letter (X) (l) :
    g.run x (fun _ : Unit => [l]) (fun _ => aid (W.F X)) =
      action V (x l) (g.j X) := by
  simp only [run,line_cons,line_nil,map_aid,Mor.seq_aid]
  simp

theorem run_neg (w : I → List Λ) (f : I → W.arr X Y) :
    g.run x w (fun i => - f i) = - g.run x w f := by
  simp [run,map_neg]

theorem run_sum (w : I → List Λ) (w' : J → List Λ)
    (f : I → W.arr X Y) (f' : J → W.arr X Y) :
    g.run x (Sum.elim w w') (Sum.elim f f') = g.run x w f + g.run x w' f' := by
  simp [run,Fintype.sum_sum_type]

theorem run_prod (h : g.Natural x) (w : I → List Λ) (w' : J → List Λ)
    (f : I → W.arr X Y) (f' : J → W.arr Y Z) :
    g.run x (fun p : I × J => w p.1 ++ w' p.2) (fun p => f p.1 ≫ₐ f' p.2) =
      g.run x w f ≫ₐ g.run x w' f' := by
  unfold run
  rw [Fintype.sum_prod_type,Mor.sum_seq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Mor.seq_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [line_append,map_seq,Mor.seq_assoc,raₐ% h.line_slide,Mor.seq_assoc]

end Gate
end OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP
