module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid.Basics
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.DepthAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TranslateCompat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalSubrank

/-!
Left adjoints transporting slot cuts to an arbitrary larger width,
recentering support on a suffix [-d,0]. They will ultimately let us descend
inequalities *exactly*, including the age error, from an infinite-width
generic computation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape

open Arith Place
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {p q : Nat.Primes} {B C : Box L} {a b d u u' w w' : ℝ}

abbrev SlotCut (t : Tape P L) (p) (B) (u a b) :=
  Sb ((P.place p).reduce a b (t.S B u).obj)

structure Balloon (t : Tape P L) (p) where
  ht : t.Valid
  hp : p ∈ t.uses
  q : Nat.Primes
  hq : q ∈ t.uses
  ne : q ≠ p

lemma Valid.balloon (ht : t.Valid) (hp : p ∈ t.uses) : Nonempty (Balloon t p) := by
  obtain ⟨q,hq,ne⟩ := ht.exists_other p
  exact ⟨⟨ht,hp,q,hq,ne⟩⟩

namespace Balloon

variable (k : Balloon t p)

lemma recenter (dt : b - a = d) : width a b = width (-d) 0 := by simp [width,dt]

lemma iso (h : u ≤ u') : (t.radSR p k.q B u u' a b).IsIso :=
  k.ht.radSR_iso k.hp k.hq k.ne B h _ _

def up (dt : b - a = d) (u') (x : t.SlotCut p B u a b) : t.SlotCut p B u' (-d) 0 :=
  (P.place p).translate (recenter dt) (t.S B u').obj
    ((t.radSR p k.q B u u' a b).push x)

variable (dt : b - a = d)

lemma up_bot : k.up dt u' (⊥ : t.SlotCut p B u a b) = ⊥ := by
  rw [up,Mor.push_bot,map_bot]

lemma up_top (h : u ≤ u') : k.up dt u' (⊤ : t.SlotCut p B u a b) = ⊤ := by
  rw [up,Mor.push_top,(k.iso h).epic.range,map_top]

lemma up_sup (x y : t.SlotCut p B u a b) :
    k.up dt u' (x ⊔ y) = k.up dt u' x ⊔ k.up dt u' y := by
  unfold up
  rw [Mor.push_sup,map_sup]

lemma up_inf (h : u ≤ u') (x y : t.SlotCut p B u a b) :
    k.up dt u' (x ⊓ y) = k.up dt u' x ⊓ k.up dt u' y := by
  unfold up
  rw [(k.iso h).monic.push_inf,map_inf]

lemma gap (h : u ≤ u') (e : (P.place p).Eval) (x y : t.SlotCut p B u a b) :
    e.gap (k.up dt u' x) (k.up dt u' y) = e.gap x y := by
  rw [up,up,e.gap_translate,e.gap_gc (isLocal_reduce ..) (isLocal_reduce ..),
    (k.iso h).monic.pull_push]

lemma pull_of_square (hu : u ≤ u') (hw : w ≤ w') {a₂ b₂ : ℝ}
    {f : Mor (P.reduce p a b (t.S B u).obj) (P.reduce p a₂ b₂ (t.S C w).obj)}
    {g : Mor (P.reduce p a b (t.S B u').obj) (P.reduce p a₂ b₂ (t.S C w').obj)}
    (comm : f ≫ₐ t.radSR p k.q C w w' a₂ b₂ = t.radSR p k.q B u u' a b ≫ₐ g)
    (x : t.SlotCut p C w a₂ b₂) :
    (t.radSR p k.q B u u' a b).push (f.pull x) =
      g.pull ((t.radSR p k.q C w w' a₂ b₂).push x) := by
  apply (k.iso hu).epic.pull_injective
  rw [(k.iso hu).monic.pull_push,← Mor.seq_pull,← comm,Mor.seq_pull,(k.iso hw).monic.pull_push]

lemma up_res (hu : u ≤ u') (bc : C ≤ B) (x) :
    k.up dt u' ((t.resR p B C u a b).pull x) =
      (t.resR p B C u' (-d) 0).pull (k.up dt u' x) := by
  rw [up,k.pull_of_square hu hu (k.ht.radS_resR p k.hq bc hu a b).symm]
  exact (P.place p).translate_pull _ (t.res B C u') _

lemma up_ageTail (hu : u ≤ u') (c) :
    k.up dt u' (t.ageTail p B u a b c) = t.ageTail p B u' (-d) 0 c := by
  unfold ageTail
  split
  · rw [← Mor.pull_bot,k.up_res dt hu _,k.up_bot,Mor.pull_bot]
    exact ⟨le_rfl,min_le_right ..⟩
  · exact k.up_top dt hu

lemma rad_square (le : u ≤ w) (hu : u ≤ u') (dd : w-u = w'-u') :
    t.radSR p p B u w a b ≫ₐ t.radSR p k.q B w w' a b =
      t.radSR p k.q B u u' a b ≫ₐ t.radSR p p B u' w' a b := by
  unfold radSR
  rw [← AF.map_seq,← AF.map_seq,k.ht.radS_comm B k.hp k.hq le hu dd]

lemma up_rad_pull (le : u ≤ w) (hu : u ≤ u') (dd : w-u = w'-u') (x) :
    k.up dt u' ((t.radSR p p B u w a b).pull x) =
      (t.radSR p p B u' w' (-d) 0).pull (k.up dt w' x) := by
  have hw : w ≤ w' := by linarith
  rw [up,k.pull_of_square hu hw (k.rad_square le hu dd)]
  exact (P.place p).translate_pull _ (t.radS p B u' w') _

lemma up_rad_push (le : u ≤ w) (hu : u ≤ u') (dd : w-u = w'-u') (x) :
    k.up dt w' ((t.radSR p p B u w a b).push x) =
      (t.radSR p p B u' w' (-d) 0).push (k.up dt u' x) := by
  rw [up,← Mor.seq_push,k.rad_square le hu dd,Mor.seq_push]
  exact (P.place p).translate_push _ (t.radS p B u' w') _

lemma up_ker (le : u ≤ w) (hu : u ≤ u') (dd : w-u = w'-u') :
    k.up dt u' (t.radSR p p B u w a b).ker = (t.radSR p p B u' w' (-d) 0).ker := by
  rw [← Mor.pull_bot,k.up_rad_pull dt le hu dd,k.up_bot,Mor.pull_bot]

lemma up_range (le : u ≤ w) (hu : u ≤ u') (dd : w-u = w'-u') :
    k.up dt w' (t.radSR p p B u w a b).range = (t.radSR p p B u' w' (-d) 0).range := by
  rw [← Mor.push_top,k.up_rad_push dt le hu dd,k.up_top dt hu,Mor.push_top]

end Balloon

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape
