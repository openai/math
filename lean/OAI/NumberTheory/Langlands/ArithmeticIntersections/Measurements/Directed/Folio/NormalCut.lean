module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Caps.Split
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Batch
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.PortsBasic
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.CategoryTheory.Langlands.TensorBiadditivity
import OAI.NumberTheory.Langlands.AcBasic

/-!
# Cut lemma for schedule normalization

Closely following `Pricing.Caps.Split`; now require also that the map out of
the cut memory runs at the later ports.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio

open scoped Ac IsoA
open Pricing.Caps

variable {C : Ac.{0}} [Tensor C]

section

variable {r : ℝ} {A B D A' B' : C} {X Y Z X' Y' : Ports C}

def Through (r : ℝ) (X Y : Ports C)
    (f : Mor (A ⊗ₒ X.obj) (B ⊗ₒ Y.obj)) : Prop :=
  ∃ (M : C) (p : Mor A (B ⊗ₒ M)) (q : Mor (M ⊗ₒ X.obj) Y.obj),
    f = stage p q ∧ Runs (.leaf M r ⊗ₚ X) Y q

namespace Through

private lemma prep {U V : Ports C} {M : C} {q : Mor (M ⊗ₒ U.obj) V.obj}
    (h : Runs (.leaf M r ⊗ₚ U) V q) {N : C} (u : Mor N M) :
    Runs (.leaf N r ⊗ₚ U) V (u ▷ₐ U.obj ≫ₐ q) :=
  Runs.seq (Runs.tensor (.forward (fun _ _ => le_rfl)) (.id _)) h

private lemma enter (r : ℝ) (X : Ports C) (M N : C) :
    Runs (.leaf (M ⊗ₒ N) r ⊗ₚ X) ((.leaf M r ⊗ₚ .leaf N r) ⊗ₚ X) (aid _) := by
  rw [← tMap_aid]
  exact .tensor (.forward (by rintro _ (_|_) <;> exact le_rfl)) (.id _)

variable {f : Mor (A ⊗ₒ X.obj) (B ⊗ₒ Y.obj)}

lemma seq {g : Mor (B ⊗ₒ Y.obj) (D ⊗ₒ Z.obj)}
    (a : Through r X Y f) (b : Through r Y Z g) :
    Through r X Z (f ≫ₐ g) := by
  obtain ⟨M,p,q,rfl,h⟩ := a
  obtain ⟨N,s,t,rfl,k⟩ := b
  refine ⟨N ⊗ₒ M,p ≫ₐ s ▷ₐ M ≫ₐ (tAssoc ..).hom,
    (tAssoc ..).hom ≫ₐ N ◁ₐ q ≫ₐ t,by unfold stage; strings,?_⟩
  rw [← Mor.aid_seq ((_ : Mor ..) ≫ₐ _)]
  exact (enter ..).seq (.seq (.rewire (.assoc ..)) (.seq (.tensor (.id _) h) k))

lemma tensor {g : Mor (A' ⊗ₒ X'.obj) (B' ⊗ₒ Y'.obj)}
    (a : Through r X Y f) (b : Through r X' Y' g) :
    Through r (X ⊗ₚ X') (Y ⊗ₚ Y')
      ((tInterchange ..).inv ≫ₐ f ⊗ₐ g ≫ₐ (tInterchange ..).hom) := by
  obtain ⟨M,p,q,rfl,h⟩ := a
  obtain ⟨N,s,t,rfl,k⟩ := b
  refine ⟨M ⊗ₒ N,p ⊗ₐ s ≫ₐ (tInterchange ..).hom,
    (tInterchange ..).inv ≫ₐ q ⊗ₐ t,by unfold stage tInterchange; strings,?_⟩
  rw [← Mor.aid_seq ((_ : Mor ..) ≫ₐ _)]
  exact (enter ..).seq (.seq (.rewire (.symm (.inter ..))) (.tensor h k))

lemma pure (f : Mor A B) {g} (h : Runs X Y g) : Through r X Y (f ⊗ₐ g) := by
  refine ⟨tUnit C,f ≫ₐ (tRUnit _).inv,(tLUnit _).hom ≫ₐ g,by unfold stage; strings,?_⟩
  refine Runs.seq ?_ h
  have u : Runs (.leaf (tUnit C) r) .one (aid _) := .forward fun _ i => i.elim
  simpa using (u.tensor (Runs.id X)).seq (.rewire (.lunit _))

lemma zero : Through r X Y (0 : Mor (A ⊗ₒ X.obj) (B ⊗ₒ Y.obj)) := by
  simpa using pure (r := r) (0 : Mor A B) (Runs.zero X Y)

private lemma plus {S T M : C} (p q : Mor A (B ⊗ₒ M)) (s : Mor (M ⊗ₒ S) T) :
    stage (p+q) s = stage p s + stage q s := by
  rw [stage,add_tMap,Mor.add_seq]

lemma add {g : Mor (A ⊗ₒ X.obj) (B ⊗ₒ Y.obj)}
    (a : Through r X Y f) (b : Through r X Y g) :
    Through r X Y (f+g) := by
  obtain ⟨M,p,q,rfl,h⟩ := a
  obtain ⟨N,s,t,rfl,k⟩ := b
  refine ⟨bip M N,(p ≫ₐ B ◁ₐ bip.inl) + (s ≫ₐ B ◁ₐ bip.inr),_,?_,
    Runs.add (prep h bip.fst) (prep k bip.snd)⟩
  rw [plus,Bridge.slide,Bridge.slide]
  simp [Mor.seq_add, ← Mor.seq_assoc, ← tMap_seq]

private lemma no_late (fy : ∀ j, r ≤ Y.time j) (f : Mor (A ⊗ₒ tUnit C) (B ⊗ₒ Y.obj)) :
    Through r .one Y f :=
  ⟨Y.obj,(tRUnit _).inv ≫ₐ f,(tRUnit _).hom,by unfold stage; strings,
    .forward (by rintro (_|i); exact fy; exact Empty.elim i)⟩

private lemma no_early (fy : ∀ j, r ≤ Y.time j) (h : ∀ i j, X.time i ≤ Y.time j)
    (f : Mor (A ⊗ₒ X.obj) (tUnit C ⊗ₒ Y.obj)) : Through r X Y f :=
  ⟨A,(tLUnit _).inv,f ≫ₐ (tLUnit _).hom,by unfold stage; strings,
    .forward (by rintro (_|i); exact fy; exact h i)⟩

lemma early (fy : ∀ j, r ≤ Y.time j) (e : IsoA X.obj (tUnit C)) : Through r X Y f := by
  have re : Runs X .one e.hom := .forward fun _ j => j.elim
  have p := (pure (aid A) re).seq (no_late fy (A ◁ₐ e.inv ≫ₐ f))
  rwa [← Mor.seq_assoc,← tMap_seq,e.hom_inv,Mor.seq_aid,tMap_aid,Mor.aid_seq] at p

lemma late (fy : ∀ j, r ≤ Y.time j) (h : ∀ i j, X.time i ≤ Y.time j)
    (e : IsoA B (tUnit C)) : Through r X Y f := by
  have p := (no_early fy h (f ≫ₐ e.hom ▷ₐ Y.obj)).seq (pure e.inv (.id Y))
  rwa [Mor.seq_assoc,← tMap_seq,e.hom_inv,Mor.seq_aid,tMap_aid,Mor.seq_aid] at p

end Through

end

def Each (P : Ports C) (p : ℝ → Prop) : Prop := ∀ i, p (P.time i)

omit [Tensor C] in
lemma each_pair (P Q : Ports C) (p) : Each (P ⊗ₚ Q) p ↔ Each P p ∧ Each Q p :=
  ⟨fun h => ⟨fun i => h (.inl i), fun i => h (.inr i)⟩,
    fun h => by rintro (i|i); exact h.1 i; exact h.2 i⟩

lemma each_rewire {P Q : Ports C} {e} (h : Rewire P Q e) (p) : Each P p ↔ Each Q p := by
  have u : Each (.one : Ports C) p := fun i => i.elim
  induction h with
  | refl => rfl
  | symm _ a => exact a.symm
  | trans _ _ a b => exact a.trans b
  | tensor _ _ a b => simp only [each_pair,a,b]
  | assoc => simp only [each_pair,and_assoc]
  | braid => simp only [each_pair,and_comm]
  | lunit => simp only [each_pair,u,true_and]
  | runit => simp only [each_pair,u,and_true]

lemma each_split (r : ℝ) {P : Ports C} {p} (h : Each P p) :
    Each (splitAt r P).early p ∧ Each (splitAt r P).late p :=
  (each_pair ..).mp ((each_rewire (split_right r P).rewire p).mp h)

namespace Twice

open Cut

variable {r : ℝ} {X Y Z X' Y' : C}
variable {x : Cut X} {y : Cut Y} {z : Cut Z} {x' : Cut X'} {y' : Cut Y'}

private def Both (r : ℝ) (x : Cut X) (y : Cut Y) (e : IsoA X Y) :=
  Through r x.late y.late (x.sort y e.hom) ∧ Through r y.late x.late (y.sort x e.inv)

private lemma both {e : IsoA X Y}
    (a : IsoA x.early.obj y.early.obj) {b : IsoA x.late.obj y.late.obj}
    (hb : Rewire x.late y.late b)
    (h : e.hom ≫ₐ y.iso.hom = x.iso.hom ≫ₐ a.hom ⊗ₐ b.hom) : Both r x y e := by
  have u : e ≫ᵢₐ y.iso = x.iso ≫ᵢₐ a ⊗ᵢₐ b := IsoA.ext h
  have g : y.iso.inv ≫ₐ e.inv = a.inv ⊗ₐ b.inv ≫ₐ x.iso.inv := congrArg IsoA.inv u
  rw [Both,sort,h,IsoA.inv_hom_seq,sort,← Mor.seq_assoc,g,Mor.seq_assoc,
    IsoA.inv_hom,Mor.seq_aid]
  exact ⟨.pure _ (.rewire hb), .pure _ (.rewire hb.symm)⟩

local macro "diagram" : tactic =>
  `(tactic| (dsimp only [pair,one,tInterchange,Ports.obj,Ports.pair]; strings))

private lemma assoc (x : Cut X) (y : Cut Y) (z : Cut Z) :
    Both r ((x.pair y).pair z) (x.pair (y.pair z)) (tAssoc ..) :=
  both (tAssoc ..) (.assoc ..) (by diagram)

private lemma braid (x : Cut X) (y : Cut Y) :
    Both r (x.pair y) (y.pair x) (tBraid ..) :=
  both (tBraid ..) (.braid ..) (by diagram)

private lemma lunit (x : Cut X) :
    Both r (one.pair x) x (tLUnit _) :=
  both (tLUnit _) (.lunit _) (by diagram)

private lemma runit (x : Cut X) :
    Both r (x.pair one) x (tRUnit _) :=
  both (tRUnit _) (.runit _) (by diagram)

private lemma tri_seq {f : Mor X Y} {g : Mor Y Z}
    (a : Through r x.late y.late (x.sort y f)) (b : Through r y.late z.late (y.sort z g)) :
    Through r x.late z.late (x.sort z (f ≫ₐ g)) := by rw [sort_seq f g y]; exact a.seq b

private lemma tri_tensor {f : Mor X Y} {g : Mor X' Y'}
    (a : Through r x.late y.late (x.sort y f)) (b : Through r x'.late y'.late (x'.sort y' g)) :
    Through r (x.pair x').late (y.pair y').late ((x.pair x').sort (y.pair y') (f ⊗ₐ g)) := by
  rw [sort_tensor]
  exact a.tensor b

private lemma refl (x : Cut X) :
    Both r x x (.refl _) :=
  both (.refl _) (.refl _) (by simp)

end Twice

variable (r : ℝ) {P Q : Ports C}

private lemma split_rewire {e} (h : Rewire P Q e) :
    Twice.Both r (splitAt r P) (splitAt r Q) e := by
  induction h with
  | refl => exact Twice.refl _
  | symm _ a => exact ⟨a.2,a.1⟩
  | trans _ _ a b => exact ⟨Twice.tri_seq a.1 b.1,Twice.tri_seq b.2 a.2⟩
  | tensor _ _ a b => exact ⟨Twice.tri_tensor a.1 b.1,Twice.tri_tensor a.2 b.2⟩
  | assoc P Q S => exact Twice.assoc (splitAt r P) (splitAt r Q) (splitAt r S)
  | braid P Q => exact Twice.braid (splitAt r P) (splitAt r Q)
  | lunit => exact Twice.lunit _
  | runit => exact Twice.runit _

lemma split_through {f} (h : Runs P Q f) :
    Through r (splitAt r P).late (splitAt r Q).late ((splitAt r P).sort (splitAt r Q) f) := by
  induction h with
  | zero =>
    rw [Cut.sort,Mor.zero_seq,Mor.seq_zero]
    exact .zero
  | add _ _ a b =>
    rw [Cut.sort,Mor.add_seq,Mor.seq_add]
    exact a.add b
  | seq _ _ a b => exact Twice.tri_seq a b
  | tensor _ _ a b => exact Twice.tri_tensor a b
  | rewire h => exact (split_rewire r h).1
  | @forward P Q _ h =>
    by_cases u : ∀ i, P.time i < r
    · obtain ⟨e⟩ := (split_right r P).front u
      exact .early (split_right r Q).late e
    · obtain ⟨i,g⟩ := not_forall.mp u
      obtain ⟨e⟩ := (split_right r Q).back fun j => (not_lt.mp g).trans (h i j)
      have v : Each P (fun s => ∀ j, s ≤ (splitAt r Q).late.time j) :=
        fun i => (each_split r (p := (P.time i ≤ ·)) (h i)).2
      exact .late (split_right r Q).late (each_split r v).2 e

variable {M : C} {t : ℝ}

abbrev regroup {A I J : C} (e : IsoA A (I ⊗ₒ J)) : IsoA (M ⊗ₒ A) ((M ⊗ₒ I) ⊗ₒ J) :=
  (IsoA.tensor (.refl _) e).trans (tAssoc ..).symm

private lemma prepend {X Y : C} (x : Cut X) (y : Cut Y) (f : Mor (M ⊗ₒ X) Y) :
    let a := (Cut.front (.leaf M t)).pair x
    Through r a.late y.late (a.sort y f) →
    Through r x.late y.late ((regroup x.iso).inv ≫ₐ f ≫ₐ y.iso.hom) := by
  intro a h
  have s : (regroup x.iso).inv ≫ₐ f ≫ₐ y.iso.hom =
      a.early.obj ◁ₐ (tLUnit _).inv ≫ₐ a.sort y f := by
    dsimp only [regroup, Cut.sort, a, Cut.front, Cut.pair, tInterchange, Ports.obj, Ports.pair]
    strings
  rw [s]
  exact (Through.pure _ (.rewire (.symm (.lunit x.late)))).seq h

lemma split_memory (tr : t < r) {f} (h : Runs (.leaf M t ⊗ₚ P) Q f) :
    let x := splitAt r P
    let y := splitAt r Q
    Through r x.late y.late ((regroup x.iso).inv ≫ₐ f ≫ₐ y.iso.hom) := by
  intro x y
  apply prepend (M := M) (t := t)
  have e : splitAt r (.leaf M t) = Cut.front (.leaf M t) := by
    change (if t < r then _ else _) = _
    exact ite_eq_left tr
  rw [← e]
  exact split_through r h

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio
