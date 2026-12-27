module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.WPSpec
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TwoPack.Peel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TwoPack.Hall
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WPFinite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Waltz.HodgeWP

/-!
# Pairing and copairing through the same pair of pools
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TwoPack
open _root_.CategoryTheory CategoryTheory Log Pack

open Collar

variable (C : Context) (X Y Z : Primary)
variable (f : X.obj.tensor Y.obj ⟶ Z.obj) (r : Z.obj ⟶ X.obj.tensor Y.obj)

abbrev coVP (j : (w C).Ticket X) :=
  let a := w C
  (a.right Z).ink (a.both X Y) (a.coWP (bounded C) X Y Z j r)

private lemma unit {R : Type*} [Ring R] (g : Change (rack C) R) (P : Pool C) :
    Proj.Hom.matrix (𝟙 ((g.out (S C)).X P)) = 1 := by
  ext i k
  have e : i = k := by cases i; cases k; rfl
  rw [e, Matrix.one_apply_eq]
  exact (simple' P g).one k k

lemma couples : Pool.Couples C X Y Z f := by
  obtain ⟨j⟩ := (w C).ticket X
  obtain ⟨F,h,b⟩ := weave (a := D C X) (b := D C Y) (c := S C) (d := D C Z)
    ((w C).wpVP X Y Z j f).raw
    (((w C).wpVP X Y Z j f).shows (DD C X Y) (SD C Z))
  let G := fun z => peel (.id _) (peelL Z z) (F z)
  have hh := shows_peel (fun _ => .id _) (peelL Z) h
  refine ⟨fun z => (G z).matrix, fun z => ⟨hh.over z, (G z).left_matrix, (G z).right_matrix,
    fun p x y u hu => ?_, fun x y u hx e => ?_⟩, hh.good⟩
  · have s := ((jet z.P X p x).prod (z := z) (jet z.Q Y p y)).comp ((b z).change (vertical C p))
    have t := (Thread.id z.P ((vertical C p).out (S C))).prod (z := z) (jet z.Q Z p u)
    have k := s.eq t (full ..) (fun _ _ => (w C).wp_finite (bounded C) X Y Z j f _ p x y u hu)
    rw [unit] at k
    exact (congrArg cutRow k).trans (cutRow_kron _)
  · have s := ((period z.P X x).prod (z := z) (period z.Q Y y)).comp ((b z).change (arch C))
    have t := (Thread.id z.P ((arch C).out (S C))).prod (z := z) (period z.Q Z u)
    have k := s.eq t (full ..) (fun _ _ =>
      (w C).wp_arch X Y Z j f _ (.inl rfl) (.inl rfl) x y u hx e)
    rw [unit] at k
    exact (congrArg cutRow k).trans (cutRow_kron _)

lemma decouples : Pool.Decouples C X Y Z r := by
  obtain ⟨j⟩ := (w C).ticket X
  obtain ⟨F,h,b⟩ := weave (a := S C) (b := D C Z) (c := D C X) (d := D C Y)
    (coVP C X Y Z r j).raw ((coVP C X Y Z r j).shows (SD C Z) (DD C X Y))
  let G := fun z => peel (peelL Z z) (.id _) (F z)
  have hh := shows_peel (peelL Z) (fun _ => .id _) h
  refine ⟨fun z => (G z).matrix, fun z => ⟨hh.over z, (G z).left_matrix, (G z).right_matrix,
    ?_⟩, hh.good⟩
  intro p u ι _ x y hu
  have s := ((Thread.id z.P ((vertical C p).out (S C))).prod (z := z) (jet z.Q Z p u)).comp
    ((b z).change (vertical C p))
  have t := Loom.sum (fun i =>
    (jet z.P X p (x i)).prod (z := z) (jet z.Q Y p (y i)))
  have k := s.eq t (full ..) (fun _ _ => (w C).coWP_finite (bounded C) X Y Z j r _ p u x y hu)
  rw [unit] at k
  exact (cutCol_pad ..).trans k

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TwoPack
