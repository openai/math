module

public import OAI.NumberTheory.Langlands.Fock.Detect
public import OAI.NumberTheory.Langlands.Fock.Basis
import OAI.CategoryTheory.Langlands.TensorTransfer.TransferSeed

/-!
# Inserting a unit for associators and braidings
-/

namespace OAI.NumberTheory.Langlands.Fock

open scoped Ac

variable {C : Ac.{0}}

section

variable {X X' Y Y' Z Z' : C} {f : Mor X X'} {g : Mor Y Y'} {k : Mor Z Z'}

public lemma Tiles.cancel {a : Mor X Y} {a' : Mor X' Y'} {b : Mor Y Z} {b' : Mor Y' Z'}
    {c : Mor X Z} {c' : Mor X' Z'}
    (h : Tiles f k c c') (i : Tiles g k b b')
    (r : a ≫ₐ b = c) (s : a' ≫ₐ b' = c') (e : b'.IsIso) :
    Tiles f g a a' := by
  unfold Tiles at *
  apply e.cancel_right.mp
  rw [Mor.seq_assoc, s, h, Mor.seq_assoc, i, ← Mor.seq_assoc, r]

end

namespace Once

variable {m : BiAF C C C} {o : C} (d : Once m o)

public lemma left {X Y} (f : Mor X Y) :
    Tiles (m.map (aid o) f) f (d.L X).hom (d.L Y).hom :=
  d.Lnat f

public lemma right {X Y} (f : Mor X Y) :
    Tiles (m.map f (aid o)) f (d.R X).hom (d.R Y).hom :=
  d.Rnat f


private def lft (X Y) : IsoA (m (m o X) Y) (m o (m X Y)) :=
  (m.iso (d.L X) (.refl Y)).trans (d.L _).symm

private def mid (X Y) : IsoA (m (m X o) Y) (m X (m o Y)) :=
  (m.iso (d.R X) (.refl Y)).trans (m.iso (.refl X) (d.L Y)).symm

private def rgt (X Y) : IsoA (m (m X Y) o) (m X (m Y o)) :=
  (d.R _).trans (m.iso (.refl X) (d.R Y)).symm

private lemma cut {X Y Z : C} (i : IsoA X Z) (j : IsoA Y Z) :
    (i.trans j.symm).hom ≫ₐ j.hom = i.hom := by simp

private lemma lft_eq (X Y) :
    (d.lft X Y).hom ≫ₐ (d.L _).hom = m.map (d.L X).hom (aid Y) :=
  cut _ _

private lemma mid_eq (X Y) :
    (d.mid X Y).hom ≫ₐ m.map (aid X) (d.L Y).hom = m.map (d.R X).hom (aid Y) :=
  cut (m.iso (d.R X) (.refl Y)) (m.iso (.refl X) (d.L Y))

private lemma rgt_eq (X Y) :
    (d.rgt X Y).hom ≫ₐ m.map (aid X) (d.R Y).hom = (d.R _).hom :=
  cut (d.R _) (m.iso (.refl X) (d.R Y))

private lemma lft_nat {X X' Y Y'} (f : Mor X X') (g : Mor Y Y') :
    Tiles (m.map (m.map (aid o) f) g) (m.map (aid o) (m.map f g))
      (d.lft X Y).hom (d.lft X' Y').hom :=
  (Tiles.mul m (d.left f) (.id g)).cancel (d.left _) (lft_eq ..) (lft_eq ..) (d.L _).hom_isIso

private lemma lm (m : BiAF C C C) (X) {Y Y'} (i : IsoA Y Y') :
    (m.map (aid X) i.hom).IsIso := (m.iso (.refl X) i).hom_isIso

private lemma mid_nat {X X' Y Y'} (f : Mor X X') (g : Mor Y Y') :
    Tiles (m.map (m.map f (aid o)) g) (m.map f (m.map (aid o) g))
      (d.mid X Y).hom (d.mid X' Y').hom :=
  (Tiles.mul m (d.right f) (.id g)).cancel (Tiles.mul m (.id f) (d.left g))
    (mid_eq ..) (mid_eq ..) (lm ..)

private lemma rgt_nat {X X' Y Y'} (f : Mor X X') (g : Mor Y Y') :
    Tiles (m.map (m.map f g) (aid o)) (m.map f (m.map g (aid o)))
      (d.rgt X Y).hom (d.rgt X' Y').hom :=
  (d.right _).cancel (Tiles.mul m (.id f) (d.right g)) (rgt_eq ..) (rgt_eq ..) (lm ..)

private lemma dual12 X : d.lft o X = d.mid o X := by
  apply IsoA.ext
  apply (lm m o (d.L X)).cancel_right.mp
  rw [mid_eq]
  apply (d.L X).hom_isIso.cancel_right.mp
  rw [Mor.seq_assoc, d.Lnat, ← Mor.seq_assoc, lft_eq, d.once]

private lemma dual23 X : d.mid X o = d.rgt X o := by
  apply IsoA.ext
  apply (lm m X (d.L o)).cancel_right.mp
  rw [mid_eq, d.once, rgt_eq]
  apply (d.R X).hom_isIso.cancel_right.mp
  rw [d.Rnat]

private lemma dual13 X : d.lft X o = d.rgt o X := by
  apply IsoA.ext
  apply (lm m o (d.R X)).cancel_right.mp
  rw [rgt_eq]
  apply (d.L X).hom_isIso.cancel_right.mp
  rw [Mor.seq_assoc, d.Lnat, ← Mor.seq_assoc, lft_eq, d.Rnat]

private def inL X : IsoA (m o X) (m X o) := (d.L X).trans (d.R X).symm
private def inR X : IsoA (m X o) (m o X) := (d.R X).trans (d.L X).symm

private lemma inL_eq X : (d.inL X).hom ≫ₐ (d.R X).hom = (d.L X).hom := cut _ _
private lemma inR_eq X : (d.inR X).hom ≫ₐ (d.L X).hom = (d.R X).hom := cut _ _

private lemma inL_nat {X Y} (f : Mor X Y) :
    Tiles (m.map (aid o) f) (m.map f (aid o)) (d.inL X).hom (d.inL Y).hom :=
  (d.left f).cancel (d.right f) (inL_eq ..) (inL_eq ..) (d.R _).hom_isIso

private lemma inR_nat {X Y} (f : Mor X Y) :
    Tiles (m.map f (aid o)) (m.map (aid o) f) (d.inR X).hom (d.inR Y).hom :=
  (d.right f).cancel (d.left f) (inR_eq ..) (inR_eq ..) (d.L _).hom_isIso

end Once

variable {S : Type}

public abbrev extra (o : C) (g : S → C) : Option S → C := fun s => s.elim o g

public inductive Extra (o : C) (g : S → C) (e : ∀ {s t}, Mor (g s) (g t) → Prop) :
    ∀ {s t}, Mor (extra o g s) (extra o g t) → Prop
  | unit : Extra o g e (s := none) (t := none) (aid o)
  | pos {s t} {f : Mor (g s) (g t)} (h : e f) : Extra o g e (s := some s) (t := some t) f

namespace Once

open CategoryTheory.Langlands.TensorTransfer

public theorem insert [QLinear C] {m : BiAF C C C} {o : C} (d : Once m o) {g : S → C}
    {e : ∀ {s t}, Mor (g s) (g t) → Prop} (b : Basis (extra o g) (Extra o g e))
    (a : ∀ x y z, IsoA (m (m (g x) (g y)) (g z)) (m (g x) (m (g y) (g z))))
    (r : ∀ x y, IsoA (m (g x) (g y)) (m (g y) (g x)))
    (na : ∀ {x y z x' y' z' f h k}, e f → e h → e k →
      Tiles (m.map (m.map f h) k) (m.map f (m.map h k)) (a x y z).hom (a x' y' z').hom)
    (nr : ∀ {x y x' y' f h}, e f → e h →
      Tiles (m.map f h) (m.map h f) (r x y).hom (r x' y').hom) :
    ∃ h : Half m o, h.toOnce = d ∧
      (∀ x y z, h.A (g x) (g y) (g z) = a x y z) ∧ (∀ x y, h.B (g x) (g y) = r x y) := by
  let G := extra o g
  let α : ∀ x y z, IsoA (m (m (G x) (G y)) (G z)) (m (G x) (m (G y) (G z)))
    | none, y, z => d.lft (G y) (G z)
    | some x, none, z => d.mid (g x) (G z)
    | some x, some y, none => d.rgt (g x) (g y)
    | some x, some y, some z => a x y z
  let β : ∀ x y, IsoA (m (G x) (G y)) (m (G y) (G x))
    | none, y => d.inL (G y)
    | some x, none => d.inR (g x)
    | some x, some y => r x y
  obtain ⟨A, hA, nA⟩ := b.lift3 b b (graft m m) (graft m m.flip).rotate.rotate α (by
    intro x x' y y' z z' f h k ef eh ek
    cases ef with
    | unit => exact d.lft_nat h k
    | pos hf =>
      cases eh with
      | unit => exact d.mid_nat _ k
      | pos hh =>
        cases ek with
        | unit => exact d.rgt_nat _ _
        | pos hk => exact na hf hh hk)
  obtain ⟨B, hB⟩ := b.lift2 b m m.flip β (by
    intro x x' y y' f h ef eh
    cases ef with
    | unit => exact d.inL_nat h
    | pos hf =>
      cases eh with
      | unit => exact d.inR_nat _
      | pos hh => exact nr hf hh)
  have ta {X X' Y Y' Z Z' : C} (f : Mor X X') (h : Mor Y Y') (k : Mor Z Z') :
      Tiles (m.map (m.map f h) k) (m.map f (m.map h k))
        (A X Y Z).hom (A X' Y' Z').hom := nA f h k
  have tb {X X' Y Y' : C} (f : Mor X X') (h : Mor Y Y') :
      Tiles (m.map f h) (m.map h f) (B.app X Y).hom (B.app X' Y').hom := B.natural f h
  let p := b.gen.probes
  have h1 X Y : A o X Y = d.lft X Y := by
    apply IsoA.ext
    apply Probes.test (.mul m (.mul m (.self o) (p X)) (p Y))
    rintro ⟨⟨_, ⟨x,f⟩⟩, ⟨y,h⟩⟩
    exact Tiles.test (ta (aid o) f h) (d.lft_nat f h) (congrArg IsoA.hom (hA none x y))
  have h2 X Y : A X o Y = d.mid X Y := by
    apply IsoA.ext
    apply Probes.test (.mul m (.mul m (p X) (.self o)) (p Y))
    rintro ⟨⟨⟨x,f⟩, _⟩, ⟨y,h⟩⟩
    have e : α x none y = d.mid (G x) (G y) := by
      cases x with
      | none => exact d.dual12 _
      | some => rfl
    exact Tiles.test (ta f (aid o) h) (d.mid_nat f h)
      (congrArg IsoA.hom ((hA x none y).trans e))
  have h3 X Y : A X Y o = d.rgt X Y := by
    apply IsoA.ext
    apply Probes.test (.mul m (.mul m (p X) (p Y)) (.self o))
    rintro ⟨⟨⟨x,f⟩, ⟨y,h⟩⟩, _⟩
    have e : α x y none = d.rgt (G x) (G y) := by
      cases x with
      | none => exact d.dual13 _
      | some =>
        cases y with
        | none => exact d.dual23 _
        | some => rfl
    exact Tiles.test (ta f h (aid o)) (d.rgt_nat f h)
      (congrArg IsoA.hom ((hA x y none).trans e))
  have h4 X : B.app o X = d.inL X := by
    apply IsoA.ext
    apply Probes.test (.mul m (.self o) (p X))
    rintro ⟨_, ⟨x,f⟩⟩
    exact Tiles.test (tb (aid o) f) (d.inL_nat f) (congrArg IsoA.hom (hB none x))
  have h5 X : B.app X o = d.inR X := by
    apply IsoA.ext
    apply Probes.test (.mul m (p X) (.self o))
    rintro ⟨⟨x,f⟩, _⟩
    have e : β x none = d.inR (G x) := by
      cases x with
      | none =>
        change d.inL o = d.inR o
        rw [inL, inR, d.once]
      | some => rfl
    exact Tiles.test (tb f (aid o)) (d.inR_nat f) (congrArg IsoA.hom ((hB x none).trans e))
  let H : Half m o := {
    toOnce := d
    A := A
    B := B.app
    an := nA
    bn := B.natural
    a1 X Y := by rw [h1]; exact d.lft_eq X Y
    a2 X Y := by rw [h2]; exact d.mid_eq X Y
    a3 X Y := by rw [h3]; exact d.rgt_eq X Y
    b1 X := by rw [h4]; exact d.inL_eq X
    b2 X := by rw [h5]; exact d.inR_eq X
  }
  exact ⟨H, rfl, fun x y z => hA (some x) (some y) (some z), fun x y => hB (some x) (some y)⟩

end Once

end OAI.NumberTheory.Langlands.Fock
