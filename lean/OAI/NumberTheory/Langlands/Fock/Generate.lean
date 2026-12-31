module

public import OAI.NumberTheory.Langlands.AF.Lift
public import OAI.NumberTheory.Langlands.BiAF
import OAI.NumberTheory.Langlands.ATBasic
import Mathlib.Tactic.Choose

/-!
# Extending from additive generators

Natural isos (also multi-variable) extend from additive generating
families. Used in finite convolution categories.
-/

public section

namespace OAI.NumberTheory.Langlands.Fock

open scoped Ac

variable {C D E B : Ac.{0}} {S T R : Type}

/-- Closed under finite sums including repletion by isomorphisms. -/
structure AddClosed (P : C → Prop) : Prop where
  zero : P 0
  add {X Y} : P X → P Y → P (bip X Y)
  iso {X Y} : IsoA X Y → P Y → P X

lemma AddClosed.af {P : D → Prop} (p : AddClosed P) (F : AF C D) :
    AddClosed (fun X => P (F X)) where
  zero := p.iso (F.map_isZero (.zero C)).isoZero p.zero
  add h k := p.iso (F.bipIso ..) (p.add h k)
  iso e h := p.iso (F.iso e) h

@[expose] def Generates (g : S → C) : Prop :=
  ∀ (P : C → Prop), AddClosed P → (∀ s, P (g s)) → ∀ X, P X

namespace Generates

variable {g : S → C} (d : Generates g)

include d

/-- Arrows from sums are detected on summands. -/
lemma test (F : AF C D) {X : C} {Y : D} {a b : Mor (F X) Y}
    (e : ∀ {s} (f : Mor (g s) X), F.map f ≫ₐ a = F.map f ≫ₐ b) : a = b := by
  have m : ∀ W (f : Mor W X), F.map f ≫ₐ a = F.map f ≫ₐ b := by
    refine d _ ⟨?_, ?_, ?_⟩ (fun _ => e)
    · intro f
      rw [(IsZeroA.zero C).eq_from f]; simp
    · intro _ _ hx hy f
      rw [← Mor.aid_seq f, ← bip.total, Mor.add_seq, F.map_add, Mor.add_seq,
        Mor.add_seq, Mor.seq_assoc, Mor.seq_assoc bip.snd,
        F.map_seq bip.fst, F.map_seq bip.snd]
      simp only [Mor.seq_assoc, hx, hy]
    · intro _ _ i h f
      rw [← i.hom_inv_seq f, F.map_seq, Mor.seq_assoc, Mor.seq_assoc, h]
  simpa using m X (aid X)

lemma ext {F G : AF C D} (a b : AT F G) (e : ∀ s, a.app (g s) = b.app (g s)) (X) :
    a.app X = b.app X := by
  refine d.test F (fun f => ?_)
  rw [a.natural, b.natural, e]

lemma lift (F G : AF C D) (i : ∀ s, IsoA (F (g s)) (G (g s)))
    (nat : ∀ {s t} (f : Mor (g s) (g t)), F.map f ≫ₐ (i t).hom = (i s).hom ≫ₐ G.map f) :
    ∃ a : AI F G, ∀ s, a.app (g s) = i s := by
  have h : ∀ X, ∃ j : IsoA (F X) (G X),
      ∀ {s} (f : Mor (g s) X), F.map f ≫ₐ j.hom = (i s).hom ≫ₐ G.map f := by
    refine d _ ⟨?_, ?_, ?_⟩ (fun s => ⟨i s, nat⟩)
    · refine ⟨(F.map_isZero (.zero C)).iso (G.map_isZero (.zero C)), ?_⟩
      intro s f
      rw [(IsZeroA.zero C).eq_to f]; simp
    · rintro X Y ⟨u, hu⟩ ⟨v, hv⟩
      refine ⟨(F.bipIso ..).trans ((bip.iso u v).trans (G.bipIso ..).symm), ?_⟩
      intro s f
      change F.map f ≫ₐ (F.bipIso ..).hom ≫ₐ bip.map u.hom v.hom ≫ₐ (G.bipIso ..).inv = _
      suffices F.map f ≫ₐ (F.bipIso ..).hom ≫ₐ bip.map u.hom v.hom =
          (i s).hom ≫ₐ G.map f ≫ₐ (G.bipIso ..).hom by
        rw [← Mor.seq_assoc _ _ (G.bipIso ..).inv, ← Mor.seq_assoc, this]
        simp
      apply bip.ext_in
      · simp; rw [← Mor.seq_assoc, ← F.map_seq, hu, G.map_seq]
      · simp; rw [← Mor.seq_assoc, ← F.map_seq, hv, G.map_seq]
    · rintro X Y j ⟨u, hu⟩
      refine ⟨(F.iso j).trans (u.trans (G.iso j).symm), ?_⟩
      intro s f
      change F.map f ≫ₐ F.map j.hom ≫ₐ u.hom ≫ₐ G.map j.inv = _
      rw [← Mor.seq_assoc, ← F.map_seq, ← Mor.seq_assoc, hu, Mor.seq_assoc,
        ← G.map_seq, Mor.seq_assoc, j.hom_inv, Mor.seq_aid]
  choose j hj using h
  have nat {X Y} (f : Mor X Y) : F.map f ≫ₐ (j Y).hom = (j X).hom ≫ₐ G.map f := by
    refine d.test F (fun g => ?_)
    rw [← Mor.seq_assoc, ← F.map_seq, hj, ← Mor.seq_assoc _ (j X).hom,
      hj, Mor.seq_assoc, G.map_seq]
  exact ⟨⟨j, nat⟩, fun s => IsoA.ext (by simpa using hj _ (s := s) (aid (g s)))⟩

private lemma slide {F F' G G' : AF C D} (a : AI F G) (b : AI F' G') (s : AT F F') (t : AT G G')
    (e : ∀ x, s.app (g x) ≫ₐ (b.app (g x)).hom = (a.app (g x)).hom ≫ₐ t.app (g x))
    {X Y} (f : Mor X Y) :
    (F.map f ≫ₐ s.app Y) ≫ₐ (b.app Y).hom =
      (a.app X).hom ≫ₐ G.map f ≫ₐ t.app Y := by
  have h : s.app Y ≫ₐ (b.app Y).hom = (a.app Y).hom ≫ₐ t.app Y :=
    d.ext (s.seq b.hom) (a.hom.seq t) e Y
  rw [Mor.seq_assoc, h, a.natural_seq]

variable {h : T → D} {k : R → E}
section
variable (F G : BiAF C D B)
    (i : ∀ x y, IsoA (F (g x) (h y)) (G (g x) (h y)))
    (nat : ∀ {x x' y y'} (a : Mor (g x) (g x')) (b : Mor (h y) (h y')),
      F.map a b ≫ₐ (i x' y').hom = (i x y).hom ≫ₐ G.map a b)
include nat

private lemma step2 :
    ∃ j : ∀ X y, IsoA (F X (h y)) (G X (h y)),
      (∀ x y, j (g x) y = i x y) ∧
      ∀ {X X' y y'} (a : Mor X X') (b : Mor (h y) (h y')),
        F.map a b ≫ₐ (j X' y').hom = (j X y).hom ≫ₐ G.map a b := by
  choose u hu using fun y => d.lift (F.right (h y)) (G.right (h y))
    (fun x => i x y) (fun a => nat a (aid _))
  refine ⟨fun X y => (u y).app X, fun x y => hu y x, ?_⟩
  intro X X' y y' a b
  have split (F : BiAF C D B) :
      F.map a b = (F.right _).map a ≫ₐ (F.rightAT b).app X' := by
    change _ = F.map _ _ ≫ₐ F.map _ _
    rw [← F.map_seq, Mor.seq_aid, Mor.aid_seq]
  rw [split F, split G]
  refine d.slide (u y) (u y') _ _ (fun x => ?_) a
  rw [hu, hu]
  exact nat (aid _) b

lemma lift2 (d' : Generates h) : ∃ u : BiAI F G, ∀ x y, u.app (g x) (h y) = i x y := by
  obtain ⟨j, hj, nj⟩ := d.step2 F G i nat
  obtain ⟨u, hu, nu⟩ := d'.step2 (h := fun X => X) F.flip G.flip
    (fun y X => j X y) (fun a b => nj b a)
  exact ⟨⟨fun X Y => u Y X, fun a b => nu b a⟩, fun x y => (hu _ _).trans (hj x y)⟩

end

variable (F G : AF.Triple C D E B)
    (i : ∀ x y z, IsoA (F.obj (g x) (h y) (k z)) (G.obj (g x) (h y) (k z)))
    (nat : ∀ {x x' y y' z z'} (a : Mor (g x) (g x')) (b : Mor (h y) (h y')) (c : Mor (k z) (k z')),
      F.map a b c ≫ₐ (i x' y' z').hom = (i x y z).hom ≫ₐ G.map a b c)
include nat

private lemma step3 :
    ∃ j : ∀ X y z, IsoA (F.obj X (h y) (k z)) (G.obj X (h y) (k z)),
      (∀ x y z, j (g x) y z = i x y z) ∧
      ∀ {X X' y y' z z'} (a : Mor X X') (b : Mor (h y) (h y')) (c : Mor (k z) (k z')),
        F.map a b c ≫ₐ (j X' y' z').hom = (j X y z).hom ≫ₐ G.map a b c := by
  choose u hu using fun y z => d.lift (F.focus (h y) (k z)) (G.focus (h y) (k z))
    (fun x => i x y z) (fun a => nat a (aid _) (aid _))
  refine ⟨fun X y z => (u y z).app X, fun x y z => hu y z x, ?_⟩
  intro X X' y y' z z' a b c
  rw [F.split, G.split]
  refine d.slide (u y z) (u y' z') _ _ (fun x => ?_) a
  rw [hu, hu]
  exact nat (aid _) b c

lemma lift3 (d' : Generates h) (d'' : Generates k) :
    ∃ j : ∀ X Y Z, IsoA (F.obj X Y Z) (G.obj X Y Z),
      (∀ x y z, j (g x) (h y) (k z) = i x y z) ∧
      ∀ {X X' Y Y' Z Z'} (a : Mor X X') (b : Mor Y Y') (c : Mor Z Z'),
        F.map a b c ≫ₐ (j X' Y' Z').hom = (j X Y Z).hom ≫ₐ G.map a b c := by
  obtain ⟨m, hm, nm⟩ := d.step3 F G i nat
  obtain ⟨n, hn, nn⟩ := d'.step3 (h := k) (k := id) F.rotate G.rotate
    (fun y z x => m x y z) (fun b c a => nm a b c)
  obtain ⟨l, hl, nl⟩ := d''.step3 (h := id) (k := id) F.rotate.rotate G.rotate.rotate
    (fun z x y => n y z x) (fun c a b => nn b c a)
  exact ⟨fun x y z => l z x y, fun x y z =>
    (hl _ _ _).trans ((hn _ _ _).trans (hm ..)), fun a b c => nl c a b⟩

end Generates

end OAI.NumberTheory.Langlands.Fock
