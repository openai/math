module

public import OAI.NumberTheory.Langlands.AG.GD.Invariance
public import OAI.NumberTheory.Langlands.AG.Wing.Mitt
public import OAI.NumberTheory.Langlands.AG.Wing.Stem.Petals

/-! # Action on the strict wing -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Wing

open Langlands

open _root_.CategoryTheory Space QC

open Space.prod (fst snd)

variable {k : Type} [CommRing k] {X Y Z G : Space k}

def Glove.Inks {s : QIdeal.Stamp X} {t : QIdeal.Stamp Y}
    (x : Glove s.L t.L) : Prop :=
  x.fit.hom ≫ s.e = (pull x.point).map t.e

lemma Glove.Inks.pair {s : QIdeal.Stamp X} {t : QIdeal.Stamp Y} {x : Glove s.L t.L}
    (h : x.Inks) (g : X ⟶ G) :
    Glove.Inks (s := s) (t := t.pull snd) (Mitt.pair g x) := h

lemma Glove.Inks.comp {s : QIdeal.Stamp X} {t : QIdeal.Stamp Y} {r : QIdeal.Stamp Z}
    {x : Glove s.L t.L} {y : Glove t.L r.L} (h : x.Inks) (g : y.Inks) : (x.comp y).Inks := by
  change (pull x.point).map y.fit.hom ≫ x.fit.hom ≫ s.e = _
  rw [h]
  exact congrArg ((pull x.point).map) g

variable {ι : Type}

namespace Stem
variable {u : Stem X ι}

/-- The universal lift with compatible line, over a regular stamp. -/
lemma exists_laced (f : Y ⟶ X) {s : QIdeal.Stamp Y} (hs : s.Regular)
    (e : u.ideal.pull f = s.ideal) :
    ∃! x : Glove s.L u.stamp.L, x.point ≫ u.s = f ∧ x.Inks := by
  let r : Blowup.Route (freeLift u.x) f := .ofRegular s hs e
  let a := Rose.lift r
  have w : (u.stamp.pull a).ideal = s.ideal := by
    rw [QIdeal.Stamp.ideal_pull, u.ideal_stamp]; exact e
  refine ⟨⟨a, hs.iso w⟩, ⟨rfl, hs.iso_hom w⟩, ?_⟩
  rintro ⟨b, c⟩ ⟨p, q⟩
  have : b = a := Rose.eq_lift r _ p hs
  subst b
  have : c = hs.iso w := Iso.ext (hs.hom_ext (q.trans (hs.iso_hom w).symm))
  subst c
  rfl

lemma ext_laced {s : QIdeal.Stamp Y} (hs : s.Regular)
    {x y : Glove s.L u.stamp.L} (p : x.Inks) (q : y.Inks)
    (e : x.point ≫ u.s = y.point ≫ u.s) : x = y := by
  have h : u.ideal.pull (y.point ≫ u.s) = s.ideal := by
    rw [QIdeal.pull_comp, ← u.ideal_stamp]
    change imageIdeal ((QC.pull y.point).map u.stamp.e) = _
    rw [← q]
    exact ((show Surjective y.fit.hom from Surjective.of_isIso _).imageIdeal_comp _)
  exact (exists_laced _ hs h).unique ⟨e, p⟩ ⟨rfl, q⟩

open Gr
variable [Gr G] {a : Ac G X}

lemma strict_action (h : a.gd.KeepsIdeal u.ideal)
    (r₀ : u.stamp.Regular)
    (r₁ : (u.stamp.pull (snd : G ×ₛ u.S ⟶ u.S)).Regular)
    (r₂ : (u.stamp.pull (snd ≫ snd : G ×ₛ (G ×ₛ u.S) ⟶ u.S)).Regular) :
    ∃ b : Ac G u.S, b.Equivariant a u.s ∧ ∃ E : ELine b.gd, E.val = u.stamp.L := by
  let j : G ×ₛ u.S ⟶ a.gd.arr := Space.prod.lift fst (snd ≫ u.s)
  obtain ⟨x, ⟨p, q⟩, _⟩ := exists_laced (u := u) (j ≫ a.gd.tgt) r₁ (by
    rw [← h.pull j, QIdeal.Stamp.ideal_pull, u.ideal_stamp]; rfl)
  let m : Mitt G u.stamp.L := ⟨x⟩
  have w {A} (g : G A) (y : u.S A) :
      u.s.app (m.universal.point.app (g, y)) = a.act g (u.s.app y) :=
    congrArg (fun f => f.app (g, y)) p
  have ink {Z : Space k} {s : QIdeal.Stamp Z} (g : Z ⟶ G)
      {y : Glove s.L u.stamp.L} (hy : y.Inks) :
      (m.play g y).Inks := (hy.pair g).comp q
  have law : m.Law := by
    constructor
    · exact ext_laced r₀ (ink _ rfl) rfl (Space.hom_ext fun _ y =>
        (w 1 y).trans (a.one_act _))
    · refine ext_laced r₂ (ink _ rfl) (ink _ (ink _ rfl)) ?_
      refine Space.hom_ext ?_
      rintro A ⟨g, g', y⟩
      change u.s.app (m.universal.point.app (g*g', y)) =
        u.s.app (m.universal.point.app (g, m.universal.point.app (g', y)))
      rw [w, w, w, a.mul_act]
  exact ⟨law.ac, @w, law.eline, rfl⟩

lemma center_action (h : a.gd.KeepsIdeal u.ideal) :
    ∃ b : Ac G u.C, b.Equivariant a u.c := by
  have stable : a.Stable u.ideal.zeros := fun _ g x hx => by
    rw [QIdeal.mem_zeros] at hx ⊢
    exact (h.val (g, x)).symm.trans hx
  exact ⟨a.restrict stable, fun _ _ _ => rfl⟩

end Stem

open Gr

lemma pullback_action {W : Space k} [Gr G]
    {i : X ⟶ Y} {j : X ⟶ Z} {f : Y ⟶ W} {g : Z ⟶ W} (s : IsPullback i j f g)
    {b : Ac G Y} {c : Ac G Z} {d : Ac G W} (hf : b.Equivariant d f) (hg : c.Equivariant d g) :
    ∃ a : Ac G X, a.Equivariant b i ∧ a.Equivariant c j := by
  choose a e k using fun A (t : G A) (x : X A) =>
    s.exists_app (b.act t (i.app x)) (c.act t (j.app x)) (by rw [hf, hg, s.w_app])
  refine ⟨⟨fun t x => a _ t x, ?_, ?_, ?_⟩, e, k⟩
  · exact fun x => s.app_ext ((e _ _ _).trans (b.one_act _)) ((k _ _ _).trans (c.one_act _))
  · exact fun t u x => s.app_ext (by rw [e, e, e, b.mul_act]) (by rw [k, k, k, c.mul_act])
  · exact fun h t x => s.app_ext
      (by rw [i.naturality, e, e, i.naturality, b.natural])
      (by rw [j.naturality, k, k, j.naturality, c.natural])

end OAI.NumberTheory.Langlands.AG.Wing
