module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Abelian
import OAI.NumberTheory.BirchSwinnertonDyer.FMExact

/-!
# Slots and short exact sequences

* `Reg.ext`, `Regular.ext`: regularity is closed under extensions.
* `Regular.ses`: a regular quotient ensures a short exact sequence
  stays short exact on a slot.
* `Regular.sub`: if middle and right are regular then left is.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

namespace BSD.SharedCat.QSlot

open List FM

variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* C] [Abelian C]
  {X Y Z : T ⥤ C} {f : X ⟶ Y} {g : Y ⟶ Z} {ps : List (Cut T)} {p : Cut T}

section

variable {A B D : C}

private lemma el_lift {i : A ⟶ B} {q : B ⟶ D} (h : ExactPair i q)
    {b : El B} (hb : ap q b = 0) : ∃ a, ap i a = b :=
  (exact_mk_iff ..).mp h.exact b hb

/-- Cokernel form of the nine lemma (rows SES, columns exact-right,
rightmost column SES; gives bottom row SES). -/
private lemma cok_nine {A' B' D' A'' B'' D'' : C}
    {i : A ⟶ B} {q : B ⟶ D} {i' : A' ⟶ B'} {q' : B' ⟶ D'}
    {i'' : A'' ⟶ B''} {q'' : B'' ⟶ D''}
    {a : A ⟶ A'} {b : B ⟶ B'} {d : D ⟶ D'}
    {a' : A' ⟶ A''} {b' : B' ⟶ B''} {d' : D' ⟶ D''}
    (h : IsSES i q) (h' : IsSES i' q') (x : ExactPair a a') (y : ExactPair b b')
    (z : IsSES d d') [Epi a'] [Epi b']
    (w : i ≫ b = a ≫ i') (v : q ≫ d = b ≫ q')
    (w' : a' ≫ i'' = i' ≫ b') (v' : b' ≫ q'' = q' ≫ d') :
    IsSES i'' q'' := by
  have := z.mono
  have := z.epi
  have := h.epi
  have := h'.mono
  have := h'.epi
  refine ⟨⟨?_, ?_⟩, ?_, epi_of_epi_fac v'⟩
  · rw [← cancel_epi a', ← Category.assoc, w', Category.assoc, v', h'.zero_assoc]
    simp
  · rw [exact_mk_iff]
    intro u hu
    obtain ⟨u, rfl⟩ := surjective_ap b' u
    obtain ⟨t, ht⟩ := el_lift z.toExactPair (b := ap q' u) (by
      rw [← ap_comp, ← v', ap_comp, hu])
    obtain ⟨r, rfl⟩ := surjective_ap q t
    obtain ⟨s, hs⟩ := el_lift h'.toExactPair (b := u - ap b r) (by
      rw [map_sub, ← ap_comp, ← v, ap_comp, ht, sub_self])
    exact ⟨ap a' s, by
      rw [← ap_comp, w', ap_comp, hs, map_sub, ← ap_comp, y.zero, ap_zero, sub_zero]⟩
  · rw [FM.mono_iff_injective, injective_iff_map_eq_zero]
    intro s hs
    obtain ⟨s, rfl⟩ := surjective_ap a' s
    obtain ⟨t, ht⟩ := el_lift y (b := ap i' s) (by
      rw [← ap_comp, ← w', ap_comp, hs])
    obtain ⟨r, rfl⟩ := el_lift h.toExactPair (b := t) (by
      apply injective_ap d
      rw [← ap_comp, v, ap_comp, ht, ← ap_comp, h'.zero, ap_zero, _root_.map_zero])
    rw [← injective_ap i' (show ap i' (ap a r) = ap i' s by
      rw [← ap_comp, ← w, ap_comp, ht]), ← ap_comp, x.zero, ap_zero]

end

lemma Reg.ext (s : IsSES f g) (x : Reg X p) (z : Reg Z p) : Reg Y p := by
  intro t
  have := x t
  have := z t
  have := (s.app t).mono
  rw [FM.mono_iff_injective, injective_iff_map_eq_zero]
  intro u hu
  obtain ⟨r, rfl⟩ := el_lift (s.app (t - p)).toExactPair (b := u) (by
    apply injective_ap (inc Z p t)
    rw [← ap_comp, ← g.naturality]
    change ap (inc Y p t ≫ _) u = _
    rw [ap_comp, hu, _root_.map_zero, _root_.map_zero])
  have hr : r = 0 := by
    apply injective_ap (inc X p t)
    apply injective_ap (f.app t)
    rw [← ap_comp, f.naturality]
    change ap (_ ≫ inc Y p t) r = _
    rw [ap_comp, hu, _root_.map_zero, _root_.map_zero]
  rw [hr, _root_.map_zero]

lemma Reg.map_ses (z : Reg Z p) (s : IsSES f g) :
    IsSES (map [p] f) (map [p] g) :=
  .of_app fun t => cok_nine (s.app _) (s.app t) (exact_π_app X p t) (exact_π_app Y p t)
    (z.ses_app t) (f.naturality _).symm (g.naturality _).symm (π_map_app _ _ _) (π_map_app _ _ _)

private lemma map_nil_aux (f : X ⟶ Y) : map [] f = f := by
  have h := π_map [] f
  rw [π_nil, π_nil] at h
  erw [Category.id_comp, Category.comp_id] at h
  exact h

private lemma map_cons_aux (f : X ⟶ Y) :
    map (p :: ps) f = map [p] (map ps f) := by
  have w (F : T ⥤ C) : π F (p :: ps) = π F ps ≫ π (QSlot F ps) [p] := by
    rw [π_cons, π_cons, π_nil]
    erw [Category.id_comp]
    rfl
  rw [← cancel_epi (π X (p :: ps)), π_map, w, w]
  erw [Category.assoc, π_map, π_map_assoc]

lemma Regular.ses (z : Regular Z ps) (s : IsSES f g) :
    IsSES (map ps f) (map ps g) := by
  induction ps with
  | nil => rw [map_nil_aux, map_nil_aux]; exact s
  | cons p ps ih =>
    rw [map_cons_aux, map_cons_aux g]
    exact z.head.map_ses (ih z.tail)

lemma Regular.ext (s : IsSES f g) (x : Regular X ps) (z : Regular Z ps) :
    Regular Y ps :=
  fun _ _ h => .ext ((z.subperm h).tail.ses s) (x _ _ h) (z _ _ h)

lemma Regular.sub (s : IsSES f g) (y : Regular Y ps) (z : Regular Z ps) :
    Regular X ps := by
  intro p qs h
  have := fun t => (((z.subperm h).tail.ses s).app t).mono
  exact (y _ _ h).of_mono (map qs f)

end BSD.SharedCat.QSlot

end OAI.NumberTheory.BirchSwinnertonDyer
