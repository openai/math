module

public import OAI.CategoryTheory.Langlands.GeneratorMap.GeneratorRank
public import OAI.NumberTheory.Langlands.AF.Scales
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Extending along epi generators

Given charts as in `GeneratorRank`, pass also arrows across the charts:
ask to preserve all line comparisons across the arrow. We show that
using this rule gives well-defined arrows and is functorial.
-/

noncomputable section

namespace OAI.CategoryTheory.Langlands.GeneratorMap

open NumberTheory.Langlands

open Mor
open scoped Ac

variable {A B : Ac} [Abel A] [Abel B] [Measured A] [Measured B]
variable {ι : Type*} {P : ι → A} {T : GeneratorMap P B} {r : ℝ}

namespace Test

variable (h : Test T r)
variable {X Y Z : A} (x : Chart T X) (y : Chart T Y)

private def Link (f : Mor X Y) (u : Mor x.obj y.obj) : Prop :=
  ∀ ⦃i⦄ (a : Mor (P i) (P x.i)) (b : Mor (P i) (P y.i)),
    a ≫ₐ x.p ≫ₐ f = b ≫ₐ y.p →
    T.map a ≫ₐ x.q ≫ₐ u = T.map b ≫ₐ y.q

include h

private theorem exists_link (f : Mor X Y) : ∃ u, Link x y f u := by
  obtain ⟨_, s, t, hs, k⟩ := h.cover.refine (x.p ≫ₐ f) y.epi
  obtain ⟨_, a, e⟩ := h.cover.rel (s ≫ₐ x.p)
  have z : T.map a ≫ₐ T.map t ≫ₐ y.q = 0 := by
    rw [← seq_assoc, ← T.map_seq]
    apply h.zero
    rw [seq_assoc, ← k, ← seq_assoc s, ← seq_assoc, e.seq_eq_zero, zero_seq]
  let u := (h.exact x e).desc ((h.epic hs).seq x.epi') _ z
  have eq : (T.map s ≫ₐ x.q) ≫ₐ u = T.map t ≫ₐ y.q := ExactA.seq_desc ..
  refine ⟨u, fun i b c g => ?_⟩
  obtain ⟨_, e, d, he, eb⟩ := h.cover.refine b hs
  apply (h.epic he).cancel.mp
  rw [← seq_assoc, ← T.map_seq, eb, T.map_seq, seq_assoc,
    ← seq_assoc _ x.q, eq, ← seq_assoc, ← T.map_seq, ← seq_assoc _ _ y.q, ← T.map_seq]
  apply h.equal
  rw [seq_assoc, ← k, ← seq_assoc, ← eb, seq_assoc, g, seq_assoc]

variable {x y} {z : Chart T Z} {f : Mor X Y} {g : Mor Y Z} {u : Mor x.obj y.obj}

private theorem Link.unique (t : Link x y f u)
    {u'} (t' : Link x y f u') : u = u' := by
  obtain ⟨_, s, b, hs, k⟩ := h.cover.refine (x.p ≫ₐ f) y.epi
  exact x.epi'.cancel.mp ((h.epic hs).cancel.mp ((t _ _ k).trans (t' _ _ k).symm))

private theorem Link.seq (t : Link x y f u) {v} (t' : Link y z g v) :
    Link x z (f ≫ₐ g) (u ≫ₐ v) := by
  intro i a b e
  obtain ⟨_, s, c, hs, k⟩ := h.cover.refine (a ≫ₐ x.p ≫ₐ f) y.epi
  apply (h.epic hs).cancel.mp
  rw [← seq_assoc, ← T.map_seq, ← seq_assoc x.q, ← seq_assoc,
    t _ c (by rw [seq_assoc, k]), seq_assoc, ← seq_assoc _ (T.map b), ← T.map_seq]
  exact t' _ _ (by rw [← seq_assoc, ← k]; simp only [seq_assoc, e])

private theorem Link.add (t : Link x y f u) {g v} (t' : Link x y g v) :
    Link x y (f+g) (u+v) := by
  intro i a b e
  obtain ⟨_, s, c, hs, k⟩ := h.cover.refine (a ≫ₐ x.p ≫ₐ f) y.epi
  apply (h.epic hs).cancel.mp
  rw [← seq_assoc, ← T.map_seq, ← seq_assoc _ _ y.q, ← T.map_seq]
  let d := s ≫ₐ b - c
  have cd : s ≫ₐ b = c + d := (add_sub_cancel ..).symm
  have l : (s ≫ₐ a) ≫ₐ x.p ≫ₐ g = d ≫ₐ y.p := by
    apply add_left_cancel (a := c ≫ₐ y.p)
    rw [← add_seq, ← cd, ← k, seq_assoc, ← seq_add, ← seq_add, ← seq_add, e, seq_assoc]
  rw [cd, T.map_add, add_seq, seq_add, seq_add, t' _ _ l, t _ c (by rw [seq_assoc, k])]

private theorem Link.rk (t : Link x y f u) :
    (len B).rk u = r * (len A).rk f := by
  obtain ⟨_, s, b, hs, k⟩ := h.cover.refine (x.p ≫ₐ f) y.epi
  rw [← (len B).rk_epic_seq x.epi', ← (len B).rk_epic_seq (h.epic hs), t _ _ k,
    h.line, ← k, (len A).rk_epic_seq hs, (len A).rk_epic_seq x.epi]

private theorem here {i} (x : T.Chart (P i)) :
    ∃ e : IsoA (T.obj i) x.obj, x.q = T.map x.p ≫ₐ e.hom := by
  obtain ⟨_, k, ha, hb⟩ := x.rel
  have ex : ExactA (T.map k) (T.map x.p) := by
    apply (len_faithful B).exact_of_rk_add
    · rw [← T.map_seq, ha.seq_eq_zero, T.map_zero]
    rw [h.rk, h.rk, ← mul_add, (len A).rk_add ha, h.size]
  let f := ex.desc (h.epic x.epi) x.q hb.seq_eq_zero
  have e : x.q = T.map x.p ≫ₐ f := (ex.seq_desc ..).symm
  refine ⟨(show f.IsIso from ?_).iso, e⟩
  have he : f.Epic := .of_seq (e ▸ x.epi')
  rw [(len_faithful B).isIso_iff, (len B).rk_epic he, h.size, h.len_obj]
  exact ⟨rfl, rfl⟩

/-- Extend from scaling on epi generators. -/
public theorem extend (hr : 0 ≤ r) :
    ∃ F : AF A B, F.Scales r ∧ Nonempty (T.Agrees F) := by
  let c X := (h.chart X).some
  choose m k using fun X Y f => h.exists_link (c X) (c Y) f
  let F : AF A B := {
    obj X := (c X).obj
    map := m _ _
    map_aid X := (k _ _ _).unique h fun _ _ _ e => by
      rw [seq_aid] at *
      exact h.equal _ e
    map_add f g := (k _ _ _).unique h ((k _ _ f).add h (k _ _ g))
    map_seq f g := (k _ _ _).unique h ((k _ _ f).seq h (k _ _ g))
  }
  choose e he using fun i => h.here (c (P i))
  refine ⟨F, (AF.scales_iff_rk hr).mpr (fun _ _ f => (k _ _ f).rk h), ⟨⟨e, ?_⟩⟩⟩
  intro i j f
  obtain ⟨_, s, t, hs, l⟩ := h.cover.refine ((c (P i)).p ≫ₐ f) (c (P j)).epi
  have g := k _ _ f s t l
  rw [he, he, ← seq_assoc (T.map t), ← T.map_seq, ← l,
    T.map_seq, T.map_seq] at g
  apply (h.epic (c (P i)).epi).cancel.mp
  apply (h.epic hs).cancel.mp
  simpa only [seq_assoc] using g.symm

end Test
end OAI.CategoryTheory.Langlands.GeneratorMap
