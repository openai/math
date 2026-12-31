module

public import OAI.NumberTheory.Langlands.AF.ResolveDefs
public import OAI.NumberTheory.Langlands.SbFactor

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

namespace AF.Resolves

variable {C D : Ac} [Abel D] {i : AF C D} (hi : i.Resolves)
include hi

/-- Present a quotient. -/
theorem present {X : C} {Y : D} {p : Mor (i X) Y} (hp : p.Epic) :
    ∃ (K : C) (k : Mor K X), ShortExactA (i.map k) p := by
  obtain ⟨K, ⟨e⟩⟩ := hi.sub p.ker.incl p.ker.short.monic
  obtain ⟨k, hk⟩ := hi.full (e.hom ≫ₐ p.ker.incl)
  refine ⟨K, k, ?_⟩
  rw [hk]
  exact ⟨e.hom_monic.seq p.ker.short.monic, (ExactA.epi_seq e.hom_epic).2 p.exact_ker, hp⟩

theorem through {X K : C} {k : Mor K X} {Y : D} {p : Mor (i X) Y}
    (hp : ShortExactA (i.map k) p) {Z : C} (f : Mor Z X) (hf : i.map f ≫ₐ p = 0) :
    ∃ z, z ≫ₐ k = f := by
  obtain ⟨z, hz⟩ := hi.full (hp.exact.lift hp.monic _ hf)
  exact ⟨z, hi.faithful (by simp [hz])⟩

set_option backward.isDefEq.respectTransparency.types false in
theorem refine {A B : C} {Y : D} {p : Mor (i B) Y} (hp : p.Epic)
    (f : Mor (i A) Y) :
    ∃ (W : C) (e : Mor W A) (g : Mor W B),
      (i.map e).Epic ∧ i.map g ≫ₐ p = i.map e ≫ₐ f := by
  let s := (bip.desc f (-p)).ker
  obtain ⟨W, v, hv⟩ := hi.cover s.obj
  obtain ⟨e, he⟩ := hi.full (v ≫ₐ s.incl ≫ₐ bip.fst)
  obtain ⟨g, hg⟩ := hi.full (v ≫ₐ s.incl ≫ₐ bip.snd)
  refine ⟨W, e, g, ?_, ?_⟩
  · rw [he]; apply hv.seq
    intro x
    obtain ⟨y, hy⟩ := hp (f x)
    obtain ⟨z, hz⟩ := (bip.desc f (-p)).exact_ker.exists_of_eq_zero (y := bip.pair x y)
      (by simp [bip.desc, hy])
    exact ⟨z, by simp [s, hz]⟩
  · rw [he, hg]
    apply Mor.ext
    intro x
    symm
    apply sub_eq_zero.mp
    simpa [s, sub_eq_add_neg, bip.desc] using (bip.desc f (-p)).exact_ker.apply_eq_zero (v x)

theorem map_epic {E : Ac} [Abel E] {F : AF C E} (hF : i.RelRightExact F)
    {A B} {p : Mor A B} (hp : (i.map p).Epic) : (F.map p).Epic := by
  obtain ⟨_, _, h⟩ := hi.present hp
  exact (hF h).2

/-- Given a presentation of Y, match one for X and for Z. -/
theorem adjacent {X Y Z : D} {f : Mor X Y} {g : Mor Y Z} (h : ShortExactA f g)
    {A B : C} {k : Mor A B} {p : Mor (i B) Y} (hp : ShortExactA (i.map k) p) :
    ∃ (L : C) (l : Mor L B) (s : Mor A L) (q : Mor (i L) X),
      ShortExactA (i.map l) (p ≫ₐ g) ∧ s ≫ₐ l = k ∧
      ShortExactA (i.map s) q ∧ i.map l ≫ₐ p = q ≫ₐ f := by
  obtain ⟨L, l, hl⟩ := hi.present (hp.epic.seq h.epic)
  obtain ⟨s, rfl⟩ := hi.through hl k
    (by rw [← Mor.seq_assoc, hp.exact.seq_eq_zero, Mor.zero_seq])
  rw [map_seq] at hp
  let q := h.exact.lift h.monic (i.map l ≫ₐ p) (by rw [Mor.seq_assoc, hl.exact.seq_eq_zero])
  have he : q ≫ₐ f = i.map l ≫ₐ p := by simp [q]
  refine ⟨L, l, s, q, hl, rfl, ⟨hp.monic.of_seq, ?_, ?_⟩, he.symm⟩
  · apply (ExactA.seq_mono h.monic).1
    rw [he]
    intro x
    rw [Mor.seq_apply, hp.exact]
    simp only [Mor.seq_apply, hl.monic.eq_iff]
  · intro x
    obtain ⟨a, ha⟩ := hp.epic (f x)
    obtain ⟨b, hb⟩ := hl.exact.exists_of_eq_zero (y := a)
      (by simp [ha, h.exact.apply_eq_zero])
    refine ⟨b, h.monic ?_⟩
    rw [← Mor.seq_apply, he, Mor.seq_apply, hb, ha]

end AF.Resolves
end OAI.NumberTheory.Langlands
