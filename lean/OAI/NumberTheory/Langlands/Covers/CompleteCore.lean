module

public import OAI.NumberTheory.Langlands.ExReg
public import OAI.NumberTheory.Langlands.SbFactor
public import OAI.NumberTheory.Langlands.AF.GenerationDef

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

namespace Covers

variable {C D : Ac} [Abel D] {S : Covers C}
variable (h : S.Regular) {i : AF C D}

/-- Realization criterion (kernel lifting special case). -/
def RealizesK (S : Covers C) (i : AF C D) : Prop :=
  ∀ {X Y Z} (f : Mor X Y) (g : Mor Z X),
    (i.map f).ker ≤ (i.map g).range ↔
    ∀ (T : C) (p : Mor T X), p ≫ₐ f = 0 → S.Lifts g p

variable (hr : S.RealizesK i) {X Y Z : C}

include hr

lemma epi_iff (g : Mor Z X) : (i.map g).Epic ↔ S.cov g := by
  constructor
  · intro hg
    obtain ⟨_, e, p, he, hp⟩ := (hr (0 : Mor X X) g).mp (fun x _ => hg x)
      X (aid X) (by simp)
    exact S.cancel (f := p) (by rwa [hp, Mor.seq_aid])
  · intro hg x
    apply (hr (0 : Mor X X) g).mpr (fun _ p _ => S.base hg p)
    change i.map _ x = 0
    simp

lemma map_ker {f : Mor X Y} {k : Mor Z X} (hk : IsKer k f) : ExactA (i.map k) (i.map f) := by
  apply ExactA.iff_range.mpr
  apply le_antisymm
  · rw [Mor.range_le_ker_iff, ← i.map_seq, hk.zero, i.map_zero]
  · rw [hr]
    intro T p hp
    obtain ⟨z, hz⟩ := hk.lift p hp
    exact ⟨T, aid T, z, S.id T, by simpa⟩

include h

lemma faithful : i.Faithful := by
  intro X Y f g he
  obtain ⟨_, k, hk⟩ := h.ker (f - g)
  have hc := (epi_iff hr k).mp ((map_ker hr hk).epic_iff.mpr (by simp [he]))
  let e := (h.iso hc hk.mono).iso
  have hz : e.hom ≫ₐ (f - g) = 0 := hk.zero
  exact sub_eq_zero.mp (by rw [← e.inv_hom_seq (f-g), hz, Mor.seq_zero])

lemma mono_iff (f : Mor X Y) : (i.map f).Monic ↔ f.IsMono := by
  constructor
  · intro hf Z g hg
    apply faithful h hr
    rw [i.map_zero]
    exact hf.cancel.mp (by rw [← i.map_seq, hg, i.map_zero, Mor.zero_seq])
  · intro hf
    obtain ⟨_, k, hk⟩ := h.ker f
    exact (map_ker hr hk).monic_iff.mpr (by rw [hf hk.zero, i.map_zero])

lemma present_range (f : Mor X Z) (g : Mor Y Z) :
    ∃ (W : C) (j : Mor W X), (i.map j).Monic ∧ (i.map j).range = i.preRange f g := by
  obtain ⟨K, k, hk⟩ := h.ker (bip.desc f (-g))
  obtain ⟨W, p, j, hj, hp, hm⟩ := h.factor (k ≫ₐ bip.fst)
  refine ⟨W, j, (mono_iff h hr _).mpr hm, ?_⟩
  rw [← ((epi_iff hr _).mpr hp).range_seq, ← i.map_seq, hj, i.map_seq]
  have hcomp (z : El (i (bip X Y))) : i.map (bip.desc f (-g)) z = 0 ↔
      i.map g (i.map bip.snd z) = i.map f (i.map bip.fst z) := by
    simp [bip.desc, ← sub_eq_add_neg, sub_eq_zero]
    exact eq_comm
  apply Sb.ext; intro x
  change _ ↔ ∃ y, i.map g y = i.map f x
  constructor
  · rintro ⟨z, rfl⟩
    rw [Mor.seq_apply]
    exact ⟨_, (hcomp _).mp ((map_ker hr hk).apply_eq_zero _)⟩
  · rintro ⟨y, hy⟩
    let z := (i.bipIso X Y).inv (bip.pair x y)
    have hx : i.map bip.fst z = x := by dsimp only [z]; rw [← Mor.seq_apply]; simp
    have hy' : i.map bip.snd z = y := by dsimp only [z]; rw [← Mor.seq_apply]; simp
    obtain ⟨z', hz⟩ := (map_ker hr hk).exists_of_eq_zero ((hcomp z).mpr (by rwa [hx, hy']))
    exact ⟨z', by rwa [Mor.seq_apply, hz]⟩

variable (hi : i.Generates)
include hi

lemma lifts_mono {A : D} (g : Mor A (i X)) (hg : g.Monic) :
    ∃ (W : C) (j : Mor W X) (e : IsoA (i W) A), i.map j = e.hom ≫ₐ g := by
  obtain ⟨_, _, f, k, he⟩ := hi.present g.range
  obtain ⟨W, j, hj, hh⟩ := present_range h hr f k
  exact ⟨W, j, hj.iso hg (hh.trans he), by simp⟩

lemma full : i.Full := by
  intro X Y f
  let g := bip.lift (aid _) f ≫ₐ (i.bipIso X Y).inv
  have hg1 : g ≫ₐ i.map bip.fst = aid _ := by simp [g]
  have hg2 : g ≫ₐ i.map bip.snd = f := by simp [g]
  have hg : g.Monic := Mor.Monic.of_seq (g := i.map bip.fst) (by
    rw [hg1]
    exact (IsoA.refl _).hom_monic)
  obtain ⟨W, j, e, hj⟩ := lifts_mono h hr hi g hg
  let p := j ≫ₐ bip.fst
  let q := j ≫ₐ bip.snd
  have hp : i.map p = e.hom := by simp [p, hj, hg1]
  have hq : i.map q = e.hom ≫ₐ f := by simp [q, hj, hg2]
  let d := (h.iso (f := p) ((epi_iff hr _).mp (hp.symm ▸ e.hom_epic))
    ((mono_iff h hr _).mp (hp.symm ▸ e.hom_monic))).iso
  refine ⟨d.inv ≫ₐ q, ?_⟩
  have hp : i.map d.hom = e.hom := hp
  rw [i.map_seq, hq, ← hp, ← Mor.seq_assoc, ← i.map_seq, d.inv_hom, i.map_aid, Mor.aid_seq]

theorem resolves : i.Resolves where
  full := full h hr hi
  faithful := faithful h hr
  sub g hg := by
    obtain ⟨W, _, e, _⟩ := lifts_mono h hr hi g hg
    exact ⟨W, ⟨e⟩⟩
  cover Y := by
    obtain ⟨_, _, g, p, hg, hp⟩ := hi.subquot Y
    obtain ⟨W, _, e, _⟩ := lifts_mono h hr hi g hg
    exact ⟨W, _, e.hom_epic.seq hp⟩

end Covers
end OAI.NumberTheory.Langlands
