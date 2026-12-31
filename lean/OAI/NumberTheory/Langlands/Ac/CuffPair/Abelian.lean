module

public import OAI.NumberTheory.Langlands.AbelConcrete
public import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.AFExact

/-!
# Cuffs in abelian categories
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Ac

open scoped Ac

variable {C : Ac} [Abel C] {X Y : C}

/-- Abelian cuff with specified companion. `p, d` alternating is exact;
`q` exhibits the cokernel of `p`. Thus `d` induces the identification
of that cokernel with the kernel of `p`. -/
structure CuffPair (p : Mor X X) (q : Mor X Y) (d : Mor X X) : Prop where
  pd : ExactA p d
  dp : ExactA d p
  pq : ExactA p q
  epic : q.Epic

namespace CuffPair

variable {p d : Mor X X} {q : Mor X Y}

lemma map (h : CuffPair p q d) {D : Ac} [Abel D] {F : AF C D} (hf : F.Exact) :
    CuffPair (F.map p) (F.map q) (F.map d) :=
  ⟨hf.map_exact h.pd, hf.map_exact h.dp, hf.map_exact h.pq, hf.map_epic h.epic⟩
lemma of_map {D : Ac} [Abel D] {F : AF C D} (hf : F.Faithful)
    (h : CuffPair (F.map p) (F.map q) (F.map d)) : CuffPair p q d :=
  ⟨hf.of_map_exact h.pd, hf.of_map_exact h.dp, hf.of_map_exact h.pq,
    hf.of_map_epic h.epic⟩

lemma of_iso (h : CuffPair p q d) {X' Y' : C} {p' d' : Mor X' X'} {q' : Mor X' Y'}
    (i : IsoA X X') (j : IsoA Y Y') (hp : p ≫ₐ i.hom = i.hom ≫ₐ p')
    (hq : q ≫ₐ j.hom = i.hom ≫ₐ q') (hd : d ≫ₐ i.hom = i.hom ≫ₐ d') :
    CuffPair p' q' d' :=
  ⟨h.pd.of_iso i i i hp hd, h.dp.of_iso i i i hd hp,
    h.pq.of_iso i i j hp hq, h.epic.of_iso i j hq⟩

lemma of_kernel {r : Mor Y X}
    (hp : ExactA r p) (hq : ExactA p q) (he : q.Epic) (hm : r.Monic)
    (hd : q ≫ₐ r = d) : CuffPair p q d := by
  subst d
  exact ⟨(ExactA.seq_mono hm).mpr hq, (ExactA.epi_seq he).mpr hp, hq, he⟩

lemma kernel (h : CuffPair p q d) {r : Mor Y X} (hr : q ≫ₐ r = d) :
    r.Monic ∧ ExactA r p := by
  subst d
  refine ⟨Mor.monic_iff.mpr ?_, (ExactA.epi_seq h.epic).mp h.dp⟩
  intro y hy
  obtain ⟨x, rfl⟩ := h.epic y
  exact (h.pq x).mpr ((h.pd x).mp (by simpa using hy))

lemma of_ses {Z : C} {r : Mor Y X} {a : Mor X Z} {b : Mor Z X}
    (h : ShortExactA r a) (k : ShortExactA b q) (hp : a ≫ₐ b = p) (hd : q ≫ₐ r = d) :
    CuffPair p q d := by
  subst p
  exact of_kernel ((ExactA.seq_mono k.monic).mpr h.exact)
    ((ExactA.epi_seq h.epic).mpr k.exact) k.epic h.monic hd

lemma ses (h : CuffPair p q d) :
    ∃ (r : Mor Y X) (Z : C) (a : Mor X Z) (b : Mor Z X), ShortExactA r a ∧
      ShortExactA b q ∧ a ≫ₐ b = p ∧ q ≫ₐ r = d := by
  let r := h.pq.desc h.epic d h.pd.seq_eq_zero
  have hd : q ≫ₐ r = d := ExactA.seq_desc ..
  obtain ⟨hm, hr⟩ := h.kernel hd
  have hi := p.range.short.monic
  exact ⟨r, _, p.factor, p.range.incl,
    ⟨hm, (ExactA.seq_mono hi).mp (by simpa using hr), p.factor_epic⟩,
    ⟨hi, (ExactA.epi_seq p.factor_epic).mp (by simpa using h.pq), h.epic⟩,
    p.factor_incl, hd⟩

lemma exists_cuff (h : ExactA p d) (g : ExactA d p) :
    ∃ (Y : C) (q : Mor X Y), CuffPair p q d := by
  have hk : ExactA p p.range.proj := by
    simpa using (ExactA.epi_seq p.factor_epic).mpr p.range.short.exact
  exact ⟨_, _, h, g, hk, p.range.short.epic⟩

end CuffPair

end OAI.NumberTheory.Langlands.Ac
