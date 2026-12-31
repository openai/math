module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film
import OAI.NumberTheory.Langlands.AFExact

/-!
# Three-by-three lemma for transformations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open scoped Ac Topology ENNReal
open CategoryTheory.Langlands.Arrow CategoryTheory.Langlands.Prolongation Filter

variable {C D : Ac} [Abel C] [Abel D]
    {F G H : AF C D} (hf : F.Exact) (hg : G.Exact) (hh : H.Exact)
    (a : AT F G) (b : AT G H) {X Y Z : C}

include hf hg hh in
private theorem three {i : Mor X Y} {p : Mor Y Z} (h : ShortExactA i p)
    (l : ShortExactA (a.app X) (b.app X)) (r : ShortExactA (a.app Y) (b.app Y)) :
    ShortExactA (a.app Z) (b.app Z) := by
  have comp : a.app Z ≫ₐ b.app Z = 0 :=
    (hf h).epic.cancel.mp (by rw [← Mor.seq_assoc, a.natural, Mor.seq_assoc,
      b.natural, ← Mor.seq_assoc, r.exact.seq_eq_zero, Mor.zero_seq,Mor.seq_zero])
  refine ⟨?_,?_,Mor.Epic.of_seq (f := G.map p) ?_⟩
  · apply Mor.monic_iff.mpr
    intro z hz
    obtain ⟨y,rfl⟩ := (hf h).epic z
    rw [← Mor.seq_apply,a.natural,Mor.seq_apply] at hz
    obtain ⟨x,hx⟩ := ((hg h).exact _).mp hz
    have : b.app X x = 0 := by
      rw [← (hh h).monic.eq_zero, ← Mor.seq_apply, ← b.natural,Mor.seq_apply,hx]
      exact (r.exact _).mpr ⟨_,rfl⟩
    obtain ⟨u,rfl⟩ := (l.exact _).mp this
    rw [← Mor.seq_apply, ← a.natural, Mor.seq_apply] at hx
    exact ((hf h).exact _).mpr ⟨u,r.monic hx⟩
  · intro z; constructor
    · intro hz
      obtain ⟨y,rfl⟩ := (hg h).epic z
      rw [← Mor.seq_apply,b.natural,Mor.seq_apply] at hz
      obtain ⟨x,hx⟩ := ((hh h).exact _).mp hz
      obtain ⟨w,rfl⟩ := l.epic x
      have : b.app Y (y - G.map i w) = 0 := by
        rw [Mor.map_sub, ← Mor.seq_apply (G.map i),b.natural,Mor.seq_apply,hx,sub_self]
      obtain ⟨u,hu⟩ := (r.exact _).mp this
      refine ⟨F.map p u,?_⟩
      have z' := ((hg h).exact (G.map i w)).mpr ⟨_,rfl⟩
      rw [← Mor.seq_apply,a.natural,Mor.seq_apply,hu,Mor.map_sub,z',sub_zero]
    · rintro ⟨_,rfl⟩
      rw [← Mor.seq_apply,comp,Mor.zero_apply]
  · rw [b.natural]
    exact r.epic.seq (hh h).epic

omit [Abel C] in
theorem short_iso (e : IsoA X Y) (l : ShortExactA (a.app X) (b.app X)) :
    ShortExactA (a.app Y) (b.app Y) :=
  l.of_iso (F.iso e) (G.iso e) (H.iso e)
    (a.natural e.hom).symm (b.natural e.hom).symm

include hf hg hh in
theorem short_everywhere {A : Ac} {I : AF A C} (d : I.SubquotDense)
    (h : ∀ {U} (S : Sb (I U)), ShortExactA (a.app S.obj) (b.app S.obj))
    (Y : C) :
    ShortExactA (a.app Y) (b.app Y) := by
  obtain ⟨U,Z,m,p,hm,hp⟩ := d Y
  have sub {X} {i : Mor X (I U)} (hi : i.Monic) :
      ShortExactA (a.app X) (b.app X) :=
    short_iso a b (hi.iso i.range.incl_monic i.range.range_incl.symm).symm (h _)
  exact three hf hg hh a b ⟨p.ker.incl_monic,p.exact_ker,hp⟩
    (sub (p.ker.incl_monic.seq hm)) (sub hm)
end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom
