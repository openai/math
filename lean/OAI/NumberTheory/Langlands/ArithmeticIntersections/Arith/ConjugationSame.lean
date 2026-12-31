module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Conjugation.ConjugationStrong
public import OAI.NumberTheory.Langlands.EquivDefs
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Faithful
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalBundle
import OAI.NumberTheory.Langlands.WeakPullback
import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Reversal respects equivalence on coherent categories
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith} {S : Arith}

namespace Map

variable (m : Map R S)

/-- Full and essentially surjective on bundles. -/
structure SameBundles : Prop where
  full (A B : R.Bundle) : Function.Surjective (m.c.map (X := A.obj) (Y := B.obj))
  eso (B : S.Bundle) : ∃ A : R.Bundle, Nonempty (IsoA (m.c A.obj) B.obj)

private theorem same_of_equiv (h : m.c.IsEquiv) : m.SameBundles where
  full _ _ := fun f => h.full f
  eso B := by
    obtain ⟨X,⟨e⟩⟩ := h.essSurj B.obj
    have : IsBundle X := by
      refine ⟨fun {T f} hf => m.faithfulC ?_⟩
      rw [AF.map_zero]
      apply e.hom_monic.cancel.mp
      rw [Mor.zero_seq]
      apply IsBundle.detect
      rw [AF.map_seq]
      have k := m.fiber.natural f
      change S.η.map (m.c.map f) ≫ₐ _ = _ ≫ₐ m.g.map (R.η.map f) at k
      rw [hf, AF.map_zero, Mor.seq_zero] at k
      have z : S.η.map (m.c.map f) = 0 := (m.fiber.app _).hom_monic.cancel.mp (by rw [k, Mor.zero_seq])
      rw [z, Mor.zero_seq]
    exact ⟨.of X,⟨e⟩⟩

variable {m}

private theorem cover_bundle (X : R.C) : ∃ (A : R.Bundle) (p : Mor A.obj X), p.Epic := by
  obtain ⟨X,p,h,k⟩ := R.cover' X
  have : IsBundle X := ⟨h⟩
  exact ⟨.of X, p,k⟩

private theorem SameBundles.cover (h : m.SameBundles) (X : S.C) :
    ∃ (A : R.Bundle) (p : Mor (m.c A.obj) X), p.Epic := by
  obtain ⟨B,q,hq⟩ := cover_bundle X
  obtain ⟨A,⟨e⟩⟩ := h.eso B
  exact ⟨A,_,e.hom_epic.seq hq⟩

private theorem from_span {X Y Z : R.C} (p : Mor Z X) (q : Mor Z Y)
    (hp : (m.c.map p).Epic) (f : Mor (m.c X) (m.c Y)) (e : m.c.map p ≫ₐ f = m.c.map q) :
    ∃ g, m.c.map g = f := by
  have k : p.ker.incl ≫ₐ q = 0 :=
    m.faithfulC (by rw [AF.map_seq, ← e, ← Mor.seq_assoc, ← AF.map_seq,
      Mor.ker_incl_seq, AF.map_zero, Mor.zero_seq, AF.map_zero])
  refine ⟨p.exact_ker.desc (m.faithfulC.of_map_epic hp) q k, hp.cancel.mp ?_⟩
  rw [← AF.map_seq, ExactA.seq_desc, e]

theorem sameBundles_iff : m.SameBundles ↔ m.c.IsEquiv := by
  refine ⟨fun h => ⟨?_, m.faithfulC, ?_⟩, same_of_equiv _⟩
  · intro X Y f
    obtain ⟨A,p,hp⟩ := cover_bundle X
    obtain ⟨B,q,hq⟩ := cover_bundle Y
    obtain ⟨W,i,j,e,k⟩ := (m.c.map p ≫ₐ f).exists_weakPull (m.c.map q)
    have ki : i.Epic := by
      rw [Mor.epic_iff_range, k, (m.exactC.map_epic hq).range, Mor.pull_top]
    obtain ⟨C,d,hd⟩ := h.cover W
    obtain ⟨a,ha⟩ := h.full C A (d ≫ₐ i)
    obtain ⟨b,hb⟩ := h.full C B (d ≫ₐ j)
    apply from_span (a ≫ₐ p) (b ≫ₐ q)
    · rw [AF.map_seq, ha]
      exact (hd.seq ki).seq (m.exactC.map_epic hp)
    · simp [ha,hb,e]
  · intro Z
    obtain ⟨A,p,hp⟩ := h.cover Z
    obtain ⟨B,q,hq⟩ := h.cover p.ker.obj
    obtain ⟨b,hb⟩ := h.full B A (q ≫ₐ p.ker.incl)
    refine ⟨_,⟨(m.exactC.map_epic b.range.proj_epic).iso hp ?_⟩⟩
    rw [← m.exactC.sub_ker, Sb.ker_proj, m.exactC.sub_range, hb,
      hq.range_seq, Sb.range_incl]

end Map

namespace Conjugation

variable {R' S' : Arith} {r : Reversal R R'} {s : Reversal S S'} {m : Map R S}
  {n : Map R' S'} (c : Conjugation r s m.toTMap n.toTMap)

include c

private theorem same_left (h : n.SameBundles) : m.SameBundles where
  full A B f := by
    obtain ⟨z,hz⟩ := h.full (r.bundle B) (r.bundle A)
      ((c.bundle B).inv ≫ₐ s.map (m.bundle A) (m.bundle B) f ≫ₐ (c.bundle A).hom)
    obtain ⟨g,rfl⟩ := r.map_surjective _ _ z
    refine ⟨g,s.map_injective (m.bundle A) (m.bundle B) ((c.bundle A).hom_monic.cancel.mp ?_)⟩
    rw [c.bundle_natural, hz]; simp
  eso B := by
    obtain ⟨A,⟨e⟩⟩ := h.eso (s.bundle B)
    let j : IsoA (s.symm.bundle (s.bundle B)).obj (s.symm.bundle (n.bundle A)).obj :=
      S.obj.iso (s.symm.b.iso (isoObj (X := n.bundle A) (Y := s.bundle B) e))
    exact ⟨r.symm.bundle A,⟨((s.bounceBundle B).trans (j.trans (c.symm.bundle A))).symm⟩⟩

theorem same_iff : m.c.IsEquiv ↔ n.c.IsEquiv := by
  rw [← Map.sameBundles_iff, ← Map.sameBundles_iff]
  exact ⟨c.symm.same_left,c.same_left⟩

end Conjugation
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
