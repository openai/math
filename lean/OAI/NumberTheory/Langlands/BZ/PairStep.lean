module

public import OAI.NumberTheory.Langlands.BZ.GenericProof
public import OAI.NumberTheory.Langlands.BZ.CutSpectrum
import OAI.NumberTheory.Langlands.BZ.SupportProof
import OAI.NumberTheory.Langlands.BZ.LetterBasic
import OAI.NumberTheory.Langlands.BZ.OccursBasic
import OAI.NumberTheory.Langlands.BZ.Fusion

/-!
# Reducibility of cuspidal pairs: shift rule and cut orientation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

open RepresentationTheory.Langlands

/-- Internal packet hypotheses: support and generic theories, Hopf algebra,
and cardinality and derivative-shift results. -/
class PacketTheory (K : Type) [NontriviallyNormedField K] : Prop
    extends GenericTheory K, HopfTheory K where
  card_one [LocalFld K] [IsUltrametricDist K] (l : List (Irr K))
      (g : ∀ x ∈ l, x.Generic) : (packet l).card = 1 ↔ ∀ x ∈ packet l, x.Generic
  shift [LocalFld K] [IsUltrametricDist K] (x : Irr K) (ng : ¬ x.Generic) :
    ∃ u v w : Irr K, 0 < u.rank ∧ 0 < v.rank ∧ 0 < w.rank ∧
      (u,v) ∈ x.cuts ∧ (w,u.nu 1) ∈ x.cuts

class StringTheory (K : Type) [NontriviallyNormedField K] : Prop
    extends PacketTheory K where
  defect [LocalFld K] [IsUltrametricDist K] (x : Letter K) :
    (x.toIrr.cross (x.shift 1).toIrr).card ≠ 1

open scoped Classical

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

section

variable [LengthTheory K] [WhTheory K] [GK.Theory]

lemma packet_card_one_iff (l : List (Irr K)) (g : ∀ x ∈ l, x.Generic) :
    (packet l).card = 1 ↔ ∀ x ∈ packet l, x.Generic := by
  have h := card_packet_generic l
  rw [ite_eq_left g] at h
  rw [← h, ← Multiset.filter_eq_self]
  exact ⟨fun e => Multiset.eq_of_le_of_card_le (Multiset.filter_le _ _) e.le,
    fun e => by rw [e]⟩

end

theorem packetTheory_of (K : Type) [NontriviallyNormedField K]
    [GenericTheory K] [HopfTheory K] [GK.Theory] [Mirabolic.Theory] : PacketTheory K where
  card_one := packet_card_one_iff
  shift x ng := x.shift_pair (Nat.pos_of_ne_zero (fun e => ng (Irr.generic_zero e))) ng

namespace Letter

section

variable [PacketTheory K]

omit [PacketTheory K] in
private lemma repeats {x : Letter K} : x.toIrr.nu 1 ≠ x.toIrr := by
  intro e
  have f : x.shift 1 = x := toIrr_injective (by simpa [toIrr_shift])
  have := congrArg Letter.exp f
  simp at this

private lemma defect_cut {x y : Letter K} (d : (x.toIrr.cross y.toIrr).card ≠ 1) :
    ∃ z ∈ x.toIrr.cross y.toIrr, ¬ z.Generic ∧
      ((x.shift 1 = y ∧ (x.toIrr,y.toIrr) ∈ properCuts {z}) ∨
       (y.shift 1 = x ∧ (y.toIrr,x.toIrr) ∈ properCuts {z})) := by
  rw [← packet_pair, Ne, PacketTheory.card_one, packet_pair] at d
  · push Not at d
    obtain ⟨z,m,ng⟩ := d
    refine ⟨z,m,ng,?_⟩
    obtain ⟨u,v,w,p,q,r,c,e⟩ := PacketTheory.shift z ng
    have c' := Irr.mem_properCuts.mpr ⟨c,p,q⟩
    have e' := Irr.mem_properCuts.mpr ⟨e,r,p⟩
    have h := properCuts_mono (Multiset.singleton_le.mpr m)
    rw [Irr.properCuts_pair x.cuspidal y.cuspidal x.pos y.pos] at h
    have c1 := Multiset.mem_of_le h c'
    have e1 := Multiset.mem_of_le h e'
    simp only [Multiset.mem_add, Multiset.mem_singleton, Prod.mk.injEq] at c1 e1
    rcases c1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases e1 with ⟨_,h1⟩ | ⟨_,h1⟩
    · exact .inl ⟨toIrr_injective (by rw [toIrr_shift, Complex.ofReal_one,h1]),c'⟩
    · exact (repeats h1).elim
    · exact (repeats h1).elim
    · exact .inr ⟨toIrr_injective (by rw [toIrr_shift, Complex.ofReal_one,h1]),c'⟩
  · simp [Irr.generic_of_cuspidal x.cuspidal, Irr.generic_of_cuspidal y.cuspidal]

lemma cross_card_one {x y : Letter K} (hx : x.shift 1 ≠ y) (hy : y.shift 1 ≠ x) :
    (x.toIrr.cross y.toIrr).card = 1 := by
  by_contra d
  obtain ⟨_,_,_,h⟩ := defect_cut d
  exact h.elim (fun h => hx h.1) (fun h => hy h.1)

end

end Letter

lemma properCuts_generic [StringTheory K] {x y : Letter K} (h : x.shift 1 = y) {z : Irr K}
    (m : z ∈ x.toIrr.cross y.toIrr) (g : z.Generic) :
    properCuts {z} ≤ {(y.toIrr,x.toIrr)} := by
  have d : (x.toIrr.cross y.toIrr).card ≠ 1 := h ▸ StringTheory.defect x
  obtain ⟨a,t,ng,c⟩ := Letter.defect_cut d
  rcases c with ⟨_,c⟩ | ⟨r,_⟩
  · have ne : a ≠ z := by rintro rfl; exact ng g
    have le : ({a} : Multiset _) + {z} ≤ x.toIrr.cross y.toIrr := by
      refine (Multiset.le_iff_subset (by simp [ne])).mpr (by simp [m,t])
    have f := properCuts_mono le
    rw [properCuts_add, Irr.properCuts_pair x.cuspidal y.cuspidal x.pos y.pos] at f
    exact le_of_add_le_add_left ((add_le_add_left (Multiset.singleton_le.mpr c) _).trans f)
  · subst y
    have := congrArg Letter.exp r
    simp only [Letter.exp_shift] at this
    linarith

end OAI.NumberTheory.Langlands.BZ
