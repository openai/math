module

public import OAI.NumberTheory.Langlands.AG.EulerAt
public import OAI.NumberTheory.Langlands.AG.Dense
public import OAI.NumberTheory.Langlands.AG.HeightBasic

/-!
# Euler operation respects relations of effective vertical divisors
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open Space

variable {k : Type} [Field k] {X Y : Space k} {G : GD X} {t : Parameter G}
variable {L M : VLine t} {s : L.Sec} {w : M.Sec} {f : Y ⟶ X}

lemma VLine.Extends.zero_subset_param (hs : L.Extends s) (ht : t.Regular) :
    s.zeroSet ⊆ t.sec.zeroSet :=
  hs.supp ht ▸ hs.effective.subset ht

variable [ChowBM k] [Biv (Space k)] [Orientation k]

namespace VLine

def Pays (f : Y ⟶ X) (d : VDiv t) (α : Op f) : Prop :=
  ∃ (L : VLine t) (s : L.Sec), L.Extends s ∧ L.div = d ∧ eulerAt s f = α

lemma Extends.pays (hs : L.Extends s) (f : Y ⟶ X) :
    Pays f L.div (eulerAt s f) :=
  ⟨_,_,hs,rfl,rfl⟩

namespace Pays

variable [CycleAPI k] [FlatAPI k] [TotalChowAPI k] [EulerOnAPI k]

variable {d e : VDiv t} {α β : Op f} (ht : t.Regular) (hf : Carries f t.sec.zeroSet)
include ht hf

lemma unique (ha : Pays f d α) (hb : Pays f d β) : α = β := by
  obtain ⟨L,s,hs,rfl,rfl⟩ := ha
  obtain ⟨M,w,hw,h,rfl⟩ := hb
  obtain ⟨e,he⟩ := (div_eq_iff ..).mp h.symm
  rw [hw.unique (hs.map e.hom he) ht]
  exact (eulerAt_iso L.line.isLine M.line.isLine s hf (hs.zero_subset_param ht)
    ((EQC.forget G).mapIso e)).symm

lemma add (ha : Pays f d α) (hb : Pays f e β) :
    Pays f (d + e) (α + β) := by
  obtain ⟨L,s,hs,rfl,rfl⟩ := ha
  obtain ⟨M,w,hw,rfl,rfl⟩ := hb
  exact ⟨_,_,hs.mul hw, div_mul ..,
    eulerAt_tensor L.line.isLine M.line.isLine s w hf
      (hs.zero_subset_param ht) (hw.zero_subset_param ht)⟩

lemma zero : Pays f (0 : VDiv t) 0 := by
  obtain ⟨L,h,s,hs⟩ := VDiv.effective_zero (t := t)
  have p : Pays f (0 : VDiv t) (eulerAt s f) := h ▸ hs.pays f
  have q := add ht hf p p
  rw [add_zero] at q
  have hz := unique ht hf q p
  exact (add_left_cancel (hz.trans (add_zero _).symm)) ▸ p

lemma nsmul (ha : Pays f d α) (n : ℕ) : Pays f (n • d) (n • α) := by
  induction n with
  | zero => rw [zero_smul,zero_smul]; exact zero ht hf
  | succ n ih => rw [succ_nsmul,succ_nsmul]; exact add ht hf ih ha

end Pays


variable [CycleAPI k] [FlatAPI k] [TotalChowAPI k] [EulerOnAPI k]

/-- Euler respects a relation of vertical divisors after restriction. -/
lemma base_relation (ht : t.Regular) (hf : Carries f t.sec.zeroSet)
    (hs : L.Extends s) (hw : M.Extends w)
    {U V : Space k} {i : U ⟶ X} {j : V ⟶ Y} {g : V ⟶ U}
    (p : IsPullback j g f i)
    (hu : (t.over i).Regular) (n m : ℕ)
    (rel : VDiv.pull (GD.fromDiscrete _ _) (t.over_away i)
      (n • L.div - m • M.div) = 0) :
    n • (eulerAt s f).base p = m • (eulerAt w f).base p := by
  rw [eulerAt_base L.line.isLine s hf (hs.zero_subset_param ht),
    eulerAt_base M.line.isLine w hf (hw.zero_subset_param ht)]
  have hg : Carries g (t.over i).sec.zeroSet := by
    change Carries g (t.sec.pull i).zeroSet
    rw [QC.Sec.zeroSet_pull]
    exact hf.base p
  rw [map_sub, sub_eq_zero, map_nsmul, map_nsmul] at rel
  apply Pays.unique hu hg
    (Pays.nsmul hu hg ((hs.pull (GD.fromDiscrete _ _) (t.over_away i)).pays g) n)
  exact (show Pays g (n • VDiv.pull _ _ L.div) _ from rel.symm ▸
    Pays.nsmul hu hg ((hw.pull (GD.fromDiscrete _ _) (t.over_away i)).pays g) m)

end VLine
end OAI.NumberTheory.Langlands.AG
