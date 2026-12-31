module

public import OAI.NumberTheory.Langlands.Mor.QuotIso
import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Gluing quotients across ports: abstract lemmas
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open scoped Ac

variable {C : Ac} [Abel C]

/-- Quotient projection with given kernel. -/
structure QProj {X Y : C} (p : Mor X Y) (A : Sb X) : Prop where
  epic : p.Epic
  ker : p.ker = A

namespace QProj

variable {X Y Z : C} {f : Mor X Y} {A : Sb X} {B : Sb Y}

theorem proj (A : Sb X) : QProj A.proj A := ⟨A.proj_epic,A.ker_proj⟩

theorem iso {p : Mor X Y} {q : Mor X Z} (hp : QProj p A) (hq : QProj q A) :
    ∃ i : IsoA Y Z, p ≫ₐ i.hom = q :=
  ⟨hp.epic.iso hq.epic (hp.ker.trans hq.ker.symm), Mor.Epic.iso_hom ..⟩

theorem seq {p : Mor Y Z} (hp : QProj p B) (h : f.QuotIso A B) : QProj (f ≫ₐ p) A := by
  have s : p.QuotIso B ⊥ := ⟨by simp [hp.ker], by rw [hp.epic.range,top_sup_eq]⟩
  have t := h.seq s
  exact ⟨Mor.epic_iff_range.mpr (by simpa using t.range),by simpa using t.pull⟩

theorem factor {p : Mor X Z} (hp : QProj p A) (h : f.QuotIso A B) :
    ∃ q : Mor Y Z, QProj q B ∧ f ≫ₐ q = p := by
  obtain ⟨i,hi⟩ := ((proj B).seq h).iso hp
  exact ⟨B.proj ≫ₐ i.hom,
    ⟨B.proj_epic.seq i.hom_epic, by rw [i.hom_monic.ker_seq,B.ker_proj]⟩,
    by rw [← Mor.seq_assoc,hi]⟩

theorem unique {p q : Mor Y Z} (hp : QProj p B) (hq : QProj q B)
    (h : f.QuotIso A B) (e : f ≫ₐ p = f ≫ₐ q) : p = q := by
  obtain ⟨i,rfl⟩ := hp.iso hq
  have z : aid _ = i.hom := (hp.seq h).epic.cancel.mp (by
    rw [Mor.seq_aid, Mor.seq_assoc]; exact e)
  rw [← z,Mor.seq_aid]

end QProj

/-- A compatible family of quotient projections. -/
theorem glueQProj {I : Type*} [Preorder I] {X : I → C}
    (A : ∀ i, Sb (X i)) (r : ∀ i j, Mor (X i) (X j)) (s : I → Prop)
    (trans : ∀ {i j k}, s i → s j → s k → j ≤ i → k ≤ j → r i j ≫ₐ r j k = r i k)
    (iso : ∀ {i j}, s i → s j → j ≤ i → (r i j).QuotIso (A i) (A j))
    (dir : ∀ {i j}, s i → s j → ∃ k, s k ∧ k ≤ i ∧ k ≤ j)
    {o : I} (ho : s o) :
    ∃ p : ∀ i, Mor (X i) (A o).quot,
      (∀ {i}, s i → QProj (p i) (A i)) ∧
      (∀ {i j}, s i → s j → j ≤ i → r i j ≫ₐ p j = p i) := by
  choose! q hq e using fun j hj le => (QProj.proj _).factor (iso ho (j := j) hj le)
  have c {j k} (hj : s j) (hk : s k) (le : j ≤ o) (lt : k ≤ j) :
      r j k ≫ₐ q k = q j :=
    ((hq k hk (lt.trans le)).seq (iso hj hk lt)).unique (hq j hj le) (iso ho hj le) (by
      rw [← Mor.seq_assoc, trans ho hj hk le lt, e _ hk (lt.trans le), e _ hj le])
  have ex (i) (hi : s i) :
      ∃ p, QProj p (A i) ∧ ∀ j, s j → j ≤ o → j ≤ i → r i j ≫ₐ q j = p := by
    obtain ⟨l,hl,lo,li⟩ := dir ho hi
    refine ⟨_, (hq _ hl lo).seq (iso hi hl li), ?_⟩
    intro j hj jo ji
    obtain ⟨k,hk,kl,kj⟩ := dir hl hj
    rw [← c hl hk lo kl,← c hj hk jo kj,← Mor.seq_assoc,← Mor.seq_assoc,
      trans hi hl hk li kl, trans hi hj hk ji kj]
  choose! p hp ep using ex
  refine ⟨p, fun hi => hp _ hi, ?_⟩
  intro i j hi hj l
  obtain ⟨k,hk,ko,kj⟩ := dir ho hj
  rw [← ep j hj k hk ko kj, ← Mor.seq_assoc, trans hi hj hk l kj,
    ep _ hi _ hk ko (kj.trans l)]

/-- Unify specifications that hold uniquely and persist up. -/
theorem unify_ports {I Z : Type*} [Preorder I] (s : I → Prop) (P : I → Z → Prop)
    (hne : ∃ i, s i)
    (dir : ∀ {i j}, s i → s j → (∃ k, s k ∧ k ≤ i ∧ k ≤ j) ∨ ∀ x y : Z, x = y)
    (ex : ∀ i, s i → ∃! x, P i x)
    (up : ∀ {i j x}, s i → s j → j ≤ i → P j x → P i x) :
    ∃ x, ∀ i, s i → P i x := by
  obtain ⟨i,hi⟩ := hne
  obtain ⟨x,_,u⟩ := ex i hi
  refine ⟨x,fun j hj => ?_⟩
  rcases dir hi hj with ⟨k,hk,a,b⟩|d
  · obtain ⟨y,h,_⟩ := ex k hk
    exact u y (up hi hk a h) ▸ up hj hk b h
  · obtain ⟨y,h,_⟩ := ex j hj; exact d y x ▸ h

end OAI.NumberTheory.Langlands.FundamentalCurve
