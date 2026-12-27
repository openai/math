module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Parcel.Stamp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Range.CosetFiltration.Filtration


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Parcel

open _root_.CategoryTheory CategoryTheory Limits Common Stars SharedCat

variable {S : Finset Nat.Primes} (p : Parcel S) (σ τ : ℝ → p.Cos)
    {live : Set ℝ}
    {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
    (P : Venue live C (.glob S)) {F : C ⥤ D} {J : Finset ℝ}


open Range.CosetFiltration
open Classical

/-- Assignments on J, extended by the identity outside. -/
abbrev Ballot (J : Finset ℝ) := {s : ℝ → p.Cos // ∀ k ∉ J, s k = p.o}

def blank (J : Finset ℝ) : p.Ballot J := ⟨fun _ => p.o, fun _ _ => rfl⟩

variable {p}

lemma ballot_ext {s t : p.Ballot J} (h : ∀ k ∈ J, s.val k = t.val k) :
    s = t := Subtype.ext (funext fun k => if hk : k ∈ J then h k hk
      else (s.property k hk).trans (t.property k hk).symm)

lemma ballot_finite : Finite (p.Ballot J) := by
  have := p.finite
  refine Finite.of_injective (fun s (k : J) => s.val k) ?_
  exact fun _ _ e => ballot_ext fun k hk => congrFun e ⟨k, hk⟩

def supp (s : p.Ballot J) := J.filter fun k => s.val k ≠ p.o

lemma mem {s : p.Ballot J} {k} : k ∈ supp s ↔ s.val k ≠ p.o := by
  rw [supp, Finset.mem_filter]
  exact and_iff_right_of_imp (fun ne => by_contra fun nk => ne (s.property k nk))

lemma different {s t : p.Ballot J} {A} (ne : t ≠ s)
    (low : (supp t).card ≤ (supp s).card) (fits : supp s ⊆ A) :
    ¬ ∀ k ∈ A, s.val k = t.val k := by
  intro h
  have e : supp s = supp t := Finset.eq_of_subset_of_card_le
    (fun k hk => mem.mpr (h k (fits hk) ▸ mem.mp hk)) low
  apply ne
  refine (ballot_ext (fun k _ => ?_)).symm
  by_cases hk : k ∈ supp s
  · exact h k (fits hk)
  rw [not_ne_iff.mp (mem.not.mp hk)]
  exact (not_ne_iff.mp (mem.not.mp (e ▸ hk))).symm

lemma partial_ballot (s : p.Ballot J) {A} (outside : ¬ supp s ⊆ A) :
    ∃ t : p.Ballot J, (supp t).card < (supp s).card ∧ ∀ k ∈ A, t.val k = s.val k := by
  let t : p.Ballot J :=
    ⟨fun k => if k ∈ A then s.val k else p.o, fun k nk => by simp [s.property k nk]⟩
  have e : supp t = supp s ∩ A := by
    ext k
    rw [mem, Finset.mem_inter, mem]
    by_cases h : k ∈ A <;> simp [t, h]
  refine ⟨t, Finset.card_lt_card ?_, fun k hk => ite_eq_left hk⟩
  rw [e]
  exact ⟨Finset.inter_subset_left, fun g => outside (le_trans g Finset.inter_subset_right)⟩

variable (p)
lemma stamp_sum [Fintype (p.Ballot J)] (i x) :
    ∑ s : p.Ballot J, p.stamp s.val J i x = 𝟙 _ := by
  refine p.ev_ext fun g => ?_
  let s : p.Ballot J := ⟨fun k => if k ∈ J then rel S x i k • p.slot g else p.o, fun _ h => ite_eq_right h⟩
  have h : p.admits s.val J i x (p.slot g) := fun k hk => (ite_eq_left hk).symm
  rw [Preadditive.sum_comp, Category.id_comp,
    Finset.sum_eq_single_of_mem s (Finset.mem_univ _)]
  · exact p.cut_ev h
  · exact fun _ _ ne => p.cut_zero fun g' => ne
      (ballot_ext fun k hk => (g' k hk).symm.trans (h k hk))

lemma mask_sum [Fintype (p.Ballot J)] (a) (e : a.val.face = J) :
    ∑ s : p.Ballot J, p.mask s.val P a = 𝟙 _ := by
  subst J
  unfold mask
  rw [← P.act_sum a (fun s _ => p.label_stamp _ a.val.root_mem),
    P.act_eq _ (p.stamp_sum _)]
  simp

variable {P} [F.Additive]
    (X : Fold F (p.original.system P))
    (Y : ∀ s, Fold F ((p.mixed s).system P))

lemma face_sum [Fintype (p.Ballot J)] :
    ∑ s : p.Ballot J, p.stampFace X (Y s.val) J = 𝟙 _ := by
  refine X.hom_ext fun a e => ?_
  rw [Preadditive.sum_comp, Category.id_comp]
  simp_rw [p.stamp_proj X _ a e]
  rw [← Preadditive.comp_sum, ← F.map_sum, p.mask_sum P a e, F.map_id, Category.comp_id]

variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [HasLimitsOfSize.{0,0} D] [AB5StarOfSize.{0,0} D]
    (rich : P.Rich)
include rich

lemma grading (hj : (↑J : Set ℝ) ⊆ live) :
    Grading J (p.blank J) supp (fun s => p.read X (Y s.val)) where
  subset _ := Finset.filter_subset ..
  empty s := by
    rw [Finset.eq_empty_iff_forall_notMem]
    simp only [mem, not_ne_iff]
    exact ⟨fun h => Subtype.ext (funext h), by rintro rfl; exact fun _ => rfl⟩
  joint A sub _ x h := by
    let := @ballot_finite S p A
    let := Fintype.ofFinite (p.Ballot A)
    rw [← Category.comp_id x, ← p.face_sum X Y, Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun s _ => ?_
    let t : p.Ballot J := ⟨s.val, fun k nk => s.property k fun hk => nk (sub hk)⟩
    rw [stampFace, ← Category.assoc, h t, zero_comp]
  lift s A fits :=
    ⟨_, p.write_read .., fun _ ne low => p.write_disjoint X _ _ (different ne low fits)⟩
  smaller s A outside := by
    obtain ⟨t, low, e⟩ := partial_ballot s outside
    exact ⟨t, low, fun _ => p.by_agreement X _ _ e _⟩
  cube s K ne union dj := rich.cube _ (p.sharded _) (Y s.val) _ _ ne dj
    (fun _ h => hj (union ▸ Finset.mem_union_left _ h))
    (fun _ h => hj (union ▸ Finset.mem_union_right _ h))

attribute [local instance] Abelian.hasFiniteBiproducts

theorem shapiro (hj : (↑J : Set ℝ) ⊆ live) (hl : live.Infinite) (i : ℤ) :
    let f := (collect J i).map (p.read X (Y (fun _ => p.o)))
    Epi f ∧ (i < J.card - 1 → IsIso f) := by
  by_cases hi : i < J.card - 1
  · obtain ⟨a, ha⟩ := (hl.sdiff J.finite_toSet).nonempty
    have e : (↑(insert a J) : Set ℝ) ⊆ live := by rw [Finset.coe_insert]; exact Set.insert_subset ha.1 hj
    have := @ballot_finite S p (insert a J)
    have iso : IsIso ((collect J i).map (p.read X (Y (fun _ => p.o)))) :=
      (Range.isIso_iff_larger_block (rich.omission_station _ X)
        (rich.omission_sharded _ (p.sharded _) _) (Finset.subset_insert a J) e _ i hi).mpr
      (((p.grading X Y rich e).origin_bound i).1
        (by rw [Finset.card_insert_of_notMem ha.2]; omega))
    exact ⟨inferInstance, fun _ => iso⟩
  have := @ballot_finite S p J
  exact ⟨((p.grading X Y rich hj).origin_bound i).2 (le_of_not_gt hi), fun h => (hi h).elim⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Parcel
