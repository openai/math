module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Direct.Length
public import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Defs

/-! Local length criteria for direct sums. -/

@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet

open Finset (univ)

variable {C : Sheet} {ι : Type*}
variable {s : Finset ι} {U A B : ι → C.Cut} (ℓ : C.LocLen)

lemma LocLen.local_sup_family :
    ℓ.Local (s.sup U) ↔ ∀ i ∈ s, ℓ.Local (U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s _ ih => simp [ih]

lemma _root_.Finset.SupIndep.loc_sup (h : s.SupIndep U) (hl : ℓ.Local (s.sup U)) :
    ℓ (s.sup U) = ∑ i ∈ s, ℓ (U i) :=
  h.val_below ℓ le_rfl ℓ.zero (fun _ _ a b => ℓ.val (hl.of_le a) (hl.of_le b))

lemma _root_.Finset.SupIndep.loc_gap_sup (h : s.SupIndep U)
    (hl : ℓ.Local (s.sup U))
    (ha : ∀ i ∈ s, A i ≤ U i) (hb : ∀ i ∈ s, B i ≤ U i) :
    ℓ.gap (s.sup A) (s.sup B) = ∑ i ∈ s, ℓ.gap (A i) (B i) := by
  have hab : ∀ i ∈ s, A i ⊓ B i ≤ U i :=
    fun i hi => inf_le_left.trans (ha i hi)
  unfold LocLen.gap
  rw [h.sup_inf_sup ha hb, (h.mono ha).loc_sup ℓ (hl.of_le (Finset.sup_mono_fun ha)),
    (h.mono hab).loc_sup ℓ (hl.of_le (Finset.sup_mono_fun hab)),
    Finset.sum_sub_distrib]

lemma _root_.Finset.SupIndep.loc_d1_sup (h : s.SupIndep U)
    (hl : ℓ.Local (s.sup U))
    (ha : ∀ i ∈ s, A i ≤ U i) (hb : ∀ i ∈ s, B i ≤ U i) :
    ℓ.d1 (s.sup A) (s.sup B) = ∑ i ∈ s, ℓ.d1 (A i) (B i) := by
  unfold LocLen.d1
  rw [h.loc_gap_sup ℓ hl ha hb, h.loc_gap_sup ℓ hl hb ha, Finset.sum_add_distrib]

lemma _root_.Finset.loc_sup_le (hl : ℓ.Local (s.sup U)) :
    ℓ (s.sup U) ≤ ∑ i ∈ s, ℓ (U i) :=
  Finset.val_sup_le_below ℓ le_rfl ℓ.zero
    (fun _ _ a b => ℓ.val (hl.of_le a) (hl.of_le b))
    (fun _ a => ℓ.nonneg (hl.of_le a))

lemma _root_.Finset.supIndep_of_loc_le [ℓ.Strict]
    (hl : ℓ.Local (s.sup U)) (h : ∑ i ∈ s, ℓ (U i) ≤ ℓ (s.sup U)) :
    s.SupIndep U :=
  Finset.supIndep_of_val_le_below ℓ le_rfl ℓ.zero
    (fun _ _ a b => ℓ.val (hl.of_le a) (hl.of_le b))
    (fun _ a ha => ℓ.zero.ge.trans_lt <|
      LocLen.Strict.strict (hl.of_le a) (bot_lt_iff_ne_bot.mpr ha)) h

namespace Direct
variable [Fintype ι] {X : C.Ob}

lemma loc_eq (h : Direct X U) (hl : ℓ.Local X.full) :
    ℓ.obj X = ∑ i, ℓ (U i) := by
  unfold LocLen.obj
  rw [← h.sup_eq, h.indep.loc_sup ℓ (hl.of_le h.sup_eq.le)]

lemma loc_sup (h : Direct X U)
    (hl : ℓ.Local X.full) (ha : ∀ i, A i ≤ U i) :
    ℓ (univ.sup A) = ∑ i, ℓ (A i) :=
  (h.indep_sub ha).loc_sup ℓ (hl.of_le (Finset.sup_le fun i _ => (ha i).trans (h.le i)))

lemma loc_gap_sup (h : Direct X U)
    (hl : ℓ.Local X.full) (ha : ∀ i, A i ≤ U i) (hb : ∀ i, B i ≤ U i) :
    ℓ.gap (univ.sup A) (univ.sup B) = ∑ i, ℓ.gap (A i) (B i) :=
  h.indep.loc_gap_sup ℓ (hl.of_le h.sup_eq.le) (fun i _ => ha i) (fun i _ => hb i)

lemma loc_d1_sup (h : Direct X U)
    (hl : ℓ.Local X.full) (ha : ∀ i, A i ≤ U i) (hb : ∀ i, B i ≤ U i) :
    ℓ.d1 (univ.sup A) (univ.sup B) = ∑ i, ℓ.d1 (A i) (B i) :=
  h.indep.loc_d1_sup ℓ (hl.of_le h.sup_eq.le) (fun i _ => ha i) (fun i _ => hb i)

variable [ℓ.Strict]

lemma of_sup_loc (hl : ℓ.Local X.full) (hs : univ.sup U = X.full)
    (hr : ∑ i, ℓ (U i) ≤ ℓ.obj X) :
    Direct X U :=
  ⟨Finset.supIndep_of_loc_le ℓ (hl.of_le hs.le) (by rw [hs]; exact hr), hs⟩

lemma of_indep_loc (hl : ℓ.Local X.full) (hi : univ.SupIndep U)
    (ht : ∀ i, U i ≤ X.full) (hr : ℓ.obj X ≤ ∑ i, ℓ (U i)) : Direct X U := by
  refine ⟨hi, ?_⟩
  have hb := Finset.sup_le (s:=univ) (fun i _ => ht i)
  rw [← hi.loc_sup ℓ (hl.of_le hb)] at hr
  by_contra ne
  exact (LocLen.Strict.strict hl (hb.lt_of_ne ne)).not_ge hr

end Direct
end OAI.NumberTheory.BSD.RADCOM.Sheet
