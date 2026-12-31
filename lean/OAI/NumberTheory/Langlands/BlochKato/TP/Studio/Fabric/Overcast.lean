module

public import Mathlib.Data.Set.Card

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Loupe
import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Cone

/-!
# Regular slot cohomology and section presentations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

open DC Function

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable {F : Fabric R D} {K : Set D} {d : D} {m : ℤ}

lemma Reg.upper (h : F.Reg K) (hf : K.Finite)
    (hw : ∀ e ∈ corners K d, (F.w e).cx.AtMost m) :
    (F.slot K d).AtMost m := by
  induction K, hf using Set.Finite.induction_on generalizing d with
  | empty =>
    have q := Hom.quasi_of_bijective _ (F.rf_empty_bij d)
    exact q.atMost_iff.mp (hw d (mem_corners_self ..))
  | @insert c K hc _ ih =>
    rw [corners_insert hc] at hw
    have hK := h.subset (Set.subset_insert c K)
    have bot := ih (d := d-c) hK (fun e he => hw e (.inr he))
    have top := ih (d := d) hK (fun e he => hw e (.inl he))
    intro i hi
    let := top i hi
    have s := (h.monic hc).short d
    have epi : Surjective ((F.cut K c d).H i) :=
      fun z => (s.exact_H_δ i (i+1) rfl z).mp ((bot _ (by omega)).elim ..)
    exact epi.subsingleton

lemma Reg.lower (h : F.Reg K) (hf : K.Finite)
    (hw : ∀ e ∈ corners K d, (F.w e).cx.AtLeast (m + K.ncard)) :
    (F.slot K d).AtLeast m := by
  induction K, hf using Set.Finite.induction_on generalizing d m with
  | empty =>
    have q := Hom.quasi_of_bijective _ (F.rf_empty_bij d)
    exact q.atLeast_iff.mp (by simpa using hw d (mem_corners_self ..))
  | @insert c K hc hf ih =>
    rw [corners_insert hc, Set.ncard_insert_of_notMem hc hf, Nat.cast_add, Nat.cast_one,
      add_comm _ (1:ℤ), ← add_assoc] at hw
    have hK := h.subset (Set.subset_insert c K)
    have bot := ih (d := d-c) hK (fun e he => hw e (.inr he))
    have top := ih (d := d) hK (fun e he => hw e (.inl he))
    intro i hi
    let := top i (by omega)
    have s := (h.monic hc).short d
    have epi : Surjective ((F.cut K c d).H i) :=
      fun z => (s.exact_H_δ i (i+1) rfl z).mp ((bot _ (by omega)).elim ..)
    exact epi.subsingleton

omit [IsOrderedAddMonoid D] in
lemma To.castH (y : F.W d) {L e} (h : F.To K d L e) :
    h.map.H 0 (F.castH K d y) = F.castH L e ⟨y.val,h.w y.2.1,y.2.2⟩ := rfl

lemma Reg.castH_surj (h : F.Reg K) (hf : K.Finite)
    (hw : ∀ e ∈ corners K d, (F.w e).cx.AtMost 0) :
    Surjective (F.castH K d) := by
  induction K, hf using Set.Finite.induction_on with
  | empty =>
    have q := Hom.quasi_of_bijective _ (F.rf_empty_bij d)
    exact (q 0).surjective.comp
      (((F.w d).cx.mkH_surjective 0).comp (F.Wcycles d).surjective)
  | @insert c K hc hf ih =>
    rw [corners_insert hc] at hw
    have hK := h.subset (Set.subset_insert c K)
    have bot := hK.upper hf (d := d-c) (fun e he => hw e (.inr he))
    have s := (h.monic hc).short d
    intro z
    obtain ⟨a,rfl⟩ := (s.exact_H_δ 0 1 rfl z).mp ((bot 1 (by decide)).elim ..)
    obtain ⟨y,rfl⟩ := ih hK (fun e he => hw e (.inl he)) a
    exact ⟨y, ((F.to_res (Set.subset_insert c K) d).castH y).symm⟩

variable {M : Type} [AddCommGroup M] [Module R M]

/-- The section denominator formed using possibly another ambient. -/
def drain (p : D → Submodule R M) (K : Set D) (d : D) : Submodule R M :=
  ⨆ c ∈ K, ⨆ (_ : 0 ≤ c), p (d-c)

section
omit [IsOrderedAddMonoid D]
variable (p : D → Submodule R M)

lemma le_drain {c : D} (hc : c ∈ K) (hn : 0 ≤ c) :
    p (d-c) ≤ drain p K d :=
  le_iSup_of_le c (le_iSup_of_le hc (le_iSup_of_le hn le_rfl))

lemma drain_le {B : Submodule R M} (h : ∀ c ∈ K, 0 ≤ c → p (d-c) ≤ B) :
    drain p K d ≤ B :=
  iSup₂_le fun c hc => iSup_le (h c hc)

lemma drain_subset {L : Set D} (h : K ⊆ L) : drain p K d ≤ drain p L d :=
  drain_le _ fun _ hc hn => le_drain _ (h hc) hn

lemma drainW_le : drain F.W K d ≤ (F.den K d).space ⊓ F.A.cycles 0 :=
  drain_le _ fun _ hc hn _ hx => ⟨F.le_den hc hn d hx.1,hx.2⟩

end

lemma Reg.drain_eq (h : F.Reg K) (hf : K.Finite)
    (hw : ∀ e ∈ corners K d, (F.w e).cx.AtMost 0) (pos : F.Pos) :
    drain F.W K d = (F.den K d).space ⊓ F.A.cycles 0 := by
  apply le_antisymm drainW_le
  induction K, hf using Set.Finite.induction_on with
  | empty => simp
  | @insert c K hc hf ih =>
    rw [corners_insert hc] at hw
    have hK := h.subset (Set.subset_insert c K)
    have hc0 := (h.monic hc).nonneg
    rintro x ⟨hx,hz⟩
    let y : F.W d := ⟨x,F.den_le_w _ d hx,hz⟩
    have k := ((F.to_res (Set.subset_insert c K) d).kill_iff pos y).mpr hx
    obtain ⟨a,ha⟩ := ((h.monic hc).short d |>.exact_H 0 _).mp k
    obtain ⟨u,rfl⟩ := hK.castH_surj hf (fun e he => hw e (.inr he)) a
    have f := F.to_up K (sub_le_self d hc0)
    let v : F.W d := ⟨_, f.w u.2.1, u.2.2⟩
    have z := (castH_zero (K := K) pos (y-v)).mp
      (by rw [map_sub, sub_eq_zero, ← ha]; exact f.castH u)
    have b := ih hK (fun e he => hw e (.inl he))
      (show (y-v).val ∈ _ from ⟨z,(y-v).2.2⟩)
    rw [show x = (y-v).val + u.val from (sub_add_cancel x u.val).symm]
    exact Submodule.add_mem _ (drain_subset _ (Set.subset_insert ..) b)
      (le_drain _ (Set.mem_insert ..) hc0 u.2)

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
