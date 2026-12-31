module

public import OAI.NumberTheory.Langlands.Coat
public import OAI.NumberTheory.Langlands.AG.DimensionRelative

/-!
# Weight as integral dimension

Weight of a k-point subset is closure dimension; for constructible
sets agrees with dimSet after lifting.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Higher

open Langlands
open _root_.CategoryTheory Space

open _root_.Topology TopologicalSpace
open scoped RatTopology

variable {k : Type} [Field k] {X Y : Space k}
    {S T : Set X.Pt} {s t : Set X.BasePts}

/-- Constancy near top point within its closure. -/
lemma steady {α : Type*} [TopologicalSpace α] {U : Set α} (h : IsConstructible U)
    (x : α) : ∃ V, IsOpen V ∧ x ∈ V ∧ ∀ y ∈ V, y ∈ closure {x} → (y ∈ U ↔ x ∈ U) := by
  induction h using IsConstructible.empty_union_induction with
  | open_retrocompact U o _ =>
    by_cases hx : x ∈ U
    · exact ⟨_,o,hx,fun _ h _ => iff_of_true h hx⟩
    · exact ⟨_,isOpen_univ,Set.mem_univ _,fun y _ hy =>
        iff_of_false (closure_minimal (Set.singleton_subset_iff.mpr hx)
          o.isClosed_compl hy) hx⟩
  | union _ _ _ _ ih jh =>
    obtain ⟨_,o,a,b⟩ := ih; obtain ⟨_,p,c,d⟩ := jh
    exact ⟨_,o.inter p,⟨a,c⟩,fun _ h m => or_congr (b _ h.1 m) (d _ h.2 m)⟩
  | compl _ _ ih =>
    obtain ⟨_,o,a,b⟩ := ih
    exact ⟨_,o,a,fun _ h m => not_congr (b _ h m)⟩

variable [BM (Space k)] [PlotAPI k] [Good X]

lemma closure_sp (h : IsConstructible S) {y} (hy : y ∈ closure S) :
    ∃ x ∈ S, x ≤ y := by
  suffices ∀ W : Closeds X.Pt, y ∈ closure (S ∩ W) → ∃ x ∈ S, x ≤ y from
    this ⊤ (by simpa using hy)
  intro W
  apply wellFounded_lt.induction W; clear W; intro W ih; next =>
    intro hx
    have hw : y ∈ W := closure_minimal Set.inter_subset_right W.isClosed hx
    by_cases hi : IsPreirreducible (W : Set X.Pt)
    · obtain ⟨x,e⟩ := PlotAPI.generic W.isClosed ⟨⟨y,hw⟩,hi⟩
      by_cases a : x ∈ S
      · exact ⟨x,a,pt_le_iff.mpr (e.symm ▸ hw)⟩
      obtain ⟨V,o,xv,c⟩ := steady h x
      have not_le : ¬ W ≤ ⟨Vᶜ,o.isClosed_compl⟩ := fun he =>
        he (show x ∈ (W:Set _) from e ▸ subset_closure rfl) xv
      refine ih _ (inf_lt_left.mpr not_le) ?_
      refine closure_mono ?_ hx
      exact fun z hz => ⟨hz.1,hz.2,fun zv => a ((c _ zv (e.symm ▸ hz.2)).mp hz.1)⟩
    simp only [isPreirreducible_iff_isClosed_union_isClosed, not_forall, not_or] at hi
    obtain ⟨u,v,cu,cv,e,a,b⟩ := hi
    have he : (W : Set _) = (W:Set _) ∩ u ∪ (W:Set _) ∩ v := by
      rw [← Set.inter_union_distrib_left, Set.inter_eq_self_of_subset_left e]
    rw [he,Set.inter_union_distrib_left, closure_union] at hx
    rcases hx with hx|hx
    · exact ih (W ⊓ ⟨u,cu⟩) (inf_lt_left.mpr (show ¬W ≤ ⟨u,cu⟩ from a)) hx
    · exact ih (W ⊓ ⟨v,cv⟩) (inf_lt_left.mpr (show ¬W ≤ ⟨v,cv⟩ from b)) hx

lemma closure_dim (h : IsConstructible S) : dimSet (closure S) = dimSet S :=
  le_antisymm
    (dimSet_le_iff.mpr fun _ hy => by
      obtain ⟨x, hx, hxy⟩ := closure_sp h hy
      exact (WithBot.coe_le_coe.mpr (dimCl_le hxy)).trans (dimCl_le_dimSet hx))
    (dimSet_mono subset_closure)

lemma dim_ne_top (S : Set X.Pt) : dimSet S ≠ ⊤ :=
  (lt_of_le_of_lt dimSet_le_dim (lt_top_iff_ne_top.mpr (PlotAPI.finite X))).ne

/-- Convert dimension to mass (for finite dims). -/
def unwt (d : WithBot ℕ∞) : WithBot ℤ := d.map fun n => n.toNat

lemma unwt_le {d e} (hd : d ≠ ⊤) (he : e ≠ ⊤) : unwt d ≤ unwt e ↔ d ≤ e := by
  cases d <;> cases e <;> simp [unwt]
  rename_i d e
  cases d <;> cases e <;> first | contradiction | simp

lemma unwt_add {d e} (hd : d ≠ ⊤) (he : e ≠ ⊤) :
    unwt (d + e) = unwt d + unwt e := by
  cases d <;> cases e <;> simp [unwt]
  rename_i d e
  change (↑(((d+e).toNat : ℤ))) = ((↑(d.toNat : ℤ) : WithBot ℤ) + _)
  simp [ENat.toNat_add (show d ≠ ⊤ by exact_mod_cast hd)
    (show e ≠ ⊤ by exact_mod_cast he)]

lemma unwt_le_int {d} (hd : d ≠ ⊤) (n : ℤ) :
    unwt d ≤ (n : WithBot ℤ) ↔ d ≤ dimBound n := by
  cases d
  · simp [unwt]
  rename_i d
  cases d
  · contradiction
  rename_i d
  cases n <;> simp [unwt, dimBound]
  omega

lemma mass_le_int {n : ℤ} : mass S ≤ (n : WithBot ℤ) ↔ dimSet S ≤ dimBound n :=
  unwt_le_int (dim_ne_top S) _

lemma mass_le_iff {d : WithBot ℤ} :
    mass S ≤ d ↔ ∀ x ∈ S, (iDim x : WithBot ℤ) ≤ d := by
  cases d
  · simp [mass, Set.eq_empty_iff_forall_notMem]
  rename_i d
  rw [mass_le_int,dimSet_le_iff]
  refine forall_congr' fun x => forall_congr' fun hx => ?_
  exact (unwt_le_int ((dimCl_le_dimSet hx).trans_lt
    (lt_top_iff_ne_top.mpr (dim_ne_top S))).ne d).symm

lemma mass_int {n : ℤ} : mass S ≤ (n : WithBot ℤ) ↔ S ⊆ dimLE X n := by
  rw [mass_le_iff]
  exact forall_congr' fun _ => forall_congr' fun _ => WithBot.coe_le_coe

lemma mass_mono (h : S ⊆ T) : mass S ≤ mass T :=
  (unwt_le (dim_ne_top _) (dim_ne_top _)).mpr (dimSet_mono h)

lemma wt_tr (h : IsConstructible S) : wt (tr S) = mass S := by
  simp only [wt, mass, veil_tr h, closure_dim h]

lemma thin_tr (h : IsConstructible S) {n} :
    Thin (tr S) n ↔ S ⊆ dimLE X n := by rw [Thin,wt_tr h,mass_int]

lemma wt_eq_mass (h : IsConstructible s) : wt s = mass (coat s) := by
  rw [← wt_tr (coat_c s), tr_coat h]

lemma wt_mono (h : s ⊆ t) : wt s ≤ wt t := mass_mono (veil_mono h)

lemma Thin.sub {n} (h : Thin s n) (he : t ⊆ s) : Thin t n := (wt_mono he).trans h

lemma wt_union (s t : Set X.BasePts) : wt (s ∪ t) = wt s ⊔ wt t := by
  apply le_antisymm _ (sup_le (wt_mono Set.subset_union_left) (wt_mono Set.subset_union_right))
  rw [wt, veil, Set.image_union, closure_union, mass_le_iff]
  rintro x (hx|hx)
  · exact le_sup_of_le_left ((mass_le_iff.mp le_rfl) _ hx)
  · exact le_sup_of_le_right ((mass_le_iff.mp le_rfl) _ hx)

section
omit [BM (Space k)] [PlotAPI k] [Good X]

lemma Thin.mono {n m} (h : Thin s n) (e : n ≤ m) : Thin s m :=
  le_trans h (WithBot.coe_le_coe.mpr e)

lemma wt_closure (s : Set X.BasePts) : wt (closure s) = wt s :=
  congrArg mass (veil_closure s)

@[simp] lemma wt_bot : wt s = ⊥ ↔ s = ∅ := by simp [wt,mass,veil]

@[simp] lemma wt_empty : wt (∅ : Set X.BasePts) = ⊥ := wt_bot.mpr rfl

lemma Thin.empty (n) : Thin (∅ : Set X.BasePts) n := by simp [Thin]
end

lemma wt_univ : wt (Set.univ : Set X.BasePts) = unwt (dim X) := by
  rw [← dimSet_univ]; exact wt_tr (S:= Set.univ (α:=X.Pt))  .univ

lemma wt_singleton (x : X.BasePts) : wt {x} = 0 := by
  rw [← tr_singleton x, wt_tr (PlotAPI.rat_closed _).cstr,
    mass, dimSet_singleton,
    dimCl_eq_zero.mpr (isMax_iff_closed.mpr (PlotAPI.rat_closed _))]
  rfl

lemma wt_nonneg (h : s.Nonempty) : 0 ≤ wt s := by
  obtain ⟨x,h⟩ := h
  rw [← wt_singleton x]; exact wt_mono (Set.singleton_subset_iff.mpr h)

lemma Thin.union {n} (hs : Thin s n) (ht : Thin t n) : Thin (s ∪ t) n := by
  rw [Thin, wt_union]; exact sup_le hs ht

omit [BM (Space k)] [PlotAPI k] [Good X] in
lemma wt_int (h : s.Nonempty) : ∃ n : ℤ, wt s = n :=
  WithBot.ne_bot_iff_exists.mp (wt_bot.not.mpr h.ne_empty) |>.imp fun _ e => e.symm

lemma wt_dense (hs : IsPreirreducible s) (ht : t ⊆ s) (h : wt s ≤ wt t) :
    s ⊆ closure t := by
  rw [← tr_veil]
  intro z hz
  have hi : IsIrreducible (veil s) :=
    ⟨⟨_,sub_veil _ hz⟩,(hs.image _ (rat_cont X).continuousOn).closure⟩
  obtain ⟨x,e⟩ := PlotAPI.generic (veil_closed _) hi
  suffices x ∈ veil t by
    have l := closure_minimal (Set.singleton_subset_iff.mpr this) (veil_closed t)
    exact (e ▸ l : veil s ⊆ veil t) (sub_veil _ hz)
  by_contra hn
  have b : veil t ⊆ dimLE X (iDim x - 1) := by
    intro y hy
    have : x < y := (pt_le_iff.mpr (e.symm ▸ veil_mono ht hy)).lt_of_ne
      (fun eq => hn (eq.symm ▸ hy))
    rw [mem_dimLE]
    exact Int.le_sub_one_of_lt (iDim_lt (PlotAPI.finite _) this)
  have := (mass_int.mp (le_trans h (mass_int.mpr b))) (e ▸ subset_closure rfl : x ∈ veil s)
  rw [mem_dimLE] at this
  omega
