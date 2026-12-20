module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Cancel

/-! Finite sums of cuts. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet
variable {C : Sheet} {ι κ : Type*}
open scoped Classical

open Ob Arr Cut
namespace Stack

theorem box_eq [Fintype ι] (s : C.Stack ι) (U : ι → C.Cut) :
    s.box U = Finset.univ.sup fun i => (s.inc i).map (U i) := by
  unfold box
  rw [Subsingleton.elim (Fintype.ofFinite ι) (inferInstance : Fintype ι)]

section

variable [Finite ι] (s t u : C.Stack ι)
  {U V : ι → C.Cut} {W : C.Cut} {x : C.El} {f g : ι → C.Arr} {a : C.Arr}
  {X : C.Ob}

@[simp] theorem mono_inc (i : ι) : (s.inc i).Mono :=
  mono_of_left_inv (g := s.pr i) (by rw [s.pr_inc, s.src_inc])

@[simp] theorem epi_pr (i : ι) : (s.pr i).Epi :=
  epi_of_right_inv (g := s.inc i) (by rw [s.pr_inc, s.tgt_pr])

theorem box_le_iff :
    s.box U ≤ W ↔ ∀ i, (s.inc i).map (U i) ≤ W := by
  let := Fintype.ofFinite ι
  simp only [box_eq, Finset.sup_le_iff, Finset.mem_univ, forall_true_left]

theorem map_inc_le_box (U : ι → C.Cut) (i : ι) :
    (s.inc i).map (U i) ≤ s.box U :=
  s.box_le_iff.mp le_rfl i

theorem box_le_full (U : ι → C.Cut) : s.box U ≤ s.total.full :=
  s.box_le_iff.mpr fun i => (s.tgt_inc i) ▸ map_le_full (s.inc i) (U i)

theorem box_mono (h : ∀ i, U i ≤ V i) : s.box U ≤ s.box V := by
  exact s.box_le_iff.mpr fun i => ((s.inc i).map_mono (h i)).trans (s.map_inc_le_box V i)

theorem map_box_le_iff (a : C.Arr) :
    a.map (s.box U) ≤ W ↔ ∀ i, (a ⊚ s.inc i).map (U i) ≤ W := by
  let := Fintype.ofFinite ι
  simp only [box_eq, map_finset_sup, Finset.sup_le_iff,
    Finset.mem_univ, forall_true_left, map_comp]

theorem map_pr_box' (U : ι → C.Cut) (i : ι) :
    (s.pr i).map (s.box U) = U i ⊓ (s.part i).full := by
  apply le_antisymm
  · refine (s.map_box_le_iff _).mpr fun j => ?_
    by_cases h : i = j
    · subst j; rw [pr_inc, map_id]
    · rw [pr_inc_ne _ h, map_zero_arr]; exact bot_le
  · rw [← map_id, ← s.pr_inc, map_comp]
    exact (s.pr i).map_mono (s.map_inc_le_box U i)

theorem map_pr_box (h : ∀ i, U i ≤ (s.part i).full) (i : ι) :
    (s.pr i).map (s.box U) = U i := by
  rw [map_pr_box', inf_eq_left.mpr (h i)]

theorem pr_mem_of_mem_box (hx : x ∈ s.box U) (i : ι) : s.pr i x ∈ U i := by
  have h := (s.pr i).mem_map_of_mem hx
  rw [map_pr_box'] at h
  exact h.1

theorem inc_mem_box {i : ι} (hx : x ∈ U i) : s.inc i x ∈ s.box U :=
  s.map_inc_le_box U i ((s.inc i).mem_map_of_mem hx)

theorem pack_mem_box {x : ι → C.El} (hx : ∀ i, x i ∈ U i) : s.pack x ∈ s.box U := by
  let := Fintype.ofFinite ι
  rw [pack_eq]
  exact (s.box U).sum_mem fun i _ => s.inc_mem_box (hx i)

theorem mem_box : x ∈ s.box U ↔ x ∈ s.total.full ∧ ∀ i, s.pr i x ∈ U i := by
  constructor
  · exact fun hx => ⟨s.box_le_full U hx, s.pr_mem_of_mem_box hx⟩
  · rintro ⟨hx,h⟩
    rw [← s.pack_pr_of_mem hx]
    exact s.pack_mem_box h

theorem mem_box' : x ∈ s.box U ↔ ∃ y, (∀ i, y i ∈ U i) ∧ s.pack y = x := by
  constructor
  · exact fun hx => ⟨_,s.pr_mem_of_mem_box hx,s.pack_pr_of_mem (s.box_le_full U hx)⟩
  · rintro ⟨y,h,rfl⟩
    exact s.pack_mem_box h

theorem pack_mem_box_iff {x : ι → C.El} (hx : ∀ i, x i ∈ (s.part i).full) :
    s.pack x ∈ s.box U ↔ ∀ i, x i ∈ U i := by
  rw [mem_box, and_iff_right (s.pack_mem x)]
  simp only [pr_pack_of_mem s hx]

theorem inc_mem_box_iff {i : ι} (hx : x ∈ (s.part i).full) :
    s.inc i x ∈ s.box U ↔ x ∈ U i := by
  refine ⟨fun h => ?_,s.inc_mem_box⟩
  rw [← id_apply hx, ← s.pr_inc_same]
  exact s.pr_mem_of_mem_box h i

theorem comap_inc_box' (U : ι → C.Cut) (i : ι) :
    (s.inc i).comap (s.box U) = U i ⊓ (s.part i).full :=
  Cut.ext fun x => by
    rw [mem_comap, src_inc, mem_inf, and_comm (a := x ∈ U i)]
    exact and_congr_right (fun hx => s.inc_mem_box_iff hx)

theorem comap_inc_box (h : ∀ i, U i ≤ (s.part i).full) (i : ι) :
    (s.inc i).comap (s.box U) = U i := by rw [comap_inc_box', inf_eq_left.mpr (h i)]

theorem box_le_iff_comap (h : ∀ i, U i ≤ (s.part i).full) :
    s.box U ≤ W ↔ ∀ i, U i ≤ (s.inc i).comap W := by
  rw [box_le_iff]
  exact forall_congr' fun i => map_le_iff_le_comap (by rw [src_inc]; exact h i)

theorem le_box_iff (h : W ≤ s.total.full) :
    W ≤ s.box U ↔ ∀ i, (s.pr i).map W ≤ U i := by
  simp only [map_le_iff]
  exact ⟨fun le i _ hx => s.pr_mem_of_mem_box (le hx) i,
    fun k x hx => s.mem_box.mpr ⟨h hx,fun i => k i x hx⟩⟩

theorem box_le_box_iff' : s.box U ≤ s.box V ↔ ∀ i, U i ⊓ (s.part i).full ≤ V i := by
  rw [le_box_iff s (s.box_le_full U)]
  simp only [map_pr_box']

theorem box_le_box_iff (h : ∀ i, U i ≤ (s.part i).full) :
    s.box U ≤ s.box V ↔ ∀ i, U i ≤ V i := by
  rw [le_box_iff s (s.box_le_full U)]
  simp only [map_pr_box s h]

theorem box_inj (hU : ∀ i, U i ≤ (s.part i).full) (hV : ∀ i, V i ≤ (s.part i).full) :
    s.box U = s.box V ↔ ∀ i, U i = V i := by
  rw [le_antisymm_iff, box_le_box_iff s hU, box_le_box_iff s hV, ← forall_and]
  exact forall_congr' fun _ => le_antisymm_iff.symm

@[simp] theorem box_bot : s.box (fun _ => ⊥) = ⊥ :=
  bot_unique (s.box_le_iff.mpr fun _ => (map_bot _).le)

@[simp] theorem box_full : s.box (fun i => (s.part i).full) = s.total.full :=
  le_antisymm (s.box_le_full _) fun x hx =>
    s.mem_box.mpr ⟨hx,fun i => s.pr_mem i x⟩

theorem box_inf (U V : ι → C.Cut) : s.box (fun i => U i ⊓ V i) = s.box U ⊓ s.box V :=
  Cut.ext fun x => by
    simp only [mem_box, mem_inf, forall_and]
    exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.1,h.2.2⟩,fun h => ⟨h.1.1,h.1.2,h.2.2⟩⟩

theorem box_sup (U V : ι → C.Cut) : s.box (fun i => U i ⊔ V i) = s.box U ⊔ s.box V :=
  eq_of_forall_ge_iff fun W => by simp only [box_le_iff, map_sup, sup_le_iff, forall_and]

theorem box_finset_sup (d : Finset κ) (U : κ → ι → C.Cut) :
    s.box (fun i => d.sup fun k => U k i) = d.sup fun k => s.box (U k) := by
  induction d using Finset.induction_on with
  | empty => simp
  | insert _ _ _ ih => rw [Finset.sup_insert, ← ih, ← box_sup]; simp only [Finset.sup_insert]

theorem box_inf_full (U : ι → C.Cut) : s.box (fun i => U i ⊓ (s.part i).full) = s.box U := by
  rw [box_inf, box_full, inf_eq_left.mpr (s.box_le_full U)]

theorem box_single [DecidableEq ι] (i : ι) (W : C.Cut) :
    s.box (fun j => if j = i then W else ⊥) = (s.inc i).map W := by
  apply le_antisymm
  · refine s.box_le_iff.mpr fun j => ?_
    split
    · subst j; exact le_rfl
    · rw [map_bot]; exact bot_le
  · simpa only [ite_true] using s.map_inc_le_box (fun j => if j = i then W else ⊥) i

theorem reindex_box [Finite κ] (e : κ ≃ ι) (U : ι → C.Cut) :
    (s.reindex e).box (fun i => U (e i)) = s.box U :=
  eq_of_forall_ge_iff fun W => by
    simp only [box_le_iff, reindex_inc]
    symm; exact e.surjective.forall

/-! Block diagonal maps respect boxes -/

theorem map_diag_box (hf : ∀ i, f i :ₒ s.part i ⟶ t.part i) (U : ι → C.Cut) :
    (s.diag t f).map (s.box U) = t.box fun i => (f i).map (U i) :=
  eq_of_forall_ge_iff fun W => by
    simp only [map_box_le_iff, diag_inc s t hf, map_comp, box_le_iff]

theorem comap_diag_box (hf : ∀ i, f i :ₒ s.part i ⟶ t.part i) (V : ι → C.Cut) :
    (s.diag t f).comap (t.box V) = s.box fun i => (f i).comap (V i) :=
  Cut.ext fun x => by
    simp only [mem_comap, mem_box, src_diag, pr_diag_apply s t hf]
    apply and_congr_right
    intro _
    rw [and_iff_right ((s.diag_on t f).apply_mem x)]
    exact forall_congr' fun i =>
      (and_iff_right (show s.pr i x ∈ (f i).src.full from (hf i).src ▸ s.pr_mem i x)).symm

theorem im_diag (hf : ∀ i, f i :ₒ s.part i ⟶ t.part i) :
    (s.diag t f).im = t.box fun i => (f i).im := by
  rw [im, src_diag, ← s.box_full, map_diag_box s t hf]
  exact congrArg t.box (funext fun i => map_full (hf i).src)

theorem ker_diag (hf : ∀ i, f i :ₒ s.part i ⟶ t.part i) :
    (s.diag t f).ker = s.box fun i => (f i).ker := by
  rw [ker, ← t.box_bot, comap_diag_box s t hf]; rfl

theorem mono_diag_iff (hf : ∀ i, f i :ₒ s.part i ⟶ t.part i) :
    (s.diag t f).Mono ↔ ∀ i, (f i).Mono := by
  rw [Mono, ker_diag s t hf, ← s.box_bot]
  exact s.box_inj (fun i => (hf i).src ▸ (f i).ker_le_full) (fun _ => bot_le)

theorem epi_diag_iff (hf : ∀ i, f i :ₒ s.part i ⟶ t.part i) :
    (s.diag t f).Epi ↔ ∀ i, (f i).Epi := by
  rw [Epi, im_diag s t hf, tgt_diag, ← t.box_full]
  refine (t.box_inj (fun i => (hf i).tgt ▸ (f i).im_le_full) (fun _ => le_rfl)).trans ?_
  exact forall_congr' fun i => by rw [Epi, (hf i).tgt]

theorem iso_diag_iff (hf : ∀ i, f i :ₒ s.part i ⟶ t.part i) :
    (s.diag t f).Iso ↔ ∀ i, (f i).Iso := by
  rw [Iso, mono_diag_iff s t hf, epi_diag_iff s t hf, ← forall_and]; rfl

theorem exact_diag_iff (hf : ∀ i, f i :ₒ s.part i ⟶ t.part i)
    (hg : ∀ i, g i :ₒ t.part i ⟶ u.part i) :
    Exact (s.diag t f) (t.diag u g) ↔ ∀ i, Exact (f i) (g i) := by
  have aux {a b : C.Arr} (h : a.tgt = b.src) : Exact a b ↔ a.im = b.ker :=
    ⟨Exact.eq,fun e => ⟨h,e⟩⟩
  rw [aux (by rfl), im_diag s t hf, ker_diag t u hg]
  refine (t.box_inj (fun i => (hf i).tgt ▸ (f i).im_le_full)
    (fun i => (hg i).src ▸ (g i).ker_le_full)).trans ?_
  exact forall_congr' fun i => (aux ((hf i).tgt.trans (hg i).src.symm)).symm

theorem shortExact_diag_iff (hf : ∀ i, f i :ₒ s.part i ⟶ t.part i)
    (hg : ∀ i, g i :ₒ t.part i ⟶ u.part i) :
    ShortExact (s.diag t f) (t.diag u g) ↔ ∀ i, ShortExact (f i) (g i) := by
  have aux {a b : C.Arr} : ShortExact a b ↔ Exact a b ∧ a.Mono ∧ b.Epi :=
    ⟨fun h => ⟨h.toExact,h.mono,h.epi⟩,fun h => ⟨h.1,h.2.1,h.2.2⟩⟩
  simp only [aux, forall_and, mono_diag_iff s t hf, epi_diag_iff t u hg,
    exact_diag_iff s t u hf hg]

theorem iso_compare (h : s.part = t.part) : (s.compare t).Iso := by
  rw [compare, iso_diag_iff]
  · exact fun _ => iso_id _
  · simp [h]

theorem map_compare_box (h : s.part = t.part) (U : ι → C.Cut) :
    (s.compare t).map (s.box U) = t.box U :=
  eq_of_forall_ge_iff fun W => by simp only [map_box_le_iff, compare_inc s t h, box_le_iff]

theorem comap_compare_box (h : s.part = t.part) (U : ι → C.Cut) :
    (s.compare t).comap (t.box U) = s.box U := by
  rw [← map_compare_box s t h]
  exact (s.iso_compare t h).mono.comap_map (s.box_le_full U)

/-! Other block maps -/

theorem map_desc_box_le_iff (hf : ∀ i, f i :ₒ s.part i ⟶ X) :
    (s.desc X f).map (s.box U) ≤ W ↔ ∀ i, (f i).map (U i) ≤ W := by
  simp only [map_box_le_iff, desc_inc s hf]

theorem map_lift_le_box_iff (hf : ∀ i, f i :ₒ X ⟶ s.part i) :
    (s.lift X f).map W ≤ s.box U ↔ ∀ i, (f i).map W ≤ U i := by
  rw [le_box_iff s (map_le_full _ _)]
  simp only [← map_comp, pr_lift s hf]

theorem map_box_le_box_iff [Finite κ] (v : C.Stack κ) {V : κ → C.Cut} (ha : a.tgt = v.total) :
    a.map (s.box U) ≤ v.box V ↔ ∀ j i, (v.pr j ⊚ a ⊚ s.inc i).map (U i) ≤ V j := by
  rw [le_box_iff v (ha ▸ map_le_full _ _)]
  simp only [← map_comp, map_box_le_iff, comp_assoc]

end

theorem map_box [Fintype ι] (s : C.Stack ι) (a : C.Arr) (U : ι → C.Cut) :
    a.map (s.box U) = Finset.univ.sup fun i => (a ⊚ s.inc i).map (U i) := by
  simp only [box_eq, map_finset_sup, map_comp]

theorem map_desc_box [Fintype ι] (s : C.Stack ι) {X : C.Ob} {f : ι → C.Arr}
    (hf : ∀ i, f i :ₒ s.part i ⟶ X) (U : ι → C.Cut) :
    (s.desc X f).map (s.box U) = Finset.univ.sup fun i => (f i).map (U i) := by
  simp only [map_box, desc_inc s hf]

theorem im_desc [Fintype ι] (s : C.Stack ι) {X : C.Ob} {f : ι → C.Arr}
    (hf : ∀ i, f i :ₒ s.part i ⟶ X) :
    (s.desc X f).im = Finset.univ.sup fun i => (f i).im := by
  rw [im, src_desc, ← s.box_full, map_desc_box s hf]
  exact congrArg (Finset.sup Finset.univ) (funext fun i => map_full (hf i).src)

end Stack
end OAI.NumberTheory.BSD.RADCOM.Sheet
