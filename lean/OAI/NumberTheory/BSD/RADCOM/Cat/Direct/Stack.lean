module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Direct.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Transport

/-!
# Recognizing stacks by direct decompositions

Works in any Sheet, no length needed.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet

open Finset (univ)
open Ob Arr

variable {C : Sheet} {X Y : C.Ob} {f : C.Arr} {ι : Type*}

lemma _root_.Finset.SupIndep.map_mono {s : Finset ι} {U : ι → C.Cut}
    (h : s.SupIndep U) (hf : f.Mono) :
    s.SupIndep (fun i => f.map (U i)) :=
  h.map_below f.map le_rfl f.map_bot
    (fun _ _ _ _ => f.map_sup ..) (fun _ _ _ _ => hf.map_inf ..)

lemma Direct.map [Fintype ι] {U : ι → C.Cut} (h : Direct X U)
    (hf : f :ₒ X ⟶ Y) (hi : f.Iso) :
    Direct Y (fun i => f.map (U i)) :=
  h.transport f.map f.map_bot
    ((map_full hf.src).trans (hi.epi.trans (congrArg Ob.full hf.tgt)))
    (fun _ _ _ _ => f.map_sup ..) (fun _ _ _ _ => hi.mono.map_inf ..)

lemma _root_.Finset.SupIndep.zero_of_sum {s : Finset ι} {U : ι → C.Cut} (h : s.SupIndep U)
    {x : ι → C.El} (hx : ∀ i ∈ s, x i ∈ U i)
    (hz : ∑ i ∈ s, x i = 0) (i : ι) (hi : i ∈ s) : x i = 0 := by
  classical
  have e : -(∑ j ∈ s.erase i, x j) = x i := by
    apply neg_eq_of_add_eq_zero_left
    rwa [← Finset.sum_insert (Finset.notMem_erase _ _), Finset.insert_erase hi]
  apply Cut.mem_bot.mp
  rw [← (h (Finset.erase_subset i s) hi (Finset.notMem_erase _ _)).eq_bot,
    Cut.mem_inf]
  refine ⟨hx i hi, ?_⟩
  rw [← e]
  exact Cut.neg_mem _ (Cut.sum_mem _ fun j hj =>
    (Finset.le_sup (f:=U) hj) (hx j (Finset.mem_of_mem_erase hj)))

namespace Stack
variable [Fintype ι] (s : C.Stack ι)

/-- A stack is a direct decomposition into cuts. -/
lemma direct : Direct s.total (fun i => (s.inc i).im) where
  indep := by
    intro t _ i _ hi
    rw [disjoint_iff]
    apply bot_unique
    intro x hx
    obtain ⟨hx,hx'⟩ := Cut.mem_inf.mp hx
    have hk : (t.sup fun j => (s.inc j).im) ≤ (s.pr i).ker := by
      apply Finset.sup_le
      intro j hj y hy
      obtain ⟨z,_,rfl⟩ := mem_im.mp hy
      rw [mem_ker, s.src_pr]
      exact ⟨s.inc_mem j _, s.pr_inc_apply_ne (fun h : i = j => hi (h ▸ hj)) _⟩
    have hx0 := (mem_ker.mp (hk hx')).2
    obtain ⟨y,hy,rfl⟩ := mem_im.mp hx
    rw [s.src_inc] at hy
    rw [s.pr_inc_same, Ob.id_apply hy] at hx0
    rw [Cut.mem_bot, hx0, map_zero]
  sup_eq := by
    simpa using (s.im_desc s.inc_on).symm

lemma mono_desc_iff {g : ι → C.Arr} (hg : ∀ i, g i :ₒ s.part i ⟶ X) :
    (s.desc X g).Mono ↔
      (∀ i, (g i).Mono) ∧ univ.SupIndep (fun i => (g i).im) := by
  constructor
  · intro hm
    constructor
    · intro i
      rw [← s.desc_inc hg]
      exact hm.comp (s.mono_inc i) (by simp)
    · have e := s.direct.indep.map_mono hm
      simp_rw [← im_comp, s.desc_inc hg] at e
      exact e
  · rintro ⟨hm,h⟩
    apply mono_iff.mpr
    intro x hx he
    rw [s.desc_apply hg] at he
    have hz := h.zero_of_sum (hz := he) (fun i _ => apply_mem_im ..)
    apply s.el_ext hx (Cut.zero_mem _)
    intro i
    rw [map_zero]
    refine mono_iff.mp (hm i) ?_ (hz i (Finset.mem_univ _))
    rw [(hg i).src]
    exact s.pr_mem i x

lemma epi_desc_iff {g : ι → C.Arr} (hg : ∀ i, g i :ₒ s.part i ⟶ X) :
    (s.desc X g).Epi ↔ (univ.sup fun i => (g i).im) = X.full := by
  rw [Epi, s.im_desc hg]
  rfl

lemma iso_desc_iff {g : ι → C.Arr} (hg : ∀ i, g i :ₒ s.part i ⟶ X) :
    (s.desc X g).Iso ↔ (∀ i, (g i).Mono) ∧ Direct X (fun i => (g i).im) := by
  rw [Iso, s.mono_desc_iff hg, s.epi_desc_iff hg]
  constructor
  · rintro ⟨⟨hm,hi⟩,hs⟩
    exact ⟨hm,hi,hs⟩
  · rintro ⟨hm,hi,hs⟩
    exact ⟨⟨hm,hi⟩,hs⟩

end Stack

namespace Direct
variable [Fintype ι] [C.Reg] {U : ι → C.Cut}

/-- Choose the stack given by the decomposition. -/
def stack (h : Direct X U) : C.Stack ι :=
  Stack.ofInc (fun i => X.sub (U i)) X (fun i => X.incl (U i))
    (by
      apply (Stack.iso_desc_iff _ (by intro; wt)).mpr
      refine ⟨fun i => by wt, ?_⟩
      simpa only [Ob.im_incl (h.le _)] using h)

@[simp, wt] lemma stack_total (h : Direct X U) : h.stack.total = X := rfl

@[simp, wt] lemma stack_part (h : Direct X U) (i : ι) :
    h.stack.part i = X.sub (U i) := rfl

lemma stack_inc (h : Direct X U) (i : ι) :
    h.stack.inc i = X.incl (U i) := by
  unfold stack
  rw [Stack.ofInc_inc]
  intro; wt

@[simp] lemma stack_inc_im (h : Direct X U) (i : ι) :
    (h.stack.inc i).im = U i := by
  rw [stack_inc, Ob.im_incl (h.le i)]

end Direct

end OAI.NumberTheory.BSD.RADCOM.Sheet
