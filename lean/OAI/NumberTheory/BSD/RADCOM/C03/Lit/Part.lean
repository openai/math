module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Zonal
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Killed
import OAI.NumberTheory.BSD.RADCOM.Tactic.Chase

/-!
# Zonal projection and parts of cuts

On local objects `A`, `W.part S A` decomposes cuts distributively.
Use at `W : Coh` with `[W.Zonal]`. No density required.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh

open Sheet Ob Arr Cut

variable (W : Coh) [W.Zonal] {r : RP} (S T : Zone r)
  {A B : W.C.Ob} {U V : W.C.Cut} {f : W.C.Arr}

attribute [wt] project_src project_tgt
attribute [local chase_on project] project_on

lemma project_add_compl (a : (W.place r).Local A) :
    W.project S A + W.project Sᶜ A = A.id := by
  rw [← W.project_sup a disjoint_compl_right, sup_compl_eq_top, W.project_top a]

lemma project_annihilate {S T : Zone r} (a : (W.place r).Local A) (d : Disjoint S T) :
    W.project S A ⊚ W.project T A = A.zero A := by
  rw [← W.project_inf a, d.eq_bot, W.project_bot a]

lemma ker_project (a : (W.place r).Local A) :
    (W.project S A).ker = (W.project Sᶜ A).im := by
  chase [W.project_add_compl S a, W.project_annihilate a (disjoint_compl_right (a := S))]

/-! ## Basic properties in cut argument -/

@[wt] lemma part_le_full (A : W.C.Ob) (U) : W.part S A U ≤ A.full := by unfold part; wt

lemma part_full (A : W.C.Ob) :
    W.part S A A.full = (W.project S A).im := by rw [Arr.im, project_src, part]

lemma part_mono (A : W.C.Ob) (h : U ≤ V) : W.part S A U ≤ W.part S A V :=
  map_mono _ h

@[simp] lemma part_bot (A : W.C.Ob) : W.part S A ⊥ = ⊥ := by simp [part]

lemma part_le (a : (W.place r).Local A) (U) : W.part S A U ≤ U := by
  unfold part
  chase [W.project_natural S (a.sub U) a (show A.incl U :ₒ _ ⟶ _ from by wt)]

lemma part_eq_inf (a : (W.place r).Local A) (U) :
    W.part S A U = U ⊓ (W.project S A).im := by
  have := W.part_le S a U
  unfold part at *
  chase [W.project_idem a S]

lemma part_inf (a : (W.place r).Local A) (U V) :
    W.part S A (U ⊓ V) = W.part S A U ⊓ W.part S A V := by
  simp only [W.part_eq_inf S a]
  ac_rfl

lemma part_sup (A : W.C.Ob) (U V) :
    W.part S A (U ⊔ V) = W.part S A U ⊔ W.part S A V :=
  map_sup ..

lemma part_finset_sup {ι : Type*} (A : W.C.Ob) (s : Finset ι) (U : ι → W.C.Cut) :
    W.part S A (s.sup U) = s.sup (fun i => W.part S A (U i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ _ ih => simp [W.part_sup, ih]

lemma inf_part (a : (W.place r).Local A) (U V) :
    U ⊓ W.part S A V = W.part S A (U ⊓ V) := by
  simp only [W.part_eq_inf S a, inf_assoc]

lemma part_inf_left (a : (W.place r).Local A) (U V) :
    W.part S A U ⊓ V = W.part S A (U ⊓ V) := by
  rw [inf_comm, W.inf_part S a, inf_comm]

lemma part_eq_self (a : (W.place r).Local A) :
    W.part S A U = U ↔ U ≤ (W.project S A).im := by
  rw [W.part_eq_inf S a, inf_eq_left]

lemma part_eq_bot (a : (W.place r).Local A) (u : U ≤ A.full) :
    W.part S A U = ⊥ ↔ U ≤ (W.project Sᶜ A).im := by
  unfold part
  rw [← W.ker_project S a]
  constructor <;> intro <;> chase

lemma part_le_iff (a : (W.place r).Local A) :
    W.part S A U ≤ V ↔ W.part S A U ≤ W.part S A V := by
  simp only [W.part_eq_inf S a, le_inf_iff, and_iff_left inf_le_right]

/-! ## Zone argument -/

lemma part_part (a : (W.place r).Local A) (U) :
    W.part S A (W.part T A U) = W.part (S ⊓ T) A U := by
  unfold part
  rw [W.project_inf a, map_comp]

lemma part_idem (a : (W.place r).Local A) (U) :
    W.part S A (W.part S A U) = W.part S A U := by
  rw [W.part_part S S a, inf_idem]

lemma part_zone_inf (a : (W.place r).Local A) (U) :
    W.part (S ⊓ T) A U = W.part S A U ⊓ W.part T A U := by
  rw [← W.part_part S T a, W.part_inf_left S a,
    inf_of_le_right (W.part_le T a U)]

lemma part_zone_mono {S T : Zone r} (a : (W.place r).Local A) (h : S ≤ T) (U) :
    W.part S A U ≤ W.part T A U :=
  inf_eq_left.mp (by rw [← W.part_zone_inf S T a, inf_of_le_left h])

lemma part_zone_bot (a : (W.place r).Local A) (U) : W.part (⊥ : Zone r) A U = ⊥ := by
  simp [part, W.project_bot a]

lemma part_zone_top_eq (a : (W.place r).Local A) (U) :
    W.part (⊤ : Zone r) A U = U ⊓ A.full := by
  rw [part, W.project_top a, map_id]

lemma part_zone_top (a : (W.place r).Local A) (u : U ≤ A.full) :
    W.part (⊤ : Zone r) A U = U := by
  rw [W.part_zone_top_eq a, inf_of_le_left u]

lemma part_inter (a : (W.place r).Local A) (U V) :
    W.part S A U ⊓ W.part T A V = W.part (S ⊓ T) A (U ⊓ V) := by
  rw [W.part_inf_left S a, W.inf_part T a, W.part_part S T a]

lemma part_disjoint {S T : Zone r} (a : (W.place r).Local A) (d : Disjoint S T) (U V) :
    Disjoint (W.part S A U) (W.part T A V) :=
  disjoint_iff.mpr (by rw [W.part_inter S T a, d.eq_bot, W.part_zone_bot a])

lemma part_zone_sup (a : (W.place r).Local A) (U) :
    W.part (S ⊔ T) A U = W.part S A U ⊔ W.part T A U := by
  refine le_antisymm ?_ (sup_le (W.part_zone_mono a le_sup_left _)
    (W.part_zone_mono a le_sup_right _))
  refine le_trans ?_ (sup_le_sup_left (W.part_zone_mono a (sdiff_le (a := T) (b := S)) U) _)
  have d : Disjoint S (T \ S) := disjoint_sdiff_self_right
  rw [← sup_sdiff_self S T]
  unfold part
  rw [W.project_sup a d]
  chase

lemma part_zone_finset_sup {ι : Type*} (a : (W.place r).Local A)
    (s : Finset ι) (f : ι → Zone r) (U) :
    W.part (s.sup f) A U = s.sup (fun i => W.part (f i) A U) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [W.part_zone_bot a]
  | insert _ _ _ ih => simp [W.part_zone_sup _ _ a, ih]

lemma part_compl (a : (W.place r).Local A) (u : U ≤ A.full) :
    W.part S A U ⊔ W.part Sᶜ A U = U := by
  rw [← W.part_zone_sup S _ a, sup_compl_eq_top, W.part_zone_top a u]

lemma sup_part_sector (F : NF) (a : (W.place r).Local A) (u : U ≤ A.full) :
    Finset.univ.sup (fun s : Sector F r => W.part s.zone A U) = U := by
  rw [← W.part_zone_finset_sup a, AV.sup_zone, W.part_zone_top a u]

lemma le_iff_part_sector (F : NF) (a : (W.place r).Local A) (u : U ≤ A.full) :
    U ≤ V ↔ ∀ s : Sector F r, W.part s.zone A U ≤ W.part s.zone A V := by
  refine ⟨fun h s => W.part_mono _ _ h, fun h => ?_⟩
  rw [← W.sup_part_sector F a u]
  exact Finset.sup_le fun s _ => (h s).trans (W.part_le _ a V)

lemma eq_iff_part_sector (F : NF) (a : (W.place r).Local A)
    (u : U ≤ A.full) (v : V ≤ A.full) :
    U = V ↔ ∀ s : Sector F r, W.part s.zone A U = W.part s.zone A V := by
  refine ⟨by rintro rfl _; rfl, fun h => ?_⟩
  rw [← W.sup_part_sector F a u, ← W.sup_part_sector F a v]
  exact Finset.sup_congr rfl fun s _ => h s

/-! ## Functoriality -/

lemma part_map (a : (W.place r).Local A) (b : (W.place r).Local B)
    (hf : f :ₒ A ⟶ B) (U) :
    W.part S B (f.map U) = f.map (W.part S A U) := by
  unfold part
  rw [← map_comp, W.project_natural S a b hf, map_comp]

lemma part_comap (a : (W.place r).Local A) (b : (W.place r).Local B)
    (hf : f :ₒ A ⟶ B) (V) :
    W.part S A (f.comap V) = f.comap (W.part S B V) ⊓ (W.project S A).im := by
  rw [W.part_eq_inf S a, W.part_eq_inf S b]
  chase [W.project_natural S a b hf]

lemma comap_part (a : (W.place r).Local A) (b : (W.place r).Local B)
    (hf : f :ₒ A ⟶ B) (V) :
    f.comap (W.part S B V) = W.part S A (f.comap V) ⊔ f.ker := by
  have := W.part_le S b V
  unfold part at *
  chase [W.project_natural S a b hf, W.project_idem b S]

lemma project_plus (a : (W.place r).Local A) (b : (W.place r).Local B) :
    W.project S (A ⊞ B) = W.project S A ⊞ W.project S B := by
  chase [W.project_natural S (a.plus b) a (show A.fst B :ₒ _ ⟶ _ from by wt),
         W.project_natural S (a.plus b) b (show A.snd B :ₒ _ ⟶ _ from by wt)]

lemma part_box (a : (W.place r).Local A) (b : (W.place r).Local B) (U V) :
    W.part S (A ⊞ B) (A.box B U V) = A.box B (W.part S A U) (W.part S B V) := by
  unfold part
  rw [W.project_plus S a b, (W.project_on ..).map_plus_box (W.project_on ..)]

lemma part_mul_left (a : (W.place r).Local A) (u : U ≤ A.full) (v : V ≤ B.full) :
    W.part S (A * B) (U * V) = W.part S A U * V := by
  unfold part
  rwₒ [W.project_left S a, map_mul_id]

lemma part_mul_right (b : (W.place r).Local B) (u : U ≤ A.full) (v : V ≤ B.full) :
    W.part S (A * B) (U * V) = U * W.part S B V := by
  unfold part
  rwₒ [W.project_right S b, map_id_mul]

lemma project_mul_project (a : (W.place r).Local A) (b : (W.place r).Local B) :
    W.project S A * W.project T B = W.project (S ⊓ T) (A * B) := by
  rwₒ [W.project_inf (a.mul_right B), W.project_left S a, W.project_right T b,
       ← comp_mul_comp, comp_id, id_comp]

lemma part_mul_part (a : (W.place r).Local A) (b : (W.place r).Local B)
    (u : U ≤ A.full) (v : V ≤ B.full) :
    W.part S A U * W.part T B V = W.part (S ⊓ T) (A * B) (U * V) := by
  unfold part
  rwₒ [← W.project_mul_project S T a b, map_mul_cut]

/-! ## Two more sector lemmas -/

lemma part_glue_sector {F : NF} (a : (W.place r).Local A)
    (U : Sector F r → W.C.Cut) (s : Sector F r) :
    W.part s.zone A (Finset.univ.sup (fun t => W.part t.zone A (U t))) =
    W.part s.zone A (U s) := by
  rw [W.part_finset_sup]
  apply le_antisymm
  · refine Finset.sup_le fun t _ => ?_
    by_cases h : s = t
    · rw [h, W.part_idem _ a]
    rw [W.part_part _ _ a, (AV.zone_disjoint h).eq_bot, W.part_zone_bot a]
    exact bot_le
  · nth_rw 1 [← W.part_idem s.zone a]
    exact Finset.le_sup (f := fun t : Sector F r => W.part s.zone A (W.part t.zone A (U t))) (Finset.mem_univ s)

lemma arr_ext_sector {g : W.C.Arr} (F : NF) (a : (W.place r).Local A)
    (hf : f :ₒ A ⟶ B) (hg : g :ₒ A ⟶ B)
    (h : ∀ s : Sector F r, f ⊚ W.project s.zone A = g ⊚ W.project s.zone A) :
    f = g := by
  have : A.full ≤ (f - g).ker := by
    rw [← W.sup_part_sector F a le_rfl]
    refine Finset.sup_le fun s _ => ?_
    unfold part
    chase [h s]
  chase

end OAI.NumberTheory.BSD.RADCOM.Coh
