module

public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Code.Tests
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Length

/-!
# Evaluation images and costs

Imposing tests costs at most the sum of individual costs. Conversely,
if separate witnesses are given at each test satisfying all the other
tests, total cost is at least the sum of individual witness costs.

Length continuity for finite and increasing site sets.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.SectCode
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {C : Sheet} {T : Type} {V : C.Ob} (s : SectCode V T)
  {ι : Type*}

def valAt (Y : C.Cut) (t : T) : C.Cut := (s.ev t).map Y

theorem valAt_def (Y : C.Cut) (t : T) : s.valAt Y t = (s.ev t).map Y := rfl

theorem valAt_le_full (Y) (t) : s.valAt Y t ≤ V.full := by
  unfold valAt
  wt

theorem valAt_mono : Monotone s.valAt :=
  fun _ _ h _ ↦ Arr.map_mono _ h

@[simp] theorem valAt_bot (t) : s.valAt ⊥ t = ⊥ := by simp [valAt]

variable [C.Length] [C.Complete] {Y : C.Cut}

section tests

variable [Fintype ι] (e : ι → T) (U : ι → C.Cut)

theorem cost_le (hy : Y ≤ s.obj.full) :
    gap Y (s.tests e U) ≤ ∑ i, gap (s.valAt Y (e i)) (U i) := by
  rw [tests_eq, ← Arr.gap_map _ (by simpa using hy)]
  simpa only [← Arr.map_comp, pr_evs, valAt] using
    (V.colsStack ι).gap_box_right_le ((s.evs e).map_le_full Y) U

theorem tests_gap_le (W : ι → C.Cut) :
    gap (s.tests e U) (s.tests e W) ≤ ∑ i, gap (U i) (W i) :=
  (s.cost_le _ _ (s.tests_le_full ..)).trans
    (Finset.sum_le_sum fun i _ ↦ gap_mono (s.map_tests _ _ i) le_rfl)

theorem cost_full (he : (s.evs e).Epi) :
    gap s.obj.full (s.tests e U) = ∑ i, gap V.full (U i) := by
  rw [tests_eq, ← Arr.gap_map _ (by wt), Arr.map_full (s.src_evs e), he, tgt_evs]
  change gap (V.colsStack ι).total.full _ = _
  rw [← (V.colsStack ι).box_full]
  exact (V.colsStack ι).gap_box (fun _ ↦ le_rfl) U

theorem cost_ge (hy : Y ≤ s.obj.full)
    (X : ι → C.Cut) (hX : ∀ i, X i ≤ Y)
    (hoff : ∀ i j, i ≠ j → s.valAt (X i) (e j) ≤ U j) :
    (∑ i, gap (s.valAt (X i) (e i)) (U i)) ≤ gap Y (s.tests e U) := by
  classical
  rw [tests_eq, ← Arr.gap_map _ (by wt),
    ← (V.colsStack ι).gap_box (fun i ↦ s.valAt_le_full (X i) (e i)) U,
    ← gap_sup ((s.evs e).map Y)]
  refine gap_mono ((V.colsStack ι).box_le_iff.mpr fun i ↦ ?_) le_rfl
  apply Arr.map_le_iff.mpr
  rintro x hx
  have hx' := s.valAt_le_full _ _ hx
  obtain ⟨y, hy', rfl⟩ := Arr.mem_map.mp hx
  refine Cut.mem_sup.mpr ⟨s.evs e y, Arr.mem_map.mpr ⟨y, hX _ hy', rfl⟩, _, ?_, add_sub_cancel ..⟩
  rw [Stack.mem_box]
  refine ⟨?_, fun j ↦ ?_⟩
  · exact Cut.sub_mem _ (by wt) ((s.evs e).apply_mem _)
  rw [map_sub, Stack.pr_inc_apply, pr_evs_apply]
  split
  · next het =>
      subst j
      rw [Ob.id_apply (show _ ∈ ((V.colsStack ι).part i).full from hx'), sub_self]
      exact (U i).zero_mem
  · next ne =>
      exact Cut.sub_mem _ (U j).zero_mem (hoff i j (Ne.symm ne) (Arr.mem_map.mpr ⟨y, hy', rfl⟩))

end tests

section via

variable (S : Finset T)

theorem via_cost_le (hy : Y ≤ s.obj.full) (U : C.Cut) :
    gap Y (s.via S U) ≤ ∑ t ∈ S, gap (s.valAt Y t) U := by
  rw [← Finset.sum_attach]
  exact s.cost_le (fun t : S ↦ t.val) (fun _ ↦ U) hy

theorem via_cost_ge (hy : Y ≤ s.obj.full) (U : C.Cut)
    (b : T → ℝ)
    (h : ∀ t ∈ S, ∃ X, X ≤ Y ∧ b t ≤ gap (s.valAt X t) U ∧
      ∀ u ∈ S, t ≠ u → s.valAt X u ≤ U) :
    ∑ t ∈ S, b t ≤ gap Y (s.via S U) := by
  choose X hl hb hoff using (fun t : S ↦ h t t.property)
  rw [← Finset.sum_attach]
  refine le_trans (Finset.sum_le_sum fun t _ ↦ hb t) ?_
  exact s.cost_ge _ (fun _ ↦ U) hy X hl (fun i j ne ↦ hoff i j j.property
    (fun eq ↦ ne (Subtype.ext eq)))

theorem via_gap_le (U W : C.Cut) :
    gap (s.via S U) (s.via S W) ≤ S.card * gap U W := by
  simpa using! s.tests_gap_le (fun t : S ↦ t.val) (fun _ ↦ U) (fun _ ↦ W)

theorem via_lipschitz : LipschitzWith (S.card : NNReal) (s.via S) := by
  apply LipschitzWith.of_dist_le_mul
  intro U W
  rw [Cut.dist_eq, Cut.dist_eq, d1, d1, mul_add, NNReal.coe_natCast]
  exact add_le_add (s.via_gap_le ..) (s.via_gap_le ..)

theorem via_cost_bot_le (hy : Y ≤ s.obj.full) :
    gap Y (s.via S ⊥) ≤ ∑ t ∈ S, len (s.valAt Y t) := by
  simpa [gap] using s.via_cost_le S hy ⊥

end via

theorem Detects.len_le {s : SectCode V T} {S : Finset T} (hd : s.Detects S)
    (hy : Y ≤ s.obj.full) :
    len Y ≤ ∑ t ∈ S, len (s.valAt Y t) := by
  simpa [gap, hd.via_bot] using s.via_cost_bot_le S hy

open Filter Topology

theorem tendsto_via (Y) :
    Tendsto (fun S : Finset T ↦ s.via S Y) atTop (𝓝 (s.through Y)) := by
  have eq : s.through Y = ⨅ S : Finset T, s.via S Y := by
    refine le_antisymm (le_ciInf fun _ ↦ s.through_le_via ..) ?_
    let A := ⨅ S : Finset T, s.via S Y
    have h (S : Finset T) : A ≤ s.via S Y := ciInf_le (OrderBot.bddBelow _) _
    exact (s.le_through_iff _).mpr
      ⟨(h ∅).trans (s.via_le_full ..),
       fun t ↦ ((s.le_via_iff ..).mp (h {t})).2 t (by simp)⟩
  rw [eq]
  exact tendsto_atTop_ciInf (fun _ _ h ↦ s.via_anti Y h) (OrderBot.bddBelow _)

section pass

variable (S : Set T) (A B : C.Cut)

/-- Through B, passing additionally through A on S. -/
def pass : C.Cut := s.through B ⊓ s.via S A

/-- Quotient rank over sections through A. -/
def loss : ℝ := gap (s.pass S A B) (s.through A)

omit [C.Length] [C.Complete] in
theorem pass_le_through : s.pass S A B ≤ s.through B := inf_le_left
omit [C.Length] [C.Complete] in
theorem pass_le_via : s.pass S A B ≤ s.via S A := inf_le_right

@[wt] theorem pass_le_full : s.pass S A B ≤ s.obj.full :=
  (s.pass_le_via ..).trans (s.via_le_full ..)

theorem pass_le (t) : s.valAt (s.pass S A B) t ≤ B :=
  (s.valAt_mono (s.pass_le_through ..) t).trans (s.map_through B t)

theorem pass_at {t} (ht : t ∈ S) : s.valAt (s.pass S A B) t ≤ A :=
  (s.valAt_mono (s.pass_le_via ..) t).trans (s.map_via S A ht)

theorem le_pass_iff :
    Y ≤ s.pass S A B ↔ Y ≤ s.obj.full ∧ (∀ t, s.valAt Y t ≤ B) ∧ ∀ t ∈ S, s.valAt Y t ≤ A := by
  rw [pass, le_inf_iff, le_through_iff, le_via_iff]
  simp only [valAt_def]
  tauto

@[simp] theorem pass_full : s.pass S A V.full = s.via S A := by
  rw [pass, through_full, inf_eq_right.mpr (s.via_le_full ..)]

omit [C.Complete] in
theorem loss_nonneg : 0 ≤ s.loss S A B := gap_nonneg ..

variable {A B}
theorem through_le_pass (h : A ≤ B) : s.through A ≤ s.pass S A B :=
  le_inf (s.through_mono h) (s.through_le_via ..)

theorem loss_eq (h : A ≤ B) : s.loss S A B = len (s.pass S A B) - len (s.through A) := by
  rw [loss, gap, inf_eq_right.mpr (s.through_le_pass S h)]

omit [C.Complete] in
theorem le_loss (h : Y ≤ s.pass S A B) : gap Y (s.through A) ≤ s.loss S A B :=
  gap_mono h le_rfl

omit [C.Complete] in
theorem cost_through_le_via_add_loss (hB : Y ≤ s.through B) :
    gap Y (s.through A) ≤ gap Y (s.via S A) + s.loss S A B := by
  have ht := gap_triangle Y (Y ⊓ s.via S A) (s.through A)
  rw [show gap Y (Y ⊓ s.via S A) = gap Y (s.via S A) by
    rw [gap, ← inf_assoc, inf_idem]; rfl] at ht
  exact ht.trans (add_le_add le_rfl (s.le_loss S (inf_le_inf hB le_rfl)))

theorem tendsto_loss (A B : C.Cut) :
    Tendsto (fun S : Finset T ↦ s.loss S A B) atTop (𝓝 0) := by
  have eq : gap (s.through B ⊓ s.through A) (s.through A) = 0 :=
    gap_eq_zero.mpr inf_le_right
  rw [← eq]
  exact (tendsto_const_nhds.inf_nhds (s.tendsto_via A)).gap tendsto_const_nhds

end pass

end OAI.NumberTheory.BSD.RADCOM.C11.SectCode
