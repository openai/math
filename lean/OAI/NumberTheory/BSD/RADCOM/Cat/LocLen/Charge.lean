module

public import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Defs
import OAI.NumberTheory.BSD.RADCOM.Cat.Image

/-!
# Strict local part of a charge

A signed additive charge gives a local length on the cuts where it is
strictly positive (i.e., strictly increasing on all subcuts).
This predicate holds on the middle of a short exact sequence iff it
holds on both ends. In particular it is closed under finite sums.
-/

@[expose] public section
noncomputable section
open Set Filter

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Charge

variable {C : Sheet} {q : C.Charge} {U V : C.Cut}

@[simp] theorem strict_bot (q : C.Charge) : q.Strict ⊥ :=
  fun _ _ _ hy h => (not_lt_bot (h.trans_le hy)).elim

namespace Strict

theorem of_le (h : q.Strict V) (le : U ≤ V) : q.Strict U :=
  StrictMonoOn.mono h (Iic_subset_Iic.mpr le)


theorem mono_lt (h : q.Strict U) {x y : C.Cut} (hy : y ≤ U) (hxy : x < y) :
    q x < q y :=
  h (hxy.le.trans hy) hy hxy

theorem mono_le (h : q.Strict U) {x y : C.Cut} (hy : y ≤ U) (hxy : x ≤ y) :
    q x ≤ q y :=
  StrictMonoOn.monotoneOn h (hxy.trans hy) hy hxy

theorem of_strictMonoOn (h : q.Strict U) (le : U ≤ V)
    (h' : StrictMonoOn q (Icc U V)) : q.Strict V := by
  intro x hx y hy hxy
  rw [← add_lt_add_iff_right (q U), ← q.val x, ← q.val y]
  have hxs : x ⊔ U ∈ Icc U V := ⟨le_sup_right, sup_le hx le⟩
  have hys : y ⊔ U ∈ Icc U V := ⟨le_sup_right, sup_le hy le⟩
  rcases (show x ⊓ U ≤ y ⊓ U from inf_le_inf_right _ hxy.le).eq_or_lt with eq|lt
  · rw [eq]
    exact add_lt_add_right (h' hxs hys (sup_lt_sup_of_lt_of_inf_le_inf hxy eq.ge)) _
  · exact add_lt_add_of_lt_of_le (h.mono_lt inf_le_right lt)
      (h'.monotoneOn hxs hys (sup_le_sup_right hxy.le U))

theorem sup (hu : q.Strict U) (hv : q.Strict V) : q.Strict (U ⊔ V) := by
  apply hv.of_strictMonoOn le_sup_right
  intro x hx y hy hxy
  rw [← add_lt_add_iff_left (q U), ← q.val U x, ← q.val U y,
      show U ⊔ x = U ⊔ V from le_antisymm (sup_le le_sup_left hx.2) (sup_le_sup le_rfl hx.1),
      show U ⊔ y = U ⊔ V from le_antisymm (sup_le le_sup_left hy.2) (sup_le_sup le_rfl hy.1)]
  exact add_lt_add_left (hu.mono_lt inf_le_left (inf_strictMonoOn_Icc_sup hx hy hxy)) _

theorem map (hU : q.Strict U) (f : C.Arr) : q.Strict (f.map U) := by
  intro x hx y hy hxy
  rw [← add_lt_add_iff_right (q (U ⊓ f.ker))]
  have heq (z) (hz : z ≤ f.map U) : q z + q (U ⊓ f.ker) = q (U ⊓ f.comap z) := by
    have h := q.map f (inf_le_right.trans (f.comap_le_full z) (a := U ⊓ f.comap z))
    rwa [f.map_inf_comap, inf_eq_right.mpr hz, inf_assoc, inf_eq_right.mpr (f.ker_le_comap _)] at h
  rw [heq x hx, heq y hy]
  apply hU.mono_lt inf_le_left
  refine lt_of_le_of_ne (inf_le_inf le_rfl (f.comap_mono hxy.le)) (fun e => hxy.ne ?_)
  have e' := congrArg f.map e
  rwa [f.map_inf_comap, f.map_inf_comap, inf_eq_right.mpr hx, inf_eq_right.mpr hy] at e'

theorem comap_of_ker (hU : q.Strict U) {f : C.Arr} (hf : q.Strict f.ker) :
    q.Strict (f.comap U) := by
  apply hf.of_strictMonoOn (f.ker_le_comap _)
  intro x hx y hy hxy
  have hx' := hx.2.trans (f.comap_le_full U)
  have hy' := hy.2.trans (f.comap_le_full U)
  rw [← q.map f hx', ← q.map f hy', inf_eq_right.mpr hx.1, inf_eq_right.mpr hy.1]
  apply add_lt_add_left
  apply hU.mono_lt ((Arr.map_le_iff_le_comap hy').mpr hy.2)
  refine lt_of_le_of_ne (f.map_mono hxy.le) (fun e => hxy.ne ?_)
  have e' := congrArg f.comap e
  rwa [Arr.comap_map_of_le hx.1 hx', Arr.comap_map_of_le hy.1 hy'] at e'

theorem comap (hU : q.Strict U) {f : C.Arr} (hf : f.Mono) : q.Strict (f.comap U) :=
  hU.comap_of_ker (hf.symm ▸ q.strict_bot)

end Strict

/-- Local length from restricting a charge to its strict part. -/
def loc (q : C.Charge) : C.LocLen where
  eval := q
  Local := q.Strict
  local_bot := q.strict_bot
  local_mono := Strict.of_le
  local_sup := Strict.sup
  local_map _ := fun h => h.map _
  local_comap _ := fun hf h => h.comap hf
  zero := q.zero
  mono h := h.mono_le le_rfl
  val _ _ := q.val _ _
  map f _ _ := q.map f

theorem loc_local : q.loc.Local U ↔ q.Strict U := Iff.rfl
theorem loc_apply : q.loc U = q U := rfl
theorem loc_gap : q.loc.gap U V = q.gap U V := rfl
theorem loc_d1 : q.loc.d1 U V = q.d1 U V := rfl

instance : q.loc.Strict := ⟨fun h => (loc_local.mp h).mono_lt le_rfl⟩

theorem CompleteOn.loc (h : q.CompleteOn U) : q.loc.CompleteOn U where
  isLocal := loc_local.mpr h.strict
  complete := by
    apply completeSpace_coe_iff_isComplete.mp
    apply Metric.complete_of_cauchySeq_tendsto
    intro a ha
    obtain ⟨x,hx,h'⟩ := h.complete (fun n => (a n).val.val) (fun n => (a n).2)
      (Metric.cauchySeq_iff.mp ha)
    exact ⟨⟨⟨x,loc_local.mpr (h.strict.of_le hx)⟩,hx⟩,
      tendsto_iff_dist_tendsto_zero.mpr h'⟩

theorem loc_completeOn : q.loc.CompleteOn U ↔ q.CompleteOn U := by
  refine ⟨fun h => ⟨loc_local.mp h.isLocal, ?_⟩, CompleteOn.loc⟩
  intro a ha ha'
  let seq n : q.loc.Dom := ⟨_,h.isLocal.of_le (ha n)⟩
  have hc : CauchySeq seq := Metric.cauchySeq_iff.mpr ha'
  obtain ⟨x,hx,h⟩ := h.complete _ hc (le_principal_iff.mpr
    (show ∀ᶠ n in atTop, seq n ≤ (⟨_,h.isLocal⟩ : q.loc.Dom) from .of_forall ha))
  exact ⟨x.val, hx, tendsto_iff_dist_tendsto_zero.mp h⟩

theorem CompleteOn.of_le (h : q.CompleteOn V) (le : U ≤ V) : q.CompleteOn U :=
  loc_completeOn.mp (h.loc.of_le le)

theorem strict_full_iff (f : C.Arr) :
    q.Strict f.src.full ↔ q.Strict f.ker ∧ q.Strict f.im := by
  refine ⟨fun h => ⟨h.of_le f.ker_le_full, h.map f⟩, ?_⟩
  rintro ⟨hk,hi⟩
  rw [← f.comap_im]
  exact hi.comap_of_ker hk

theorem strict_of_shortExact {f g : C.Arr} (h : ShortExact f g) :
    q.Strict g.src.full ↔ q.Strict f.src.full ∧ q.Strict g.tgt.full := by
  rw [strict_full_iff g, strict_full_iff f, h.mono, h.epi, ← h.eq]
  simp only [strict_bot, true_and]

end OAI.NumberTheory.BSD.RADCOM.Sheet.Charge
