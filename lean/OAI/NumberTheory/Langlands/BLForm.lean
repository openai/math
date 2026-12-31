module

public import OAI.CategoryTheory.Langlands.BFGen
public import OAI.NumberTheory.Langlands.LForm.LShift
public import OAI.NumberTheory.Langlands.BLSum

/-!
# Identification of bounded lattices and bounded forms
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands
open scoped Ac

universe u
variable [GenericSeed.{u}] {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable {P Q R : FG C} {A B D : FB C}

open BF

/-- Typed aliases. -/
abbrev bmapGen (f : Mor (bd C A) (bd C B)) : Mor (gen C A) (gen C B) :=
  (bgen C).map (X := bd C A) (Y := bd C B) f

abbrev bisoGen (e : IsoA (bd C A) (bd C B)) : IsoA (gen C A) (gen C B) :=
  (bgen C).iso (X := bd C A) (Y := bd C B) e

theorem bmapGen_seq (f : Mor (bd C A) (bd C B)) (g : Mor (bd C B) (bd C D)) :
    bmapGen (f ≫ₐ g) = bmapGen f ≫ₐ bmapGen g :=
  (bgen C).map_seq f g

theorem bmapGen_aid (A : FB C) : bmapGen (aid (bd C A)) = aid _ :=
  (bgen C).map_aid _

theorem bmapGen_bd (f : Mor A B) : bmapGen ((bd C).map f) = (gen C).map f :=
  bgen_bd f

theorem bmapGen_injective : Function.Injective (bmapGen (A := A) (B := B)) :=
  fun _ _ h => bgen_faithful h

namespace LForm

theorem integral_bgen_base (f : Mor (bd C A) (bd C B)) :
    (base A).Integral (base B) (bmapGen f) ↔ Sends f (BL.base A) (BL.base B) := by
  rw [integral_base, sends_base_iff]
  exact exists_congr fun u => by rw [← bmapGen_bd, bmapGen_injective.eq_iff]

end LForm

namespace BL
open LForm

def toForm (L : BL A) : LForm (gen C A) :=
  (LForm.base L.model).reframe (bisoGen L.chart)

theorem integral_toForm (L : BL A) (M : BL B) (f : Mor (bd C A) (bd C B)) :
    L.toForm.Integral M.toForm (bmapGen f) ↔ Sends f L M := by
  unfold toForm
  rw [integral_to_reframe_iff, integral_from_reframe_iff]
  change Integral _ _ (bmapGen _ ≫ₐ _ ≫ₐ bmapGen _) ↔ _
  rw [← bmapGen_seq, ← bmapGen_seq, integral_bgen_base,
    ← sends_act_dom, ← sends_act_cod, chart_act, chart_act]

@[simp] theorem toForm_le {L M : BL A} : L.toForm ≤ M.toForm ↔ L ≤ M := by
  have h := integral_toForm L M (aid _)
  rw [bmapGen_aid, sends_aid] at h
  rw [LForm.le_iff]; exact h

@[simp] theorem toForm_base (A : FB C) : (BL.base A).toForm = LForm.base A := by
  rw [toForm, reframe_eq_iff]
  change Integral _ _ (bmapGen _ ) ∧ Integral _ _ (bmapGen _)
  rw [integral_bgen_base, integral_bgen_base, ← act_eq, chart_act]

theorem toForm_act (L : BL A) (e : IsoA (bd C A) (bd C B)) :
    (act e L).toForm = L.toForm.reframe (bisoGen e) := by
  rw [eq_comm, reframe_eq_iff]
  exact ⟨(integral_toForm _ _ _).mpr (sends_act _ _),
    (integral_toForm _ _ _).mpr (sends_act_inv _ _)⟩

theorem toForm_move (L : BL A) (t : ℝ) :
    (L.move t).toForm = L.toForm.shift t := by
  have h : bisoGen (tauIso (-t) (bd C A)) = tauIso (-t) _ :=
    IsoA.ext (bgen_tauIso ..)
  have k := toForm_act L (tauIso (-t) _)
  rw [act_tauIso, neg_neg, h, tauIso_neg] at k
  exact k

theorem integral_toForm_bd (L : BL A) (M : BL B) (f : Mor A B) :
    L.toForm.Integral M.toForm ((gen C).map f) ↔ Sends ((bd C).map f) L M := by
  rw [← bmapGen_bd, integral_toForm]

theorem exists_bmapGen {L : BL A} {M : BL B} {f : Mor (gen C A) (gen C B)}
    (h : L.toForm.Integral M.toForm f) :
    ∃ g, bmapGen g = f := by
  rw [toForm, toForm, integral_to_reframe_iff, integral_from_reframe_iff, integral_base] at h
  obtain ⟨u,hu⟩ := h
  refine ⟨L.chart.inv ≫ₐ (bd C).map u ≫ₐ M.chart.hom, ?_⟩
  rw [bmapGen_seq, bmapGen_seq, bmapGen_bd, hu]
  change (bisoGen L.chart).inv ≫ₐ _ ≫ₐ (bisoGen M.chart).hom = _
  simp

theorem orderConvex {L M : BL A} {P : LForm (gen C A)}
    (h : L.toForm ≤ P) (k : P ≤ M.toForm) :
    ∃ T : BL A, T.toForm = P := by
  let a := P.chart
  have hu : (BL.base P.model).toForm.Integral M.toForm a.iso.hom := by
    rw [toForm_base]; exact a.integral_hom.mono le_rfl k
  have hv : L.toForm.Integral (BL.base P.model).toForm a.iso.inv := by
    rw [toForm_base]; exact a.integral_inv.mono h le_rfl
  obtain ⟨u,hu⟩ := exists_bmapGen hu
  obtain ⟨v,hv⟩ := exists_bmapGen hv
  let e : IsoA (bd C P.model) (bd C A) :=
    ⟨u,v, bmapGen_injective (by rw [bmapGen_seq,hu,hv,bmapGen_aid,IsoA.hom_inv]),
      bmapGen_injective (by rw [bmapGen_seq,hu,hv,bmapGen_aid,IsoA.inv_hom])⟩
  have he : bisoGen e = a.iso := IsoA.ext hu
  exact ⟨act e (BL.base _), by rw [toForm_act,toForm_base,he,reframe_base,a.ok]⟩

theorem toForm_sup (L M : BL A) :
    (L ⊔ M).toForm = L.toForm ⊔ M.toForm := by
  have h := sup_le (toForm_le.mpr (le_sup_left (a := L) (b := M)))
    (toForm_le.mpr le_sup_right)
  obtain ⟨T,ht⟩ := orderConvex le_sup_left h
  refine le_antisymm ?_ h
  rw [← ht, toForm_le, sup_le_iff, ← toForm_le, ← toForm_le (L := M), ht]
  exact ⟨le_sup_left,le_sup_right⟩

theorem toForm_inf (L M : BL A) :
    (L ⊓ M).toForm = L.toForm ⊓ M.toForm := by
  have h := le_inf (toForm_le.mpr (inf_le_left (a := L) (b := M)))
    (toForm_le.mpr inf_le_right)
  obtain ⟨T,ht⟩ := orderConvex h inf_le_left
  refine le_antisymm h ?_
  rw [← ht, toForm_le, le_inf_iff, ← toForm_le, ← toForm_le (M := M), ht]
  exact ⟨inf_le_left,inf_le_right⟩

open bip

theorem toForm_sum (L : BL A) (M : BL B) :
    (L.sum M).toForm = L.toForm.sum M.toForm :=
  ((sum_eq_iff ..).mpr ⟨
    (integral_toForm_bd _ _ inl).mpr (sends_inl L M),
    (integral_toForm_bd _ _ inr).mpr (sends_inr L M),
    (integral_toForm_bd _ _ fst).mpr (sends_fst L M),
    (integral_toForm_bd _ _ snd).mpr (sends_snd L M)⟩).symm

end BL

namespace LForm

theorem shift_le {L M : LForm P} (h : L ≤ M) (t : ℝ) : L.shift t ≤ M.shift t :=
  (shift_le_shift_iff ..).mpr h

def Near (L M : LForm P) : Prop :=
  (∃ t, L ≤ M.shift t) ∧ (∃ t, M ≤ L.shift t)

namespace Near

@[refl] theorem refl (L : LForm P) : Near L L :=
  ⟨⟨0,by simp⟩,⟨0,by simp⟩⟩

variable {L M N : LForm P}

@[symm] theorem symm (h : Near L M) : Near M L := ⟨h.2,h.1⟩

@[trans] theorem trans (h : Near L M) (k : Near M N) : Near L N := by
  obtain ⟨⟨s,hs⟩,⟨t,ht⟩⟩ := h
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := k
  exact ⟨⟨u+s, by rw [← shift_shift]; exact hs.trans (shift_le hu _)⟩,
    ⟨t+v, by rw [← shift_shift]; exact hv.trans (shift_le ht _)⟩⟩

theorem map (h : Near L M) {f : LForm P → LForm Q}
    (hf : Monotone f) (hf' : ∀ X t, f (X.shift t) = (f X).shift t) :
    Near (f L) (f M) := by
  obtain ⟨⟨s,hs⟩,⟨t,ht⟩⟩ := h
  exact ⟨⟨s,by rw [← hf']; exact hf hs⟩, ⟨t,by rw [← hf']; exact hf ht⟩⟩

theorem sandwich (h : Near L M) :
    ∃ d ≥ 0, L.shift (-d) ≤ M ∧ M ≤ L.shift d := by
  obtain ⟨⟨s,hs⟩,⟨t,ht⟩⟩ := h
  let d := max 0 (max s t)
  have h1 := hs.trans (M.shift_mono (show s ≤ d from le_max_of_le_right (le_max_left ..)))
  have h2 := ht.trans (L.shift_mono (show t ≤ d from le_max_of_le_right (le_max_right ..)))
  exact ⟨d, le_max_left .., by simpa using shift_le h1 (-d), h2⟩

end Near

namespace Chart

variable {L : LForm P}

def put (a : L.Chart A) (T : BL A) : LForm P := T.toForm.reframe a.iso

variable (a : L.Chart A)

@[simp] theorem put_base : a.put (BL.base A) = L := by
  rw [put, BL.toForm_base, reframe_base,a.ok]

@[simp] theorem put_le {T U : BL A} : a.put T ≤ a.put U ↔ T ≤ U := by simp [put]

theorem put_injective : Function.Injective a.put :=
  fun _ _ h => le_antisymm ((put_le a).mp h.le) ((put_le a).mp h.ge)

theorem put_move (T : BL A) (t : ℝ) : a.put (T.move t) = (a.put T).shift t := by
  rw [put, BL.toForm_move, ← shift_reframe, put]

theorem put_sup (T U : BL A) : a.put (T ⊔ U) = a.put T ⊔ a.put U := by
  rw [put, BL.toForm_sup]; exact map_sup (reframeIso a.iso) _ _

theorem put_inf (T U : BL A) : a.put (T ⊓ U) = a.put T ⊓ a.put U := by
  rw [put, BL.toForm_inf]; exact map_inf (reframeIso a.iso) _ _

theorem near_put (T : BL A) : Near L (a.put T) := by
  have g (S U : BL A) : ∃ t, a.put S ≤ (a.put U).shift t := by
    obtain ⟨t,h⟩ := S.exists_le_move U
    exact ⟨t, by rw [← put_move, put_le]; exact h⟩
  exact ⟨by simpa using g (BL.base _) T, by simpa using g T (BL.base _)⟩

theorem exists_put {M : LForm P} (h : Near L M) : ∃ T, a.put T = M := by
  let e := reframeIso a.iso
  obtain ⟨d,-,h,k⟩ := h.sandwich
  have h' : ((BL.base A).move (-d)).toForm ≤ e.symm M :=
    e.le_symm_apply.mpr (show a.put _ ≤ M from by simpa [put_move])
  have k' : e.symm M ≤ ((BL.base A).move d).toForm :=
    e.symm_apply_le.mpr (show M ≤ a.put _ from by simpa [put_move])
  obtain ⟨T,hT⟩ := BL.orderConvex h' k'
  exact ⟨T,(congrArg e hT).trans (e.apply_symm_apply _)⟩

def get {M : LForm P} (h : Near L M) : BL A := (a.exists_put h).choose

@[simp] theorem put_get {M : LForm P} (h : Near L M) :
    a.put (a.get h) = M :=
  (a.exists_put h).choose_spec

end Chart
end LForm
end OAI.NumberTheory.Langlands
