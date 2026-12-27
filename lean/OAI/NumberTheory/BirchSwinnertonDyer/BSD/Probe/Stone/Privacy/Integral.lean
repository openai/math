module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.IntRectScale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Privacy.Width.Padding

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits


open Filter
open scoped Topology ENNReal

namespace BSD.Probe.Stone.Privacy
open RAb

variable {P : Probe.{0}} {B : P.Stone}
variable {S T q : B.Privacy} {s : ℝ}

abbrev castI (q : B.Privacy) (m : ℕ) :=
  q.push (Int.castAddHom (ZMod m))

lemma reflectI (S q : B.Privacy) {n k m : ℕ} (hm : n + k < m) :
    (⊤ : B.Privacy).ibox q n ⊓
      (S.mbox q m k).preimage (q.castI m) ≤ S.ibox q k := by
  rw [← image_ibox]
  rintro U x ⟨hx,e⟩
  rw [Part.preimage_apply,Part.image_apply] at e
  apply Part.of_loc
  apply e.mono
  rintro V a ⟨y,hy,d⟩
  suffices (q.W ℤ).res a x = y by rwa [this]
  apply sub_eq_zero.mp
  apply (⊤ : B.Privacy).push_zero_on_box (φ := Int.castAddHom (ZMod m)) (digits_inj hm)
  · change (⊤ : B.Privacy).ibox q (n+k) _
    rw [← ibox_sub_ibox]
    exact Part.mem_sub (Part.res _ a hx) (Part.mono_mem (box_mono le_top le_rfl) hy)
  · rw [PreAb.Hom.app_sub,d,(q.castI m).natural]
    exact sub_self _

lemma reflectI_mod (S : B.Privacy) (ht : q ≤ T) {n k m : ℕ} (hm : n + k < m) :
    (⊤ : B.Privacy).ibox q n ⊓
      (S.mbox q m k + (T.group q (ZMod m)).part).preimage (q.castI m) ≤
        S.ibox q k + (T.group q ℤ).part := by
  rw [mbox,ibox,ibox,← box_preimage_modulo S ht, ← box_preimage_modulo S ht,
    ← Part.preimage_comp,castI, push_modulo,Part.preimage_comp]
  apply le_trans _ (Part.preimage_mono _ (S.reflectI T hm))
  rw [Part.preimage_inf,ibox,box_preimage_modulo]
  exact inf_le_inf (le_add_of_nonneg_right bot_le) le_rfl

/-- Sum in ambient labels. -/
abbrev together (q S T : B.Privacy) (M : Type) [AddCommGroup M] :=
  (S.group q M).part + (T.group q M).part

def SplitsMod (D : (q.W ℤ).Part) (S T : B.Privacy) : Prop :=
  ∀ m : ℕ, [NeZero m] →
    D ≤ (q.together S T (ZMod m)).preimage (q.castI m)

variable {D : (q.W ℤ).Part}

lemma splitCost (hs : S.Width q s) (ht : q ≤ T) (hD : SplitsMod D S T) (n k : ℕ) :
    h (D ⊓ (⊤ : B.Privacy).ibox q n) (S.ibox q k + (T.group q ℤ).part) ≤
      ENNReal.ofReal (s * Real.log (1 + n / (k+1:ℝ))) := by
  let m := n+k+1
  have : NeZero m := ⟨Nat.succ_ne_zero _⟩
  refine le_trans (h_anti_right _ (reflectI_mod S ht (m := m) (Nat.lt_succ_self _))) ?_
  rw [h_inf_of_le inf_le_right,← h_image]
  refine le_trans (h_mono_left (Part.image_le_iff_le_preimage.mpr (inf_le_left.trans (hD m))) _) ?_
  apply le_trans (h_add_add_le ..)
  rw [h_self,add_zero]
  have pad := hs.padding_group (nonempty_digits (m := m) (n := k))
  rw [ncard_digits,min_eq_left (by dsimp [m]; omega),
    Nat.card_eq_fintype_card,ZMod.card,Nat.cast_add (m := k),Nat.cast_one,
    show m / (k+1 : ℝ) = 1 + n/(k+1:ℝ) by
      dsimp [m]; push_cast; field_simp; ring] at pad
  exact pad

theorem split_integral (hs : S.Width q s) (ht : q ≤ T) (hD : SplitsMod D S T) :
    D ≤ q.together S T ℤ := by
  rw [← inf_top_eq D, ← box_top_univ, ← iSup_ibox,inf_iSup_eq]
  refine iSup_le fun n => h_eq_zero.mp (bot_unique ?_)
  have d : Tendsto (fun k : ℕ => ENNReal.ofReal (s * Real.log (1 + n/(k+1:ℝ))))
      atTop (𝓝 0) := by
    have z : Tendsto (fun k : ℕ => (1 + n/(k+1:ℝ))) atTop (𝓝 1) := by
      have hz : Tendsto (fun k : ℕ => (k+1:ℝ)) atTop atTop :=
        tendsto_atTop_mono (by intro k; simp) tendsto_natCast_atTop_atTop
      simpa using (tendsto_const_nhds (x := (1:ℝ))).add (tendsto_const_nhds.div_atTop hz
        (a := (n:ℝ)))
    simpa using ENNReal.tendsto_ofReal ((z.log one_ne_zero).const_mul s)
  exact ge_of_tendsto' d (fun k =>
    le_trans (h_anti_right _ (add_le_add (box_le_group _) le_rfl))
      (splitCost hs ht hD n k))

lemma splitsMod_together (S T q : B.Privacy) :
    SplitsMod (q.together S T ℤ) S T := by
  intro m _
  rw [← Part.image_le_iff_le_preimage, together, Part.image_add]
  apply add_le_add <;>
    rw [Part.image_le_iff_le_preimage,← Subobject.part_pull,Subobject.part_le_iff] <;>
    exact group_le_pull _

end BSD.Probe.Stone.Privacy

end OAI.NumberTheory.BirchSwinnertonDyer
