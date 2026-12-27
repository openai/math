module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Obj.Clip

/-! Purity calculus, without locality hypotheses. -/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.Filter Filter

namespace BSD.Ad.Macro.Obj

variable {I : Type} {e : Macro I}
variable {X Y Z : I → Type}
variable [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
variable [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]
variable [∀ i, AddCommGroup (Z i)] [∀ i, Finite (Z i)]

/-- Purity in [a,b] means the clip against the lower anchor has linear length.
Here we take equivalent metric saturation as definition. -/
@[expose] def Pure (x : e.Obj X) (a b : ℝ) : Prop :=
  (e.anchor X a).Sat (b-a) x

variable {x y : e.Obj X} {a b s t : ℝ}

lemma pure_anchor_lo (hab : a ≤ b) : (e.anchor X a).Pure a b :=
  Sat.refl _ (sub_nonneg.mpr hab)

lemma pure_iff_top : x.Pure a b ↔ x.Sat (b-a) (e.anchor X b) := by
  rw [Pure, ← Sat.rotate_iff, anchor_shift, add_sub_cancel]

lemma pure_anchor_hi (hab : a ≤ b) : (e.anchor X b).Pure a b :=
  pure_iff_top.mpr (Sat.refl _ (sub_nonneg.mpr hab))

namespace Pure

lemma bot (h : x.Pure a b) : (e.anchor X a).Sat (b-a) x := h
lemma top (h : x.Pure a b) : x.Sat (b-a) (e.anchor X b) := pure_iff_top.mp h

lemma caps (h : x.Pure a b) : x.Caps a b :=
  ⟨sub_nonneg.mp h.bot.nonneg, h.bot.le, h.top.le⟩

lemma tensor_iff {u : e.Obj Y} :
    (x.tensor u).Pure a b ↔ x.Pure a b ∧ u.Pure a b := by
  simp only [Pure, anchor_pair, Sat.tensor_iff]

lemma tensor {u : e.Obj Y} (hx : x.Pure a b) (hu : u.Pure a b) :
    (x.tensor u).Pure a b := tensor_iff.mpr ⟨hx,hu⟩

lemma shift (h : x.Pure a b) (s : ℝ) : (x.shift s).Pure (a+s) (b+s) := by
  rw [Pure, ← anchor_shift, show b+s-(a+s) = b-a by ring]
  exact h.bot.shift s

lemma sat (hx : x.Pure a b) (hy : y.Pure a b) (h : x ≤ y) : x.Sat (b-a) y :=
  hy.bot.right hx.bot h

lemma of_sat (hx : x.Pure a b) (hy : y.Caps a b) (h : x.Sat (b-a) y) : y.Pure a b :=
  hx.bot.trans h (by rw [anchor_shift, add_sub_cancel]; exact hy.hi)

lemma of_sat_left (hy : y.Pure a b) (hx : x.Caps a b) (h : x.Sat (b-a) y) :
    x.Pure a b :=
  hy.bot.left h hx.lo

lemma ses {j : Wire Y X} {q : Wire X Z} (h : e.SES j q) (hx : x.Caps a b)
    (hk : (x.ins j).Pure a b) (hq : (x.out q).Pure a b) : x.Pure a b :=
  Sat.ses h hx.lo (by rw [anchor_shift, add_sub_cancel]; exact hx.hi)
    (by rw [anchor_ins h.inj]; exact hk)
    (by rw [anchor_out h.surj]; exact hq)

lemma parts (hx : x.Pure a b) {j : Wire Y X} {q : Wire X Z} (h : e.SES j q) :
    (x.ins j).Pure a b ↔ (x.out q).Pure a b := by
  simpa only [Pure, anchor_ins h.inj, anchor_out h.surj] using hx.bot.parts h

lemma chord (h : x.Pure a b) (ht : t ∈ Set.Icc a b) :
    x.D (e.anchor X t) = (b-t) • x.size a b := by
  rcases h.caps.le.eq_or_lt with rfl | hab
  · obtain rfl := ht.1.antisymm ht.2
    simp [h.caps.hi]
  · have ht' : t-a ∈ Set.Icc 0 (b-a) := ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 _⟩
    have c := h.bot.chord ht'
    rw [anchor_shift, add_sub_cancel, len_anchor, ← h.caps.smul_size] at c
    apply smul_right_injective _ (sub_pos.mpr hab).ne'
    dlinarith [c]

lemma clip_len (h : x.Pure a b) (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    (x.clip s t).len - s • e.span X = (t-s) • x.size a b := by
  rw [len_clip_D x hst, h.chord ⟨hs,hst.trans ht⟩, h.chord ⟨hs.trans hst,ht⟩]
  dlinarith

lemma clip_size (h : x.Pure a b) (hs : a ≤ s) (hst : s < t) (ht : t ≤ b) :
    (x.clip s t).size s t = x.size a b := by
  rw [size, h.clip_len hs hst.le ht, inv_smul_smul₀ (sub_pos.mpr hst).ne']

lemma of_clip_len (hx : x.Caps a b) (d : Dim e.u)
    (h : ∀ t ∈ Set.Icc a b,
      (x.clip a t).len - a • e.span X = (t-a) • d) : x.Pure a b := by
  apply (Sat.midpoint_iff (sub_nonneg.mpr hx.le) hx.lo
    (by rw [anchor_shift, add_sub_cancel]; exact hx.hi)).mpr
  have hi := h b ⟨hx.le,le_rfl⟩
  rw [hx.clip_eq] at hi
  rw [anchor_shift, D_len_inf, ← clip_lo hx.lo, len_anchor]
  have hm := h (a+(b-a)/2) ⟨by linarith [hx.le],by linarith [hx.le]⟩
  dlinarith [hi,hm]

lemma pure_clip (h : x.Pure a b) (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    (x.clip s t).Pure s t := by
  apply of_clip_len (x.caps_clip hst) (x.size a b)
  intro u hu
  rw [clip_clip x le_rfl hu.1 hu.2]
  exact h.clip_len hs hu.1 (hu.2.trans ht)

/-! ## Clip positions -/

lemma inf_eq (h : x.Pure a b) (ht : t ∈ Set.Icc a b) :
    x ⊓ e.anchor X t = x.shift (t-b) ⊔ e.anchor X a := by
  have c := h.bot.chord_obj (t:=t-a)
    ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 _⟩
  rwa [anchor_shift, add_sub_cancel, show t-a-(b-a) = t-b by ring] at c

lemma sup_eq (h : x.Pure a b) (ht : t ∈ Set.Icc a b) :
    x ⊔ e.anchor X t = x.shift (t-a) ⊓ e.anchor X b := by
  have c := h.top.chord_obj (t:=t-a)
    ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 _⟩
  rw [anchor_shift, show b+(t-a-(b-a)) = t by ring] at c
  rw [sup_comm, ← c, inf_comm]

lemma clip_lower (h : x.Pure a b) (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    x.clip s t = x.shift (t-b) ⊔ e.anchor X s := by
  rw [clip_eq x hst, h.inf_eq ⟨hs.trans hst,ht⟩, sup_assoc, sup_eq_right.mpr (anchor_mono hs)]

lemma clip_upper (h : x.Pure a b) (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    x.clip s t = x.shift (s-a) ⊓ e.anchor X t := by
  rw [clip, h.sup_eq ⟨hs,hst.trans ht⟩, inf_assoc, inf_eq_right.mpr (anchor_mono ht)]

lemma clip_eq_near (h : x.Pure a b) (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b)
    (lo : x.shift (t-b) ≤ y) (hi : y ≤ x.shift (s-a)) :
    y.clip s t = x.clip s t := by
  apply le_antisymm
  · rw [clip_eq y hst]
    exact sup_le
      ((inf_le_inf hi le_rfl).trans_eq (h.clip_upper hs hst ht).symm)
      (x.caps_clip hst).lo
  · exact le_inf
      ((h.clip_lower hs hst ht).trans_le (sup_le_sup lo le_rfl))
      (x.caps_clip hst).hi

lemma clip_eq_of_d2 (h : x.Pure a b) (hs : a < s) (hst : s ≤ t) (ht : t < b)
    (d : x.d2 y = 0) : y.clip s t = x.clip s t :=
  h.clip_eq_near hs.le hst ht.le
    (by
      have k := le_shift_of_d2_zero d (sub_pos.mpr ht)
      have k' := (shift_le_shift (t:=t-b)).mpr k
      rwa [shift_shift, show b-t+(t-b) = 0 by ring, shift_zero] at k')
    (le_shift_of_d2_zero ((d2_comm ..).trans d) (sub_pos.mpr hs))

end Pure

lemma Focus.clip {F : e.Obj X → e.Obj Y} (hF : Focus F)
    (hx : x.Caps a b) (hy : (F x).Pure a b) (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    F (x.clip s t) = (F x).clip s t := by
  have hc := hF.caps (x.caps_clip hst)
  apply le_antisymm
  · rw [hy.clip_upper hs hst ht, ← hF.shift]
    exact le_inf (hF.mono ((hx.clip_upper hs t).trans inf_le_left)) hc.hi
  · rw [hy.clip_lower hs hst ht, ← hF.shift]
    exact sup_le (hF.mono (le_sup_left.trans (hx.clip_lower hst ht))) hc.lo

namespace Pure

lemma inf_iff_sup (hx : x.Pure a b) (hy : y.Pure a b) :
    (x ⊓ y).Pure a b ↔ (x ⊔ y).Pure a b :=
  ⟨fun m => hy.of_sat (hx.caps.sup hy.caps) (Sat.opposite.mp (m.sat hx inf_le_left)),
    fun j => hx.of_sat_left (hx.caps.inf hy.caps) (Sat.opposite.mpr (hy.sat j le_sup_right))⟩

lemma clip_inf (hx : x.Pure a b) (hy : y.Pure a b) (hm : (x ⊓ y).Pure a b)
    (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    (x ⊓ y).clip s t = x.clip s t ⊓ y.clip s t := by
  rw [hm.clip_upper hs hst ht, hx.clip_upper hs hst ht, hy.clip_upper hs hst ht,
    inf_shift, inf_inf_inf_comm (x.shift _) (e.anchor X t), inf_idem]

lemma clip_sup (hx : x.Pure a b) (hy : y.Pure a b) (hj : (x ⊔ y).Pure a b)
    (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    (x ⊔ y).clip s t = x.clip s t ⊔ y.clip s t := by
  rw [hj.clip_lower hs hst ht, hx.clip_lower hs hst ht, hy.clip_lower hs hst ht,
    sup_shift, sup_sup_sup_comm (x.shift _) (e.anchor X s), sup_idem]

end Pure
end BSD.Ad.Macro.Obj

end OAI.NumberTheory.BirchSwinnertonDyer
