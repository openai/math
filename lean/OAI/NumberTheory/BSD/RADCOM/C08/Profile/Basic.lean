module
public import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Defs

/-!
# Profile operations
-/

@[expose] public noncomputable section
open Set Function MeasureTheory Filter Topology
namespace OAI.NumberTheory.BSD.RADCOM.Profile
variable {G : QGroup}

variable {ι : Type*} (P Q : Profile G)
variable {S : Set (Z G)} {a b : ℝ} {z : Z G}

/-! ### Algebra -/

@[simp] lemma sum_apply (s : Finset ι) (f : ι → Profile G) (x : Z G) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x :=
  map_sum (⟨⟨fun P => P x, rfl⟩, fun _ _ => rfl⟩ : Profile G →+ ℝ) f s

lemma finset_sup'_apply {s : Finset ι} (hs : s.Nonempty) (f : ι → Profile G) (x : Z G) :
    (s.sup' hs f) x = s.sup' hs (fun i => f i x) :=
  map_finset_sup' (⟨fun P => P x, fun _ _ => rfl⟩ : SupHom (Profile G) ℝ) hs f

lemma finset_sup_apply {s : Finset ι} (hs : s.Nonempty) (f : ι → Profile G) (x : Z G) :
    (s.sup f) x = s.sup' hs (fun i => f i x) := by
  rw [← Finset.sup'_eq_sup hs, finset_sup'_apply]

lemma lt_finset_sup_apply {s : Finset ι} {f : ι → Profile G} (ha : 0 ≤ a) :
    a < (s.sup f) z ↔ ∃ i ∈ s, a < f i z := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp [bot_eq_zero, ha]
  · rw [finset_sup_apply hs, Finset.lt_sup'_iff]

/-! ### Support and height -/

lemma measurableSet_support : MeasurableSet P.support :=
  _root_.measurableSet_support P.measurable

lemma isBounded_support : Bornology.IsBounded P.support :=
  P.isCompact_closure_support.isBounded.subset subset_closure

lemma support_mono {P Q : Profile G} (h : P ≤ Q) : P.support ⊆ Q.support :=
  fun z hz => Q.mem_support.mpr ((P.mem_support.mp hz).trans_le (h z))

lemma eq_zero_of_notMem_support (hz : z ∉ P.support) : P z = 0 := not_not.mp hz

@[simp] lemma support_zero : (0 : Profile G).support = ∅ := Function.support_zero

lemma support_add : (P + Q).support = P.support ∪ Q.support := by
  ext z; rcases (P.nonneg z).eq_or_lt with h | h
  · simp [← h]
  · simp [h, add_pos_of_pos_of_nonneg h (Q.nonneg z)]

lemma support_sup : (P ⊔ Q).support = P.support ∪ Q.support := by ext; simp

lemma support_inf : (P ⊓ Q).support = P.support ∩ Q.support := by ext; simp

lemma support_sub : (P - Q).support = {z | Q z < P z} := by
  ext; simp [sub_apply]

lemma disjoint_iff_support_disjoint : Disjoint P Q ↔ Disjoint P.support Q.support := by
  rw [disjoint_iff_inf_le, le_def, Set.disjoint_left]
  simp [← not_lt, not_and, bot_eq_zero]

lemma height_le_iff : P.height ≤ b ↔ ∀ z, P z ≤ b :=
  ciSup_le_iff P.bddAbove

lemma height_mono {P Q : Profile G} (h : P ≤ Q) : P.height ≤ Q.height :=
  P.height_le_iff.mpr fun z => (h z).trans (Q.le_height z)

@[simp] lemma height_zero : (0 : Profile G).height = 0 := by simp [height]

@[simp] lemma height_eq_zero : P.height = 0 ↔ P = 0 := by
  rw [← P.height_nonneg.ge_iff_eq', P.height_le_iff]
  exact nonpos_iff_eq_zero (a := P)

/-! ### Scaling -/

lemma scale_mono {P Q : Profile G} (h : P ≤ Q) (c : ℝ) : P.scale c ≤ Q.scale c :=
  fun z => mul_le_mul_of_nonneg_left (h z) (le_max_left ..)

lemma scale_mono_right (h : a ≤ b) : P.scale a ≤ P.scale b :=
  fun z => mul_le_mul_of_nonneg_right (max_le_max_left _ h) (P.nonneg z)

@[simp] lemma zero_scale (c : ℝ) : (0 : Profile G).scale c = 0 :=
  ext fun _ => mul_zero _

@[simp] lemma scale_one : P.scale 1 = P := by ext; simp [scale_apply]

@[simp] lemma scale_zero : P.scale 0 = 0 := by ext; simp [scale_apply]

lemma add_scale (c : ℝ) : (P + Q).scale c = P.scale c + Q.scale c :=
  ext fun _ => mul_add ..

lemma scale_add (ha : 0 ≤ a) (hb : 0 ≤ b) :
    P.scale (a + b) = P.scale a + P.scale b := by
  ext
  rw [scale_apply_of_nonneg _ (add_nonneg ha hb), add_apply,
    scale_apply_of_nonneg _ ha, scale_apply_of_nonneg _ hb, add_mul]

lemma scale_scale (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (P.scale a).scale b = P.scale (b * a) := by
  ext
  rw [scale_apply_of_nonneg _ hb, scale_apply_of_nonneg _ ha,
    scale_apply_of_nonneg _ (mul_nonneg hb ha), mul_assoc]

lemma support_scale (ha : 0 < a) : (P.scale a).support = P.support := by
  ext; simp [scale_apply_of_nonneg _ ha.le, mul_pos_iff_of_pos_left ha]

lemma scale_sup (c : ℝ) : (P ⊔ Q).scale c = P.scale c ⊔ Q.scale c :=
  ext fun _ => mul_max_of_nonneg _ _ (le_max_left ..)

lemma scale_inf (c : ℝ) : (P ⊓ Q).scale c = P.scale c ⊓ Q.scale c :=
  ext fun _ => mul_min_of_nonneg _ _ (le_max_left ..)

/-! ### Translations and reversal -/

lemma rt_mono {P Q : Profile G} (h : P ≤ Q) (x : Z G) : P.rt x ≤ Q.rt x :=
  fun _ => h _

@[simp] lemma rt_one : P.rt 1 = P := by ext; simp

lemma rt_rt (x y : Z G) : (P.rt x).rt y = P.rt (x * y) := by
  ext; simp [mul_assoc]

@[simp] lemma rt_inv_cancel (x : Z G) : (P.rt x).rt x⁻¹ = P := by simp [rt_rt]

@[simp] lemma rt_inv_cancel' (x : Z G) : (P.rt x⁻¹).rt x = P := by simp [rt_rt]

@[simp] lemma rt_le_rt (x : Z G) : P.rt x ≤ Q.rt x ↔ P ≤ Q :=
  ⟨fun h => by simpa using rt_mono h x⁻¹, (fun h => rt_mono h x)⟩

@[simp] lemma rt_zero (x : Z G) : (0 : Profile G).rt x = 0 := rfl

lemma rt_add (x : Z G) : (P + Q).rt x = P.rt x + Q.rt x := rfl

lemma rt_sub (x : Z G) : (P - Q).rt x = P.rt x - Q.rt x := rfl

lemma rt_sup (x : Z G) : (P ⊔ Q).rt x = P.rt x ⊔ Q.rt x := rfl

lemma rt_inf (x : Z G) : (P ⊓ Q).rt x = P.rt x ⊓ Q.rt x := rfl

lemma ltv_mono {P Q : Profile G} (h : P ≤ Q) (x : Z G) : P.ltv x ≤ Q.ltv x :=
  fun _ => h _

@[simp] lemma ltv_one : P.ltv 1 = P := by ext; simp

lemma ltv_ltv (x y : Z G) : (P.ltv x).ltv y = P.ltv (y * x) := by
  ext; simp [mul_assoc]

@[simp] lemma ltv_inv_cancel (x : Z G) : (P.ltv x).ltv x⁻¹ = P := by simp [ltv_ltv]

@[simp] lemma ltv_inv_cancel' (x : Z G) : (P.ltv x⁻¹).ltv x = P := by simp [ltv_ltv]

@[simp] lemma ltv_le_ltv (x : Z G) : P.ltv x ≤ Q.ltv x ↔ P ≤ Q :=
  ⟨fun h => by simpa using ltv_mono h x⁻¹, (fun h => ltv_mono h x)⟩

@[simp] lemma ltv_zero (x : Z G) : (0 : Profile G).ltv x = 0 := rfl

lemma ltv_add (x : Z G) : (P + Q).ltv x = P.ltv x + Q.ltv x := rfl

lemma ltv_sub (x : Z G) : (P - Q).ltv x = P.ltv x - Q.ltv x := rfl

lemma ltv_sup (x : Z G) : (P ⊔ Q).ltv x = P.ltv x ⊔ Q.ltv x := rfl

lemma ltv_inf (x : Z G) : (P ⊓ Q).ltv x = P.ltv x ⊓ Q.ltv x := rfl

lemma rev_mono {P Q : Profile G} (h : P ≤ Q) : P.rev ≤ Q.rev :=
  fun z => mul_le_mul_of_nonneg_left (h _) z⁻¹.R_pos.le

@[simp] lemma rev_le_rev : P.rev ≤ Q.rev ↔ P ≤ Q :=
  ⟨fun h => by simpa using rev_mono h, rev_mono⟩

/-- Reversal as order isomorphism. -/
def revOrderIso : Profile G ≃o Profile G where
  toFun := rev
  invFun := rev
  left_inv := rev_rev
  right_inv := rev_rev
  map_rel_iff' := rev_le_rev _ _

lemma rev_sup : (P ⊔ Q).rev = P.rev ⊔ Q.rev := map_sup revOrderIso _ _

lemma rev_inf : (P ⊓ Q).rev = P.rev ⊓ Q.rev := map_inf revOrderIso _ _

lemma rev_sub : (P - Q).rev = P.rev - Q.rev := by
  ext z
  rw [rev_apply, sub_apply, sub_apply, rev_apply, rev_apply,
    mul_max_of_nonneg _ _ z⁻¹.R_pos.le, mul_sub, mul_zero]

@[simp] lemma rev_inv (x : Z G) : P.rev x⁻¹ = x.R * P x := by
  rw [rev_apply, inv_inv]

lemma rev_pos : 0 < P.rev z ↔ 0 < P z⁻¹ :=
  mul_pos_iff_of_pos_left z⁻¹.R_pos

lemma rev_scale (c : ℝ) : (P.scale c).rev = P.rev.scale c :=
  ext fun _ => mul_left_comm ..

lemma rt_scale (c : ℝ) (x : Z G) : (P.scale c).rt x = (P.rt x).scale c := rfl

lemma ltv_scale (c : ℝ) (x : Z G) : (P.scale c).ltv x = (P.ltv x).scale c := rfl

lemma rt_ltv (x y : Z G) : (P.ltv x).rt y = (P.rt y).ltv x := by ext; simp [mul_assoc]

lemma rev_rt (x : Z G) : (P.rt x).rev = (P.rev.ltv x⁻¹).scale x.R := by
  ext z
  rw [rev_apply, rt_apply, scale_apply_of_nonneg _ x.R_pos.le,
    ltv_apply, rev_apply, inv_inv, mul_inv_rev, Z.R_mul, Z.R_inv x,
    ← mul_assoc, mul_left_comm x.R, mul_inv_cancel₀ x.R_ne_zero, mul_one]

lemma rev_ltv (x : Z G) : (P.ltv x).rev = (P.rev.rt x⁻¹).scale x.R := by
  ext z
  rw [rev_apply, ltv_apply, scale_apply_of_nonneg _ x.R_pos.le,
    rt_apply, rev_apply, inv_inv, mul_inv_rev, Z.R_mul, Z.R_inv x,
    ← mul_assoc, mul_inv_cancel_left₀ x.R_ne_zero]

/-! ### Pieces and steps -/

lemma piece_le : P.piece S ≤ P := by
  by_cases h : MeasurableSet S
  · intro x
    rw [piece_apply _ h]
    exact indicator_le_self' (fun y _ => P.nonneg y) x
  · rw [piece, dite_eq_right h]; exact zero_le

lemma piece_apply_of_mem (h : MeasurableSet S) (hz : z ∈ S) : P.piece S z = P z := by
  rw [piece_apply _ h, indicator_of_mem hz]

lemma piece_apply_of_notMem (hz : z ∉ S) : P.piece S z = 0 := by
  by_cases h : MeasurableSet S
  · rw [piece_apply _ h, indicator_of_notMem hz]
  · rw [piece, dite_eq_right h, zero_apply]

lemma support_piece (h : MeasurableSet S) : (P.piece S).support = S ∩ P.support := by
  ext x; by_cases hx : x ∈ S <;> simp [piece_apply _ h, hx]

lemma piece_add_piece_compl (h : MeasurableSet S) : P.piece S + P.piece Sᶜ = P := by
  ext x; by_cases hx : x ∈ S <;> simp [piece_apply _ h, piece_apply _ h.compl, hx]

lemma step_apply_of_mem (hm : MeasurableSet S) (hs : Bornology.IsBounded S)
    (hb : 0 ≤ b) (hz : z ∈ S) : step S b z = b := by
  rw [step_apply_of_nonneg hm hs hb, indicator_of_mem hz]

lemma step_apply_of_notMem (hz : z ∉ S) (b : ℝ) : step S b z = 0 := by
  by_cases h : MeasurableSet S ∧ Bornology.IsBounded S
  · rw [step_apply h.1 h.2, indicator_of_notMem hz]
  · rw [step, dite_eq_right h, zero_apply]

lemma step_apply_le (hb : 0 ≤ b) (S : Set (Z G)) (z : Z G) : step S b z ≤ b := by
  by_cases h : MeasurableSet S ∧ Bornology.IsBounded S
  · rw [step_apply_of_nonneg h.1 h.2 hb]
    exact indicator_le_self' (fun _ _ => hb) z
  · rw [step, dite_eq_right h, zero_apply]; exact hb

lemma support_step_subset : (step S b).support ⊆ S :=
  fun _ hz => by_contra fun hz' => hz (step_apply_of_notMem hz' _)

lemma support_step (hm : MeasurableSet S) (hs : Bornology.IsBounded S)
    (hb : 0 < b) : (step S b).support = S :=
  support_step_subset.antisymm fun z hz => by rw [mem_support, step_apply_of_mem hm hs hb.le hz]; exact hb

@[simp] lemma step_zero : step S 0 = 0 :=
  le_antisymm (step_apply_le le_rfl _) zero_le

lemma le_step (hm : MeasurableSet S) (hs : Bornology.IsBounded S) (hsupp : P.support ⊆ S)
    (hb : ∀ z, P z ≤ b) : P ≤ step S b := by
  intro z
  by_cases hz : z ∈ P.support
  · rw [step_apply_of_mem hm hs ((P.nonneg z).trans (hb z)) (hsupp hz)]
    exact hb z
  · rw [P.eq_zero_of_notMem_support hz]
    exact (step S b).nonneg z

lemma step_le (h : ∀ z ∈ S, b ≤ P z) : step S b ≤ P := by
  by_cases hs : MeasurableSet S ∧ Bornology.IsBounded S
  · intro z
    rw [step_apply hs.1 hs.2]
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz]; exact max_le (P.nonneg z) (h z hz)
    · rw [indicator_of_notMem hz]; exact P.nonneg z
  · rw [step, dite_eq_right hs]; exact zero_le

/-! ### Thinness -/

namespace ThinAt
variable {P Q : Profile G}

lemma height_le (h : P.ThinAt z b) : P.height ≤ b := P.height_le_iff.mpr h.le

lemma nonneg (h : P.ThinAt z b) : 0 ≤ b := P.height_nonneg.trans h.height_le

lemma support_subset (h : P.ThinAt z b) :
    P.support ⊆ Metric.closedBall z b := fun _ hx => h.dist_le (P.mem_support.mp hx)

lemma of_le (h : P.ThinAt z b) (hle : Q ≤ P) : Q.ThinAt z b :=
  ⟨fun x => (hle x).trans (h.le x), fun {_} hx => h.dist_le (hx.trans_le (hle _))⟩

lemma mono (h : P.ThinAt z a) (hle : a ≤ b) : P.ThinAt z b :=
  ⟨fun x => (h.le x).trans hle, fun hx => (h.dist_le hx).trans hle⟩

lemma rt (h : P.ThinAt z b) (x : Z G) : (P.rt x).ThinAt (z * x) b := by
  refine ⟨fun _ => h.le _, ?_⟩
  intro y hy
  rw [rt_apply] at hy
  rw [← dist_mul_right _ _ x⁻¹, mul_inv_cancel_right]
  exact h.dist_le hy

end ThinAt

/-! ### Lower semicontinuity -/

@[simp] lemma lsc_zero : (0 : Profile G).Lsc := lowerSemicontinuous_const

lemma lsc_step (ho : IsOpen S) (b : ℝ) : (step S b).Lsc := by
  by_cases hs : Bornology.IsBounded S
  · rw [step, dite_eq_left (And.intro ho.measurableSet hs)]
    exact ho.lowerSemicontinuous_indicator (le_max_left ..)
  · rw [step, dite_eq_right (fun h => hs h.2)]
    exact lsc_zero

namespace Lsc
variable {P Q : Profile G}

lemma lowerSemicontinuous (h : P.Lsc) : LowerSemicontinuous P := h

lemma isOpen_support (h : P.Lsc) : IsOpen P.support := by
  have hS : P.support = P.toFun ⁻¹' Ioi 0 := Set.ext fun _ => P.mem_support
  rw [hS]
  exact h.lowerSemicontinuous.isOpen_preimage _

lemma add (h : P.Lsc) (g : Q.Lsc) : (P + Q).Lsc := h.lowerSemicontinuous.add g
lemma sup (h : P.Lsc) (g : Q.Lsc) : (P ⊔ Q).Lsc := h.lowerSemicontinuous.sup g
lemma inf (h : P.Lsc) (g : Q.Lsc) : (P ⊓ Q).Lsc := h.lowerSemicontinuous.inf g

lemma pull (h : P.Lsc) (e : Z G ≃ₜ Z G) : (P.pull e).Lsc :=
  h.lowerSemicontinuous.comp e.continuous

lemma weight (h : P.Lsc) {w : Z G → ℝ} (hw : Continuous w) (h0 : ∀ x, 0 ≤ w x) :
    (P.weight w hw h0).Lsc := by
  intro x b hb
  change b < w x * P x at hb
  rcases (h0 x).eq_or_lt with he | he
  · rw [← he, zero_mul] at hb
    exact Eventually.of_forall fun y => hb.trans_le ((P.weight w hw h0).nonneg y)
  obtain ⟨c, hbc, hc⟩ := exists_between ((div_lt_iff₀' he).mpr hb)
  have he' : ∀ᶠ y in 𝓝 x, b < w y * c :=
    (hw.mul continuous_const).continuousAt.eventually
      (lt_mem_nhds ((div_lt_iff₀' he).mp hbc))
  filter_upwards [h x c hc, he'] with y hy hy'
  exact hy'.trans_le (mul_le_mul_of_nonneg_left (le_of_lt hy) (h0 y))

lemma scale (h : P.Lsc) (c : ℝ) : (P.scale c).Lsc := h.weight _ _
lemma rt (h : P.Lsc) (x : Z G) : (P.rt x).Lsc := h.pull _
lemma ltv (h : P.Lsc) (x : Z G) : (P.ltv x).Lsc := h.pull _
lemma rev (h : P.Lsc) : P.rev.Lsc := (h.weight _ _).pull _

end Lsc

lemma lsc_finset_sup {s : Finset ι} {f : ι → Profile G} (h : ∀ i ∈ s, (f i).Lsc) :
    (s.sup f).Lsc :=
  Finset.sup_induction (p := Lsc) lsc_zero (fun _ h _ => h.sup) h

end OAI.NumberTheory.BSD.RADCOM.Profile
