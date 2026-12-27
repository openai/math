module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Body.Charge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Body.Clip


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Body
open H2 CAT SharedCat P2

variable {X : Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {V : Type} {wt : V → ℝ}
variable (A : Body X wt)

open _root_.Filter Filter Topology

variable [CompleteSpace X] (v : V) {x y c : X}
variable {z d : Score X} {L B : ℝ}

/-- Clamped to [0,B] on the c-window; zero elsewhere. -/
def clamp (B : ℝ) (c : X) (z : Score X) :=
  (z ⊔ 0) ⊓ (Score.ind c).scale B

lemma clamp_nonneg (B) (c : X) (z) : 0 ≤ clamp B c z :=
  le_inf le_sup_right (by simpa using Score.scale_mono B (Score.ind_nonneg c))

lemma clamp_le (hB : 0 ≤ B) (c : X) (z) : clamp B c z ≤ Score.const B :=
  ((Score.le_scale_ind_iff hB ..).mp (show clamp B c z ≤ _ from inf_le_right)).1

/-- With z in [-L,L], shifted onto [0,2L], lowering to the c-window. -/
private def low (B L : ℝ) (c : X) (z : Score X) :=
  z.shift L ⊓ (Score.ind c).scale (L+B)

/-- Raising that window to L. -/
private def raise (B L : ℝ) (c : X) (z : Score X) :=
  low B L c z ⊔ (Score.ind c).scale L

/-- Raw specialization of the clamped reference. -/
def lamp (B : ℝ) (c : X) (z : Score X) :=
  A.spec v (clamp B c z)

private lemma extend_raise (hB : 0 ≤ B) (hL : 0 ≤ L) (c : X) (z) :
    raise B L c z ⊔ Score.const L = (clamp B c z).shift L := by
  refine Score.ext fun t => ?_
  simp only [raise, low, clamp, Score.level_sup, Score.level_inf,
    Score.level_shift, Score.scale_ind_level hB, Score.scale_ind_level hL,
    Score.scale_ind_level (add_nonneg hL hB), Score.level_zero, Score.level_const]
  simp only [sub_nonpos, show t-L ≤ B ↔ t ≤ L+B by constructor <;> intro _ <;> linarith]
  by_cases ht : t ≤ L
  · simp [ht]
  · have h0 : ¬ t ≤ 0 := by linarith
    simp [ht,h0]

private lemma low_l2 (hz : z.L2) (B L) (c) : (low B L c z).L2 :=
  (hz.shift _).inf ((Score.ind_L2 _).scale _)

private lemma raise_l2 (hz : z.L2) (B L) (c) : (raise B L c z).L2 :=
  (low_l2 hz ..).sup ((Score.ind_L2 _).scale _)

private lemma trace_raise (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hz : z.L2) (hz₀ : Score.const (-L) ≤ z) (c) :
    (raise B L c z).trace - (low B L c z).trace = -(z ⊓ 0).deg c := by
  rw [← add_sub_add_right_eq_sub (c := -L * size (⊤ : X)),
    ← Score.trace_shift (raise_l2 hz ..).l1, ← Score.trace_shift (low_l2 hz ..).l1,
    Score.trace_sub ((raise_l2 hz ..).l1.shift _) ((low_l2 hz ..).l1.shift _)]
  rw [Score.deg_layer (hz.l1.inf (by simp)), ← MeasureTheory.integral_neg]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [raise, low, Score.level_shift, Score.level_sup, Score.level_inf,
    Score.scale_ind_level (add_nonneg hL hB), Score.scale_ind_level hL, Score.level_zero,
    show t - -L - L = t by ring, show t - -L ≤ L ↔ t ≤ 0 by constructor <;> intro _ <;> linarith,
    sub_nonpos]
  by_cases h : t ≤ -L
  · simp [h, h.trans (neg_nonpos.mpr hL), Score.level_top_of_le hz₀ h]
  rw [_root_.ite_eq_right h, _root_.ite_eq_right h]
  by_cases ht : t ≤ 0
  · rw [_root_.ite_eq_left (show t - -L ≤ L + B by linarith)]
    simp [ht]
  · simp [ht]

lemma clamp_l2 (hB : 0 ≤ B) (c : X) (z) : (clamp B c z).L2 :=
  Score.Bounded.l2 ⟨_,_,clamp_nonneg _ _ _,clamp_le hB _ _⟩

lemma lamp_nonneg (hB : 0 ≤ B) (c) (z) : 0 ≤ A.lamp v B c z :=
  A.spec_nonneg v (clamp_l2 hB ..) (clamp_nonneg _ _ _)

lemma lamp_le (hB : 0 ≤ B) (c) (z) : A.lamp v B c z ≤ A.red v B c := by
  rw [lamp, ← A.spec_scale_ind]
  exact A.spec_mono v (clamp_l2 hB ..) ((Score.ind_L2 _).scale _) inf_le_right

private lemma raise_gap (hB : 0 ≤ B) (hL : 0 ≤ L) (hz : z.L2)
    (hz₀ : Score.const (-L) ≤ z) (c) :
    gap (A.spec v (raise B L c z)) (shift L (A.spec v z)) ≤ -(z ⊓ 0).deg c := by
  have k := low_l2 hz B L c
  have r := raise_l2 hz B L c
  rw [← A.spec_shift v hz]
  refine (gap_mono le_rfl (A.spec_mono v k (hz.shift _) inf_le_left)).trans ?_
  rw [gap_of_ge (A.spec_mono v k r le_sup_left),
    A.vol_spec v r, A.vol_spec v k, trace_raise hB hL hz hz₀]

private lemma shifted (hB : 0 ≤ B) (hL : 0 ≤ L) (hz : z.L2) (c) :
    shift L (A.lamp v B c z) = A.spec v (raise B L c z) ⊔ shift L 0 := by
  rw [lamp, ← A.spec_shift v (clamp_l2 hB ..), ← extend_raise hB hL,
    A.spec_sup_const v (raise_l2 hz ..)]

private lemma raise_upper (hB : 0 ≤ B) (hz : z.L2) (c) :
    A.spec v (raise B L c z) ≤ A.red v (L+B) c := by
  rw [← A.spec_scale_ind]
  refine A.spec_mono v (raise_l2 hz ..) ((Score.ind_L2 _).scale _) (sup_le inf_le_right ?_)
  rw [← A.score_χ, ← A.score_scale, ← A.score_scale, A.score_le]
  exact scale_mono_nonneg (A.χ_nonneg c) (le_add_of_nonneg_right hB)

private lemma joined_prefix (hB : 0 ≤ B) (hBL : B ≤ L) (hz : z.L2) (hd : d.L2) (c) :
    A.red v (L+L) c ⊓ shift L (A.lamp v B c z ⊔ A.lamp v B c d) =
      A.spec v (raise B L c z) ⊔ A.spec v (raise B L c d) := by
  have hL := hB.trans hBL
  have lo : A.red v L c ≤ A.spec v (raise B L c z) := by
    rw [← A.spec_scale_ind]
    exact A.spec_mono v ((Score.ind_L2 _).scale _) (raise_l2 hz ..) le_sup_right
  have hi := (sup_le (A.raise_upper v hB hz c) (A.raise_upper v hB hd c)).trans
    (A.red_duration v (add_le_add (le_refl L) hBL) _)
  rw [shift_sup,A.shifted v hB hL hz,A.shifted v hB hL hd,
    sup_sup_sup_comm, sup_idem, inf_comm,
    (((A.spec_near v _).sup (A.spec_near v _)).symm.trans (A.red_near v _ _)).modular hi,
    inf_comm,A.red_crop v hL (le_add_of_nonneg_right hL),sup_eq_left.mpr (lo.trans le_sup_left)]

private def inc (x y : X) (u : A.L v) :=
  (A.R v).J (A.χ y) u - (A.R v).J (A.χ x) u

omit [CompleteSpace X] in
private lemma inc_shift (x y) (u w : A.L v) (L) :
    A.inc v x y (shift L u) - A.inc v x y (shift L w) =
    A.inc v x y u - A.inc v x y w := by
  simp only [inc,Solar.J_shift_right]; ring

omit [CompleteSpace X] in
private lemma inc_gap (hxy : x ≤ y)
    {u w : A.L v} {T : ℝ} (hT : 0 ≤ T)
    (hu : 0 ≤ u) (hu' : u ≤ shift T 0)
    (hw : 0 ≤ w) (hw' : w ≤ shift T 0) :
    A.inc v x y u - A.inc v x y w ≤ gap (A.red v T y ⊓ u) w := by
  let r := A.red v T
  have h {z} (hn : 0 ≤ z) (hz : z ≤ shift T 0) :
      A.inc v x y z = gap (r y ⊓ z) (r x) := by
    rw [inc, A.J_χ v hT hn hz, A.J_χ v hT hn hz, gap_inf,
      inf_right_comm, inf_eq_right.mpr (A.red_mono v T hxy)]
  rw [h hu hu', h hw hw']
  apply (sub_le_iff_le_add.mpr (gap_triangle _ (r y ⊓ w) _)).trans
  rw [gap_inf,gap_inf, ← inf_assoc, inf_eq_left.mpr inf_le_left]

omit [CompleteSpace X] in
private lemma gap_join (u w t : A.L v) :
    gap (u ⊔ w) t ≤ gap u t + gap w t := by
  refine (gap_triangle _ (t ⊔ w) _).trans (add_le_add (gap_sup_le ..) ?_)
  rw [sup_comm,gap_sup_left]

private lemma cost_bd (hxy : x ≤ y) (hyc : y ≤ c) (hB : 0 ≤ B) (hBL : B ≤ L)
    (z₀ : Score.const (-L) ≤ z) (z₁ : z ≤ Score.const L)
    (d₀ : Score.const (-L) ≤ d) (d₁ : d ≤ Score.const L)
    (he : A.spec v z = A.spec v d) :
    A.inc v x y (A.lamp v B c z ⊔ A.lamp v B c d) - A.inc v x y (A.spec v z) ≤
      -(z ⊓ 0).deg c + -(d ⊓ 0).deg c := by
  have hz := Score.Bounded.l2 ⟨_,_,z₀,z₁⟩
  have hd := Score.Bounded.l2 ⟨_,_,d₀,d₁⟩
  have hL := hB.trans hBL
  have k := A.spec_mono v (.const _) hz z₀
  rw [A.spec_const] at k
  have j := (sup_le (A.lamp_le v hB c z) (A.lamp_le v hB c d)).trans
    ((A.red_duration v hBL c).trans (A.red_le v hL c))
  rw [← A.inc_shift v _ _ _ _ L]
  refine (A.inc_gap v hxy (add_nonneg hL hL) ?_ ?_ ?_ ?_).trans ?_
  · simpa using shift_mono hL
      ((A.lamp_nonneg v hB c z).trans (le_sup_left (b := A.lamp v B c d)))
  · simpa using shift_mono (le_refl L) j
  · simpa using shift_mono (le_refl L) k
  · simpa using shift_mono (le_refl L) (A.spec_le v hz z₁)
  · refine (gap_mono (inf_le_inf (A.red_mono v _ hyc) le_rfl) le_rfl).trans ?_
    rw [A.joined_prefix v hB hBL hz hd]
    refine (A.gap_join v ..).trans (add_le_add (A.raise_gap v hB hL hz z₀ c) ?_)
    rw [he]
    exact A.raise_gap v hB hL hd d₀ c

private lemma lamp_crop (hB : 0 ≤ B) (hBL : B ≤ L) (c) (a : A.C) :
    A.lamp v B c (A.score (crop 0 L a)) = A.lamp v B c (A.score a) := by
  rw [crop_inf_sup _ _ (hB.trans hBL),lamp,lamp]
  congr 1
  refine Score.ext fun t => ?_
  simp only [clamp,A.score_sup,A.score_inf,A.score_const,Score.level_inf,Score.level_sup,
    Score.level_const,Score.level_zero,Score.scale_ind_level hB]
  by_cases ht : t ≤ 0
  · simp [ht]
  by_cases hk : t ≤ B
  · simp [ht,hk,hk.trans hBL,show ¬t ≤ -L by linarith]
  · simp [ht,hk]

def oil (B : ℝ) (c : X) (z d : Score X) (x) :=
  (A.R v).J (A.χ x) (A.lamp v B c z ⊔ A.lamp v B c d)

lemma oil_vol (hB : 0 ≤ B) (c z d x) :
    A.oil v B c z d x = vol (A.red v B x ⊓ (A.lamp v B c z ⊔ A.lamp v B c d)) :=
  A.J_χ v hB ((A.lamp_nonneg v hB c z).trans le_sup_left)
    ((sup_le (A.lamp_le v hB c z) (A.lamp_le v hB c d)).trans (A.red_le v hB c)) _

theorem oil_cost (hxy : x ≤ y) (hyc : y ≤ c) (hB : 0 ≤ B)
    (hz : z.L2) (hd : d.L2) (he : A.spec v z = A.spec v d) :
    (A.oil v B c z d y - A.oil v B c z d x) - (A.charge₁ v y z - A.charge₁ v x z) ≤
      -(z ⊓ 0).deg c + -(d ⊓ 0).deg c := by
  obtain ⟨a,rfl⟩ := A.exists_score hz
  obtain ⟨b,rfl⟩ := A.exists_score hd
  have h₁ : Continuous (fun a => A.inc v x y (A.spec v (A.score a))) := by
    simp only [inc,A.spec_score]; fun_prop
  have h₂ : Continuous (fun a => -(A.score a ⊓ 0).deg c) := by
    simp only [← A.score_zero, ← A.score_inf, A.deg_score]
    fun_prop
  have ha := (near 0 a).tendsto_crop
  have hb := (near 0 b).tendsto_crop
  apply le_of_tendsto_of_tendsto
    (tendsto_const_nhds.sub ((h₁.tendsto a).comp ha))
    (((h₂.tendsto a).comp ha).add ((h₂.tendsto b).comp hb))
  filter_upwards [eventually_ge_atTop B] with L hBL
  have hL := hB.trans hBL
  rw [oil,oil, ← A.lamp_crop v hB hBL c a, ← A.lamp_crop v hB hBL c b]
  apply A.cost_bd v hxy hyc hB hBL
  · exact A.const_le_score.mpr (crop_bounds _ _ hL).1
  · exact A.score_le_const.mpr (crop_bounds _ _ hL).2
  · exact A.const_le_score.mpr (crop_bounds _ _ hL).1
  · exact A.score_le_const.mpr (crop_bounds _ _ hL).2
  · rw [A.spec_score,A.spec_score] at he
    simp only [A.spec_score,crop_inf_sup _ _ hL,Solar.map_sup_const,Solar.map_inf_const,he]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Body
