module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Chart.Localization
import OAI.NumberTheory.Langlands.BlochKato.TP.Bump

/-!
# Splitting rectangles

We prove the geometry interface via graph localization.
All shares can be chosen *strict* at shaved depth.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open scoped NNReal

open TimeGroup Topology

namespace Chart

variable {K : Type} [Group K]

def lag (z : PairBox K) := z.1.1 * z.2.1⁻¹
omit [Group K] in
def L (d : ℝ) (z : PairBox K) := z.1.2 - d
def R (d : ℝ) (z : PairBox K) := (z.2.2 - d) / scale (lag z)
def M (d : ℝ) (z : PairBox K) := max (L d z) (R d z)

omit [Group K] in
lemma L_lt (z : PairBox K) {d : ℝ} (hd : 0 < d) : L d z < L 0 z :=
  sub_lt_sub_left hd _

lemma R_lt (z : PairBox K) {d : ℝ} (hd : 0 < d) : R d z < R 0 z :=
  (div_lt_div_iff_of_pos_right (scale_pos _)).mpr (sub_lt_sub_left hd _)

lemma M_lt (z : PairBox K) {d : ℝ} (hd : 0 < d) : M d z < M 0 z :=
  max_lt_max (L_lt z hd) (R_lt z hd)

variable [TopologicalSpace K] [IsTopologicalGroup K]

@[fun_prop] lemma lag_cont : Continuous (lag (K := K)) := by unfold lag; fun_prop
omit [Group K] [IsTopologicalGroup K] in
@[fun_prop] lemma L_cont (d) : Continuous (L (K := K) d) := by unfold L; fun_prop
@[fun_prop] lemma R_cont (d) : Continuous (R (K := K) d) := by
  unfold R
  exact Continuous.div (by fun_prop) (continuous_scale.comp lag_cont) (fun _ ↦ scale_ne_zero _)
@[fun_prop] lemma M_cont (d) : Continuous (M (K := K) d) :=
  (L_cont d).max (R_cont d)

variable [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {X Y x y : Anchor K} {f g : TimeGroup K → ℝ} {d : ℝ} {z : PairBox K}

lemma M_nonneg (hz : z ∈ box X Y d) : 0 ≤ M d z :=
  (sub_nonneg.mpr (boxes _ hz).1).trans (le_max_left ..)

lemma M_le (hf : Continuous f) (h : TwinRect f X Y) (hd : 0 < d) :
    ∀ z ∈ box X Y d, M 0 z ≤ f (lag z) :=
  on_box (isClosed_le (M_cont _) (hf.comp lag_cont)) fun a b ha hb ↦ by
    obtain ⟨hx,hy⟩ := h.2.2 a b (hd.trans ha) (hd.trans hb)
    simpa [M,L,R,lag,div_le_iff₀' (scale_pos _)] using And.intro hx hy

lemma twin_smul (s : ℝ≥0) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ a b, 0 < x a → 0 < y b → 0 < s →
      ∃ l r, x a = l - d ∧ y b = r - d ∧
        s * M d ((a,l),(b,r)) ≤ f (a * b⁻¹)) :
    TwinRect f (s • x) (s • y) := by
  refine ⟨fun a ↦ mul_nonneg s.coe_nonneg (hx a), fun b ↦ mul_nonneg s.coe_nonneg (hy b),
    fun a b ha hb ↦ ?_⟩
  obtain ⟨l,r,el,er,hm⟩ := h a b (pos_of_mul_pos_right ha s.coe_nonneg)
    (pos_of_mul_pos_right hb s.coe_nonneg) (show 0 < (s:ℝ) from pos_of_mul_pos_left ha (hx _))
  change s * x a ≤ _ ∧ s * y b ≤ _
  rw [el, er, ← div_le_iff₀' (scale_pos _), mul_div_assoc]
  exact ⟨(mul_le_mul_of_nonneg_left (le_max_left ..) s.coe_nonneg).trans hm,
    (mul_le_mul_of_nonneg_left (le_max_right ..) s.coe_nonneg).trans hm⟩

lemma works_sup (hf : Continuous f) (h : M d z < f (lag z))
    {P : Anchor K → Anchor K → Prop} (hp : ∀ x y, TwinRect f x y → P x y) :
    ∃ U ∈ 𝓝 z, Works X Y P d U := by
  refine ⟨_, (isOpen_lt (M_cont d) (hf.comp lag_cont)).mem_nhds h, ?_⟩
  intro x y hx hy hk
  apply hp
  rw [← one_smul ℝ≥0 x, ← one_smul ℝ≥0 y]
  refine twin_smul (d := d) _ hx hy (fun a b ha hb _ ↦ ?_)
  obtain ⟨ex,ey,h⟩ := hk a b ha hb
  exact ⟨_,_,ex,ey, by rw [NNReal.coe_one, one_mul]; exact le_of_lt h⟩

lemma splits_sup [T2Space K] (hf : Continuous f) (hg : Continuous g)
    (h : TwinRect (f ⊔ g) X Y) :
    Splits X Y fun x y ↦ TwinRect f x y ∨ TwinRect g x y := by
  refine splits h.1 h.2.1 (fun d hd z hz ↦ ?_)
  rcases lt_max_iff.mp ((M_lt z hd).trans_le (M_le (hf.sup hg) h hd z hz)) with hfz | hgz
  · exact works_sup hf hfz (fun _ _ ↦ Or.inl)
  · exact works_sup hg hgz (fun _ _ ↦ Or.inr)

lemma proportions {a b m : ℝ} (hm : 0 ≤ m) (h : m < a + b) :
    ∃ s t : ℝ≥0, s + t = 1 ∧ (0 < s → s * m < a) ∧ (0 < t → t * m < b) := by
  rcases le_or_gt a 0 with ha | ha
  · exact ⟨0,1,by simp, by simp, fun _ ↦ by simp; linarith⟩
  rcases le_or_gt b 0 with hb | hb
  · exact ⟨1,0,by simp, fun _ ↦ by simp; linarith, by simp⟩
  have hh := hm.trans_lt h
  refine ⟨NNReal.mk (a/(a+b)) (by positivity), NNReal.mk (b/(a+b)) (by positivity), NNReal.eq ?_,
    fun _ ↦ ?_, fun _ ↦ ?_⟩
  · simp [← add_div, hh.ne']
  · rwa [NNReal.coe_mk, div_mul_eq_mul_div, div_lt_iff₀ hh, mul_lt_mul_iff_right₀ ha]
  · rwa [NNReal.coe_mk, div_mul_eq_mul_div, div_lt_iff₀ hh, mul_lt_mul_iff_right₀ hb]

omit [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
lemma nb_share {s : ℝ≥0} (hf : Continuous f)
    (h : 0 < s → s * M d z < f (lag z)) :
    {z | 0 < s → s * M d z < f (lag z)} ∈ 𝓝 z := by
  by_cases hs : 0 < s
  · simp only [hs, true_implies]
    exact (isOpen_lt (continuous_const.mul (M_cont d)) (hf.comp lag_cont)).mem_nhds (h hs)
  · simp [hs]

lemma splits_add [T2Space K] (hf : Continuous f) (hg : Continuous g)
    (h : TwinRect (f + g) X Y) :
    Splits X Y fun x y ↦ ∃ s t : ℝ≥0, s + t = 1 ∧
      TwinRect f (s • x) (s • y) ∧ TwinRect g (t • x) (t • y) := by
  refine splits h.1 h.2.1 (fun d hd z hz ↦ ?_)
  obtain ⟨s,t,e,hs,ht⟩ := proportions (M_nonneg hz)
    ((M_lt z hd).trans_le (M_le (hf.add hg) h hd z hz))
  refine ⟨_, Filter.inter_mem (nb_share hf hs) (nb_share hg ht), fun x y hx hy hk ↦
    ⟨_,_,e,twin_smul (d := d) _ hx hy ?_,twin_smul (d := d) _ hx hy ?_⟩⟩
  all_goals
    intro a b ha hb hs
    obtain ⟨ex,ey,h1,h2⟩ := hk a b ha hb
    refine ⟨_,_,ex,ey,?_⟩
  · exact (h1 hs).le
  · exact (h2 hs).le

lemma wedge {a b A B : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a < A) (k : b < B) :
    ∃ s t : ℝ≥0, 0 < s ∧ 0 < t ∧ s + t < 1 ∧ a < s * (A+B) ∧ b < t * (A+B) := by
  obtain ⟨c,hac,hc⟩ := exists_between h
  obtain ⟨d,hbd,hd⟩ := exists_between k
  have c0 := ha.trans_lt hac
  have d0 := hb.trans_lt hbd
  have p := add_pos (ha.trans_lt h) (hb.trans_lt k)
  refine ⟨⟨c/(A+B),by positivity⟩, ⟨d/(A+B),by positivity⟩, div_pos c0 p, div_pos d0 p,
    ?_, ?_, ?_⟩
  · change c/(A+B) + d/(A+B) < 1
    rw [← add_div, div_lt_one p]
    exact add_lt_add hc hd
  · exact hac.trans_eq (div_mul_cancel₀ _ p.ne').symm
  · exact hbd.trans_eq (div_mul_cancel₀ _ p.ne').symm

lemma splits_sumRect [T2Space K] (hx : 0 ≤ X) (hy : 0 ≤ Y) (h : SumRect f X Y) :
    Splits X Y fun x y ↦ ∃ (u v : Anchor K) (s t : ℝ≥0), TwinRect f u v ∧ s + t < 1 ∧
      x = s • u ∧ y = t • v := by
  refine splits hx hy (fun d hd z hz ↦ ?_)
  obtain ⟨hx,hy⟩ := boxes _ hz
  obtain ⟨s,t,hs,ht,he,hl,hr⟩ := wedge (sub_nonneg.mpr hx)
    (div_nonneg (sub_nonneg.mpr hy) (scale_pos _).le) (L_lt z hd) (R_lt z hd)
  have hc (s : ℝ≥0) : Continuous (fun z : PairBox K ↦ s * (L 0 z + R 0 z)) := by fun_prop
  refine ⟨_, Filter.inter_mem ((isOpen_lt (L_cont d) (hc s)).mem_nhds hl)
    ((isOpen_lt (R_cont d) (hc t)).mem_nhds hr), ?_⟩
  intro x y hx hy hk
  refine ⟨s⁻¹ • x,t⁻¹ • y,s,t,⟨fun a ↦ mul_nonneg (NNReal.coe_nonneg _) (hx _),
    fun b ↦ mul_nonneg (NNReal.coe_nonneg _) (hy _), fun a b ha hb ↦ ?_⟩, he,
    (smul_inv_smul₀ hs.ne' _).symm,(smul_inv_smul₀ ht.ne' _).symm⟩
  have ha : 0 < x a := pos_of_mul_pos_right ha (NNReal.coe_nonneg _)
  have hb : 0 < y b := pos_of_mul_pos_right hb (NNReal.coe_nonneg _)
  obtain ⟨ex,ey,hl,hr⟩ := hk a b ha hb
  have cost := h a b (by linarith) (by linarith)
  change ((s⁻¹ : ℝ≥0) : ℝ) * x a ≤ _ ∧ ((t⁻¹ : ℝ≥0) : ℝ) * y b ≤ _
  rw [NNReal.coe_inv, NNReal.coe_inv, ex, ey, ← div_le_iff₀' (scale_pos _), mul_div_assoc,
    inv_mul_le_iff₀ (show 0 < (s:ℝ) from hs), inv_mul_le_iff₀ (show 0 < (t:ℝ) from ht)]
  simp only [Set.mem_ofPred, L,R,lag,sub_zero] at hl hr
  exact ⟨hl.le.trans (mul_le_mul_of_nonneg_left cost s.coe_nonneg),
    hr.le.trans (mul_le_mul_of_nonneg_left cost t.coe_nonneg)⟩

end Chart

theorem haveEdgeGeometry : HaveEdgeGeometry where
  geom _ := {
    sumRect := Chart.splits_sumRect
    add := Chart.splits_add
    sup := Chart.splits_sup
    urysohn := gentle_urysohn
    urysohnAt := gentle_urysohnAt
    symmetric := gentle_symmetric
    symmetricAt := gentle_symmetricAt
  }

end OAI.NumberTheory.Langlands.BlochKato.TP
