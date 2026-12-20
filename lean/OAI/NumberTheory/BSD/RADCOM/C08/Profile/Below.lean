module

public import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Basic
public import OAI.NumberTheory.BSD.RADCOM.C07.E.Intensity

/-! Compact containment of profiles. -/

@[expose] public section
open Set Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.RADCOM.Profile

variable {G : QGroup} {P Q R S : Profile G}


/-- Open strict hypograph allowing negative heights. -/
lemma Lsc.isOpen_under (h : P.Lsc) :
    IsOpen {p : Z G × ℝ | p.2 < P p.1} := by
  rw [isOpen_iff_mem_nhds]
  rintro p (hp : p.2 < P p.1)
  obtain ⟨t, hp, hq⟩ := exists_between hp
  filter_upwards [continuous_snd.continuousAt.eventually (gt_mem_nhds hp),
    continuous_fst.continuousAt.eventually (h p.1 t hq)]
    with q h₁ h₂
  exact h₁.trans h₂

lemma mk_mem_closure_hypo {x : Z G} (h : 0 < P x) :
    (x, P x) ∈ closure P.hypo := by
  have H : MapsTo (Prod.mk x) (Ico (0 : ℝ) (P x)) P.hypo := fun _ hp => hp
  apply H.closure (by fun_prop)
  rw [closure_Ico h.ne]
  exact ⟨h.le, le_rfl⟩

lemma nonneg_of_mem_closure_hypo {p : Z G × ℝ} (hp : p ∈ closure P.hypo) :
    0 ≤ p.2 :=
  (isClosed_le continuous_const continuous_snd).closure_subset
    (closure_mono (t := {q | 0 ≤ q.2}) (fun _ h => h.1) hp)

lemma hypo_subset_iff : P.hypo ⊆ Q.hypo ↔ P ≤ Q := by
  refine ⟨fun h x => le_of_not_gt fun hlt => ?_, fun h => hypo_mono h⟩
  exact lt_irrefl (Q x) (h (a := (x, Q x)) ⟨Q.nonneg x, hlt⟩).2

@[simp] lemma zero_compactlyBelow (P : Profile G) : 0 ≪ₚ P := by
  simp [CompactlyBelow]

namespace CompactlyBelow

lemma le (h : P ≪ₚ Q) : P ≤ Q := hypo_subset_iff.mp (subset_closure.trans h)

lemma eval_lt (h : P ≪ₚ Q) {x : Z G} (hx : 0 < P x) : P x < Q x :=
  (h (mk_mem_closure_hypo hx)).2

lemma of_le_left (h : P ≪ₚ Q) (hle : R ≤ P) : R ≪ₚ Q :=
  (closure_mono (hypo_mono hle)).trans h

lemma trans_le (h : P ≪ₚ Q) (hle : Q ≤ R) : P ≪ₚ R :=
  Set.Subset.trans h (hypo_mono hle)

lemma trans (h : P ≪ₚ Q) (h' : Q ≪ₚ R) : P ≪ₚ R := h.trans_le h'.le

lemma sup_left (h : P ≪ₚ R) (h' : Q ≪ₚ R) : P ⊔ Q ≪ₚ R := by
  rw [CompactlyBelow, hypo_sup, closure_union]
  exact union_subset h h'

lemma inf_right (h : P ≪ₚ Q) (h' : P ≪ₚ R) : P ≪ₚ Q ⊓ R := by
  rw [CompactlyBelow, hypo_inf]
  exact subset_inter h h'

lemma sup (h : P ≪ₚ Q) (h' : R ≪ₚ S) : P ⊔ R ≪ₚ Q ⊔ S :=
  (h.trans_le le_sup_left).sup_left (h'.trans_le le_sup_right)

lemma inf (h : P ≪ₚ Q) (h' : R ≪ₚ S) : P ⊓ R ≪ₚ Q ⊓ S :=
  (h.of_le_left inf_le_left).inf_right (h'.of_le_left inf_le_right)

lemma slack (h : P ≪ₚ Q) (hl : Q.Lsc) :
    ∃ δ > 0, ∀ ⦃x y⦄, 0 < P x → dist x y ≤ δ → P x + δ ≤ Q y := by
  obtain ⟨δ, hd, hd'⟩ :=
    P.isCompact_closure_hypo.exists_cthickening_subset_open hl.isOpen_under (fun _ hp => (h hp).2)
  refine ⟨δ, hd, fun x y hx hxy => le_of_lt ?_⟩
  have he : dist (y, P x + δ) (x, P x) ≤ δ := by
    simpa only [Prod.dist_eq, dist_comm y x, max_le_iff, Real.dist_eq,
      add_sub_cancel_left, abs_of_pos hd] using And.intro hxy (le_refl δ)
  exact hd' (Metric.mem_cthickening_of_dist_le _ _ _ _ (mk_mem_closure_hypo hx) he)

lemma of_slack {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ ⦃x y⦄, 0 < P x → dist x y ≤ δ → P x + δ ≤ Q y) :
    P ≪ₚ Q := by
  intro p hp
  refine ⟨nonneg_of_mem_closure_hypo hp, ?_⟩
  obtain ⟨q, hq, hpq⟩ := Metric.mem_closure_iff.mp hp δ hδ
  rw [Prod.dist_eq, max_lt_iff] at hpq
  have hi := h (x := q.1) (y := p.1) (hq.1.trans_lt hq.2) (by rw [dist_comm]; exact hpq.1.le)
  have hj := hq.2
  have hk := (Real.dist_eq _ _ ▸ hpq.2 : |p.2 - q.2| < δ)
  linarith [le_abs_self (p.2 - q.2)]

lemma pull (h : P ≪ₚ Q) (e : Z G ≃ₜ Z G) : P.pull e ≪ₚ Q.pull e := by
  let f (p : Z G × ℝ) := (e p.1, p.2)
  have hf : MapsTo f (P.pull e).hypo P.hypo := fun _ hp => hp
  intro _ hp
  exact h (hf.closure (by unfold f; fun_prop) hp)

lemma rt (h : P ≪ₚ Q) (x : Z G) : P.rt x ≪ₚ Q.rt x := h.pull _

lemma ltv (h : P ≪ₚ Q) (x : Z G) : P.ltv x ≪ₚ Q.ltv x := h.pull _

lemma weight (h : P ≪ₚ Q) (w : Z G → ℝ) (hw : Continuous w) (h0 : ∀ x, 0 < w x) :
    P.weight w hw (fun x => (h0 x).le) ≪ₚ Q.weight w hw (fun x => (h0 x).le) := by
  let f (p : Z G × ℝ) := (p.1, p.2 / w p.1)
  have hc : Continuous f :=
    continuous_fst.prodMk (continuous_snd.div (hw.comp continuous_fst) (fun _ => (h0 _).ne'))
  have he (P : Profile G) (p : Z G × ℝ) :
      p ∈ (P.weight w hw (fun x => (h0 x).le)).hypo ↔ f p ∈ P.hypo := by
    change 0 ≤ _ ∧ _ < w p.1 * P p.1 ↔ 0 ≤ _ / _ ∧ _ / _ < _
    rw [le_div_iff₀ (h0 _), zero_mul, div_lt_iff₀' (h0 _)]
  have hf : MapsTo f (P.weight w hw (fun x => (h0 x).le)).hypo P.hypo := fun _ => (he _ _).mp
  intro _ hp
  exact (he _ _).mpr (h (hf.closure hc hp))

lemma rev (h : P ≪ₚ Q) : P.rev ≪ₚ Q.rev :=
  (h.weight _ Z.continuous_R (fun x => x.R_pos)).pull _

lemma scale (h : P ≪ₚ Q) (c : ℝ) : P.scale c ≪ₚ Q.scale c := by
  by_cases hc : 0 < c
  · exact h.weight _ continuous_const (fun _ => hc.trans_le (le_max_right ..))
  · have he : P.scale c = 0 := by ext; simp [scale_apply, max_eq_left (not_lt.mp hc)]
    simp [he]

lemma finset_sup_left {ι : Type*} {s : Finset ι} {f : ι → Profile G}
    (h : ∀ i ∈ s, f i ≪ₚ P) : s.sup f ≪ₚ P := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty]; exact zero_compactlyBelow _
  | @insert a s ha ih =>
    rw [Finset.sup_insert]
    exact (h a (by simp)).sup_left (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Also get additive slack after multiplying by frequency (of either point). -/
lemma freq_slack (h : P ≪ₚ Q) (hl : Q.Lsc) :
    ∃ δ > 0, ∀ ⦃x y⦄, 0 < P x → dist x y ≤ δ →
      x.R * P x + δ ≤ x.R * Q y ∧ y.R * P x + δ ≤ y.R * Q y := by
  obtain ⟨r, hr, hr'⟩ := Q.isCompact_closure_support.exists_forall_le'
    Z.continuous_R.continuousOn (fun z _ => z.R_pos)
  obtain ⟨δ, hd, hd'⟩ := h.slack hl
  refine ⟨min δ (r * δ), lt_min hd (mul_pos hr hd), fun x y hx hxy => ?_⟩
  have hi := hd' hx (hxy.trans (min_le_left ..))
  have hx' := hx.trans_le (h.le x)
  have hy' : 0 < Q y := (add_pos hx hd).trans_le hi
  have aux (z : Z G) (hz : 0 < Q z) :
      z.R * P x + min δ (r*δ) ≤ z.R * Q y := by
    calc
      _ ≤ z.R * P x + z.R * δ := by
        gcongr
        exact (min_le_right ..).trans (mul_le_mul_of_nonneg_right
          (hr' z (subset_closure (Q.mem_support.mpr hz))) hd.le)
      _ = z.R * (P x + δ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hi z.R_pos.le
  exact ⟨aux _ hx', aux _ hy'⟩

end CompactlyBelow

namespace Rect

lemma rev (h : P.Rect R S) : P.rev.Rect S R := by
  intro x y hx hy
  have hxy := h hy hx
  rw [add_comm, show y * x⁻¹ = (x * y⁻¹)⁻¹ by simp, rev_inv,
    ← mul_assoc, Z.R_mul, Z.R_inv]
  rwa [show y.R * (x.R * y.R⁻¹) = x.R by rw [mul_left_comm,
    mul_inv_cancel₀ y.R_ne_zero, mul_one]]

lemma rt (h : P.Rect R S) (z : Z G) : P.Rect (R.rt z) (S.rt z) := by
  intro x y hx hy
  suffices x.R * z⁻¹.R * R.rt z x + y.R * z⁻¹.R * S.rt z y
      ≤ y.R * z⁻¹.R * P (y * x⁻¹) by
    apply le_of_mul_le_mul_left _ z⁻¹.R_pos
    convert this using 1 <;> first | rfl | ring
  rw [← Z.R_mul, ← Z.R_mul, show y * x⁻¹ = (y*z⁻¹) * (x*z⁻¹)⁻¹ by group]
  exact h hx hy

lemma mono (h : P.Rect R S) (hle : P ≤ Q) : Q.Rect R S :=
  fun {_ y} hx hy => (h hx hy).trans (mul_le_mul_of_nonneg_left (hle _) y.R_pos.le)

end Rect

lemma CompactlyBelow.thin_rect (h : Q ≪ₚ P) (hl : P.Lsc) :
    ∃ δ > 0, ∀ ⦃z : Z G⦄ ⦃F : Profile G⦄, F.ThinAt z δ → P.Rect F (Q.rt z) := by
  obtain ⟨δ, hd, hd'⟩ := h.freq_slack hl
  refine ⟨δ, hd, fun z F hF x y hx hy => ?_⟩
  have hdxy : dist (y*z⁻¹) (y*x⁻¹) ≤ δ := by
    rw [dist_mul_left, dist_inv_inv, dist_comm]
    exact hF.dist_le hx
  have hi :=
    (hd' (x := y*z⁻¹) (y := y*x⁻¹) hy hdxy).2
  have he : x.R * (y*x⁻¹).R = y.R := by
    rw [Z.R_mul, Z.R_inv, mul_left_comm, mul_inv_cancel₀ x.R_ne_zero, mul_one]
  have hh := mul_le_mul_of_nonneg_left hi x.R_pos.le
  rw [mul_add, ← mul_assoc, he, ← mul_assoc, he] at hh
  rw [rt_apply, add_comm]
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hF.le _) x.R_pos.le)) hh

end OAI.NumberTheory.BSD.RADCOM.Profile
