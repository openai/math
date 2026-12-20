module

public import OAI.NumberTheory.BSD.C09.Wave.Profile
import Mathlib.Topology.MetricSpace.Thickening
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.Profile
open Filter Topology Set

variable {G : PhaseGroup}
variable {P P' Q Q' F F' H H' : Profile G} {t : ℝ}

/-- Uniform containment, equivalent to `closure P.hypo ⊆ Q.hypo` if `Q` is LSC. -/
def Inside (P Q : Profile G) : Prop :=
  ∃ δ > 0, ∀ x y, 0 < P x → dist y x ≤ δ → P x + δ ≤ Q y

@[simp] theorem zero_inside (Q : Profile G) : (0 : Profile G).Inside Q := by
  exact ⟨1, one_pos, by simp⟩

namespace Inside

theorem le (h : P.Inside Q) : P ≤ Q := by
  obtain ⟨δ,hδ,h⟩ := h
  intro x
  by_cases hx : 0 < P x
  · exact (le_add_of_nonneg_right hδ.le).trans (h x x hx (by simpa using hδ.le))
  · exact (not_lt.1 hx).trans (Q.nonneg x)

theorem mono (h : P.Inside Q) (hP : P' ≤ P) (hQ : Q ≤ Q') : P'.Inside Q' := by
  obtain ⟨δ,hδ,h⟩ := h
  refine ⟨δ,hδ,fun x y hx hy => ?_⟩
  exact (add_le_add_left (hP x) δ).trans ((h x y (hx.trans_le (hP x)) hy).trans (hQ y))

theorem trans (h : P.Inside Q) (k : Q.Inside F) : P.Inside F := h.mono le_rfl k.le

theorem sup_left (h : P.Inside Q) (k : P'.Inside Q) : (P ⊔ P').Inside Q := by
  obtain ⟨δ,hδ,h⟩ := h
  obtain ⟨ε,hε,k⟩ := k
  refine ⟨min δ ε, lt_min hδ hε, fun x y => ?_⟩
  change 0 < max (P x) (P' x) → _ → max (P x) (P' x) + _ ≤ _
  rcases le_total (P x) (P' x) with e|e
  · rw [max_eq_right e]
    intro hx hy
    cash [k x y hx (hy.trans (min_le_right ..))]
  · rw [max_eq_left e]
    intro hx hy
    cash [h x y hx (hy.trans (min_le_left ..))]

theorem inf_right (h : P.Inside Q) (k : P.Inside Q') : P.Inside (Q ⊓ Q') := by
  obtain ⟨δ,hδ,h⟩ := h
  obtain ⟨ε,hε,k⟩ := k
  refine ⟨min δ ε, lt_min hδ hε, fun x y hx hy => ?_⟩
  change _ ≤ min (Q y) (Q' y)
  cash [h x y hx (hy.trans (min_le_left ..)), k x y hx (hy.trans (min_le_right ..))]

theorem sup (h : P.Inside Q) (k : P'.Inside Q') : (P ⊔ P').Inside (Q ⊔ Q') :=
  (h.mono le_rfl le_sup_left).sup_left (k.mono le_rfl le_sup_right)

theorem inf (h : P.Inside Q) (k : P'.Inside Q') : (P ⊓ P').Inside (Q ⊓ Q') :=
  (h.mono inf_le_left le_rfl).inf_right (k.mono inf_le_right le_rfl)

theorem add (h : P.Inside Q) (k : P'.Inside Q') : (P+P').Inside (Q+Q') := by
  obtain ⟨δ,hδ,h⟩ := h
  obtain ⟨ε,hε,k⟩ := k
  refine ⟨min δ ε, lt_min hδ hε, fun x y hx hy => ?_⟩
  change 0 < P x + P' x at hx
  change P x + P' x + _ ≤ Q y + Q' y
  have hh : P x ≤ 0 ∨ P x + δ ≤ Q y :=
    (le_or_gt _ _).imp_right (fun e => h x y e (hy.trans (min_le_left ..)))
  have kk : P' x ≤ 0 ∨ P' x + ε ≤ Q' y :=
    (le_or_gt _ _).imp_right (fun e => k x y e (hy.trans (min_le_right ..)))
  cash [Q.nonneg y, Q'.nonneg y]

theorem tr (h : P.Inside Q) (z : Z G) : (P.tr z).Inside (Q.tr z) := by
  obtain ⟨δ,hδ,h⟩ := h
  exact ⟨δ,hδ,fun x y hx hy => h (x*z⁻¹) (y*z⁻¹) hx (by simpa using hy)⟩

theorem tl (h : P.Inside Q) (z : Z G) : (P.tl z).Inside (Q.tl z) := by
  obtain ⟨δ,hδ,h⟩ := h
  exact ⟨δ,hδ,fun x y hx hy => h (z⁻¹*x) (z⁻¹*y) hx (by simpa using hy)⟩

theorem smul (h : P.Inside Q) (t : ℝ) : (t • P).Inside (t • Q) := by
  obtain ⟨δ,hδ,h⟩ := h
  by_cases ht : t ≤ 0
  · have e : t • P = 0 := by ext x; simp [max_eq_right ht]
    simp [e]
  refine ⟨min δ (t*δ), by cash, fun x y hx hy => ?_⟩
  simp only [smul_apply] at hx ⊢
  have hx' : 0 < P x := by cash
  cash [h x y hx' (hy.trans (min_le_left ..))]

end Inside

/-- A compact set associated to a profile is the closure of this strict hypograph. -/
def hypo (P : Profile G) : Set (Z G × ℝ) :=
  {z | 0 ≤ z.2 ∧ z.2 < P z.1}

theorem hypoCompact (P : Profile G) : IsCompact (closure P.hypo) := by
  have sub : P.hypo ⊆ tsupport P ×ˢ Icc 0 P.height :=
    fun _ h => ⟨subset_tsupport _ (h.1.trans_lt h.2).ne', h.1, h.2.le.trans (P.le_height _)⟩
  have cp : IsCompact (tsupport P ×ˢ Icc 0 P.height) :=
    IsCompact.prod P.compact isCompact_Icc
  exact cp.of_isClosed_subset isClosed_closure (closure_minimal sub cp.isClosed)

theorem hypo_nonneg (P : Profile G) {z : Z G × ℝ} (h : z ∈ closure P.hypo) : 0 ≤ z.2 :=
  closure_minimal (t := {z : Z G × ℝ | 0 ≤ z.2}) (fun _ hz => hz.1)
    (isClosed_le continuous_const continuous_snd) h

theorem Lsc.open_strict (h : Q.Lsc) : IsOpen {z : Z G × ℝ | z.2 < Q z.1} := by
  simpa only [compl_ofPred, not_le] using
    ((lowerSemicontinuous_iff_isClosed_epigraph.mp h).isOpen_compl)

theorem Inside.closure_hypo (h : P.Inside Q) : closure P.hypo ⊆ Q.hypo := by
  obtain ⟨δ,hδ,h⟩ := h
  intro z hz
  obtain ⟨y,⟨h0,hy⟩,hd⟩ := Metric.mem_closure_iff.mp hz δ hδ
  refine ⟨P.hypo_nonneg hz, ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hd
  cash [h _ _ (h0.trans_lt hy) hd.1.le]

theorem inside_iff_closure_hypo (hQ : Q.Lsc) :
    P.Inside Q ↔ closure P.hypo ⊆ Q.hypo := by
  refine ⟨Inside.closure_hypo, fun h => ?_⟩
  obtain ⟨δ,hδ,k⟩ := P.hypoCompact.exists_thickening_subset_open hQ.open_strict
    (fun _ hz => (h hz).2)
  refine ⟨δ/3, by cash, fun x y hx hy => le_of_lt ?_⟩
  refine k (a := (y, P x + δ/3)) (Metric.mem_thickening_iff.mpr ?_)
  refine ⟨(x, max (P x - δ/3) 0), subset_closure ⟨le_max_right .., ?_⟩, ?_⟩
  · change max (P x - δ/3) 0 < P x
    cash
  · simp only [Prod.dist_eq]; cash

theorem Inside.eventually {A : ℕ → Profile G}
    (h : P.Inside Q) (hl : ∀ i, (A i).Lsc) (hm : Monotone A)
    (ht : ∀ x, Tendsto (fun i => A i x) atTop (𝓝 (Q x))) :
    ∀ᶠ i in atTop, P.Inside (A i) := by
  obtain ⟨i,hi⟩ := P.hypoCompact.elim_directed_cover _ (fun i => (hl i).open_strict)
    (fun z hz => mem_iUnion.mpr ((ht _).eventually_const_lt (h.closure_hypo hz).2).exists)
    (fun i j => ⟨max i j, fun _ hz => lt_of_lt_of_le hz (hm (le_max_left ..) _),
      fun _ hz => lt_of_lt_of_le hz (hm (le_max_right ..) _)⟩)
  filter_upwards [eventually_ge_atTop i] with j hj
  exact (inside_iff_closure_hypo (hl j)).mpr fun z hz =>
    ⟨P.hypo_nonneg hz, lt_of_lt_of_le (hi hz) (hm hj _)⟩

def Rect (P F H : Profile G) : Prop :=
  ∀ x y, 0 < F x → 0 < H y →
    x.freq * F x + y.freq * H y ≤ y.freq * P (y * x⁻¹)

namespace Rect

theorem mono (h : P.Rect F H) (hP : P ≤ P') (hF : F' ≤ F) (hH : H' ≤ H) :
    P'.Rect F' H' := by
  intro x y hx hy
  cash only [x.freq_pos, y.freq_pos, hF x, hH y, hP (y*x⁻¹),
    h x y (hx.trans_le (hF x)) (hy.trans_le (hH y))]

theorem tr (h : P.Rect F H) (z : Z G) : P.Rect (F.tr z) (H.tr z) := by
  intro x y
  rw [tr_apply, tr_apply]
  intro hx hy
  have e := h (x*z⁻¹) (y*z⁻¹) hx hy
  rw [show y*z⁻¹ * (x*z⁻¹)⁻¹ = y*x⁻¹ by simp [mul_assoc], Z.freq_mul, Z.freq_mul] at e
  cash only [(z⁻¹).freq_pos, e]

theorem star (h : P.Rect F H) : (star P).Rect H F := by
  intro y x hy hx
  rw [star_apply, mul_inv_rev, inv_inv, Z.freq_mul, Z.freq_inv]
  cash only [x.freq_pos, h x y hx hy]

end Rect

private theorem exists_freq_lower (P : Profile G) :
    ∃ c > 0, ∀ x, 0 < P x → c ≤ x.freq := by
  have cp : IsCompact (tsupport P) := P.compact
  rcases (tsupport P).eq_empty_or_nonempty with e | h
  · exact ⟨1, one_pos, fun x hx => False.elim (by
      have := subset_tsupport P hx.ne'
      simp [e] at this)⟩
  obtain ⟨x,_,hx⟩ := cp.exists_isMinOn h Z.continuous_freq.continuousOn
  exact ⟨_, x.freq_pos, fun y hy => hx (subset_tsupport P hy.ne')⟩

private theorem Inside.gap_aux (h : P.Inside Q) :
    ∃ ε > 0, ε ≤ 1 ∧ ∀ x y, 0 < P x → dist y x ≤ ε →
      (1+ε) * (x.freq * P x) + 2*ε ≤ x.freq * Q y := by
  obtain ⟨δ,hδ,h⟩ := h
  obtain ⟨c,hc,hP⟩ := exists_freq_lower P
  let ε := min (min δ 1) (min (δ*c/4) ((δ/2) / (P.height+1)))
  have hp : 0 < P.height+1 := by cash only [P.height_nonneg]
  have hε : 0 < ε := by unfold ε; positivity
  refine ⟨ε,hε,(min_le_left ..).trans (min_le_right ..),?_⟩
  intro x y hx hy
  have hd : ε ≤ δ := (min_le_left ..).trans (min_le_left ..)
  have h1 : ε ≤ δ*c/4 := (min_le_right ..).trans (min_le_left ..)
  have h2 : ε * (P.height+1) ≤ δ/2 :=
    (le_div_iff₀ hp).mp ((min_le_right ..).trans (min_le_right ..))
  have h3 : ε * P x ≤ δ/2 := by cash -zeta only [hε,h2,P.le_height x]
  cash -zeta only [hc,hδ,hP x hx,h1,h3,h x y hx (hy.trans hd)]

private theorem exists_freq_close {r : ℝ} (hr : 1 < r) :
    ∃ δ > 0, ∀ x : Z G, dist x 1 ≤ δ → x.freq ≤ r := by
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp
    ((Z.continuous_freq.tendsto (1 : Z G)).eventually_lt_const (by simpa using hr))
  exact ⟨δ/2, half_pos hδ, fun x hx => (h (hx.trans_lt (half_lt_self hδ))).le⟩

theorem Inside.star (h : P.Inside Q) : (star P).Inside (star Q) := by
  obtain ⟨ε,hε,hε',gap⟩ := h.gap_aux
  obtain ⟨δ,hδ,freq⟩ := exists_freq_close (G := G) (r := 1+ε) (by cash)
  refine ⟨min ε δ, lt_min hε hδ, fun x y => ?_⟩
  rw [star_apply, star_apply]
  intro hx hy
  have ex : 0 < P x⁻¹ := by cash [(x⁻¹).freq_pos]
  have g := gap x⁻¹ y⁻¹ ex (by simpa using hy.trans (min_le_left ..))
  have e : (x⁻¹).freq ≤ (1+ε) * (y⁻¹).freq := by
    have hz := freq (x⁻¹ * y) (by rw [← dist_mul_left x]; simpa using hy.trans (min_le_right ..))
    rw [Z.freq_mul] at hz
    rw [Z.freq_inv y]
    cash only [hz, y.freq_pos]
  cash only [g, e, Q.nonneg y⁻¹, hε, hε']

theorem Inside.rect (h : P.Inside Q) :
    ∃ ε > 0, ∀ {F : Profile G} {z}, F.Thin z ε → Q.Rect F (P.tr z) := by
  obtain ⟨ε,hε,_,gap⟩ := h.gap_aux
  obtain ⟨δ,hδ,freq⟩ := exists_freq_close (G := G) (r := 2) (by norm_num)
  refine ⟨min ε δ, lt_min hε hδ, fun {F z} hF x y => ?_⟩
  rw [tr_apply]
  intro hx hy
  have d := hF.dist hx
  have g := gap (y*z⁻¹) (y*x⁻¹) hy (by simpa using d.trans (min_le_left ..))
  have e : (x*z⁻¹).freq * F x ≤ 2*ε := by
    cash only [hx, (F.le_height x).trans hF.height,
      freq (x*z⁻¹) (by rw [← dist_mul_right _ _ z]; simpa using d.trans (min_le_right ..))]
  have b : (x*z⁻¹).freq * F x + (y*z⁻¹).freq * P (y*z⁻¹) ≤
      (y*z⁻¹).freq * Q (y*x⁻¹) := by
    cash only [e,g,(y*z⁻¹).freq_pos,hε,hy]
  rw [Z.freq_mul,Z.freq_mul] at b
  cash only [b,(z⁻¹).freq_pos]

theorem Inside.rect_cross (h : P.Inside Q) :
    ∃ ε > 0, ∀ {F : Profile G} {z}, F.Thin z ε →
      ∀ {H K : Profile G}, P.Rect H K →
        ∀ u v θ : Z G, 0 < H u → 0 < K v → 0 < F (u*θ) →
          (1+ε) * ((u*θ).freq * (H u + F (u*θ))) ≤
            (v*θ).freq * (Q.tr z (v*θ) - K v) := by
  obtain ⟨ε,hε,hε',gap⟩ := h.gap_aux
  refine ⟨ε,hε,fun {F z} hF {H K} hR u v θ hu hv hx => ?_⟩
  have ew : H u + (v*u⁻¹).freq * K v ≤ (v*u⁻¹).freq * P (v*u⁻¹) := by
    rw [Z.freq_mul, Z.freq_inv]
    cash only [hR _ _ hu hv, u.freq_pos]
  have fw := (v*u⁻¹).freq_pos
  have eq : v*θ = v*u⁻¹ * (u*θ) := by simp [mul_assoc]
  have g := gap (v*u⁻¹) (v*θ*z⁻¹) (by cash only [ew,fw,hu,hv]) (by
    rw [← dist_mul_right _ _ z, inv_mul_cancel_right, eq, dist_mul_left]; exact hF.dist hx)
  have ea : (1+ε) * (H u + F (u*θ)) ≤ (v*u⁻¹).freq * (Q (v*θ*z⁻¹) - K v) := by
    cash only [ew,fw,g,hv,hε,hε',(F.le_height (u*θ)).trans hF.height]
  have ef : (v*θ).freq = (v*u⁻¹).freq * (u*θ).freq := by rw [eq, Z.freq_mul]
  rw [ef,tr_apply]
  cash only [ea,(u*θ).freq_pos]

/-! ### Compact exhaustion by bumps -/

/-- Exhaustion by small bumps in a family closed under finite maxima. -/
theorem exhaust_of_bump (Good : Profile G → Prop)
    (lsc : ∀ B, Good B → B.Lsc) (zero : Good 0)
    (sup : ∀ B C, Good B → Good C → Good (B ⊔ C))
    (bump : ∀ x : Z G, ∀ s t ε : ℝ, 0 ≤ s → s < t → 0 < ε →
      ∃ B, Good B ∧ s < B x ∧ B.height ≤ t ∧ ∀ y, 0 < B y → dist y x < ε)
    (h : P.Lsc) :
    ∃ A : ℕ → Profile G, (∀ n, Good (A n)) ∧ (∀ n, (A n).Inside P) ∧
      Monotone A ∧ ∀ x, Tendsto (fun n => A n x) atTop (𝓝 (P x)) := by
  let I := {B : Profile G // Good B ∧ B.Inside P}
  have zeroIn : Good 0 ∧ (0 : Profile G).Inside P := ⟨zero, zero_inside _⟩
  have : Nonempty I := ⟨⟨0, zeroIn⟩⟩
  let U (i : I) := {z : Z G × ℝ | z.2 < i.val z.1}
  have cover : ∀ x t, t < P x → (x,t) ∈ ⋃ i, U i := by
    intro x t ht
    apply mem_iUnion.mpr
    rcases lt_or_ge t 0 with tn|tn
    · exact ⟨⟨0, zeroIn⟩, tn⟩
    obtain ⟨a,ha,ha'⟩ := exists_between ht
    obtain ⟨b,hb,hb'⟩ := exists_between ha'
    obtain ⟨ε,hε,k⟩ := Metric.eventually_nhds_iff.mp (h x _ hb')
    obtain ⟨B,hB,tB,hgt,loc⟩ := bump x t a (ε/2) tn ha (half_pos hε)
    have inc : B.Inside P := by
      refine ⟨min (ε/2) (b-a), by cash, fun y z hy hz => ?_⟩
      have d : dist z x < ε := by cash only [loc y hy, hz, dist_triangle z y x]
      cash only [show b < P z from k d, (B.le_height y).trans hgt]
    exact ⟨⟨B,hB,inc⟩, tB⟩
  obtain ⟨s,hs,he⟩ := TopologicalSpace.isOpen_iUnion_countable U
    (fun i => (lsc _ i.property.1).open_strict)
  obtain ⟨f,hf⟩ := countable_iff_exists_subset_range.mp hs
  let A : ℕ → Profile G :=
    Nat.rec (motive := fun _ => Profile G) 0 (fun n B => B ⊔ (f n).val)
  have hA (n) : Good (A n) ∧ (A n).Inside P := by
    induction n with
    | zero => exact zeroIn
    | succ n ih =>
      exact ⟨sup _ _ ih.1 (f n).property.1, ih.2.sup_left (f n).property.2⟩
  have m : Monotone A := monotone_nat_of_le_succ fun n => le_sup_left
  refine ⟨A, fun n => (hA n).1, fun n => (hA n).2, m, fun x => ?_⟩
  refine tendsto_order.2 ⟨fun t ht => ?_, fun _ ht =>
    .of_forall (fun n => lt_of_le_of_lt ((hA n).2.le x) ht)⟩
  obtain ⟨i,hi,hix⟩ := mem_iUnion₂.mp (he.symm ▸ cover x t ht)
  obtain ⟨n,rfl⟩ := hf hi
  filter_upwards [eventually_ge_atTop (n+1)] with k hk
  have e : (f n).val ≤ A (n+1) := le_sup_right
  exact lt_of_lt_of_le hix ((e.trans (m hk)) x)

theorem Lsc.exhaust (h : P.Lsc) :
    ∃ A : ℕ → Profile G, (∀ n, (A n).Lsc) ∧ (∀ n, (A n).Inside P) ∧
      Monotone A ∧ ∀ x, Tendsto (fun n => A n x) atTop (𝓝 (P x)) := by
  refine exhaust_of_bump Lsc (fun _ => id) lsc_zero (fun _ _ h₁ h₂ => h₁.sup h₂) ?_ h
  intro x s t ε hs hst hε
  have ht : 0 ≤ t := hs.trans hst.le
  refine ⟨box (Metric.ball x ε) t, lsc_box t Metric.isOpen_ball, ?_, ?_, ?_⟩
  · simpa [box_apply, measurableSet_ball, Metric.isBounded_ball, ht, hε]
  · refine ciSup_le fun y => ?_
    rw [box_apply _ _ measurableSet_ball Metric.isBounded_ball]
    by_cases hy : y ∈ Metric.ball x ε <;> simp [hy,ht]
  · intro y hy
    exact (box_on _ _ (Function.mem_support.mpr hy.ne'))

end OAI.NumberTheory.BSD.Profile
