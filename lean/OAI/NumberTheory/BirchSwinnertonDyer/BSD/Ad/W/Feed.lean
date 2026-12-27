module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.Bridge

/-!
# Sampling filter

The samples get dense and regular (`Shape`),
with disk radii r, through depth two, satisfying r²*(number of disks) → 0.
This is a countably generated filter (`feed`) through which both the
matched thin meshes and the cheap symmetric grids pass.

Also: invariance under isometries. Characterization of limit by certificates,
given one direction (each certificate is a lower bound).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
open MeasureTheory
open Set _root_.Filter Filter Metric RS CAT
open scoped Topology Real NNReal ENNReal ComplexConjugate


namespace W

variable {S : Type} [MetricSpace S] [Surface S]

def Fine (s : Sample S) (ε : ℝ) : Prop :=
  (∃ h ≤ ε, Shape s h) ∧ (∃ r : ℝ, Nat.card s.ι * r^2 ≤ ε ∧
    ∀ i z, ‖z‖ ≤ Real.exp 2 → dist ((s.H.hole i).map z) (s.center i) ≤ r)

lemma Fine.mono {s : Sample S} {ε δ : ℝ} (h : Fine s ε) (hle : ε ≤ δ) : Fine s δ := by
  obtain ⟨⟨_,he,hs⟩,_,hr,b⟩ := h
  exact ⟨⟨_,he.trans hle,hs⟩,_,hr.trans hle,b⟩

lemma Thin.fine {s : Sample S} {h : ℝ} (hs : Thin s h) : Fine s h := by
  refine ⟨⟨_,le_rfl,hs.toShape⟩,_,?_,hs.small⟩
  rw [show (h^11)^2=h^9*h^13 by ring, ← mul_assoc]
  exact (mul_le_of_le_one_left (pow_nonneg hs.pos.le _) hs.card).trans
    (by simpa using pow_le_pow_of_le_one hs.pos.le hs.lt.le (by decide : 1 ≤ 13))

variable (S)

lemma fine_basis : IsBasis (fun ε => 0 < ε) (fun ε => {s : Sample S | Fine s ε}) :=
  ⟨⟨_,zero_lt_one⟩, fun {_ _} ha hb =>
    ⟨_,lt_min ha hb, fun _ hs =>
      ⟨Fine.mono hs (min_le_left ..), Fine.mono hs (min_le_right ..)⟩⟩⟩

/-- Regular samples, vanishing scale and vanishing overhead. -/
def feed : Filter (Sample S) := (fine_basis S).filter

variable {S}

lemma feed_basis : (feed S).HasBasis (fun ε => 0 < ε) (fun ε => {s | Fine s ε}) :=
  (fine_basis S).hasBasis

lemma feed_fine {ε : ℝ} (hε : 0 < ε) : ∀ᶠ s in feed S, Fine s ε :=
  feed_basis.mem_of_mem hε

lemma feed_shape {p : Sample S → Prop}
    (h : ∀ᶠ t in tiny, ∀ s, Shape s t → p s) :
    ∀ᶠ s in feed S, p s := by
  obtain ⟨_,hε,hh⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp h
  filter_upwards [feed_fine hε]
  rintro _ ⟨⟨_,ht,hs⟩,-⟩
  exact hh ⟨hs.pos,ht⟩ _ hs

lemma feed_thin {p : Sample S → Prop} (h : ∀ᶠ s in feed S, p s) :
    ∀ᶠ t in tiny, ∀ s, Thin s t → p s := by
  obtain ⟨_,hε,h⟩ := feed_basis.mem_iff.mp h
  filter_upwards [tiny_Ioo hε] with _ ht s hs
  exact h (hs.fine.mono ht.2.le)

section
variable [GoodMetric S] [CompactSpace S] [Nonempty S]

lemma feed_seq : ∃ s, Tendsto s (atTop : Filter ℕ) (feed S) := by
  obtain ⟨_,hε,ht⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (Mesh.exists_thin S)
  obtain ⟨t,-,h,eq⟩ := exists_seq_strictAnti_tendsto' (mem_Ioi.mp hε)
  choose s hs using fun n => ht (Ioo_subset_Ioc_self (h n))
  refine ⟨s,feed_basis.tendsto_right_iff.mpr fun _ hδ => ?_⟩
  filter_upwards [eq.eventually (ge_mem_nhds hδ)] with n hn using (hs n).fine.mono hn

instance : (feed S).NeBot :=
  feed_seq.choose_spec.neBot

end

variable {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X]

/-! ## Surface motions -/

section
variable {T : Type} [MetricSpace T] [Surface T]

structure Motion (p : S → T) : Prop where
  iso : Isometry p
  surj : Function.Surjective p
  et : ∀ x, ÉtAt p x

lemma Motion.comp {R : Type} [MetricSpace R] [Surface R]
    {p : S → T} {q : R → S} (hp : Motion p) (hq : Motion q) :
    Motion (p ∘ q) :=
  ⟨hp.iso.comp hq.iso, hp.surj.comp hq.surj, fun x => (hp.et _).comp (hq.et x)⟩

variable [GoodMetric S] [CompactSpace S] [ConnectedSpace S]
variable [GoodMetric T] [CompactSpace T] [ConnectedSpace T]

/-- Any eventual cost test also holds after precomposition with an arbitrary motion,
which can depend on the sample. -/
lemma feed_motion {P : ℝ → Prop} {f : T → X}
    (h : ∀ᶠ t in feed T, P (t.cost f)) :
    ∀ᶠ s in feed S, ∀ p, Motion p → P (s.cost (f ∘ p)) := by
  obtain ⟨ε,hε,h⟩ := feed_basis.mem_iff.mp h
  filter_upwards [feed_fine hε] with s hs p hp
  obtain ⟨⟨_,hd,hs⟩,_,hr,b⟩ := hs
  let g (i) := (s.H.hole i).map
  let a (i) : Hole T := ⟨ÉtOn.patch (f:=p ∘ g i)
    (fun _ hx => (hp.et _).comp ((g i).étAt hx)) (g i).open_source
    (fun _ hx _ hy he => (g i).injOn hx hy (hp.iso.injective he)),
    (s.H.hole i).domain⟩
  have disk i : (a i).disk = p '' (s.H.hole i).disk :=
    (image_image p (g i) (closedBall 0 1)).symm
  let t : Sample T := ⟨s.ι, ⟨a, fun i j hij => by
    dsimp only
    rw [disk,disk,disjoint_image_iff hp.iso.injective]
    exact s.H.disjoint hij⟩⟩
  have e : s.cost (f ∘ p) = t.cost f := by
    rw [← one_mul (t.cost f)]
    refine j_cover s.H t.H p id 1 (fun _ _ => (hp.et _).holAt) ?_
      ⟨1,zero_lt_one,fun _ _ _ => rfl⟩ ?_ (f ∘ t.center)
    · intro x hx
      rw [t.H.mem_free]
      intro i hi
      exact s.H.mem_free.mp hx i ((hp.iso.injective.mem_set_image).mp ((disk i) ▸ hi))
    · intro _; rw [one_mul]; rfl
  rw [e]
  refine h (show Fine t ε from ⟨⟨_,hd,?_⟩,_,hr,?_⟩)
  · refine ⟨hs.pos,hs.lt,?_,⟨hs.room.domain,?_⟩,?_,?_⟩
    · rintro x
      obtain ⟨y,rfl⟩ := hp.surj x
      simpa only [show ∀ i, t.center i = p (s.center i) from fun _ => rfl, hp.iso.dist_eq]
        using hs.cover y
    · intro i j hij
      change Disjoint ((p ∘ _) '' _) ((p ∘ _) '' _)
      rw [image_comp,image_comp,disjoint_image_iff hp.iso.injective]
      exact hs.room.disjoint hij
    · intro i z hz
      exact (hp.iso.dist_eq ..).le.trans (hs.radius i z hz)
    · intro i x hx
      obtain ⟨y,rfl⟩ := hp.surj x
      rw [show t.center i = p (s.center i) from rfl, mem_closedBall,hp.iso.dist_eq] at hx
      exact (disk i).symm ▸ mem_image_of_mem p (hs.inner i hx)
  · intro i z hz
    exact (hp.iso.dist_eq ..).le.trans (b i z hz)

end

/-- Local-disk discrepancies versus center values have vanishing sum of squares. -/
lemma feed_error [GoodMetric S] [CompactSpace S] {M : Type*} [MetricSpace M]
    {f : S → M} (hf : ∀ z, NiceAt f z) (C : ℝ) (hC : 0 < C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in feed S,
      s.H.Room (Real.exp 2) ∧
      ∃ b : s.ι → ℝ, C * ∑ i, (b i)^2 < ε ∧
        ∀ i z, ‖z‖ ≤ Real.exp 2 →
          dist (f ((s.H.hole i).map z)) (f (s.center i)) ≤ b i := by
  obtain ⟨L,hL⟩ := lipschitz_compactSpace fun z => (hf z).lipAt
  obtain ⟨δ,hδ,hh⟩ : ∃ δ > 0, C * (L:ℝ)^2 * δ < ε := by
    have : Tendsto (fun δ => C * (L:ℝ)^2 * δ) tiny (𝓝 0) := by
      simpa using tiny_tendsto.const_mul (C * (L:ℝ)^2)
    exact (eventually_mem_nhdsWithin.and (this.eventually (gt_mem_nhds hε))).exists
  filter_upwards [feed_fine hδ]
  rintro s ⟨⟨_,-,hs⟩,r,hr,b⟩
  refine ⟨hs.room, fun _ => L*r, ?_, fun i z hz => (hL.dist_le_mul ..).trans
    (mul_le_mul_of_nonneg_left (b i z hz) L.2)⟩
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card]
  refine lt_of_le_of_lt ?_ hh
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hr (by positivity))

/-! ## Sampling characterization -/

variable [GoodMetric S] [CompactSpace S] [ConnectedSpace S]
    {f : S → X}

def FiniteEnergy (f : S → X) : Prop :=
  BddAbove {d | Certifies f d}

lemma FiniteEnergy.bound (h : FiniteEnergy f) {d} (hd : Certifies f d) :
    d ≤ energy f :=
  le_csSup h hd

lemma exists_certifies {a} (ha : a < energy f) : ∃ d, Certifies f d ∧ a < d :=
  exists_lt_of_lt_csSup ⟨_,Certifies.zero⟩ ha

lemma FiniteEnergy.lsc {A : Type*} {l : Filter A} {F : A → S → X}
    (hF : ∀ᶠ a in l, FiniteEnergy (F a))
    (h : TendstoUniformly F f l)
    {d : ℝ} (hd : d < energy f) :
    ∀ᶠ a in l, d < energy (F a) := by
  obtain ⟨_,hc,hc'⟩ := exists_certifies hd
  cases hc with
  | zero => exact hF.mono fun _ hh => hc'.trans_le (hh.bound .zero)
  | @hole ι _ _ H x t ht hr b hb =>
    let := Fintype.ofFinite ι
    rw [finsum_eq_sum_of_fintype] at hc'
    obtain ⟨δ,hδ,hh⟩ :
        ∃ δ > 0, d < j H x - (2*π/t) * ∑ i, (δ + b i)^2 := by
      have hcont : Continuous (fun δ => j H x - (2*π/t) * ∑ i, (δ + b i)^2) := by fun_prop
      exact (eventually_mem_nhdsWithin.and
        ((hcont.tendsto 0).comp tiny_tendsto |>.eventually (lt_mem_nhds (by simpa)))).exists
    filter_upwards [hF,Metric.tendstoUniformly_iff.mp h δ hδ] with a ha he
    rw [← finsum_eq_sum_of_fintype] at hh
    exact hh.trans_le (ha.bound (.hole H x t ht hr _ fun i z hz => (dist_triangle ..).trans
      (add_le_add ((dist_comm ..).le.trans (he _).le) (hb i z hz))))

/-- Lower sampling bound (proved below, after insertion). -/
def Lower (f : S → X) : Prop :=
  ∀ ⦃d a⦄, Certifies f d → a < d → ∀ᶠ s in feed S, a < s.cost f

lemma Lower.tendsto (h : Lower f) (hf : ∀ z, NiceAt f z) (hb : FiniteEnergy f) :
    Tendsto (fun s => s.cost f) (feed S) (𝓝 (energy f)) := by
  rw [tendsto_order]
  constructor
  · intro _ ha
    obtain ⟨_,hc,hh⟩ := exists_certifies ha
    exact h hc hh
  · intro a ha
    filter_upwards [feed_error hf (2*π/1) (by positivity) (sub_pos.mpr ha)]
    rintro s ⟨hr,b,he,hd⟩
    rw [← mul_one 2] at hr hd
    have hc := hb.bound (.hole s.H (f ∘ s.center) 1 zero_lt_one hr b hd)
    rw [finsum_eq_sum_of_fintype] at hc
    unfold Sample.cost
    linarith only [hc,he]

lemma Lower.finite (h : Lower f) {B : ℝ} (hb : ∃ᶠ s in feed S, s.cost f ≤ B) :
    FiniteEnergy f := by
  refine ⟨B,fun _ hd => le_of_not_gt fun hd' => ?_⟩
  exact hb ((h hd hd').mono fun _ hs => not_le.mpr hs)

lemma Lower.eq (h : Lower f) (hf : ∀ z, NiceAt f z) {d : ℝ}
    (hd : ∀ ε > 0, ∃ᶠ s in feed S, |s.cost f - d| < ε) :
    FiniteEnergy f ∧ energy f = d := by
  have hb := h.finite (B:=1+d) ((hd _ zero_lt_one).mono fun _ hs =>
    (sub_lt_iff_lt_add.mp (abs_lt.mp hs).2).le)
  refine ⟨hb,sub_eq_zero.mp (abs_nonpos_iff.mp (le_of_forall_pos_le_add fun ε hε => ?_))⟩
  obtain ⟨s,hs,hs'⟩ := ((hd _ (half_pos hε)).and_eventually
    (Metric.tendsto_nhds.mp (h.tendsto hf hb) _ (half_pos hε))).exists
  rw [Real.dist_eq] at hs'
  rw [abs_le]
  constructor <;> linarith only [abs_lt.mp hs, abs_lt.mp hs']

end W
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
