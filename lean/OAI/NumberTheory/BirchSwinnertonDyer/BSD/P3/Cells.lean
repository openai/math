module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Shade
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.TranslationStamp

/-!
# Finite phase localization

Like `Events.localFilter` but only finite subdivisions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3

open Filter MeasureTheory Set SharedCat
variable {p : Nat.Primes}

structure Cell (p : Nat.Primes) where
  s : Set (Phase p)
  meas : MeasurableSet s
  q : Phase p
  mem : q ∈ s

def Cell.decides (c : Cell p) (a : Set (Phase p)) : Prop := c.s ⊆ a ∨ c.s ⊆ aᶜ

def cells (p : Nat.Primes) : Filter (Cell p) where
  sets := {g | ∃ u ∈ ae volume, ∃ l : List {a : Set (Phase p) // MeasurableSet a},
    ∀ c : Cell p, c.s ⊆ u → (∀ a ∈ l, c.decides a.val) → c ∈ g}
  univ_sets := ⟨_, univ_mem, [], by simp⟩
  sets_of_superset := by
    rintro _ _ ⟨u,hu,l,h⟩ sub
    exact ⟨u,hu,l, fun c hc e => sub (h c hc e)⟩
  inter_sets := by
    rintro _ _ ⟨u,hu,l,h⟩ ⟨v,hv,k,g⟩
    exact ⟨_,inter_mem hu hv,l++k, fun c hc e =>
      ⟨h c (subset_inter_iff.mp hc).1 (fun a ha => e a (by simp [ha])),
        g c (subset_inter_iff.mp hc).2 (fun a ha => e a (by simp [ha]))⟩⟩


lemma cell_decides {a : Set (Phase p)} (ha : MeasurableSet a) :
    ∀ᶠ c in cells p, c.q ∈ a → c.s ⊆ a := by
  refine ⟨_,univ_mem,[⟨a,ha⟩],fun c _ h (_ : c.q ∈ a) => ?_⟩
  rcases h ⟨a,ha⟩ (by simp) with h | h
  · exact h
  · exact (h c.mem ‹_›).elim

lemma cell_ae {P : Phase p → Prop} (h : ∀ᵐ q, P q) : ∀ᶠ c in cells p, ∀ x ∈ c.s, P x :=
  ⟨_, h, [], fun _ sub _ _ hx => sub hx⟩

lemma cell_simple {Y : Type*} (f : SimpleFunc (Phase p) Y) :
    ∀ᶠ c in cells p, ∀ x ∈ c.s, f x = f c.q := by
  have a : ∀ᶠ c in cells p, ∀ y ∈ Set.range f, f c.q = y → c.s ⊆ f ⁻¹' {y} :=
    (eventually_all_finite f.finite_range).mpr (fun y _ => cell_decides (f.measurableSet_fiber y))
  filter_upwards [a] with c h x hx
  exact h _ (mem_range_self _) rfl hx


lemma cell_open {Y : Type*} [MeasurableSpace Y] [TopologicalSpace Y] [OpensMeasurableSpace Y]
    {K : Set Y} (hk : IsCompact K) {f : Phase p → Y} (hf : Measurable f)
    (h : ∀ᵐ q, f q ∈ K) {ι : Type*} (U : ι → Set Y) (ho : ∀ i, IsOpen (U i)) (hu : K ⊆ ⋃ i, U i) :
    ∀ᶠ c in cells p, ∃ i, c.s ⊆ f ⁻¹' U i := by
  obtain ⟨t,ht⟩ := hk.elim_finite_subcover U ho hu
  have a : ∀ᶠ c in cells p, ∀ i ∈ (t : Set ι), c.q ∈ f ⁻¹' U i → c.s ⊆ f ⁻¹' U i :=
    (eventually_all_finite t.finite_toSet).mpr fun i _ =>
      cell_decides ((ho i).measurableSet.preimage hf)
  filter_upwards [a,cell_ae h] with c h hc
  obtain ⟨i,hi,he⟩ := mem_iUnion₂.mp (ht (hc _ c.mem))
  exact ⟨i,h i hi he⟩

lemma cell_close (f : Duration p) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ c in cells p, ∀ x ∈ c.s, |f x - f c.q| < ε := by
  have h := And.intro ((neg_le_neg f.abs_le_const_norm).trans (show -|f| ≤ f from neg_le.mp le_sup_right))
    ((show f ≤ |f| from le_sup_left).trans f.abs_le_const_norm)
  rw [← map_neg] at h
  have a : ∀ᵐ q, f q ∈ Icc (-‖f‖) ‖f‖ := by
    filter_upwards [Duration.le_iff.mp h.1,Duration.le_iff.mp h.2] with q l r
    simp_all only [Duration.const_apply]
    exact ⟨l,r⟩
  filter_upwards [cell_open isCompact_Icc f.measurable a (fun i => Ioo i (i+ε))
    (fun _ => isOpen_Ioo) (by
      intro x _; exact mem_iUnion.mpr ⟨x-ε/2,by linarith,by linarith⟩)]
  rintro c ⟨i,hi⟩ x hx
  have ⟨l,r⟩ := show f x ∈ Ioo i (i+ε) from hi hx
  have ⟨ll,rr⟩ := show f c.q ∈ Ioo i (i+ε) from hi c.mem
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

variable {R : Type*} [Ring R] (E : Events (Phase p) R)

lemma cell_glue
    (hae : ∀ {s t}, MeasurableSet s → MeasurableSet t → s =ᵐ[volume] t → E s = E t)
    {P : R → Prop} (z : P 0) (add : ∀ x y, P x → P y → P (x+y))
    {s} (hs : MeasurableSet s) (h : ∀ᶠ c in cells p, c.s ⊆ s → P (E c.s)) : P (E s) := by
  obtain ⟨u,hu,l,H⟩ := h
  have aux (a : Set (Phase p)) (ha : MeasurableSet a)
      (G : ∀ c : Cell p, c.s ⊆ a → (∀ b ∈ l, c.decides b.val) → P (E c.s)) :
      P (E a) := by
    clear H
    induction l generalizing a with
    | nil =>
      rcases a.eq_empty_or_nonempty with rfl | ⟨q,hq⟩
      · simpa
      exact G ⟨a,ha,q,hq⟩ subset_rfl (by simp)
    | cons b l ih =>
      rw [show a = a ∩ b.val ∪ a ∩ b.valᶜ by rw [← inter_union_distrib_left,union_compl_self,inter_univ],
        E.union_of_disjoint (ha.inter b.prop) (ha.inter b.prop.compl)
          (disjoint_compl_right.mono inter_subset_right inter_subset_right)]
      apply add
      · exact ih _ (ha.inter b.prop) fun c hc g => G c (hc.trans inter_subset_left)
          (List.forall_mem_cons.mpr ⟨.inl (hc.trans inter_subset_right),g⟩)
      · exact ih _ (ha.inter b.prop.compl) fun c hc g => G c (hc.trans inter_subset_left)
          (List.forall_mem_cons.mpr ⟨.inr (hc.trans inter_subset_right),g⟩)
  obtain ⟨n,sub,hn,me⟩ := exists_measurable_superset_of_null (show volume uᶜ = 0 from hu)
  rw [hae hs (hs.inter hn.compl) (by
    filter_upwards [show ∀ᵐ q, q ∉ n by simpa [ae_iff] using me] with q hq
    change (q ∈ s) = (q ∈ s ∧ q ∉ n)
    simp [hq])]
  exact aux _ (hs.inter hn.compl) fun c hc g => H c
    ((hc.trans inter_subset_right).trans (compl_subset_comm.mp sub)) g (hc.trans inter_subset_left)


namespace Duration

open P2
open scoped NNReal

variable {d k : Cut (Duration p)} {w : ℝ≥0}

lemma window_apply (p : Nat.Primes) (v : ℝ≥0) (x : Phase p) :
    (window p v).val x = v * Phase.period p :=
  const_apply ..

lemma window_mono (p : Nat.Primes) : Monotone (window p) :=
  fun _ _ h => const_le_const.mpr (mul_le_mul_of_nonneg_right h (Phase.period_pos p).le)

lemma exists_window (d : Cut (Duration p)) : ∃ w, d ≤ window p w := by
  let w : ℝ≥0 := ⟨‖d.val‖ / Phase.period p, div_nonneg (norm_nonneg _) (Phase.period_pos p).le⟩
  refine ⟨w, show d.val ≤ const p (w * Phase.period p) from ?_⟩
  rw [show (w : ℝ) * Phase.period p = ‖d.val‖ from div_mul_cancel₀ _ (Phase.period_pos p).ne']
  exact (show d.val ≤ |d.val| from le_sup_left).trans d.val.abs_le_const_norm

lemma piece_le_of {s} (hs : MeasurableSet s) (h : ∀ᵐ x, x ∈ s → d.val x ≤ k.val x) :
    piece s d ≤ k := by
  apply le_iff.mpr
  filter_upwards [cut_ae hs d.val,h,nonneg_iff.mp k.prop] with x e h n
  change cut s d.val x ≤ _
  rw [e]
  by_cases a : x ∈ s <;> simp [a,h,n]

private lemma shave (k : Cut (Duration p)) {ε : ℝ} (he : 0 < ε) :
    ∃ a ≤ k, mass k.val - mass a.val ≤ ε ∧
      ∀ᵐ x, a.val x = max 0 (k.val x - ε) := by
  let v := const p ε
  let a : Cut (Duration p) := ⟨0 ⊔ (k.val-v), le_sup_left⟩
  have h : k.val-v ≤ a.val := le_sup_right
  refine ⟨a,sup_le k.prop (sub_le_self _ (map_nonneg _ he.le)),?_,?_⟩
  · have h := mass.monotone' (show k.val - a.val ≤ v from sub_le_comm.mp h)
    simpa [v] using h
  · filter_upwards [Lp.coeFn_sup 0 (k.val-v), Lp.coeFn_sub k.val v] with x e e'
    change a.val x = max ((0 : Duration p) x) _ at e
    rw [e,e']
    simp [v]

def Scale (k d : Cut (Duration p)) (c : Cell p) (v u : ℝ≥0) : Prop :=
  ∀ x ∈ c.s, u * Phase.period p ≤ d.val x ∧
    d.val x - k.val x ≤ ((u : ℝ) - v) * Phase.period p

lemma cell_scale (hk : k ≤ d) (hd : d ≤ window p w) {ε : ℝ} (he : 0 < ε) :
    ∃ a ≤ k, mass k.val - mass a.val ≤ ε ∧ ∀ᶠ c in cells p,
      (∀ x ∈ c.s, a.val x = 0) ∨
      ∃ u ≤ w, ∃ v ≤ u, Scale k d c v u ∧
        ∀ x ∈ c.s, a.val x ≤ v * Phase.period p := by
  obtain ⟨a,ha,me,eq⟩ := shave k he
  refine ⟨a,ha,me,?_⟩
  have h : 0 < ε/8 := by positivity
  filter_upwards [cell_ae (le_iff.mp hk),cell_ae (le_iff.mp hd),cell_ae eq,
    cell_close d.val h, cell_close k.val h] with c hkd hd eq hd' hk'
  have k₀ := hkd _ c.mem
  have d₀ := hd _ c.mem
  rw [window_apply] at d₀
  by_cases lo : k.val c.q ≤ ε/2
  · left
    intro x hx
    rw [eq x hx, max_eq_left]
    linarith [(abs_lt.mp (hk' x hx)).2]
  have pos := Phase.period_pos p
  have aux (r : ℝ) (hr : 0 ≤ r) : ∃ v : ℝ≥0, v * Phase.period p = r :=
    ⟨⟨_,div_nonneg hr pos.le⟩, div_mul_cancel₀ _ pos.ne'⟩
  obtain ⟨u,hu⟩ := aux (d.val c.q - ε/8) (by linarith)
  obtain ⟨v,hv⟩ := aux (k.val c.q - ε/2) (by linarith)
  refine .inr ⟨u, NNReal.coe_le_coe.mp ((mul_le_mul_iff_left₀ pos).mp (by linarith)),
    v, NNReal.coe_le_coe.mp ((mul_le_mul_iff_left₀ pos).mp (by linarith)), ?_, ?_⟩
  · intro x hx
    rw [sub_mul,hu,hv]
    have := abs_lt.mp (hd' x hx)
    have := abs_lt.mp (hk' x hx)
    constructor <;> linarith
  · intro x hx
    rw [eq x hx,hv]
    have := abs_lt.mp (hk' x hx)
    apply max_le <;> linarith

end Duration
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3
