module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.InvoiceRR.Book
public import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Algebra.Order.Field

/-!
# Leading term via high-width sandwich

On high widths, slot with no cuts has Euler length equal to section length.
This is monotone and can be bracketed above and below by fixed seam shifts
into families of known lengths. These shifts do not affect the leading
coefficient.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter
open scoped Topology

namespace InvoiceRR

variable {P S : Type} [AddCommGroup P] [Lattice P]
  [AddCommGroup S] [PartialOrder S] [Turn S]

variable {t : Bed P S ℝ} {I : Finset ℕ} {d v : Twist P S}

omit [Turn S] in
lemma bills (ok : t.OK) (hd : d.axes ⊆ I) :
    ∃ σ, t.Pays Set.univ d.2 σ ∧ ∀ i ∉ I, t.due σ i = t.rug i := by
  classical
  obtain ⟨σ,hσ⟩ := ok.pays Set.univ d.2
  let τ := σ.filter (· ∈ Pair.within I)
  refine ⟨τ, ⟨fun r => ?_, fun r hr => ?_⟩, fun i hi => ?_⟩
  · by_cases hr : r ∈ Pair.within I
    · simpa only [τ,Finsupp.filter_apply,ite_eq_left hr] using hσ.1 r
    · simp only [τ,Finsupp.filter_apply,ite_eq_right hr,Finsupp.coe_zero,Pi.zero_apply,le_refl]
  · by_cases e : r ∈ Pair.within I
    · simpa only [τ,Finsupp.filter_apply,ite_eq_left e] using hσ.2 r hr
    · simpa only [τ,Finsupp.filter_apply,ite_eq_right e,(Twist.axes_subset.mp hd).2 r e] using ok.free
  · rw [Bed.due, Bills.total_congr (τ := 0)]
    · simp
    intro r hr
    have : r ∉ Pair.within I := by
      intro h
      rcases (r.mem_ends i).mp hr with rfl|rfl
      · exact hi h.1
      · exact hi h.2
    unfold τ
    rw [Finsupp.filter_apply, ite_eq_right this]
    rfl

omit [Lattice P] in
lemma high (hd : d.axes ⊆ I) (hv : v.axes ⊆ I) (pos : ∀ i ∈ I, 0 < t.shift v i)
    (r : ℕ → ℝ) (hr : ∀ i ∉ I, r i < t.b i) :
    ∀ᶠ n : ℕ in atTop, ∀ i, r i < t.w (d + n • v) i := by
  have h : ∀ᶠ n : ℕ in atTop, ∀ i ∈ I, r i < t.w (d + n • v) i := by
    refine (eventually_all_finset I).mpr fun i hi => ?_
    have hh := tendsto_atTop_add_const_left _ (t.w d i)
      (tendsto_natCast_atTop_atTop.atTop_mul_const (pos i hi))
    simpa [t.w_add] using hh.eventually (eventually_gt_atTop (r i))
  filter_upwards [h] with n hn i
  by_cases hi : i ∈ I
  · exact hn i hi
  · rw [t.w_of_outside_axes (fun e => hi (Twist.axes_add_subset hd (axes_nsmul hv n) e))]
    exact hr i hi

lemma wide (ok : t.OK) (hb : ∀ i, t.rug i < t.b i) (hd : d.axes ⊆ I)
    (hv : v.axes ⊆ I) (hv' : v.2 = 0) (pos : ∀ i ∈ I, 0 < t.shift v i) :
    ∀ᶠ n : ℕ in atTop, t.Wide (d + n • v) := by
  obtain ⟨σ,hσ,r⟩ := bills ok hd
  have h := high hd hv pos (t.due σ) (fun i hi => by rw [r i hi]; exact hb i)
  filter_upwards [h] with n hn
  exact ⟨σ, by simpa [hv'], fun i _ => (hn i).le⟩

variable {E : Point} {F : Fabric E.R (Twist P S)} {k : Finset ℕ → ℝ}

/-- On an axis block, anchor for a family of known section lengths. -/
def Anchor (F : Fabric E.R (Twist P S)) (t : Bed P S ℝ) (k : Finset ℕ → ℝ)
    (I : Finset ℕ) (d : Twist P S) : Prop :=
  d.axes ⊆ I ∧ ∀ e : Twist P S, e.axes ⊆ I → e.2 = d.2 → (∀ i, 0 < t.w e i) →
    (E.length (F.W e)).toReal = k I * ∏ i ∈ I, t.w e i

def Brackets (F : Fabric E.R (Twist P S)) (t : Bed P S ℝ) (k : Finset ℕ → ℝ) : Prop :=
  ∀ ⦃I⦄ ⦃d : Twist P S⦄, d.axes ⊆ I →
  ∃ x y, Anchor F t k I x ∧ Anchor F t k I y ∧ x ≤ d ∧ d ≤ y

lemma Anchor.lead (h : Anchor F t k I d) (hb : ∀ i, 0 < t.b i)
    (hv : v.axes ⊆ I) (hv' : v.2 = 0) (pos : ∀ i ∈ I, 0 < t.shift v i) :
    Tendsto (fun n : ℕ => (E.length (F.W (d + n • v))).toReal / (n : ℝ)^I.card)
      atTop (𝓝 (k I * ∏ i ∈ I, t.shift v i)) := by
  have hw (i) : Tendsto (fun n : ℕ => t.w (d + n • v) i / (n : ℝ))
      atTop (𝓝 (t.shift v i)) := by
    have h1 := (tendsto_natCast_atTop_atTop.const_div_atTop (t.w d i)).add_const (t.shift v i)
    rw [zero_add] at h1
    apply h1.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    simp [t.w_add, add_div, Nat.cast_ne_zero.mpr hn.ne']
  apply ((tendsto_finsetProd I (fun i _ => hw i)).const_mul (k I)).congr'
  filter_upwards [high h.1 hv pos (fun _ => 0) (fun i _ => hb i)] with n hn
  rw [h.2 _ (Twist.axes_add_subset h.1 (axes_nsmul hv n)) (by simp [hv']) hn,
      Finset.prod_div_distrib, Finset.prod_const, ← mul_div_assoc]

omit [Turn S] in
lemma length_sections (pos : F.Pos) (d) :
    E.length (F.W d) = (F.w d).cx.betti 0 :=
  E.length_equiv <| (F.Wcycles d).trans
    (LinearEquiv.ofBijective _ (pos.w d).bij)

variable [IsOrderedAddMonoid P] [IsOrderedAddMonoid S]

lemma Brackets.lead (h : Brackets F t k) (align : F.Aligned t)
    (hb : ∀ i, t.rug i < t.b i) (fin : ∀ d, (F.slot ∅ d).EulerFinite) (hd : d.axes ⊆ I)
    (hv : v.axes ⊆ I) (hv' : v.2 = 0) (pos : ∀ i ∈ I, 0 < t.shift v i) :
    Tendsto (fun n : ℕ => (F.slot ∅ (d + n • v)).euler / (n : ℝ)^I.card)
      atTop (𝓝 (k I * ∏ i ∈ I, t.shift v i)) := by
  obtain ⟨x,y,hx,hy,hl,hr⟩ := h hd
  have hb0 (i) := lt_of_le_of_lt (align.ok.rug_nonneg i) (hb i)
  have rf (e) := (F.rf ∅ e).quasi_of_bijective (F.rf_empty_bij e)
  let f (e : Twist P S) (n : ℕ) := (E.length (F.W (e + n • v))).toReal / (n : ℝ)^I.card
  have mono : Monotone f := by
    intro d e h n
    refine div_le_div_of_nonneg_right (ENNReal.toReal_mono ?_
      (E.length_mono (F.W_mono (add_le_add h le_rfl)))) (pow_nonneg (Nat.cast_nonneg _) _)
    rw [length_sections align.pos, (rf _).betti]
    exact (fin _).finite _
  have h : Tendsto (f d) atTop _ :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (hx.lead hb0 hv hv' pos) (hy.lead hb0 hv hv' pos)
      (mono hl) (mono hr)
  apply h.congr'
  filter_upwards [wide align.ok hb hd hv hv' pos] with n hn
  have u := align.upper (d := d + n • v) ∅ (hn.subset (Set.subset_univ _))
  rw [Finset.card_empty,Nat.cast_zero] at u
  unfold f
  rw [length_sections align.pos, ← (rf _).euler,
      DC.euler_of_single 0 ((align.pos.w _).pure u)]
  simp

end InvoiceRR

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
