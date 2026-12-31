module

public import OAI.AlgebraicGeometry.Langlands.Betti.Partition
public import OAI.AlgebraicGeometry.Langlands.Betti.Glue

/-!
Smooth cutoffs and locally finite weighted sums of forms.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti

open Set Filter Topology

variable {X Y : Type} [TopologicalSpace X] [PlotSpace X]
  [TopologicalSpace Y] [PlotSpace Y] {n : ℕ} {x : X}
  {ι : Type*}

lemma PSmooth.complex {f : X → ℝ} (hf : PSmooth f) :
    PSmooth (fun x => (f x : ℂ)) :=
  hf.post Complex.ofRealCLM.contDiff

namespace Form
variable {f : X → ℝ}

def cR (hf : PSmooth f) := c hf.complex

lemma ev_cR (hf : PSmooth f) (p : V n → X) (z) :
    (cR hf).ev p z = (f (p z) : ℂ) • 1 :=
  ev_c ..

lemma ev_cR_mul (hf : PSmooth f) (a : Form X) (p : V n → X) (z) :
    (cR hf * a).ev p z = (f (p z) : ℂ) • a.ev p z :=
  ev_c_mul ..

lemma supp_cR (hf : PSmooth f) : (cR hf).supp = tsupport f := by
  rw [cR, supp_c]
  exact congrArg closure (Set.ext fun _ => by simp)

lemma compactly_cR (hf : PSmooth f) (hc : HasCompactSupport f) :
    Compactly (cR hf) := by
  rw [Compactly, supp_cR]
  exact hc

lemma cR_mem_grade (hf : PSmooth f) : cR hf ∈ grade X 0 :=
  c_mem_grade _

lemma pull_cR (hf : PSmooth f) {g : Y → X} (hg : Holo g) :
    pull hg (cR hf) = cR (hf.comp hg) :=
  pull_c _ _

lemma agree_cR_one (hf : PSmooth f) (h : f x = 1) : Agree (cR hf) 1 x := by
  intro _ p z e _
  rw [ev_cR, e, h, Complex.ofReal_one, one_smul, ev_one]

lemma cc_cR (hf : PSmooth f) : cc (cR hf) = cR hf :=
  cc_c _ _ fun _ => Complex.conj_ofReal _

lemma cR_left (a : Form X) (hf : PSmooth f) (h : ∀ x ∈ a.supp, f x = 1) :
    cR hf * a = a := by
  apply ext
  intro _ p z hp
  rw [ev_cR_mul]
  by_cases hx : p z ∈ a.supp
  · rw [h _ hx, Complex.ofReal_one, one_smul]
  · rw [ev_zero_off hp hx, smul_zero]

lemma d_cR_mul (hf : PSmooth f) (a) :
    d (cR hf * a) = d (cR hf) * a + cR hf * d a :=
  d_c_mul ..

end Form

namespace IsPartition
variable {f : ι → X → ℝ} (hf : IsPartition f)

/-- Scalar forms in a smooth partition. -/
abbrev piece (i : ι) := Form.cR (hf.smooth i)

lemma agree_piece_sum (r : Finset ι) (hr : ∀ i, x ∈ tsupport (f i) → i ∈ r) :
    Form.Agree (∑ i ∈ r, hf.piece i) 1 x := by
  intro _ p z e _
  rw [Form.ev_sum]
  simp only [piece, Form.ev_cR, e, ← Finset.sum_smul, ← Complex.ofReal_sum,
    hf.sum_eq x hr, Complex.ofReal_one, one_smul, Form.ev_one]

lemma piece_sum [Fintype ι] : ∑ i, hf.piece i = 1 :=
  Form.eq_of_agree fun _ => hf.agree_piece_sum _ (fun _ _ => Finset.mem_univ _)

lemma piece_supp (i) : (hf.piece i).supp = tsupport (f i) := Form.supp_cR _

lemma piece_decomposition {a : Form X} (ha : a.Compactly) :
    ∃ r : Finset ι, ∑ i ∈ r, hf.piece i * a = a := by
  have h := hf.finite.finite_nonempty_inter_compact ha
  refine ⟨h.toFinset, ?_⟩
  rw [← Finset.sum_mul]
  apply Form.eq_of_agree
  intro x
  by_cases hx : x ∈ a.supp
  · have e := hf.agree_piece_sum h.toFinset (x := x)
      (fun i hi => h.mem_toFinset.mpr ⟨x,hi,hx⟩)
    simpa using e.mul (Form.agree_refl a x)
  · have e := Form.off_supp hx
    refine Form.Agree.trans ?_ e.symm
    simpa using (Form.agree_refl (∑ i ∈ h.toFinset, hf.piece i) x).mul e

include hf in
lemma pull {g : Y → X} (hg : Holo g) :
    IsPartition (fun i => f i ∘ g) where
  smooth i := (hf.smooth i).comp hg
  nonneg _ _ := hf.nonneg _ _
  finite := (hf.finite.preimage_continuous hg.continuous).subset fun _ =>
    closure_minimal (fun _ hy => show g _ ∈ _ from subset_closure hy)
      (isClosed_closure.preimage hg.continuous)
  sum _ := hf.sum _

end IsPartition

namespace Form

section Cut
variable (b : Form X) (a : Raw X) (h : ∀ x ∈ b.supp, a.Regular x)

include h in
lemma regular_cut (x) : Raw.Regular (b.raw * a) x := by
  by_cases hx : x ∈ b.supp
  · exact (b.regular x).mul (h _ hx)
  · apply (Raw.regular_zero x).congr
    filter_upwards [b.closed_supp.isOpen_compl.mem_nhds hx] with y hy
    intro _ p z e hp
    change 0 = b.ev p z * _
    rw [off_supp hy e hp, ev_zero, zero_mul]

/-- Multiply local expression a by cutoff b. -/
def cut := Raw.form _ (regular_cut b a h)

lemma ev_cut {p : V n → X} {z} (hp : Plot p z) :
    (cut b a h).ev p z = b.ev p z * a n p z :=
  Raw.form_ev (b.raw * a) (regular_cut b a h) hp

lemma supp_cut : (cut b a h).supp ⊆ b.supp := by
  apply supp_subset b.closed_supp
  intro x hx _ _ _ e hp
  rw [ev_cut _ _ _ hp, off_supp hx e hp, ev_zero, zero_mul]
end Cut

end Form

namespace IsPartition
variable {f : ι → X → ℝ} (hf : IsPartition f)
  (a : ι → Raw X) (h : ∀ i, ∀ x ∈ tsupport (f i), (a i).Regular x)

def weighted (i) := (hf.piece i).cut (a i) (by rw [hf.piece_supp]; exact h i)

lemma weighted_supp (i) : (hf.weighted a h i).supp ⊆ tsupport (f i) :=
  (Form.supp_cut ..).trans (hf.piece_supp i).subset

/-- Glue using a partition of unity. The local expressions need only be
regular on the respective supports; no compatibility required. -/
def blend := Form.lsum (hf.finite.subset (hf.weighted_supp a h))

variable {p : V n → X} {z : V n}

lemma ev_weighted (i) (hp : Plot p z) :
    (hf.weighted a h i).ev p z = (f i (p z) : ℂ) • a i n p z := by
  rw [weighted, Form.ev_cut _ _ _ hp, piece, Form.ev_cR, smul_mul_assoc, one_mul]

lemma ev_blend (hp : Plot p z) :
    (hf.blend a h).ev p z = ∑ᶠ i, (f i (p z) : ℂ) • a i n p z := by
  rw [blend, Form.ev_lsum _ hp]
  exact finsum_congr fun i => hf.ev_weighted a h i hp

lemma ev_blend_sum (hp : Plot p z) (t : Finset ι) (ht : ∀ i, f i (p z) ≠ 0 → i ∈ t) :
    (hf.blend a h).ev p z = ∑ i ∈ t, (f i (p z) : ℂ) • a i n p z := by
  rw [hf.ev_blend _ _ hp]
  refine finsum_eq_sum_of_support_subset _ fun i hi => ht i fun h => ?_
  exact hi (by simp [h])

end IsPartition
end OAI.AlgebraicGeometry.Langlands.Betti
