module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.BoxIntegral.UnitPartition


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory Filter Set
open scoped Topology

namespace BSD.P3.Jump

/-- A closed half-space test (also allowing degenerate tests). -/
@[ext] structure Clip (ι : Type*) where
  w : ι → ℝ
  b : ℝ

variable {ι : Type*} [Fintype ι]

namespace Clip

def holds (h : Clip ι) (x : ι → ℝ) : Prop := h.b ≤ h.w ⬝ᵥ x

instance : Neg (Clip ι) := ⟨fun h => ⟨-h.w, -h.b⟩⟩

def cut (hs : List (Clip ι)) : Set (ι → ℝ) := {x | ∀ h ∈ hs, h.holds x}

def slack (r : ℝ) (h : Clip ι) : Clip ι := ⟨h.w, h.b - r⟩

@[simp] lemma neg_holds (h : Clip ι) (x : ι → ℝ) :
    (-h).holds x ↔ h.w ⬝ᵥ x ≤ h.b := by
  change -h.b ≤ -h.w ⬝ᵥ x ↔ _
  simp


variable {x : ι → ℝ}

omit [Fintype ι] in
@[simp] lemma neg_neg (h : Clip ι) : - -h = h := by
  change Clip.mk (- -h.w) (- -h.b) = _
  simp

lemma holds_or_neg (h : Clip ι) (x : ι → ℝ) : h.holds x ∨ (-h).holds x := by
  rw [neg_holds]
  exact le_total _ _

@[simp] lemma mem_cut_cons (h : Clip ι) (hs) :
    x ∈ cut (h :: hs) ↔ h.holds x ∧ x ∈ cut hs := by simp [cut]

@[simp] lemma cut_nil : cut (ι := ι) [] = univ := by simp [cut]

@[simp] lemma cut_append (hs ks : List (Clip ι)) :
    cut (hs ++ ks) = cut hs ∩ cut ks := by
  ext; simp [cut]; grind

private lemma convex_cut (hs : List (Clip ι)) : Convex ℝ (cut hs) := by
  induction hs with
  | nil => simpa using convex_univ
  | cons h hs ih =>
    rw [show cut _ = {x | h.b ≤ h.w ⬝ᵥ x} ∩ cut hs from ext fun _ => mem_cut_cons ..]
    refine (convex_halfSpace_ge ?_ _).inter ih
    exact ⟨dotProduct_add h.w, fun a x => by simp⟩

lemma isClosed_cut (hs : List (Clip ι)) : IsClosed (cut hs) := by
  simp only [cut, holds, _root_.Set.ofPred_forall]
  exact isClosed_iInter (fun _ => isClosed_iInter fun _ =>
    isClosed_le continuous_const (by unfold dotProduct; fun_prop))

lemma null_wall {h : Clip ι} (hh : h.w ≠ 0) :
    volume {x | h.w ⬝ᵥ x = h.b} = 0 := by
  classical
  let s : AffineSubspace ℝ (ι → ℝ) :=
    { carrier := {x | h.w ⬝ᵥ x = h.b}
      smul_vsub_vadd_mem' := by
        intro a x y z hx hy hz
        simp only [_root_.Set.mem_ofPred] at *
        change h.w ⬝ᵥ (a • (x - y) + z) = _
        simp [dotProduct_add, dotProduct_sub, hx, hy, hz] }
  refine volume.addHaar_affineSubspace s ?_
  intro ht
  have he (x) : h.w ⬝ᵥ x = h.b := show x ∈ s by simp [ht]
  apply hh
  funext i
  simpa using (he (Pi.single i 1)).trans (he 0).symm

end Clip

/-- Fraction of the frequency box occupied by a set. -/
def frac (a : ι → ℝ) (s : Set (ι → ℝ)) : ℝ :=
  volume.real (Icc 0 a ∩ s) / volume.real (Icc 0 a)

namespace frac
open Clip
variable {a : ι → ℝ} {s t : Set (ι → ℝ)}

lemma vol_Icc {l u : ι → ℝ} (h : l ≤ u) :
    volume.real (Icc l u) = ∏ i, (u i - l i) := by
  rw [measureReal_def, Real.volume_Icc_pi, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ => ENNReal.toReal_ofReal (sub_nonneg.mpr (h i))


lemma vol_box_pos (ha : ∀ i, 0 < a i) : 0 < volume.real (Icc 0 a) := by
  rw [vol_Icc (l := 0) (fun i => (ha i).le)]
  exact Finset.prod_pos fun i _ => by simpa using ha i

lemma univ (ha : ∀ i, 0 < a i) : frac a Set.univ = 1 := by
  simp [frac, (vol_box_pos ha).ne']

lemma box {l u : ι → ℝ} (hl : 0 ≤ l) (h : l ≤ u) (hu : u ≤ a) :
    frac a (Icc l u) = ∏ i, ((u i - l i) / a i) := by
  rw [frac, inter_eq_self_of_subset_right (Icc_subset_Icc hl hu),
    vol_Icc h, vol_Icc (hl.trans (h.trans hu))]
  simp [Finset.prod_div_distrib]

private lemma finite : volume (Icc 0 a ∩ s) ≠ ⊤ :=
  ne_top_of_le_ne_top isCompact_Icc.measure_ne_top (measure_mono inter_subset_left)

lemma mono (h : s ⊆ t) : frac a s ≤ frac a t :=
  div_le_div_of_nonneg_right (measureReal_mono (inter_subset_inter_right _ h) finite)
    measureReal_nonneg

lemma add_clip (a : ι → ℝ) (hs : List (Clip ι)) {h : Clip ι} (hh : h.w ≠ 0) :
    frac a (cut (h :: hs)) + frac a (cut (-h :: hs)) = frac a (cut hs) := by
  rw [frac, frac, frac, ← add_div, ← measureReal_union_add_inter
    (isClosed_Icc.inter (isClosed_cut _)).measurableSet finite finite]

  have hn : volume (Icc 0 a ∩ cut (h :: hs) ∩ (Icc 0 a ∩ cut (-h :: hs))) = 0 := by
    refine measure_mono_null ?_ (null_wall hh)
    intro x hx
    exact le_antisymm
      ((neg_holds _ _).mp ((mem_cut_cons ..).mp hx.2.2).1)
      ((mem_cut_cons ..).mp hx.1.2).1
  have hu : cut (h :: hs) ∪ cut (-h :: hs) = cut hs := by
    ext
    rw [mem_union, mem_cut_cons, mem_cut_cons, ← or_and_right]
    exact and_iff_right (holds_or_neg ..)
  simp [measureReal_def, hn, ← inter_union_distrib_left, hu]

lemma iInter {s : ℕ → Set (ι → ℝ)} (hs : ∀ n, MeasurableSet (s n)) (hm : Antitone s) :
    Tendsto (fun n => frac a (s n)) atTop (𝓝 (frac a (⋂ n, s n))) := by
  refine Tendsto.div_const ?_ _
  apply (ENNReal.tendsto_toReal finite).comp
  rw [inter_iInter]
  exact tendsto_measure_iInter_atTop (fun i => (measurableSet_Icc.inter (hs i)).nullMeasurableSet)
    (fun _ _ h => inter_subset_inter_right _ (hm h)) ⟨0, finite⟩

end frac

namespace Clip

lemma cut_slack_mono (hs : List (Clip ι)) : Monotone fun r => cut (hs.map (slack r)) := by
  intro r r' e x hx _ h
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h
  have := hx _ (List.mem_map.mpr ⟨c,hc,rfl⟩)
  exact (sub_le_sub_left e c.b).trans this


lemma slack_fraction {r : ℕ → ℝ} (hm : Antitone r) (hr : Tendsto r atTop (𝓝 0))
    (a : ι → ℝ) (hs : List (Clip ι)) :
    Tendsto (fun n => frac a (cut (hs.map (slack (r n))))) atTop
      (𝓝 (frac a (cut hs))) := by
  have : cut hs = ⋂ n, cut (hs.map (slack (r n))) := by
    ext x; rw [mem_iInter]
    constructor
    · intro hx n _ h
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h
      have rn := le_of_tendsto hr ((eventually_ge_atTop n).mono fun _ hn => hm hn)
      exact (sub_le_self _ rn).trans (hx c hc)
    · intro hx c hc
      have e : Tendsto (fun n => c.b - r n) atTop (𝓝 c.b) := by
        simpa using tendsto_const_nhds (x := c.b) |>.sub hr
      exact le_of_tendsto e (Eventually.of_forall fun n =>
        hx n _ (List.mem_map.mpr ⟨c,hc,rfl⟩))
  rw [this]
  exact frac.iInter (fun _ => (isClosed_cut _).measurableSet)
    ((cut_slack_mono hs).comp_antitone hm)
end Clip

namespace Grid
open scoped Pointwise
private def lattice : Submodule ℤ (ι → ℝ) :=
  Submodule.span ℤ (range (Pi.basisFun ℝ ι))

private lemma mem_lattice {x : ι → ℝ} : x ∈ lattice ↔ ∀ i, ∃ z : ℤ, (z : ℝ) = x i := by
  rw [lattice, Module.Basis.mem_span_iff_repr_mem]
  simp [mem_range]


private lemma count_lattice (s : Set (ι → ℝ)) (hs : ∀ x ∈ s, 0 ≤ x)
    (n : ℕ) (hn : 0 < n) :
    Nat.card {k : ι → ℕ // (fun i => (k i : ℝ) / n) ∈ s} =
    Nat.card ↑(s ∩ (n : ℝ)⁻¹ • (lattice (ι := ι) : Set (ι → ℝ))) := by
  let f := fun k : {k : ι → ℕ // (fun i => (k i : ℝ) / n) ∈ s} =>
    (⟨_, k.2, mem_smul_set.mpr ⟨fun i => k.1 i,
      mem_lattice.mpr (fun i => ⟨k.1 i, by simp⟩), by ext; simp [div_eq_inv_mul]⟩⟩ :
      ↑(s ∩ (n : ℝ)⁻¹ • (lattice (ι := ι) : Set (ι → ℝ))))
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · intro k l h
    ext i
    have := congrArg (fun x => x.1 i) h
    simpa [f, div_left_inj' (show (n : ℝ) ≠ 0 by positivity)] using this
  · rintro ⟨y,hsx,hy⟩
    obtain ⟨x,hx,rfl⟩ := mem_smul_set.mp hy
    choose z hz using mem_lattice.mp hx

    let k i := (z i).toNat
    have e : (fun i => (k i : ℝ) / n) = (n : ℝ)⁻¹ • x := by
      ext i
      have := hs _ hsx i
      change 0 ≤ (n : ℝ)⁻¹ * x i at this
      rw [← hz, mul_nonneg_iff_of_pos_left (by positivity)] at this
      have hzi : 0 ≤ z i := by exact_mod_cast this
      have ec : (k i : ℝ) = (z i : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hzi
      simp [ec, ← hz, div_eq_inv_mul]
    exact ⟨⟨k, by rwa [e]⟩, Subtype.ext e⟩

/-- Frequencies; `s` is the marker scale (possibly a secondary scaling factor). -/
def freq (s : ι → ℝ) (n : ℕ) (k : ι → ℕ) : ι → ℝ :=
  fun i => (k i : ℝ) / n / s i

/-- Grid indices in the aperture box satisfying all the given cuts. -/
def indices (a s : ι → ℝ) (hs : List (Clip ι)) (n : ℕ) : Set (ι → ℕ) :=
  freq s n ⁻¹' (Icc 0 a ∩ Clip.cut hs)

private def scale {s : ι → ℝ} (h : ∀ i, 0 < s i) : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) where
  toFun x i := x i * s i
  map_add' _ _ := by ext; simp [add_mul]
  map_smul' _ _ := by ext; simp [mul_assoc]
  invFun x i := x i / s i
  left_inv _ := by ext i; exact mul_div_cancel_right₀ _ (h i).ne'
  right_inv _ := by ext i; exact div_mul_cancel₀ _ (h i).ne'


lemma tendsto_frac {a s : ι → ℝ} (ha : ∀ i, 0 < a i) (h : ∀ i, 0 < s i)
    (hs : List (Clip ι)) :
    Tendsto (fun n => (Nat.card (indices a s hs n) : ℝ) / Nat.card (indices a s [] n))
      atTop (𝓝 (frac a (Clip.cut hs))) := by
  let e := scale h
  let d := |LinearMap.det e.toLinearMap|
  have hd : 0 < d := abs_pos.mpr e.isUnit_det'.ne_zero
  have H (ls : List (Clip ι)) :
      Tendsto (fun n => (Nat.card (indices a s ls n) : ℝ) / n ^ (Fintype.card ι))
        atTop (𝓝 (d * volume.real (Icc 0 a ∩ Clip.cut ls))) := by
    let t := Icc 0 a ∩ Clip.cut ls
    let u := e '' t
    have cu : IsCompact u :=
      (isCompact_Icc.inter_right (Clip.isClosed_cut ls)).image e.toLinearMap.continuous_of_finiteDimensional
    have vu : Convex ℝ u :=
      ((convex_Icc _ _).inter (Clip.convex_cut ls)).linear_image e.toLinearMap
    have mu : volume.real u = d * volume.real t := by
      change (volume (e.toLinearMap '' t)).toReal = _
      rw [volume.addHaar_image_linearMap, ENNReal.toReal_mul, ENNReal.toReal_ofReal hd.le]
      rfl
    rw [← mu]
    refine (tendsto_card_div_pow_atTop_volume u cu.isBounded cu.measurableSet
      (vu.addHaar_frontier _)).congr' ?_

    have nu : ∀ x ∈ u, 0 ≤ x := by
      rintro _ ⟨x, hx, rfl⟩ i
      exact mul_nonneg (hx.1.1 i) (h i).le
    filter_upwards [eventually_gt_atTop 0] with n hn
    have eq : indices a s ls n = {k | (fun i => (k i : ℝ) / n) ∈ u} := by
      rw [show u = _ from e.toEquiv.image_eq_preimage_symm t]
      rfl
    rw [eq]
    exact congrArg (fun k : ℕ => (k : ℝ) / n ^ Fintype.card ι) (count_lattice u nu n hn).symm
  have den := H []
  rw [Clip.cut_nil, inter_univ] at den
  have T := (H hs).div den (mul_pos hd (frac.vol_box_pos ha)).ne'
  rw [mul_div_mul_left _ _ hd.ne'] at T
  refine T.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Pi.div_apply]
  exact div_div_div_cancel_right₀ (by positivity) _ _

omit [Fintype ι] in
lemma aperture_iff {a s : ι → ℝ} (h : ∀ i, 0 < s i)
    {n : ℕ} (hn : 0 < n) (k : ι → ℕ) :
    freq s n k ∈ Icc 0 a ↔ ∀ i, (k i : ℝ) ≤ n * (s i * a i) := by
  have e : 0 ≤ freq s n k := fun i => by
    change 0 ≤ _ / _ / s i
    have := h i; positivity
  rw [mem_Icc, and_iff_right e]
  exact forall_congr' fun i => by
    unfold freq
    rw [div_le_iff₀ (h i), div_le_iff₀ (by positivity), mul_comm, mul_comm (a i)]

lemma finite_indices (a : ι → ℝ) {s : ι → ℝ} (h : ∀ i, 0 < s i)
    (hs : List (Clip ι)) {n : ℕ} (hn : 0 < n) :
    (indices a s hs n).Finite := by
  refine (Set.Finite.pi' fun i => finite_Iic ⌊(n : ℝ) * (s i * a i)⌋₊).subset ?_
  exact fun k hk i => Nat.le_floor ((aperture_iff h hn k).mp hk.1 i)

end Grid
end BSD.P3.Jump

end OAI.NumberTheory.BirchSwinnertonDyer
