module

public import OAI.NumberTheory.Langlands.BeamChain
public import OAI.NumberTheory.Langlands.FundamentalCurve.Patch
public import OAI.NumberTheory.Langlands.BraidSupport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.ContactLaw.SupportLaw
import OAI.NumberTheory.Langlands.FundamentalCurve.RectGeom
import OAI.NumberTheory.Langlands.FundamentalCurve.OrbitScene.RecordSize
import OAI.NumberTheory.Langlands.Profile.Mass

/-! Fire the beams from the patchwork pair `a, b n`. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Jet
open scoped Ac

variable {B : Base} [Ambient B.R] {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [IsCompactLie G]
    {L : ℝ} {t : Tape B.P L}

namespace BeamScene

open Patch Profile Filter
open scoped NNReal ENNReal

variable {l : t.Label G} {m : PrimeMotion B.P G} (h : BeamScene l m)
    {v : B.R.Place} {y : v.Eval}

omit [Ambient B.R] in
private theorem bump {c : ℝ} (hc : c ≠ 0)
    (hz : (Multiplicative.ofAdd c, 1) ∈ m.depthSupport y) :
    ∃ f : Profile G, f.ContactTest ∧
      (∀ H : ℝ≥0, Patch.Box (H • f) c 0.0001 H) ∧
      0 < m.contactDepth y f := by
  let z : TimeGroup G := (Multiplicative.ofAdd c, 1)
  have hne : 1 ≠ z := fun he => hc (congrArg (fun a => a.1.toAdd) he.symm)
  have ho : IsOpen {x : TimeGroup G | |x.1.toAdd-c| < 0.0001} :=
    isOpen_lt (by fun_prop) continuous_const
  obtain ⟨f,hf,hl,h1,hs⟩ := ContactTest.exists_bump isCompact_singleton hne ho
    (Set.singleton_subset_iff.mpr (by change |c-c| < _; simp; norm_num))
  refine ⟨f,hf, fun H => ⟨?_,fun x => mul_le_of_le_one_right H.prop (hl x)⟩,
    hz _ hf (by change 0 < f z; rw [h1 z rfl]; exact one_pos)⟩
  have ht : tsupport (H • f : Profile G) ⊆ tsupport f := by
    apply closure_mono
    intro x hx hz
    exact hx (by change (H:ℝ) * f x = 0; rw [hz,mul_zero])
  exact fun x hx => le_of_lt (hs (ht hx))

local notation "w" => (20 : ℝ)
local notation "k" => K l w
local notation "j" => J l m w
local notation "ga" => readGap y.point

include h

variable [Subsingleton G]

theorem patch_good {f : Profile G} (hf : Patch.Good f) : Good l w f :=
  ⟨h.prep.step hf.step, hf.lt.trans (by norm_num)⟩

theorem patch_ok {f g : Profile G} (hf : Patch.Good f) (hg : Patch.Good g)
    (hd : Disjoint (tsupport f) (tsupport g)) : l.BraidOK w 0 f g := by
  refine ⟨h.prep.zero,h.prep.step hf.step,h.prep.step hg.step,?_,?_⟩
  · ext x
    change min (f x) (g x) = 0
    by_cases hx : x ∈ tsupport f
    · rw [image_eq_zero_of_notMem_tsupport (Set.disjoint_left.mp hd hx)]
      exact min_eq_right (f.nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport hx]
      exact min_eq_left (g.nonneg _)
  · rw [zero_add,mass_add]
    linarith [hf.lt,hg.lt]

variable [SlopeKit B.R] [RectangleTheory]

private theorem split_side {c} (hc : |c| ≤ 0.0031) (h0 : c ≠ 0)
    (hle : s G c ≤ x G)
    (hz : (Multiplicative.ofAdd c, 1) ∈ m.depthSupport y) (d : ℝ) :
    ∀ᶠ n in atTop, readGap (fun M => y.trace M d) (j (x G) (b G n))
      ((k (p G n)).wall (k (s G c))) ≤ 0 := by
  obtain ⟨f,hf,box,pos⟩ := bump h0 hz
  obtain ⟨r, hr, hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp pos
  let H := d.toNNReal / r
  have he : ENNReal.ofReal d ≤ m.contactDepth y (H • f : Profile G) := by
    rw [h.contact.depth_smul_test y hf]
    apply le_trans _ (mul_le_mul_right hr'.le (H:ℝ≥0∞))
    rw [← ENNReal.coe_mul, div_mul_cancel₀ _ (by exact_mod_cast hr.ne')]
    exact le_rfl
  filter_upwards [eventually_ge_atTop 100, eventually_ge_atTop (H:ℝ)] with n hn hn'
  exact h.leg y (h.patch_good (b_good _ _)) (h.patch_good (x_good _)) (h.patch_good (p_good _ _))
    (h.patch_good (s_good _ _)) (h.patch_good (q_good _ _)) hle
    (.of_cover (b_covers_q _ hn hc)) (hf.smul H) (q_covers _ (box H) hn') he

variable [EvalPointKit B.R]

private theorem finish {n : ℝ} (hn : 100 ≤ n) {X} (hx : Good l w X)
    (box : Patch.Box X 0 0.0061 94)
    (hz : (Multiplicative.ofAdd n, 1) ∈ m.depthSupport y) :
    ga (j X (b G n)) (j X (a G)) ≤ ga (j X (b G n)) ((k (p G n)).wall (k X)) := by
  obtain ⟨f,hf,hbox,pos⟩ := bump (by linarith) hz
  let H : ℝ≥0 := ⟨0.5, by norm_num⟩
  exact h.tail y (h.patch_good (a_good _)) hx (h.patch_good (p_good _ _))
    (h.patch_good (e_good _)) (.of_cover (e_covers _ box)) (hf.smul H) (p_covers _ (hbox H))
    (by
      have ne : H ≠ 0 := (show (0 : ℝ≥0) < H from (show (0:ℝ)<0.5 by norm_num)).ne'
      rw [h.contact.depth_smul_test y hf]
      exact ENNReal.mul_pos (by exact_mod_cast ne) pos.ne')

theorem fire_single {n : ℝ} (hn : 100 ≤ n)
    (hz : (Multiplicative.ofAdd n, 1) ∈ m.depthSupport y) :
    ga (j (s G 0) (b G n)) (j (s G 0) (a G)) ≤ 0 := by
  have hs := h.patch_good (s_good G 0)
  exact (h.finish hn hs ((s_band G 0).mono (by norm_num) le_rfl) hz).trans_eq
    (readGap_of_le _ (h.rect₁ (h.patch_good (b_good _ _)) hs
      (h.patch_good (p_good _ _)) hs le_rfl (.of_cover (b_covers_p _ hn))))

theorem fire_double (hf : m.FiniteDepth v) (hz : ∀ z, z ∈ m.depthSupport y)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ga (j (x G) (b G n)) (j (x G) (a G)) ≤ ε := by
  have hs := h.patch_good (s_good G (-0.0031))
  have ht := h.patch_good (s_good G 0.0031)
  let M := (k (s G (-0.0031)) ⊔ k (s G 0.0031)).quot
  have loss : y.loss M < ⊤ :=
    h.record_finite (h.patch_ok (s_good _ _) (s_good _ _) (s_disjoint _)) (h.record hs ht)
      hf (s_disjoint _) y
  obtain ⟨d,hd,hd'⟩ : ∃ d : ℝ, 0 < d ∧ t.mult * 3 * (y.loss M).toReal ≤ ε*d :=
    ⟨_, lt_max_of_lt_left one_pos, (div_le_iff₀' hε).mp (le_max_right ..)⟩
  filter_upwards [eventually_ge_atTop 100,
    h.split_side (c := -0.0031) (by norm_num) (by norm_num)
      (fun z => le_add_of_nonneg_right ((s G _).nonneg z)) (hz _) d,
    h.split_side (c := 0.0031) (by norm_num) (by norm_num)
      (fun z => le_add_of_nonneg_left ((s G _).nonneg z)) (hz _) d]
    with n hn h1 h2
  have hx := h.patch_good (x_good G)
  refine (h.finish hn hx (x_box G) (hz _)).trans ?_
  apply le_of_mul_le_mul_right _ hd
  refine (h.combine y hd.le (h.patch_good (p_good G n)) hx hs ht rfl h1 h2).trans (le_trans ?_ hd')
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (p_good G n).lt.le h.mult_pos.le)
    ((ENNReal.ofReal_le_iff_le_toReal loss.ne).mp (y.trace_le_loss M d))
    (y.trace_nonneg ..) (mul_nonneg h.mult_pos.le (by norm_num))

end BeamScene
end OAI.NumberTheory.Langlands.FundamentalCurve
