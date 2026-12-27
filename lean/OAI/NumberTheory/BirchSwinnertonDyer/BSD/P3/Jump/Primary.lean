module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Meter
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Window
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.MassAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthBasic

/-! # Triangular spectra on the primary scale

Literal lattice calculations from Meter transfer to a window.
In an envelope where triangular basis terms fit individually, we have
an exact notion of support. Even outside the envelope there is a useful
upper bound by the frequency fraction.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Set _root_.CategoryTheory CategoryTheory

namespace BSD.P3.Jump
open SharedCat Clip Common.Hodge

variable {p : Nat.Primes} {ι : Type} [Fintype ι] {C : Type*} [Category* C] [Abelian C]
    [Length C] [Length.Complete C]

namespace Meter

variable (m : Meter p ι) (W : Window p C)

def exactSpec (hs : List (Clip ι)) : Subobject W.V :=
  W.pic m.ori (m.supp (cut hs))

def slopeSpec (r : ℝ) (hs : List (Clip ι)) : Subobject W.V :=
  W.pic m.ori (m.slope r hs)

variable (ha : Independent m.ori)
include ha

lemma exactSpec_le_slope {r} (hr : 0 ≤ r) (hs) :
    m.exactSpec W hs ≤ m.slopeSpec W r hs :=
  W.pic_mono ha (W.u_atTop ((eventually_gt_atTop 0).mono fun _ => m.supp_le_slope hr hs))

lemma size_slopeSpec_le {r} (hr : 0 < r) (hs) :
    size (m.slopeSpec W r hs) ≤ frac m.A (cut (hs.map (slack (W.D / r)))) * len W.V := by
  rw [slopeSpec, W.size_pic ha (m.replica_slope W.u_atTop _ _), W.len_V, ← mul_assoc]
  gcongr
  · exact W.wt_nonneg
  rw [mul_comm]
  exact m.mass_slope W.u_atTop hr W.D_nonneg hs


lemma slopeSpec_single (r h) :
    m.slopeSpec W r [h] = W.tube m.ori {(m.test r h).q} := by
  rw [slopeSpec, W.pic_levels ha]
  congr 1
  simp [Set.range, Subtype.exists, slopeTests]

lemma slopeSpec_nil (r) : m.slopeSpec W r [] = ⊤ := by
  rw [slopeSpec, W.pic_levels ha]
  simp [Set.range, Subtype.exists, W.tube_empty ha]

lemma exactSpec_nil : m.exactSpec W [] = ⊤ := by
  refine top_unique ?_
  rw [← m.slopeSpec_nil W ha 1]
  exact W.pic_mono ha (Eventually.of_forall fun _ _ _ => by simp [mem_supp])

lemma size_exactSpec_le (hs) :
    size (m.exactSpec W hs) ≤ frac m.A (cut hs) * len W.V := by
  have h := (m.slack_tendsto W.D_nonneg hs).mul_const W.wt
  simp only [show ∀ x, W.D * x * W.wt = x * len W.V by intro; rw [W.len_V]; ring] at h
  refine ge_of_tendsto h (Eventually.of_forall fun n => ?_)
  have hr : 0 < (n : ℝ) + 1 := by positivity
  exact (size_mono (m.exactSpec_le_slope W ha hr.le hs)).trans (m.size_slopeSpec_le W ha hr hs)

lemma size_exactSpec {hs} (hf : m.Fits (cut hs)) :
    size (m.exactSpec W hs) = frac m.A (cut hs) * len W.V := by
  refine le_antisymm (m.size_exactSpec_le W ha hs)
    (le_trans ?_ (W.le_size_pic ha _))
  rw [W.len_V, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ W.wt_nonneg
  rw [mul_comm]
  exact hf.mass_supp W.u_atTop _


lemma pic_split {S} (hf : m.Fits S) {X} (hx : m.Diag X) (hr : Replica W.u m.ori X) :
    W.pic m.ori X = W.pic m.ori (X ⊓ m.supp S) ⊔ W.pic m.ori (X ⊓ m.supp Sᶜ) :=
  W.pic_split ha hr (W.u_atTop ((eventually_gt_atTop 0).mono fun _ => hf.split hx))

lemma exactSpec_mono {hs ks} (hf : m.Fits (cut hs))
    (h : m.box ∩ cut hs ⊆ cut ks) :
    m.exactSpec W hs ≤ m.exactSpec W ks := by
  refine W.pic_mono ha (W.u_atTop ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn f hx k hk
  exact h ⟨hf.inside hn hx.1 hk (hx.2 k hk), hx.2 k hk⟩

lemma exactSpec_mono' {hs ks} (h : cut hs ⊆ cut ks) :
    m.exactSpec W hs ≤ m.exactSpec W ks :=
  W.pic_mono ha (Eventually.of_forall fun _ _ hx k hk => h (hx.2 k hk))


lemma split_exact {hs} (hr : Replica W.u m.ori (m.supp (cut hs))) (g : Clip ι)
    (hf : m.Fits (cut (g :: hs))) :
    m.exactSpec W hs = m.exactSpec W (g :: hs) ⊔ m.exactSpec W (-g :: hs) := by
  have le (h) : m.exactSpec W (h :: hs) ≤ m.exactSpec W hs :=
    m.exactSpec_mono' W ha (fun _ hx => ((mem_cut_cons ..).mp hx).2)
  apply le_antisymm _ (sup_le (le _) (le _))
  conv_lhs => rw [exactSpec, m.pic_split W ha hf (m.diag_supp _) hr]
  apply sup_le_sup
  · exact W.pic_mono ha (Eventually.of_forall fun _ => inf_le_right.trans inf_le_right)
  · refine W.pic_mono ha (Eventually.of_forall fun _ _ hx k hk => ?_)
    have hb := hx.2.1 k hk
    have hc := hx.2.2 k hk
    refine (mem_cut_cons ..).mpr ⟨(holds_or_neg ..).resolve_left fun he => ?_,hb⟩
    exact hc ((mem_cut_cons ..).mpr ⟨he,hb⟩)

lemma split_cons {hs} (hf : m.Fits (cut hs)) (g) :
    m.exactSpec W hs = m.exactSpec W (g :: hs) ⊔ m.exactSpec W (-g :: hs) :=
  m.split_exact W ha (hf.replica W.u_atTop) g
    (hf.mono (fun _ hx => ((mem_cut_cons ..).mp hx).2))


lemma disjoint_env {e : Clip ι} (hf : m.Fits (cut [e])) (he : e.w ≠ 0) :
    Disjoint (m.exactSpec W [e]) (m.exactSpec W [-e]) := by
  have hr : Replica W.u m.ori (m.supp (cut [])) := by
    rw [show m.supp (cut []) = fun _ => ⊤ by ext; simp [mem_supp]]
    exact replica_top W.u_atTop _
  have h := size_inf_add_size_sup (m.exactSpec W [e]) (m.exactSpec W [-e])
  rw [← m.split_exact W ha hr e hf, m.exactSpec_nil W ha, size_top] at h
  rw [disjoint_iff, ← size_eq_zero]
  apply le_antisymm _ (size_nonneg _)
  apply nonpos_of_add_le_left
  rw [h]
  refine (add_le_add (m.size_exactSpec_le W ha _) (m.size_exactSpec_le W ha _)).trans ?_
  rw [← add_mul, frac.add_clip _ _ he, cut_nil, frac.univ m.pos, one_mul]


/-- Restricting a tube to an exact envelope. -/
lemma inf_env {e : Clip ι} (hf : m.Fits (cut [e])) (he : e.w ≠ 0)
    {r} (hr : 0 ≤ r) (g) :
    m.slopeSpec W r [g] ⊓ m.exactSpec W [e] ≤ m.slopeSpec W r [g,e] := by
  have hu : W.pic m.ori (m.slope r [g] ⊓ m.supp (cut [e])) ≤ m.exactSpec W [e] :=
    W.pic_mono ha (Eventually.of_forall fun _ => inf_le_right.trans inf_le_right)
  have hv : W.pic m.ori (m.slope r [g] ⊓ m.supp (cut [e])ᶜ) ≤ m.exactSpec W [-e] := by
    refine W.pic_mono ha (Eventually.of_forall fun _ _ hx k hk => ?_)
    have h := hx.2.2 k hk
    rw [mem_compl_iff, mem_cut_cons, cut_nil, and_iff_left (mem_univ _)] at h
    rw [mem_cut_cons, cut_nil]
    exact ⟨(holds_or_neg ..).resolve_left h,trivial⟩
  rw [slopeSpec, m.pic_split W ha hf (m.diag_slope _ _)
    (m.replica_slope W.u_atTop _ _), sup_inf_assoc_of_le _ hu,
    ((m.disjoint_env W ha hf he).symm.mono_left hv).eq_bot, sup_bot_eq]
  refine W.pic_mono ha (W.u_atTop ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn f hx
  have hg := hx.2.1
  have he := m.supp_le_slope hr [e] hn (show f ∈ _ from ⟨hx.1,hx.2.2⟩)
  simpa [mem_slope] using And.intro hg he


end Meter

/-- Valuation lower bound (real). -/
def Bound (a : ℝ) (x : Cp p) : Prop := ↑a ≤ valp p x

namespace Bound

variable {a b : ℝ} {x y : Cp p}

lemma mono (hx : Bound a x) (h : b ≤ a) : Bound b x :=
  (WithTop.coe_le_coe.mpr h).trans hx

lemma zero : Bound a (0 : Cp p) := by simp [Bound]

lemma one : Bound 0 (1 : Cp p) := by simp [Bound]

lemma norm : Bound 0 x ↔ ‖x‖ ≤ 1 := valp_nonneg p

lemma mul (hx : Bound a x) (hy : Bound b y) : Bound (a + b) (x * y) := by
  unfold Bound; rw [WithTop.coe_add, AddValuation.map_mul]; exact add_le_add hx hy

lemma pow (hx : Bound a x) (n : ℕ) : Bound (n * a) (x^n) := by
  unfold Bound; rw [← nsmul_eq_mul, WithTop.coe_nsmul, AddValuation.map_pow]
  exact nsmul_le_nsmul_right hx n

lemma add (hx : Bound a x) (hy : Bound a y) : Bound a (x + y) :=
  (le_min hx hy).trans ((valp p).map_add ..)

lemma neg (hx : Bound a x) : Bound a (-x) := by simpa [Bound] using hx

lemma sub (hx : Bound a x) (hy : Bound a y) : Bound a (x - y) :=
  sub_eq_add_neg x y ▸ hx.add hy.neg

variable {α : Type*}

lemma sum {s : Finset α} {f : α → Cp p} (hf : ∀ i ∈ s, Bound a (f i)) :
    Bound a (∑ i ∈ s, f i) :=
  (valModule p _ a).sum_mem hf

lemma prod {s : Finset α} {f : α → Cp p} {g : α → ℝ}
    (hf : ∀ i ∈ s, Bound (g i) (f i)) :
    Bound (∑ i ∈ s, g i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using one
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (hf i (by simp)).mul (ih fun j hj => hf j (by simp [hj]))

open MvPolynomial
lemma eval_unit {f : MvPolynomial α (Cp p)} (hf : ∀ k, Bound a (AddMonoidAlgebra.coeff f k))
    {x : α → Cp p} (hx : ∀ i, ‖x i‖ ≤ 1) : Bound a (eval x f) := by
  rw [f.as_sum, map_sum]
  refine sum fun k _ => ?_
  rw [eval_monomial, Finsupp.prod]
  have hp := prod (s := k.support) (fun i _ => (norm.mpr (hx i)).pow (k i))
  simpa using (hf k).mul hp

end Bound

namespace Tri
open MvPolynomial

variable (T : Tri ι (Cp p))

/-- Weighted region estimate uniform in the weights, on the unit polydisc. -/
lemma bound_level {x} (hx : ∀ i, ‖x i‖ ≤ 1) {w v : ι → ℝ} (hw : w ≤ v) (hv : 0 ≤ v)
    (hr : x ∈ T.region w) {s} {f} (hf : f ∈ T.level w s) :
    Bound (s - weight v T.d) (eval x f) := by
  rw [← T.repr_sum f, map_sum]
  refine Bound.sum fun k _ => ?_
  rw [smul_eq_C_mul, map_mul, eval_C, mono, map_prod]

  rw [show s - weight v T.d = (s - weight w k) + (weight w k - weight v T.d) by ring]
  refine Bound.mul (hf k) ?_
  rw [weight, weight, ← Finset.sum_sub_distrib]
  refine Bound.prod fun i _ => ?_
  rw [map_mul, map_pow, map_pow, eval_X]
  refine ((Bound.pow (hr i) _).mul ((Bound.norm.mpr (hx i)).pow _)).mono ?_
  rw [mul_zero, add_zero]
  let a := k i / T.d i
  let b := k i % T.d i
  have e : (k i : ℝ) = (T.d i : ℝ) * a + b := by
    exact_mod_cast (Nat.div_add_mod (k i) (T.d i)).symm
  have h : w i * (b : ℝ) ≤ v i * T.d i :=
    mul_le_mul (hw i) (by exact_mod_cast (Nat.mod_lt (k i) (T.pos i)).le)
      (by positivity) (hv i)
  change _ ≤ (a : ℝ) * _
  rw [e]; linarith

end Tri

namespace Meter

variable (m : Meter p ι) (W : Window p C) (ha : Independent m.ori)

include ha in
lemma exactSpec_le_tube {hs} (hf : m.Fits (cut hs))
    (U : Set (ι → Cp p)) {r} (hr : 0 ≤ r) (b : ℝ)
    (hu : ∀ x ∈ U, ∀ i, ‖x i‖ ≤ 1)
    (v : ι → ℝ) (hv : 0 ≤ v)
    (h : ∀ x ∈ U, ∃ w ≤ v, x ∈ m.T.region (m.wgt r w) ∧
      ∀ y ∈ m.box ∩ cut hs, b ≤ w ⬝ᵥ y) :
    m.exactSpec W hs ≤ W.tube m.ori {(U,r * b)} := by
  apply W.pic_le ha
  rw [singleton_subset_iff]
  intro c hc
  change c < r * b at hc
  apply W.u_atTop
  filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (Tri.weight (m.wgt r v) m.T.d / (r*b - c)))]
    with n hn hn' f hy x hx
  obtain ⟨w,hw,hxw,hb⟩ := h x hx
  refine Bound.mono (m.T.bound_level (s := n * (r*b)) (v := m.wgt r v)
    (hu _ hx) ?_ ?_ hxw ?_) ?_
  · intro i; unfold wgt; have := m.spos i
    gcongr; exact hw i
  · intro i; change 0 ≤ r * v i / _
    have hi : 0 ≤ v i := hv i; have := m.spos i
    positivity

  · rw [Tri.mem_level]
    intro k
    by_cases hk : k ∈ (m.rep f).support
    · refine Bound.mono (Bound.norm.mpr (m.rep_int hy.1 k)) ?_
      rw [m.weight_eq _ _ hn, sub_nonpos]
      gcongr
      exact hb _ ⟨hf.inside hn hy.1 hk (hy.2 k hk), hy.2 k hk⟩
    · change _ ≤ valp p (m.rep f k)
      simp [Finsupp.notMem_support_iff.mp hk]
  · linarith [(div_le_iff₀ (sub_pos.mpr hc)).mp hn']

include ha in
/-- Leakage estimate at finite slope, for a cut whose slack region fits. -/
lemma leakage {r} (hr : 0 < r) (hs)
    (hf : m.Fits (cut (hs.map (slack (W.D / r))))) :
    m.slopeSpec W r hs ≤ m.exactSpec W (hs.map (slack (W.D / r))) := by
  rw [slopeSpec, m.pic_split W ha hf (m.diag_slope _ _)
    (m.replica_slope W.u_atTop _ _)]
  apply sup_le
  · exact W.pic_mono ha (Eventually.of_forall fun _ => inf_le_right.trans inf_le_right)
  apply le_trans _ bot_le
  rw [← W.tail_D, ← W.tube_unit ha]
  apply W.pic_le ha
  rw [singleton_subset_iff]
  intro c hc
  change c < W.D at hc
  apply W.u_atTop
  filter_upwards [eventually_gt_atTop 0] with n hn f hx x hu
  have hf : f ∈ tailLat p m.ori W.D n := by
    refine m.detect hn hx.1 fun k _ => ?_
    by_cases hk : k ∈ (m.rep f).support
    · exact m.slope_tail hr hs W.D hn hx.2.1 k (hx.2.2 k hk)
    · simp [Finsupp.notMem_support_iff.mp hk]
  exact (Bound.eval_unit hf.2 hu).mono (by gcongr)


/-- Weight admissible for degree preservation. -/
def Valid (w : ι → ℝ) : Prop := m.T.Valid (m.wgt 1 w)

lemma mono_valid {w} (hw : m.Valid w) {n} (hn : 0 < n) (a : ι → ℕ)
    {k} (hk : k ∈ (m.T.mono a).support) :
    w ⬝ᵥ m.fr n k ≤ w ⬝ᵥ m.fr n a := by
  have h := m.T.mono_valid hw a k hk
  rwa [m.weight_eq _ _ hn, m.weight_eq _ _ hn, one_mul, one_mul,
    mul_le_mul_iff_right₀ (by positivity)] at h

lemma valid_bound {w} (hw : m.Valid w) {n} (hn : 0 < n) {b} {f : MvPolynomial ι (Cp p)}
    (h : ∀ k ∈ f.support, w ⬝ᵥ m.fr n k ≤ b)
    {k} (hk : k ∈ (m.rep f).support) :
    w ⬝ᵥ m.fr n k ≤ b := by
  have h' := (m.T.weight_le_iff hw f (n * b))
  simp only [m.weight_eq _ _ hn, one_mul, mul_le_mul_iff_right₀
    (show (0 : ℝ) < n by positivity)] at h'
  exact h'.mpr h k hk


lemma fits_of_valid [DecidableEq ι] {S}
    (h : ∀ i, m.Valid (Pi.single i 1) ∨ ∃ w, m.Valid w ∧
      ∀ x ∈ S, 0 ≤ x → ∀ y, 0 ≤ y → w ⬝ᵥ y ≤ w ⬝ᵥ x → y i ≤ m.A i) :
    m.Fits S where
  mono_mem hn k hk := by
    rw [mem_cube]
    refine ⟨fun j hj => (m.mem_box hn j).mp ⟨m.fr_nonneg _ _,fun i => ?_⟩,m.T.mono_norm k⟩
    rcases h i with hv | ⟨w,hv,hb⟩
    · have he := m.mono_valid hv hn k hj
      simp only [single_dotProduct, one_mul] at he
      exact he.trans (hk.1.2 i)
    · exact hb _ hk.2 hk.1.1 _ (m.fr_nonneg _ _) (m.mono_valid hv hn k hj)
  inside {n} hn {f} hf {k} hk hs := by
    refine ⟨m.fr_nonneg _ _, fun i => ?_⟩
    rcases h i with hv | ⟨w,hv,hb⟩
    · have hvb : ∀ j ∈ f.support, Pi.single i 1 ⬝ᵥ m.fr n j ≤ m.A i := by
        intro j hj; simp
        exact ((m.mem_box hn j).mpr (((mem_cube ..).mp hf).1 j hj)).2 i
      simpa using m.valid_bound hv hn hvb hk
    · exact hb _ hs (m.fr_nonneg _ _) _ (m.fr_nonneg _ _) le_rfl

end Meter
end BSD.P3.Jump

end OAI.NumberTheory.BirchSwinnertonDyer
