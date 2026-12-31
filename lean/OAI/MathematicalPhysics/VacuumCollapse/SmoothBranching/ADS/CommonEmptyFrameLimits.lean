module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyJetBound
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Limits and compactness in frame calculus

A pointwise limit of C¹ functions with locally uniform convergence of
frame derivatives is C¹ with those frame derivatives. Also higher
order limits and subsequential compactness.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped Extensions.Matrix

open Set Filter Matrix
open scoped ContDiff Matrix.Norms.Elementwise Topology

sb_fix_matrix

variable {m p : ℕ} {M : Mfd m} {fr : M → Mat m p} {co : M → Mat p m}
  {ι : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ι → M → E} {g : M → E} {l : Filter ι} {s : Set M} {x : M}
  {k : ℕ}

namespace IsDFrame
variable (H : IsDFrame M fr co)
include H

omit H in
private lemma tendsto_assemble {I : Type*} {l : Filter I}
    {A : I → Mat p m} {v : I → Fin p → E} {B : Mat p m} {w : Fin p → E}
    (ha : Tendsto A l (𝓝 B)) (hv : Tendsto v l (𝓝 w)) :
    Tendsto (fun j => frAssemble (A j) (v j)) l (𝓝 (frAssemble B w)) := by
  have hc : Continuous (fun z : Mat p m × (Fin p → E) => frAssemble z.1 z.2) :=
    (contDiff_frAssemble (k := 1)).continuous
  have h := hc.continuousAt.tendsto.comp (ha.prodMk_nhds hv)
  exact h

lemma hasMDerivAt_limit [l.NeBot] {v : Fin p → E}
    (hf : ∀ᶠ z : ι × M in l ×ˢ 𝓝 x, CmAt M 1 (f z.1) z.2)
    (hg : ∀ᶠ y in 𝓝 x, Tendsto (fun j => f j y) l (𝓝 (g y)))
    (hv : ∀ i, Tendsto (fun z : ι × M => frD M fr i (f z.1) z.2)
      (l ×ˢ 𝓝 x) (𝓝 (v i))) :
    HasMDerivAt M g (frAssemble (co x) v) x ∧
    ∀ i, frD M fr i g x = v i := by
  let e := M.chart x
  have hx : x ∈ e.source := M.mem _
  have he : IsChart M 1 e := H.reg.isChart x
  let z := e x
  have hz : z ∈ e.target := e.map_source hx
  have hex : e.symm z = x := e.left_inv hx
  have ht := e.tendsto_symm hx
  have hp : Tendsto (Prod.map id e.symm) (l ×ˢ 𝓝 z) (l ×ˢ 𝓝 x) := tendsto_id.prodMap ht
  let A := fun y => co (e.symm y) * jac (flat m) M e.symm y
  let D := fun j y => frAssemble (A y) (fun i => frD M fr i (f j) (e.symm y))
  let d := frAssemble (A z) v
  have hc : ContinuousAt A z :=
    (cmAt_flat_iff.mp (show CmAt (flat m) 1 A z from
      ((H.regular.isChart x).symm_cdAt hz).co_mat H le_top)).continuousAt
  have hd₁ : Tendsto (fun w : ι × V m => A w.2) (l ×ˢ 𝓝 z) (𝓝 (A z)) :=
    hc.tendsto.comp tendsto_snd
  have hd₂ : Tendsto (fun (w : ι × V m) i => frD M fr i (f w.1) (e.symm w.2))
      (l ×ˢ 𝓝 z) (𝓝 v) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have hh := (hv i).comp hp
    exact hh
  have hD : Tendsto (fun (w : ι × V m) => D w.1 w.2) (l ×ˢ 𝓝 z) (𝓝 d) :=
    tendsto_assemble hd₁ hd₂
  have hu : TendstoUniformlyOnFilter D (fun _ => d) l (𝓝 z) :=
    (tendsto_const_nhds.prodMk_nhds hD).mono_right (nhds_le_uniformity d)
  have hd : HasMDerivAt M g (frAssemble (co x) v) x := by
    rw [← hex]
    apply (hasMDerivAt_assemble_chart he hz).mpr
    refine hasFDerivAt_of_tendstoUniformlyOnFilter
      (g' := fun _ => d) (g := g ∘ e.symm)
      (f := fun j => f j ∘ e.symm) hu ?_ (ht.eventually hg)
    filter_upwards [hp.eventually hf, tendsto_snd (e.open_target.mem_nhds hz)] with w hw hw'
    change CmAt M 1 (f w.1) (e.symm w.2) at hw
    apply (hasMDerivAt_assemble_chart (A := co (e.symm w.2))
      (w := fun i => frD M fr i (f w.1) (e.symm w.2)) he hw').mp
    rw [H.assemble]
    exact hw.hasMDerivAt le_rfl
  refine ⟨hd, fun i => ?_⟩
  have hfr (j) : Tendsto (fun b => frD M fr j (f b) x) l (𝓝 (v j)) :=
    (hv j).comp (tendsto_id.prodMk (tendsto_const_nhds (x := x)))
  let w := (fr x).col i
  simp only [frD, hd.mderiv, frAssemble_apply]
  refine tendsto_nhds_unique ?_ (hfr i)
  have heq : (fun b => frD M fr i (f b) x) =
      fun b => ∑ j, (co x *ᵥ w) j • frD M fr j (f b) x :=
    funext fun b => H.expand (f := f b) w
  rw [heq]
  exact tendsto_finsetSum _ fun j _ => tendsto_const_nhds.smul (hfr j)

lemma cmAt_limit [l.NeBot] {W : Fin p → M → E}
    (hs : IsOpen s)
    (hf : ∀ᶠ j in l, ∀ x ∈ s, CmAt M 1 (f j) x)
    (hg : ∀ x ∈ s, Tendsto (fun j => f j x) l (𝓝 (g x)))
    (hd : ∀ i, TendstoLocallyUniformlyOn (fun j => frD M fr i (f j)) (W i) l s) :
    ∀ x ∈ s, CmAt M 1 g x ∧ ∀ i, frD M fr i g x = W i x := by
  have hc (i) : ContinuousOn (W i) s :=
    (hd i).continuousOn (Eventually.frequently (hf.mono fun j hj x hx =>
      (((hj x hx).frD H i (r := 0) (by simp)).continuousAt).continuousWithinAt))
  have ha (x) (hx : x ∈ s) := H.hasMDerivAt_limit
    (f := f) (g := g) (x := x) (l := l) (v := fun i => W i x)
    (by
      filter_upwards [tendsto_fst.eventually hf, tendsto_snd (hs.mem_nhds hx)]
        with z hz hz'
      exact hz _ hz')
    (mem_of_superset (hs.mem_nhds hx) hg)
    (fun i => (((hc i).continuousAt (hs.mem_nhds hx)).tendsto.comp tendsto_snd).congr_uniformity
      ((hs.tendstoLocallyUniformlyOn_iff_forall_tendsto.mp (hd i)) x hx))
  intro x hx
  refine ⟨?_, (ha x hx).2⟩
  have hW : ∀ i, CmAt M (0 : ℕ) (W i) x := by
    intro i
    rw [Nat.cast_zero]
    exact (cmOn_zero.mpr (hc i)).cmAt (hs.mem_nhds hx)
  simpa only [Nat.cast_zero, zero_add] using H.cmAt_succ_of_assemble
    (f := g) (mem_of_superset (hs.mem_nhds hx) (fun y hy => (ha y hy).1)) hW

lemma cmAt_limit_jet [l.NeBot] {w : List (Fin p) → M → E}
    (hs : IsOpen s) (hf : ∀ᶠ j in l, ∀ x ∈ s, CmAt M k (f j) x)
    (hd : ∀ is : List (Fin p), is.length ≤ k →
      TendstoLocallyUniformlyOn (fun j => frDs M fr is (f j)) (w is) l s) :
    (∀ x ∈ s, CmAt M k (w []) x) ∧
    ∀ is : List (Fin p), is.length ≤ k → EqOn (frDs M fr is (w [])) (w is) s := by
  induction k generalizing f w with
  | zero =>
    constructor
    · have hc : ContinuousOn (w []) s :=
        (hd [] le_rfl).continuousOn (Eventually.frequently (hf.mono fun j hj x hx =>
          (hj x hx).continuousAt.continuousWithinAt))
      rw [Nat.cast_zero]
      exact fun _ hx => (cmOn_zero.mpr hc).cmAt (hs.mem_nhds hx)
    · rintro (_ | _) hi
      · exact fun _ _ => rfl
      · simp at hi
  | succ k ih =>
    have h1 : (1 : ℕ∞ω) ≤ (k.succ : ℕ) := by
      rw [Nat.cast_succ]
      exact self_le_add_left ..
    have hfirst := H.cmAt_limit (W := fun i => w [i]) (f := f) (g := w []) (l := l) hs
      (hf.mono fun _ hj x hx => (hj x hx).of_le h1)
      (fun _ hx => (hd [] k.succ.zero_le).tendsto_at hx)
      (fun i => hd [i] (Nat.succ_le_succ k.zero_le))
    have hi (i : Fin p) := ih (w := fun is => w (is ++ [i]))
      (f := fun j => frD M fr i (f j)) (hf.mono fun _ hj x hx =>
        (hj x hx).frD H i (by rw [Nat.cast_succ]))
      (by
        intro is his
        simpa only [frDs_snoc] using hd (is ++ [i]) (by simpa))
    have he (i : Fin p) {x : M} (hx : x ∈ s) :
        frD M fr i (w []) =ᶠ[𝓝 x] w [i] :=
      mem_of_superset (hs.mem_nhds hx) (fun y hy => (hfirst y hy).2 i)
    constructor
    · rw [Nat.cast_succ]
      exact fun x hx => H.cmAt_succ (hfirst x hx).1 fun i =>
        ((hi i).1 x hx).congr_of_eventuallyEq (he i hx)
    · intro is his x hx
      induction is using List.reverseRecOn with
      | nil => rfl
      | append_singleton is i _ =>
        rw [frDs_snoc, frDs_congr fr _ (he i hx)]
        exact (hi i).2 is (by simpa using his) hx

lemma cmAt_limit_smooth [l.NeBot] {w : List (Fin p) → M → E}
    (hs : IsOpen s) (hf : ∀ᶠ j in l, ∀ x ∈ s, CmAt M ∞ (f j) x)
    (hd : ∀ is, TendstoLocallyUniformlyOn (fun j => frDs M fr is (f j)) (w is) l s) :
    (∀ x ∈ s, CmAt M ∞ (w []) x) ∧
    ∀ is, EqOn (frDs M fr is (w [])) (w is) s := by
  have hh (k : ℕ) := H.cmAt_limit_jet hs (hf.mono fun _ hj x hx => (hj x hx).order k)
    (fun is _ => hd is)
  exact ⟨fun x hx => cmAt_infty.mpr fun k => (hh k).1 x hx,
    fun is => (hh _).2 is le_rfl⟩

end IsDFrame

/-! ### Compactness -/

section

variable {X : Type*} [TopologicalSpace X] {s : Set X}
omit [NormedSpace ℝ E]

/-- Pointwise convergence upgrades under equicontinuity. -/
lemma local_limit_equicont [l.NeBot] {f : ι → X → E} {g : X → E}
    (he : ∀ x ∈ s, ∀ ε > 0, ∀ᶠ y in 𝓝[s] x, ∀ j, dist (f j x) (f j y) < ε)
    (hg : ∀ x ∈ s, Tendsto (fun j => f j x) l (𝓝 (g x))) :
    TendstoLocallyUniformlyOn f g l s := by
  refine Metric.tendstoLocallyUniformlyOn_iff.mpr fun ε hε x hx => ?_
  have h3 : 0 < ε / 3 := by positivity
  refine ⟨_, inter_mem self_mem_nhdsWithin (he x hx _ h3), ?_⟩
  filter_upwards [(Metric.tendsto_nhds.mp (hg x hx)) _ h3] with j hj y hy
  have hd : dist (g x) (g y) ≤ ε / 3 :=
    le_of_tendsto ((hg x hx).dist (hg y hy.1)) (Eventually.of_forall fun k => (hy.2 k).le)
  rw [dist_comm] at hd hj
  calc
    _ ≤ dist (g y) (g x) + dist (g x) (f j x) + dist (f j x) (f j y) := dist_triangle4 ..
    _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add_of_le_of_lt hd hj) (hy.2 j)
    _ = ε := by ring

open TopologicalSpace

lemma exists_subseq_local [SecondCountableTopology X] [ProperSpace E]
    {f : ι → ℕ → X → E} [Countable ι]
    (he : ∀ i x, x ∈ s → ∀ ε > 0, ∀ᶠ y in 𝓝[s] x,
      ∀ j, dist (f i j x) (f i j y) < ε)
    (hb : ∀ i x, x ∈ s → ∃ C, ∀ j, ‖f i j x‖ ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ι → X → E,
      ∀ i, TendstoLocallyUniformlyOn (fun j => f i (φ j)) (g i) atTop s := by
  obtain ⟨d, hd, hdense⟩ := exists_countable_dense s
  have : Countable d := hd.to_subtype
  let u (j : ℕ) (p : ι × d) := f p.1 j p.2.val.val
  choose C hC using (show ∀ p, ∃ C, ∀ j, ‖u j p‖ ≤ C from
    fun p => hb p.1 _ p.2.val.property)
  obtain ⟨a, -, φ, hφ, ha⟩ :=
    (isCompact_univ_pi (fun p => isCompact_closedBall (0 : E) (C p))).tendsto_subseq
      (x := u) (fun j p _ => by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hC p j)
  have hl (i : ι) (x : X) (hx : x ∈ s) : CauchySeq (fun j => f i (φ j) x) := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    have h3 : 0 < ε / 3 := by positivity
    have ht : Tendsto ((↑) : s → X) (𝓝 (⟨x, hx⟩ : s)) (𝓝[s] x) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        continuous_subtype_val.continuousAt (Eventually.of_forall Subtype.property)
    obtain ⟨y, hy, hyd⟩ := mem_closure_iff_nhds.mp (hdense ⟨x, hx⟩) _
      (ht.eventually (he i x hx _ h3))
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp
      (tendsto_pi_nhds.mp ha (i, ⟨y, hyd⟩)).cauchySeq _ h3
    refine ⟨N, fun j hj l hl => ?_⟩
    calc
      _ ≤ _ := dist_triangle4 _ (f i (φ j) y) (f i (φ l) y) _
      _ < ε / 3 + ε / 3 + ε / 3 :=
        add_lt_add (add_lt_add (hy _) (hN j hj l hl)) (by rw [dist_comm]; exact hy _)
      _ = ε := by ring
  choose! g hg using fun i x hx => cauchySeq_tendsto_of_complete (hl i x hx)
  exact ⟨φ, hφ, g, fun i => local_limit_equicont
    (fun x hx ε hε => (he i x hx ε hε).mono fun _ hy j => hy (φ j)) (hg i)⟩

end

namespace JetBound

lemma local_lipschitz (hf : NiceN M 1 f s) (hs : IsOpen s) (hx : x ∈ s) :
    ∃ C : ℝ, ∀ᶠ y in 𝓝 x, ∀ i, dist (f i x) (f i y) ≤ C * dist (M.chart x x) (M.chart x y) := by
  let e := M.chart x
  let z := e x
  have hx' : x ∈ e.source := M.mem x
  have hz : z ∈ e.target := e.map_source hx'
  obtain ⟨C, hC⟩ := hf.bdd x x hx hx'
  rw [hs.nhdsWithin_eq hx] at hC
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (e.open_target.mem_nhds hz)
      ((e.tendsto_symm hx') (inter_mem (hs.mem_nhds hx) hC)))
  refine ⟨C, ?_⟩
  filter_upwards [e.open_source.mem_nhds hx', (e.continuousAt hx') (Metric.ball_mem_nhds z hr)]
    with y hy hy' i
  have hd (u) (hu : u ∈ Metric.ball z r) :
      DifferentiableAt ℝ (f i ∘ e.symm) u ∧ ‖_root_.fderiv ℝ (f i ∘ e.symm) u‖ ≤ C := by
    have hut : u ∈ e.target := (hball hu).1
    rw [← e.right_inv hut]
    refine ⟨((hf.cmAt_n i _ (hball hu).2.1).chart_at
      (e.map_target hut)).differentiableAt (by simp), ?_⟩
    exact (fderiv_le_jnorm (k := 1) le_rfl).trans ((hball hu).2.2 i)
  have hb := (convex_ball z r).norm_image_sub_le_of_norm_fderiv_le
    (fun u hu => (hd u hu).1) (fun u hu => (hd u hu).2) (x := e y) hy'
    (y := e x) (Metric.mem_ball_self hr)
  rw [Function.comp_apply, Function.comp_apply, e.left_inv hx', e.left_inv hy] at hb
  rw [dist_eq_norm, dist_eq_norm]
  exact hb

lemma equicont (hf : NiceN M 1 f s) (hs : IsOpen s) (hx : x ∈ s) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝[s] x, ∀ i, dist (f i x) (f i y) < ε := by
  obtain ⟨C, hC⟩ := hf.local_lipschitz hs hx
  have hc : ContinuousAt (fun y => C * dist (M.chart x x) (M.chart x y)) x :=
    continuousAt_const.mul
      (continuousAt_const.dist ((M.chart x).continuousAt (M.mem x)))
  rw [hs.nhdsWithin_eq hx]
  filter_upwards [hC, hc.eventually (gt_mem_nhds (a := ε) (by simpa))] with _ hb hd i
  exact (hb i).trans_lt hd

lemma bdd_each {k : ℕ∞ω} {n : ℕ} (hf : JetBound M k n f s) (hx : x ∈ s) :
    ∃ C, ∀ i, ‖f i x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hf.bdd_norm hx
  exact ⟨C, hC.self_of_nhdsWithin hx⟩

end JetBound

namespace IsDFrame

variable [ProperSpace E] {f : ℕ → M → E} (H : IsDFrame M fr co)
include H

private lemma extract_aux {k : ℕ∞ω} (hs : IsOpen s)
    (hf : ∀ n : ℕ, n ≤ k → NiceN M (n+1) f s) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : M → E,
      (∀ n : ℕ, n ≤ k → ∀ x ∈ s, CmAt M n g x) ∧
      ∀ is : List (Fin p), is.length ≤ k →
        TendstoLocallyUniformlyOn
          (fun j => frDs M fr is (f (φ j))) (frDs M fr is g) atTop s := by
  classical
  let I := {is : List (Fin p) // (is.length : ℕ∞ω) ≤ k}
  let u (i : I) (j : ℕ) := frDs M fr i.val (f j)
  have hu (i : I) : NiceN M 1 (u i) s :=
    (hf i.val.length i.property).frDs' H i.val (by omega)
      (by rw [Nat.cast_add, Nat.cast_one, add_comm]) le_rfl
  obtain ⟨φ, hφ, v, hv⟩ := exists_subseq_local (f := u)
    (fun i _ hx _ hε => (hu i).equicont hs hx hε)
    (fun i _ hx => (hu i).bdd_each hx)
  let w (is : List (Fin p)) : M → E :=
    if h : (is.length : ℕ∞ω) ≤ k then v ⟨is, h⟩ else 0
  have hw (is : List (Fin p)) (h : (is.length : ℕ∞ω) ≤ k) :
      TendstoLocallyUniformlyOn (fun j => frDs M fr is (f (φ j))) (w is) atTop s := by
    rw [show w is = _ from dite_eq_left h]
    exact hv ⟨is, h⟩
  have hh (n : ℕ) (hn : n ≤ k) := H.cmAt_limit_jet
    (f := fun j => f (φ j)) (l := atTop) (k := n) (w := w) hs
    (Eventually.of_forall fun j x hx =>
      ((hf n hn).cmAt_n (φ j) x hx).of_le (Nat.cast_le.mpr n.le_succ))
    (fun is hi => hw is ((Nat.cast_le.mpr hi).trans hn))
  exact ⟨φ, hφ, w [], fun n hn => (hh n hn).1, fun is hi =>
    (hw is hi).congr_right ((hh _ hi).2 is le_rfl).symm⟩

/-- A bounded sequence at order `k+1` has a convergent subsequence at order `k`. -/
lemma extract_jet (hs : IsOpen s) (hf : NiceN M (k+1) f s) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : M → E,
      (∀ x ∈ s, CmAt M k g x) ∧
      ∀ is : List (Fin p), is.length ≤ k →
        TendstoLocallyUniformlyOn
          (fun j => frDs M fr is (f (φ j))) (frDs M fr is g) atTop s := by
  obtain ⟨φ, hφ, g, hg, hv⟩ := H.extract_aux (k := k) hs
    (fun _ hn => (hf.of_le (Nat.succ_le_succ (Nat.cast_le.mp hn))).niceN)
  exact ⟨φ, hφ, g, hg k le_rfl, fun is hi => hv is (Nat.cast_le.mpr hi)⟩

/-- A smoothly bounded sequence has a smoothly convergent subsequence. -/
lemma extract_smooth (hs : IsOpen s) (hf : ∀ n, NiceN M n f s) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : M → E,
      (∀ x ∈ s, CmAt M ∞ g x) ∧
      ∀ is, TendstoLocallyUniformlyOn
        (fun j => frDs M fr is (f (φ j))) (frDs M fr is g) atTop s := by
  obtain ⟨φ, hφ, g, hg, hv⟩ := H.extract_aux (k := ∞) hs (fun n _ => hf (n+1))
  exact ⟨φ, hφ, g, fun x hx => cmAt_infty.mpr fun n => hg n nat_le_infty x hx,
    fun is => hv is nat_le_infty⟩

end IsDFrame

/-! ### Summation -/

namespace IsDFrame

variable [CompleteSpace E] (H : IsDFrame M fr co)
include H

/-- Termwise derivatives through order `k`. -/
lemma tsum_jet (hs : IsOpen s) (hf : ∀ i x, x ∈ s → CmAt M k (f i) x)
    (h : ∀ is : List (Fin p), is.length ≤ k →
      ∃ C : ι → ℝ, Summable C ∧ ∀ i x, x ∈ s → ‖frDs M fr is (f i) x‖ ≤ C i) :
    (∀ x ∈ s, CmAt M k (fun y => ∑' i, f i y) x) ∧
    ∀ is : List (Fin p), is.length ≤ k →
      EqOn (frDs M fr is (fun y => ∑' i, f i y))
        (fun y => ∑' i, frDs M fr is (f i) y) s := by
  classical
  refine H.cmAt_limit_jet (f := fun (t : Finset ι) y => ∑ i ∈ t, f i y)
    (w := fun is y => ∑' i, frDs M fr is (f i) y) (l := atTop) hs
    (Eventually.of_forall fun _ x hx => CmAt.sum fun i _ => hf i x hx) ?_
  intro is hi
  obtain ⟨C, hC, hb⟩ := h is hi
  exact (tendstoUniformlyOn_tsum hC hb).tendstoLocallyUniformlyOn.congr
    (fun _ _ hx => (H.frDs_sum is (fun i _ => (hf i _ hx).of_le (Nat.cast_le.mpr hi))).symm)

lemma tsum_smooth (hs : IsOpen s) (hf : ∀ i x, x ∈ s → CmAt M ∞ (f i) x)
    (h : ∀ is, ∃ C : ι → ℝ, Summable C ∧ ∀ i x, x ∈ s → ‖frDs M fr is (f i) x‖ ≤ C i) :
    (∀ x ∈ s, CmAt M ∞ (fun y => ∑' i, f i y) x) ∧
    ∀ is, EqOn (frDs M fr is (fun y => ∑' i, f i y))
      (fun y => ∑' i, frDs M fr is (f i) y) s := by
  have hh (n : ℕ) := H.tsum_jet hs
    (fun i x hx => (hf i x hx).order n) (fun is _ => h is)
  exact ⟨fun x hx => cmAt_infty.mpr fun n => (hh n).1 x hx,
    fun is => (hh _).2 is le_rfl⟩

end IsDFrame

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
