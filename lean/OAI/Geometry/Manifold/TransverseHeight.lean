import OAI.Analysis.CriticalValues
import OAI.Analysis.Transversality.JetInterpolation
import OAI.Analysis.Transversality.RegularZeros
import OAI.Geometry.Skein.FramedFamily.FramedPoints

/-!
Hausdorff dimension estimates give dense regular heights on smooth sheets. Quintic perturbations
rule out three simultaneous critical points under the local chart hypotheses.
-/

/-! ## Sard estimates for the small-dimensional framed sheets -/

namespace OAI.Geometry.Manifold.TransverseHeight

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Set Filter Function _root_.Topology _root_.Manifold Skein.FramedFamily
  Skein.TangleCategory Skein
open scoped ContDiff

variable {n : ℕ} {A : OpenManifold (n+2)}

theorem exists_sheet_chart {m : ℕ} {P : OpenManifold m} {s : Set P.X} {w : P.X → Frame A}
    {z : P.X × A.X} (hn : RegularFamilyAt P A s w z) (hp : z.1 ∈ s)
    (hx : z.2 ∈ TangleCategory.support (w z.1)) :
    ∃ r : P.X × Skein.Euclidean n → A.X,
      ∀ᶠ y : P.X × A.X in 𝓝 z, y.1 ∈ s → y.2 ∈ TangleCategory.support (w y.1) →
      ∃ u, r (y.1, u) = y.2 ∧ SmoothAt (P.prod (TangleCategory.Euclidean n)) A r (y.1, u) ∧
        let D := derivAt (TangleCategory.Euclidean n) A (fun v => r (y.1, v)) u
        Injective D ∧ ∀ v, w y.1 y.2 (D v) = 0 := by
  obtain ⟨f, hf, e⟩ := hn
  obtain ⟨g, hg⟩ := hf.slice.split (by
    rw [(e.self_of_nhds hp).2 hx |>.2]
    exact ((e.self_of_nhds hp).2 hx).1)
  let B := (TangleCategory.Euclidean n).prod (TangleCategory.Euclidean 2)
  let h := fun y : P.X × A.X => (g y.2, f y)
  have hs : SmoothAt (P.prod A) B h z :=
    (hg.smoothAt.fst.comp (x := z) smoothAt_snd).pair hf
  have H := hs.localDiffeoAt_over hg

  let i := fun p : P.X × Skein.Euclidean n => (p.1, (p.2, (0 : Skein.Euclidean 2)))
  let r := fun p => (H.inv (i p)).2
  refine ⟨r, ?_⟩
  refine (e.and (H.left.and (hs.near.and ((H.continuous.eventually H.localDiffeoAt_inv.near).and
    (H.continuous.eventually H.right.eventually_nhds))))).mono ?_
  rintro y ⟨ey, ly, sy, hy, ry⟩ hp hx
  let u := g y.2
  have yi : «over» h y = i (y.1, u) :=
    Prod.ext rfl (Prod.ext rfl ((ey hp).1.mpr hx))
  have xv : r (y.1, u) = y.2 := by
    change (H.inv (i _)).2 = _
    rw [← yi]
    exact congrArg Prod.snd ly
  rw [yi] at hy ry
  have si : SmoothAt (P.prod (TangleCategory.Euclidean n)) (P.prod B) i (y.1, u) :=
    smoothAt_fst.pair (smoothAt_snd.pair (smoothAt_const _))
  have sr : SmoothAt (P.prod (TangleCategory.Euclidean n)) A r (y.1, u) := (hy.smoothAt.comp si).snd
  refine ⟨u, xv, sr, ?_⟩
  have e₂ : (fun v => h (y.1, r (y.1, v))) =ᶠ[𝓝 u] fun v => (v, 0) := by
    have ci : ContinuousAt (fun v => i (y.1, v)) u :=
      continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const)
    filter_upwards [ci.eventually ry] with v e
    have ye : (y.1, r (y.1, v)) = H.inv (i (y.1, v)) := by
      apply Prod.ext
      · exact (congrArg Prod.fst e).symm
      · rfl
    exact (congrArg h ye).trans (congrArg Prod.snd e)
  have h₁ : SmoothAt A B (fun t => h (y.1, t)) (r (y.1, u)) := xv.symm ▸ sy.slice

  have e₁ := (h₁.fst.d_comp sr.slice).symm.trans
    ((d_congr (e₂.fun_comp Prod.fst)).trans d_id)
  have e₃ := (h₁.snd.d_comp sr.slice).symm.trans
    ((d_congr (e₂.fun_comp Prod.snd)).trans (d_const ..))
  rw [xv] at e₃
  constructor
  · exact Function.LeftInverse.injective (fun v => DFunLike.congr_fun e₁ v)
  · rw [← ((ey hp).2 hx).2]
    exact fun v => DFunLike.congr_fun e₃ v

/-- Countable cover dimension bound, in local form. -/
theorem dimH_image_local {X Y : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [EMetricSpace Y]
    {s : Set X} {f : X → Y} {d : ENNReal}
    (h : ∀ x ∈ s, ∃ B : Set Y, dimH B ≤ d ∧ (∀ᶠ y in 𝓝 x, y ∈ s → f y ∈ B)) :
    dimH (f '' s) ≤ d := by
  choose B size t using h
  obtain ⟨u, c, k⟩ := IsLindelof.elim_nhds_subcover' .of_coe _ t
  have i : f '' s ⊆ ⋃ x ∈ u, B x x.prop := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, h⟩ := mem_iUnion₂.mp (k hy)
    exact mem_iUnion₂.mpr ⟨x, hx, h hy⟩
  apply (dimH_mono i).trans
  rw [dimH_bUnion c]
  exact iSup₂_le fun _ _ => size _ _

def RegularOnKernel (A : OpenManifold n) (w : Frame A) (h : A.X → ℝ) (x : A.X) : Prop :=
  ∃ v, w x v = 0 ∧ derivAt A R h x v = (1 : ℝ)

def criticalValues (A : OpenManifold n) (w : Frame A) (h : A.X → ℝ) : Set ℝ :=
  h '' {x | x ∈ TangleCategory.support w ∧ RegularFrameAt A w x ∧ SmoothAt A R h x ∧ ¬RegularOnKernel A w h x}

theorem vanishes_on_kernel {A : OpenManifold n} {w : Frame A} {h : A.X → ℝ} {x : A.X} {v}
    (bad : ¬RegularOnKernel A w h x) (e : w x v = 0) :
    derivAt A R h x v = (0 : ℝ) := by
  by_contra ne
  apply bad
  let y : ℝ := derivAt A R h x v
  refine ⟨y⁻¹ • v, by rw [map_smul, e, smul_zero], ?_⟩
  rw [map_smul]
  exact inv_mul_cancel₀ (show y ≠ 0 from ne)

theorem dimH_criticalValues (A : OpenManifold (n+2)) [SecondCountableTopology A.X]
    (w : Frame A) (h : A.X → ℝ) : dimH (criticalValues A w h) ≤ n / 3 := by
  refine dimH_image_local ?_
  rintro x ⟨hx, hn, _⟩
  obtain ⟨r, hr⟩ := exists_sheet_chart (P := R) (s := univ) (z := ((0 : ℝ), x))
    hn.family trivial hx
  let r' := fun u => r (0, u)
  let f : Skein.Euclidean n → ℝ := h ∘ r'
  let B := {u | ContDiffAt ℝ ∞ f u ∧ fderiv ℝ f u = 0}
  refine ⟨f '' B, ?_, ?_⟩
  · apply (Analysis.CriticalValues.dimH_image_le_third_of_fderiv_eq_zero (fun _ (e : _ ∈ B) => e.2)
        (fun _ e => e.1)).trans
    have e := dimH_mono (subset_univ B)
    rw [Real.dimH_univ_eq_finrank, finrank_euclideanSpace_fin] at e
    gcongr
  have t : ContinuousAt (Prod.mk (0 : ℝ)) x :=
    continuousAt_const.prodMk continuousAt_id

  refine (t.eventually hr).mono ?_
  rintro y p ⟨hy, _, sy, bad⟩
  obtain ⟨u, e, su, ⟨_, ed⟩⟩ := p trivial hy
  change r' u = y at e
  subst y
  have sr' : SmoothAt (TangleCategory.Euclidean n) A r' u := su.slice
  exact ⟨u, ⟨((smoothAt_self_iff _ _ _ _).mp (sy.comp sr')).self_of_nhds,
    (d_self ..).symm.trans ((sy.d_comp sr').trans
      (ContinuousLinearMap.ext fun v => vanishes_on_kernel bad (ed v)))⟩, rfl⟩

theorem dense_regularValues (A : OpenManifold (n+2)) [SecondCountableTopology A.X]
    (w : Frame A) (h : A.X → ℝ) {s : Set ℝ} (hs : s.Countable) (hn : n ≤ 2) :
    Dense {y : ℝ | y ∉ s ∧ ∀ x ∈ TangleCategory.support w, h x = y → RegularFrameAt A w x →
      SmoothAt A R h x → RegularOnKernel A w h x} := by
  have dense : Dense ((criticalValues A w h ∪ s)ᶜ) := by
    apply dense_compl_of_dimH_lt_finrank
    rw [dimH_union, hs.dimH_zero, max_eq_left zero_le, Module.finrank_self]
    apply (dimH_criticalValues A w h).trans_lt
    rw [ENNReal.div_lt_iff]
    · norm_cast
      omega
    all_goals norm_num
  apply dense.mono
  exact fun _ e => ⟨fun m => e (.inr m), fun x a b c d =>
    not_not.mp fun nr => e (.inl ⟨x, ⟨a, c, d, nr⟩, b⟩)⟩

variable {A : OpenManifold n} {w : Frame A} {h : A.X → ℝ} {x : A.X}

def TransverseAt (A : OpenManifold n) (w : Frame A) (h : A.X → ℝ) (x : A.X) : Prop :=
  x ∈ TangleCategory.support w → RegularOnKernel A w h x

theorem regularOnKernel_iff_surjective (hw : Surjective (w x)) :
    RegularOnKernel A w h x ↔ Surjective ((w x).prod (derivAt A R h x)) := by
  constructor
  · rintro ⟨v, hv, ev⟩ ⟨b, r⟩
    obtain ⟨u, hu⟩ := hw b
    let t : ℝ := r - derivAt A R h x u
    refine ⟨u+t • v, Prod.ext ?_ ?_⟩
    · change w x _ = b
      rw [map_add, map_smul, hv, smul_zero, add_zero, hu]
    · change derivAt A R h x _ = _
      rw [map_add, map_smul, ev]
      exact (congrArg _ (mul_one t)).trans (add_sub_cancel ..)
  · intro h; obtain ⟨v, e⟩ := h (0, (1 : ℝ))
    exact ⟨v, congrArg Prod.fst e, congrArg Prod.snd e⟩

variable {m : ℕ} {P : OpenManifold m} {s : Set P.X}
    {ww : P.X → Frame A} {t : P.X × A.X → ℝ} {z : P.X × A.X}

theorem transverseAt_eventually {p : P.X} {x : A.X}
    (hp : p ∈ s) (hw : RegularFamilyAt P A s ww (p, x))
    (ht : SmoothGermWithin (P.prod A) R t (Prod.fst ⁻¹' s) (p, x))
    (hc : TransverseAt A (ww p) (fun x => t (p, x)) x) :
    ∀ᶠ y in fiberNhds s (p, x), TransverseAt A (ww y.1) (fun x => t (y.1, x)) y.2 := by
  by_cases hx : x ∈ TangleCategory.support (ww p)
  · obtain ⟨f, hf, e⟩ := hw
    have hs := (hf.smoothGermWithin.pair ht).surjective_near hp (by
      have i := ((e.self_of_nhds hp).2 hx)
      rw [hf.slice.d_pair (ht.slice hp), i.2]
      exact (regularOnKernel_iff_surjective i.1).mp (hc hx))
    refine (((hs.and (e.filter_mono nhdsWithin_le_nhds)).and self_mem_nhdsWithin).and
      ((hf.near.filter_mono nhdsWithin_le_nhds).and (ht.near.filter_mono nhdsWithin_le_nhds))).mono ?_
    rintro y ⟨⟨⟨s, ey⟩, my⟩, fy, ty⟩ hy
    have i := (ey my).2 hy
    rw [fy.slice.d_pair (ty.slice my), i.2] at s
    exact (regularOnKernel_iff_surjective i.1).mpr s
  · exact (hw.off hp hx).mono fun _ h hy => (h hy).elim

theorem transverseAt_pullback {B : OpenManifold m} {f : B.X → A.X} {y : B.X}
    (hf : LocalDiffeoAt B A f y) (hh : SmoothAt A R h (f y)) :
    TransverseAt B (pullFrame B f w) (h ∘ f) y ↔ TransverseAt A w h (f y) := by
  unfold TransverseAt RegularOnKernel
  rw [hh.d_comp hf.smoothAt]
  have e : y ∈ TangleCategory.support (pullFrame B f w) ↔ f y ∈ TangleCategory.support w := by
    have s := hf.bij.2
    exact not_congr ⟨fun eq => ContinuousLinearMap.ext fun v =>
      let ⟨u, p⟩ := s v
      (congrArg _ p.symm).trans (DFunLike.congr_fun eq u),
      fun eq => ContinuousLinearMap.ext fun u => DFunLike.congr_fun eq (derivAt B A f y u)⟩
  rw [e]
  constructor
  · intro h a; obtain ⟨u, p, q⟩ := h a; exact ⟨_, p, q⟩
  · intro h a
    obtain ⟨v, p, q⟩ := h a
    obtain ⟨u, rfl⟩ := hf.bij.2 v
    exact ⟨_, p, q⟩

end

end OAI.Geometry.Manifold.TransverseHeight

/-!
## One-parameter general position

A degree ≤ five height perturbation avoids simultaneous triple event points at any height.
-/

namespace OAI.Geometry.Manifold.TransverseHeight

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Set Filter Function _root_.Topology _root_.Manifold Skein.FramedFamily
  Skein.TangleCategory Skein OAI.Analysis.Transversality.JetInterpolation Module
open scoped ContDiff

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

private theorem exists_separating_factors {m : ℕ} (hm : m = 1 ∨ m = 3) {x : Fin m → W}
    (hx : Injective x)
    (i : Fin m) :
    ∃ b c : ℝ × W →L[ℝ] ℝ,
      b (1, x i)*c (1, x i) ≠ 0 ∧ ∀ j, j ≠ i → b (1, x j)*c (1, x j) = 0 := by
  rcases hm with rfl | rfl
  · exact ⟨.fst .., .fst .., mul_ne_zero one_ne_zero one_ne_zero, fun _ ne =>
      (ne (Subsingleton.elim ..)).elim⟩
  have others : ∃ j k, i ≠ j ∧ i ≠ k ∧ ∀ l, l ≠ i → l = j ∨ l = k := by
    fin_cases i <;> decide
  obtain ⟨j, k, J, K, L⟩ := others
  obtain ⟨b, B, bj⟩ := exists_separating_affine (hx.ne J)
  obtain ⟨c, C, ck⟩ := exists_separating_affine (hx.ne K)
  exact ⟨b,c,mul_ne_zero B C, fun l ne => by rcases L l ne with rfl|rfl <;> simp [*]⟩

private lemma surjective_quinticJet {m : ℕ} (hm : m = 1 ∨ m = 3) {n : Fin m → ℕ}
    {p : (i : Fin m) → Skein.Euclidean (n i)} {g : (i : Fin m) → Skein.Euclidean (n i) → W}
      {u : (i : Fin m) → Skein.Euclidean (n i) → ℝ}
    (hu : ∀ i, DifferentiableAt ℝ (u i) (p i))
    (hg : ∀ i, DifferentiableAt ℝ (g i) (p i))
    (dg : ∀ i, Injective (fderiv ℝ (g i) (p i)))
    (r : ∀ i, u i (p i) ≠ 0)
    (d : Injective fun i => g i (p i)) :
    Surjective (fun q i => jetLinearMap _ _ _ (hu i) (hg i) q) := by
  intro a
  have h (i : Fin m) :
      ∃ q, jetLinearMap _ _ _ (hu i) (hg i) q = a i ∧
        ∀ j, j ≠ i → jetLinearMap _ _ _ (hu j) (hg j) q = 0 := by
    obtain ⟨b, c, B, C⟩ := exists_separating_factors hm d i
    let f l v := b (1, g l v)*c (1, g l v)
    have dm (b : ℝ × W →L[ℝ] ℝ) l :
        DifferentiableAt ℝ (fun v => b (1, g l v)) (p l) :=
      b.differentiableAt.comp _ (differentiableAt_const .. |>.prodMk (hg l))
    have dp (l) : DifferentiableAt ℝ (f l) (p l) := (dm b l).mul (dm c l)
    obtain ⟨m, M⟩ := exists_affine_of_jet (hg i) (dg i)
      (divideJet (firstJet (fun v => u i v * f i v ^ 2) (p i)) (a i))
    obtain ⟨q, e⟩ := exists_coeffs_double_zeros b c m
    have eq l (v) :
        weightedEval q (u l v) (g l v) = u l v * f l v ^ 2 * m (1, g l v) :=
      by rw [weightedEval, e, ← mul_assoc]
    refine ⟨q, ?_, ?_⟩
    · change firstJet (fun v => weightedEval q _ _) _ = _
      simp_rw [eq i]
      exact firstJet_mul_of_divideJet ((hu i).mul (show DifferentiableAt ℝ (fun v => f i v ^ 2) (p i) by simp_rw [pow_two]; exact (dp i).mul (dp i))) (dm m i)
        (mul_ne_zero (r i) (pow_ne_zero _ B)) M
    · intro l el
      have ef : f l (p l) = 0 := C l el
      have g' : (fun v => weightedEval q (u l v) (g l v)) =
          (fun v => u l v * f l v * (f l v * m (1, g l v))) := by
        funext; simp only [eq, pow_two, mul_assoc]
      change firstJet (fun v => weightedEval q _ _) _ = _
      rw [g']
      exact firstJet_mul_of_zero ((hu l).mul (dp l)) ((dp l).mul (dm m l))
        (by simp [ef]) (by simp [ef])
  choose q a' b' using h
  refine ⟨∑ i, q i, funext fun i => ?_⟩
  dsimp only
  rw [map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
    (fun j _ j' => b' j i (Ne.symm j')), a']

/-- Height, bump and position. -/
abbrev PerturbationData (W : Type) := ℝ × ℝ × W

/-- Evaluate the perturbed height. -/
def perturb (q : QuinticCoeffs W) (d : PerturbationData W) :=
  d.1 + weightedEval q d.2.1 d.2.2

theorem contDiff_perturb :
    ContDiff ℝ ∞ (fun z : QuinticCoeffs W × PerturbationData W => perturb z.1 z.2) :=
  contDiff_snd.fst.add (contDiff_snd.snd.fst.mul
    (contDiff_eval.comp (contDiff_fst.prodMk contDiff_snd.snd.snd)))

@[simp] theorem perturb_zero (d : PerturbationData W) : perturb 0 d = d.1 := by
  have : eval 0 d.2.2 = 0 := map_zero (evalLinearMap _)
  simp [perturb, weightedEval, this]

section
variable {m : ℕ} {n : Fin m → ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    (b : ∀ i, ℝ × Skein.Euclidean (n i) → PerturbationData W)
    (z : ∀ i, E → ℝ × Skein.Euclidean (n i))
    (t : E → ℝ)

private def jetResidual (r : QuinticCoeffs W × E) (i : Fin m) : FirstJet (Skein.Euclidean (n i)) :=
  firstJet (fun x => perturb r.1 (b i ((z i r.2).1, x))) (z i r.2).2 - (t r.2, 0)

omit [FiniteDimensional ℝ E] in
private lemma smooth_jetResidual {r : QuinticCoeffs W × E}
    (hz : ∀ i, ContDiff ℝ ∞ (z i)) (ht : ContDiff ℝ ∞ t)
    (hb : ∀ i, ContDiffAt ℝ ∞ (b i) (z i r.2)) :
    ContDiffAt ℝ ∞ (jetResidual b z t) r := by
  refine contDiffAt_pi.mpr fun i => ?_
  have h : ContDiffAt ℝ ∞
      (uncurry fun u x => perturb u.1 (b i ((z i u.2).1, x))) (r, (z i r.2).2) :=
    contDiff_perturb.contDiffAt.comp _ (contDiffAt_fst.fst.prodMk
      (ContDiffAt.comp _ (by exact hb i)  ((((hz i).comp contDiff_fst.snd).fst).contDiffAt.prodMk contDiffAt_snd)))
  have d := (hz i).contDiffAt.comp r contDiffAt_snd
  exact ((ContDiffAt.comp (g := _) r (by exact h) (contDiffAt_id.prodMk d.snd)).prodMk
    (h.fderiv d.snd (by simp))).sub (((ht.comp contDiff_snd).contDiffAt).prodMk contDiffAt_const)

private def ActiveChart {k : ℕ} (b : ℝ × Skein.Euclidean k → PerturbationData W)
    (z : ℝ × Skein.Euclidean k) : Prop :=
  (∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ b y) ∧
    (b z).2.1 ≠ 0 ∧ Injective (fderiv ℝ (fun x => (b (z.1, x)).2.2) z.2)

omit [FiniteDimensional ℝ E] in
private lemma surjective_derivative_jetResidual (hm : m = 1 ∨ m = 3)
    (hz : ∀ i, ContDiff ℝ ∞ (z i)) (ht : ContDiff ℝ ∞ t)
    {q : QuinticCoeffs W} {u : E}
    (hb : ∀ i, ActiveChart (b i) (z i u))
    (di : Injective fun i => (b i (z i u)).2.2) :
    Surjective (fderiv ℝ (jetResidual b z t) (q, u)) := by
  let p := fun i => (z i u).2
  let g := fun i x => b i ((z i u).1, x)
  have s i : DifferentiableAt ℝ (g i) (p i) :=
    (DifferentiableAt.comp _ (by exact (hb i).1.self_of_nhds.differentiableAt (by simp))
      ((differentiableAt_const ..).prodMk differentiableAt_id))
  let l := LinearMap.pi fun i => jetLinearMap _ _ _ (s i).snd.fst (s i).snd.snd
  have surj : Surjective l :=
    surjective_quinticJet hm (fun i => (s i).snd.fst) (fun i => (s i).snd.snd)
    (fun i => (hb i).2.2) (fun i => (hb i).2.1) di

  let c := fun i => firstJet (fun x => (g i x).1) (p i) - (t u, 0)
  have e : HasFDerivAt (jetResidual b z t ∘ (fun q => (q, u))) l.toContinuousLinearMap q :=
    (l.toContinuousLinearMap.hasFDerivAt.const_add c).congr_of_eventuallyEq
      (Eventually.of_forall fun Q => funext fun i => by
        have df := (s i).snd.fst.mul
          (((contDiff_eval_right Q).differentiable (by simp)).differentiableAt.comp _ (s i).snd.snd)
        change firstJet (fun x => (g i x).1 +
          ((g i x).2.1 * eval Q (g i x).2.2)) (p i) - _ = _ - _ + _
        exact (congrArg (· - _) (firstJet_add (s i).fst df)).trans (add_sub_right_comm ..))
  have h := ((smooth_jetResidual b z t (r := (q, u)) hz ht
    (fun i => (hb i).1.self_of_nhds)).differentiableAt (by simp)).hasFDerivAt
  have eq := (HasFDerivAt.comp q (by exact h)
    ((hasFDerivAt_id ..).prodMk (hasFDerivAt_const ..))).unique e
  intro a
  obtain ⟨w, rfl⟩ := surj a
  exact ⟨(w, 0), DFunLike.congr_fun eq w⟩

private theorem dimH_zeroJet (hm : m = 1 ∨ m = 3)
    (hz : ∀ i, ContDiff ℝ ∞ (z i)) (ht : ContDiff ℝ ∞ t)
    (sz : finrank ℝ E < ∑ i, (1 + n i)) :
    dimH {q | ∃ u, (∀ i, ActiveChart (b i) (z i u)) ∧
      (Injective fun i => (b i (z i u)).2.2) ∧ jetResidual b z t (q, u) = 0} ≤
        ((finrank ℝ (QuinticCoeffs W) - 1 : ℕ) : ENNReal) := by
  let S := {r | (∀ i, ActiveChart (b i) (z i r.2)) ∧
    (Injective fun i => (b i (z i r.2)).2.2) ∧ jetResidual b z t r = 0}
  refine (dimH_mono (t := Prod.fst '' S) (by exact fun _ ⟨u, h⟩ => ⟨(_, u), h, rfl⟩)).trans
    ((LipschitzWith.dimH_image_le (ContinuousLinearMap.fst ℝ (QuinticCoeffs W) E).lipschitzWith _).trans ?_)
  refine (dimH_le_of_regular_equations (S := S) (jetResidual b z t) ?_
      (fun _ ⟨hb, di, _⟩ => surjective_derivative_jetResidual b z t hm hz ht hb di) (fun _ h => h.2.2)).trans ?_
  · intro r h
    have ev : ∀ᶠ y in 𝓝 r, ∀ i, ContDiffAt ℝ ∞ (b i) (z i y.2) :=
      eventually_all.mpr fun i =>
        ((hz i).continuous.comp continuous_snd).continuousAt.eventually (h.1 i).1
    exact ev.mono fun _ => smooth_jetResidual b z t hz ht
  · have ej (k : ℕ) : finrank ℝ (FirstJet (Skein.Euclidean k)) = 1 + k := by
      rw [finrank_prod,
        ← (show (Skein.Euclidean k →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (Skein.Euclidean k →L[ℝ] ℝ) from
          LinearMap.toContinuousLinearMap).finrank_eq, finrank_linearMap, finrank_self,
        finrank_euclideanSpace_fin, mul_one]
    rw [Nat.cast_le, finrank_prod, finrank_pi_fintype ℝ (M := fun i => FirstJet
          (Skein.Euclidean (n i)))]
    simp only [ej]
    omega

end

variable {n : ℕ} {A : OpenManifold n}

abbrev perturbationSpace (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] :=
  R.prod (R.prod (.self W rfl))

private theorem smooth_flatten {D : A.X → PerturbationData W} {x}
    (h : SmoothAt A (perturbationSpace W) D x) : SmoothAt A (.self (PerturbationData W) rfl) D x :=
  (h.fst.and (h.snd.fst.and h.snd.snd)).mono fun _ ⟨l, m, r⟩ =>
    l.prodMk_space (m.prodMk_space r)

theorem smooth_perturb {q : A.X → QuinticCoeffs W} {D : A.X → PerturbationData W} {x}
    (hq : SmoothAt A (.self (QuinticCoeffs W) rfl) q x) (h : SmoothAt A (perturbationSpace W) D x) :
    SmoothAt A R (fun x => perturb (q x) (D x)) x :=
  (hq.and (smooth_flatten h)).mono fun y ⟨l, r⟩ =>
    contDiff_perturb.contDiffAt.contMDiffAt.comp y (l.prodMk_space r)

structure Active (A : OpenManifold n) (D : ℝ × A.X → PerturbationData W)
    (p : ℝ) (x : A.X) : Prop where
  smooth : SmoothAt (R.prod A) (perturbationSpace W) D (p, x)
  cutoff_ne_zero : (D (p, x)).2.1 ≠ 0
  injective_derivative : Injective (derivAt A (.self W rfl) (fun y => (D (p, y)).2.2) x)

def perturbedDerivative (A : OpenManifold n) (D : ℝ × A.X → PerturbationData W)
    (q : QuinticCoeffs W)
    (p : ℝ) (x : A.X) :=
  derivAt A R (fun y => perturb q (D (p, y))) x

variable {D : ℝ × A.X → PerturbationData W}

private theorem chartJet_of_critical {p : ℝ} {x} (a : Active A D p x)
    {k : ℕ} {r : ℝ × Skein.Euclidean k → A.X} {u : Skein.Euclidean k} {q}
    (rx : r (p, u) = x) (hr : SmoothAt (R.prod (TangleCategory.Euclidean k)) A r (p, u))
    (inj : Injective (derivAt (TangleCategory.Euclidean k) A (fun v => r (p, v)) u))
    (crit : ∀ v, perturbedDerivative A D q p x (derivAt (TangleCategory.Euclidean k) A
          (fun v => r (p, v)) u v) = (0 : ℝ)) :
    ActiveChart (fun y => D (y.1, r y)) (p, u) ∧
    firstJet (fun v => perturb q (D (p, r (p, v)))) u = (perturb q (D (p, x)), 0) := by
  subst x
  have l : SmoothAt (.self (ℝ × Skein.Euclidean k) rfl) R Prod.fst (p, u) :=
    Eventually.of_forall fun _ => contDiffAt_fst.contMDiffAt
  have m :
      SmoothAt (.self (ℝ × Skein.Euclidean k) rfl) (TangleCategory.Euclidean k) Prod.snd (p, u) :=
    Eventually.of_forall fun _ => contDiffAt_snd.contMDiffAt
  have f :=
    smooth_flatten (SmoothAt.comp (g := D) (by exact a.smooth)
        (l.pair (SmoothAt.comp (g := r) (by exact hr) (l.pair m))))
  refine ⟨⟨(smoothAt_self_iff ..).mp f, a.cutoff_ne_zero, ?_⟩, Prod.ext rfl ?_⟩
  · have e := (d_self ..).symm.trans (a.smooth.slice.snd.snd.d_comp hr.slice)
    exact e.symm ▸ a.injective_derivative.comp inj
  · have s := smooth_perturb (smoothAt_const q) a.smooth.slice
    have e := s.d_comp (A := TangleCategory.Euclidean k) (f := fun v => r (p, v)) (x := u) hr.slice
    exact (d_self ..).symm.trans (e.trans (by exact ContinuousLinearMap.ext crit))

def HasCriticalCharts (A : OpenManifold n) (D : ℝ × A.X → PerturbationData W)
    (e : QuinticCoeffs W → ℝ → A.X → Prop) : Prop :=
  ∀ p x, Active A D p x → ∀ q, e q p x →
    ∃ (k : ℕ) (r : ℝ × Skein.Euclidean k → A.X),
      ∀ᶠ y in 𝓝 (p, x), Active A D y.1 y.2 → ∀ q, e q y.1 y.2 →
        ∃ u, r (y.1, u) = y.2 ∧ SmoothAt (R.prod (TangleCategory.Euclidean k)) A r (y.1, u) ∧
          let d := derivAt (TangleCategory.Euclidean k) A (fun v => r (y.1, v)) u
          Injective d ∧ ∀ v, perturbedDerivative A D q y.1 y.2 (d v) = (0 : ℝ)

def tripleLocus (A : OpenManifold n) (D : ℝ × A.X → PerturbationData W)
    (e : QuinticCoeffs W → ℝ → A.X → Prop) : Set (QuinticCoeffs W) :=
  {q | ∃ (p t : ℝ) (x : Fin 3 → A.X),
    (Injective fun i => (D (p, x i)).2.2) ∧
    ∀ i, Active A D p (x i) ∧ e q p (x i) ∧ perturb q (D (p, x i)) = t}

private theorem dimH_three_charts [SecondCountableTopology A.X]
    {e : Fin 3 → QuinticCoeffs W → ℝ → A.X → Prop}
    (h : ∀ i, HasCriticalCharts A D (e i)) :

    dimH (Prod.fst '' {w : QuinticCoeffs W × ℝ × (Fin 3 → A.X) |
      ∃ t : ℝ, (Injective fun i => (D (w.2.1, w.2.2 i)).2.2) ∧
        ∀ i, Active A D w.2.1 (w.2.2 i) ∧ e i w.1 w.2.1 (w.2.2 i) ∧
          perturb w.1 (D (w.2.1, w.2.2 i)) = t}) ≤
      ((finrank ℝ (QuinticCoeffs W) - 1 : ℕ) : ENNReal) := by
  apply dimH_image_local
  rintro ⟨q, p, x⟩ ⟨_, _, a⟩
  choose k r hr using fun i => h i p (x i) (a i).1 q (a i).2.1
  let b := fun i y => D (y.1, r i y)
  let z := fun i (u : ℝ × ℝ × (∀ i, Skein.Euclidean (k i))) => (u.1, u.2.2 i)
  refine ⟨_, dimH_zeroJet b z (fun u => u.2.1) (.inr rfl) ?_ contDiff_snd.fst ?_, ?_⟩
  · exact fun i => contDiff_fst.prodMk ((contDiff_pi.mp contDiff_snd.snd) i)
  · rw [finrank_prod, finrank_prod, finrank_self, finrank_pi_fintype]
    simp only [finrank_euclideanSpace_fin, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    omega

  · have ci (i : Fin 3) : ContinuousAt (fun y => (y.2.1, y.2.2 i)) (q, p, x) :=
      (continuous_snd.fst.prodMk ((continuous_apply i).comp continuous_snd.snd)).continuousAt
    refine (eventually_all.mpr (fun i => (ci i).eventually (hr i))).mono ?_
    rintro ⟨q, p, x⟩ h ⟨t, d, a⟩
    dsimp only at h d a
    choose u eq s inj crit using fun i => h i (a i).1 q (a i).2.1
    have g := fun i => chartJet_of_critical (a i).1 (eq i) (s i) (inj i) (crit i)
    refine ⟨(p, t, u), fun i => (g i).1, ?_, funext fun i => ?_⟩
    · simpa only [b, z, eq]
    · exact sub_eq_zero.mpr ((g i).2.trans (Prod.ext (a i).2.2 rfl))

theorem dimH_tripleLocus [SecondCountableTopology A.X]
    {ι : Type*} [Countable ι]
    {e : ι → QuinticCoeffs W → ℝ → A.X → Prop}
    (h : ∀ j, HasCriticalCharts A D (e j)) :
    dimH (tripleLocus A D (fun q p x => ∃ j, e j q p x)) ≤
      ((finrank ℝ (QuinticCoeffs W) - 1 : ℕ) : ENNReal) := by
  have aux : ∀ {s : (Fin 3 → ι) → Set (QuinticCoeffs W)} {n : ENNReal},
      (∀ j, dimH (s j) ≤ n) → dimH (⋃ j, s j) ≤ n := by
    intros; rw [dimH_iUnion]; exact iSup_le ‹_›
  refine (dimH_mono ?_).trans (aux fun j => dimH_three_charts (fun i => h (j i)))
  rintro q ⟨p, t, x, d, a⟩
  choose j e using fun i => (a i).2.1
  exact mem_iUnion.mpr ⟨j, (q, p, x), ⟨t, d, fun i => ⟨(a i).1, e i, (a i).2.2⟩⟩, rfl⟩

theorem dense_compl_of_dimH {s : Set (QuinticCoeffs W)}
    (h : dimH s ≤ ((finrank ℝ (QuinticCoeffs W) - 1 : ℕ) : ENNReal)) :
    Dense sᶜ := by
  refine dense_compl_of_dimH_lt_finrank (h.trans_lt (Nat.cast_lt.mpr (Nat.sub_lt ?_ (by decide))))
  have : 0 < finrank ℝ (ℝ × W →ₗ[ℝ] ℝ) := by
    rw [finrank_linearMap, finrank_prod, finrank_self]
    omega
  let : Nonempty (AffineIndex W) := ⟨⟨0, this⟩⟩
  exact Module.finrank_pos

theorem encard_le_two {e : QuinticCoeffs W → ℝ → A.X → Prop}
    {q} (hq : q ∉ tripleLocus A D e) (p t : ℝ) {s : Set A.X}
    (di : InjOn (fun x => (D (p, x)).2.2) s)
    (h : ∀ x ∈ s, Active A D p x ∧ e q p x ∧ perturb q (D (p, x)) = t) :
    s.encard ≤ 2 := by
  by_contra! hh
  have := (encard_pos.mp ((by decide : (0 : ℕ∞) < 2).trans hh)).to_subtype
  have : Nonempty A.X := Nonempty.map Subtype.val this
  have k : (univ : Set (Fin 3)).encard ≤ s.encard := by
    simpa [show (2 : ℕ∞) + 1 = 3 by decide] using Order.add_one_le_of_lt hh
  obtain ⟨f, mf, df⟩ := finite_univ.exists_injOn_of_encard_le k
  exact hq ⟨p, t, f, injOn_univ.mp (di.comp df mf), fun i => h _ (mf trivial)⟩

theorem hasCriticalCharts_critical :
    HasCriticalCharts A D (fun q p x => perturbedDerivative A D q p x = 0) := by
  intro p x _ _ _
  obtain ⟨c, hx⟩ := A.atlas.exists_euclidean_chart x
  have h : LocalDiffeoAt A (TangleCategory.Euclidean n) c x :=
    localDiffeoAt_partialDiffeo (A := A) (B := TangleCategory.Euclidean n) c hx
  refine ⟨n, fun z => h.inv z.2,
    (continuous_snd.continuousAt.eventually
      (h.left.and (h.continuous.eventually h.localDiffeoAt_inv.near))).mono ?_⟩
  exact fun y ⟨eq, hy⟩ _ q crit =>
    ⟨c y.2, eq, SmoothAt.comp (by exact hy.smoothAt) smoothAt_snd, hy.bij.1, fun v => crit.symm ▸ rfl⟩

theorem dimH_critical_at (x : A.X) (n2 : 2 ≤ n) :
    dimH {q | ∃ p, Active A D p x ∧ perturbedDerivative A D q p x = 0} ≤
      ((finrank ℝ (QuinticCoeffs W) - 1 : ℕ) : ENNReal) := by
  obtain ⟨c, hx⟩ := A.atlas.exists_euclidean_chart x
  have h : LocalDiffeoAt A (TangleCategory.Euclidean n) c x :=
    localDiffeoAt_partialDiffeo (A := A) (B := TangleCategory.Euclidean n) c hx
  let b := fun _ : Fin 1 => (fun y : ℝ × Skein.Euclidean n => D (y.1, h.inv y.2))
  let z := fun _ : Fin 1 => (fun y : ℝ × ℝ => (y.1, c x))
  have l := dimH_zeroJet b z Prod.snd (.inl rfl)
    (fun _ => contDiff_fst.prodMk contDiff_const) contDiff_snd (by
      simp only [finrank_prod, finrank_self, Fintype.sum_unique]; omega)
  refine (dimH_mono ?_).trans l
  rintro q ⟨p, a, crit⟩
  have g := chartJet_of_critical a (r := fun y => h.inv y.2) (u := c x) (q := q)
    h.left.self_of_nhds
    (SmoothAt.comp (by exact h.localDiffeoAt_inv.smoothAt) smoothAt_snd) h.localDiffeoAt_inv.bij.1
    (fun _ => crit.symm ▸ rfl)
  exact ⟨(p, perturb q (D (p, x))), fun _ => g.1,
    fun _ _ _ => Subsingleton.elim ..,
    funext (fun _ => sub_eq_zero.mpr g.2)⟩

theorem dense_perturbations_critical_count_le_two (A : OpenManifold n) [SecondCountableTopology A.X]
    (D : ℝ × A.X → PerturbationData W)
    (hs : ∀ y, SmoothAt (R.prod A) (perturbationSpace W) D y)
    (imm : ∀ p x, Injective (derivAt A (.self W rfl) (fun y => (D (p, y)).2.2) x))
    (inj : ∀ p, Injective (fun x => (D (p, x)).2.2))
    {s : Set A.X} (h : s.Countable) (n2 : 2 ≤ n) :
    Dense {q : QuinticCoeffs W | ∀ p t : ℝ,
      let crit := {x | (D (p,x)).2.1 ≠ 0 ∧ perturb q (D (p,x)) = t ∧ perturbedDerivative A D q p x = 0}
      crit.encard ≤ 2 ∧ Disjoint crit s} := by
  let e := fun q p x => ∃ _ : Unit, perturbedDerivative A D q p x = 0
  let k := fun x => {q | ∃ p, Active A D p x ∧ perturbedDerivative A D q p x = 0}
  refine (dense_compl_of_dimH (s := tripleLocus A D e ∪ ⋃ x ∈ s, k x) ?_).mono ?_
  · rw [dimH_union, dimH_bUnion h]
    exact max_le (dimH_tripleLocus fun _ => hasCriticalCharts_critical)
      (iSup₂_le fun x _ => dimH_critical_at x n2)
  · intro q hq p t
    exact ⟨encard_le_two (e := e) (fun m => hq (.inl m)) p t (inj p).injOn
      (fun x ⟨a, b, c⟩ => ⟨⟨hs _, a, imm p x⟩, ⟨(), c⟩, b⟩),
      Set.disjoint_left.mpr fun x ⟨a, _, c⟩ m => hq (.inr
        (mem_iUnion₂.mpr ⟨x, m, p, ⟨hs _, a, imm p x⟩, c⟩))⟩

theorem hasCriticalCharts_nontransverse {A : OpenManifold (n+2)} {D : ℝ × A.X → PerturbationData W}
    (s : Set ℝ) (w : ℝ → Frame A) :
    HasCriticalCharts A D (fun q p x => p ∈ s ∧ RegularFamilyAt R A s w (p, x) ∧
      ¬TransverseAt A (w p) (fun y => perturb q (D (p,y))) x) := by
  rintro p x _ _ ⟨hp, h, c⟩
  unfold TransverseAt at c
  obtain ⟨r, hr⟩ := exists_sheet_chart h hp (Classical.not_imp.mp c).1
  refine ⟨n, r, hr.mono ?_⟩
  rintro y h _ _ ⟨m, _, c⟩
  obtain ⟨hy, f⟩ := Classical.not_imp.mp c
  obtain ⟨u, e, s, i, k⟩ := h m hy
  exact ⟨u, e, s, i, fun v => vanishes_on_kernel f (k v)⟩

def LocallyInSmoothGraph (A : OpenManifold n) (s : Set (ℝ × A.X)) : Prop :=
  ∀ z ∈ s, ∃ g : ℝ → A.X, SmoothAt R A g z.1 ∧
    ∀ᶠ y in 𝓝 z, y ∈ s → g y.1 = y.2

theorem LocallyInSmoothGraph.hasCriticalCharts {s : Set (ℝ × A.X)} (h : LocallyInSmoothGraph A s) :
    HasCriticalCharts A D (fun _ p x => (p, x) ∈ s) := by
  intro p x _ _ m
  obtain ⟨g, hg, e⟩ := h _ m
  refine ⟨0, g ∘ Prod.fst, (e.and
    (continuous_fst.continuousAt.eventually hg.near)).mono ?_⟩
  have : Subsingleton (ModelSpace (TangleCategory.Euclidean 0)) :=
    inferInstanceAs (Subsingleton (Skein.Euclidean 0))
  rintro y ⟨e, s⟩ _ q m
  refine ⟨0, e m, SmoothAt.comp (by exact s) smoothAt_fst, fun _ _ _ => Subsingleton.elim ..,
      fun v => ?_⟩
  rw [Subsingleton.elim v 0, map_zero, map_zero]

end

end OAI.Geometry.Manifold.TransverseHeight
