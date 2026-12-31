module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Recut.Strip.Strip
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Split.Temp.Assembly
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManInverse
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBump
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsTensor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Mollify
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSignatureTopology

/-!
# Recut through the strip and anchor a large enclosure

This realizes the area mechanism of §21 abstractly: given enough
angular bands at controlled projection cost running to spatial infinity,
we can build a slice whose marked anchors force high enclosure area.

* Start with a good strip `f` on bands of width `r` in angular space
  (sup norm). Their starts are hot. Project the strip along temporal
  threads onto the original slice. This gives label coordinates on the
  bands (map `e`), diffeomorphic on the interior by spacelikeness and
  acausality. On the tails the strip was on the slice already; its
  escape property means closed smaller bands have closed label images.
* Shrink the widths by half; move the starts a bit, still hot. On an
  open neighborhood of these reduced bands in label space we have a
  C¹ spacelike graph (`f ∘ e.symm`), acausal and agreeing with the
  original marking at infinity. Use `Split.complete` to complete the
  graph over label space. Mollify and cut off; this preserves the
  spacelike property, retaining the metric up to a factor two and
  keeping the starts hot. Still maximal by `Split.recut`.
* In the resulting metric on the reduced bands, the angular projection
  scaled by `1/(2Cr)` has strictly short derivative (Euclidean norm
  on the target): use the factor two, the input projection bound
  `c = Cr` and Euclidean ≤ √2 times sup.
* Anchor by the labels of the reduced-band starts. Each longitudinal
  path starting there escapes all compacts with the angular parameter
  fixed. Thus for compact `Q` containing the anchors, projecting
  its frontier covers all scaled reduced disks, area `1/(2C)^2` each.
  This gives the required `Projects`. To reserve a ball inside the
  anchors, just add a small closed ball around an anchor (still hot)
  and reserve a smaller one; the frontier necessarily avoids it.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

open scoped Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix
noncomputable section

section
namespace Joint.Recut.Strip
open SmoothBranching SmoothBranching.Extensions

open _root_.Set _root_.Filter Topology Split.Temp
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise

variable {X : Mission}

/-! ## Completing and smoothing spacelike graphs -/

lemma cutoff {S U : Set (V 3)} (hs : IsClosed S) (h : S ⊆ interior U) :
    ∃ φ : V 3 → ℝ, ContDiff ℝ ∞ φ ∧ (∀ x ∈ S, φ =ᶠ[𝓝 x] 1) ∧ tsupport φ ⊆ U := by
  obtain ⟨φ,hc,-,he,ht⟩ := (flat 3).exists_cutoff hs h
  refine ⟨φ, contDiff_iff_contDiffAt.mpr (fun x => ?_), he, ht⟩
  exact hc le_rfl (reg_flat (k := ∞) x)

lemma extend {S U : Set (V 3)} (hs : IsClosed S) (h : S ⊆ interior U)
    {f : V 3 → ℝ} (hf : ∀ x ∈ U, ContDiffAt ℝ 1 f x) :
    ∃ g, ContDiff ℝ 1 g ∧ ∀ x ∈ S, g =ᶠ[𝓝 x] f := by
  obtain ⟨φ,hc,he,ht⟩ := cutoff hs h
  refine ⟨fun x => φ x * f x, contDiff_iff_contDiffAt.mpr fun x => ?_, fun x hx => ?_⟩
  · by_cases hx : x ∈ tsupport φ
    · exact ((hc.of_le (by simp)).contDiffAt).mul (hf _ (ht hx))
    · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
      rw [hy, Pi.zero_apply, zero_mul]
  · filter_upwards [he x hx] with y hy
    rw [hy, Pi.one_apply, one_mul]

variable (p : Split X.g X.U X.σ)

abbrev metric (X : Mission) (τ : V 3 → X.M) := X.g.first (flat 3) τ

lemma metric_congr {τ υ : V 3 → X.M} {x} (h : τ =ᶠ[𝓝 x] υ) :
    metric X τ x = metric X υ x :=
  (Mfd.pullback_congr (M := flat 3) (N := X.M) h X.g.mat).eq_of_nhds

lemma complete [Split.API] (hX : X.Valid)
    {S D : Set (V 3)} (hS : IsClosed S) (ho : IsOpen D) (hs : S ⊆ D)
    (f : V 3 → ℝ) (hf : ∀ x ∈ D, ContDiffAt ℝ 1 f x)
    (ht : ∀ᶠ x in cocompact _, x ∈ D → f x = 0)
    (hp : ∀ x ∈ D, p.Spacelike f x)
    (ha : X.g.Acausal X.U (p.graph f '' D)) :
    ∃ g, ContDiff ℝ 1 g ∧ (∀ᶠ x in cocompact _, g x = 0) ∧
      (∀ x, p.Spacelike g x) ∧ ∀ x ∈ S, p.graph g =ᶠ[𝓝 x] p.graph f := by
  obtain ⟨V,hV,hsv,hvd⟩ := normal_exists_closure_subset hS ho hs
  obtain ⟨F,hF,he⟩ := extend (isClosed_closure (s := V)) (by rwa [ho.interior_eq]) hf
  have he' (x) (hx : x ∈ closure V) : p.graph F =ᶠ[𝓝 x] p.graph f := by
    filter_upwards [he x hx] with y hy
    rw [Split.graph, Split.graph, hy]
  have tF : ∀ᶠ x in cocompact _, x ∈ closure V → F x = 0 := by
    filter_upwards [ht] with x hx hx'
    rw [(he x hx').eq_of_nhds, hx (hvd hx')]
  have sF (x) (hx : x ∈ closure V) : p.Spacelike F x := by
    change (metric X _ _).PosDef
    rw [metric_congr (he' x hx)]
    exact hp x (hvd hx)
  have aF : X.g.Acausal X.U (p.graph F '' closure V) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [(he' x hx).eq_of_nhds, (he' y hy).eq_of_nhds]
    exact ha ⟨_, hvd hx, rfl⟩ ⟨_, hvd hy, rfl⟩
  obtain ⟨g,hg,hge,hgt,hgp⟩ := Split.complete p hX.toDev isClosed_closure hF tF sF aF
  refine ⟨g,hg,hgt,hgp, fun x hx => ?_⟩
  filter_upwards [hV.mem_nhds (hsv hx)] with y hy
  rw [Split.graph, Split.graph, hge (subset_closure hy), (he y (subset_closure hy)).eq_of_nhds]

lemma approx {f : V 3 → ℝ} (hf : ContDiff ℝ 1 f)
    (ht : ∀ᶠ x in cocompact _, f x = 0) :
    ∃ g : ℕ → V 3 → ℝ, (∀ i, ContDiff ℝ ∞ (g i)) ∧ (∀ x, TendsCAt 1 atTop g f x) ∧
      ∃ K : Set (V 3), IsCompact K ∧ ∀ i, EqOn (g i) f Kᶜ := by
  obtain ⟨g,hg,hgf,-⟩ := PDE.smoothApprox (n := 1) hf
  obtain ⟨S,hS,hfS⟩ := mem_cocompact.mp ht
  change ∀ ⦃x⦄, x ∉ S → f x = 0 at hfS
  obtain ⟨K,hK,h⟩ := exists_compact_superset hS
  obtain ⟨φ,hc,he,hφ⟩ := cutoff hS.isClosed h
  refine ⟨fun i x => φ x * g i x, fun i => hc.mul (hg i), fun x => ?_, K,hK,?_⟩
  · have eq : (fun x => φ x * f x) = f := by
      ext z
      by_cases hz : z ∈ S
      · rw [(he _ hz).eq_of_nhds, Pi.one_apply, one_mul]
      · rw [hfS hz, mul_zero]
    rw [← eq]
    exact (hc.of_le (show 1 ≤ _ by simp)).contDiffAt.tendsCAt.mul (hgf _ trivial)
  · intro i x hx
    dsimp only
    rw [hfS (fun hx' => hx (interior_subset (h hx'))),
      image_eq_zero_of_notMem_tsupport (fun hx' => hx (hφ hx')), zero_mul]

lemma metric_symm (hX : X.Valid) {τ : V 3 → X.M} {x} (hx : τ x ∈ X.U) :
    (metric X τ x).IsSymm := (hX.good _ hx).isSymm.pull _

lemma smooth [Split.API] (hX : X.Valid) {f : V 3 → ℝ} (hf : ContDiff ℝ 1 f)
    (ht : ∀ᶠ x in cocompact _, f x = 0) (hp : ∀ x, p.Spacelike f x)
    {A : Set (V 3)} (hA : IsCompact A) {T : Test} (ha : MapsTo (p.graph f) A (T.hot X)) :
    ∃ τ, X.g.MG X.U τ ∧ τ =ᶠ[cocompact _] X.σ ∧ MapsTo τ A (T.hot X) ∧
      ∀ x v, bil (metric X (p.graph f) x) v v ≤ 2 * bil (metric X τ x) v v := by
  obtain ⟨g,hg,hgf,K,hK,he⟩ := approx hf ht
  let τ i := p.graph (g i)
  let q i := metric X (τ i)
  let q₀ := metric X (p.graph f)
  have htτ (x) : TendsMCAt (flat 3) X.M 1 atTop τ (p.graph f) x := by
    have htx : ContDiff ℝ 1 (fun z : ℝ × V 3 => tx z.1 z.2) := contDiff_fst.tx contDiff_snd
    exact (tendsMCAt_flat_iff.mpr
      (((hgf x).prodMk tendsCAt_id).post htx.contDiffAt)).post ((p.cd _).of_le (by simp))
  have hot : ∀ᶠ i in atTop, ∀ x ∈ A, τ i x ∈ T.hot X :=
    hA.eventually_all fun x hx => (htτ x).tendsto.eventually ((T.isOpen hX).mem_nhds (ha hx))
  have pos : ∀ᶠ i in atTop, ∀ x ∈ K,
      (q i x).PosDef ∧ (q i x + q i x - q₀ x).PosDef := by
    refine hK.eventually_all fun x _ => ?_
    have tm : X.M.TensorAt 0 X.g.mat (p.graph f x) :=
      (show X.M.TensorAt ∞ X.g.mat (p.graph f x) from
        hX.smooth _ (p.mem _)).of_le (by simp)
    have tc : TendsCAt 0 atTop q q₀ x :=
      Mfd.tendsTensorAt_flat_iff.mp (tm.tendsTensorAt.pullback (htτ x))
    have tq := tc.tendsto
    have td := (tq.add tq).sub (tc.contDiffAt.continuousAt.tendsto.comp tendsto_snd)
    rw [add_sub_cancel_right] at td
    have px : (q₀ x).PosDef := hp x
    filter_upwards [tq.eventually px.eventually_symm, td.eventually px.eventually_symm]
      with z hz hd
    have sy : (q z.1 z.2).IsSymm := metric_symm hX (p.mem _)
    exact ⟨hz sy, hd ((sy.add sy).sub (hp z.2).isSymm)⟩
  obtain ⟨i,hot',pos'⟩ := (hot.and pos).exists
  have t : τ i =ᶠ[cocompact _] X.σ := by
    filter_upwards [hK.compl_mem_cocompact, ht] with x hx hx'
    dsimp only [τ]
    rw [Split.graph, he i hx, hx', p.mark]
  have pos'' (x) : (q i x).PosDef ∧ (q i x + q i x - q₀ x).PosDef := by
    by_cases hx : x ∈ K
    · exact pos' x hx
    · have h : q i x = q₀ x := by
        apply metric_congr
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
        dsimp only [τ]
        rw [Split.graph, Split.graph, he i hy]
      rw [h, add_sub_cancel_right]
      exact ⟨hp x, hp x⟩
  refine ⟨τ i, Split.recut hX (fun x => p.mem _) ?_ (fun x => (pos'' x).1) t,
    t, fun x hx => hot' x hx, fun x v => ?_⟩
  · exact p.cd.comp (cd_flat_iff.mpr ((hg i).tx contDiff_id))
  · have h := (pos'' x).2.bil_nonneg v
    rw [sub_bil, add_bil, ← two_mul] at h
    exact sub_nonneg.mp h

/-! ## Projecting onto labels -/

variable {N : ℕ} {s : Bands N} {T : Test} {f : V 3 → X.M} {c : ℝ}

lemma Good.space (h : Good X T s f c) (hX : X.Valid)
    {x} (hx : x ∈ s.domain) : (metric X f x).PosDef :=
  posDef_iff_bil.mpr ⟨metric_symm hX (h.maps hx), fun {v} hv =>
    pos_of_mul_pos_right ((sq_nonneg _).trans_lt (h.short x hx v hv)) (sq_nonneg _)⟩

include p in
lemma Good.ac (h : Good X T s f c) : X.g.Acausal X.U (f '' s.domain) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ z h₁ h₂
  obtain rfl := h.acausal hx hy (h₁.trans h₂)
  let q := p.e.symm (f x)
  have m : f x ∈ range (p.e ∘ tx (q 0)) := by
    refine ⟨sp q, ?_⟩
    rw [Function.comp_apply, tx_sp]
    exact p.right (h.maps hx)
  exact (p.cauchy _).acausal m m h₁ h₂

abbrev Map := OpenPartialHomeomorph (V 3) (V 3)

structure Chart (T : Test) (s : Bands N) (f : V 3 → X.M) (c : ℝ) (e : Map) : Prop where
  valid : X.Valid
  good : Good X T s f c
  src : e.source = interior s.domain
  projects : (e : V 3 → V 3) = foot p ∘ f
  back {x} : x ∈ e.target → CdAt (flat 3) (flat 3) 1 e.symm x

lemma Good.foot_cd' (h : Good X T s f c) {x} (hx : x ∈ s.domain) :
    CdAt (flat 3) (flat 3) 1 (foot p ∘ f) x := by
  refine CdAt.comp (M := flat 3) (N := X.M) (f := f) x ?_ (h.cd x hx)
  exact (foot_cd p (h.maps hx)).of_le (by simp)

lemma chart [Lor.PathTheory] (hX : X.Valid) (h : Good X T s f c) :
    ∃ e, Chart p T s f c e := by
  have cd : CdOn (flat 3) (flat 3) 1 (foot p ∘ f) (interior s.domain) :=
    fun _ hx => (h.foot_cd' p (interior_subset hx)).cdWithinAt
  have det (x) (hx : x ∈ interior s.domain) :=
    let hx' := interior_subset hx
    foot_nonsingular p hX.toRegular x (h.maps hx') (h.cd x hx') (h.space hX hx')
  have inj : InjOn (foot p ∘ f) s.domain := by
    have j := foot_injOn p hX.toRegular h.maps.image_subset (h.ac p)
    intro x hx y hy he
    apply h.acausal hx hy
    rw [j (mem_image_of_mem f hx) (mem_image_of_mem f hy) he]
    exact .refl (h.maps hy)
  obtain ⟨e,pr,src,hb⟩ := cd.inverse le_rfl isOpen_interior det (inj.mono interior_subset)
  exact ⟨e,hX,h,src.symm,pr.symm, fun hx => hb.cdAt (e.open_target.mem_nhds hx)⟩

namespace Chart

variable {p} {e : Map} (r : Chart p T s f c e)
include r

lemma dom {x} (hx : x ∈ e.target) : e.symm x ∈ s.domain :=
  interior_subset (r.src.subset (e.map_target hx))

lemma cd {x} (hx : x ∈ s.domain) : CdAt (flat 3) (flat 3) 1 e x := by
  rw [r.projects]
  exact r.good.foot_cd' p hx

lemma jac_inj {x} (hx : x ∈ e.target) :
    Function.Injective (jac (flat 3) (flat 3) e.symm x).mulVec := by
  have h := jac_left_inv (r.back hx) (r.cd (r.dom hx)) (e.symm.eventually_left_inverse hx)
  apply Function.LeftInverse.injective
    (g := (jac (flat 3) (flat 3) e (e.symm x)).mulVec)
  intro v
  rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]

lemma pull_metric {x} (hx : x ∈ e.target) :
    metric X (f ∘ e.symm) x =
      pull (metric X f (e.symm x)) (jac (flat 3) (flat 3) e.symm x) :=
  Mfd.pullback_comp (r.good.cd _ (r.dom hx)) (r.back hx) X.g.mat

lemma escape (R : ℝ) :
    ∀ᶠ x in cocompact _, x ∈ s.domain → R < ‖e x‖ := by
  filter_upwards [r.good.escape R] with x hx hx'
  obtain ⟨z,hz,he⟩ := hx hx'
  rw [r.projects, Function.comp_apply, he, foot_mark]
  exact hz

lemma compact {K : Set (V 3)} (hK : IsCompact K) (hk : K ⊆ s.domain) :
    IsCompact (e '' K) :=
  hK.image_of_continuousOn fun _ hx => (r.cd (hk hx)).continuousAt.continuousWithinAt

lemma closed {K : Set (V 3)} (hK : IsClosed K) (hk : K ⊆ s.domain) :
    IsClosed (e '' K) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨R,hR⟩ := exists_gt ‖x‖
  obtain ⟨C,hC,h⟩ := mem_cocompact.mp (r.escape R)
  have hc := r.compact (hC.inter_right hK) (inter_subset_right.trans hk)
  have hx' : x ∈ (e '' (C ∩ K))ᶜ := fun hx' => hx (image_mono inter_subset_right hx')
  filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hx', continuous_norm.continuousAt.eventually
    (gt_mem_nhds hR)]
  rintro _ h₁ h₂ ⟨y,hy,rfl⟩
  have : y ∈ Cᶜ := fun hc => h₁ ⟨_,⟨hc,hy⟩,rfl⟩
  exact (h this (hk hy)).not_gt h₂

lemma graph :
    ∃ g, (∀ x ∈ e.target, ContDiffAt ℝ 1 g x) ∧
      (∀ᶠ x in cocompact _, x ∈ e.target → g x = 0) ∧
      EqOn (p.graph g) (f ∘ e.symm) e.target := by
  let z := p.e.symm ∘ (f ∘ e.symm)
  let g x := z x 0
  refine ⟨g, fun x hx => ?_, ?_, fun x hx => ?_⟩
  · have m := r.good.maps (r.dom hx)
    have hz : CdAt (flat 3) (flat 4) 1 z x :=
      ((cd_sym p m).of_le (by simp)).comp x
        ((r.good.cd _ (r.dom hx)).comp _ (r.back hx))
    exact (contDiffAt_apply ℝ ℝ 0 (z x)).comp x (cdAt_flat_iff.mp hz)
  · obtain ⟨K,hK,h⟩ := mem_cocompact.mp (r.good.escape 0)
    filter_upwards [(r.compact (hK.inter_right s.isClosed_domain)
      inter_subset_right).compl_mem_cocompact] with x hx hx'
    have hc : e.symm x ∈ Kᶜ :=
      fun hc => hx ⟨_,⟨hc,r.dom hx'⟩,e.right_inv hx'⟩
    obtain ⟨w,-,he⟩ := h hc (r.dom hx')
    simp [g, z, he, ← p.mark, p.left]
  · have he : sp (z x) = x := by
      change (foot p ∘ f) (e.symm x) = x
      rw [← r.projects, e.right_inv hx]
    have eq : tx (g x) x = z x := by
      simpa only [he] using tx_sp (z x)
    rw [Split.graph, eq]
    exact p.right (r.good.maps (r.dom hx))

lemma recut [Split.API] {S A : Set (V 3)} (hS : IsClosed S) (hs : S ⊆ e.target)
    (hA : IsCompact A) (has : A ⊆ S) (ha : MapsTo (f ∘ e.symm) A (T.hot X)) :
    ∃ τ, X.g.MG X.U τ ∧ τ =ᶠ[cocompact _] X.σ ∧ MapsTo τ A (T.hot X) ∧
      ∀ x ∈ S, ∀ v, bil (metric X (f ∘ e.symm) x) v v ≤ 2 * bil (metric X τ x) v v := by
  obtain ⟨g,hg,ht,he⟩ := r.graph
  have germ {x} (hx : x ∈ e.target) : p.graph g =ᶠ[𝓝 x] f ∘ e.symm :=
    he.eventuallyEq_of_mem (e.open_target.mem_nhds hx)
  have hp x (hx : x ∈ e.target) : (metric X (p.graph g) x).PosDef := by
    rw [metric_congr (germ hx), r.pull_metric hx]
    exact (r.good.space r.valid (r.dom hx)).pull (r.jac_inj hx)
  have ac : X.g.Acausal X.U (p.graph g '' e.target) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [he hx, he hy]
    exact r.good.ac p ⟨_, r.dom hx, rfl⟩ ⟨_, r.dom hy, rfl⟩
  obtain ⟨g',hg',ht',hp',he'⟩ := complete p r.valid hS e.open_target hs g hg ht hp ac
  have germ' {x} (hx : x ∈ S) : p.graph g' =ᶠ[𝓝 x] f ∘ e.symm :=
    (he' _ hx).trans (germ (hs hx))
  have ha' : MapsTo (p.graph g') A (T.hot X) := by
    intro x hx
    rw [(germ' (has hx)).eq_of_nhds]
    exact ha hx
  obtain ⟨τ,hτ,hτt,hτa,h⟩ := smooth p r.valid hg' ht' hp' hA ha'
  refine ⟨τ,hτ,hτt,hτa, fun x hx v => ?_⟩
  rw [← metric_congr (germ' hx)]
  exact h x v

end Chart

/-! ## Short angular projection -/

def angle (e : Map) (c : ℝ) : V 3 → V 2 :=
  (2*c)⁻¹ • ((spCLM 2) ∘ e.symm)

lemma angle_bound {c q : ℝ} (hc : 0 < c) {v : V 2}
    (h : ‖v‖ ^ 2 < c ^ 2 * (2 * q)) :
    ((2*c)⁻¹ • v) ⬝ᵥ ((2*c)⁻¹ • v) < q := by
  have b : v ⬝ᵥ v ≤ 2 * ‖v‖ ^ 2 := calc
    _ ≤ ∑ _i : Fin 2, ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ => by
      rw [← sq]
      exact sq_le_sq.mpr ((norm_le_pi_norm v i).trans (le_abs_self _))
    _ = _ := by simp
  rw [← bil_one, bil_smul_smul, bil_one, inv_pow,
    inv_mul_lt_iff₀ (show 0 < (2*c)^2 by positivity)]
  linarith

lemma Chart.short {p} {e : Map} (r : Chart (X := X) p T s f c e) (hc : 0 < c)
    {x} (hx : x ∈ e.target) {g : Mat 3 3}
    (hg : ∀ v, bil (metric X (f ∘ e.symm) x) v v ≤ 2 * bil g v v) :
    ContDiffAt ℝ 1 (angle e c) x ∧
      ∀ v ≠ 0, let w := fderiv ℝ (angle e c) x v; w ⬝ᵥ w < bil g v v := by
  have h := cdAt_flat_iff.mp (r.back hx)
  refine ⟨contDiffAt_const.smul ((spCLM 2).contDiff.contDiffAt.comp x h), fun v hv => ?_⟩
  have hd := ((spCLM 2).hasFDerivAt.comp x
    (h.differentiableAt (by simp)).hasFDerivAt).const_smul ((2*c)⁻¹)
  rw [angle, hd.fderiv]
  suffices ‖sp (fderiv ℝ e.symm x v)‖ ^ 2 < c ^ 2 * (2 * bil g v v) from angle_bound hc this
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (hg v) (sq_nonneg _))
  rw [r.pull_metric hx, bil_pull, ← jac_flat_mulVec]
  apply r.good.short _ (r.dom hx)
  intro he
  exact hv (r.jac_inj hx (by rw [he, Matrix.mulVec_zero]))

/-! ## Smaller bands and crossing a frontier -/

lemma marks_nonempty (h : s.Ok) (hn : 0 < N) : s.marks.Nonempty := by
  let i : Fin N := ⟨0,hn⟩
  exact ⟨tx (s.t i) (s.a i), i, by simp, by simp [Bands.disk, h.pos.le]⟩

lemma shrink (hX : X.Valid) (hs : s.Ok) (h : Good X T s f c) :
    ∃ b : Bands N, b.Ok ∧ b.r = s.r / 2 ∧
      b.domain ⊆ interior s.domain ∧ MapsTo f b.marks (T.hot X) := by
  have hot (i) : ∃ t < s.t i, ∀ z ∈ s.disk i, f (tx t z) ∈ T.hot X := by
    have g : ∀ᶠ t in 𝓝 (s.t i), ∀ z ∈ s.disk i, f (tx t z) ∈ T.hot X := by
      refine (isCompact_closedBall ..).eventually_forall_of_forall_eventually fun z hz => ?_
      have m : tx (s.t i) z ∈ s.marks := ⟨i, by simp, by simpa [Bands.disk] using hz⟩
      exact ((h.cd _ (s.marks_subset m)).continuousAt.comp
        (f := fun p : ℝ × V 2 => tx p.1 p.2) (x := (s.t i,z))
        (continuousAt_fst.tx continuousAt_snd)).eventually ((T.isOpen hX).mem_nhds (h.hot m))
    exact (eventually_mem_nhdsWithin.and (g.filter_mono
      (nhdsWithin_le_nhds (s := Iio _)))).exists
  choose t ht hot using hot
  let b : Bands N := ⟨t,s.a,s.r / 2⟩
  have hr : b.r < s.r := half_lt_self hs.pos
  have sub (i) : b.disk i ⊆ s.disk i := Metric.closedBall_subset_closedBall hr.le
  refine ⟨b, ⟨half_pos hs.pos, fun i j ne => (hs.disjoint ne).mono (sub i) (sub j)⟩, rfl, ?_, ?_⟩
  · rintro x ⟨i,hx,hz⟩
    rw [mem_interior_iff_mem_nhds]
    have a := (continuous_apply 0).continuousAt.eventually
      (gt_mem_nhds (hx.trans_lt (ht i)))
    have z : sp x ∈ Metric.ball (s.a i) s.r :=
      (Metric.mem_closedBall.mp hz).trans_lt hr
    filter_upwards [a, continuous_sp.continuousAt.eventually (Metric.isOpen_ball.mem_nhds z)]
      with y hy hy'
    exact ⟨i,le_of_lt hy,Metric.ball_subset_closedBall hy'⟩
  · rintro x ⟨i,hx,hz⟩
    rw [← tx_sp x, hx]
    exact hot i _ (sub i hz)

lemma meet_frontier {Z Q : Set (V 3)} (hz : IsPreconnected Z)
    (h : (Z ∩ Q).Nonempty) (h' : (Z ∩ Qᶜ).Nonempty) : (Z ∩ frontier Q).Nonempty := by
  classical
  rw [frontier_eq_closure_inter_closure]
  exact isPreconnected_closed_iff.mp hz _ _ isClosed_closure isClosed_closure
    (fun x _ => if hx : x ∈ Q then .inl (subset_closure hx) else .inr (subset_closure hx))
    (h.mono (inter_subset_inter_right _ subset_closure))
    (h'.mono (inter_subset_inter_right _ subset_closure))

open scoped Pointwise
open MeasureTheory

variable {p} {e : Map} {b : Bands N}

lemma cover (r : Chart p T s f c e) (hb : b.domain ⊆ e.source)
    {Q} (hm : e '' b.marks ⊆ Q) (hQ : IsCompact Q) :
    (⋃ i, (2*c)⁻¹ • b.disk i) ⊆ angle e c '' (e '' b.domain ∩ frontier Q) := by
  refine iUnion_subset fun i => ?_
  rintro _ ⟨z,hz,rfl⟩
  let Z := (fun t => e (tx t z)) '' Iic (b.t i)
  have dom {t} (ht : t ≤ b.t i) : tx t z ∈ b.domain :=
    ⟨i, by simpa using ht, by simpa using hz⟩
  have pc : IsPreconnected Z :=
    isPreconnected_Iic.image _ fun t ht =>
      ((e.continuousAt (hb (dom ht))).comp (f := fun t => tx t z)
        (continuousAt_id.tx continuousAt_const)).continuousWithinAt
  have meets : (Z ∩ Q).Nonempty := by
    have m : tx (b.t i) z ∈ b.marks := ⟨i, by simp, by simpa using hz⟩
    exact ⟨_, ⟨_, self_mem_Iic, rfl⟩, hm ⟨_,m,rfl⟩⟩
  have escapes : (Z ∩ Qᶜ).Nonempty := by
    obtain ⟨R,hR⟩ := hQ.exists_bound_of_continuousOn continuousOn_id
    have tail : Tendsto (fun t => tx t z) atBot (cocompact _) := by
      rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      apply tendsto_atTop_mono _ tendsto_neg_atBot_atTop
      intro t
      rw [norm_tx, Real.norm_eq_abs]
      exact (neg_le_abs _).trans (le_max_left ..)
    obtain ⟨t,ht,h⟩ := ((eventually_le_atBot (b.t i)).and (tail.eventually (r.escape R))).exists
    exact ⟨_, ⟨_, ht, rfl⟩, fun hq =>
      (h (interior_subset (r.src.subset (hb (dom ht))))).not_ge (hR _ hq)⟩
  obtain ⟨_,⟨t,ht,rfl⟩,hf⟩ := meet_frontier pc meets escapes
  refine ⟨_, ⟨⟨_,dom ht,rfl⟩,hf⟩, ?_⟩
  change (2*c)⁻¹ • sp (e.symm (e (tx t z))) = (2*c)⁻¹ • z
  rw [e.left_inv (hb (dom ht)), sp_tx]

lemma volume_disks (hb : b.Ok) (hc : 0 < c) :
    volume (⋃ i, (2*c)⁻¹ • b.disk i) = ENNReal.ofReal (N * (b.r / c)^2) := by
  let a := (2*c)⁻¹
  have ha : 0 < a := by unfold a; positivity
  have ball (i) : a • b.disk i = Metric.closedBall (a • b.a i) (a * b.r) := by
    rw [Bands.disk, smul_closedBall _ _ hb.pos.le, Real.norm_of_nonneg ha.le]
  have vol (i) : volume (a • b.disk i) = ENNReal.ofReal ((b.r / c)^2) := by
    rw [ball, Real.volume_pi_closedBall _ (mul_nonneg ha.le hb.pos.le),
      Fintype.card_fin, show 2 * (a * b.r) = b.r / c by unfold a; field]
  change volume (⋃ i, a • b.disk i) = _
  rw [measure_iUnion, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  · simp [vol, tsum_fintype]
  · intro i j ne
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    obtain rfl := smul_right_injective _ ha.ne' he
    exact disjoint_left.mp (hb.disjoint ne) hx hy
  · intro i
    rw [ball]
    exact measurableSet_closedBall

/-! ## Anchoring -/

lemma anchors {A D : Set (V 3)} (hA : IsCompact A) (hne : A.Nonempty)
    (ho : IsOpen D) (ha : A ⊆ D) :
    ∃ K, ∃ B : Ball, IsCompact K ∧ A ⊆ K ∧ K ⊆ D ∧ B.closed ⊆ interior K := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨R,hR,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds (ha hx))
  refine ⟨A ∪ Metric.closedBall x R, ⟨x,R/2,half_pos hR⟩,
    hA.union (isCompact_closedBall ..), subset_union_left, union_subset ha h, ?_⟩
  intro y hy
  have m : y ∈ Metric.ball x R := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact ((norm_le_rad _).trans hy).trans_lt (half_lt_self hR)
  exact interior_maximal (Metric.ball_subset_closedBall.trans subset_union_right)
    Metric.isOpen_ball m

lemma prospects [Lor.PathTheory] [Split.API] (hX : X.Valid) (hs : s.Ok)
    (h : Good X T s f c) (hc : 0 < c) (hn : 0 < N)
    {L : ℝ} (hl : L < N * (s.r / 2 / c)^2) : Prospects X T L := by
  obtain ⟨p⟩ := Split.split hX.toDev
  obtain ⟨e,r⟩ := chart p hX h
  obtain ⟨b,hb,hr,hd,hb'⟩ := shrink hX hs h
  have hd' := hd.trans interior_subset
  rw [← r.src] at hd
  let S := e '' b.domain
  let A := e '' b.marks
  have hS : IsClosed S := r.closed b.isClosed_domain hd'
  have hs' : S ⊆ e.target := image_subset_iff.mpr fun _ hx => e.map_source (hd hx)
  have hA : IsCompact A := r.compact b.isCompact_marks (b.marks_subset.trans hd')
  have ha : MapsTo (f ∘ e.symm) A (T.hot X) := by
    rintro _ ⟨x,hx,rfl⟩
    rw [Function.comp_apply, e.left_inv (hd (b.marks_subset hx))]
    exact hb' hx
  obtain ⟨τ,hτ,ht,hot,hmet⟩ := r.recut hS hs' hA (image_mono b.marks_subset) ha
  obtain ⟨K,B,hK,hak,hk,hB⟩ := anchors hA ((marks_nonempty hb hn).image e)
    ((T.isOpen hX).preimage hτ.embedding.continuous) hot
  refine ⟨K,B,τ,hK,hB.trans interior_subset,hτ,ht,hk,_,hl, fun Q hq hQ => ?_⟩
  refine ⟨S ∩ frontier Q, ?_, angle e c, ?_, fun x hx =>
    r.short hc (hs' hx.1) (hmet x hx.1)⟩
  · exact fun x hx => ⟨hx.2, fun hx' => hx.2.2 (interior_mono hq (hB hx'))⟩
  · rw [← hr, ← volume_disks hb hc]
    exact measure_mono (cover r hd (hak.trans hq) hQ)

public theorem api [Lor.PathTheory] [Split.API] : API where
  prospects L {C} hC := by
    have t : Tendsto (fun N : ℕ => (N:ℝ) * ((2*C)⁻¹)^2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
    filter_upwards [eventually_gt_atTop 0, t.eventually (eventually_gt_atTop L)]
      with N hn hl X T s f hX hs h
    refine prospects hX hs h (mul_pos hC hs.pos) hn ?_
    have := hs.pos
    rw [show s.r / 2 / (C*s.r) = (2*C)⁻¹ by field]
    exact hl

end Joint.Recut.Strip
end

public section

namespace Assembly.Joint

attribute [scoped instance] BlackHoleFormation.Joint.Recut.Strip.api

end Assembly.Joint

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
