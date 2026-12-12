import OAI.Geometry.ExoticSphere.Pages.DefiningFunctions
import OAI.Geometry.Manifold.PlanarMulticurve.CurveClasses

/-!
We construct signed defining functions for curves by gluing local sign choices.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Pages.PlanarCurves

open Set Function Filter _root_.Topology TopologicalSpace
open Skein.FramedFamily Skein.FramedCurve Manifold.PlanarIsotopy Manifold.PlanarMulticurve

variable {n : ℕ} {γ : Set ℂ}

structure SignedFunction (n : ℕ) (γ : Set ℂ) extends DefiningFunction n γ where
  color : ∀ x, x ∉ γ → (f x < 0 ↔ insideParity γ x = 1)

namespace SignedFunction

private local instance : T2Space ComplexPlane.X := inferInstanceAs (T2Space ℂ)
private local instance : SecondCountableTopology ComplexPlane.X :=
  inferInstanceAs (SecondCountableTopology ℂ)

private lemma smoothJordanCurve (h : Multicurve n γ) {c : Set ℂ} (hc : c ∈ components γ) :
    SmoothJordanCurve c := by
  obtain ⟨x, hx, rfl⟩ := hc
  obtain ⟨_, _, f, a, rfl⟩ := loops h.compact h.mid
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  rw [← a.component hi]
  rw [show f i '' CurveShape.loop.span = range (f i) from image_univ]
  exact smoothJordanCurve_of_chunk (a.embeddedArc i)

open Classical

private def Signed (c : Set ℂ) (color : ℂ → ZMod 2) : Prop :=
  ∃ f : ℂ → ℝ,
    (∀ x, SmoothAt ComplexPlane R f x) ∧
    (∀ x, f x = 0 ↔ x ∈ c) ∧
    (∀ x ∈ c, Surjective (derivAt ComplexPlane R f x)) ∧
    (∀ x, x ∉ c → (f x < 0 ↔ color x = 1)) ∧
    (∀ᶠ x in cocompact ℂ, 0 < f x)

private def test (c : Set ℂ) (x : ℂ) : ZMod 2 :=
  if x ∈ innerRegion c then 1 else 0

open scoped ContDiff

private def radius (x : ℂ) := ‖x‖ ^ 2 - 1

private lemma radius_smoothAt (x : ℂ) : SmoothAt ComplexPlane R radius x := by
  have h : ContDiff ℝ ∞ radius := (contDiff_id.norm_sq ℝ).sub contDiff_const
  exact smoothAt_of_global (A := ComplexPlane) (B := R) h.contMDiff x

private lemma radius_surj {x : ℂ} (h : ‖x‖ = 1) :
    Surjective (derivAt ComplexPlane R radius x) := by
  have e : derivAt ComplexPlane R radius x = 2 • innerSL ℝ x :=
    (d_self ..).trans (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const 1).fderiv)
  rw [e]
  change Surjective ⇑(2 • innerSL ℝ x : ℂ →L[ℝ] ℝ)
  intro y
  refine ⟨(y/2) • x, ?_⟩
  rw [two_smul, add_apply, map_smul, innerSL_apply_apply,
    real_inner_self_eq_norm_sq, h, smul_eq_mul]
  ring

private lemma signed_ring {c} (h : SmoothJordanCurve c) : Signed c (test c) := by
  obtain ⟨a, b⟩ := h.straightensCurve
  have ha (x) : Skein.FramedFamily.LocalDiffeoAt ComplexPlane ComplexPlane a x :=
    a.isLocalDiffeomorph x
  have e (x) : ‖a x‖ = 1 ↔ x ∈ c := by rw [b.curve, mem_preimage, mem_sphere_zero_iff_norm]
  refine ⟨radius ∘ a, fun x => (radius_smoothAt _).comp (ha x).smoothAt, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [← e, comp_apply, radius]
    constructor
    · intro hx; nlinarith [norm_nonneg (a x)]
    · intro hx; rw [hx]; norm_num
  · intro x hx
    rw [(radius_smoothAt _).d_comp (ha x).smoothAt]
    exact (radius_surj ((e x).mpr hx)).comp (ha x).bij.2
  · intro x _
    have i : x ∈ innerRegion c ↔ ‖a x‖ < 1 := by rw [b.innerRegion_eq,mem_preimage,mem_ball_zero_iff]
    simp [test, i, radius]
  · have c : IsCompact (a ⁻¹' Metric.closedBall 0 1) :=
      a.toHomeomorph.isProperMap.isCompact_preimage (isCompact_closedBall _ _)
    filter_upwards [c.compl_mem_cocompact] with x hx
    rw [mem_compl_iff, mem_preimage, mem_closedBall_zero_iff, not_le] at hx
    rw [comp_apply, radius]
    nlinarith

private lemma reg_prod {f g : ℂ → ℝ} {x : ℂ}
    (sf : SmoothAt ComplexPlane R f x) (sg : SmoothAt ComplexPlane R g x)
    (h : Surjective (derivAt ComplexPlane R g x)) (hx : g x = 0) (nz : f x ≠ 0) :
    Surjective (derivAt ComplexPlane R (f*g) x) := by
  intro y
  change ℝ at y
  obtain ⟨v, hv⟩ := h (y / f x)
  refine ⟨v, ?_⟩
  let df : ℝ := derivAt ComplexPlane R f x v
  let dg : ℝ := derivAt ComplexPlane R g x v
  change dg = _ at hv
  have m : derivAt ComplexPlane R (f*g) x v = f x * dg + df * g x :=
    DFunLike.congr_fun (sf.d_smul sg) v
  rw [m, hx, mul_zero, add_zero, hv, mul_div_cancel₀ y nz]

private lemma signed_empty : Signed ∅ 0 :=
  ⟨1, fun _ => smoothAt_const _,by simp,fun _ h => h.elim, by simp,
    Eventually.of_forall fun _ => zero_lt_one⟩

lemma binary (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma xor {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) {a b : ZMod 2}
    (ha : x < 0 ↔ a = 1) (hb : y < 0 ↔ b = 1) :
    x*y < 0 ↔ a+b = 1 := by
  rw [mul_neg_iff]
  rcases binary a with rfl|rfl <;> rcases binary b with rfl|rfl
  all_goals norm_num at ha hb ⊢
  all_goals grind

private lemma signed_union {c d' u v} (h : Signed c u) (k : Signed d' v)
    (apart : Disjoint c d') :
    Signed (c ∪ d') (u+v) := by
  obtain ⟨f, sf, cf, rf, nf, pf⟩ := h
  obtain ⟨g, sg, cg, rg, ng, pg⟩ := k
  refine ⟨f*g, fun x => (sf x).mul (sg x), ?_, ?_, ?_,
    (pf.and pg).mono fun _ h => mul_pos h.1 h.2⟩
  · simp [cf, cg]
  · rintro x (hx|hx)
    · rw [mul_comm]
      exact reg_prod (sg x) (sf x) (rf x hx) ((cf x).mpr hx)
        (fun e => disjoint_left.mp apart hx ((cg x).mp e))
    · exact reg_prod (sf x) (sg x) (rg x hx) ((cg x).mpr hx)
        (fun e => disjoint_left.mp apart ((cf x).mp e) hx)
  · simp only [mem_union, not_or]
    exact fun x h => xor ((cf x).not.mpr h.1) ((cg x).not.mpr h.2)
      (nf x h.1) (ng x h.2)

private lemma signed_all (h : Multicurve n γ) : Signed γ (insideParity γ) := by
  have cc : (components γ).Finite := h.toCompactCurve.finite
  have paint (s : Finset (Set ℂ)) (sub : ↑s ⊆ components γ) :
      Signed (⋃ c ∈ s, c) (∑ c ∈ s, test c) := by
    induction s using Finset.induction with
    | empty => simpa using signed_empty
    | @insert a s ha ih =>
      rw [Finset.coe_insert, insert_subset_iff] at sub
      rw [Finset.sum_insert ha, Finset.set_biUnion_insert]
      apply signed_union (signed_ring (smoothJordanCurve h sub.1)) (ih sub.2)
      rw [Set.disjoint_left]
      intro x hx hy
      obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp hy
      obtain ⟨_, _, rfl⟩ := sub.1
      obtain ⟨_, _, rfl⟩ := sub.2 hc
      exact ha (((connectedComponentIn_eq hxc).trans
        (connectedComponentIn_eq hx).symm) ▸ hc)
  have eq : (⋃ c ∈ cc.toFinset, c) = γ := by
    simp only [Finite.mem_toFinset]
    apply Subset.antisymm (iUnion₂_subset fun _ hc => ?_)
    · exact fun x hx => mem_iUnion₂.mpr
        ⟨_, ⟨x, hx, rfl⟩, mem_connectedComponentIn hx⟩
    · obtain ⟨_, _, rfl⟩ := hc
      exact connectedComponentIn_subset ..
  have cl : insideParity γ = ∑ c ∈ cc.toFinset, test c := by
    funext x
    rw [insideParity, finsum_mem_eq_finite_toFinset_sum _ cc, Finset.sum_apply]
    rfl
  simpa only [eq, ← cl] using paint cc.toFinset (by simp)

theorem exists_signedFunction (h : Multicurve n γ) : Nonempty (SignedFunction n γ) := by
  obtain ⟨f, sf, cf, rf, nf, pf⟩ := signed_all h
  have ct : Continuous f := continuous_iff_continuousAt.mpr fun x => (sf x).continuous
  obtain ⟨K, hK, kf⟩ := mem_cocompact.mp pf
  obtain ⟨L, hL, kL⟩ := exists_compact_superset hK
  let s := {x | f x ≤ 0}
  let t := (interior L)ᶜ ∪ {x | x ∈ punctures n ∧ 0 < f x}
  have cs : IsClosed s := isClosed_le ct continuous_const
  have ct' : IsClosed t :=
    isOpen_interior.isClosed_compl.union ((finite_punctures n).subset (fun _ hx => hx.1)).isClosed
  have away : Disjoint s t := by
    apply Set.disjoint_left.mpr
    intro x hx ht
    apply not_lt_of_ge (show f x ≤ 0 from hx)
    exact ht.elim (fun h => kf (mt (fun hx => kL hx) h)) And.right
  obtain ⟨b, sb, bd, u, v⟩ := bump ComplexPlane cs ct' away
  let g : ℂ → ℝ := fun x => (1 - b x) * f x + b x
  have sg : ∀ x, SmoothAt ComplexPlane R g x := fun x =>
    (((smoothAt_const _).sub (sb x)).mul (sf x)).add (sb x)
  have same (x) (hx : f x ≤ 0) : g =ᶠ[𝓝 x] f := by
    filter_upwards [u.filter_mono (nhds_le_nhdsSet (show x ∈ s from hx))] with y hy
    change b y = 0 at hy
    simp [g, hy]

  have pos (x) : 0 < g x ↔ 0 < f x := by
    rcases le_or_gt (f x) 0 with e|e
    · rw [(same x e).eq_of_nhds]
    refine iff_of_true ?_ e
    obtain ⟨lo, hi⟩ := bd x
    unfold g
    rcases hi.eq_or_lt with q|q
    · rw [q]; norm_num
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr q) e) lo
  have cg (x) : g x = 0 ↔ x ∈ γ := by
    rw [← cf]
    rcases le_or_gt (f x) 0 with e|e
    · rw [(same x e).eq_of_nhds]
    exact iff_of_false ((pos x).mpr e).ne' e.ne'
  have near (x) (hx : x ∈ t) : g =ᶠ[𝓝 x] 1 := by
    filter_upwards [v.filter_mono (nhds_le_nhdsSet hx)] with y hy
    change b y = 1 at hy
    simp [g, hy]
  exact ⟨⟨⟨g, sg, cg, (fun x hx => by
      rw [d_congr (same x ((cf x).mpr hx).le)]
      exact rf x hx),
    (fun i e => h.sub ((cg _).mp e) ⟨i, rfl⟩),
    (fun i h => near _ (.inr ⟨⟨i, rfl⟩, (pos _).mp h⟩)),
    mem_of_superset hL.compl_mem_cocompact fun x hx =>
      (near x (.inl (fun he => hx (interior_subset he)))).eq_of_nhds⟩,
    fun x hx => by
      rw [← nf x hx]
      have a := pos x
      have b := (cf x).not.mpr hx
      have c := (cg x).not.mpr hx
      clear * - a b c
      grind⟩⟩

variable (P : SignedFunction n γ)

theorem positiveAtPunctures_iff_locallyOne :
    P.PositiveAtPunctures ↔ ∀ i : Fin n, insideParity γ i.val = 0 := by
  unfold DefiningFunction.PositiveAtPunctures
  apply forall_congr'
  intro i
  have t := P.color i.val (fun hi => P.sub hi ⟨i, rfl⟩)
  have nz := P.holes i
  rcases binary (insideParity γ i.val) with e|e
  all_goals simp [e] at t ⊢
  all_goals grind

lemma black_empty (x : ℂ) : insideParity ∅ x = 0 := by
  simp [insideParity, components]

def blank (n : ℕ) : SignedFunction n ∅ :=
  ⟨DefiningFunction.blank n, fun _ _ => by rw [black_empty]; change (1 : ℝ) < _ ↔ _; simp⟩

end SignedFunction

open Classical in
def signedFunctionOfCurve (h : Multicurve n γ) : SignedFunction n γ :=
  if e : γ = ∅ then e.symm ▸ SignedFunction.blank n else Classical.choice
    (SignedFunction.exists_signedFunction h)

lemma signedFunctionOfCurve_empty (h : Multicurve n ∅) :
    signedFunctionOfCurve h = SignedFunction.blank n := by
  rw [signedFunctionOfCurve, dite_eq_left rfl]

end Pages.PlanarCurves

end

end OAI.Geometry.ExoticSphere
