import OAI.Geometry.Manifold.CircleCharts
import OAI.Geometry.Manifold.PlanarMulticurve.CheckerboardColoring

/-!
Limits along traces escaping compact sets recover the checkerboard parity at each end.
-/

namespace OAI.Geometry.Manifold.PlanarMulticurve

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Set Function Filter
open Skein.FramedFamily PlanarIsotopy ExoticSphere.Pages.PlanarCurves Skein.FramedCurve
open scoped _root_.Topology

lemma connected_puncturedPlane (n : ℕ) : IsConnected (puncturedPlane n) :=
  (finite_punctures n).countable.isConnected_compl_of_one_lt_rank (by simp)

variable {n : ℕ} {γ : Set ℂ} {F : Filter ℂ}

def endFilter : Option (Fin n) → Filter ℂ
  | none => cocompact ℂ
  | some i => 𝓝 (i.val : ℂ)

def AccumulatesAtEnd (F : Filter ℂ) (i : Option (Fin n)) : Prop :=
  (F ⊓ endFilter i).NeBot

lemma exists_accumulatesAtEnd [F.NeBot]
    (h : ∀ K : Set ℂ, IsCompact K → K ⊆ puncturedPlane n → Kᶜ ∈ F) :
    ∃ i : Option (Fin n), AccumulatesAtEnd F i := by
  let U := Ultrafilter.of F
  suffices w : ∃ i : Option (Fin n), ↑U ≤ endFilter i by
    obtain ⟨i, e⟩ := w
    exact ⟨i, NeBot.mono inferInstance (le_inf (Ultrafilter.of_le F) e)⟩
  by_cases k : ∃ K, IsCompact K ∧ K ∈ U
  · obtain ⟨K, c, m⟩ := k
    obtain ⟨x, -, t⟩ := c.ultrafilter_le_nhds U (le_principal_iff.mpr m)
    have z : x ∈ punctures n := by
      by_contra g
      obtain ⟨L, c, i, s⟩ := exists_compact_subset (open_puncturedPlane n) g
      exact Ultrafilter.compl_mem_iff_notMem.mp (Ultrafilter.of_le F (h L c s))
        (t (mem_interior_iff_mem_nhds.mp i))
    obtain ⟨i, rfl⟩ := z
    exact ⟨some i, t⟩
  · refine ⟨none, ?_⟩
    intro S s
    obtain ⟨K, c, d⟩ := mem_cocompact.mp s
    exact mem_of_superset (Ultrafilter.compl_mem_iff_notMem.mpr fun m => k ⟨K, c, m⟩) d

def endParity (γ : Set ℂ) : Option (Fin n) → ZMod 2
  | none => 0
  | some i => insideParity γ (i.val : ℂ)

lemma Multicurve.endFilter (p : Multicurve n γ) (i : Option (Fin n)) :
    ∀ᶠ x in endFilter i, x ∉ γ ∧ insideParity γ x = endParity γ i := by
  cases i with
  | none =>
    refine Eventually.and ?_ p.insideParity_far
    exact p.compact.compl_mem_cocompact
  | some i =>
    have m : (i.val : ℂ) ∉ γ := fun h => p.sub h (cast_hole i)
    refine Eventually.and ?_ (p.insideParity_local m)
    exact p.closed.isOpen_compl.mem_nhds m

lemma ParityFunction.accumulatesAtEnd {f : ℂ → ZMod 2}
    (c : ParityFunction γ (puncturedPlane n) f) (p : Multicurve n γ)
    {i j : Option (Fin n)} {G : Filter ℂ}
    (vf : AccumulatesAtEnd F i) (vg : AccumulatesAtEnd G j)
    {a b : ZMod 2}
    (ef : ∀ᶠ x in F, x ∈ puncturedPlane n ∧ f x = a)
    (eg : ∀ᶠ x in G, x ∈ puncturedPlane n ∧ f x = b) :
    endParity γ i = endParity γ j ↔ a = b := by
  have : (F ⊓ endFilter i).NeBot := vf
  have : (G ⊓ endFilter j).NeBot := vg
  obtain ⟨x, ⟨xu, ex⟩, xd, bx⟩ := ((ef.filter_mono inf_le_left).and
    ((p.endFilter i).filter_mono inf_le_right)).exists
  obtain ⟨y, ⟨yu, ey⟩, yd, by'⟩ := ((eg.filter_mono inf_le_left).and
    ((p.endFilter j).filter_mono inf_le_right)).exists
  have h := p.parityFunction_diff (p.parityFunction.mono (subset_univ (puncturedPlane n))) c
    (open_puncturedPlane n) (connected_puncturedPlane n).isPreconnected ⟨xu, xd⟩ ⟨yu, yd⟩
  rw [bx, ex, by', ey, sub_eq_sub_iff_sub_eq_sub] at h
  rw [← sub_eq_zero, h, sub_eq_zero]

lemma endParity_iff {d : Set ℂ} (h : SmoothJordanCurve d) (i : Fin n) :
    endParity d (some i) ≠ endParity d (none : Option (Fin n)) ↔
    (i.val : ℂ) ∈ enclosedPunctures n (isotopyClass n d) := by
  rw [endParity, endParity, insideParity_single h.connected, enclosedPunctures_isotopyClass]
  split <;> simp [cast_hole, *]

lemma parityFunction_level (f : ℂ → ℝ) (r : ℝ) {U : Set ℂ}
    (o : IsOpen U) (ct : ∀ x ∈ U, ContinuousAt f x)
    (zf : ∀ x ∈ U, x ∈ γ ↔ f x = r)
    (move : ∀ x ∈ γ, ∃ g : ℝ → ℂ, g r = x ∧ ContinuousAt g r ∧
      ∀ᶠ t in 𝓝 r, f (g t) = t) :
    ParityFunction γ U (fun x => if f x < r then 1 else 0) := by
  constructor
  · intro x hx d
    rcases lt_or_gt_of_ne (mt (zf x hx).mpr d) with l|l
    · filter_upwards [(ct x hx).eventually (eventually_lt_nhds l)]
        with y m using by rw [ite_eq_left m,ite_eq_left l]
    · filter_upwards [(ct x hx).eventually (eventually_gt_nhds l)]
        with y m using by rw [ite_eq_right m.not_gt,ite_eq_right l.not_gt]
  · intro x hx h z
    obtain ⟨g, rfl, c, e⟩ := move _ h
    have freq : ∃ᶠ t in 𝓝 r, t ≠ r ∧ (if t < r then 1 else 0) = z := by
      rcases bit_alt z 0 with m|m
      · have q : ∃ᶠ t in 𝓝 r, r < t := frequently_gt_nhds r
        exact q.mono fun _ l => ⟨l.ne', by rw [ite_eq_right l.not_gt, m]⟩
      · have q : ∃ᶠ t in 𝓝 r, t < r := frequently_lt_nhds r
        exact q.mono fun _ l => ⟨l.ne, by rw [ite_eq_left l, m, add_zero]⟩
    intro no
    apply freq
    filter_upwards [c.eventually no, c (o.mem_nhds hx), e]
    rintro t n m k ⟨ne, b⟩
    exact n ⟨fun a => ne (k.symm.trans ((zf _ m).mp a)), by rwa [k]⟩

end

end OAI.Geometry.Manifold.PlanarMulticurve

namespace OAI.Geometry.Manifold.PlanarMulticurve

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Set Function Filter
open Skein.FramedFamily PlanarIsotopy ExoticSphere.Pages.PlanarCurves Skein.FramedCurve
open scoped _root_.Topology
open Metric
open scoped _root_.Manifold ContDiff ComplexConjugate
variable {c d U : Set ℂ}

private lemma clip {W : Set ℂ} (w : W ∈ 𝓝ˢ disk) :
    ∃ F : ℂ → ℂ, (∀ x, PlanarIsotopy.LocalDiffeoAt F x) ∧ Injective F ∧
    range F ⊆ W ∧ F =ᶠ[𝓝ˢ disk] id := by
  obtain ⟨u, v, ⟨u1, v1⟩, s⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (near_unitCircle.mp (show ∀ᶠ z in 𝓝ˢ unitCircle, z ∈ W from nhdsSet_mono unitCircle_disk w))
  obtain ⟨r, r1, rv⟩ := exists_between v1
  obtain ⟨j, e, l⟩ := IncreasingEmbedding.limit_top rv
  have z0 := e 0 (zero_le_one.trans r1.le)
  let F (x : ℂ) := polarPoint (polarAngle x) (j ‖x‖)
  have eq : F =ᶠ[𝓝ˢ disk] id := by
    apply eventually_nhdsSet_iff_forall.mpr
    intro x m
    filter_upwards [continuous_norm.continuousAt.eventually
      (eventually_lt_nhds ((show ‖x‖ ≤ 1 from m).trans_lt r1))]
    intro y h
    exact (congrArg (polarPoint (polarAngle y)) (e _ h.le)).trans (polarPoint_polarAngle _)
  have p {x : ℂ} (n : x ≠ 0) : 0 < j ‖x‖ :=
    z0 ▸ j.strict (norm_pos_iff.mpr n)
  have norm (x) : ‖F x‖ = j ‖x‖ :=
    polarPoint_norm _ (z0 ▸ j.strict.monotone (norm_nonneg _))
  refine ⟨F, ?_, ?_, ?_, eq⟩
  · intro x
    by_cases n : x = 0
    · exact (localDiffeoAt_id (A := ComplexPlane)).congr (eq.symm.filter_mono
        (nhds_le_nhdsSet (show x ∈ disk by rw [n,disk_eq]; simp)))
    have b : Skein.FramedFamily.LocalDiffeoAt ComplexPlane InfiniteAnnulus polar.symm x :=
      localDiffeoAt_partialDiffeo _ n
    have y :
        Skein.FramedFamily.LocalDiffeoAt InfiniteAnnulus InfiniteAnnulus (Prod.map id j)
          (polarAngle x,‖x‖) :=
      localDiffeoAt_id.prod (j.oriented.regular _)
    exact (localDiffeoAt_polarPoint (polarAngle x) (p n)).comp (y.comp b)
  · intro x y h
    have ne := j.strict.injective ((norm x).symm.trans (h.symm ▸ norm y))
    change ‖x‖ = ‖y‖ at ne
    by_cases n : x = 0
    · rw [n]; symm; apply norm_eq_zero.mp; rw [←ne, n, norm_zero]
    have m : polarAngle x = polarAngle y := by
      unfold F at h
      rw [← ne] at h
      simpa only [polarAngle_polarPoint _ (p n)] using congrArg polarAngle h
    exact (polarPoint_polarAngle x).symm.trans (by rw [m, ne, polarPoint_polarAngle])
  · rintro _ ⟨x, rfl⟩
    by_cases h : j ‖x‖ ≤ 1
    · exact subset_of_mem_nhdsSet w (show ‖F x‖ ≤ 1 from (norm x).le.trans h)
    exact s ⟨u1.trans (lt_of_not_ge h), l _⟩ (polarAngle x)

/-- Embed the plane in any disk neighborhood, fixed near the disk. -/
lemma peel (h : SmoothJordanCurve c) (u : U ∈ 𝓝ˢ (closedRegion c)) :
    ∃ F : ℂ → ℂ, Orientation.PreservesOrientation Orientation.complexOrientation
      Orientation.complexOrientation F ∧ Injective F ∧
    range F ⊆ U ∧ F =ᶠ[𝓝ˢ (closedRegion c)] id := by
  obtain ⟨a, b⟩ := h.straightensCurve
  have eq : closedRegion c = a ⁻¹' disk := by rw [b.closedRegion_eq,disk_eq]
  have m : MapsTo a.symm disk (closedRegion c) := by
    rw [eq]; intro x hx; rwa [mem_preimage, a.apply_symm_apply]
  obtain ⟨f, l, i, s, e⟩ := clip (show a.symm ⁻¹' U ∈ 𝓝ˢ disk from
    a.symm.continuous.tendsto_nhdsSet m u)
  let F := a.symm ∘ f ∘ a
  have fix : F =ᶠ[𝓝ˢ (closedRegion c)] id := by
    filter_upwards [(a.continuous.tendsto_nhdsSet
      (show MapsTo a (closedRegion c) disk from mapsTo_iff_subset_preimage.mpr eq.le)).eventually e]
    intro x k
    change a.symm (f (a x)) = x
    rw [k, id_eq, a.symm_apply_apply]
  refine ⟨F, ?_, a.symm.injective.comp (i.comp a.injective),
    range_subset_iff.mpr (fun _ => s (mem_range_self _)), fix⟩
  obtain ⟨x, t⟩ := h.connected_closedRegion.nonempty
  have p :=
    ((Orientation.PreservesOrientation.identity Orientation.complexOrientation).pointwise x).germ
    (fix.symm.filter_mono (nhds_le_nhdsSet t))
  have localF (z) : PlanarIsotopy.LocalDiffeoAt F z :=
    (localDiffeoAt_diffeo (A := ComplexPlane) (B := ComplexPlane) a.symm _).comp
      (LocalDiffeoAt.comp (B := ComplexPlane) (C := ComplexPlane) (l _) (localDiffeoAt_diffeo (A := ComplexPlane) (B := ComplexPlane) a z))
  exact Orientation.positive_of fun y =>
    p.extend (isPreconnected_univ (α := ℂ)) (fun z _ => localF z) trivial trivial

open Complex in
private lemma decompose (L : ℂ →L[ℝ] ℂ) :
    ∃ (P Q : ℂ →L[ℝ] ℂ) (r : ℝ), L = P+Q ∧
    (∀ z, ‖P z‖ = r*‖z‖) ∧ ∀ z, ‖Q z‖ ≤ r*‖z‖ := by
  let a := (L 1 - I*L I) / 2
  let b := (L 1 + I*L I) / 2
  let p := a • (ContinuousLinearMap.id ℝ ℂ)
  let q := b • conjCLE.toContinuousLinearMap
  have e : L = p + q := by
    ext1 z
    let s := z.re; let t := z.im
    have h : z = s • (1:ℂ) + t • I := by simp [s,t,real_smul]
    rw [h, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
    congr 1
    · congr 1; change L 1 = a*1 + b*conj 1
      rw [map_one (starRingEnd ℂ)]; dsimp [a, b]; ring
    · congr 1; change L I = a*I + b*conj I
      rw [conj_I]; dsimp [a, b]
      linear_combination (L I) * I_sq
  have np (z) : ‖p z‖ = ‖a‖ * ‖z‖ := norm_mul ..
  have nq (z) : ‖q z‖ = ‖b‖ * ‖z‖ := by
    change ‖b * conj z‖ = _
    rw [norm_mul, norm_conj]
  rcases le_total ‖b‖ ‖a‖ with k|k
  · exact ⟨_, _, _, e, np, fun z => (nq z).le.trans
      (mul_le_mul_of_nonneg_right k (norm_nonneg _))⟩
  · exact ⟨_, _, _, e.trans (add_comm ..), nq, fun z => (np z).le.trans
      (mul_le_mul_of_nonneg_right k (norm_nonneg _))⟩

/-- Linear interpolation to an isometry through invertibles. -/
lemma round_linear (L : ℂ →L[ℝ] ℂ) (i : Injective L) :
    ∃ S : ℂ →L[ℝ] ℂ, (∀ z, ‖S z‖ = ‖z‖) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, Injective ((1-t) • L + t • S) := by
  obtain ⟨P, Q, r, rfl, p, q⟩ := decompose L
  have hr : 0 < r := by
    have n := norm_add_le (P 1) (Q 1)
    have m : 0 < ‖P 1 + Q 1‖ := norm_pos_iff.mpr fun h =>
      one_ne_zero (i (h.trans (map_zero (P+Q)).symm))
    specialize q 1
    rw [p, norm_one, mul_one] at n
    rw [norm_one, mul_one] at q
    linarith
  refine ⟨r⁻¹ • P, fun z => ?_, ?_⟩
  · rw [smul_apply, norm_smul, p, Real.norm_of_nonneg
      (inv_nonneg.mpr hr.le), inv_mul_cancel_left₀ hr.ne']
  rintro t ⟨u, v⟩
  rcases u.eq_or_lt with e|pos
  · subst t; rw [zero_smul ℝ (r⁻¹ • P), add_zero, sub_zero, one_smul]; exact i
  apply (injective_iff_map_eq_zero _).mpr
  intro z eq
  change (1-t) • (P z + Q z) + t • r⁻¹ • P z = 0 at eq
  rw [smul_add, add_right_comm, smul_smul, ← add_smul, add_eq_zero_iff_eq_neg] at eq
  have vt := sub_nonneg.mpr v
  have lt : 1-t < 1-t+t*r⁻¹ := lt_add_of_pos_right _ (by positivity)
  have e := congrArg norm eq
  rw [norm_smul, p, norm_neg, norm_smul, Real.norm_of_nonneg vt,
    Real.norm_of_nonneg (vt.trans lt.le)] at e
  by_contra nz
  have k : 0 < r * ‖z‖ := mul_pos hr (norm_pos_iff.mpr nz)
  exact (mul_lt_mul_of_pos_right lt k).not_ge
    (e.le.trans (mul_le_mul_of_nonneg_left (q _) vt))

private local instance : SecondCountableTopology ComplexPlane.X :=
  inferInstanceAs (SecondCountableTopology ℂ)

private lemma slide_point (F : ℝ → ℂ → ℂ)
    (o : IsOpen U) (s : ContDiff ℝ ∞ (uncurry F))
    (u : ∀ t ∈ Icc (0 : ℝ) 1, F t 0 ∈ U)
    (d : ∀ t ∈ Icc (0 : ℝ) 1, Injective (fderiv ℝ (F t) 0)) :
    IsotopicNear ComplexPlane U (𝓝 (0 : ℂ)) (F 0) (F 1) := by
  rw [← nhdsSet_singleton]
  have hsmooth (z) : SmoothAt (R.prod ComplexPlane) ComplexPlane (uncurry F) z :=
    smoothAt_of_global (s.contMDiff.comp
      (contMDiff_fst.prodMk_space contMDiff_snd)) z
  refine isotopicNear_path (A := ComplexPlane) (B := ComplexPlane) F isCompact_singleton o
    isPreconnected_Icc
    (fun t h => mapsTo_singleton.mpr (u t h))
    (fun _ _ _ _ => hsmooth _) ?_ (fun _ _ => injOn_singleton _ _)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  rintro t h _ rfl
  have ct : ContDiff ℝ ∞ (F t) := s.comp
    (contDiff_const.prodMk contDiff_id)
  apply (smoothAt_of_global (A := ComplexPlane) (B := ComplexPlane) ct.contMDiff
      _).localDiffeoAt_inj _ rfl
  rw [show derivAt ComplexPlane ComplexPlane (F t) 0 = fderiv ℝ (F t) 0 from mfderiv_eq_fderiv]
  exact d t h

private lemma slide_shift (S : ℂ →L[ℝ] ℂ) (i : Injective S)
    (o : IsOpen U) (c : IsPreconnected U)
    {x y : ℂ} (hx : x ∈ U) (hy : y ∈ U) :
    IsotopicNear ComplexPlane U (𝓝 (0 : ℂ)) (fun z => x + S z) (fun z => y + S z) := by
  let v (w : ℂ) := IsotopicNear ComplexPlane U (𝓝 (0 : ℂ)) (fun z => x + S z) (fun z => w + S z)
  suffices loc : ∀ a ∈ U, ∀ᶠ b in 𝓝[U] a, v b = v a from
    cast (germ_const c loc hx hy) IsotopicNear.refl
  intro a ha
  obtain ⟨r, p, l⟩ := Metric.isOpen_iff.mp o a ha
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a p)] with b hb
  let F (t : ℝ) (z : ℂ) := (1-t) • a + t • b + S z
  have g : IsotopicNear ComplexPlane U (𝓝 (0 : ℂ)) (F 0) (F 1) := by
    apply slide_point F o
    · unfold Function.uncurry F; fun_prop
    · intro t ht
      unfold F; rw [map_zero S, add_zero]
      exact l (convex_ball a r (mem_ball_self p) hb
        (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel ..))
    · intro t _
      rw [show fderiv ℝ (F t) 0 = S from
        (S.hasFDerivAt.const_add _).fderiv]
      exact i
  rw [show F 0 = fun z => a + S z by simp [F],
      show F 1 = fun z => b + S z by simp [F]] at g
  exact propext ⟨fun h => IsotopicNear.trans h g.symm, fun h => IsotopicNear.trans h g⟩

lemma slide_round (a : Topology.Schoenflies.PlaneDiffeomorph) (o : IsOpen U) (c : IsPreconnected U)
    (y : a 0 ∈ U) {x : ℂ} (hx : x ∈ U) :
    ∃ S : ℂ →L[ℝ] ℂ, (∀ z, ‖S z‖ = ‖z‖) ∧
      IsotopicNear ComplexPlane U (𝓝 (0 : ℂ)) a (fun z => x + S z) := by
  have s : ContDiff ℝ ∞ a := a.contMDiff.contDiff
  have i : Injective (fderiv ℝ a 0) := by
    rw [← show derivAt ComplexPlane ComplexPlane a (0 : ℂ) = fderiv ℝ a 0 from mfderiv_eq_fderiv]
    exact (localDiffeoAt_diffeo (A := ComplexPlane) (B := ComplexPlane) a _).bij.1
  obtain ⟨S, n, k⟩ := round_linear _ i
  have inj : Injective S :=
    (injective_iff_map_eq_zero _).mpr fun z h =>
      norm_eq_zero.mp (by rw [← n, h, norm_zero])
  refine ⟨S, n, IsotopicNear.trans ?_ (slide_shift S inj o c y hx)⟩
  let F (t : ℝ) (z : ℂ) := (1-t) • a z + t • (a 0 + S z)
  rw [← show F 1 = fun z => a 0 + S z by simp [F],
      ← show F 0 = ⇑a by simp [F]]
  apply slide_point F o
  · unfold Function.uncurry F
    fun_prop
  · intro t _
    unfold F; rw [map_zero S, add_zero, ← add_smul, sub_add_cancel, one_smul]
    exact y
  · intro t h
    have d : HasFDerivAt (F t) ((1-t) • fderiv ℝ a 0 + t • S) 0 :=
      (((s.differentiable (by simp)) 0).hasFDerivAt.const_smul (1-t)).add
        ((S.hasFDerivAt.const_add (a 0)).const_smul t)
    rw [d.fderiv]
    exact k t h

private def dilate (t : ℝ) (n : t ≠ 0) : Topology.Schoenflies.PlaneDiffeomorph where
  toFun := (t • ·)
  invFun := (t⁻¹ • ·)
  left_inv := inv_smul_smul₀ n
  right_inv := smul_inv_smul₀ n
  contMDiff_toFun := (show ContDiff ℝ ∞ (fun z : ℂ => t • z) by fun_prop).contMDiff
  contMDiff_invFun := (show ContDiff ℝ ∞ (fun z : ℂ => t⁻¹ • z) by fun_prop).contMDiff

lemma isotopicWithin_round {r s : ℝ} (p : 0 < r) (h : r ≤ s)
    (o : IsOpen U) (u : closedBall 0 s \ ball 0 r ⊆ U) :
    IsotopicWithin ComplexPlane U (sphere 0 r : Set ℂ) (sphere 0 s : Set ℂ) := by
  let F (t : ℝ) (z : ℂ) := t • z
  have img (t : ℝ) (d : 0 < t) : F t '' unitCircle = sphere (0 : ℂ) t := by
    have m (z : ℂ) : F t z ∈ sphere (0 : ℂ) t ↔ z ∈ unitCircle := by
      unfold F; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg d.le]
      exact ⟨fun h => mul_left_cancel₀ d.ne' (h.trans (mul_one t).symm),
        fun h => by rw [show ‖z‖ = 1 from h,mul_one]⟩
    refine Subset.antisymm (image_subset_iff.mpr fun z => (m z).mpr) ?_
    intro z hz
    obtain ⟨w, rfl⟩ : ∃ w, F t w = z := (PlanarMulticurve.dilate t d.ne').surjective z
    exact ⟨w, (m w).mp hz, rfl⟩
  rw [← img r p, ← img s (p.trans_le h)]
  apply IsotopicNear.isotopic_image
  refine isotopicNear_path (A := ComplexPlane) (B := ComplexPlane) F
    unitCircle_smoothJordanCurve.compact o isPreconnected_Icc
    ?_ ?_ ?_ ?_ (left_mem_Icc.mpr h) (right_mem_Icc.mpr h)
  · intro t ht x hx
    have e := mem_sphere.mp (img t (p.trans_le ht.1) ▸ mem_image_of_mem (F t) hx)
    exact u ⟨e.le.trans ht.2, fun k => not_lt_of_ge (ht.1.trans e.ge) k⟩
  · exact fun _ _ _ _ => smoothAt_fst.smul smoothAt_snd
  · exact fun t ht x _ => localDiffeoAt_diffeo (A := ComplexPlane) (B := ComplexPlane)
      (PlanarMulticurve.dilate t (p.trans_le ht.1).ne') x
  · exact fun t ht => (PlanarMulticurve.dilate t (p.trans_le ht.1).ne').injective.injOn

lemma isotopicWithin_chart (a : Topology.Schoenflies.PlaneDiffeomorph)
    (D : IsotopicWithin ComplexPlane (a ⁻¹' U) c d) :
    IsotopicWithin ComplexPlane U (a '' c) (a '' d) :=
  (D.go (B := ComplexPlane) (i := a) isOpen_univ (subset_univ _)
    (fun x _ => localDiffeoAt_diffeo (A := ComplexPlane) (B := ComplexPlane) a x)
    a.injective.injOn (subset_univ _)).mono (image_preimage_subset ..)

lemma isotopicWithin_little (a : Topology.Schoenflies.PlaneDiffeomorph) (o : IsOpen U)
    (k : IsPreconnected U)
    (y : a 0 ∈ U) {x : ℂ} (hx : x ∈ U) :
    ∀ᶠ r in 𝓝 (0 : ℝ), IsotopicWithin ComplexPlane U
      (a '' sphere 0 r : Set ℂ) (sphere x r : Set ℂ) := by
  obtain ⟨S, n, p, w, e⟩ := slide_round a o k y hx
  have inj : Injective S :=
    (injective_iff_map_eq_zero _).mpr fun z h =>
      norm_eq_zero.mp (by rw [← n, h, norm_zero])
  have onto : Surjective S :=
    (LinearMap.injective_iff_surjective (f := S.toLinearMap)).mp inj
  obtain ⟨d, pos, l⟩ := Metric.mem_nhds_iff.mp e
  filter_upwards [eventually_lt_nhds pos] with r hr
  have m (z) : x + S z ∈ sphere x r ↔ z ∈ sphere 0 r := by
    rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, n, mem_sphere_zero_iff_norm]
  have img : (fun z => x + S z) '' sphere 0 r = sphere x r := by
    refine Subset.antisymm (image_subset_iff.mpr fun z => (m z).mpr) ?_
    intro z hz
    obtain ⟨v, h⟩ := onto (z-x)
    have b : x + S v = z := by rw [h,add_sub_cancel]
    exact ⟨v, (m v).mp (b.symm ▸ hz), b⟩
  rw [← img]
  exact IsotopicNear.isotopic_image ⟨p, w, mem_of_superset
    (isOpen_ball.mem_nhdsSet.mpr (show sphere 0 r ⊆ ball (0 : ℂ) d from
      fun _ hz => (mem_sphere.mp hz).trans_lt hr)) l⟩

lemma undo_image (a : Topology.Schoenflies.PlaneDiffeomorph) {s t : Set ℂ} (e : a '' s = t) :
    a.symm '' t = s := by
  rw [←e, image_image]
  simp

/-- In an open connected window containing a closed disk, its boundary can drift to a tiny
circle anywhere in the window. -/
lemma disk_round (h : SmoothJordanCurve c)
    (o : IsOpen U) (k : IsPreconnected U) (u : closedRegion c ⊆ U)
    {x : ℂ} (hx : x ∈ U) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), IsotopicWithin ComplexPlane U c (sphere x r : Set ℂ) := by
  obtain ⟨a, b⟩ := h.straightensCurve
  rw [b.closedRegion_eq] at u
  have u' : closedBall 0 1 ⊆ a.symm ⁻¹' U :=
    fun _ m => u (by rwa [mem_preimage, a.apply_symm_apply])
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
    (isotopicWithin_little a.symm o k (u' (mem_closedBall_self zero_le_one)) hx).filter_mono
      nhdsWithin_le_nhds] with r hr D
  have d :=
    isotopicWithin_chart a.symm (isotopicWithin_round hr.1 hr.2.le (o.preimage a.symm.continuous)
    (sdiff_subset.trans u'))
  rw [undo_image a b] at d
  exact d.symm.trans D

lemma normalization_pair (hc : SmoothJordanCurve c) (hd : SmoothJordanCurve d)
    (l : c ⊆ innerRegion d) :
    ∃ a : Topology.Schoenflies.PlaneDiffeomorph, StraightensCurve a d ∧ ∃ r ∈ Ioo (0 : ℝ) 1,
      a '' c = sphere 0 r := by
  obtain ⟨a, b⟩ := hd.straightensCurve
  have s : closedRegion (a '' c) ⊆ ball 0 1 := by
    rw [← diffeo_closedRegion, image_subset_iff]
    exact b.innerRegion_eq ▸ hc.closedRegion_le_innerRegion hd l
  obtain ⟨r, ⟨p, w, e⟩, t⟩ := ((disk_round (hc.diffeo a) isOpen_ball
    (convex_ball ..).isPreconnected s (mem_ball_self zero_lt_one)).and
    (show ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 1 from Ioo_mem_nhdsGT zero_lt_one)).exists
  let f : ℂ → ℂ := p.f 1
  refine ⟨a.trans (p.f 1), ?_, r, t, ?_⟩
  · change (f ∘ a) '' d = sphere 0 1
    rw [image_comp, show a '' d = sphere 0 1 from b]
    have fix : EqOn f id (sphere 0 1) :=
      (w.fixed _).mono (fun _ hz => (mem_sphere.mp hz).ge.not_gt)
    rw [fix.image_eq, image_id]
  · exact (image_comp f a c).trans e

lemma parallel_isotopicWithin (hc : SmoothJordanCurve c) (hd : SmoothJordanCurve d)
    (l : c ⊆ innerRegion d)
    (o : IsOpen U) (s : closedRegion d \ innerRegion c ⊆ U) :
    IsotopicWithin ComplexPlane U c d := by
  obtain ⟨a, b, r, t, e⟩ := normalization_pair hc hd l
  rw [← undo_image a e, ← undo_image a b]
  apply isotopicWithin_chart
  apply isotopicWithin_round t.1 t.2.le (o.preimage a.symm.continuous)
  rw [← image_subset_iff, image_sdiff (show Injective a.symm from a.symm.injective),
    ← sphere_closedRegion 0 zero_lt_one, ← sphere_innerRegion 0 t.1,
    diffeo_closedRegion, diffeo_innerRegion, undo_image a e, undo_image a b]
  exact s

end

end OAI.Geometry.Manifold.PlanarMulticurve
