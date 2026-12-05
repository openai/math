module

public import OAI.DifferentialTopology.Handles.RectangleBoundary
public import OAI.DifferentialTopology.LinearGroupComponents

namespace OAI

@[expose] public section

/-! Meridians near a puncture. -/

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {z : coordinatePlane} {U V : Set coordinatePlane}
variable {W : Set coordinatePlane} {G : Type} [Group G] {H : (timeParameter → coordinatePlane) → G}

def localSquareLoop (z : coordinatePlane) (r : ℝ) := rescaleSquare z r ∘ unitSquareLoop

lemma localSquareLoop_closed (r : ℝ) :
    localSquareLoop z r 1 = localSquareLoop z r 0 := by simp[localSquareLoop, unitSquareLoop]
lemma eventually_punctured_iff {X : Type*} [TopologicalSpace X] {x : X} {P : X → Prop} :
   (∀ᶠ y in 𝓝[≠] x,P y) ↔ (∀ᶠy in 𝓝 x,y≠x→P y):=
 eventually_nhdsWithin_iff

lemma localSquareLoop_small (u : U ∈ 𝓝[≠] z) :
   ∀ᶠr:ℝ in 𝓝[>] 0,ContinuousInto (localSquareLoop z r) U:=by
 obtain ⟨δ, m, k⟩ := nhds_basis_closedBall.mem_iff.mp (eventually_punctured_iff.mp u)
 filter_upwards[self_mem_nhdsWithin, (eventually_le_nhds m).filter_mono nhdsWithin_le_nhds] with r (s : 0<r) t
 rw [localSquareLoop, rectangleLoop_rescaleSquare z s]
 suffices h : PuncturedRectangle U {z} (centeredInterval z.1 r s) (centeredInterval z.2 r s) from h.admissibleBoundary.compactOpenNhds
 constructor
 · simp[openRectangle, round_interior, s]
 · rw[rectangle_round]
   intro x i
   exact k (closedBall_subset_closedBall t i.1) (by simpa using i.2)

lemma Quiver.conjugate_of_homotopy {X Y : Type}[TopologicalSpace X][TopologicalSpace Y]
    {V : Set X} {A R : Set Y}
 {f g : Y → X} {J : (timeParameter → X) → G}
 {p : timeParameter → Y}
 (k : IsPathTransport V J) (q : HomotopicOn f g A V R) (b : ContinuousInto p A) (l : p 1 = p 0) :
 ∃ d ∈ transportValues V J (f (p 0)) (g (p 0)), J (f ∘ p) = d ◩ J (g ∘ p) := by
 obtain ⟨a, t⟩ := q
 have := b.continuous
 let m : timeParameter×timeParameter → X := fun z => a (z.2.val, p z.1)
 have w : ContinuousInto m V :=
      ContinuousInto.comp (g := a) (show ContinuousInto (fun z : timeParameter×timeParameter => (z.2.val, p z.1))
           (timeInterval ×ˢ A) from ⟨by fun_prop, fun z => ⟨z.2.prop, b.mapsInto _⟩⟩) t.continuousOn t.mapsTo
 have n := k.conjugate_of_homotopy w (by simp [m, l])
 have c1 (r) : m (r, 0) = f (p r) := t.initial (b.mapsInto r)
 have c2 (r) : m (r, 1) = g (p r) := t.final (b.mapsInto r)
 simpa only [c1, c2, comp_def] using n

variable {f : coordinatePlane → coordinatePlane}
def lineAt (M:coordinatePlane→L[ℝ] coordinatePlane)(z:coordinatePlane):= fun y=>M (y-z)
lemma linearize
 (k : U ∈ 𝓝[≠] (0 : coordinatePlane)) (a : LocalDiffeoAt f z) (e : f z = 0) :
 ∃ V ∈ 𝓝[≠] z, HomotopicOn f (lineAt (differential f z) z) V U := by
 let m:coordinatePlane→L[ℝ]coordinatePlane:=differential f z
 let g : ℝ×coordinatePlane → coordinatePlane := fun q => (1-q.1) • f q.2 + q.1 • m (q.2-z)
 have ef (s) : g (s, z) = 0 := by simp[g, e]
 have d (s) : LocalDiffeoAt (track g) (s, z) := by
    have fs := a.smoothAt
    have : SmoothAt g (s, z) := by unfold g; fun_prop
    refine LocalDiffeoAt.track (LocalDiffeoAt.of_iso (this.right) ?_) this
    convert! a.iso using 1
    apply ContinuousLinearMap.ext
    intro v
    unfold g
    simp [differentialProc]
    rw [sub_smul, one_smul]; exact sub_add_cancel _ _
 have K := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).eventually_uniform_on_compact (y := z)
    (q := fun u t => ContinuousAt g (t, u) ∧ (u ≠ z → g (t, u) ∈ U))
 have w:∀ t:ℝ,∀ᶠv:coordinatePlane×ℝ in 𝓝 (z,t), ContinuousAt g (v.2,v.1) ∧ (v.1≠z→g (v.2,v.1)∈U):=by
   intro t
   have l : Tendsto Prod.swap (𝓝 (z, t)) (𝓝 (t, z)) := continuous_swap.continuousAt
   obtain ⟨P, o, j⟩ := (d t).toImmersionAt.inj
   have h : SmoothAt g (t, z) := by have := a.smoothAt; unfold g; fun_prop
   filter_upwards[l.eventually h.eventually, l.eventually o,
       (show Tendsto (fun v : coordinatePlane×ℝ => (v.2, z)) (𝓝 (z, t)) (𝓝 (t, z)) from continuousAt_snd.prodMk_nhds tendsto_const_nhds).eventually o,
       (h.continuousAt.tendsto.comp l).eventually (ef t ▸ eventually_punctured_iff.mp k)] with v l i r m
   refine ⟨l.continuousAt, fun u => m (fun b => u (congr_arg Prod.snd (j i r (Prod.ext rfl ?_))))⟩
   exact b.trans ((ef _).trans (ef _).symm)
 specialize K (fun t _ => w t)
 refine ⟨{u| u ≠ z ∧ ∀ t ∈ timeInterval, ContinuousAt g (t, u) ∧ (u ≠ z → g (t, u) ∈ U)},
      eventually_punctured_iff.mpr (K.mono fun _ b e' => ⟨e', b⟩), g,?_⟩
 exact ⟨fun p h => (h.2.2 _ h.1).1.continuousWithinAt,
      fun _ h => (h.2.2 _ h.1).2 h.2.1,
      fun _ _ => by simp[g],
      fun _ _ => by simp[g, m, lineAt],
      fun _ _ _ _ i => i.elim⟩

variable {M:coordinatePlane→L[ℝ]coordinatePlane}

lemma homotopicOn_linearization
 (k : U ∈ 𝓝[≠] (0 : coordinatePlane)) (a : LocalDiffeoAt f z) (e : f z = 0)
 (b : M.IsInvertible) (m : detSign M = detSign (differential f z)) :
 ∃ V ∈ 𝓝[≠] z, HomotopicOn f (lineAt M z) V U := by
 obtain ⟨V, l, w⟩ := linearize k a e
 obtain ⟨p, c, i, j, r⟩ := exists_path_invertible a.iso b m
 let g : ℝ×coordinatePlane → coordinatePlane := fun s => p s.1 (s.2-z)
 have B : Continuous g := by unfold g; fun_prop
 have K := isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.eventually_uniform_on_compact (y := z)
    (q := fun u t => u ≠ z → g (t, u) ∈ U)
    (fun t _=>show ∀ᶠv in 𝓝 (z,t),v.1≠z→g (v.2,v.1)∈U from
       ((show Tendsto (g ∘ Prod.swap) (𝓝 (z, t)) (𝓝 0) from by
         have := (B.comp continuous_swap).tendsto (z, t)
         simpa [g] using this).eventually (eventually_punctured_iff.mp k)).mono fun v h hne =>
           h (fun y => sub_ne_zero.mpr hne ((r v.2).injective (by simpa [g] using y))))
 let T := {u | u ≠ z ∧∀ t ∈ timeInterval, g (t, u) ∈ U}
 refine ⟨V ∩ T, inter_mem l (eventually_punctured_iff.mpr (K.mono fun _ h e' => ⟨e', fun t u => h t u e'⟩)),
   (w.weaken inter_subset_left Subset.rfl Subset.rfl).trans
     ⟨g, B.continuousOn, fun _ h => h.2.2.2 _ h.1, fun _ _ => by simp[g, i, lineAt],
        fun _ _ => by simp[g, j, lineAt], fun _ _ _ _ n => n.elim⟩⟩

def exchangePlanes := (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).toContinuousLinearMap
lemma iso_exchangePlanes : exchangePlanes.IsInvertible := ⟨_, rfl⟩

lemma detSign_exchangePlanes : detSign exchangePlanes = -1 := by
 let P := ContinuousLinearMap.fst ℝ ℝ ℝ
 let Q := ContinuousLinearMap.snd ℝ ℝ ℝ
 let N := (P+Q).prod (P-Q)
 let J:ℝ→L[ℝ]ℝ := (-1:ℝ) • (1:ℝ→L[ℝ]ℝ)
 have i : J.det<0 := by
    have := LinearMap.det_smul (-1:ℝ) (1:ℝ→ₗ[ℝ]ℝ)
    show LinearMap.det ((-1:ℝ)•(1:ℝ→ₗ[ℝ]ℝ)) < _
    rw [this]
    simp
 let K:=(1:ℝ→L[ℝ]ℝ).prodMap J
 have u : N.IsInvertible := iso_inj (by
    rintro ⟨x, y⟩ ⟨u, v⟩ h
    simp[N, P, Q] at *
    constructor <;> linarith)
 have v : K.IsInvertible := by
    apply iso_inj
    rintro ⟨x, y⟩ ⟨u, v⟩ h
    simpa[K, J] using h
 have e: exchangePlanes ∘L N=N ∘L K:=by ext <;> simp[exchangePlanes,N,K,P,Q,J]
 exact mul_right_cancel (show detSign exchangePlanes*detSign N = -1*detSign N by
       rw [←detSign_comp iso_exchangePlanes u, e, detSign_comp u v, detSign_prod (iso_one ℝ)
         (iso_det.mpr i.ne), detSign_minus i, detSign_one, one_mul, mul_comm])

lemma rectangleLoop_exchangePlanes (h : IsPathTransport U H) {x : Interval}
    (b : AdmissibleBoundary U x x) :
   H (exchangePlanes ∘ rectangleLoop x x) = (H (rectangleLoop x x))⁻¹ := by
 let P := b.right.precomp unitInterval.continuous_symm
 let Q := b.bottom.precomp unitInterval.continuous_symm
 have i := P.link Q (by simp[horizontalPath, verticalPath])
 have j := b.top.link i (by simp[horizontalPath, verticalPath])
 rw [rectangleLoop_val h b, rectangleLoop, comp_concat, comp_concat, comp_concat]
 change H (verticalPath x x.lowerEndpoint |>+ horizontalPath x x.upperEndpoint |>+
    (verticalPath x x.upperEndpoint ∘ unitInterval.symm) |>+ (horizontalPath x x.lowerEndpoint ∘ unitInterval.symm)) = _
 rw [h.map_concat b.left j (by simp[horizontalPath, verticalPath]),
   h.map_concat b.top i (by simp[horizontalPath, verticalPath]),
   h.map_concat P Q (by simp[horizontalPath, verticalPath]),
   h.map_reverse b.right, h.map_reverse b.bottom]
 simp[boundaryTransport, mul_assoc]

lemma swapAxes_inverts_meridian (h : IsPathTransport U H) (u : U ∈ 𝓝[≠] (0 : coordinatePlane)) :
    ∀ᶠr in 𝓝[>] 0, H (exchangePlanes ∘ localSquareLoop 0 r)=(H (localSquareLoop 0 r))⁻¹:=by
 obtain ⟨δ, m, k⟩ := nhds_basis_closedBall.mem_iff.mp (eventually_punctured_iff.mp u)
 filter_upwards[self_mem_nhdsWithin, (eventually_le_nhds m).filter_mono nhdsWithin_le_nhds] with r (s : 0<r) l
 rw [localSquareLoop, rectangleLoop_rescaleSquare _ s]
 suffices b : PuncturedRectangle U {0} (centeredInterval (0 : coordinatePlane).1 r s) (centeredInterval (0 : coordinatePlane).2 r s) from
    rectangleLoop_exchangePlanes h b.admissibleBoundary
 constructor
 · simp[openRectangle, round_interior, s]
 rw[rectangle_round]
 intro x i
 exact k (closedBall_subset_closedBall l i.1) (by simpa using i.2)

lemma localSquareLoop_conjugate_linearization
 (h : IsPathTransport U H) (k : U ∈ 𝓝[≠] (0 : coordinatePlane)) (a : LocalDiffeoAt f z) (e : f z = 0)
 (b : M.IsInvertible) (m : detSign M = detSign (differential f z)) :
 ∀ᶠr in 𝓝[>]0, ∃g∈transportValues U H (f (localSquareLoop z r 0)) (M (localSquareLoop 0 r 0)),H (f∘localSquareLoop z r)=
   g ◩ H (M ∘ localSquareLoop 0 r) := by
  obtain ⟨V, v, j⟩ := homotopicOn_linearization k a e b m
  filter_upwards[localSquareLoop_small v] with r i
  simpa[localSquareLoop, lineAt, rescaleSquare, comp_def] using! Quiver.conjugate_of_homotopy h j i (localSquareLoop_closed r)

theorem localSquareLoop_detSign
 (h : IsPathTransport U H) (k : U ∈ 𝓝[≠] (0 : coordinatePlane)) (a : LocalDiffeoAt f z) (e : f z = 0) :
 ∀ᶠr in 𝓝[>]0, ∃g∈transportValues U H (f (localSquareLoop z r 0)) (localSquareLoop 0 r 0),H (f∘localSquareLoop z r)=
   g ◩ ((H (localSquareLoop 0 r)) ^ (detSign (differential f z) : ℤ)) := by
 rcases detSign_split a.iso with ⟨s,-⟩|⟨s,-⟩
 · erw[s];simpa[show ⇑(1:coordinatePlane→L[ℝ]coordinatePlane)=id from rfl] using localSquareLoop_conjugate_linearization h k a e (iso_one coordinatePlane) ((detSign_one coordinatePlane).trans s.symm)
 filter_upwards[swapAxes_inverts_meridian h k, localSquareLoop_conjugate_linearization h k a e iso_exchangePlanes (detSign_exchangePlanes.trans s.symm)] with r u v
 have Z : exchangePlanes (localSquareLoop 0 r 0) = localSquareLoop 0 r 0 := by simp[exchangePlanes, localSquareLoop, unitSquareLoop, rescaleSquare, lowerLeft]
 erw [s]; simpa [Z, u] using v

end DifferentialTopology.Handles

end

end

end OAI
