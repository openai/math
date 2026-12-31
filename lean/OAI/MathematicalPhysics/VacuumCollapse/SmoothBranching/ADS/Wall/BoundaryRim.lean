module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundarySection
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryCausalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyGeoAngle
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManVel
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The rim is a spacelike graph

* `disk_inverse`: topological lemma used in recentering.
* `spacelike_graph_lt`: strict angle bound for spacelike graphs.
* `SpacelikeRim`: a parametrized spacelike cut (immersed sphere).
  The angle map is a local diffeomorphism. By covering space theory,
  it is a global diffeomorphism. Thus we have a spacelike graph.
* `Span.angle`, `Span.cut_graph`, `Span.cut_lt`: application to the rim
  of a spanning slice.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open _root_.Set Function _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix

/-! ## Coverings of the sphere -/
section
open sph

private theorem stereo_overlap :
    IsConnected ((stereo (n := 2) true).source ∩ (stereo false).source) := by
  have rank : 1 < Module.rank ℝ (V 2) := by
    rw [← Module.finrank_eq_rank]
    norm_num [V, Module.finrank_pi]
  have h := (isConnected_compl_singleton_of_one_lt_rank rank 0).image _
    (continuous_stereo_symm true).continuousOn
  let e := stereo (n := 2) true
  suffices e.symm '' {0}ᶜ = e.source ∩ (stereo false).source from this ▸ h
  ext x
  rw [mem_inter_iff, mem_stereo_iff_ne_pole false x]
  change x ∈ _ ↔ x ∈ _ ∧ x ≠ e.symm 0
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨e.map_target (mem_univ _),
      fun he => hv (e.symm.injOn (mem_univ _) (mem_univ _) he)⟩
  · rintro ⟨hx, hne⟩
    refine ⟨e x, ?_, e.left_inv hx⟩
    exact fun he => hne ((e.left_inv hx).symm.trans (congrArg e.symm he))

private theorem bijective_sphere {f : sph 2 → sph 2} (hf : IsLocalHomeomorph f) :
    Bijective f := by
  have cov := isLocalHomeomorph_iff_isCoveringMap.mp hf
  have surj : Surjective f := range_eq_univ.mp
    (IsClopen.eq_univ ⟨(isCompact_range hf.continuous).isClosed, hf.isOpenMap.isOpen_range⟩
      (range_nonempty f))
  obtain ⟨x, hx⟩ := stereo_overlap.1
  obtain ⟨y, hy⟩ := surj x
  let s (b : Bool) : Set (sph 2) := (stereo b).source
  have branch (b : Bool) : ∃ g : sph 2 → sph 2, ContinuousOn g (s b) ∧
      EqOn (f ∘ g) id (s b) ∧ g x = y := by
    have hxb : x ∈ s b := by cases b; exact hx.2; exact hx.1
    let e := stereo (n := 2) b
    obtain ⟨G, hGx, hG⟩ := (cov.existsUnique_continuousMap_lifts
      ⟨e.symm, continuous_stereo_symm b⟩ (e x) y (hy.trans (e.left_inv hxb).symm)).exists
    exact ⟨G ∘ e, G.continuous.comp_continuousOn e.continuousOn,
      fun z hz => (congrFun hG (e z)).trans (e.left_inv hz), hGx⟩
  choose g cont lift base using branch
  have agree : EqOn (g true) (g false) (s true ∩ s false) :=
    cov.eqOn_of_comp_eqOn stereo_overlap.2 ((cont true).mono inter_subset_left)
      ((cont false).mono inter_subset_right)
      (fun _ h => (lift true h.1).trans (lift false h.2).symm) hx
      ((base true).trans (base false).symm)
  let G (z : sph 2) := g (side z) z
  have hs (z : sph 2) : z ∈ s (side z) := (sph 2).mem z
  have he (b : Bool) : EqOn G (g b) (s b) := by
    intro z hz
    unfold G
    have hz' := hs z
    revert hz'
    cases side z <;> cases b
    · exact fun _ => rfl
    · exact fun h => (agree ⟨hz, h⟩).symm
    · exact fun h => agree ⟨h, hz⟩
    · exact fun _ => rfl
  have c : Continuous G := continuous_iff_continuousAt.mpr fun z =>
    ((cont _).congr (he _)).continuousAt ((stereo _).open_source.mem_nhds (hs z))
  have inv : G ∘ f = id :=
    cov.eq_of_comp_eq (c.comp hf.continuous) continuous_id
      (funext fun w => lift _ (hs (f w))) y ((congrArg G hy).trans (base _))
  have left : LeftInverse G f := congrFun inv
  exact ⟨left.injective, surj⟩

end

set_option backward.isDefEq.respectTransparency false in
/-- A local diffeomorphism by the disk that respects the disk is actually a
diffeomorphism on a neighborhood and maps the disk onto itself. -/
lemma disk_inverse {k : ℕ∞ω} {f : V 3 → V 3} (hk : 1 ≤ k)
    (hf : CdNear (flat 3) (flat 3) k f disk)
    (hd : ∀ z ∈ disk, (jac (flat 3) (flat 3) f z).det ≠ 0)
    (he : ∀ z ∈ disk, ∀ᶠ w in 𝓝 z, w ∈ disk ↔ f w ∈ disk) :
    ∃ e : OpenPartialHomeomorph (V 3) (V 3), (e : V 3 → V 3) = f ∧
      disk ⊆ e.source ∧ f '' disk = disk ∧ CdOn (flat 3) (flat 3) k e.symm e.target := by
  have hm : MapsTo f disk disk := fun z hz => (he z hz).self_of_nhds.mp hz
  have ho (z : V 3) (hz : z ∈ disk) : map f (𝓝[disk] z) = 𝓝[disk] (f z) := by
    have he : 𝓝[disk] z = 𝓝[f ⁻¹' disk] z :=
      nhdsWithin_eq_iff_eventuallyEqSet.mpr ((he z hz).mono fun _ h => propext h)
    rw [he, nhdsWithin, nhdsWithin, map_inf_principal_preimage,
      (hf.cdAt hz).map_nhds_eq hk (hd _ hz)]
  let g := hm.restrict _ _ _
  have nhds (x : disk) : map g (𝓝 x) = 𝓝 (g x) := by
    have h := ho x x.2
    rw [nhdsWithin_eq_map_subtype_coe x.2, nhdsWithin_eq_map_subtype_coe (hm x.2),
      map_map] at h
    apply map_injective Subtype.val_injective
    rw [map_map]
    exact h
  have c : Continuous g := continuous_iff_continuousAt.mpr fun x => (nhds x).le
  have op : IsOpenMap g := isOpenMap_iff_nhds_le.mpr fun x => (nhds x).ge
  have lh : IsLocalHomeomorph g := by
    apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
    intro x
    obtain ⟨e, hx, he, -⟩ := (hf.cdAt x.2).local_inverse' hk (hd _ x.2)
    have ho := e.open_source.preimage (continuous_subtype_val (p := disk))
    refine ⟨_, ho.mem_nhds hx,
      Topology.isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
        ⟨c.comp continuous_subtype_val, ?_, op.comp ho.isOpenMap_subtype_val⟩⟩
    intro y z hy
    have heq : f y.1.1 = f z.1.1 := congrArg Subtype.val hy
    exact Subtype.ext (Subtype.ext (e.injOn y.2 z.2 (by rwa [← he])))
  have := isCompact_iff_compactSpace.mp isCompact_disk
  let x : disk := ⟨0, by simp [disk]⟩
  have := convex_disk.locallyPathConnectedSpace _
  have := convex_disk.contractibleSpace ⟨_, x.2⟩
  have cov := isLocalHomeomorph_iff_isCoveringMap.mp lh
  obtain ⟨G, hx, hG⟩ := (cov.existsUnique_continuousMap_lifts
    (ContinuousMap.id disk) (g x) x rfl).exists
  have inv : G ∘ g = id :=
    cov.eq_of_comp_eq (G.continuous.comp c) continuous_id
      (funext fun w => congrFun hG (g w)) x hx
  have left : LeftInverse G g := congrFun inv
  have hi : InjOn f disk := by
    intro a ha b hb hab
    have ee : (⟨a, ha⟩ : disk) = ⟨b, hb⟩ := left.injective (Subtype.ext hab)
    exact congrArg Subtype.val ee
  have image : f '' disk = disk := Subset.antisymm hm.image_subset
    fun z hz => ⟨_, (G ⟨z, hz⟩).2, congrArg Subtype.val (congrFun hG ⟨z, hz⟩)⟩
  obtain ⟨e, he, hs, -, hd⟩ := hf.exists_oph hk hd hi (by rw [image]; exact ho)
  exact ⟨e, he, hs, image, hd⟩

/-! ## Spacelike graphs -/

/-- Spacelike immersion at a point implies a strict angle rate. -/
lemma spacelike_rate {n : ℕ} {L : Mfd n} {f : L → cyl} {x : L} (hf : CdAt L cyl 1 f x)
    (hp : (L.pullback cyl f cylMetric x).PosDef) {v : V n} (hv : v ≠ 0) :
    let w := jac L (sph 2) (Prod.snd ∘ f) x *ᵥ v
    ((jac L line (Prod.fst ∘ f) x *ᵥ v) 0)^2 < bil (sph.round (f x).2) w w := by
  have hs : Cd cyl (sph 2) 1 Prod.snd := cd_snd (sph.reg 2 _)
  have ht : Cd cyl line 1 Prod.fst := cd_fst reg_line
  have e (u : V 3) : ((vprod 1 2).symm u).2 = sp u := by
    funext i
    rw [vprod_symm_snd]
    fin_cases i <;> rfl
  have h := (posDef_iff_bil.mp hp).2 hv
  change 0 < bil (pull (cylMetric (f x)) _) _ _ at h
  rw [bil_pull, bil_cylMetric, add_comm, ← sub_eq_add_neg, sub_pos] at h
  dsimp only
  rw [jac_comp _ hs.cdAt hf, jac_comp _ ht.cdAt hf, jac_fst, jac_snd,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, sndMat_mulVec, fstMat_mulVec,
    vprod_symm_fst, e, sq]
  exact h

lemma spacelike_graph_lt {t : sph 2 → ℝ} (ht : Cd (sph 2) line 1 t)
    (hp : ∀ x, ((sph 2).pullback cyl (fun p => (t p, p)) cylMetric x).PosDef)
    {p q : sph 2} (hne : p ≠ q) :
    |t q - t p| < sph.angle p q := by
  obtain ⟨v, hv, hq⟩ := sph.exists_great p q
  let γ := sph.great p v
  have c : Cd line (sph 2) 1 γ := hv.cd.of_le (by simp)
  have d := (cd_iff_contDiff line line).mp (ht.comp c)
  have ha : 0 < sph.angle p q :=
    (sph.angle_nonneg p q).lt_of_ne (Ne.symm (mt sph.angle_eq_zero.mp hne))
  obtain ⟨x, -, hx⟩ := exists_deriv_eq_slope (t ∘ γ) ha d.continuous.continuousOn
    (d.differentiable one_ne_zero).differentiableOn
  let w := vel (sph 2) γ x
  have hw : bil (sph.round (γ x)) w w = 1 := hv.unit_speed x
  have ne : w ≠ 0 := by
    rintro he
    rw [he, bil_zero_left] at hw
    exact zero_ne_one hw
  have hh := spacelike_rate ((ht _).prodMk (sph.reg 2 1 _)) (hp (γ x)) ne
  change ((jac (sph 2) line t (γ x) *ᵥ w) 0)^2 < bil (sph.round (γ x))
    (jac (sph 2) (sph 2) id (γ x) *ᵥ w) (jac (sph 2) (sph 2) id (γ x) *ᵥ w) at hh
  rw [jac_id, Matrix.one_mulVec, hw, ← vel_comp x (ht _) (c x), vel_eq_deriv] at hh
  have he : |deriv (t ∘ γ) x| < 1 := by
    simpa only [abs_one] using
      (sq_lt_sq (a := deriv (t ∘ γ) x) (b := 1)).mp (by rw [one_pow]; exact hh)
  change γ _ = q at hq
  have h0 : γ 0 = p := hv.zero
  rwa [hx, sub_zero, abs_div, abs_of_pos ha, div_lt_one ha, comp_apply, comp_apply,
    hq, h0] at he

variable {k : ℕ∞ω}

/-- A parametrized spacelike cut. -/
structure SpacelikeRim (k : ℕ∞ω) (r : sph 2 → cyl) : Prop where
  one_le : 1 ≤ k
  cd : Cd (sph 2) cyl k r
  spacelike : ∀ x, ((sph 2).pullback cyl r cylMetric x).PosDef

namespace SpacelikeRim

variable {r : sph 2 → cyl} (h : SpacelikeRim k r)
include h

lemma cd_angle : Cd (sph 2) (sph 2) k (Prod.snd ∘ r) :=
  (cd_snd (sph.reg _ _)).comp h.cd

lemma det_angle (x : sph 2) :
    (jac (sph 2) (sph 2) (Prod.snd ∘ r) x).det ≠ 0 := by
  intro he
  obtain ⟨v, hv, hv'⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
  have hh := spacelike_rate ((h.cd x).of_le h.one_le) (h.spacelike x) hv
  dsimp only at hh
  rw [hv', bil_zero_left] at hh
  exact hh.not_ge (sq_nonneg _)

lemma angle : Bijective (Prod.snd ∘ r) := by
  apply bijective_sphere
  intro x
  obtain ⟨e, he, h_eq, -⟩ := (h.cd_angle x).local_inverse' h.one_le (h.det_angle x)
  exact ⟨e, he, h_eq⟩

lemma injective : Injective r := fun _ _ he => h.angle.1 (congrArg Prod.snd he)

lemma cd_inv : Cd (sph 2) (sph 2) k (invFun (Prod.snd ∘ r)) := by
  rintro x
  obtain ⟨x, rfl⟩ := h.angle.2 x
  exact (h.cd_angle x).cdAt_left_inverse h.one_le (h.det_angle x)
    (Eventually.of_forall (leftInverse_invFun h.angle.1))

lemma graph {t : sph 2 → ℝ} (ht : ∀ x, t (r x).2 = (r x).1) :
    SpacelikeRim k (fun x => (t x, x)) := by
  let g : sph 2 → cyl := fun x => (t x, x)
  let a := Prod.snd ∘ r
  have eq : g ∘ a = r := funext fun x => Prod.ext (ht x) rfl
  have cd : Cd (sph 2) cyl k g := by
    have e : g = r ∘ invFun a := funext fun x => by
      obtain ⟨x, rfl⟩ := h.angle.2 x
      exact (congrFun eq x).trans (congrArg r (leftInverse_invFun h.angle.1 x).symm)
    rw [e]
    exact h.cd.comp h.cd_inv
  refine ⟨h.one_le, cd, fun x => ?_⟩
  obtain ⟨x, rfl⟩ := h.angle.2 x
  have hp : ((sph 2).pullback cyl (g ∘ a) cylMetric x).PosDef := by
    rw [eq]
    exact h.spacelike x
  rw [Mfd.pullback_comp ((cd _).of_le h.one_le)
    ((h.cd_angle x).of_le h.one_le)] at hp
  exact (pull_posDef_iff.mp hp).1

end SpacelikeRim

/-! ## Rims -/

variable {M : Mfd 4} {W : Wall M} {U : Set M} {σ : V 3 → M}

lemma Dirichlet.spacelikeRim (h : W.Dirichlet k U)
    {f : sph 2 → M} (cf : Cd (sph 2) M k f)
    (hm : ∀ x, f x ∈ W.face U) (hp : ∀ x, (W.h.first (sph 2) f x).PosDef) :
    SpacelikeRim k (W.mark ∘ f) := by
  let r := W.mark ∘ f
  have cr : Cd (sph 2) cyl k r :=
    cdOn_univ.mp (h.cd_mark.comp cf.cdOn fun x _ => hm x)
  refine ⟨h.one_le, cr, fun x => ?_⟩
  obtain ⟨D, g, p, hx⟩ := h.param_exists _ (hm x)
  have ht : Tendsto f (𝓝 x) (𝓝[W.face U] (f x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨cf.continuous.tendsto x, Eventually.of_forall hm⟩
  have he : (g ∘ r) =ᶠ[𝓝 x] f := by
    filter_upwards [ht ((p.relOpen h.toBasic).mem _ hx)] with _ hy using (p.inv hy).2
  have hD : r x ∈ D := (p.inv hx).1
  obtain ⟨a, ha, ha'⟩ := p.conformal _ hD
  have he : W.h.first (sph 2) f x = pull (W.h.first cyl g (r x)) (jac _ _ r x) :=
    (Mfd.pullback_congr he.symm _).self_of_nhds.trans
      (Mfd.pullback_comp ((p.cdAt hD).of_le h.one_le) ((cr x).of_le h.one_le) _)
  have h := (hp x).smul (inv_pos.mpr ha)
  rwa [he, ha', smul_pull, inv_smul_smul₀ ha.ne'] at h

lemma Section.spacelikeRim {B} (s : W.Section k B σ)
    (hm : ∀ p : sph 2, p.1 ∈ B) (hf : W.ToFace σ) :
    SpacelikeRim k (W.rim σ) := by
  obtain ⟨_, h, hs⟩ := s.around
  have c : Cd (sph 2) M k (σ ∘ sph.incl) :=
    fun p => (s.cd.cdAt (hm p)).comp p (sph.cd_incl k p)
  refine h.spacelikeRim (f := σ ∘ sph.incl) c (fun p => ⟨hs ⟨_, hm p, rfl⟩, hf p⟩) fun p => ?_
  have he : W.h.first (sph 2) (σ ∘ sph.incl) p =
      pull (W.h.first (flat 3) σ p.1) (sph.frame p) :=
    Mfd.pullback_comp ((s.cd.cdAt (hm p)).of_le h.one_le) (sph.cd_incl 1 p) _
  rw [he]
  exact (s.spacelike _ (hm p)).pull (sph.frame_injective p)

namespace Span

variable (s : W.Span σ)
include s

lemma spacelikeRim : SpacelikeRim ∞ (W.rim σ) :=
  s.toSection.spacelikeRim sphere_mem_disk s.toFace

lemma angle : Bijective (fun x => (W.rim σ x).2) := s.spacelikeRim.angle

lemma cut_rim (p : sph 2) : W.cut σ (W.rim σ p).2 = (W.rim σ p).1 :=
  congrArg (fun x => (W.rim σ x).1) (leftInverse_invFun s.angle.1 p)

lemma cut_graph : SpacelikeRim ∞ (fun x => (W.cut σ x, x)) :=
  s.spacelikeRim.graph s.cut_rim

lemma cd_cut : Cd (sph 2) line ∞ (W.cut σ) := s.cut_graph.cd.fst

lemma cut_lt {p q : sph 2} (hne : p ≠ q) :
    |W.cut σ q - W.cut σ p| < sph.angle p q :=
  spacelike_graph_lt (s.cd_cut.of_le (by simp)) s.cut_graph.spacelike hne

lemma mem_range_rim (q : cyl) :
    q ∈ range (W.rim σ) ↔ q.1 = W.cut σ q.2 := by
  constructor
  · rintro ⟨p, rfl⟩
    exact (s.cut_rim p).symm
  · intro he
    obtain ⟨p, hp⟩ := s.angle.2 q.2
    exact ⟨p, Prod.ext ((s.cut_rim p).symm.trans
      ((congrArg (W.cut σ) hp).trans he.symm)) hp⟩

lemma cut_mem (hm : MapsTo σ disk U) (q : sph 2) :
    (W.cut σ q, q) ∈ W.dom U := by
  obtain ⟨p, hp⟩ := (s.mem_range_rim (W.cut σ q, q)).mpr rfl
  exact ⟨_, s.boundary hm p, hp⟩

lemma injOn_mark : InjOn W.mark (W.face (σ '' disk)) := by
  rw [s.face]
  rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ he
  rw [show p = q from s.spacelikeRim.injective he]

end Span

lemma Slice.cut (s : W.Slice U σ) (q : sph 2) : W.cut σ q = 0 := by
  rw [Wall.cut, s.rim]

lemma cut_reverse (q : sph 2) : W.reverse.cut σ q = -W.cut σ q := rfl

lemma cut_congr {N : Mfd 4} {X : Wall N} {τ : V 3 → N} (he : W.rim σ = X.rim τ) :
    W.cut σ = X.cut τ := by
  funext q
  rw [cut, cut, he]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall
