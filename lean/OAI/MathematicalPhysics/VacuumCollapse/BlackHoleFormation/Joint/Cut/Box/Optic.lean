module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut.Box.Color
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut.Box.CutOptic
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut.BoxAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorCone

/-!
# Cutting a wedge out of a last cut

Given a good box with colors and choosing an optic, we have

* `gap` and `many`: active-slope gap, and inactive quadratic supports
  at uncountably many angles.
* `into`: their rays embed locally (even allowing variation in both
  angle and slope) into the rim.
* `wedge`: at each such angle, a whole cone sticking strictly into
  black, with strict clearance too (directions strictly negatively
  paired with all the backward active tangents).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut.Box.Optic

set_option autoImplicit false
noncomputable section

open scoped Extensions.Matrix
open Set Filter Topology Physical.Fan
open scoped Matrix Matrix.Norms.Elementwise
sb_fix_matrix

open SmoothBranching
variable {B : Box} {b : Bool} {r : B.Optic b} {q : Face}

public lemma F_zero (r : B.Optic b) (l : Label) : r.F (0,l) = B.pos b l.1 := by simp [F]

public lemma Leg.nonzero {z : Param} (h : r.Leg z) :
    fderiv ℝ r.F z (1,0) ≠ 0 := by
  obtain ⟨_, hk, he⟩ := h.contact
  intro e
  have := he (0,(1,0),0)
  exact hk.ne (by simpa [e, bil_zero_left] using this)

namespace Ok
open SmoothBranching.Extensions

variable (h : r.Ok) (g : B.Regular)
include h g

private lemma DF (hq : q.1 < B.last) (p) :
    DifferentiableAt ℝ r.F (0,q,p) ∧ ∀ d,
    fderiv ℝ r.F (0,q,p) d = fderiv ℝ (B.pos b) q d.2.1 + d.1 • r.vel (0,q,p) := by
  have hp := ((g.pos_cd b q hq.le).differentiableAt (by decide)).hasFDerivAt
  have hv := ((h.cd q hq p).differentiableAt (by decide)).hasFDerivAt
  have hid := hasFDerivAt_id (𝕜 := ℝ) ((0 : ℝ),q,p)
  have hd := (hp.comp _ hid.snd.fst).add (hid.fst.smul hv)
  refine ⟨hd.differentiableAt, fun d => ?_⟩
  have := DFunLike.congr_fun hd.fderiv d
  simpa using! this

private lemma DF1 (hq : q.1 < B.last) (p) :
    fderiv ℝ r.F (0,q,p) (1,0) = r.vel (0,q,p) := by
  rw [(h.DF g hq p).2]
  simp

public lemma tip (hq : q.1 < B.last) (p : Ang) :
    let m := B.g.mat (B.pos b q)
    let v := r.vel (0,q,p)
    bil m v v = 0 ∧
    ∃ k > 0, ∀ d : Face,
      bil m v (fderiv ℝ (B.pos b) q d) = k * (d.1 - p ⬝ᵥ d.2) := by
  obtain ⟨k, hk, e⟩ := (h.leg q hq p).self_of_nhds.contact
  simp only [F_zero, h.DF1 g hq] at e
  refine ⟨?_, k, hk, fun d => ?_⟩
  · simpa [h.DF1 g hq] using e (1,0)
  · simpa [(h.DF g hq p).2] using e (0,d,0)

public lemma vel_depth (hq : q.1 < B.last) (p) :
    r.vel (0,q,p) 0 = 1 := by
  rw [← h.DF1 g hq p]
  let pr : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have hd := pr.hasFDerivAt.comp _ (h.DF g hq p).1.hasFDerivAt
  have hd' : HasFDerivAt (pr ∘ r.F) (ContinuousLinearMap.fst ℝ ℝ (Face × Ang)) (0,q,p) :=
    (ContinuousLinearMap.fst ℝ ℝ (Face × Ang)).hasFDerivAt.congr_of_eventuallyEq
      ((h.leg q hq p).mono fun _ hl => hl.depth)
  exact DFunLike.congr_fun (hd.unique hd') (1,0)

private lemma pair_neg₀ (hq : q.1 < B.last) {p u} (ne : p ≠ u)
    (cg : (B.g.cone (B.pos b q)).Good) :
    bil (B.g.mat (B.pos b q)) (r.vel (0,q,p)) (r.vel (0,q,u)) < 0 := by
  have cv (p) : B.g.causal (B.pos b q) (-(r.vel (0,q,p))) := by
    simpa only [F_zero, h.DF1 g hq] using (h.leg q hq p).self_of_nhds.causal
  have nn := cg.bil_causal (cv p) (cv u)
  rw [bil_neg_neg] at nn
  refine nn.lt_of_ne fun e => ?_
  obtain ⟨np, k, hk, cp⟩ := h.tip g hq p
  obtain ⟨nu, k', hk', cu⟩ := h.tip g hq u
  have nz : r.vel (0,q,p) ≠ 0 := by
    intro e
    simpa [e] using h.vel_depth g hq p
  obtain ⟨s, es⟩ := cg.collinear np.le nz nu.le e
  obtain ⟨v, hv⟩ := exists_dot_lt ne
  have e := cu (p ⬝ᵥ v, v)
  rw [es, bil_smul_left, cp] at e
  exact (mul_neg_of_pos_of_neg hk' (sub_neg.mpr hv)).ne (by simpa using e.symm)

-- Rewrite calibration centered at the artificial slope itself.

omit g in
private lemma test (hq : q.1 < B.last) (p : Ang) (C : ℝ) :
    ∃ f : Label → V 4 → ℝ,
      (∀ᶠ z in 𝓝 ((q,p), B.pos b q), B.g.WTimeAt (f z.1) z.2) ∧
      (∀ᶠ z in 𝓝 ((q,p),q), f z.1 (B.pos b z.2) =
          z.2.1 - cost C z.1.2 (z.2.2 - z.1.1.2) + f z.1 (B.pos b z.1.1) - z.1.1.1) ∧
      ∀ᶠ z in 𝓝 ((0 : ℝ),q,p),
        f z.2 (r.F z) = f z.2 (B.pos b z.2.1) := by
  let u (l : Label) := l.2 - (2*C) • l.1.2
  have eu (l) : u l + (2*C) • l.1.2 = l.2 := sub_add_cancel _ _
  have cu : Continuous u := continuous_snd.sub
    (continuous_fst.snd.const_smul (2*C))
  obtain ⟨f, -, w, cal⟩ := h.calibration q hq (u (q,p)) C
  have val : ∀ᶠ z in 𝓝 ((q,p),q),
      f (u z.1) (B.pos b z.2) = z.2.1 - cost C (u z.1) z.2.2 := by
    filter_upwards [(((cu.comp continuous_fst).prodMk
      (continuous_const.prodMk continuous_snd)).tendsto _).eventually cal] with z e
    simpa only [F_zero] using! e
  refine ⟨fun l => f (u l), ?_, ?_, ?_⟩
  · filter_upwards [(((cu.comp continuous_fst).prodMk continuous_snd).tendsto _).eventually w]
    exact fun _ h => h
  · filter_upwards [val,
      ((continuous_fst.prodMk continuous_fst.fst).tendsto _).eventually val] with z e e'
    rw [e, e']
    have he := cost_recenter C (u z.1) z.1.1.2 (z.2.2 - z.1.1.2)
    rw [add_sub_cancel, eu] at he
    rw [he]
    ring
  · filter_upwards [(((cu.comp continuous_snd).prodMk
        (continuous_fst.prodMk continuous_snd.fst)).tendsto _).eventually cal,
      ((continuous_snd.prodMk continuous_snd.fst).tendsto _).eventually val] with z e e'
    simp only [Function.comp_apply, eu] at e
    exact e.trans e'.symm

omit h g in
private lemma stereo_dense (b : Bool) : DenseRange (sph.stereo (n := 2) b).symm := by
  intro x
  rw [sph.range_stereo_symm]
  by_cases he : x = sph.pole (!b)
  · subst x
    apply isClosed_closure.mem_of_tendsto
      (tendsto_nhdsWithin_of_tendsto_nhds (s := {0}ᶜ)
        ((sph.continuous_stereo_symm (!b)).tendsto 0))
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact subset_closure ((sph.mem_stereo_iff_ne_pole ..).mpr (fun e =>
      ha ((sph.stereo (!b)).symm.injOn (mem_univ a) (mem_univ 0) e)))
  · exact subset_closure ((sph.mem_stereo_iff_ne_pole ..).mpr he)

omit g
variable [BoxTheory] (good : B.Good)
include good

public lemma data : CutData (B.phi b) r.active where
  continuous := good.continuous_cut.comp (sph.continuous_stereo_symm b)
  exists_active a := image_nonempty.mp ((h.feet a).symm ▸ good.feet_nonempty _)
  usc := by
    intro ι u z Z p hz hp
    obtain ⟨K, hn, -, hk⟩ := local_compact_nhds (univ_mem (f := 𝓝 Z))
    obtain ⟨⟨x,y⟩, ⟨-, hy⟩, ht⟩ := compact_lim (h.proper K hk)
      (x := fun i => (z i, p i)) ((hz.eventually hn).and hp)
    obtain rfl : Z = x := tendsto_nhds_unique hz ht.fst_nhds
    exact ⟨y, hy, ht.snd_nhds⟩
  cost_bound a := by
    obtain ⟨U, hn, C, hc, b⟩ := h.support a
    exact ⟨C, U, hn, fun x hx y hy p hp =>
      (b x hx p hp y hy).trans (cost_linear_le hc)⟩

public lemma gap (colors : B.Colors) : ∃ z v t, Gap (r.active z) v t := by
  obtain ⟨L,R,hl,hr,dis,cov,xl,xr⟩ := colors
  let hit (S : Set (V 3)) := {θ | (B.feet θ ∩ S).Nonempty}
  have cl {S} (hs : IsClosed S) : IsClosed (hit S) := by
    let K : Set (sph 2 × V 3) :=
      (univ ×ˢ (B.seeds ∩ S)) ∩ {q | B.Causal (B.entry q.2) (B.corner q.1)}
    have e : hit S = Prod.fst '' K := by
      ext θ
      constructor
      · rintro ⟨z, ⟨hz, c⟩, hs⟩
        exact ⟨(θ,z), ⟨⟨trivial,hz,hs⟩,c⟩,rfl⟩
      · rintro ⟨p, ⟨⟨-,hz,hs⟩,c⟩,rfl⟩
        exact ⟨_, ⟨hz,c⟩, hs⟩
    have ce : Continuous B.entry := continuous_const.tx continuous_id
    have hk : IsCompact K :=
      (isCompact_univ.prod (good.seed_compact.inter_right hs)).inter_right
        (good.closed_causal.preimage ((ce.comp continuous_snd).prodMk
          (good.continuous_corner.comp continuous_fst)))
    rw [e]
    exact (hk.image continuous_fst).isClosed
  have patch {S T} (hs : IsClosed S) (hd : Disjoint S T) (xt : ∃ θ, B.feet θ ⊆ T) :
      ((sph.stereo b).symm ⁻¹' hit S)ᶜ.Nonempty := by
    obtain ⟨θ, hx⟩ := xt
    have n : θ ∉ hit S := fun ⟨_, h1,h2⟩ => Set.disjoint_left.mp hd h2 (hx h1)
    obtain ⟨_, hn, a, rfl⟩ := mem_closure_iff.mp (stereo_dense b θ) _
      (cl hs).isOpen_compl n
    exact ⟨a, hn⟩
  have lifts (S) (z) (hz : (sph.stereo b).symm z ∈ hit S) :
      ∃ p ∈ r.active z, r.foot z p ∈ S := by
    obtain ⟨x, hx, hs⟩ := hz
    rw [← h.feet z] at hx
    obtain ⟨p,hp,rfl⟩ := hx
    exact ⟨p,hp,hs⟩
  refine color_gap (h.data good) ((cl hl).preimage (sph.continuous_stereo_symm b))
    ((cl hr).preimage (sph.continuous_stereo_symm b)) ?_
    (patch hl dis xr) (patch hr dis.symm xl)
    h.foot_cts ?_ hl hr dis (lifts L) (lifts R)
  · intro z
    obtain ⟨x,hx⟩ := good.feet_nonempty ((sph.stereo b).symm z)
    exact (cov _ hx).imp (fun e => ⟨x,hx,e⟩) (fun e => ⟨x,hx,e⟩)
  · intro z p hp
    exact cov ((sph.stereo b).symm z) ((h.feet z) ▸ mem_image_of_mem _ hp)

public lemma many (colors : B.Colors) :
    ¬ {a | ∃ C U p, ((B.phi b a, a), p) ∈ labels (B.phi b) r.active C U}.Countable :=
  many_labels (h.data good) (h.gap good colors)

-- Localization at a corner

variable {ι : Type} {u : Ultrafilter ι}

omit h in
private lemma corner_local {a : sph 2} {X : ι → V 4} {A : ι → sph 2}
    (hx : Tendsto X u (𝓝 (B.corner a)))
    (hc : ∀ᶠ i in u, B.Causal (X i) (B.corner (A i))) :
    Tendsto A u (𝓝 a) := by
  obtain ⟨b,-, hb⟩ := compact_lim isCompact_univ (u := u) (x := A) (.of_forall fun _ => trivial)
  have c := good.closed_causal.mem_of_tendsto (hx.prodMk_nhds
    ((good.continuous_corner.tendsto _).comp hb)) hc
  obtain ⟨-, rfl⟩ := (good.causal_face (good.cut_lt a).le (good.cut_lt b).le).mp c
  exact hb

variable [Lor.PathTheory]

omit h in
private lemma diamond_local {x : V 4} {X Y : ι → V 4} (hx : x ∈ B.core)
    (hx' : Tendsto X u (𝓝 x)) (hy : Tendsto Y u (𝓝 x)) {W} (hw : W ∈ 𝓝 x) :
    ∀ᶠ i in u, ∀ z, B.Causal (X i) z → B.Causal z (Y i) → z ∈ W := by
  refine ev_all fun z => Ultrafilter.eventually_imp.mpr fun c =>
    Ultrafilter.eventually_imp.mpr fun d => ?_
  obtain ⟨t, ht⟩ := exists_lt (Far.t x)
  have he := ((Far.differentiableAt_t hx.1).continuousAt.tendsto.comp hx').eventually
    (lt_mem_nhds ht)
  obtain ⟨w, _, l⟩ := compact_lim (good.compact_late t)
    ((c.and he).mono fun i h => ⟨h.1.right_mem, le_trans (le_of_lt h.2) (good.t_mono h.1)⟩)
  have c : B.Causal x w := good.closed_causal.mem_of_tendsto (hx'.prodMk_nhds l) c
  have d : B.Causal w x := good.closed_causal.mem_of_tendsto (l.prodMk_nhds hy) d
  have e : x = w := by
    by_contra e
    exact (c.temporal_lt (good.domain_reg.toGoodOn.mono good.through)
      good.temporal e).not_ge (d.temporal_le good.temporal)
  subst w
  exact l.eventually hw

variable {C : ℝ} {U : Set Ang} {l : Label}

-- If a corner can be reached, its calibrated value dominates the
-- value on the ray. By quadratic support and the deliberately larger
-- curvature of the calibrating parabola, this forces it to be precisely
-- the corner we used to define the ray. Everything here is local thanks to
-- the preceding lemmas.

private lemma only (hl : l ∈ labels (B.phi b) r.active C U) :
    ∀ᶠ z in 𝓝 ((0 : ℝ),l), ∀ θ, z.2 ∈ labels (B.phi b) r.active C U →
      B.Causal (r.F z) (B.corner θ) → θ = (sph.stereo b).symm z.2.1.2 := by
  let e := sph.stereo (n := 2) b
  let α := e.symm l.1.2
  have cut : l.1.1 = B.cut α := hl.2.2.1
  have cor : B.corner α = B.pos b l.1 := by unfold corner; rw [← cut]; rfl
  have lt : l.1.1 < B.last := cut.trans_lt (good.cut_lt _)
  refine ev_all_ultra fun u hu θ => Ultrafilter.eventually_imp.mpr fun lab =>
    Ultrafilter.eventually_imp.mpr fun hc => ?_
  have hz := tendsto_id'.mpr hu
  have hx := ((h.DF good.toRegular lt l.2).1.continuousAt.tendsto).mono_left hu
  rw [F_zero, ← cor] at hx
  have ht := corner_local good hx hc
  let q (i) : Face := (B.cut (θ i), e (θ i))
  have src : α ∈ e.source := e.map_target (mem_univ _)
  have hq : Tendsto q u (𝓝 l.1) := by
    have he : e α = l.1.2 := e.right_inv (mem_univ _)
    have ht := ((good.continuous_cut.tendsto _).prodMk_nhds
      (e.continuousAt src).tendsto).comp ht
    rwa [he, ← cut] at ht
  obtain ⟨f, w, cal, val⟩ := h.test lt l.2 (C+1)
  rw [← cor, nhds_prod_eq] at w
  obtain ⟨S,hS,W,hW,hw⟩ := eventually_prod_iff.mp w
  have dm := diamond_local good (mem_core_of_painted (good.corner_painted _))
    hx ((good.continuous_corner.tendsto _).comp ht) hW
  filter_upwards [hz.snd_nhds.eventually hS, (hz.snd_nhds.prodMk_nhds hq).eventually cal,
    hu val, dm, lab, hc, ht.eventually (e.open_source.mem_nhds src),
    hq.snd_nhds.eventually (mem_interior_iff_mem_nhds.mp hl.1)]
    with z hs cal val dm lab c src hin
  have ep : e.symm (q z).2 = θ z := e.left_inv src
  have ep' : B.pos b (q z) = B.corner (θ z) := congrArg (B.face _) ep
  have le := (c.restrict dm).test_le (f := f z.2) (fun x hx => hw hs hx)
  dsimp only [id] at cal
  rw [← ep', val, cal] at le
  suffices ee : (q z).2 = z.2.1.2 by rw [← ee]; exact ep.symm
  have sup := lab.2.2.2 (q z).2 hin
  have ep'' : B.phi b (q z).2 = (q z).1 := congrArg B.cut ep
  rw [ep''] at sup
  by_contra ne
  have hp := dot_pos (sub_ne_zero.mpr ne)
  dsimp only [cost, rem] at le sup
  apply hp.not_ge
  linear_combination sup + le

omit h in
private lemma invisible {x : V 4} {a : Ang}
    (uniq : ∀ θ, B.Causal x (B.corner θ) → θ = (sph.stereo b).symm a) :
    x ∉ B.visible := by
  rintro ⟨θ,c⟩
  obtain rfl := uniq θ (c.causal (good.domain_reg.toGoodOn.mono good.through))
  have op := (c.mono good.through).eventually good.domain_reg.toGoodOn isOpen_interior
  have lim := ((good.continuous_corner.comp (sph.continuous_stereo_symm b)).tendsto a)
    |>.mono_left (nhdsWithin_le_nhds (s := {a}ᶜ))
  obtain ⟨u, hu, ne⟩ := (((tendsto_const_nhds.prodMk_nhds lim).eventually op).and
    eventually_mem_nhdsWithin).exists
  have ee := uniq ((sph.stereo b).symm u) (good.causal_core c.left_mem
    (mem_core_of_painted (good.corner_painted _)) (hu.causal good.domain_reg.toGoodOn))
  exact ne ((sph.stereo b).symm.injOn (mem_univ _) (mem_univ _) ee)

omit h good [BoxTheory] [Lor.PathTheory] in
private lemma label_eq (hl : l ∈ labels (B.phi b) r.active C U) :
    (B.phi b l.1.2, l.1.2) = l.1 :=
  Prod.ext hl.2.2.1.symm rfl

omit h [Lor.PathTheory] in
private lemma label_lt (hl : l ∈ labels (B.phi b) r.active C U) :
    l.1.1 < B.last := hl.2.2.1.trans_lt (good.cut_lt _)

private def Clears (r : B.Optic b) (q : Face) (d : V 4) :=
  ∀ p ∈ r.active q.2, bil (B.g.mat (B.pos b q)) (r.vel (0,q,p)) d < 0

omit [Lor.PathTheory] in
private lemma label_clears (hl : l ∈ labels (B.phi b) r.active C U) :
    Clears r l.1 (r.vel (0,l)) := by
  have lt := label_lt good hl
  exact fun p hp => h.pair_neg₀ good.toRegular lt
    (fun he => hl.2.1 (he ▸ hp))
    (good.domain_reg.good _ (good.through (good.face_mem lt.le _)))

-- Short artificial rays are thus invisible (chronological reachability of
-- one corner would give many). And they clear the paint because their
-- backward tangent is strictly negatively paired with all active ones.

private lemma track (hl : l ∈ labels (B.phi b) r.active C U) :
    ∀ᶠ z in 𝓝 ((0 : ℝ),l), z ∈ (Ioi 0 ×ˢ labels (B.phi b) r.active C U) →
      r.F z ∈ B.rim ∧ r.F z 0 = z.1 ∧
      ∀ θ, (B.Causal (r.F z) (B.corner θ) ↔ θ = (sph.stereo b).symm z.2.1.2) := by
  have lt := label_lt good hl
  have cv := (h.cd l.1 lt l.2).continuousAt
  have clears := h.label_clears good hl
  have clears' := h.clear l.1.2 (r.vel (0,l)) (by rw [label_eq hl]; exact clears)
  filter_upwards [h.only good hl, h.leg _ lt l.2, h.reach _ lt l.2,
    (continuousAt_snd.fst.snd.prodMk (cv.prodMk continuousAt_fst)).tendsto.eventually clears']
    with z uniq leg reach clear hz
  rcases hz with ⟨hz, lab⟩
  change 0 < z.1 at hz
  obtain ⟨lt, c⟩ := reach hz.le
  have c' : B.Causal (r.F z) (B.corner ((sph.stereo b).symm z.2.1.2)) := by
    rw [← label_eq lab] at c
    exact c
  exact ⟨⟨⟨c.left_mem, by rw [F, ← label_eq lab]; exact clear hz,
      leg.depth.symm ▸ hz, lt⟩, invisible good (fun θ => uniq θ lab), _, c'⟩,
    leg.depth, fun θ => ⟨uniq θ lab, fun e => e.symm ▸ c'⟩⟩

public lemma into (hl : l ∈ labels (B.phi b) r.active C U) :
    ∃ T ∈ 𝓝 ((0 : ℝ),l),
      let S := T ∩ (Ioi 0 ×ˢ labels (B.phi b) r.active C U)
      InjOn r.F S ∧ MapsTo r.F S B.rim := by
  have hu := h.slope_inj _ (label_lt good hl) l.2
  rw [nhds_prod_eq] at hu
  obtain ⟨W, hw, V, hv, inj⟩ := eventually_prod_iff.mp hu
  refine ⟨_, inter_mem (h.track good hl)
    (inter_mem hw ((continuous_snd.snd.tendsto _).eventually hv)), ?_,
    fun _ hz => (hz.1.1 hz.2).1⟩
  intro z hz y hy e
  obtain ⟨-, dz, uz⟩ := hz.1.1 hz.2
  obtain ⟨-, dy, uy⟩ := hy.1.1 hy.2
  rw [e] at dz uz
  have ea : z.2.1.2 = y.2.1.2 :=
    (sph.stereo b).symm.injOn (mem_univ _) (mem_univ _) ((uy _).mp ((uz _).mpr rfl))
  have ee : z.2.1 = y.2.1 := by rw [← label_eq hz.2.2, ea, label_eq hy.2.2]
  have ed := dz.symm.trans dy
  refine Prod.ext ed (Prod.ext ee (inj hz.1.2.1 hy.1.2.2 (ne_of_gt hz.2.1) ?_))
  rw [e, ed, ee]

omit [Lor.PathTheory] in
private lemma clears_nhds (lt : q.1 < B.last) {d} (hc : Clears r q d) :
    ∀ᶠ d' in 𝓝 d, Clears r q d' := by
  refine ev_all_ultra fun u hu p => Ultrafilter.eventually_imp.mpr fun hp => ?_
  obtain ⟨a, ha, lim⟩ := (h.data good).usc tendsto_const_nhds hp
  have lv := (h.cd _ lt a).continuousAt.tendsto.comp
    (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds lim))
  exact (tendsto_const_nhds.bil lv (tendsto_id'.mpr hu)).eventually (gt_mem_nhds (hc _ ha))

omit h [Lor.PathTheory] [BoxTheory] in
private lemma near_core (lt : q.1 < B.last) :
    ∀ᶠ x in 𝓝 (B.pos b q), 0 < x 0 → x ∈ B.core ∧ Far.t x < B.last := by
  have hs := (good.face_mem lt.le ((sph.stereo b).symm q.2)).1
  filter_upwards [continuous_sp.continuousAt.eventually_ne hs,
    (continuous_apply (0 : Fin 4)).continuousAt.eventually
      (gt_mem_nhds (show B.pos b q 0 < B.G from good.G_pos)),
    (Far.differentiableAt_t hs).continuousAt.eventually
      (gt_mem_nhds ((good.t_face lt.le _).trans_lt lt))]
    with x hs hg ht hx
  exact ⟨⟨hs, ⟨hx.le, hg.le⟩, ht.le⟩, ht⟩

-- Move the backward ray tangent slightly timelike to the future.

public lemma wedge (hl : l ∈ labels (B.phi b) r.active C U) :
    ∃ d : V 4, 0 < d 0 ∧
      (∀ p ∈ r.active l.1.2,
        bil (B.g.mat (B.pos b l.1)) (r.vel (0,l.1,p)) d < 0) ∧
      ∀ᶠ z in 𝓝 ((0 : ℝ),d), 0 < z.1 → B.pos b l.1 + z.1 • z.2 ∈ B.black := by
  let v := r.vel (0,l)
  have lt := label_lt good hl
  have hd : B.pos b l.1 ∈ B.domain := good.through (good.face_mem lt.le _)
  have cg := good.domain_reg.good _ hd
  obtain ⟨d, dp, dc, dt⟩ : ∃ d : V 4, 0 < d 0 ∧ Clears r l.1 d ∧
      B.g.time (B.pos b l.1) (d - v) := by
    have hv : 0 < v 0 := by rw [show v 0 = 1 from h.vel_depth good.toRegular lt _]; norm_num
    obtain ⟨τ,ht⟩ := cg.exists_time
    have he : ∀ᶠ d in 𝓝 v, 0 < d 0 ∧ Clears r l.1 d :=
      (((continuous_apply _).tendsto v).eventually (lt_mem_nhds hv)).and
        (h.clears_nhds good lt (h.label_clears good hl))
    obtain ⟨t, ⟨hp, hc⟩, pos⟩ :=
      (((line_lim v τ).eventually he).and eventually_mem_nhdsWithin).exists
    exact ⟨_, hp, hc, by rw [add_sub_cancel_left]; exact cg.time_smul pos ht⟩
  refine ⟨d,dp,dc,?_⟩
  obtain ⟨W,hW,D,hD,chron⟩ := Lor.PathTheory.chron_displacement'
    good.domain_reg.toGoodOn (isOpen_interior.mem_nhds hd) dt
  have clear := h.clear l.1.2 d (by rw [label_eq hl]; exact dc)
  let x (z : ℝ × V 4) := B.pos b l.1 + z.1 • z.2
  let o := ((0 : ℝ),d)
  have prod := (continuous_fst.tendsto o).prodMk_nhds (tendsto_const_nhds (x := l))
  have tx : Tendsto x (𝓝 o) (𝓝 (B.pos b l.1)) := by
    have cx : Continuous x := continuous_const.add (continuous_fst.smul continuous_snd)
    simpa [x,o] using cx.tendsto o
  have tf := (h.DF good.toRegular lt l.2).1.continuousAt.tendsto
  rw [F_zero] at tf
  have ts := (continuous_snd.tendsto o).sub
    ((h.cd _ lt l.2).continuousAt.tendsto.comp prod)
  filter_upwards [(((continuous_apply _).comp continuous_snd).tendsto o).eventually (lt_mem_nhds dp),
    tx.eventually (near_core good lt), tx.eventually hW, (tf.comp prod).eventually hW,
    ts.eventually hD, prod.eventually (h.track good hl),
    ((continuous_const.prodMk (continuous_snd.prodMk continuous_fst)).tendsto o).eventually clear]
    with z dp core hx hf hs track clear pos
  have xp : 0 < x z 0 := add_pos_of_nonneg_of_pos (show 0 ≤ B.pos b l.1 0 from le_rfl)
    (mul_pos pos dp)
  obtain ⟨xc, xt⟩ := core xp
  refine ⟨⟨xc, by rw [← label_eq hl]; exact clear pos, xp, xt⟩, ?_⟩
  have rim := (track ⟨pos,hl⟩).1
  have c : B.Chron (r.F (z.1,l)) (x z) := by
    refine good.chron_core rim.1.1 xc (chron _ hf _ hx _ (inv_pos.mpr pos) ?_)
    change z.1⁻¹ • (_ + _ - r.F _) ∈ D
    rw [F, add_sub_add_left_eq_sub, ← smul_sub, inv_smul_smul₀ pos.ne']
    exact hs
  rintro ⟨θ,hθ⟩
  exact rim.2.1 ⟨θ, good.pushUp.left c hθ⟩

end Ok

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut.Box.Optic
