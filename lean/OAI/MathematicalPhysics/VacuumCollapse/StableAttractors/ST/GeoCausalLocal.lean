module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalBoundary
import Mathlib.Analysis.Calculus.ContDiff.RCLike -- internal
import Mathlib.Analysis.Calculus.Deriv.Mul -- internal
import Mathlib.Analysis.Calculus.Deriv.Slope -- internal
import Mathlib.Analysis.Calculus.ContDiff.Comp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoSTRegular -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalCalculus -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalMapping -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalFaces

-- internal

/-!
# Chronology and push-up

Suppose gates are present and x ≪ p, and we have a short causal curve y
from p to q in a chart. We want x ≪ q. Pick linear time L and future
timelike direction U at center. Tilt y (in coordinates):
`z := y + ε L(y-q) U`. The proof is assembled here as follows.

* `gain_uniform`: shrinking at the outset, each nonzero future direction
  at y tilts to timelike at z if z belongs to the chart box. The metric
  error at z vs y, divided by ε, tends to zero as y and q approach center;
  the tilt gains to first order. We work on normalized bad directions
  and pass to an ultralimit.
* `chain`: short chord chaining; any bad normalized chord limit before
  tilting must be future (use linear temporal tests). Use this to reduce
  chronological chaining to a local step property for the tilted direction.
* `chain_box`: inward gates give steps: if short chord starts inside the
  box it ends inside and gives chronological progress (modulo pauses).
  Exiting outward is treated symmetrically, propagating box membership
  backwards from the known endpoint. Interior progress for steps is from
  `InGate.step`: forward timelike segments in this region cannot leave
  by a first exit argument and approximation from interior.
* `push_local`: combine. The tilted start can be kept after x whenever
  in box (openness); at inward gates p itself is interior since x ≪ p.
* Subdivide (`propagate`) for general push-up.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST

set_option autoImplicit false

public section
noncomputable section

open Atlas.Extensions

open _root_.Set Filter Topology

variable {S : ST} {p q r : S} {A D : Set S}

/-! ## Local timelike steps -/

-- begin internal

variable {c : Chart 4 S}

private abbrev Allowed (S : ST) (c : Chart 4 S) (x w) :=
  S.Timelike (c.pt x) ((c.jac (c.pt x)).inv.mv w)

private lemma line (hs : S.Regular 1) (hc : S.IsChart 1 c)
    {I : Set ℝ} {x : ℝ → X 4} {w : X 4} (m : MapsTo x I c.box)
    (d : ∀ t, HasDerivAt x w t) (h : ∀ t ∈ I, Allowed S c (x t) w) :
    S.Arc (c.pt ∘ x) (fun t => (c.jac (c.pt (x t))).inv.mv w) I := by
  have pc := hc.inv_maps.comp m
  refine ⟨fun t i => .of_chart hc i pc.evWithin ?_, ?_, h⟩
  · rw [Function.comp_apply, Mat.mv_inv_mv (hc.det _ (hc.inv_maps (m i)))]
    exact (d t).hasDerivWithinAt.congr_of_mem (fun _ i => hc.right (m i)) i
  intro b j
  have hb := hs.good.one.isChart j
  let g := eDeriv c.box (b.coord ∘ c.pt)
  have cont : ContinuousOn (fun t => g (x t) w) (I ∩ (c.pt ∘ x) ⁻¹' b.dom) := by
    intro t i
    have u := (hb.funcAt_coord i.2).in_chart hs.good hc (pc i.1)
    rw [Function.comp_apply, hc.right (m i.1)] at u
    have v := (CNearAt.eDeriv_reg (k := 0) u hc.thick).continuousWithinAt (m i.1)
    exact ((v.comp (d t).continuousAt.continuousWithinAt m).clm_apply
      continuousWithinAt_const).mono inter_subset_left
  refine cont.congr (fun t i => ?_)
  have e := (hb.funcAt_coord i.2).eDeriv_chart hs.good hc (pc i.1) w
  rw [hb.deriv_coord hs.good i.2, Function.comp_apply, hc.right (m i.1)] at e
  exact e.symm

-- end internal

/-- At an inward gate, a small timelike step enters the interior, and gives a
chronological pair. Uniform for nearby starting point and coordinate velocity. -/
lemma InGate.step (h : S.InGate p) (hs : S.Regular 1) {c : Chart 4 S}
    (hc : S.IsChart 1 c) (hp : p ∈ c.dom) {v : X 4} (hv : S.Timelike p v)
    (hd : D ∈ 𝓝[S.pts] p) :
    ∃ U ∈ 𝓝[S.pts] p, ∃ V ∈ 𝓝 ((c.jac p).mv v), ∃ ε > (0 : ℝ),
      ∀ q ∈ U, ∀ w ∈ V, ∀ t ∈ Ioc 0 ε,
        (c.coord q + t • w ∈ interior c.box) ∧ S.ArcIn D q (c.pt (c.coord q + t • w)) := /-impl-/ by
  -- Choose neighborhoods so along each segment: we're in a local closed
  -- patch; when in the box we're allowed (timelike), inward-gated, in D.
  let x₀ := c.coord p
  let w₀ := (c.jac p).mv v
  let l := 𝓝[c.box] x₀ ×ˢ 𝓝 w₀
  have t := (hc.pt_tendsto' hp).comp (show Tendsto Prod.fst l _ from tendsto_fst)
  obtain ⟨P, Ph, V, Vh, PV⟩ : ∃ P ∈ 𝓝[c.box] x₀, ∃ V ∈ 𝓝 w₀,
      ∀ x ∈ P, ∀ w ∈ V, Allowed S c x w := by
    have k : ∀ᶠ i in l, Allowed S c i.1 i.2 := by
      apply hs.timelike_chart hc hp hv t
      apply tendsto_snd.congr'
      filter_upwards [t (hc.dom_mem hp)] with i hi
      exact (Mat.mv_inv_mv (hc.det _ hi) _).symm
    obtain ⟨p, hp, v, hv, s⟩ := mem_prod_iff.mp k
    exact ⟨p, hp, v, hv, fun x i w j => @s (x, w) ⟨i, j⟩⟩
  have near := (hc.pt_tendsto' hp).eventually (h.eventually.and (eventually_mem_set.mpr hd))
  have Z := ((lcAt_chart hc.toValid hp).mp h.lc).and <|
    eventually_nhdsWithin_iff.mp (near.and (eventually_mem_set.mpr Ph))
  have a : Tendsto (fun i => i.1 + i.2.2 • i.2.1)
      (𝓝 x₀ ×ˢ (𝓝 w₀ ×ˢ 𝓝 (0 : ℝ))) (𝓝 x₀) := by
    simpa using (tendsto_fst (f := 𝓝 x₀) (g := 𝓝 w₀ ×ˢ 𝓝 (0 : ℝ))).add
      ((tendsto_snd.comp tendsto_snd).smul (tendsto_fst.comp tendsto_snd))
  obtain ⟨U, u, R, r, j⟩ := mem_prod_iff.mp (a.eventually Z)
  obtain ⟨W, b, N, n, i⟩ := mem_prod_iff.mp r
  obtain ⟨ε, hε, E⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (nhdsWithin_le_nhds n)
  refine ⟨_, inter_mem (hc.dom_mem hp) ((hc.coord_tendsto hp)
    (nhdsWithin_le_nhds (interior_mem_nhds.mpr u))), _, inter_mem Vh b, ε, hε, ?_⟩
  rintro q ⟨qc, qu⟩ w ⟨wv, ww⟩ t ⟨ht, te⟩
  let L y (z : ℝ) := y + z • w
  have d y z : HasDerivAt (L y) w z := by
    simpa only [one_smul] using ((hasDerivAt_id' z).smul_const w).const_add y
  have localize y (hy : y ∈ U) z (hz : z ∈ Icc 0 ε) :=
    @j (y, w, z) ⟨hy, i ⟨ww, E hz⟩⟩
  -- If segment stayed in, have arc; gate implies endpoint interior.
  have finish y (hy : y ∈ U) z (h : z ∈ Ioc 0 ε)
      (m : MapsTo (L y) (Icc 0 z) c.box) :
      L y z ∈ _root_.interior c.box ∧ S.ArcIn D (c.pt (L y 0)) (c.pt (L y z)) := by
    have b : Icc 0 z ⊆ Icc 0 ε := Icc_subset_Icc_right h.2
    have k s (i : s ∈ Icc 0 z) := (localize _ hy _ (b i)).2 (m i)
    have g := (line hs hc m (d y) (fun s i => PV _ (k s i).2 _ wv)).arcIn h.1
      Subset.rfl (fun s i => (k s i).1.2)
    have e := right_mem_Icc.mpr h.1.le
    have o := (hc.interior_iff hs.good (hc.inv_maps (m e))).mp
      ((k z e).1.1.interior g.ltIn.lt)
    rw [hc.right (m e)] at o
    exact ⟨o, g⟩
  -- First exit from the chart box gives a chronological arrival at boundary.
  have path y (hy : y ∈ U) (hi : y ∈ _root_.interior c.box) :
      MapsTo (L y) (Icc 0 ε) c.box := by
    by_contra fail
    have zero : L y 0 ∈ _root_.interior c.box := by simpa [L] using hi
    obtain ⟨z, hz, out, s, k⟩ := first_exit (fun _ _ => (d y _).continuousAt.continuousWithinAt)
      (mapsTo_univ ..) (interior_subset zero) fail
    rw [← compl_eq_univ_sdiff, closure_compl] at out
    rcases hz.1.eq_or_lt with (e|l)
    · exact out (e ▸ zero)
    refine out (finish y hy z ⟨l, hz.2⟩ ?_).1
    intro a i
    rcases i.2.eq_or_lt with (rfl|a)
    · exact (localize _ hy _ hz).1 s
    · exact k ⟨i.1, a⟩
  -- Approximate start from interior.
  change c.coord q ∈ _root_.interior U at qu
  have b : Icc 0 t ⊆ Icc 0 ε := Icc_subset_Icc_right te
  have m : MapsTo (L (c.coord q)) (Icc 0 t) c.box := by
    intro z i
    apply (localize _ (interior_subset qu) _ (b i)).1
    apply mem_closure_iff_frequently.mpr
    intro nope
    have a := hc.thick.frequently_interior (hc.maps qc)
    have k : ContinuousWithinAt (fun y => L y z) c.box (c.coord q) :=
      continuousWithinAt_id.add continuousWithinAt_const
    have ev := nhdsWithin_le_nhds (s := c.box) (mem_interior_iff_mem_nhds.mp qu)
    obtain ⟨y, hi, n, u⟩ := (a.and_eventually ((k.tendsto.eventually nope).and
      (eventually_mem_set.mpr ev))).exists
    exact n (path y u hi (b i))
  simpa only [L, zero_smul, add_zero, hc.left qc] using finish _ (interior_subset qu) _ ⟨ht, te⟩ m

lemma InGate.freq_ltIn (h : S.InGate p) (hs : S.Regular 1)
    (hp : p ∈ S.pts) (hd : D ∈ 𝓝[S.pts] p) :
    ∃ᶠ q in 𝓝[S.pts] p, S.Interior q ∧ S.LtIn D p q := /-impl-/ by
  intro nope
  obtain ⟨c, hc, pc⟩ := hs.good.one.exists_chart hp
  obtain ⟨U, u, V, v, ε, i, k⟩ := h.step hs hc pc (hs.oriented _ hp).timelike_dual
    (inter_mem hd nope)
  obtain ⟨box, l⟩ := k p (mem_of_mem_nhdsWithin hp u) _ (mem_of_mem_nhds v) ε ⟨i, le_rfl⟩
  -- membership in the second set says not good
  have r := (hc.interior_iff hs.good (hc.inv_maps (interior_subset box))).mpr
    (by rw [hc.right (interior_subset box)]; exact box)
  exact l.ltIn.right_mem.2 ⟨r, l.ltIn.mono inter_subset_left⟩

lemma InGate.freq_lt (h : S.InGate p) (hs : S.Regular 1) (hp : p ∈ S.pts) :
    ∃ᶠ q in 𝓝[S.pts] p, S.Interior q ∧ S.Lt p q := /-impl-/
  h.freq_ltIn hs hp self_mem_nhdsWithin

lemma interior_of_gates (hs : S.Regular 1) (hp : p ∈ S.pts)
    (hi : S.InGate p) (ho : S.rev.InGate p) : S.Interior p := /-impl-/ by
  obtain ⟨_, _, k⟩ := (hi.freq_lt hs hp).exists
  exact ho.interior k.rev

lemma Regular.freq_lt (hs : S.Regular 1) (hp : S.Interior p) :
    ∃ᶠ q in 𝓝[S.pts] p, S.Lt p q := /-impl-/
  ((hs.inGate hp).freq_lt hs hp.1).mono (fun _ h => h.2)

lemma Regular.freq_gt (hs : S.Regular 1) (hp : S.Interior p) :
    ∃ᶠ q in 𝓝[S.pts] p, S.Lt q p := /-impl-/
  (hs.rev.freq_lt hp).mono fun _ h => h.unrev

/-! ## Openness of chronology -/

lemma Lt.eventually_left (hpq : S.Lt p q) (hs : S.Regular 1) (hg : S.Gated) :
    ∀ᶠ x in 𝓝[S.pts] p, S.Lt x q := /-impl-/ by
  have hi : S.InGate p := (hg p hpq.left).elim id
    (fun h => hs.inGate (h.interior hpq.rev))
  obtain ⟨c, hc, pc⟩ := hs.good.one.exists_chart hpq.left
  -- Move the start of a short step along the initial arc. First choose
  -- the step so its secant velocity has room in V, then use continuity.
  obtain ⟨_, ⟨x, v, hx, _, rfl, rfl⟩, tail⟩ := hpq.first_arc
  have a := left_mem_Icc.mpr (show (0 : ℝ) ≤ 1 from zero_le_one)
  obtain ⟨U, u, V, v, ε, i, k⟩ := hi.step hs hc pc (hx.time _ a) self_mem_nhdsWithin
  have b : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 1 \ {0}] 0 :=
    nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one)
      (fun _ i => ⟨Ioo_subset_Icc_self i, i.1.ne'⟩))
  have w := hx.tangent _ a
  have d := (hasDerivWithinAt_iff_tendsto_slope.mp (w.in_chart hs.good hc a pc)).mono_left b
  have m : ∀ᶠ t in 𝓝[>] (0 : ℝ), x t ∈ c.dom :=
    (w.tendsto.mono_left (b.trans (nhdsWithin_mono _ sdiff_subset))) (hc.dom_mem pc)
  apply (eventually_const (f := 𝓝[>] (0 : ℝ))).mp
  filter_upwards [d (interior_mem_nhds.mpr v), m, Ioc_mem_nhdsGT i,
    Ioo_mem_nhdsGT zero_lt_one] with t sv xt r h
  have w : Tendsto (fun y => t⁻¹ • (c.coord (x t) - c.coord y)) (𝓝[S.pts] (x 0))
      (𝓝 (slope (c.coord ∘ x) 0 t)) := by
    rw [slope_def_module, sub_zero, Function.comp_apply, Function.comp_apply]
    exact tendsto_const_nhds.smul (tendsto_const_nhds.sub
      ((hc.coord_tendsto pc).mono_right nhdsWithin_le_nhds))
  filter_upwards [u, w (mem_interior_iff_mem_nhds.mp sv)] with y j z
  have l := (k y j _ z t r).2.ltIn
  rw [smul_inv_smul₀ h.1.ne', add_sub_cancel, hc.left xt] at l
  have g := l.trans (hx.lt h.2 (Icc_subset_Icc_left h.1.le))
  exact tail.elim (fun e => e ▸ g) g.trans

lemma Lt.eventually_right (hpq : S.Lt p q) (hs : S.Regular 1) (hg : S.Gated) :
    ∀ᶠ y in 𝓝[S.pts] q, S.Lt p y := /-impl-/
  (Lt.eventually_left hpq.rev hs.rev hg.rev).mono fun _ k => k.unrev

lemma Lt.near (hpq : S.Lt p q) (hs : S.Regular 1) (hg : S.Gated) :
    ∃ U ∈ 𝓝[S.pts] p, ∃ V ∈ 𝓝[S.pts] q, ∀ x ∈ U, ∀ y ∈ V, S.Lt x y := /-impl-/ by
  obtain ⟨_, _, a, b⟩ := (hpq.split_left hs).exists
  exact ⟨_, Lt.eventually_left a hs hg, _, Lt.eventually_right b hs hg,
    fun _ i _ j => LtIn.trans i j⟩

lemma LtIn.near (hpq : S.LtIn D p q) (hs : S.Regular 1) (hg : S.Gated)
    (hd : RelOpen S.pts D) :
    ∃ U ∈ 𝓝[S.pts] p, ∃ V ∈ 𝓝[S.pts] q, ∀ x ∈ U, ∀ y ∈ V, S.LtIn D x y := /-impl-/ by
  obtain ⟨u, i, v, j, k⟩ := (sub_lt.mpr hpq).near (hs.sub hd.thickSub) (hg.sub hs hd)
  have w {p} (hp : p ∈ D) : 𝓝[S.pts] p ≤ 𝓝[(S.sub D).pts] p :=
    nhdsWithin_le_of_mem (inter_mem self_mem_nhdsWithin (hd.nhds hp))
  exact ⟨_, w hpq.left_mem i, _, w hpq.right_mem j, fun _ a _ b => sub_lt.mp (k _ a _ b)⟩

lemma relOpen_Chron (hs : S.Regular 1) (hg : S.Gated) (A : Set S) :
    RelOpen S.pts (S.Chron A) := /-impl-/ by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨_, _, k⟩
    exact k.right
  · rintro _ ⟨p, i, k⟩
    exact (Lt.eventually_right k hs hg).mono fun _ j => ⟨p, i, j⟩

/-! ## Push-up -/

-- begin internal

private def gain (L : X 4 →L[ℝ] ℝ) (U : X 4) (e : ℝ) : X 4 →L[ℝ] X 4 :=
  ContinuousLinearMap.id ℝ _ + e • L.smulRight U

private def tilt (L : X 4 →L[ℝ] ℝ) (U x y : X 4) (e : ℝ) :=
  x + e • L (x - y) • U

section metric
variable {s : Set (X 4)} {G : X 4 → Mat 4} {τ : X 4 → X 4} {x U : X 4}
  {L : X 4 →L[ℝ] ℝ}

private lemma tilt_sub (x x' y) (e) :
    tilt L U x y e - tilt L U x' y e = gain L U e (x - x') := by
  unfold tilt
  rw [add_sub_add_comm, ← smul_sub, ← sub_smul, ← map_sub, sub_sub_sub_cancel_right]
  rfl

private lemma tilt_limit {α : Type} {l : Filter α} {r t : α → X 4} {y e}
    (a : Tendsto r l (𝓝 x)) (b : Tendsto t l (𝓝 y)) (c : Tendsto e l (𝓝[>] 0)) :
    Tendsto (fun i => tilt L U (r i) (t i) (e i)) l (𝓝 x) := by
  simpa only [zero_smul, add_zero] using! a.add ((c.mono_right nhdsWithin_le_nhds).smul
    (((L.continuous.tendsto _).comp (a.sub b)).smul_const U))

-- Tendsto.comp with lambda in place of Function.comp (kernel defeq cost for bil).

private lemma then_go {α β γ : Type} {l : Filter α} {m : Filter β} {n : Filter γ}
    {f : α → β} {g : β → γ} (a : Tendsto f l m) (b : Tendsto g m n) :
    Tendsto (fun i => g (f i)) l n := b.comp a

private lemma bil_goes {α : Type} {l : Filter α} {g : α → Mat 4} {g₀ : Mat 4}
    {v w : α → X 4} {v₀ w₀} (a : Tendsto g l (𝓝 g₀)) (b : Tendsto v l (𝓝 v₀))
    (c : Tendsto w l (𝓝 w₀)) :
    Tendsto (fun i => (g i).bil (v i) (w i)) l (𝓝 (g₀.bil v₀ w₀)) := by
  have h := then_go (a.prodMk_nhds (b.prodMk_nhds c))
    Mat.smooth_bil.continuous.continuousAt.tendsto
  exact h

private lemma error_goes {α : Type} {l : Filter α} {y z R : α → X 4} {e : α → ℝ}
    (hx : x ∈ s) (hg : CNearAt 1 G s x)
    (ty : Tendsto y l (𝓝[s] x)) (tz : Tendsto z l (𝓝[s] x)) (r : Tendsto R l (𝓝 0))
    (h : ∀ᶠ i in l, z i - y i = e i • R i ∧ 0 < e i) :
    Tendsto (fun i => (e i)⁻¹ • (G (z i) - G (y i))) l (𝓝 0) := by
  obtain ⟨F, E, f⟩ := hg.extension hx
  obtain ⟨K, V, v, k⟩ := f.exists_lipschitzOnWith
  have a : Tendsto (fun i => (K : ℝ) * ‖R i‖) l (𝓝 0) := by
    simpa using r.norm.const_mul (K : ℝ)
  refine squeeze_zero_norm' ?_ a
  filter_upwards [ty.eventually E, tz.eventually E, ty (nhdsWithin_le_nhds v),
    tz (nhdsWithin_le_nhds v), h] with i p q u w j
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr j.2.le),
    inv_mul_le_iff₀ j.2, ← q, ← p]
  have b := k.dist_le_mul _ w _ u
  rwa [dist_eq_norm, dist_eq_norm, j.1, norm_smul, Real.norm_of_nonneg j.2.le, mul_left_comm] at b

private lemma gain_neg {g g' : Mat 4} (sym : g'.Symm)
    {v w : X 4} {a e : ℝ} (he : 0 < e) (hw : w = v + e • a • U)
    (h : g.bil v v ≤ 0)
    (j : (e⁻¹ • (g' - g)).bil v v + a * g'.bil U v + a * g'.bil U w < 0) :
    g'.bil w w < 0 := by
  rw [Mat.smul_bil, Mat.sub_bil, smul_eq_mul] at j
  have r y : g'.bil w y = g'.bil v y + e * (a * g'.bil U y) := by
    rw [hw, Mat.bil_add_left, Mat.bil_smul_left, Mat.bil_smul_left]
    rfl
  have b := mul_neg_of_pos_of_neg he j
  rw [mul_add, mul_add, mul_inv_cancel_left₀ he.ne'] at b
  rw [r, sym.bil v, r]
  linarith only [h, b]

/-- Tilt, fixing a nearby endpoint q. The cost of evaluating the cone
at the moved point is lower-order than the gain from tilting the direction. -/
private lemma gain_uniform (hs : (coord s G τ).Regular 1) (hx : x ∈ s)
    (hU : StableAttractors.Timelike (G x) (τ x) U)
    (pos : ∀ v, StableAttractors.Future (G x) (τ x) v → v ≠ 0 → 0 < L v) :
    ∀ᶠ i in 𝓝[s] x ×ˢ (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)), ∀ v,
      StableAttractors.Future (G i.1) (τ i.1) v → v ≠ 0 →
      let z := tilt L U i.1 i.2.1 i.2.2
      z ∈ s → StableAttractors.Timelike (G z) (τ z) (gain L U i.2.2 v) := by
  dsimp only
  by_contra! bad
  -- Bad directions u; v is u positively rescaled, w its tilt.
  obtain ⟨l, b, u, bad⟩ := ultra_witness bad
  obtain ⟨k, kp, v₀, vn, t⟩ := unit_limit l u (bad.mono fun _ h => h.2.1)
  let α := X 4 × (X 4 × ℝ)
  let v (i : α) := k i • u i
  let e (i : α) := i.2.2
  let r (i : α) := L (i.1 - i.2.1) • U
  let z (i : α) := i.1 + e i • r i
  let w (i : α) := gain L U (e i) (v i)
  have y := tendsto_fst.mono_left b
  have q := (tendsto_fst.comp tendsto_snd).mono_left b
  have te : Tendsto e ↑l (𝓝[>] 0) := (tendsto_snd.comp tendsto_snd).mono_left b
  obtain ⟨te', ep⟩ := tendsto_nhdsWithin_iff.mp te
  have tr : Tendsto r ↑l (𝓝 0) := by
    simpa only [r, sub_self, map_zero, zero_smul] using!
      ((L.continuous.tendsto _).comp
        ((y.mono_right nhdsWithin_le_nhds).sub q)).smul_const U
  have tz : Tendsto z ↑l (𝓝[s] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, bad.mono fun _ h => h.2.2.1⟩
    exact tilt_limit (y.mono_right nhdsWithin_le_nhds) q te
  have a : Tendsto (fun i => L (v i)) ↑l (𝓝 (L v₀)) := (L.continuous.tendsto _).comp t
  have tw : Tendsto w ↑l (𝓝 v₀) := by
    simpa only [zero_smul, add_zero] using! t.add (te'.smul (a.smul_const U))
  -- Pass to the limit in the input of `gain_neg`.
  have err := error_goes hx (hs.near _ hx) y tz tr (ep.mono fun i hi => ⟨by simp [z], hi⟩)
  have g : Tendsto (fun i => G (z i)) ↑l (𝓝 (G x)) :=
    ((hs.near _ hx).continuousWithinAt hx).tendsto.comp tz
  have Uv := bil_goes g (tendsto_const_nhds (x := U)) t
  have Uw := bil_goes g (tendsto_const_nhds (x := U)) tw
  have lim := ((bil_goes err t t).add (a.mul Uv)).add (a.mul Uw)
  have fut : ∀ᶠ i in l, StableAttractors.Future (G i.1) (τ i.1) (v i) :=
    (bad.and kp).mono fun _ h => h.1.1.smul h.2.le
  have f := hs.future_coord hx y t fut.frequently
  have n := (hs.oriented x hx).bil_neg hU f vn
  have b := mul_neg_of_pos_of_neg (pos v₀ f vn) n
  have low := lim.eventually (gt_mem_nhds (by
    rw [Mat.zero_bil, zero_add]; exact add_neg b b))
  -- `low` forces the tilt timelike (future sign via U); contradict badness.
  apply (eventually_const (f := (l : Filter α))).mp
  filter_upwards [bad, kp, ep, fut, Uw.eventually (gt_mem_nhds n),
    hs.timelike_coord hx hU tz tendsto_const_nhds, low] with i bad kp ep fut n o low
  have or := hs.oriented (z i) bad.2.2.1
  have neg : (G (z i)).bil (w i) (w i) < 0 :=
    gain_neg or.isMetric.symm ep rfl fut.1 low
  have ne : w i ≠ 0 := by
    intro e
    rw [e, Mat.bil_zero_left] at neg
    exact lt_irrefl _ neg
  have h : StableAttractors.Timelike (G (z i)) (τ (z i)) (w i) :=
    ⟨neg, or.dot_pos (or.future_of_le o neg.le n.le) ne⟩
  apply bad.2.2.2
  have k := h.smul (inv_pos.mpr kp)
  dsimp only [w, v] at k
  rwa [map_smul, inv_smul_smul₀ kp.ne'] at k

end metric

variable {x : ℝ → S} {a b : ℝ}

private def dot (w : X 4) : X 4 →L[ℝ] ℝ :=
  (dotProductBilin ℝ ℝ w).toContinuousLinearMap

private abbrev Forward (S : ST) (c : Chart 4 S) (y : X 4) :=
  StableAttractors.Future (c.metric S.g y) (c.cov S.τ y)

-- A tilted path z in coordinates may leave the box a priori.
-- We chain with any step relation R which advances on strictly tilted
-- chord limits at a point, using causal duality to test such limits.

private lemma chain
    (hs : S.Regular 1) (hc : S.IsChart 1 c) (hx : S.Causal x (Icc a b))
    (hab : a ≤ b)
    (m : MapsTo x (Icc a b) c.dom)
    {z : ℝ → X 4}
    {M : X 4 →L[ℝ] X 4}
    (diff : ∀ s t, z t - z s = M (c.coord (x t) - c.coord (x s)))
    (R : X 4 → X 4 → Prop) (refl : ∀ y, R y y)
    (trans : ∀ u v w, R u v → R v w → R u w)
    (step : ∀ s ∈ Icc a b, ∀ v, Forward S c (c.coord (x s)) v → v ≠ 0 →
      ∀ (α : Type) (l : Filter α) (u w d : α → X 4) (e : α → ℝ),
        Tendsto u l (𝓝 (z s)) → Tendsto w l (𝓝 (z s)) →
        Tendsto d l (𝓝 (M v)) → Tendsto e l (𝓝[>] 0) →
        (∀ᶠ i in l, w i - u i = e i • d i) → ∀ᶠ i in l, R (u i) (w i)) :
    R (z a) (z b) := by
  refine propagate_rel (fun s t => R (z s) (z t)) hab (fun _ _ _ _ _ => trans _ _ _) ?_
  intro s i
  let f := 𝓝[Icc a b] s
  have id : Tendsto id f f := tendsto_id
  have k : Tendsto (fun _ => s) f f := tendsto_const_nhdsWithin i
  suffices ev : ∀ᶠ p in f ×ˢ f, p.1 ≤ p.2 → R (z p.1) (z p.2) from
    ((id.prodMk k).eventually ev).and ((k.prodMk id).eventually ev)
  by_contra! bad
  -- Bad short chords, limiting normalized direction v.
  obtain ⟨l, b, bad⟩ := ultra_of_frequently bad
  have a₁ := tendsto_fst.mono_left b
  have a₂ := tendsto_snd.mono_left b
  let y := c.coord ∘ x
  let d (p : ℝ × ℝ) := y p.2 - y p.1
  let k p := ‖d p‖⁻¹
  obtain ⟨kp, v, n, t⟩ := unit_limit_norm l d (bad.mono fun p b e => by
    have j : z p.2 - z p.1 = 0 :=
      (diff ..).trans ((congrArg M e).trans (map_zero _))
    exact b.2 (by rw [sub_eq_zero.mp j]; apply refl))
  -- Show v is future via monotonicity of linear temporal tests.
  have hpc := m i
  have p := hc.mem hpc
  have o := hs.oriented_chart hc.toValid (hc.maps hpc)
  have fw : Forward S c (y s) v := by
    apply o.future_dual.mpr
    intro σ ht
    let F := dot σ
    have tempo : S.TempoAt (F ∘ c.coord) (x s) := by
      have g := hc.funcAt_coord hpc
      refine ⟨g.post F.contDiff, fun w hw ne => ?_⟩
      rw [g.deriv_post hs.good p F.contDiff.contDiffAt, F.fderiv, hc.deriv_coord hs.good hpc]
      exact o.isTime_iff.mp ht _ ((future_chart hc.toValid hpc w).mpr hw)
        (fun e => ne (Mat.mv_injective (hc.det _ hpc) (e.trans (Mat.mv_zero _).symm)))
    obtain ⟨u, h, m⟩ := hx.test s i _ tempo
    have r : Tendsto (fun p => F (k p • d p)) ↑l (𝓝 (F v)) :=
      (F.continuous.tendsto _).comp t
    change 0 ≤ F v
    refine ge_of_tendsto r ?_
    filter_upwards [kp, bad, a₁ h, a₂ h] with p b j i₁ i₂
    dsimp only [d]
    rw [map_smul, map_sub, smul_eq_mul]
    exact mul_nonneg b.le (sub_nonneg.mpr (m i₁ i₂ j.1))
  -- Chords have the asymptotic form in `step`, with e = k⁻¹.
  have tend : Tendsto y f (𝓝 (y s)) := ((hc.cont _ hpc).comp (hx.cont s i) m).tendsto
  have cont : Tendsto z f (𝓝 (z s)) := by
    have g := (((M.continuous.tendsto _).comp
      (tend.sub_const (y s))).add_const (z s))
    rw [sub_self, map_zero, zero_add] at g
    exact g.congr (fun t => sub_eq_iff_eq_add.mp (diff s t) |>.symm)
  have dt : Tendsto d ↑l (𝓝 0) :=
    sub_self (y s) ▸ (tend.comp a₂).sub (tend.comp a₁)
  have inv : Tendsto (fun p => (k p)⁻¹) ↑l (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, kp.mono fun _ i => inv_pos.mpr i⟩
    simpa only [k, inv_inv, norm_zero] using dt.norm
  have r : ∀ᶠ (p : ℝ × ℝ) in l, R (z p.1) (z p.2) := by
    apply step s i v fw n _ _ _ _ (fun p => M (k p • d p)) _
      (cont.comp a₁) (cont.comp a₂)
      ((M.continuous.tendsto _).comp t) inv
    filter_upwards [kp] with p j
    rw [map_smul, inv_smul_smul₀ j.ne']
    exact diff ..
  obtain ⟨_, b, u⟩ := (bad.and r).exists
  exact b.2 u

private def ahead (S : ST) (c : Chart 4 S) (x y : X 4) : Prop :=
  x ∈ c.box → y ∈ c.box ∧ (c.pt x = c.pt y ∨ S.Lt (c.pt x) (c.pt y))

private lemma ahead_self (x) : ahead S c x x := fun h => ⟨h, Or.inl rfl⟩

private lemma ahead_trans (x y z) (h : ahead S c x y) (g : ahead S c y z) : ahead S c x z := by
  intro i
  obtain ⟨j, a⟩ := h i
  obtain ⟨k, b⟩ := g j
  refine ⟨k, ?_⟩
  rcases a with e|a
  · exact e.symm ▸ b
  · exact Or.inr (b.elim (fun e => e ▸ a) a.trans)

private lemma ahead_step (hs : S.Regular 1) (hc : S.IsChart 1 c)
    {x v : X 4} (cl : x ∈ closure c.box → x ∈ c.box)
    (good : x ∈ c.box → S.InGate (c.pt x) ∧ Allowed S c x v)
    {α : Type} {l : Filter α} {u w d : α → X 4} {e : α → ℝ}
    (tu : Tendsto u l (𝓝 x)) (td : Tendsto d l (𝓝 v)) (te : Tendsto e l (𝓝[>] 0))
    (eq : ∀ᶠ i in l, w i - u i = e i • d i) :
    ∀ᶠ i in l, ahead S c (u i) (w i) := by
  by_cases b : x ∈ closure c.box
  · obtain ⟨h, t⟩ := good (cl b)
    have pc := hc.inv_maps (cl b)
    obtain ⟨U, a, V, f, ε, r, k⟩ := h.step hs hc pc t self_mem_nhdsWithin
    rw [Mat.mv_inv_mv (hc.det _ pc)] at f
    have y := (hc.pt_tendsto (cl b)).eventually (eventually_mem_set.mpr a)
    filter_upwards [tu.eventually (eventually_nhdsWithin_iff.mp y), td f,
      te (Ioc_mem_nhdsGT r), eq] with i j g z e m
    have p := k _ (j m) _ g _ z
    rw [hc.right m, ← e, add_sub_cancel] at p
    exact ⟨interior_subset p.1, Or.inr p.2.ltIn⟩
  · filter_upwards [tu (isClosed_closure.isOpen_compl.mem_nhds b)] with _ j i
    exact (j (subset_closure i)).elim

private lemma chain_box (hs : S.Regular 1) (hc : S.IsChart 1 c) (hx : S.Causal x (Icc a b))
    (hab : a ≤ b) (m : MapsTo x (Icc a b) c.dom)
    {z : ℝ → X 4}
    {M : X 4 →L[ℝ] X 4}
    (diff : ∀ s t, z t - z s = M (c.coord (x t) - c.coord (x s)))
    (cl : ∀ s ∈ Icc a b, z s ∈ closure c.box → z s ∈ c.box)
    (boost : ∀ s ∈ Icc a b, ∀ v, Forward S c (c.coord (x s)) v → v ≠ 0 →
      z s ∈ c.box → Allowed S c (z s) (M v))
    (gate : ((∀ s ∈ Icc a b, z s ∈ c.box → S.InGate (c.pt (z s))) ∧ z a ∈ c.box)
      ∨ ((∀ s ∈ Icc a b, z s ∈ c.box → S.rev.InGate (c.pt (z s))) ∧ z b ∈ c.box)) :
    z a ∈ c.box ∧ (c.pt (z a) = c.pt (z b) ∨ S.Lt (c.pt (z a)) (c.pt (z b))) := by
  rcases gate with ⟨g, i⟩|⟨g, i⟩
  · refine ⟨i, (chain hs hc hx hab m diff (ahead S c) ahead_self ahead_trans ?_ i).2⟩
    intro s j v h n _ _ _ _ _ _ tu _ td te e
    exact ahead_step hs hc (cl s j) (fun k => ⟨g _ j k, boost _ j _ h n k⟩) tu td te e
  · have a : ahead S.rev c (z b) (z a) := by
      refine chain hs hc hx hab m diff (fun y x => ahead S.rev c x y)
        ahead_self (fun _ _ _ a b => ahead_trans _ _ _ b a) ?_
      intro s j v h n _ _ _ _ _ _ _ tw td te e
      refine ahead_step hs.rev hc (cl s j) (fun k => ⟨g _ j k, ?_⟩) tw td.neg te ?_
      · apply timelike_rev.mpr
        rw [Mat.mv_neg, neg_neg]
        exact boost _ j _ h n k
      · filter_upwards [e] with i p
        rw [smul_neg, ← p, neg_sub]
    obtain ⟨j, k⟩ := a i
    exact ⟨j, k.imp Eq.symm (·.unrev)⟩

private lemma push_local (hs : S.Regular 1) (hg : S.Gated) (hp : p ∈ S.pts) :
    ∃ U ∈ 𝓝[S.pts] p, ∀ ⦃q r w⦄, S.Lt w q → S.LeIn U q r → S.Lt w r := by
  obtain ⟨c, hc, pc⟩ := hs.good.exists_chart hp
  have reg := hs.chart hc
  let x := c.coord p
  have ix : x ∈ c.box := hc.maps pc
  let P := S.InGate p
  have go : ¬ P → S.rev.InGate p := fun n => (hg p hp).resolve_left n
  have gate : ∀ᶠ q in 𝓝[S.pts] p, (P → S.InGate q) ∧ (¬ P → S.rev.InGate q) := by
    by_cases h : P
    · exact (InGate.eventually h).mono fun _ j => ⟨fun _ => j, fun n => (n h).elim⟩
    · exact (go h).eventually.mono fun _ j => ⟨fun k => (h k).elim, fun _ => j⟩
  have patch := ((lcAt_chart hc.toValid pc).mp (hg.lc p hp)).and
    (eventually_nhdsWithin_iff.mp ((hc.pt_tendsto' pc).eventually gate))
  -- Uniform tilt, and neighborhood U for short paths.
  let G := c.metric S.g
  let τ := c.cov S.τ
  let L := dot (τ x)
  have or : Oriented (G x) (τ x) := reg.oriented x ix
  let U := - (G x).inv.mv (τ x)
  have boost := gain_uniform (L := L) (U := U) (G := G) (τ := τ) reg ix
    or.timelike_dual (fun _ i => or.dot_pos i)
  let Z := tilt L U
  have t : Tendsto (fun i => Z i.1 i.2.1 i.2.2)
      (𝓝[c.box] x ×ˢ (𝓝 x ×ˢ 𝓝[>] 0)) (𝓝 x) :=
    tilt_limit (tendsto_fst.mono_right nhdsWithin_le_nhds) (tendsto_fst.comp tendsto_snd)
      (tendsto_snd.comp tendsto_snd)
  obtain ⟨B, b, W, w, k⟩ := mem_prod_iff.mp (boost.and (t.eventually patch))
  obtain ⟨D, d, N, n, j⟩ := mem_prod_iff.mp w
  refine ⟨_, inter_mem (inter_mem (hc.dom_mem pc) (show _ ∈ _ from gate))
    ((hc.coord_tendsto pc) (inter_mem b (nhdsWithin_le_nhds d))), ?_⟩
  rintro _ _ q l ⟨f, h, m, rfl, rfl⟩
  let y := c.coord ∘ f
  let I := Icc (0 : ℝ) 1
  have a : 0 ∈ I := left_mem_Icc.mpr zero_le_one
  have r : 1 ∈ I := right_mem_Icc.mpr zero_le_one
  have md : MapsTo f I c.dom := fun _ i => (m i).1.1
  -- Choose tilt parameter e after fixing path, to handle the start.
  have start : ∀ᶠ e in 𝓝[>] (0 : ℝ),
      (P → Z (y 0) (y 1) e ∈ c.box) ∧
      (Z (y 0) (y 1) e ∈ c.box → S.Lt q (c.pt (Z (y 0) (y 1) e))) := by
    have near := eventually_nhdsWithin_iff.mp <|
      (hc.pt_tendsto' (md a)).eventually (l.eventually_right hs hg)
    have ty : Tendsto (Z (y 0) (y 1)) (𝓝[>] (0 : ℝ)) (𝓝 (y 0)) :=
      tilt_limit tendsto_const_nhds tendsto_const_nhds tendsto_id
    apply Eventually.and _ (ty.eventually near)
    by_cases u : P
    · have o := (hc.interior_iff hs.good (md a)).mp (((m a).1.2.1 u).interior l)
      filter_upwards [ty (mem_interior_iff_mem_nhds.mp o)] with _ i _ using i
    · exact Eventually.of_forall (fun _ i => (u i).elim)
  obtain ⟨e, en, s₁, s₂⟩ := ((eventually_mem_set.mpr n).and start).exists
  -- Chain! K gives boost and gate hypotheses on the tilted path.
  let z t := Z (y t) (y 1) e
  have last : z 1 = y 1 := by simp [z, Z, tilt]
  have diff s t : z t - z s = gain L U e (y t - y s) := tilt_sub ..
  have K t (i : t ∈ I) :=
    @k (y t, y 1, e) ⟨(m i).2.1, j ⟨(m r).2.2, en⟩⟩
  suffices k : z 0 ∈ c.box ∧ (c.pt (z 0) = c.pt (z 1) ∨ S.Lt (c.pt (z 0)) (c.pt (z 1))) by
    rw [last, show c.pt (y 1) = f 1 from hc.left (md r)] at k
    exact k.2.elim (fun h => h ▸ s₂ k.1) (s₂ k.1).trans
  refine chain_box hs hc.one h zero_le_one md diff (fun t i => (K t i).2.1) ?_ ?_
  · intro t i v fw vn bx
    have pc := hc.inv_maps bx
    apply (timelike_chart hc.toValid pc _).mp
    rw [hc.right bx, Mat.mv_inv_mv (hc.det _ pc)]
    exact (K t i).1 v fw vn bx
  · by_cases u : P
    · exact Or.inl ⟨fun t i j => ((K t i).2.2 j).1 u, s₁ u⟩
    · exact Or.inr ⟨fun t i j => ((K t i).2.2 j).2 u,
        by rw [last]; exact hc.maps (md r)⟩

-- end internal

lemma Lt.trans_le (hpq : S.Lt p q) (hs : S.Regular 1) (hg : S.Gated) (hqr : S.Le q r) :
    S.Lt p r := /-impl-/ by
  obtain ⟨x, h, _, rfl, rfl⟩ := hqr
  let I := Icc (0 : ℝ) 1
  refine propagate (P := fun t => S.Lt p (x t)) zero_le_one hpq ?_
  intro t i
  obtain ⟨U, u, k⟩ := push_local hs hg (h.maps i)
  obtain ⟨r, hr, w⟩ := Metric.mem_nhdsWithin_iff.mp ((h.cont _ i).tendsto_nhdsWithin h.maps u)
  let V := Metric.ball t r ∩ I
  have c : V.OrdConnected := (convex_ball ..).ordConnected.inter ordConnected_Icc
  have j : t ∈ V := ⟨Metric.mem_ball_self hr, i⟩
  have step {s t} (i : s ∈ V) (j : t ∈ V) (l : s ≤ t) (a : S.Lt p (x s)) :=
    k a (h.leIn l (ordConnected_Icc.out i.2 j.2) (fun _ m => w (c.out i j m)))
  filter_upwards [show V ∈ 𝓝[I] t from inter_mem
    (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hr)) self_mem_nhdsWithin] with s i
  exact ⟨step i j, step j i⟩

lemma Le.trans_lt (hpq : S.Le p q) (hs : S.Regular 1) (hg : S.Gated) (hqr : S.Lt q r) :
    S.Lt p r := /-impl-/
  (Lt.trans_le hqr.rev hs.rev hg.rev (hpq.rev hs)).unrev

lemma LtIn.trans_leIn (hpq : S.LtIn D p q) (hs : S.Regular 1) (hg : S.Gated)
    (hd : RelOpen S.pts D) (hqr : S.LeIn D q r) :
    S.LtIn D p r := /-impl-/ by
  have r := hs.sub hd.thickSub
  exact sub_lt.mp (Lt.trans_le (sub_lt.mpr hpq) r (hg.sub hs hd) ((sub_le hs r).mpr hqr))

lemma LeIn.trans_ltIn (hpq : S.LeIn D p q) (hs : S.Regular 1) (hg : S.Gated)
    (hd : RelOpen S.pts D) (hqr : S.LtIn D q r) :
    S.LtIn D p r := /-impl-/ by
  have r := hs.sub hd.thickSub
  exact sub_lt.mp (Le.trans_lt ((sub_le hs r).mpr hpq) r (hg.sub hs hd) (sub_lt.mpr hqr))

lemma Chron_subset_J (hs : S.Regular 1) : S.Chron A ⊆ S.J A := /-impl-/ by
  rintro _ ⟨x, i, k⟩
  exact ⟨x, i, k.le hs⟩

lemma mem_Chron_of_le (hs : S.Regular 1) (hg : S.Gated)
    (hp : p ∈ S.Chron A) (hpq : S.Le p q) :
    q ∈ S.Chron A := /-impl-/ by
  obtain ⟨x, i, k⟩ := hp
  exact ⟨x, i, Lt.trans_le k hs hg hpq⟩

/-! ## Consequences -/

/-- Intermediate points of chronological chains are interior. -/
lemma Gated.interior (hg : S.Gated) (hpq : S.Lt p q) (hqr : S.Lt q r) :
    S.Interior q := /-impl-/
  (hg q hpq.right).elim (fun h => h.interior hpq) (fun h => h.interior hqr.rev)

lemma Le.inGate (hpq : S.Le p q) (hs : S.Regular 1) (hg : S.Gated)
    (hq : S.InGate q) :
    S.InGate p := /-impl-/ by
  rcases hg _ hpq.left with i|i
  · exact i
  · obtain ⟨_, _, k⟩ := (hq.freq_lt hs hpq.right).exists
    exact hs.inGate (i.interior (hpq.trans_lt hs hg k).rev)

/-- The outgoing boundary is future invariant. -/
lemma Le.not_inGate (hpq : S.Le p q) (hs : S.Regular 1) (hg : S.Gated)
    (hp : ¬ S.InGate p) :
    ¬ S.InGate q := /-impl-/
  mt (hpq.inGate hs hg) hp

lemma Le.approx_left (hpq : S.Le p q) (hs : S.Regular 1) (hg : S.Gated)
    (hp : S.rev.InGate p) :
    ∃ᶠ x in 𝓝[S.pts] p, S.Interior x ∧ S.Lt x q := /-impl-/
  (hp.freq_lt hs.rev hpq.left).mono fun _ i =>
    ⟨i.1, Lt.trans_le i.2.unrev hs hg hpq⟩

lemma Le.approx_right (hpq : S.Le p q) (hs : S.Regular 1) (hg : S.Gated)
    (hq : S.InGate q) :
    ∃ᶠ y in 𝓝[S.pts] q, S.Interior y ∧ S.Lt p y := /-impl-/
  (hq.freq_lt hs hpq.right).mono fun _ i => ⟨i.1, hpq.trans_lt hs hg i.2⟩

lemma BaseAt.approx_left (hp : S.BaseAt A p) (hs : S.Regular 1) (hg : S.Gated)
    (hpq : S.Le p q) (hne : p ≠ q) :
    ∃ᶠ x in 𝓝[S.pts] p, S.Interior x ∧ S.Lt x q := /-impl-/ by
  intro bad
  -- If no good approximations, every nearby intermediate point must
  -- be p. Impossible along a causal curve by connectedness.
  have loc : ∀ᶠ r in 𝓝[S.pts] p, S.Le p r → S.Le r q → p = r := by
    have e := hp.eventually hs
    obtain ⟨_, k, _⟩ := hp
    filter_upwards [e, k.interior, eventually_eventually_nhdsWithin.mpr bad] with r i j b a c
    by_cases d : r ∈ A
    · exact (i d).minimal hs a
    · exact ((c.approx_left hs hg (inGate_out hs (j d))) b).elim
  obtain ⟨U, u, w⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp loc
  obtain ⟨x, h, _, rfl, rfl⟩ := hpq
  have con := isPreconnected_Icc.image x h.cont
  obtain ⟨_, ⟨t, i, rfl⟩, j, k⟩ := con (interior U) ({x 0}ᶜ)
    isOpen_interior isClosed_singleton.isOpen_compl (by
      intro r _
      by_cases a : r = x 0
      · exact Or.inl (a.symm ▸ mem_interior_iff_mem_nhds.mpr u)
      · exact Or.inr a)
    ⟨_, mem_image_of_mem _ (left_mem_Icc.mpr zero_le_one), mem_interior_iff_mem_nhds.mpr u⟩
    ⟨_, mem_image_of_mem _ (right_mem_Icc.mpr zero_le_one), hne.symm⟩
  exact k (w ⟨interior_subset j, h.maps i⟩ (h.le i.1 (Icc_subset_Icc_right i.2))
    (h.le i.2 (Icc_subset_Icc_left i.1))).symm

lemma Base.approx_left (h : S.Base A) (hs : S.Regular 1)
    (hpq : S.Le p q) (hne : p ≠ q) :
    ∃ᶠ x in 𝓝[S.pts] p, S.Interior x ∧ S.Lt x q := /-impl-/ by
  by_cases i : p ∈ A
  · exact (h.face p i).approx_left hs (h.gated hs) hpq hne
  · exact hpq.approx_left hs (h.gated hs) (inGate_out hs (h.interior p hpq.left i))

lemma J_subset_closure (hs : S.Regular 1) (ho : S.Open) :
    S.J A ⊆ closure (S.Chron A) := /-impl-/ by
  rintro q ⟨p, i, k⟩
  have r := Le.approx_right k hs (hs.gated ho) (hs.inGate (ho.interior hs.good k.right))
  exact mem_closure_iff_frequently.mpr ((r.filter_mono nhdsWithin_le_nhds).mono
    (fun _ j => ⟨p, i, j.2⟩))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST
