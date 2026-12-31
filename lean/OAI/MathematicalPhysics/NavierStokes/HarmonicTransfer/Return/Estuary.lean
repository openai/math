module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Return.MeasuringInverseReturn
import OAI.Analysis.AsymptoticField.AnalyticDisc.RigBall
import OAI.Analysis.AsymptoticField.Flow.Quantitative
import OAI.Analysis.AsymptoticField.Taylor
import OAI.Analysis.AsymptoticField.VectorOps
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Return through the inlet

Prove the inlet law of [MeasuringInverseReturn](MeasuringInverseReturn.lean), including construction of a
shore that can be fixed in advance. Two uses of the backwards path solver:

* The actual path. In inlet chart coordinates (horizontal strain removed),
  backwards evolution by the remaining vertical linear field is non-expanding.
  For the residual, we have near-internality, spatial jets and pointwise
  comparison with model (so can get bounds on all jets).
* The model problem, to predict the return. Parameterize the relevant part
  by horizontal labels on the seam; we show its entry positions lie on a graph
  after rescaling. Key: the model's residual in the chart is *quadratic*
  in position, so even undoing the entry horizontal scaling (norm one here),
  we can gain an extra factor of the horizontal label size.

Thus even after traversing other segments, if our return map in side units
has the right determinant and is accurate against prediction, it can meet
the shore conditions (`Cove`). Here we need accuracy as a function, not jet,
on the cove ball, since we can also use regularity and disc-preservation
at small scale.

Main work in `Inlet.Meander`: see `solution`, `disc` for the paths, `good`, `cove` for
the shore.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Flow
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Combinatorics.Fin
open scoped OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.Return

open Analysis.AsymptoticField Set Metric Filter
open scoped FastCol

variable [Scale]

open ChamberSolution (seam entry_seam)
open TwoRegionControl MovingLoop Slot

namespace Inlet.Meander

lemma tube_plane (c x) : tubeL c (plane x) = c • plane x := by
  rw [tubeL_apply, plane_plane, plane_last, map_zero, add_zero]

variable [Params]

abbrev R := r 0.2

omit [Scale] in
lemma R_pos : 0 < R := Real.exp_pos _

lemma isOpen : IsOpen patch :=
  IsUltrametricDist.isOpen_closedBall 0 R_pos.ne'

lemma idjet {x} (hx : x ∈ patch) : JetBound patch id x R :=
  JetBound.id (mem_closedBall_zero_iff.mp hx) (fun _ => mem_closedBall_zero_iff.mp)

/-! Boxes of maps back into the patch, with patch-scale jets. -/

structure Box (s : Set AsymptoticVector3) (f : AsymptoticVector3 → AsymptoticVector3) : Prop where
  reg : RegularOn f s
  jet : ∀ x ∈ s, JetBound patch f x R

lemma jmap {f : AsymptoticVector3 → AsymptoticVector3} {x} {L}
    (h : JetBound L f x R) : PositiveOrderJetBound L f x patch :=
  h.map.mono (fun _ hy => mem_closedBall_zero_iff.mpr hy)

namespace Box

variable {s} {f g : AsymptoticVector3 → AsymptoticVector3}

lemma maps (h : Box s f) : MapsTo f s patch :=
  fun _ hx => mem_closedBall_zero_iff.mpr (h.jet _ hx).norm

lemma comp (h : Box patch g) (k : Box s f) : Box s (g ∘ f) :=
  ⟨h.reg.comp k.reg k.maps,
   fun _ hx => (h.jet _ (k.maps hx)).comp (jmap (k.jet _ hx))⟩

lemma sub (h : Box s f) (k : Box s g) : Box s (f - g) :=
  ⟨h.reg.sub k.reg, fun _ hx => ((h.jet _ hx).sub (k.jet _ hx)).mono (max_le le_rfl le_rfl)⟩

lemma linear (h : Box s f) (L : AsymptoticVector3 →L[𝓡] AsymptoticVector3) (hl : ‖L‖ ≤ 1) :
    Box s (fun x => L (f x)) :=
  ⟨h.reg.clm L, fun _ hx => ((h.jet _ hx).clm L).mono (mul_le_of_le_one_left R_pos.le hl)⟩

lemma proj (h : Box s f) : Box s (fun x => plane (f x)) :=
  h.linear planeL norm_planeL_le

lemma scale (h : Box s f) (a : 𝓡) (ha : ‖a‖ = 1) :
    Box s (fun x => a • f x) :=
  ⟨(RegularOn.const a).smul h.reg, fun _ hx => ((JetBound.const a).smul (h.jet _ hx)).mono
    (by rw [ha, one_mul])⟩

lemma lip (h : Box s f) (hs : Thick R s) {x y} (hx : x ∈ s) (hy : y ∈ s) :
    ‖f x - f y‖ ≤ ‖x - y‖ := by
  simpa [div_self R_pos.ne'] using Path.lip_jet R_pos hs h.reg h.jet hx hy

/-- A quadratic pointwise bound gives a small Lipschitz bound on any smaller ball. -/
lemma local_gain (h : Box patch f)
    (hf : ∀ z ∈ patch, ‖f z‖ ≤ ‖z‖ ^ 2)
    {a} (ha : 0 < a) (hl : a ≤ R)
    {x y} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ a) :
    ‖f x - f y‖ ≤ ‖x - y‖ * a := by
  have s : closedBall 0 a ⊆ patch := closedBall_subset_closedBall hl
  have k := h.reg.interp isOpen s (JetThick.cball _ le_rfl).step
    (fun z hz => (h.jet _ (s hz)).mono_set s)
    (fun z hz => (hf _ (s hz)).trans
      (pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp hz) _))
  have m := Path.lip_jet ha (Thick.closedBall le_rfl) (h.reg.mono s) k
    (mem_closedBall_zero_iff.mpr hx) (mem_closedBall_zero_iff.mpr hy)
  rwa [sq, mul_div_cancel_right₀ _ ha.ne'] at m

end Box

lemma box_id : Box patch id := ⟨.id, fun _ => idjet⟩

section
variable [FarApart]

omit [Scale] in
lemma R_le : R ≤ 1 := by trop []

lemma start : ChargingGeometry.entry ∈ times := ⟨le_rfl, entry_seam.le⟩

def twist : AsymptoticVector3 →L[𝓡] AsymptoticVector3 :=
  LinearMap.toContinuousLinearMap
  { toFun := fun x => ![x 0, x 1, -(2 * x 2)]
    map_add' := by intro x y; apply ext3 <;> simp [mul_add, add_comm]
    map_smul' := by
      intro r x; refine ext3 rfl rfl ?_
      change -(2 * (r * x 2)) = r * -(2 * x 2); rw [mul_neg, mul_left_comm] }

section
variable [Contraction] [Score] [Track]

abbrev D₀ := shrink ChargingGeometry.entry

def error (y) := profile y - D₀ • plane y

omit [FarApart] in
lemma profile_plane (y) : profile (plane y) = profile y := by
  rw [profile, plane_plane, ← profile]

omit [FarApart] [Score] [Track] in
lemma push_plane (t y) : leg.push seam t (plane y) = plane y := by
  refine ext3 rfl rfl ?_
  change _ * plane y 2 = plane y 2
  rw [plane_last, mul_zero]

end

/-! ## Checking the force hypotheses -/

variable [Contraction]

lemma valid : leg.Valid where
  le := entry_seam.le
  reg := Contraction.reg
  pos := Contraction.pos
  anti := Contraction.anti
  thick := Thick.closedBall le_rfl
  push_mem t ht _ hx := mem_closedBall_zero_iff.mpr
    ((Leg.push_short (l := leg) Contraction.anti ht.2 _).trans (mem_closedBall_zero_iff.mp hx))
  r_pos := R_pos
  ni := NearlyInternalOn.const _
  nonneg _ _ := zero_le_one
  integral := by
    have e : (0 : 𝓡) ≤ ChargingGeometry.entry := by norm_num [ChargingGeometry.entry]
    have k := norm_mono (sub_nonneg.mpr entry_seam.le)
      ((sub_le_self _ e).trans (seam_lt_switch.trans Guard.switchTime_lt_one).le)
    change ‖intervalIntegral ChargingGeometry.entry seam (fun _ => (1 : 𝓡))‖ ≤ 1
    simpa [intervalIntegral_const] using k
  M_nonneg := (Real.exp_pos _).le
  small := by change r 0.4 * 1 < R; trop []

omit [FarApart] in
lemma ni_strain : NearlyInternal strainRate := by
  refine NearlyInternalOn.div ?_ Contraction.reg.ni (fun _ _ => (Contraction.pos _).ne')
  refine (Contraction.reg.cd uniqueDiffOn_univ 1).ni.congr ?_
  intro t _
  rw [dirDerivWithin, fderivWithin_univ]
  rfl

wvariable Strain

abbrev prototype := Function.curry thinWind - linear

lemma quadratic (t) {x} (hx : x ∈ patch) : ‖prototype t x‖ ≤ ‖x‖ ^ 2 :=
  Strain.linear t ((mem_closedBall_zero_iff.mp hx).trans R_le)

/-- We subtract the linear field to get a charge. The pointwise error assumption
and the model's quadratic remainder control suffice; interpolate to jets. -/
lemma force_aux {u : TwoRegionControl.Wind}
    (n : NearlyInternalOn (Function.uncurry u) (times ×ˢ patch))
    (g : ∀ t ∈ times, RegularOn (u t) patch)
    (j : ∀ t ∈ times, ∃ M, ∀ x ∈ patch, JetBound patch (u t) x M)
    (e : ∀ t ∈ times, ∀ x ∈ patch, ‖u t x - thinWind (t, x)‖ ≤ (e 155)⁻¹) :
    leg.Force (u - linear) := by
  have k t ht := (g t ht).sub ((RegularOn.const (strainRate t)).smul (RegularOn.id.clm twist))
  refine ⟨n.sub ((ni_strain.comp NearlyInternalOn.id.fst (mapsTo_univ ..)).smul
    (NearlyInternalOn.id.snd.clm twist)), k, fun t ht => ?_⟩
  rw [show leg.m t = 1 by rfl, norm_one, mul_one]
  obtain ⟨M, h⟩ := j t ht
  refine (k t ht).interp isOpen Subset.rfl (JetThick.cball _ le_rfl).step
    (fun x hx => (h x hx).sub ((JetBound.const (strainRate t)).smul ((idjet hx).clm twist))) ?_
  intro x hx
  change ‖u t x - linear t x‖ ≤ r 0.4
  refine um_trans ((e t ht x hx).trans (by trop [])) ((quadratic t hx).trans ?_)
  have b : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp hx
  trop [b]

lemma force {v} (g : Accept v) : leg.Force (wind v - linear) :=
  force_aux g.ni g.reg g.jet g.error

lemma model_force : leg.Force prototype := by
  refine force_aux (Strain.regWind.ni.mono (subset_univ _))
    (fun t _ => Strain.regWind.comp ((RegularOn.const t).prod .id) (mapsTo_univ ..))
    (fun t _ => ⟨1, ?_⟩) ?_
  · intro x hx
    have b := (mem_closedBall_zero_iff.mp hx).trans R_le
    have z : (0 : 𝓡) ∈ {v | ‖v‖ ≤ 1} := by simp
    refine (Strain.jetWind t b).comp
      (((PositiveOrderJetBound.const t z).prod (idjet hx).map).mono ?_)
    intro v hv
    change ‖v‖ ≤ 1
    rw [Prod.norm_def]
    exact max_le hv.1 (le_trans hv.2 R_le)
  · intro t _ x _
    change ‖thinWind _ - _‖ ≤ _
    rw [sub_self, norm_zero]
    exact (inv_pos.mpr (Real.exp_pos _)).le

lemma model_solution : leg.Solution prototype :=
  Leg.Valid.solution valid model_force

/-! ## Back to physical space -/

section
omit [FarApart] [Score] [Track] [MovingLoop] [Strain]

lemma convert (v t x) :
    tubeL (shrink t) ((leg.lin + (wind v - linear)) t x)
      + deriv shrink t • plane x = v t (pos t x) := by
  have e : linear t x = leg.lin t x + strainRate t • plane x := by
    change strainRate t • _ = strainRate t • _ + _
    rw [← smul_add]
    congr 1
    apply ext3 <;> simp [plane]
  have nz := (Contraction.pos t).ne'
  change tubeL _ (leg.lin t x + (wind v t x - linear t x)) + _ = _
  rw [e, ← sub_sub, ← add_sub_assoc, add_sub_cancel, map_sub, map_smul, tube_plane,
      smul_smul, strainRate, div_mul_cancel₀ _ nz, sub_add_cancel, wind, tube_eq]
  exact tube_cancel nz _

lemma transform {v y}
    (h : CTraj (leg.lin + (wind v - linear)) y times) :
    CTraj v (fun t => pos t (y t)) times := by
  refine ⟨regular_pos.ni.comp (NearlyInternalOn.id.prod h.ni) (mapsTo_univ ..), fun t ht => ?_⟩
  have hd : HasDerivWithinAt shrink (deriv shrink t) times t :=
    (Contraction.reg.regAt univ_mem).diff.hasDerivAt.hasDerivWithinAt
  have dy (L : AsymptoticVector3 →L[𝓡] AsymptoticVector3) :=
    L.hasFDerivAt.comp_hasDerivWithinAt t (h.deriv t ht)
  rw [← convert v]
  simp_rw [pos_eq, tubeL_apply]
  rw [add_right_comm]
  exact (hd.smul (dy planeL)).add (dy (vertical.comp (.proj 2)))

end

theorem solution {v} (g : Accept v) : Solution v := by
  have p := Leg.Valid.solution valid (force g)
  refine ⟨p.endpoint, p.mem,
    regular_pos.ni.comp (NearlyInternalOn.id.fst.prod p.ni) (mapsTo_univ ..),
    (fun t ht => regular_pos.comp ((RegularOn.const t).prod (p.reg _ ht)) (mapsTo_univ ..)),
    (fun _ hx => transform (p.traj _ hx)), ?_⟩
  intro x hx y hy
  have k := Leg.Valid.compare valid (force g) model_force
    (inv_pos.mpr (Real.exp_pos _)).le
    (by
      intro t ht a ha
      change ‖(_ - linear t a) - (_ - linear t a)‖ ≤ (e 155)⁻¹ * ‖(1 : 𝓡)‖
      rw [sub_sub_sub_cancel_right, norm_one, mul_one]
      exact g.error t ht a ha)
    _ start x hx _ hy
  rw [show leg.δ = 1 by rfl, mul_one] at k
  rw [solve, profile, pos_eq, ← map_sub]
  rw [← pos_eq]
  exact (norm_pos ..).trans k

theorem disc {v : 𝓡 → TwoRegionControl.Wind} {x : 𝓡 → AsymptoticVector3}
    (g : ∀ z, ‖z‖ < 1 → Accept (v z))
    (d : ∀ t ∈ times, ∀ y ∈ patch, Disc (fun z => v z t (pos t y)))
    (h : Disc x) (m : ∀ z, ‖z‖ < 1 → x z ∈ patch)
    (t) (ht : t ∈ times) :
    Disc (fun z => solve (v z) t (x z)) := by
  have m0 := m 0 (by simp)
  simp_rw [solve, pos_eq]
  refine Disc.map (Leg.Valid.disc valid (fun z hz => force (g z hz)) ?_ h m0
    (fun z hz => um_sub (mem_closedBall_zero_iff.mp (m z hz))
      (mem_closedBall_zero_iff.mp m0)) _ ht) _
  intro t ht y hy
  simp only [Pi.sub_apply, wind, tube_eq]
  exact ((d t ht y hy).map _).sub (.const _)

omit [FarApart] [Score] [Track] [MovingLoop] [Strain] in
lemma norm_D₀ : ‖D₀‖ = 1 :=
  Contraction.disk ChargingGeometry.entry_lt_join.le

/-- The endpoint map (reference; parameterized by transverse terminal coordinate). -/
lemma box_profile : Box patch profile := by
  have p := model_solution
  have b : Box patch (leg.solve prototype ChargingGeometry.entry) :=
    ⟨p.reg _ start, fun _ hx => (p.jet _ start _ hx).mono
      (max_le (mem_closedBall_zero_iff.mp hx) le_rfl)⟩
  unfold profile
  rw [pos_eq]
  exact (b.comp box_id.proj).linear _ (tube_bound _)

lemma box_error : Box patch error :=
  box_profile.sub (box_id.proj.scale D₀ norm_D₀)

lemma lip (x) (hx : plane x ∈ patch) (y) (hy : plane y ∈ patch) :
    ‖profile x - profile y‖ ≤ ‖plane x - plane y‖ := by
  have k := box_profile.lip (Thick.closedBall le_rfl) hx hy
  rwa [profile_plane, profile_plane] at k

lemma error_small : ∀ x ∈ patch, ‖error x‖ ≤ ‖x‖ ^ 2 := by
  intro x hx
  have hm := box_id.proj.maps hx
  have w := model_solution.finer _ hm (‖plane x‖ ^ 2) (sq_nonneg _)
    (by
      intro t _
      change ‖prototype t (leg.push seam t (plane x))‖ ≤ _ * ‖(1 : 𝓡)‖
      rw [norm_one, mul_one, push_plane]
      exact quadratic t hm)
    _ start
  change ‖_ - leg.push seam ChargingGeometry.entry (plane x)‖ ≤ _ * 1 at w
  rw [push_plane, mul_one] at w
  rw [error, profile, pos_eq, ← tube_plane, ← map_sub, ← pos_eq]
  exact (norm_pos ..).trans (w.trans (pow_le_pow_left₀ (norm_nonneg _) (norm_plane_le x) _))

lemma profile_zero : profile 0 = 0 := by
  have h := error_small 0 (mem_closedBall_self R_pos.le)
  simpa [error, plane_zero] using h

lemma size (x) (hx : plane x ∈ patch) : ‖profile x‖ ≤ ‖plane x‖ := by
  simpa [plane_zero, profile_zero] using lip x hx 0
    (by rw [plane_zero]; exact mem_closedBall_self R_pos.le)

end

/-! ## Constructing the shore

We want to express the model's endpoints (`profile`) as lying on a graph, height
as a function of transverse position. We've just seen the profile map has a given
transverse scaling up to a quadratic error (and jet control). We solve for the parameter of
the profile by contraction with the scaling as preconditioner. First applying a
clipping to the query of transverse position gives us a globally defined graph.
-/

lemma clip_exists :
    ∃ g, Box univ g ∧ ∀ x, ‖x‖ < R → g x = x := by
  obtain ⟨χ, h, j, s, t⟩ := exists_ballCut (0 : AsymptoticVector3) R_pos
  refine ⟨fun x => χ x • x, ⟨h.smul .id, ?_⟩, ?_⟩
  · intro x _
    by_cases hx : x ∈ patch
    · exact (((j x).mono_set (fun _ => mem_closedBall_zero_iff.mp)).smul (idjet hx)).mono
        (one_mul _).le
    · refine ((JetBound.const 0).mono (norm_zero.trans_le R_pos.le)).congr ?_
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
      rw [show χ y = 0 from not_ne_iff.mp (fun h => hy (s h)), zero_smul]
  · intro x hx
    dsimp only
    rw [t x (mem_ball_zero_iff.mpr hx), one_smul]

def clip := clip_exists.choose
lemma box_clip : Box univ clip := clip_exists.choose_spec.1

omit [Scale] in
lemma pow_lim [FarApart] : Tendsto (fun n : ℕ => R ^ n) atTop (nhds 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one R_pos.le (by trop [])

section
variable [Contraction] [Score] [Track]

def residue (y) := D₀⁻¹ • plane (error y)

def iter : ℕ → AsymptoticVector3 → AsymptoticVector3
  | 0 => clip
  | n + 1 => clip - residue ∘ iter n

/-- Invert the transverse map in the patch (clipping input). -/
def chart (x) := limUnder atTop (fun n => iter n x)

def heights (x) := profile (chart x)

abbrev factor := D₀⁻¹ * rSide

abbrev query (x) := factor • plane x

abbrev slope := D₀ / Nscl / shrink seam

def shore : Shore where
  s := slope
  g x := rSide⁻¹ * heights (query x) 2

end

abbrev w := (e 170)⁻¹

omit [Scale] in
lemma w_pos : 0 < w := inv_pos.mpr (Real.exp_pos _)

lemma thickness [FarApart] : Thick w coveBall :=
  Thick.closedBall (by trop [])

lemma cjet {f : ReturnData} {a} [FarApart] (g : RegularOn f coveBall)
    (d : ∀ x ∈ coveBall, RigOn f (ball x w))
    (b : ∀ x ∈ coveBall, ‖f x‖ ≤ a) :
    ∀ x ∈ coveBall, JetBound (closedBall 0 w) f x a := by
  intro x hx
  have s := ball_subset_closedBall.trans (thickness x hx)
  exact (cjet_of_rigOn_ball w_pos (d _ hx) (g.ni.mono s)
    (fun _ hy => b _ (s hy))).mono_set (fun _ => mem_closedBall_zero_iff.mp)

omit [Scale] in
lemma wi_le [FarApart] : wi 0.5 ≤ R := by trop []

wvariable Strain
variable [FarApart]

lemma iter_box (n) : Box univ (iter n) := by
  induction n with
  | zero => exact box_clip
  | succ n ih =>
    exact box_clip.sub ((box_error.proj.scale D₀⁻¹
      (by rw [norm_inv, norm_D₀, inv_one])).comp ih)

lemma contracts {x y} (hx : x ∈ patch) (hy : y ∈ patch) :
    ‖residue x - residue y‖ ≤ ‖x - y‖ * R := by
  rw [residue, residue, ← smul_sub, ← plane_sub, norm_smul, norm_inv, norm_D₀, inv_one, one_mul]
  exact (norm_plane_le _).trans (box_error.local_gain error_small R_pos le_rfl
    (mem_closedBall_zero_iff.mp hx) (mem_closedBall_zero_iff.mp hy))

lemma tracks (x) (y : ℕ → AsymptoticVector3) (m : ∀ n, y n ∈ patch)
    (e : ∀ n, y (n + 1) = clip x - residue (y n)) (n) :
    ‖y n - iter n x‖ ≤ R ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact (um_sub (mem_closedBall_zero_iff.mp (m 0))
      ((iter_box _).jet _ trivial).norm).trans R_le
  | succ n ih =>
    rw [e, iter, Pi.sub_apply, Function.comp_apply,
        sub_sub_sub_cancel_left, norm_sub_rev, pow_succ]
    exact (contracts (m n) ((iter_box _).maps trivial)).trans
      (mul_le_mul_of_nonneg_right ih R_pos.le)

lemma iter_gap (x) {n k : ℕ} (h : n ≤ k) :
    ‖iter k x - iter n x‖ ≤ R ^ n := by
  rw [← Nat.sub_add_cancel h]
  exact tracks x (fun j => iter (k - n + j) x)
    (fun _ => (iter_box _).maps trivial) (fun _ => rfl) _

lemma iter_lim : TendstoUniformlyOn iter chart atTop univ :=
  Path.uniform pow_lim fun _ _ e x _ => iter_gap x e

lemma match_chart {x y} (m : y ∈ patch) (e : y = clip x - residue y) : chart x = y := by
  have conv := iter_lim.tendsto_at (mem_univ x)
  have h := le_of_tendsto_of_tendsto (tendsto_const_nhds.sub conv).norm pow_lim
    (Eventually.of_forall (tracks x (fun _ => y) (fun _ => m) (fun _ => e)))
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp h)).symm

lemma box_chart : Box univ chart := by
  have k := regularOn_limit_cjet isOpen_univ (closedBall_mem_nhds _ R_pos)
    (JetThick.step (fun _ _ _ _ _ _ => trivial))
    (fun n => (iter_box n).reg) (fun n => (iter_box n).jet) iter_lim
  exact ⟨k.1, k.2.1⟩

lemma box_heights : Box univ heights := box_profile.comp box_chart

/-- Any relevant profile endpoint rescales to an actual point on the shore:
the scale-corrected query returns the correct parameter by construction. -/
lemma graph (y) (h : ‖plane y‖ ≤ r 0.3) :
    (rSide⁻¹ • profile y) 2 = shore.g (rSide⁻¹ • profile y) := by
  have d : r 0.3 < R := by trop []
  have m := mem_closedBall_zero_iff.mpr (h.trans d.le)
  let x := query (rSide⁻¹ • profile y)
  have nz : rSide ≠ 0 := (cpowN_pos _).ne'
  have dz : D₀ ≠ 0 := (Contraction.pos _).ne'
  have e : x = D₀⁻¹ • plane (profile y) := by
    unfold x query factor
    rw [plane_smul, smul_smul, mul_assoc, mul_inv_cancel₀ nz, mul_one]
  have b : ‖x‖ < R := by
    rw [e, norm_smul, norm_inv, norm_D₀, inv_one, one_mul]
    exact (norm_plane_le _).trans_lt ((size y m).trans_lt (h.trans_lt d))
  have c : clip x = x := clip_exists.choose_spec.2 _ b
  have k : chart x = plane y := by
    apply match_chart m
    rw [c, e, residue, error, profile_plane, plane_sub, plane_smul, plane_plane, plane_plane,
      smul_sub, sub_sub_cancel, inv_smul_smul₀ dz]
  change _ = rSide⁻¹ * profile (chart x) 2
  rw [k, profile_plane]
  rfl

omit [FarApart] [Score] [Track] [MovingLoop] [Strain] in
lemma query_size (x) : ‖query x‖ ≤ ‖rSide‖ * ‖x‖ := by
  rw [query, factor, norm_smul, norm_mul, norm_inv, norm_D₀, inv_one, one_mul]
  exact mul_le_mul_of_nonneg_left (norm_plane_le _) (norm_nonneg _)

lemma good : shore.Good where
  pos_s := div_pos (div_pos (Contraction.pos _) (cpowN_pos _)) (Contraction.pos _)
  norm_s := by
    change ‖D₀ / Nscl / shrink seam‖ = _
    rw [norm_div, norm_div, norm_D₀, shrink_seam]
    trop []
  reg := (RegularOn.const rSide⁻¹).mul ((box_heights.reg.apply 2).comp
    ((RegularOn.const factor).smul regular_plane) (mapsTo_univ ..))
  plane_eq x := by
    change rSide⁻¹ * heights (factor • plane (plane x)) 2 = _
    rw [plane_plane]
    rfl
  jet x := by
    have m : PositiveOrderJetBound (closedBall 0 (e 215)⁻¹) query x patch := by
      refine (PositiveOrderJetBound.id (mem_closedBall_self (inv_pos.mpr (Real.exp_pos _)).le)
        Subset.rfl).clm (factor • planeL) ?_
      intro v hv
      have h := mem_closedBall_zero_iff.mp hv
      exact mem_closedBall_zero_iff.mpr ((query_size v).trans (by trop [h]))
    refine ((JetBound.const rSide⁻¹).mul (((box_heights.jet _ trivial).comp m).apply 2)).mono ?_
    rw [norm_inv]
    exact mul_le_of_le_one_right (by positivity) R_le
  lip x y := by
    have k : ‖heights (query x) 2 - heights (query y) 2‖ ≤ ‖rSide‖ * ‖x - y‖ := by
      have e : query (x - y) = query x - query y := by rw [query, plane_sub, smul_sub]
      refine (norm_le_pi_norm (heights (query x) - heights (query y)) 2).trans ?_
      exact (box_heights.lip (fun _ _ => subset_univ _) trivial trivial).trans
        (by rw [← e]; exact query_size _)
    change ‖rSide⁻¹ * _ - rSide⁻¹ * _‖ ≤ _
    rw [← mul_sub]
    trop [k]
  zero := by
    have h := graph 0 (by rw [plane_zero, norm_zero]; exact (Real.exp_pos _).le)
    simpa [profile_zero] using h.symm

/-! ## The cove test

Take an arbitrary regular return map on the cove ball. Assume determinant, rigidity
on small subballs, and a gap bound against prediction. We already have rigidity of
the prediction here by construction. Thus we even read off jet smallness for the gap
(`cjet`), giving in particular the key tangential estimate from its counterpart for
prediction, which followed from the quadratic error. And the gap suffices also for
proximity to the shore.
-/

abbrev coeff := rSide / Nscl / shrink seam
abbrev arg (x : AsymptoticVector3) := coeff • x

variable {x y : AsymptoticVector3}

section
omit [Score] [Track] [MovingLoop] [Strain]

lemma norm_coeff : ‖coeff‖ = ‖rSide‖ * ‖Rc‖⁻¹ := by
  rw [coeff, norm_div, shrink_seam]
  trop []

lemma arg_size (hx : x ∈ coveBall) : ‖arg x‖ ≤ wi 0.5 := by
  have b : ‖x‖ ≤ wi 0.70 := mem_closedBall_zero_iff.mp hx
  rw [arg, norm_smul, norm_coeff]
  trop [b]

lemma arg_mem : MapsTo arg coveBall patch :=
  fun _ hx => mem_closedBall_zero_iff.mpr ((arg_size hx).trans wi_le)

end

lemma reg_predict : RegularOn predict coveBall :=
  (RegularOn.const _).smul (box_profile.reg.comp ((RegularOn.const _).smul .id) arg_mem)

lemma rig_predict (hx : x ∈ coveBall) : RigOn predict (ball x w) := by
  intro p hp hm
  have m z hz := arg_mem (thickness x hx (ball_subset_closedBall (hm z hz)))
  have m0 := m 0 (by simp)
  exact (Disc.const _).smul
    (Path.arc_eval ((Disc.const coeff).smul hp) R_pos
      (fun z hz => um_sub (mem_closedBall_zero_iff.mp (m z hz))
        (mem_closedBall_zero_iff.mp m0))
      (Thick.closedBall le_rfl _ m0) (fun _ _ => box_profile.reg)
      (fun _ _ => box_profile.jet) (fun _ _ => Disc.const _))

lemma predict_size (hx : x ∈ coveBall) : ‖predict x‖ ≤ 1 := by
  have b := (box_profile.jet _ (arg_mem hx)).norm
  change ‖rSide⁻¹ • profile (arg x)‖ ≤ _
  trop [b]

lemma predict_graph (hx : x ∈ coveBall) : predict x 2 = shore.g (predict x) :=
  graph (arg x) ((norm_plane_le _).trans ((arg_size hx).trans (by trop [])))

lemma lead_predict (hx : x ∈ coveBall) (hy : y ∈ coveBall) :
    ‖(predict x - predict y) - shore.s • plane (x - y)‖ ≤
      wi 0.5 * ‖shore.s‖ * ‖x - y‖ := by
  have e z : predict z - shore.s • plane z = rSide⁻¹ • error (arg z) := by
    have k : shore.s = rSide⁻¹ * (D₀ * coeff) := by
      change D₀ / Nscl / shrink seam = _
      have nz : rSide ≠ 0 := (cpowN_pos _).ne'
      unfold coeff
      rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc,
        mul_comm D₀ rSide, inv_mul_cancel_left₀ nz]
    rw [error, arg, plane_smul, smul_sub, smul_smul D₀, smul_smul, k]
    rfl
  rw [plane_sub, smul_sub, sub_sub_sub_comm, e, e, ← smul_sub, norm_smul, good.norm_s]
  have h := box_error.local_gain error_small (Real.exp_pos _) wi_le
    (arg_size hx) (arg_size hy)
  apply (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans
  rw [arg, arg, ← smul_sub, norm_smul, norm_coeff]
  trop []

lemma cove {B : ReturnData}
    (reg : RegularOn B coveBall)
    (det : ∀ x ∈ coveBall, (jacobianWithin univ B x).det = (Nscl ^ 3)⁻¹)
    (rig : ∀ x ∈ coveBall, RigOn B (ball x w))
    (gap : ∀ x ∈ coveBall, ‖B x - predict x‖ ≤ (e 167)⁻¹) :
    Cove shore B := by
  have k := reg.sub reg_predict
  have j := cjet k (fun x hx => (rig x hx).sub (rig_predict hx)) gap
  have lead {x y} (hx : x ∈ coveBall) (hy : y ∈ coveBall) :
      ‖(B x - B y) - shore.s • plane (x - y)‖ ≤ wi 0.5 * ‖shore.s‖ * ‖x - y‖ := by
    refine um_trans ?_ (lead_predict hx hy)
    rw [sub_sub_sub_comm, good.norm_s]
    exact (Path.lip_jet w_pos thickness k j hx hy).trans (by trop [])
  have b x (hx : x ∈ coveBall) : ‖B x‖ ≤ 1 := by
    exact um_pass ((gap _ hx).trans (by trop [])) (predict_size hx)
  refine ⟨reg, (fun _ hx => (cjet reg rig b _ hx).mono_set
    (closedBall_subset_closedBall (by trop []))), det, ?_, ?_, ?_, ?_⟩
  · intro x y hx hy
    refine um_pass ((lead hx hy).trans (by rw [good.norm_s]; trop [])) ?_
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_plane_le _) (norm_nonneg _)
  · intro x y hx hy
    have p := (norm_plane_le _).trans (lead hx hy)
    rwa [plane_sub, plane_smul, plane_plane] at p
  · have z := gap 0 (mem_closedBall_self (Real.exp_pos _).le)
    rw [predict, smul_zero, profile_zero, smul_zero, sub_zero] at z
    rw [good.norm_s]
    exact (norm_plane_le _).trans (z.trans (by trop []))
  · intro x hx
    have m := (gap x hx).trans (show _ ≤ (e 193)⁻¹ by trop [])
    refine um_via (predict x 2) ((norm_le_pi_norm _ 2).trans m) ?_
    rw [predict_graph hx, norm_sub_rev]
    exact (good.lip ..).trans m

abbrev site : Site := ⟨shore, good⟩

theorem law : letI := site; Law := by
  let := site
  exact ⟨graph, size, cove, solution, disc⟩

end Inlet.Meander
end HarmonicTransfer.Return

namespace HarmonicTransfer.Return

public theorem inlet :
    WStep (FarApart MovingLoop.Strain) (Site : Inlet.Law) := by
  filter_upwards
  intros
  exact ⟨Inlet.Meander.site, Inlet.Meander.law⟩

end HarmonicTransfer.Return

end

end OAI.MathematicalPhysics.NavierStokes
