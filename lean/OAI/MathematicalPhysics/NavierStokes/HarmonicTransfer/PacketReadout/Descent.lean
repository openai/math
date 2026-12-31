module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PacketReadout.Screen
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PacketReadout.Imprint
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Verify.Proof
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Label dynamics and descent

Jacobians and material equations after descent. These will also transport
the kinematic boundary condition. Then split the vacuum into its two sides,
via an intermediate graph. Put the fields together for physical verification.
-/

open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Combinatorics.Fin
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.PacketReadout
open Analysis.AsymptoticField InteriorSeam Set Endpoint
open PhysicalExtension (Potential breeze Before cartTile)
open Polar hiding rad

set_option autoImplicit false
variable [Scale]
open Function Filter Topology

namespace Screen
variable [ExRad] (d : Screen)
variable {t : 𝓡} {s : Spot} {u v a x : AsymptoticVector3}

/-! ## Jacobians -/

lemma frame_mass (ht : t ∈ watch.I) (hu : u ∈ labels) :
    (jacobianWithin univ (d.frame t) u).det * d.f.m (d.ride t u) =
      d.f.m (here watch.start u) :=
  d.flow.mass ((t, 0), u) (here_mem ht hu)

lemma tangent_surj (ht : t ∈ watch.I) (hu : u ∈ labels) (v : AsymptoticVector3) :
    ∃ w, dirDerivWithin univ w (d.frame t) u = v := by
  refine ⟨_, dirDerivWithin_inv_jacobianWithin_mulVec
    (left_ne_zero_of_mul (b := d.f.m (d.ride t u)) ?_) _⟩
  rw [d.frame_mass ht hu]
  exact (d.flow.traf.positive _ (here_mem watch.start_mem hu)).ne'

lemma Y_germ (ht : t ∈ watch.I) (hu : u ∈ labels) :
    d.trial.Y t ∘ wrap =ᶠ[𝓝 u] fun z => d.P (d.ride t z) :=
  (labels_open.isOpen.eventually_mem hu).mono fun _ hv => d.Y_pol ht hv

/-- Taking Jacobians in the wrapping diagram (see Imprint): wrap
contributes a constant factor, position contributes mass up to sign,
so continuity in the flowing layer will give preserved volume. -/
lemma jac_formula (ht : t ∈ watch.I) (hu : u ∈ labels) :
    (jacobianWithin univ (d.trial.Y t) (wrap u)).det =
      d.f.m (here watch.start u) / (1 / wide.hi / 2) := by
  let g := fun x => d.P ((t, 0), x)
  have rg : RegularAt g (d.frame t u) :=
    (d.P_at (d.ride_mem ht hu)).holdLeft
  have rp : RegularAt wrap u := wrap_reg.regAt (labels_open.isOpen.mem_nhds hu)
  have vol : (jacobianWithin univ g (d.frame t u)).det = -d.f.m (d.ride t u) :=
    (d.surface ((t, 0), d.frame t u) (d.ride_mem ht hu)).det
  have e := congrArg Matrix.det (jacobianWithin_congr (g := g ∘ d.frame t) (d.Y_germ ht hu))
  rw [jacobianWithin_comp (d.Y_at ht (wrap_mem hu)).diff rp.diff, Matrix.det_mul,
      jacobianWithin_comp rg.diff (d.frame_at ht hu).diff, Matrix.det_mul, det_wrap hu,
      mul_neg, vol, neg_mul, neg_inj, mul_comm (d.f.m _), d.frame_mass ht hu] at e
  have := wide_hi_pos
  rw [eq_div_iff (by positivity)]
  exact e

lemma jac (ht : t ∈ watch.I) (ha : a ∈ annulus) :
    Real.exp (-budget) ≤ ‖(jacobianWithin univ (d.trial.Y t) a).det‖ := by
  obtain ⟨u, hu, rfl⟩ := lift_exists ha
  rw [d.jac_formula ht hu, norm_div, norm_div, norm_div, norm_one, norm_hi,
    norm_ofNat_col, div_one, div_one, div_one]
  exact (Real.exp_le_exp.mpr (neg_le_neg funds)).trans
    (d.flow.traf.lower _ (here_mem watch.start_mem hu))

/-! ## Travel and differentiation

Time derivatives at fixed label give material derivatives at the corresponding
unwrapped coordinate. For spatial derivatives we start at the unwrapped label
and differentiate both ways round the diagram.
-/

section
omit [ExRad]
variable {E G : Type} {E₀ G₀ : ℕ → Type} [Model E E₀] [Model G G₀]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E] [NormedAddCommGroup G] [NormedSpace 𝓡 G]
  {x v : E} {f g : E → G} {a b : G}

private lemma transfer (e : f =ᶠ[𝓝 x] g)
    (h : HasRegularDerivAlongAt x v g b) : dirDerivWithin univ v f x = b :=
  (dirDerivWithin_congr_near e v).trans h.eqn

private lemma compare (e : f =ᶠ[𝓝 x] g) (hf : HasRegularDerivAlongAt x v f a)
    (hg : HasRegularDerivAlongAt x v g b) : a = b :=
  hf.eqn.symm.trans (transfer e hg)
end

lemma ride_dot (ht : t ∈ watch.I) (hu : u ∈ labels) :
    HasRegularDerivAlongAt t 1 (d.ride · u) ((1, 0), d.f.v (d.ride t u)) := by
  have dt : HasRegularDerivAlongAt t 1 (here · u)
    ((1, 0), 0) := (.prod (.prod .id (.const _)) (.const _))
  have h := dt.after _ (d.F_at (here_mem ht hu))
  rw [d.flow.dirDerivWithin_time _ (here_mem ht hu)] at h
  exact dt.fst.prod h

lemma D_reg (hs : s ∈ stage) : RegularAt (d.f.D d.P) s :=
  (d.P_at hs).dir ((RegularAt.const _).prod (d.f_at hs).fst)

lemma velocity (ht : t ∈ watch.I) (hu : u ∈ labels) :
    d.trial.V t (wrap u) = d.f.D d.P (d.ride t u) :=
  transfer ((watch.open_I.eventually_mem ht).mono fun _ h => d.Y_pol h hu)
    ((d.ride_dot ht hu).after _ (d.P_at (d.ride_mem ht hu)))

lemma acceleration (ht : t ∈ watch.I) (hu : u ∈ labels) :
    dirDerivWithin univ 1 (d.trial.V · (wrap u)) t = d.f.D (d.f.D d.P) (d.ride t u) :=
  transfer ((watch.open_I.eventually_mem ht).mono fun _ h => d.velocity h hu)
    ((d.ride_dot ht hu).after _ (d.D_reg (d.ride_mem ht hu)))

omit [ExRad] in
private lemma path (hu : u ∈ labels) (h : AsymptoticVector3) :
    HasRegularDerivAlongAt u h wrap (dirDerivWithin univ h wrap u) :=
      (wrap_reg.regAt (labels_open.isOpen.mem_nhds hu)).cdat _

lemma ride_step (ht : t ∈ watch.I) (hu : u ∈ labels) (h : AsymptoticVector3) :
    HasRegularDerivAlongAt u h (d.ride t) (0, dirDerivWithin univ h (d.frame t) u) :=
  (HasRegularDerivAlongAt.const _).prod ((d.frame_at ht hu).cdat _)

lemma step_Y (ht : t ∈ watch.I) (hu : u ∈ labels) (h : AsymptoticVector3) :
    dirDerivWithin univ (dirDerivWithin univ h wrap u) (d.trial.Y t) (wrap u) =
      dirDerivWithin univ (0, dirDerivWithin univ h (d.frame t) u) d.P (d.ride t u) :=
  compare (d.Y_germ ht hu)
    ((path hu h).after _ (d.Y_at ht (wrap_mem hu)))
    ((d.ride_step ht hu h).after _ (d.P_at (d.ride_mem ht hu)))

lemma step_p (ht : t ∈ watch.I) (hu : u ∈ labels) (h : AsymptoticVector3) :
    dirDerivWithin univ (dirDerivWithin univ h wrap u) (d.trial.p t) (wrap u) =
      dirDerivWithin univ (0, dirDerivWithin univ h (d.frame t) u) d.f.pressure (d.ride t u) :=
  compare ((labels_open.isOpen.eventually_mem hu).mono fun _ e => d.p_pol ht e)
    ((path hu h).after _ (d.p_at ht (wrap_mem hu)))
    ((((d.ride_step ht hu h).after d.f.pressure
      (d.f_at (d.ride_mem ht hu)).snd.snd.fst).sub (.const (U^2/2))).of_eq (sub_zero _))

lemma step_ψ (hu : u ∈ labels) (h : AsymptoticVector3) :
    dirDerivWithin univ (dirDerivWithin univ h wrap u) d.trial.ψ (wrap u) =
      dirDerivWithin univ (0, dirDerivWithin univ h (d.frame watch.start) u) d.f.init
        (d.ride watch.start u) :=
  compare ((labels_open.isOpen.eventually_mem hu).mono fun _ e => d.ψ_pol e)
    ((path hu h).after _ (d.potential.reg.regAt (annulus_open.isOpen.mem_nhds (wrap_mem hu))))
    ((d.ride_step watch.start_mem hu h).after d.f.init
      (d.f_at (d.ride_mem watch.start_mem hu)).snd.snd.snd)

/-! ## Momentum and launch

Identities of spatial one-forms: test on directions coming from unwrapped
labels (wrap Jacobian is surjective), where they reduce to the identities
on the screen.
-/

lemma momentum (ht : t ∈ watch.I) (ha : a ∈ annulus)
    (hm : t ∈ times emissionTimescale ∨ a ∉ core d.trial.X d.trial.ε) (h : AsymptoticVector3) :
    dotProduct (dirDerivWithin univ 1 (d.trial.V · a) t) (dirDerivWithin univ h (d.trial.Y t) a) =
      -dirDerivWithin univ h (d.trial.p t) a := by
  obtain ⟨u, hu, rfl⟩ := lift_exists ha
  have motion := d.motion _ (d.ride_mem ht hu) (hm.imp_right (d.in_halo ht hu))
  obtain ⟨w, rfl⟩ := wrap_surj hu h
  rw [d.step_p ht hu, d.step_Y ht hu,
    d.acceleration ht hu, dirDerivWithin_eq_sum_asymptoticUnitVec_right,
      dirDerivWithin_eq_sum_asymptoticUnitVec_right,
    dotProduct_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e := eq_neg_of_add_eq_zero_left (motion i)
  rw [sub_zero] at e
  rw [dotProduct_smul, ← smul_neg]
  exact congrArg (_ • ·) e

lemma launch_trial (ha : a ∈ annulus) (hm : a ∉ core d.trial.X d.trial.ε) (h : AsymptoticVector3) :
    dirDerivWithin univ h d.trial.ψ a = dotProduct (d.trial.V watch.start a - breeze)
      (dirDerivWithin univ h (d.trial.Y watch.start) a) := by
  obtain ⟨u, hu, rfl⟩ := lift_exists ha
  have ht := watch.start_mem
  have start := d.launch _ (d.ride_mem ht hu) rfl (d.in_halo ht hu hm)
  obtain ⟨w, rfl⟩ := wrap_surj hu h
  rw [d.step_ψ hu, d.step_Y ht hu,
    d.velocity ht hu, dirDerivWithin_eq_sum_asymptoticUnitVec_right,
      dirDerivWithin_eq_sum_asymptoticUnitVec_right,
    dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dotProduct_smul]
  exact congrArg (_ • ·) (start i)

/-! ## Face tangents -/

lemma vertical_step (ht : t ∈ watch.I) (hu : u ∈ labels) (hr : u 2 ∈ wide.rims)
    (h : AsymptoticVector3) :
    dirDerivWithin univ h (d.frame t) u 2 =
      dirDerivWithin univ (dirDerivWithin univ h wrap u) rad (wrap u) * wide.hi := by
  have reg : RegularAt rad (wrap u) := by unfold rad; fun_prop
  have e : (fun y => d.frame t y 2) =ᶠ[𝓝 u] fun y => rad (wrap y) * wide.hi := by
    have c := (continuous_apply (2 : Fin 3)).continuousAt (x := u)
    filter_upwards [labels_open.isOpen.mem_nhds hu, c (wide.open_rim.mem_nhds hr)] with y hy hyr
    rw [d.freeze ht hy hyr, rad_wrap hy]
    exact level_eq y
  exact compare e (((d.frame_at ht hu).cdat _).apply 2)
    ((((path hu h).after _ reg).mul (.const _)).of_eq (by simp))

/-- A spatial tangent achieved on the label side by a tangent to its cylinder. -/
lemma tangent (ht : t ∈ watch.I) (hu : u ∈ labels) {i}
    (h : u 2 = level i) {v : AsymptoticVector3} (hv : v 2 = 0) :
    ∃ w, dirDerivWithin univ w rad (wrap u) = 0 ∧
      dirDerivWithin univ (0, v) d.P (d.ride t u) = dirDerivWithin univ w (d.trial.Y t) (wrap u) := by
  obtain ⟨k, rfl⟩ := d.tangent_surj ht hu v
  rw [d.vertical_step ht hu (h.symm ▸ level_rim i)] at hv
  exact ⟨_, (mul_eq_zero.mp hv).resolve_right wide_hi_pos.ne', (d.step_Y ht hu k).symm⟩

/-! ## The ridge for switching potentials

The vacuum is defined as the complement of the open physical layer,
within our truncation. To separate it into two parts we don't have to
characterize that layer exactly. We produce strict separation of the
faces by an intermediate graph that, within the truncation, lies
in the layer. Importantly, we get OpenRep for the two strict sides;
we can glue vacua across a clean partition.
-/

private def summit (t : 𝓡) (x : AsymptoticVector3) : Spot :=
  setQ (here t x) (wide.hi/2)

omit [ExRad] in
private lemma mid_level : wide.hi/2 ∈ Ioo 0 wide.hi :=
  ⟨half_pos wide_hi_pos, half_lt_self wide_hi_pos⟩

omit [ExRad] in
private lemma summit_mem (ht : t ∈ watch.I) (x) : summit t x ∈ stage :=
  ⟨base_mem ht, wide.Icc_dom (Ioo_subset_Icc_self mid_level)⟩

lemma ridge_floor (ht : t ∈ watch.I) (x) : 1/4 ≤ d.ridge t x :=
  (d.narrow _ (summit_mem ht (lower x))).1

private lemma ridge_pol (ht : t ∈ watch.I) (x : AsymptoticVector3) {y} (hy : 0 < y) :
    d.ridge t (polar (x 0) (x 1) y) = d.f.height (summit t x) := by
  let v := polar (x 0) (x 1) y
  have hv : 0 < lower v 2 := by rwa [lower_two, area_polar _ _ hy.le]
  obtain ⟨ez, ea, _⟩ := (polar_eq hy hv).mp (polarize_lower v).symm
  obtain ⟨n, hn, en⟩ := turn_eq ea
  have e : summit t (lower v) = ((summit t x).1, (summit t x).2 + turn n) := by
    refine Prod.ext rfl (ext3 ?_ ?_ ?_)
    · exact show lower v 0 = x 0 + turn n 0 by rw [turn_zero, add_zero, ez]
    · exact en
    · exact show _ = wide.hi/2 + turn n 2 by rw [turn_two, add_zero]; rfl
  exact (congrArg d.f.height e).trans (d.winding_height (summit_mem ht x) hn)

lemma reg_ridge : RegularOn (uncurry d.ridge) (watch.I ×ˢ {x | 0 < area x}) := by
  let S := watch.I ×ˢ {x : AsymptoticVector3 | 0 < x 2}
  have hS : OpenRep S :=
    time_open.prod ((OpenRep.Ioi _).preimage (RegularOn.id.apply 2).ni)
  have sm : RegularOn (uncurry summit) S := by
    refine (RegularOn.id.fst.prod (.const _)).prod (RegularOn.pi <| cases_fin_three ?_ ?_ ?_)
    · exact RegularOn.id.snd.apply 0
    · exact RegularOn.id.snd.apply 1
    · exact RegularOn.const _
  -- Through polar coordinates, so we don't need a regular choice of angle
  -- on the physical annulus.
  let f (q : 𝓡 × AsymptoticVector3) := polarize q.2
  have upper : RegularOn (uncurry d.ridge ∘ Verify.along f) S :=
    ((d.flow.traf.reg.comp sm (fun _ h => summit_mem h.1 _)).snd.fst.snd).congr
      (fun _ h => d.ridge_pol h.1 _ h.2)
  have rf : RegularOn f S := Asymptotic.RegOn.polarize RegularOn.id.snd (fun _ h => h.2)
  have bij (q) (h : q ∈ S) : Bijective (fderiv 𝓡 (Verify.along f) q) := by
    apply (rf.regAt (hS.isOpen.mem_nhds h)).bijective_fderiv_fiber_of_det
    exact (det_jacobianWithin_polarize h.2).trans_ne (neg_ne_zero.mpr one_ne_zero)
  refine ((RegularOn.id.fst.prod rf).descend upper hS bij).mono ?_
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  exact ⟨(t, lower x), ⟨ht, hx⟩, Prod.ext rfl (polarize_lower x)⟩

/-- Strict sides. -/
def shore (i : Side) : Set (𝓡 × AsymptoticVector3) :=
  {z | z.1 ∈ watch.I ∧ match i with
  | .inner => area z.2 < d.ridge z.1 z.2
  | .outer => d.ridge z.1 z.2 < area z.2}

variable {R : ℝ}

lemma shore_tile (hr : Real.exp R ≤ ‖ExRad.R‖) {i} (h : (t, x) ∈ d.shore i) (hx : x ∈ region R) :
    (t, x) ∈ timeTile.dom ×ˢ (cartTile i).dom := by
  let s := here t (lower x)
  have hs : s.1 ∈ watch.base := base_mem h.1
  have m := d.increasing s hs
  have mid := wide.Icc_dom (Ioo_subset_Icc_self mid_level)
  refine ⟨time_dom h.1, ?_⟩
  cases i
  · have hi := (d.boundary (setQ s wide.hi) ⟨hs, wide.hi_mem⟩ .outer rfl).width
    exact ⟨.of_le (area_nonneg _),
      (Before.of_le (lt_trans h.2 (m mid wide.hi_mem mid_level.2)).le).trans (.of_dist hi)⟩
  · have lo := (d.boundary (setQ s 0) ⟨hs, wide.lo_mem⟩ .inner rfl).width
    refine ⟨(Before.of_dist' lo).trans
      (.of_le ((m wide.lo_mem mid mid_level.1).trans h.2).le), ?_⟩
    have b (j) : ‖x j‖ < ‖ExRad.R‖ := (norm_le_pi_norm x j).trans_lt (lt_of_lt_of_le hx hr)
    rw [norm_area_eq, sq_lt_sq₀ (by positivity) (by positivity)]
    exact max_lt (b _) (b _)

lemma shore_open (i) : OpenRep (d.shore i) := by
  let S := {z : 𝓡 × AsymptoticVector3 | z.1 ∈ watch.I}
  have base : OpenRep S := time_open.preimage RegularOn.id.fst.ni
  let f := fun z : 𝓡 × AsymptoticVector3 => area z.2
  let off := S ∩ f ⁻¹' Ioi 0
  let g := fun z => d.ridge z.1 z.2 - f z
  have off_op : OpenRep off := base.inter_preimage
    (Asymptotic.RegOn.area RegularOn.id.snd).ni (OpenRep.Ioi _)
  have gap : RegularOn g off :=
    (d.reg_ridge.mono (fun _ h => ⟨h.1, h.2⟩)).sub (Asymptotic.RegOn.area RegularOn.id.snd)
  cases i
  -- Use regularity of the ridge only off axis, and a uniform floor otherwise.
  · have : d.shore .inner = (S ∩ f ⁻¹' Iio (1/4)) ∪ (off ∩ g ⁻¹' Ioi 0) := by
      ext z
      constructor
      · rintro ⟨hs, h⟩
        rcases lt_or_ge (f z) (1/4) with e | e
        · exact .inl ⟨hs, e⟩
        exact .inr ⟨⟨hs, lt_of_lt_of_le (by norm_num) e⟩, sub_pos.mpr h⟩
      · rintro (⟨hs, h⟩ | ⟨⟨hs, _⟩, h⟩)
        · exact ⟨hs, lt_of_lt_of_le h (d.ridge_floor hs _)⟩
        exact ⟨hs, sub_pos.mp h⟩
    rw [this]
    exact (base.inter_preimage (Asymptotic.RegOn.area RegularOn.id.snd).ni (.Iio _)).union
      (off_op.inter_preimage gap.ni (.Ioi _))
  · have : d.shore .outer = off ∩ g ⁻¹' Iio 0 := by
      ext z
      constructor
      · rintro ⟨hs, h⟩
        have low : 0 < d.ridge z.1 z.2 :=
          lt_of_lt_of_le (by norm_num) (d.ridge_floor hs _)
        exact ⟨⟨hs, low.trans h⟩, sub_neg.mpr h⟩
      · exact fun h => ⟨h.1.1, sub_neg.mp h.2⟩
    rw [this]
    exact off_op.inter_preimage gap.ni (.Iio _)

/-- Every physical vacuum point is strictly on one side of the ridge. -/
lemma cover (hr : budget < R) (ht : t ∈ watch.I) (hx : x ∈ d.trial.vacuum R t) :
    ∃ i, (t, x) ∈ d.shore i := by
  rcases lt_trichotomy (area x) (d.ridge t x) with l | e | g
  · exact ⟨.inner, ht, l⟩
  · exfalso
    let s := summit t (lower x)
    obtain ⟨u, hu, hm, eq⟩ := d.reach ht (x := s.2) mid_level
    have hit : d.trial.Y t (wrap u) = x := by
      have ride : d.ride t u = s := Prod.ext rfl eq
      rw [d.Y_pol ht hu, ride]
      change polar _ _ (d.ridge t x) = x
      rw [← e]
      exact polarize_lower x
    -- Large truncation contains preimage too, by displacement bound.
    have dist := (d.chart.jet (t, wrap u) ⟨ht, wrap_mem hu⟩).norm.trans_lt
      (Real.exp_lt_exp.mpr hr)
    dsimp only at dist
    rw [hit, norm_sub_rev] at dist
    have reg : wrap u ∈ region R := sub_add_cancel (wrap u) x ▸ Verify.region_add dist hx.1
    exact hx.2 ⟨_, ⟨reg, show rad _ ∈ Ioo 0 1 by rwa [rad_wrap hu]⟩, hit⟩
  · exact ⟨.outer, ht, g⟩

lemma edge_in (ht : t ∈ watch.I) (hu : u ∈ labels) {i}
    (h : u 2 = level i) :
    (t, d.P (d.ride t u)) ∈ d.shore i := by
  let s := d.ride t u
  have hs : s ∈ stage := d.ride_mem ht hu
  refine ⟨ht, ?_⟩
  have r : d.ridge t (d.P s) = d.f.height (setQ s (wide.hi/2)) :=
    d.ridge_pol ht s.2 (d.height_pos hs)
  have e : s.2 2 = level i := d.face ht hu h
  have m := d.increasing s hs.1
  have mid := wide.Icc_dom (Ioo_subset_Icc_self mid_level)
  cases i
  · change area (d.P s) < d.ridge t (d.P s)
    rw [r, d.area_place hs]
    simpa only [setQ_self] using m hs.2 mid (by rw [e]; exact mid_level.1)
  · change d.ridge t (d.P s) < area (d.P s)
    rw [r, d.area_place hs]
    simpa only [setQ_self] using m mid hs.2 (by rw [e]; exact mid_level.2)

/-! ## Vacuum verification -/

variable {i : Side}

lemma vac_on (i) : EqOn (uncurry d.trial.φ) (uncurry (d.φ i)) (d.shore i) := by
  classical
  rintro ⟨t, x⟩ ⟨_, h⟩
  change (if area x < d.ridge t x then _ else _) = _
  cases i
  · rw [ite_eq_left (show area x < d.ridge t x from h)]; rfl
  · rw [ite_eq_right (not_lt_of_gt h)]; rfl

lemma vac_germ (h : (t, x) ∈ d.shore i) :
    uncurry d.trial.φ =ᶠ[𝓝 (t, x)] uncurry (d.φ i) :=
  ((d.shore_open i).isOpen.eventually_mem h).mono fun _ e => d.vac_on _ e

omit [ExRad] in
private lemma space_eq {f g : Potential}
    (h : uncurry f =ᶠ[𝓝 (t, x)] uncurry g) : f t =ᶠ[𝓝 x] g t :=
  h.comp_tendsto (tendsto_const_nhds.prodMk_nhds tendsto_id)

lemma vac_space (h : (t, x) ∈ d.shore i) : d.trial.φ t =ᶠ[𝓝 x] d.φ i t :=
  space_eq (d.vac_germ h)

lemma vac_vel (h : (t, x) ∈ d.shore i) : d.trial.v t x = (d.φ i).vel t x :=
  congrArg (breeze + ·) (cgrad_congr (d.vac_space h))

lemma vac_time (h : (t, x) ∈ d.shore i) :
    dirDerivWithin univ 1 (d.trial.φ · x) t = dirDerivWithin univ 1 (d.φ i · x) t :=
  dirDerivWithin_congr_near
    ((d.vac_germ h).comp_tendsto (tendsto_id.prodMk_nhds tendsto_const_nhds)) _

/-! ## The faces -/

lemma edge (ht : t ∈ watch.I) (ha : a ∈ Verify.faces R) :
    ∃ u ∈ labels, wrap u = a ∧
      ∃ i, u 2 = level i ∧ (t, d.P (d.ride t u)) ∈ d.shore i ∧
        BoundaryAt d.f (d.φ i) (d.ride t u) := by
  have m : rad a ∈ ({0, 1} : Set 𝓡) := ha.2
  have ha' : a ∈ annulus := markings_mem (Verify.faceLayer ha).2
  obtain ⟨u, hu, rfl⟩ := lift_exists ha'
  rw [rad_wrap hu] at m
  obtain ⟨i, hi⟩ := face_level m
  exact ⟨_, hu, rfl, i, hi, d.edge_in ht hu hi,
    d.boundary _ (d.ride_mem ht hu) _ (d.face ht hu hi)⟩

lemma initial (ha : a ∈ Verify.faces R) :
    d.trial.ψ a = d.trial.φ watch.start (d.trial.Y watch.start a) := by
  have ht := watch.start_mem
  obtain ⟨u, hu, rfl, i, _, hi, bd⟩ := d.edge ht ha
  rw [d.ψ_pol hu, d.Y_pol ht hu]
  exact (bd.trace rfl).trans (d.vac_on i hi).symm

lemma kinematic (ht : t ∈ watch.I) (ha : a ∈ Verify.faces R) :
    ∃ h, dirDerivWithin univ h rad a = 0 ∧
      d.trial.V t a - d.trial.v t (d.trial.Y t a) = dirDerivWithin univ h (d.trial.Y t) a := by
  obtain ⟨u, hu, rfl, i, he, hi, bd⟩ := d.edge ht ha
  obtain ⟨v, hv, e⟩ := bd.tangent
  obtain ⟨w, hw, eq⟩ := d.tangent ht hu he hv
  refine ⟨w, hw, ?_⟩
  rw [d.velocity ht hu, d.Y_pol ht hu, d.vac_vel hi]
  exact e.trans eq

lemma dynamic (ht : t ∈ watch.I) (ha : a ∈ Verify.faces R) :
    let x := d.trial.Y t a
    d.trial.p t a + dotProduct (d.trial.v t x) (d.trial.v t x) / 2 +
      dirDerivWithin univ 1 (d.trial.φ · x) t = 0 := by
  obtain ⟨u, hu, rfl, i, _, hi, bd⟩ := d.edge ht ha
  dsimp only
  rw [d.Y_pol ht hu, d.p_pol ht hu, d.vac_vel hi, d.vac_time hi]
  exact bd.dynamic

/-! ## Completion -/

omit [ExRad] in
lemma layer : Verify.layer R ⊆ annulus :=
  fun _ h => markings_mem h.2

lemma slab : d.trial.slab R ⊆ annulus := fun _ h => h.2

theorem valid (hl : budget < R) (hr : Real.exp R ≤ ‖ExRad.R‖) :
    Verify.Valid emissionTimescale budget R d.trial where
  start := watch.start_mem
  final := final_times
  span _ ht := (time_span _ ht).trans (Real.exp_le_exp.mpr funds)
  width := fringe_pos
  length := ⟨by change 1 ≤ cpowN budget; rw [← cpowN_zero, cpowN_le]; exact rich, le_rfl⟩
  buffer := ⟨le_rfl, fringe_lt.le⟩
  norm_U := breeze_le
  chart :=
    ⟨d.chart.reg.mono (prod_mono_right d.slab),
      fun _ h => d.chart.jet _ ⟨h.1, d.slab h.2⟩⟩
  pressure :=
    ⟨d.pressure.reg.mono (prod_mono_right d.slab), fun _ h => d.pressure.jet _ ⟨h.1, d.slab h.2⟩⟩
  initial := ⟨d.potential.reg.mono d.slab, fun _ h => d.potential.jet _ (d.slab h)⟩
  injective _ ht := (d.inj ht).mono d.slab
  jac _ ht _ ha := d.jac ht (d.slab ha)
  outside _ ht _ ha := d.outside (final_times ht).1 (layer ha)
  volume _ ht _ hs _ ha := by
    obtain ⟨u, hu, rfl⟩ := lift_exists (layer ha)
    rw [d.jac_formula (final_times ht).1 hu, d.jac_formula (final_times hs).1 hu]
  momentum _ ht _ ha := d.momentum ht.1 (layer ha)
  launch _ ha := d.launch_trial (layer ha)
  trace _ ha := d.initial ha
  vacReg := by
    let s i := d.shore i ∩ Prod.snd ⁻¹' region R
    have ho (i) : OpenRep (s i) :=
      (d.shore_open i).inter (Verify.openRegion.preimage RegularOn.id.snd.ni)
    have r (i) : RegularOn (uncurry d.trial.φ) (s i) :=
      ((d.vac i).reg.mono (fun _ h => d.shore_tile hr h.1 h.2)).congr (fun _ h => d.vac_on _ h.1)
    refine ⟨_, ((ho .inner).union (ho .outer)).isOpen,
      (r _).union (r _) (ho _) (ho _), fun _ ht _ hx => ?_⟩
    obtain ⟨i, h⟩ := d.cover hl ht.1 hx
    cases i
    · exact .inl ⟨h, hx.1⟩
    · exact .inr ⟨h, hx.1⟩
  vacJet _ ht _ hx := by
    obtain ⟨i, h⟩ := d.cover hl ht.1 hx
    obtain ⟨ht, hm⟩ := d.shore_tile hr h hx.1
    have j := ((d.vac i).jet ht hm).congr (d.vac_germ h)
    refine (j.mono (Real.exp_le_exp.mpr (by norm_num [budget]))).mono_set (fun v hv => ?_)
    constructor
    · rw [Time.mem_cap]
      exact ((norm_fst_le v).trans hv).trans (by unfold budget; tfast)
    · exact ((norm_snd_le v).trans hv).trans (by unfold budget; tfast)
  harmonic _ ht _ hx := by
    obtain ⟨i, h⟩ := d.cover hl (final_times ht).1 hx
    obtain ⟨ht, hm⟩ := d.shore_tile hr h hx.1
    rw [clap_congr (d.vac_space h)]
    exact (d.vac i).harmonic ht hm
  kinematic _ ht _ ha := d.kinematic ht.1 ha
  dynamic _ ht _ ha := d.dynamic ht.1 ha

lemma reads (t : 𝓡) (ht : t ∈ times emissionTimescale) : d.trial.v t =ᶠ[𝓝 0] (d.φ .inner).vel t := by
  have dt := (final_times ht).1
  have h : (t, 0) ∈ d.shore .inner :=
    ⟨dt,
      lt_of_lt_of_le (show area 0 < 1/4 by norm_num [area]) (d.ridge_floor dt 0)⟩
  have c : Tendsto (fun x => (t, x)) (𝓝 0) (𝓝 (t, (0 : AsymptoticVector3))) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact (c.eventually ((d.shore_open _).isOpen.eventually_mem h)).mono fun _ h => d.vac_vel h

end Screen

/-- Arbitrarily large verified Euler stages, hitting the intended readings. -/
public theorem program [Solver] [Capacity] [Intent] :
    ∀ᶠ R in atTop, ∃ s : Stage emissionTimescale (1000 * budget) R,
      Reads emissionTimescale s.u ObsKey.i ObsKey.word Intent.target := by
  obtain ⟨p, h⟩ := Solver.solve.exists
  let : Challenge := ⟨.narrow⟩
  have : NarrowOnly := ⟨rfl⟩
  filter_upwards [eventually_gt_atTop (1000 * budget)] with R hr
  have hl : budget < R := lt_of_le_of_lt (by norm_num [budget]) hr
  let : ExRad :=
    ⟨cpowN R, cpowN_pos _, by
      rw [norm_cpowN, Real.exp_le_exp]
      exact le_trans (by norm_num [budget]) hl.le⟩
  have : Cylinder := h
  obtain ⟨d, readout⟩ := Cylinder.screen
  obtain ⟨s, hu⟩ := Verify.verify (by norm_num [budget]) hr
    (d.valid hl (norm_cpowN _).symm.le)
  refine ⟨s, fun t ht j => ?_⟩
  have ht' : t ∈ times emissionTimescale :=
    ⟨(by norm_num : (-1 : 𝓡) < 0).trans_le ht.1, ht.2.trans_lt (lt_add_one _)⟩
  rw [cds_congr_nhds ((hu t ht').trans (d.reads t ht'))]
  exact readout t ht j

end HarmonicTransfer.PacketReadout

end

end OAI.MathematicalPhysics.NavierStokes
