module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Cyl.ArrivalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManVel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Arrival.Limits
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Shoot.Force
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEBanach

/-!
# Travel along rays and compactness
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Arrival

set_option autoImplicit false

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Kerr
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

/-!
## Elementary ray theory
-/

section
namespace Travel

variable {c : Cyl} {k M : ℕ} {r r' : Ray} {S : Set (V 4)} {s t : ℝ}

/-! ### Scaling the momentum -/

lemma scale (h : c.IsRay r) (p : 0 < s) : c.IsRay (r.scale s) := by
  refine ⟨h.le, h.maps, fun t ht => smul_ne_zero p.ne' (h.mom_ne t ht), fun t ht => ?_⟩
  rw [show (r.scale s).f t = Bichar.rescale s (r.f t) from rfl, Bichar.field_rescale p]
  have d := h.deriv t ht
  exact HasDerivWithinAt.prodMk d.fst ((h.deriv_mom ht).const_smul s)

lemma endsScale (h : c.Ends r) (p : 0 < s) : c.Ends (r.scale s) :=
  ⟨scale h.toIsRay p, h.lt, h.positive, h.dst⟩

lemma weight_scale (p : 0 < s) : c.weight (r.scale s) = s * c.weight r := by
  rw [Cyl.weight, Cyl.weight, Cyl.wave, r.scale_mom, Bichar.wav_smul _ _ p.le,
    smul_dotProduct]
  rfl

lemma endCov_scale (p : 0 < s) : c.endCov (r.scale s) = c.endCov r := by
  rw [Cyl.endCov, weight_scale p, Cyl.wave, r.scale_mom, Bichar.wav_smul _ _ p.le,
    smul_smul, mul_inv_rev, inv_mul_cancel_right₀ p.ne']
  rfl

/-! ### Causality -/

lemma vel_causal (h : c.IsRay r) (g : c.Good k M) (ht : t ∈ Icc r.a r.b) :
    c.lor.causal (r.pos t) (c.vel r t) :=
  Bichar.tang_causal (g.sliced (h.maps ht)) (h.mom_ne _ ht)

section

variable [Lor.PathCalc]

lemma causalOn (h : c.IsRay r) (g : c.Good k M) :
    c.lor.CausalOn r.pos (Icc r.a r.b) :=
  .of_hasVelWithinAt fun _ ht =>
    ⟨_, hasVelWithinAt_flat_iff.mpr (h.deriv_pos ht), vel_causal h g ht⟩

lemma causal (h : c.IsRay r) (g : c.Good k M) : c.Causal r.src r.dst :=
  (causalOn h g).causal h.le h.maps

lemma not_wall [Cyl.BarrierAPI] (h : c.Ends r) (g : c.Good k M) (o : c.Outflow)
    (ht : t ∈ Icc r.a r.b) : x (r.pos t) < c.w := by
  obtain e | n := eq_or_ne (r.pos t) r.dst
  · rw [e, h.dst]
    exact g.w_pos
  · exact g.causal_out o (causal (h.toIsRay.sub ht.1 ht.2 le_rfl) g) n

end

/-! ### Uniqueness as long as depth is positive -/

lemma sol (h : c.IsRay r) (g : c.Good k M) {I : Set ℝ} (sub : I ⊆ Ico r.a r.b)
    (p : ∀ t ∈ Ico r.a r.b, 0 < x (r.pos t)) :
    (Bichar.rays c.g).Sol r.f I := by
  have s := sub.trans Ico_subset_Icc_self
  intro t ht
  exact ⟨⟨g.regular (h.maps (s ht)) (p t (sub ht)), h.mom_ne t (s ht)⟩,
    (h.deriv t (s ht)).mono s⟩

lemma common (h : c.IsRay r) (g : c.Good k M) (h' : c.IsRay r')
    (p : ∀ t ∈ Ico r.a r.b, 0 < x (r.pos t)) (p' : ∀ t ∈ Ico r'.a r'.b, 0 < x (r'.pos t))
    (es : r.src = r'.src) (em : r.mom r.a = r'.mom r'.a) :
    EqOn r.f r'.f (Icc r.a (min r.b r'.b)) := by
  have a : r.a = r'.a := congrFun es 0
  have e : r.f r.a = r'.f r'.a := by
    unfold Ray.src at es
    rw [← r.phase, es, em, r'.phase]
  have ea : r.f r.a = r'.f r.a := e.trans (congrArg _ a.symm)
  intro t ht
  rcases ht.1.eq_or_lt with he | lt
  · exact he ▸ ea
  obtain ⟨l, l'⟩ := le_min_iff.mp ht.2
  have eq := (Bichar.good _).unique isPreconnected_Ico
    (sol h g (Ico_subset_Ico le_rfl l) p)
    (sol h' g (Ico_subset_Ico a.ge l') p')
    (left_mem_Ico.mpr lt) ea
  have left := (h.continuousOn t ⟨ht.1, l⟩).mono
    ((Ioo_subset_Icc_self (a := r.a)).trans (Icc_subset_Icc le_rfl l))
  have right := (h'.continuousOn t ⟨a.ge.trans ht.1, l'⟩).mono
    (Ioo_subset_Icc_self.trans (Icc_subset_Icc a.ge l'))
  have : (𝓝[Ioo r.a t] t).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsLT lt]; infer_instance
  exact tendsto_nhds_unique_of_eventuallyEq left right
    (eventually_mem_nhdsWithin.mono fun _ ht => eq ⟨ht.1.le, ht.2⟩)

lemma not_shorter (h : c.Ends r) (g : c.Good k M) (h' : c.Ends r')
    (es : r.src = r'.src) (em : r.mom r.a = r'.mom r'.a) :
    r'.b ≤ r.b := by
  by_contra! lt
  have d : r'.pos r.b = r.dst := by
    rw [Ray.dst, Ray.pos, Ray.pos, common h.toIsRay g h'.toIsRay h.positive h'.positive es em
      ⟨h.le, le_min le_rfl lt.le⟩]
  have a : r.a = r'.a := congrFun es 0
  exact (h'.positive r.b ⟨a.ge.trans h.le, lt⟩).ne' ((congrArg _ d).trans h.dst)

lemma unique (h : c.Ends r) (g : c.Good k M) (h' : c.Ends r')
    (es : r.src = r'.src) (em : r.mom r.a = r'.mom r'.a) :
    r.Same r' := by
  have l := not_shorter h' g h es.symm em.symm
  have eq := common h.toIsRay g h'.toIsRay h.positive h'.positive es em
  rw [min_eq_left l] at eq
  exact ⟨congrFun es 0, l.antisymm (not_shorter h g h' es em), eq⟩

public theorem provider [Lor.PathTheory] [Cyl.BarrierAPI] : Cyl.TravelAPI where
  causalOn := causalOn
  causal := causal
  scale h _ := scale h
  endsScale h _ := endsScale h
  winnerScale h _ p := ⟨endsScale h.toEnds p, h.src, h.not_chron⟩
  wave_scale _ _ p _ := Bichar.wav_smul _ _ p.le
  weight_scale _ _ := weight_scale
  endCov_scale _ _ := endCov_scale
  vel_causal := vel_causal
  vel_null h g ht := Bichar.tang_null (g.sliced (h.maps ht)) (h.mom_ne _ ht)
  wav h g ht := Bichar.wav_spec (g.sliced (h.maps ht)) (h.mom_ne _ ht)
  wave_vel h g ht :=
    have s := g.sliced (h.maps ht)
    have n := h.mom_ne _ ht
    ⟨_, Bichar.aff_neg s n, Bichar.lower_tang s n⟩
  common := common
  unique := unique
  not_wall := not_wall

end Travel
end

/-!
## Endpoint variation for rays by short-circuiting a small segment

If the destination moves with velocity $v$ pairing strictly positively
against the final wave covector, then $v + C\dot r$ is timelike for large $C$.
Cut the ray at $b-Ct$: the displaced chord to the new endpoint is timelike
to first order, which suffices for chronology. Similarly for moving the source.
-/

section
namespace Variation

variable {c : Cyl} {k M : ℕ} {z v w : V 4} {p q : ℝ → V 4}

lemma move [Cyl.BarrierAPI] [Lor.PathTheory] (g : c.Good k M)
    (hz : z ∈ c.dom) (ep : p 0 = z) (eq : q 0 = z)
    (dp : HasDerivWithinAt p v (Ici 0) 0) (dq : HasDerivWithinAt q w (Ici 0) 0)
    (hv : c.lor.time z (w - v)) :
    ∀ᶠ h in 𝓝[>] 0, p h ∈ c.dom → q h ∈ c.dom → c.Chron (p h) (q h) := by
  have a := c.regular_ambient
  obtain ⟨B, nb, D, nd, s⟩ :=
    a.chron_displacement' (a.isOpen.mem_nhds (g.sub_ambient hz)) hv
  have tp := dp.mono Ioi_subset_Ici_self
  have tq := dq.mono Ioi_subset_Ici_self
  have t := (hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp (tq.sub tp)
  filter_upwards [tp.continuousWithinAt (by rwa [ep] : B ∈ 𝓝 (p 0)),
    tq.continuousWithinAt (by rwa [eq] : B ∈ 𝓝 (q 0)),
    self_mem_nhdsWithin, t nd] with h bp bq pos slope
  intro hp hq
  refine (g.chron_ambient hp hq).mp (s _ bp _ bq _ (inv_pos.mpr pos) ?_)
  change h⁻¹ • (q h - p h) ∈ D
  simpa only [mem_preimage, slope_def_module, sub_zero, Pi.sub_apply, ep, eq, sub_self] using slope

variable [Cyl.TravelAPI] {r : Ray} {t : ℝ}

lemma large (h : c.IsRay r) (g : c.Good k M) (ht : t ∈ Icc r.a r.b)
    (p : 0 < c.wave r t ⬝ᵥ v) :
    ∃ C : ℝ, 0 < C ∧ c.lor.time (r.pos t) (v + C • c.vel r t) := by
  let G := c.g (r.pos t)
  let w := c.vel r t
  have neg : bil G v w < 0 := by
    obtain ⟨μ, m, e⟩ := h.wave_vel g ht
    rw [e, smul_dotProduct, dotProduct_comm] at p
    exact lt_of_not_ge fun ge => p.not_ge (mul_nonpos_of_nonpos_of_nonneg m.le ge)
  obtain ⟨C, pos, ct, u⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((eventually_gt_atTop (-v 0)).and (eventually_gt_atTop (bil G v v / -bil G v w)))).exists
  refine ⟨C, pos, ?_, ?_⟩
  · change bil G (v + C • w) (v + C • w) < 0
    have wn : bil G w w = 0 := h.vel_null g ht
    simp only [bil_add_left, bil_add_right, bil_smul_left, bil_smul_right, wn, mul_zero,
      bil_comm (show G.IsSymm from (g.sliced (h.maps ht)).isSymm) w v]
    rw [div_lt_iff₀ (neg_pos.mpr neg)] at u
    linarith only [u, mul_neg_of_pos_of_neg pos neg]
  · rw [Pi.add_apply, Pi.smul_apply, c.vel_zero, smul_eq_mul, mul_one]
    exact neg_lt_iff_pos_add'.mp ct

omit [Cyl.TravelAPI] in
lemma cut (h : c.IsRay r) (lt : r.a < r.b) {C : ℝ}
    (side : t = r.a ∧ 0 ≤ C ∨ t = r.b ∧ C ≤ 0) :
    ∃ f : ℝ → ℝ, (r.pos ∘ f) 0 = r.pos t ∧
      HasDerivWithinAt (r.pos ∘ f) (C • c.vel r t) (Ici 0) 0 ∧
      ∀ᶠ u in 𝓝[>] 0, f u ∈ Icc r.a r.b := by
  let f (u : ℝ) := t + C * u
  have df : HasDerivAt f C 0 := by
    simpa only [mul_one] using ((hasDerivAt_id' (0 : ℝ)).const_mul C).const_add t
  have e : f 0 = t := by simp [f]
  have tf : Tendsto f (𝓝[≥] 0) (𝓝 t) := by
    rw [← e]
    exact df.continuousAt.continuousWithinAt
  have m : ∀ᶠ u in 𝓝[≥] 0, f u ∈ Icc r.a r.b := by
    rcases side with ⟨rfl, p⟩ | ⟨rfl, p⟩
    · filter_upwards [self_mem_nhdsWithin, tf (ge_mem_nhds lt)] with u hu ub
        using ⟨le_add_of_nonneg_right (mul_nonneg p hu), ub⟩
    · filter_upwards [self_mem_nhdsWithin, tf (le_mem_nhds lt)] with u hu lb
        using ⟨lb, add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg p hu)⟩
  refine ⟨f, congrArg r.pos e, ?_, m.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)⟩
  have ht : t ∈ Icc r.a r.b := side.elim (fun a => a.1.symm ▸ h.left) (fun b => b.1.symm ▸ h.right)
  exact ((h.deriv_pos ht).scomp_of_eq _ df.hasDerivWithinAt
    (mapsTo_preimage f _) e.symm).mono_of_mem_nhdsWithin m

public theorem provider [Lor.PathTheory] [Cyl.BarrierAPI] : Cyl.VariationAPI where
  vary_src {c _ _ r v _} h g lt e d n := by
    obtain ⟨C, p, hv⟩ := large h g h.left (v := -v) (by rw [dotProduct_neg]; exact neg_pos.mpr n)
    obtain ⟨f, eq, df, m⟩ := cut h lt (.inl ⟨rfl, p.le⟩)
    have step := move g h.src_mem e eq d df (by rw [sub_eq_neg_add]; exact hv)
    filter_upwards [m, step] with u hu s
    intro hp
    exact g.pushUp.left (s hp (h.maps hu)) ((h.sub hu.1 hu.2 le_rfl).causal g)
  vary_dst h g lt e d n := by
    obtain ⟨C, p, hv⟩ := large h g h.right n
    obtain ⟨f, eq, df, m⟩ := cut h lt (.inr ⟨rfl, neg_nonpos.mpr p.le⟩)
    have step := move g h.dst_mem eq e df d (by rw [neg_smul, sub_neg_eq_add]; exact hv)
    filter_upwards [m, step] with u hu s
    intro hp
    exact g.pushUp.right ((h.sub le_rfl hu.1 hu.2).causal g) (s (h.maps hu) hp)

end Variation
end

/-!
## Compactness of rays

On compact time intervals we have uniform bounds after normalizing the
initial momentum. For momentum this uses homogeneity and Gronwall; the
limit solves the equations even at endpoints by first-order estimates.
-/

namespace Compact

open scoped NNReal
open SmoothBranching.Bichar Shoot

variable {ι : Type} {l : Filter ι} {u : Ultrafilter ι}

/-! ### Limits of derivatives on varying intervals -/

def cl (a b s : ℝ) : ℝ := max a (min b s)

variable {a b d s t : ℝ}

lemma cl_mem (ab : a ≤ b) (s : ℝ) : cl a b s ∈ Icc a b :=
  ⟨le_max_left .., max_le ab (min_le_left ..)⟩

lemma cl_eq (hs : s ∈ Icc a b) : cl a b s = s := by
  rw [cl, min_eq_right hs.2, max_eq_right hs.1]

lemma cl_tendsto {as bs ts : ι → ℝ} (ha : Tendsto as l (𝓝 a)) (hb : Tendsto bs l (𝓝 b))
    (ht : Tendsto ts l (𝓝 t)) (mt : t ∈ Icc a b) :
    Tendsto (fun i => cl (as i) (bs i) (ts i)) l (𝓝 t) := by
  rw [← cl_eq mt]
  exact ha.max (hb.min ht)

lemma deriv_limit [l.NeBot] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {gs vs : ι → ℝ → E} {g : ℝ → E} {v : E}
    {as bs : ι → ℝ} (ha : Tendsto as l (𝓝 a)) (hb : Tendsto bs l (𝓝 b)) (ht : t ∈ Icc a b)
    (der : ∀ᶠ i in l, as i ≤ bs i ∧ ∀ r ∈ Icc (as i) (bs i),
      HasDerivWithinAt (gs i) (vs i r) (Icc (as i) (bs i)) r)
    (tg : ∀ s ∈ Icc a b, Tendsto (fun i => gs i (cl (as i) (bs i) s)) l (𝓝 (g s)))
    (tv : Tendsto (fun p => vs p.1 (cl (as p.1) (bs p.1) p.2)) (l ×ˢ 𝓝 t) (𝓝 v)) :
    HasDerivWithinAt g v (Icc a b) t := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨P, ev, Q, nh, est⟩ := eventually_prod_iff.mp (tv.eventually (Metric.ball_mem_nhds v hε))
  obtain ⟨δ, hδ, ball⟩ := Metric.mem_nhds_iff.mp nh
  have bt := Metric.mem_ball_self (x := t) hδ
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds bt)]
    with s hs bs'
  rw [sub_smul, sub_sub_sub_comm]
  have ts := cl_tendsto ha hb tendsto_const_nhds hs
  have tt := cl_tendsto ha hb tendsto_const_nhds ht
  apply le_of_tendsto_of_tendsto
    (((tg s hs).sub (ts.smul_const v)).sub ((tg t ht).sub (tt.smul_const v))).norm
    ((ts.sub tt).norm.const_mul ε)
  filter_upwards [der, ev, ts.eventually (Metric.isOpen_ball.mem_nhds bs'),
    tt.eventually (Metric.isOpen_ball.mem_nhds bt)] with i d p bs'' bt'
  have cv := (convex_Icc (as i) (bs i)).inter (convex_ball t δ)
  refine cv.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r => gs i r - r • v) (f' := fun r => vs i r - v)
    ?_ ?_ ⟨cl_mem d.1 _, bt'⟩ ⟨cl_mem d.1 _, bs''⟩
  · intro r m
    exact ((d.2 r m.1).mono inter_subset_left).sub
      (((hasDerivAt_id' r).smul_const v).congr_deriv (one_smul ℝ v)).hasDerivWithinAt
  · intro r m
    have h : dist (vs i (cl (as i) (bs i) r)) v < ε := est p (ball m.2)
    rw [cl_eq m.1, dist_eq_norm] at h
    exact h.le

/-! ### The vector field -/

variable {c : Cyl} {k M : ℕ} {z : V 4} {p : V 3} {r : Ray}
  {cs : ι → Cyl} {rs : ι → Ray}

def VF (c : Cyl) (z : V 4) (p : V 3) : Phase :=
  (Bichar.vel (c.g z) p, force c.g z p)

lemma vf_jet (h : c.Good k M) (hz : z ∈ c.dom) (hp : p ≠ 0) :
    VF c z p = jetField (Scri.gw c.g z) p :=
  Prod.ext rfl (jetForce_eq ((h.smooth _ hz).base.differentiableAt one_ne_zero)
    (h.sliced hz) hp).symm

lemma vf_tends {zs : ι → V 4} {ps : ι → V 3} (h : Cyl.Tends k M l cs c)
    (hz : z ∈ c.dom) (hp : p ≠ 0) (tz : Tendsto zs l (𝓝 z)) (tp : Tendsto ps l (𝓝 p))
    (ev : ∀ᶠ i in l, zs i ∈ (cs i).dom) :
    Tendsto (fun i => VF (cs i) (zs i) (ps i)) l (𝓝 (VF c z p)) := by
  have cd := cd_jetField (k := 0) (j := Scri.gw c.g z) (h.limit.sliced hz) hp
  have tj := h.gw hz tz (ev.mono fun _ m => m.2.1)
  rw [vf_jet h.limit hz hp]
  refine (cd.continuousAt.tendsto.comp (tj.prodMk_nhds tp)).congr' ?_
  filter_upwards [h.eventually, ev, tp.eventually (compl_singleton_mem_nhds hp)] with i g m n
  exact (vf_jet g m n).symm

def Bounded (K : ℝ) (c : Cyl) (a b : ℝ) : Prop :=
  ∀ z ∈ c.dom, z 0 ∈ Icc a b → ∀ p, ‖p‖ = 1 → ‖VF c z p‖ ≤ K

lemma bounded {as bs : ι → ℝ} (h : Cyl.Tends k M l cs c)
    (ha : Tendsto as l (𝓝 a)) (hb : Tendsto bs l (𝓝 b)) (ma : a ∈ c.times) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in l, Bounded K (cs i) (as i) (bs i) := by
  apply bd_ultra
  intro u tK ti
  refine ev_all fun zs => u.eventually_imp.mpr fun mz => u.eventually_imp.mpr fun mt =>
    ev_all fun ps => u.eventually_imp.mpr fun mp => ?_
  obtain ⟨z, hz, _, tz⟩ := (h.reindex ti).slab (ha.comp ti) (hb.comp ti) ma mz mt
  have ev : ∀ᶠ j in u, ps j ∈ Metric.sphere 0 1 :=
    mp.mono fun _ m => Metric.mem_sphere.mpr ((dist_zero_right _).trans m)
  obtain ⟨p, hp, tp⟩ := compact_lim (isCompact_sphere ..) ev
  have ne : p ≠ 0 := by rintro rfl; simp at hp
  have tv := (vf_tends (h.reindex ti) hz ne tz tp mz).norm
  obtain ⟨C, hc⟩ := exists_gt ‖VF c z p‖
  filter_upwards [tv.eventually (ge_mem_nhds hc), tK.eventually (eventually_ge_atTop C)]
    with i l g using l.trans g

variable {K : ℝ}

lemma vf_bound (h : Bounded K c a b) (hz : z ∈ c.dom) (ht : z 0 ∈ Icc a b) (hp : p ≠ 0) :
    ‖(VF c z p).1‖ ≤ K ∧ ‖(VF c z p).2‖ ≤ K * ‖p‖ := by
  have pos := norm_pos_iff.mpr hp
  have inv := inv_pos.mpr pos
  have q : ‖‖p‖⁻¹ • p‖ = 1 := by rw [norm_smul_of_nonneg inv.le, inv_mul_cancel₀ pos.ne']
  have l := max_le_iff.mp (h _ hz ht _ q)
  change ‖Bichar.vel _ _‖ ≤ _ ∧ ‖force _ _ _‖ ≤ _ at l
  rw [vel_smul _ _ inv, force_smul _ _ _ inv.le, norm_smul_of_nonneg inv.le,
    inv_mul_le_iff₀ pos, mul_comm ‖p‖] at l
  exact l

/-! ### Growth estimates -/

lemma growth (e : c.IsRay r) (h : Bounded K c r.a r.b) (hK : 0 < K)
    (hs : s ∈ Icc r.a r.b) (ht : t ∈ Icc r.a r.b) :
    ‖r.mom t‖ ≤ ‖r.mom s‖ * Real.exp (K * (r.b - r.a)) := by
  have sub : uIcc s t ⊆ Icc r.a r.b := uIcc_subset_Icc hs ht
  have l : |t - s| ≤ r.b - r.a :=
    abs_sub_le_iff.mpr ⟨sub_le_sub ht.2 hs.1, sub_le_sub hs.2 ht.1⟩
  rw [← gronwallBound_ε0]
  refine le_trans ?_ (gronwallBound_mono (norm_nonneg _) le_rfl hK.le l)
  apply norm_le_gronwall (fun u hu => (e.deriv_mom (sub hu)).mono sub) le_rfl
  intro u hu
  rw [add_zero]
  have m := sub hu
  exact (vf_bound h (e.maps m) m (e.mom_ne _ m)).2

structure Uniform (L H C : ℝ) (r : Ray) : Prop where
  bound : ∀ t ∈ Icc r.a r.b, ‖r.mom t‖ ∈ Icc L H
  lip : ∀ s ∈ Icc r.a r.b, ∀ t ∈ Icc r.a r.b, dist (r.f s) (r.f t) ≤ C * dist s t

lemma uniform (e : c.IsRay r) (h : Bounded K c r.a r.b) (hK : 0 < K) {L H : ℝ}
    (hl : L ≤ ‖r.mom r.a‖ / Real.exp (K * (r.b - r.a)))
    (hh : ‖r.mom r.a‖ * Real.exp (K * (r.b - r.a)) ≤ H) :
    Uniform L H (max K (K * H)) r := by
  have up {t : ℝ} (ht : t ∈ Icc r.a r.b) := (growth e h hK e.left ht).trans hh
  refine ⟨fun t ht => ⟨hl.trans ((div_le_iff₀ (Real.exp_pos _)).mpr
    (growth e h hK ht e.left)), up ht⟩, ?_⟩
  intro s hs t ht
  rw [dist_eq_norm, dist_eq_norm]
  refine (convex_Icc ..).norm_image_sub_le_of_norm_hasDerivWithin_le e.deriv ?_ ht hs
  intro u hu
  have b := vf_bound h (e.maps hu) hu (e.mom_ne _ hu)
  exact max_le_max b.1 (b.2.trans (mul_le_mul_of_nonneg_left (up hu) hK.le))

section
variable (h : Cyl.Tends k M u cs c)
  (ha : Tendsto (fun i => (rs i).a) u (𝓝 a))
  (hb : Tendsto (fun i => (rs i).b) u (𝓝 b))
  (ma : a ∈ c.times)
  (ev : ∀ᶠ i in u, (cs i).IsRay (rs i))

include h ha hb ma ev in
lemma ev_uniform (hd : 0 < d) (td : Tendsto (fun i => rad ((rs i).mom (rs i).a)) u (𝓝 d)) :
    ∃ L H C : ℝ, 0 < L ∧ ∀ᶠ i in u, Uniform L H C (rs i) := by
  obtain ⟨K, hK, bk⟩ := bounded h ha hb ma
  obtain ⟨D, dD⟩ := exists_gt d
  obtain ⟨p, _, tp⟩ := compact_lim (x := fun i => (rs i).mom (rs i).a)
    (isCompact_rad_le D) (td.eventually (ge_mem_nhds dD))
  have rp := tendsto_nhds_unique ((continuous_rad.tendsto p).comp tp) td
  have pos := norm_pos_iff.mpr (rad_pos_iff.mp (rp.symm ▸ hd))
  obtain ⟨L, hL, hL'⟩ := exists_between (div_pos pos (Real.exp_pos (K * (b - a))))
  obtain ⟨H, hH⟩ := exists_gt (‖p‖ * Real.exp (K * (b - a)))
  have te := ((hb.sub ha).const_mul K).rexp
  refine ⟨L, H, max K (K * H), hL, ?_⟩
  filter_upwards [ev, bk, (tp.norm.div te (Real.exp_ne_zero _)).eventually (le_mem_nhds hL'),
    (tp.norm.mul te).eventually (ge_mem_nhds hH)] with i e k l g using uniform e k hK l g

/-! ### Taking a limit -/

variable {L H C : ℝ}

include ev in
lemma pointwise (hl : 0 < L) (unif : ∀ᶠ i in u, Uniform L H C (rs i)) (s : ℝ) :
    ∃ y : Phase, Tendsto (fun i => (rs i).f (cl (rs i).a (rs i).b s)) u (𝓝 y) ∧ y.2 ≠ 0 := by
  have k : IsCompact {p : V 3 | ‖p‖ ∈ Icc L H} :=
    (isCompact_closedBall 0 H).of_isClosed_subset
      (isClosed_Icc.preimage continuous_norm) (fun _ m => mem_closedBall_zero_iff.mpr m.2)
  obtain ⟨y, m, ty⟩ := compact_lim (u := u) (x := fun i => (rs i).f (cl (rs i).a (rs i).b s))
    ((isCompact_rad_le 2).prod k) (by
      filter_upwards [ev, unif] with i e v
      have t := cl_mem e.le s
      have hx := (e.maps t).2.1
      rw [Ray.pos, x_tx] at hx
      exact ⟨sub_nonneg.mp hx, v.bound _ t⟩)
  exact ⟨y, ty, norm_pos_iff.mp (hl.trans_le m.2.1)⟩

lemma tendsto_pair {ts : ι → ℝ} {ps : ι → V 3}
    (tt : Tendsto ts l (𝓝 t)) (tp : Tendsto ps l (𝓝 p)) :
    Tendsto (fun i => tx (ts i) (ps i)) l (𝓝 (tx t p)) :=
  ((txCLE 3).continuous.tendsto _).comp (tt.prodMk_nhds tp)

lemma vary {ts ss : ι → ℝ} {y : Phase} (t₁ : Tendsto ts l (𝓝 t)) (t₂ : Tendsto ss l (𝓝 t))
    (ev : ∀ᶠ i in l, Uniform L H C (rs i) ∧ ts i ∈ Icc (rs i).a (rs i).b ∧
      ss i ∈ Icc (rs i).a (rs i).b)
    (ty : Tendsto (fun i => (rs i).f (ts i)) l (𝓝 y)) :
    Tendsto (fun i => (rs i).f (ss i)) l (𝓝 y) :=
  ty.congr_dist <| squeeze_zero' (.of_forall fun _ => dist_nonneg)
    (ev.mono fun i m => m.1.lip _ m.2.1 _ m.2.2) (by simpa using (t₁.dist t₂).const_mul C)

include h ha hb ma ev in
lemma ray_ultra (hd : 0 < d) (td : Tendsto (fun i => rad ((rs i).mom (rs i).a)) u (𝓝 d)) :
    ∃ ray, c.IsRay ray ∧ ray.a = a ∧ ray.b = b ∧ Ray.Tends u rs ray := by
  obtain ⟨L, H, C, hl, unif⟩ := ev_uniform h ha hb ma ev hd td
  choose f tf ne using pointwise ev hl unif
  let r : Ray := ⟨a, b, f⟩
  have ab := le_of_tendsto_of_tendsto ha hb (ev.mono fun _ e => e.le)
  have maps : MapsTo r.pos (Icc a b) c.dom := by
    intro t ht
    exact h.mem_dom (h.limit.up ht.1 ma)
      (tendsto_pair (cl_tendsto ha hb tendsto_const_nhds ht) (tf t).fst_nhds)
      (ev.mono fun _ e => e.maps (cl_mem e.le _))
  refine ⟨r, ⟨ab, maps, fun t _ => ne t, ?_⟩, rfl, rfl, ha, hb, ?_⟩
  · intro t ht
    refine deriv_limit (vs := fun i s => field (cs i).g (s, (rs i).f s)) ha hb ht
      (ev.mono fun _ e => ⟨e.le, e.deriv⟩) (fun s _ => tf s) ?_
    let v := u.toFilter ×ˢ 𝓝 t
    have i : Tendsto Prod.fst v u := tendsto_fst
    have t₁ := (cl_tendsto ha hb tendsto_const_nhds ht).comp i
    have t₂ := cl_tendsto (ha.comp i) (hb.comp i) tendsto_snd ht
    have ty := vary (rs := rs ∘ Prod.fst) t₁ t₂
      ((i.eventually (unif.and ev)).mono fun _ m =>
        ⟨m.1, cl_mem m.2.le _, cl_mem m.2.le _⟩) ((tf t).comp i)
    exact vf_tends (h.reindex i) (maps ht) (ne t) (tendsto_pair t₂ ty.fst_nhds) ty.snd_nhds
      ((i.eventually ev).mono fun _ e => e.maps (cl_mem e.le _))
  · intro ts t tt mt
    have ht : t ∈ Icc a b :=
      ⟨le_of_tendsto_of_tendsto ha tt (mt.mono fun _ m => m.1),
       le_of_tendsto_of_tendsto tt hb (mt.mono fun _ m => m.2)⟩
    exact vary (cl_tendsto ha hb tendsto_const_nhds ht) tt
      ((unif.and (ev.and mt)).mono fun _ m => ⟨m.1, cl_mem m.2.1.le _, m.2.2⟩) (tf t)

end

section
open SmoothBranching.Extensions

/-! ### Continuity of ray evaluations -/

variable {ts : ι → ℝ} (h : Cyl.Tends k M l cs c)
include h

section

variable (e : c.IsRay r) (tr : Ray.Tends l rs r)
  (ht : t ∈ Icc r.a r.b) (tt : Tendsto ts l (𝓝 t))
  (ev : ∀ᶠ i in l, (cs i).IsRay (rs i) ∧ ts i ∈ Icc (rs i).a (rs i).b)
include e tr ht tt ev

lemma data :
    Tendsto (fun i => ((cs i).g ((rs i).pos (ts i)), (rs i).mom (ts i))) l
      (𝓝 (c.g (r.pos t), r.mom t)) := by
  have m := ev.mono fun _ w => w.2
  exact (h.metric_limit (e.maps ht) (tr.pos tt m)
    (ev.mono fun _ w => (w.1.maps w.2).2.1)).prodMk_nhds (tr.f tt m).snd_nhds

lemma wave : Tendsto (fun i => (cs i).wave (rs i) (ts i)) l (𝓝 (c.wave r t)) := by
  have cd := (cd_wav (n := 0) (h.limit.sliced (e.maps ht)) (e.mom_ne _ ht))
  have hh := cd.continuousAt.tendsto.comp (data h e tr ht tt ev)
  exact hh

lemma vel : Tendsto (fun i => (cs i).vel (rs i) (ts i)) l (𝓝 (c.vel r t)) := by
  have cd := (cd_tang (n := 0) (h.limit.sliced (e.maps ht)) (e.mom_ne _ ht))
  have hh := cd.continuousAt.tendsto.comp (data h e tr ht tt ev)
  exact hh

end

variable (e : c.Ends r) (tr : Ray.Tends l rs r)
  (ev : ∀ᶠ i in l, (cs i).IsRay (rs i))
include e tr ev

lemma endWave : Tendsto (fun i => (cs i).wave (rs i) (rs i).b) l (𝓝 (c.wave r r.b)) :=
  wave h e.toIsRay tr e.right tr.b (ev.mono fun _ w => ⟨w, w.right⟩)

lemma weight : Tendsto (fun i => (cs i).weight (rs i)) l (𝓝 (c.weight r)) :=
  (endWave h e tr ev).dotProduct (h.gen e.dst_mem e.dst (tr.dst (ev.mono fun _ w => w.le))
    (ev.mono fun _ w => w.dst_mem.2.1))

lemma endCov [Cyl.TransverseAPI] :
    Tendsto (fun i => (cs i).endCov (rs i)) l (𝓝 (c.endCov r)) :=
  ((weight h e tr ev).inv₀ (e.weight_pos h.limit).ne').smul (endWave h e tr ev)

end

public theorem provider [Cyl.TransverseAPI] : Cyl.CompactAPI where
  ray_ultra := ray_ultra
  wave := wave
  vel := vel
  weight := weight
  endCov h e tr ev := endCov h e tr ev

end Compact

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Arrival
