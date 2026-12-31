module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Cord.Persistence
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Aj.Adjust
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear

/-!
# Local kick by first variation
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Cord

set_option autoImplicit false
noncomputable section

open SmoothBranching SmoothBranching.Extensions

open _root_.Set _root_.Filter SmoothBranching.Geometry SmoothBranching.Graph SmoothBranching.Bichar SmoothBranching.World
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise

/-!
A negative first variation profile for barrier displacement.
-/

section

abbrev X := ℝ × V 3
abbrev Height := X → ℝ

def down (h : Sheet) (L : Height) (ε : ℝ) : RadGraph :=
  ⟨fun q => h.extGraph.r q - ε * L q⟩

def push (L : Height) (q : X) : Jet :=
  (0, -L q, -fderiv ℝ L q)

def response (g : Met) (h : Sheet) (L : Height) (q : X) : ℝ :=
  fderiv ℝ (speed g) (h.extGraph.jet q) (push L q)

/-- Displacement profile: first variation strictly negative,
and the displacement at the back much larger than at 0. -/
structure Wind (g : Met) (h : Sheet) (D : ℝ) (L : Height) : Prop where
  cd : ContDiff ℝ 1 L
  low (x) : rad x = 1 → L (0, x) ≤ 1
  high (x) : rad x = 1 → 2 ≤ L (0-D, x)
  neg {q : X} : q.1 ∈ Icc (0-D) 0 → rad q.2 = 1 → response g h L q < 0

variable {g : Met} {h : Sheet} {L : Height} {k : ℕ} {q : X}

lemma ext_cd (f : h.Front g) : ContDiff ℝ 1 h.extGraph.r :=
  (f.toValid.reg.cd_ext (by decide)).of_le (by decide)

lemma down_cd (f : h.Front g) (cd : ContDiff ℝ 1 L) (ε : ℝ) :
    ContDiff ℝ 1 (down h L ε).r :=
  (ext_cd f).sub (contDiff_const.mul cd)

lemma continuous_push (cd : ContDiff ℝ 1 L) : Continuous (push L) :=
  continuous_const.prodMk (cd.continuous.neg.prodMk
    (cd.continuous_fderiv one_ne_zero).neg)

lemma down_jet (f : h.Front g) (cd : ContDiff ℝ 1 L) (ε : ℝ) (q : X) :
    (down h L ε).jet q = h.extGraph.jet q + ε • push L q := by
  rw [push, RadGraph.jet, RadGraph.jet, Prod.smul_mk, smul_zero, Prod.smul_mk,
    smul_neg, smul_neg, Prod.mk_add_mk, add_zero, Prod.mk_add_mk,
    ← sub_eq_add_neg, ← sub_eq_add_neg]
  have dr := (ext_cd f).differentiable one_ne_zero q
  have dL := cd.differentiable one_ne_zero q
  exact Prod.ext rfl (Prod.ext rfl
    (dr.hasFDerivAt.sub (dL.hasFDerivAt.const_mul ε)).fderiv)

lemma Station.radius (s : Station k g h) (hx : rad q.2 = 1) :
    h.extGraph.r q ∈ Ioo rim stop := by
  rw [Sheet.ext_radius hx]; exact s.edge.bounds ..

lemma Station.pos (s : Station k g h) (hx : rad q.2 = 1) :
    0 < h.extGraph.r q :=
  rim_pos.trans (s.radius hx).1

lemma nz {x : V 3} (hx : rad x = 1) : x ≠ 0 :=
  rad_pos_iff.mp (hx.symm ▸ zero_lt_one)

end

/-!
Design the first variation profile. Use the bead barriers of the
strict station, and multiply their displacement by a time-dependent
factor decreasing sufficiently slowly that strictness remains.
-/

section

variable [SpeedAPI] {k : ℕ} {g : Met} {h : Sheet}
  (s : Station k g h)
  {L : Height} {q : X}

include s

private lemma nice_speed (hx : rad q.2 = 1) :
    ContDiffAt ℝ 1 (speed g) (h.extGraph.jet q) :=
  speed_cd (by decide) (nz hx) (s.pos hx)
    ((s.nice.cd.of_le (by decide)).contDiffAt) (s.nice.sliced _) _

private lemma variation (hx : rad q.2 = 1) :
    response g h L q = -fderiv ℝ L q (1, angular g (h.extGraph.jet q)) +
      alpha g (h.extGraph.jet q) * L q := by
  refine (fderiv_speed (s.pos hx) (s.nice.sliced _)
    ((nice_speed s hx).differentiableAt one_ne_zero) _ _).trans ?_
  rw [neg_apply, mul_neg, sub_neg_eq_add]
  rfl

private def scale (a b : ℝ) (L : Height) (q : X) : ℝ := (a - b * q.1) * L q

private lemma variation_scale (hx : rad q.2 = 1) (a b : ℝ) (cd : ContDiff ℝ 1 L) :
    response g h (scale a b L) q = (a - b * q.1) * response g h L q + b * L q := by
  rw [variation s hx, variation s hx, scale]
  have d := ((((hasFDerivAt_id (𝕜 := ℝ) q).fst.const_mul b).const_sub a).mul
    (cd.differentiable one_ne_zero q).hasFDerivAt)
  change HasFDerivAt (scale a b L) _ _ at d
  rw [d.fderiv, add_apply]
  change -((a - b * q.1) * fderiv ℝ L q (1, angular g (h.extGraph.jet q)) +
    L q * -(b * 1)) + _ = _
  ring

variable [Sheet.BridgeAPI]

private lemma from_slope (cd : ContDiff ℝ 1 L) (hx : rad q.2 = 1) {c : ℝ}
    (bound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), speed g ((down h L ε).jet q) ≤ c * ε) :
    response g h L q ≤ c := by
  refine le_of_tendsto ((nice_speed s hx).tendsCAt.tendsto_slope
      tendsto_const_nhds tendsto_const_nhds (t := id)
      (tendsto_id.mono_right (nhdsGT_le_nhdsNE _))) ?_
  filter_upwards [bound, self_mem_nhdsWithin] with ε hε (pos : 0 < ε)
  rw [s.front.null _ hx, id_eq, sub_zero, smul_eq_mul, inv_mul_le_iff₀ pos, ← down_jet s.front cd]
  exact hε.trans_eq (mul_comm ..)

theorem Station.wind : ∃ D ≥ (1 : ℝ), ∃ W, Wind g h D W := by
  obtain ⟨P, period⟩ := s.period
  obtain ⟨L, cd, per, pos, c, neg, bound⟩ :=
    (s.front.beads period (.inl rfl) s.strict.decay_m).slope
  obtain ⟨m, hm, lo⟩ := Aj.cyl_min period.pos
    (fun _ _ => cd.continuous.continuousAt) per (fun _ _ => pos _)
  obtain ⟨a, ha, hi⟩ := Aj.cyl_min period.pos
    (fun _ _ => cd.continuous.continuousAt.inv₀ (pos _).ne')
    (per.comp (·⁻¹)) (fun _ _ => inv_pos.mpr (pos _))
  have small {q : X} (hx : rad q.2 = 1) : a * L q ≤ 1 :=
    (le_div_iff₀ (pos q)).mp ((hi _ hx).trans_eq (one_div _).symm)
  obtain ⟨z, hz, nz⟩ := exists_between (mul_pos ha (neg_pos.mpr neg))
  let b := z * a
  have hb : 0 < b := mul_pos hz ha
  let D := max 1 (2 / m / b)
  have span : 2 / m ≤ b * D := (div_le_iff₀' hb).mp (le_max_right ..)
  refine ⟨D, le_max_left .., scale a b L, ?_, ?_, ?_, ?_⟩
  · exact (contDiff_const.sub (contDiff_const.mul contDiff_fst)).mul cd
  · intro x hx
    simpa only [scale, mul_zero, sub_zero] using small (q := (0, x)) hx
  · intro x hx
    have low : 2 / m ≤ a - b * (0-D) := span.trans (by
      rw [zero_sub, mul_neg, sub_neg_eq_add]
      exact le_add_of_nonneg_left ha.le)
    exact ((div_le_iff₀ hm).mp le_rfl).trans
      (mul_le_mul low (lo _ hx) hm.le
        ((div_nonneg (by norm_num) hm.le).trans low))
  · intro q ht hx
    have lead : (a - b * q.1) * response g h L q ≤ a * c := by
      have low : a ≤ a - b * q.1 :=
        (sub_zero a).symm.trans_le (sub_le_sub_left
          (mul_nonpos_of_nonneg_of_nonpos hb.le ht.2) _)
      have r : response g h L q ≤ c := by
        refine from_slope s cd hx (bound.mono fun ε hε => ?_)
        have u := hε q hx
        simp only [one_mul] at u
        exact u
      exact (mul_le_mul_of_nonneg_left r (ha.le.trans low)).trans
        (mul_le_mul_of_nonpos_right low neg.le)
    have err : b * L q ≤ z := by
      rw [show b = z * a from rfl, mul_assoc]
      exact mul_le_of_le_one_right hz.le (small hx)
    rw [variation_scale s hx a b cd]
    apply (add_le_add lead err).trans_lt
    exact (add_lt_add_right nz _).trans_eq (by rw [mul_neg, add_neg_cancel])

end

/-!
Robustness of the first variation.

At a moving basepoint, displace the actual jet according to a fixed
profile; perturb the metric value at the displaced point by an
amount little-o of the scale of displacement. Scaled speed tends
to the unperturbed standard response.
-/

section

open SmoothBranching.Ultra

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

private abbrev Arg := Jet × Mat 4 4

/-- Speed, allowing an error in the value of the metric. -/
private def drift (g : Met) (p : Arg) : ℝ :=
  speedAt (g (place p.1.1 p.1.2.1) + p.2) p.1.1.2 p.1.2.1 p.1.2.2

private lemma drift_zero (g : Met) (j : Jet) : drift g (j, 0) = speed g j := by
  simp only [drift, speed, add_zero]

private lemma deriv_zero {g : Met} {j : Jet} (d : DifferentiableAt ℝ (drift g) (j, 0))
    (v : Jet) :
    fderiv ℝ (drift g) (j, 0) (v, 0) = fderiv ℝ (speed g) j v := by
  have lift := (hasFDerivAt_id (𝕜 := ℝ) j).prodMk (hasFDerivAt_const (0 : Mat 4 4) j)
  rw [← funext (drift_zero g)]
  exact (DFunLike.congr_fun (d.hasFDerivAt.comp j lift).fderiv v).symm

variable [SpeedAPI] {k : ℕ} {g₀ : Met} {h₀ : Sheet}
  (s : Station k g₀ h₀)
  {q₀ : X} (unit₀ : rad q₀.2 = 1)
  {g : Hy Met} (metrics : TendsCOn 1 uf @g g₀ univ)

include s unit₀ metrics

private lemma tends_drift :
    TendsCAt 1 uf (fun _ => drift g) (drift g₀) (h₀.extGraph.jet q₀, 0) := by
  let j : Arg := (h₀.extGraph.jet q₀, 0)
  have c : ContDiffAt ℝ 1 (fun p : Arg => place p.1.1 p.1.2.1) j :=
    (place_cd (nz unit₀) _).comp j (contDiffAt_fst.fst.prodMk contDiffAt_fst.snd.fst)
  have a := (c.tendsCAt.andThen (metrics _ trivial)).add contDiffAt_snd.tendsCAt
  have b : Sliced (g₀ (place j.1.1 j.1.2.1) + j.2) := by
    rw [show j.2 = 0 from rfl, add_zero]
    exact s.nice.sliced _
  exact (a.prodMk ((contDiffAt_fst.fst.snd.prodMk contDiffAt_fst.snd).tendsCAt)).andThen
    (speedAt_cd (by decide) b (nz unit₀) (s.pos unit₀) _).tendsCAt

lemma blow [Sheet.BridgeAPI] {L : Height} (cd : ContDiff ℝ 1 L)
    {h : Hy Sheet} (front : Ev (h.Front g))
    (radii : TendsCOn 1 uf (fun _ => h.extGraph.r) h₀.extGraph.r univ)
    {q : Hy X} (near : Near (𝓝 q₀) q) (unit : Ev (rad q.2 = 1))
    {ε : Hy ℝ} (tiny : Near (𝓝[>] 0) ε)
    {g' : Hy Met} {z : Hy (Mat 4 4)} (small : Near (𝓝 0) z)
    (eqn : Ev (let p := place q ((down h L ε).r q)
               g p + ε • z = g' p)) :
    Near (𝓝 (response g₀ h₀ L q₀))
      (ε⁻¹ * speed g' ((down h L ε).jet q)) := by
  have push_lim := ((continuous_push cd).tendsto q₀).comp near
  have r := radii q₀ trivial
  have jet_lim : Tendsto (fun (_ : UIdx) => h.extGraph.jet q) uf (𝓝 (h₀.extGraph.jet q₀)) :=
    Tendsto.prodMk_nhds near ((r.tendsto_apply near).prodMk_nhds
      ((r.fderiv_right (m := 0) (by decide)).tendsto_apply near))
  have d := tends_drift s unit₀ metrics
  rw [response, ← deriv_zero (d.contDiffAt.differentiableAt one_ne_zero)]
  refine (d.tendsto_slope (jet_lim.prodMk_nhds tendsto_const_nhds)
    (push_lim.prodMk_nhds small)
    (Tendsto.mono_right tiny (nhdsGT_le_nhdsNE _))).congr' ?_
  filter_upwards [front, unit, eqn] with _ f u e
  dsimp only [Function.comp_apply]
  rw [drift_zero, f.null _ u, sub_zero, smul_eq_mul,
    Prod.smul_mk, Prod.mk_add_mk, zero_add, ← down_jet f cd]
  exact congrArg (fun m => ε⁻¹ * speedAt m q.2 ((down h L ε).r q)
    (fderiv ℝ (down h L ε).r q)) e

end

/-!
Strict-speed radial barrier: C¹ suffices.
-/

section

open SmoothBranching.RadGraph

variable [SpeedAPI] {g : Met}

private lemma temporal {I : Set ℝ} {b : RadGraph} (safe : Safe g) (reg : b.Reg 1 I)
    (neg : ∀ q : X, q.1 ∈ I → rad q.2 = 1 → speed g (b.jet q) < 0)
    {p : V 4} (t : p 0 ∈ I) (z : b.gap p = 0) :
    (Lor.ofSlice g).TemporalAt b.gap p := by
  refine ⟨(cdAt_iff_contDiffAt (flat 4) line).mpr (reg.cd_gap_zero t z), ?_⟩
  rw [show p = b.pt (base p) from (proj_eq z).symm]
  have u : rad (base p).2 = 1 := rad_angle _
  intro v causal ne
  rw [jac_mulVec]
  have sliced := safe.sliced (b.pt (base p))
  exact (mul_pos (neg_pos.mpr (neg (base p) t u)) (sliced.causal_pos causal ne)).trans_le
    ((speed_le_iff u (reg.pos t u)
      ((reg.cd t u).differentiableAt one_ne_zero) sliced).mp le_rfl v causal)

variable [Lor.PathTheory]

private lemma past {l r : ℝ} {b : RadGraph} (safe : Safe g) (reg : b.Reg 1 (Icc l r))
    (neg : ∀ q : X, q.1 ∈ Icc l r → rad q.2 = 1 → speed g (b.jet q) < 0)
    {x y} (c : Travel g x y) (tx : x 0 = l) (ty : y 0 = r) :
    b.gap y ≤ 0 → b.gap x ≤ 0 := by
  obtain ⟨p, cp, -, rfl, rfl⟩ := c
  refine Lor.chain_Icc_of_local (fun s t => b.gap (p t) ≤ 0 → b.gap (p s) ≤ 0)
    zero_lt_one (fun f g h => f (g h)) ?_
  intro t ht
  have time : p t 0 ∈ Icc l r := by
    have u (z) := (Lor.temporalOn_ofSlice (fun x _ => safe.sliced x) (p z) (mem_univ _)).wTimeAt
    rw [←tx, ←ty]
    exact ⟨cp.test_le _ ht.1 (Icc_subset_Icc le_rfl ht.2) (fun z _ => u z),
      cp.test_le _ ht.2 (Icc_subset_Icc ht.1 le_rfl) (fun z _ => u z)⟩
  have cont := cp.continuousOn t ht
  rcases lt_trichotomy (b.gap (p t)) 0 with neg' | z | pos
  · exact ⟨_, cont.eventually (reg.eventually_neg time neg'),
      fun s t le sub _ => (sub (left_mem_Icc.mpr le.le)).le⟩
  · have good : (Lor.ofSlice g).GoodOn univ :=
      Lor.goodOn_ofSlice (fun x _ => safe.sliced x) safe.cd.continuous.continuousOn
    have ev := (temporal safe reg neg time z).eventually good (mem_univ _)
    rw [nhdsWithin_univ] at ev
    exact ⟨_, (cont.eventually ev).and self_mem_nhdsWithin,
      fun s t le sub pre =>
        (cp.test_le _ le.le (fun _ h => (sub h).2)
          (fun _ h => (sub h).1.wTimeAt)).trans pre⟩
  · exact ⟨_, cont.eventually (reg.eventually_pos time pos),
      fun s t le sub pre => False.elim ((sub (right_mem_Icc.mpr le.le)).not_ge pre)⟩

lemma Wind.doubles {g₀ : Met} {h₀ : Sheet} {D : ℝ} {L : Height}
    (wind : Wind g₀ h₀ D L)
    {h : Sheet} (front : h.Front g) {ε err : ℝ} (pos : 0 < ε)
    (criterion : ∀ g', Close (Icc (0-D) 0) g g' err →
      ∀ q : X, q.1 ∈ Icc (0-D) 0 → rad q.2 = 1 →
        0 < (down h L ε).r q ∧ speed g' ((down h L ε).jet q) < 0) :
    Doubles g h 0 D ε err := by
  intro g' safe close x y travel tx ty pre
  have ok := criterion g' close
  have reg : (down h L ε).Reg 1 (Icc (0-D) 0) :=
    ⟨fun t u => (ok _ t u).1, fun _ _ => (down_cd front wind.cd ε).contDiffAt⟩
  have eqn (z) : (down h L ε).gap z = h.gap z + ε * L (z 0, angle (sp z)) := by
    rw [← Sheet.ext_gap, gap, gap, down]
    exact (show ∀ a b c : ℝ, a - (b-c) = a - b + c from
      fun a b c => by rw [← sub_neg_eq_add, sub_sub, ← sub_eq_add_neg]) _ _ _
  have clamp := past safe reg (fun q t u => (ok q t u).2) travel tx ty
  rw [eqn, ty, eqn, tx] at clamp
  have lo := mul_le_of_le_one_right pos.le (wind.low _ (rad_angle (sp y)))
  have hi := mul_le_mul_of_nonneg_left (wind.high _ (rad_angle (sp x))) pos.le
  rw [mul_comm, ← zero_sub, le_sub_iff_add_le]
  exact (add_le_add le_rfl hi).trans (clamp ((add_le_add pre lo).trans_eq (neg_add_cancel _)))

end

/-!
Local kick estimate, by strict displaced barriers.
-/

section
open SmoothBranching.Ultra.Extensions

open SmoothBranching.Ultra

variable [SpeedAPI] [Sheet.BridgeAPI]
  {k : ℕ} {g₀ : Met} {h₀ : Sheet} {g : Hy Met} {h : Hy Sheet}

private lemma criterion (s : Station k g₀ h₀) (front : Ev (h.Front g))
    (metrics : TendsCOn 1 uf @g g₀ univ)
    (radii : TendsCOn 1 uf (fun _ => h.extGraph.r) h₀.extGraph.r univ)
    {D : ℝ} {L : Height} (w : Wind g₀ h₀ D L)
    {d ε : Hy ℝ} (tiny : Near (𝓝 0) d) (step : Near (𝓝[>] 0) ε)
    {g' : Hy Met} (close : Ev (Close (Icc (0-D) 0) g g' (d * ε)))
    {q : Hy X} (time : Ev (q.1 ∈ Icc (0-D) 0)) (unit : Ev (rad q.2 = 1)) :
    Ev (0 < (down h L ε).r q ∧ speed g' ((down h L ε).jet q) < 0) := by
  obtain ⟨q₀, ⟨t, u⟩, near⟩ := (isCompact_Icc.prod (isCompact_rad_eq 1)).exists_near
    (x := q) (time.and unit)
  have pos : Ev (0 < ε) := step.ev self_mem_nhdsWithin
  let r : Hy ℝ := (down h L ε).r q
  have seen := (radii q₀ trivial).tendsto_apply near
  have err := (step.tendsto.mono_right nhdsWithin_le_nhds).mul
    ((w.cd.continuous.tendsto q₀).comp near)
  have tr : Tendsto @r uf (𝓝 (h₀.extGraph.r q₀)) := by
    have h := seen.sub err
    rw [zero_mul, sub_zero] at h
    exact h
  have good : Ev (r ∈ Ioo rim stop) := tr.eventually (isOpen_Ioo.mem_nhds (s.radius u))
  have radius : Ev (0 < r) := good.mono fun hr => rim_pos.trans hr.1
  let p : Hy (V 4) := place q r
  let z : Hy (Mat 4 4) := ε⁻¹ • (g' p - g p)
  have small : Near (𝓝 0) z := by
    refine squeeze_zero_norm' ?_ tiny
    filter_upwards [close, time, good, radius, pos] with i c ht hr hp pos
    dsimp only [z]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr pos),
      ← dist_eq_norm, inv_mul_le_iff₀ pos]
    refine (c.symm p ⟨ht, ?_⟩).trans_eq (mul_comm ..)
    change rad (sp p) ∈ Icc rim stop
    rw [rad_place _ hp]
    exact Ioo_subset_Icc_self hr
  have eqn : Ev (g p + ε • z = g' p) := by
    filter_upwards [pos] with i hp
    rw [smul_inv_smul₀ hp.ne', add_sub_cancel]
  have f := blow s u metrics w.cd front radii near unit step small eqn
  filter_upwards [radius, pos, f.ev (eventually_lt_nhds (w.neg t u))] with i hr hp neg
  exact ⟨hr, neg_of_mul_neg_right neg (inv_pos.mpr hp).le⟩

public theorem gust [Lor.PathTheory] : Gust where
  window s front metrics radii := by
    obtain ⟨D, hi, L, w⟩ := s.wind
    refine ⟨D, hi, fun d hd => ev_forall.mpr fun ε => ev_imp.mpr fun he => ?_⟩
    have tiny := hd.tendsto.mono_right nhdsWithin_le_nhds
    have step : Near (𝓝[>] 0) ε :=
      tendsto_nhdsWithin_iff.mpr ⟨squeeze_zero' (he.left.mono fun h => h.le) he.right tiny, he.left⟩
    refine Ev.mp ?_ (front.and he.left |>.mono fun h => w.doubles h.1 h.2)
    exact ev_forall.mpr fun _ => ev_imp.mpr fun close => ev_forall.mpr fun _ =>
      ev_imp.mpr fun time => ev_imp.mpr (criterion s front metrics radii w tiny step close time)

scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Core] attribute [instance] BlackHoleFormation.Core.Cord.gust

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Cord
