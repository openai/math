module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PrioriPassageEstimates
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tactic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LocalBoundsForHorizontalLanes
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CoordinatesAcrossLayer


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.ElasticDrive.Pad.Sharp

open Analysis.AsymptoticField Packet Set
open scoped FastPack Pointwise
open Real (exp)

variable [Scale]

/-! ## Upstream patches -/

/-- Not farther right, in terms of coarse axial zones. -/
def Upstream (x y : 𝓡) :=
  ∀ r, ‖B‖ ≤ r → (ZLeft r y → ZLeft r x) ∧ (ZRight r x → ZRight r y)

local infix:50 " ≼ₛ " => Upstream

namespace Upstream
variable {x y z t : 𝓡}

theorem refl (z) : z ≼ₛ z := fun _ _ => ⟨id, id⟩

/-- Also upstream if we step within the same patch, then to the left. -/
theorem back (h : x ≼ₛ z) (hn : ZNear .narrow x y) (hle : t ≤ y) : t ≼ₛ z :=
  fun r hr =>
    let g := h r hr
    let h₀ := Width.narrow.inv_zMax_lt.le.trans hr
    ⟨fun hz => ((g.1 hz).near h₀ hn).of_le hle,
     fun ht => g.2 ((ht.of_le hle).near h₀ hn.symm)⟩

/-- Quasiconvexity of the sweep span. -/
theorem between (h : x ≼ₛ y) (g : y ≼ₛ z) : span y ≤ max (span x) (span z) := by
  let r := max ‖B‖ (max ‖x‖ ‖z‖)
  have hr : ‖B‖ ≤ r := le_max_left ..
  rcases z_trichotomy ((norm_nonneg _).trans hr) y with hl | hc | hr'
  · exact (((h r hr).1 hl).1.not_ge (le_max_of_le_right (le_max_left ..))).elim
  · unfold span
    rcases le_max_iff.mp hc with le | le
    · exact le_max_of_le_left (max_le (le_max_left ..)
        (min_le_of_right_le (le_max_of_le_left le)))
    rcases le_max_iff.mp le with le | le
    · exact le_max_of_le_left (max_le_max le_rfl (min_le_min le_rfl le))
    · exact le_max_of_le_right (max_le_max le_rfl (min_le_min le_rfl le))
  · exact (((g r hr).2 hr').1.not_ge (le_max_of_le_right (le_max_right ..))).elim

end Upstream

/-!
## Weighted sweep

A source of size `k / span` yields a solution of size `k` for normalized
fast transport, even working on any upstream region.
For charged waves we commute with the charge derivative; the charged
part of the velocity is itself small and confined to the central zone.
-/

section

open HamiltonJacobi (StripPoint)

instance (s : Set 𝓡) : PatchSet (face s) where
  time h _ := by simpa [face, Frame.setT_prod]
  axial h _ := by simpa [face, Frame.setZ_prod]

variable {Y : Qpkt} {r : Run} {f : Qpkt} {x : StripPoint}

theorem ev_Q (hx : x ∈ qSlab.dom) :
    ev x Q = ev x (x.2 • (1 : Qpkt)) := by
  rw [profile_Q.ev hx, ev_real_smul, map_one]
  exact Algebra.algebraMap_eq_smul_one _

theorem norm_P : 0 < ‖P‖ := by tfast

theorem speed_P (hf : Fast r) (hx : x ∈ qSlab.dom) :
    ‖ev x (P • r.u - (P * x.2) • 1)‖ < ‖P‖ := by
  rw [mul_smul, ← smul_sub, ev_real_smul, map_sub, ← ev_Q hx, ← map_sub, norm_smul]
  exact (mul_lt_of_lt_one_right norm_P
    ((norm_ev_le _ _).trans_lt (hf.speed.norm_const.trans_lt (by tfast))))

public theorem Fast.along_P (r : Run) (f : Qpkt) :
    HamiltonJacobi.along (P • r.u, P • r.v) f = P • r.along f := by
  rw [Run.along, smul_add, smul_add, smul_inv_smul₀ (norm_pos_iff.mp norm_P),
      ← smul_mul_assoc, ← smul_mul_assoc, add_assoc]
  rfl

theorem sweep_raw (hf : Fast r) (hs : Silent f)
    (hx : x ∈ qSlab.dom) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ y, HamiltonJacobi.Behind x y → Frame.z y ≤ Frame.z x →
      ‖ev y (r.along f)‖ ≤ c / span (Frame.z y)) :
    ‖ev x f‖ ≤ c := by
  have he : ‖P * x.2‖ = ‖P‖ := by rw [norm_mul, norm_of_mem_qBand hx.2, mul_one]
  refine hf.chart.sweep (c := P * x.2) hx (mul_pos (cpowN_pos _) (qBand.pos hx.2)) ?_ hc ?_ ?_
  · intro y hy
    rw [he, ← hy.q_same]
    exact speed_P hf hy.mem
  · intro y hy ht
    have : ev y f = 0 := Pack.ext fun i => hs i y hy.mem (early_start.mono ht)
    rwa [this, norm_zero]
  · intro y hy
    rw [he, Fast.along_P, ev_real_smul, norm_smul, mul_comm c, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact (mul_le_mul_of_nonneg_right
      (show min (‖emissionTimescale‖ * ‖P‖) ‖Frame.z y‖ ≤ span (Frame.z y) from le_max_right ..)
      (norm_nonneg _)).trans ((le_div_iff₀' (span_pos _)).mp (h y hy.toBehind hy.left))

theorem charged (hx : x ∈ qSlab.dom) (h : Bnd .narrow univ f (exp (-0.45))) :
    ‖ev x (dCharge f)‖ ≤ tWeight x * (exp (-0.14) / span (Frame.z x)) := by
  rcases lt_or_ge ‖B‖ ‖Frame.z x‖ with hz | hz
  · have : ev x (dCharge f) = 0 := by
      apply Pack.ext; intro i
      change (Label.charge i : 𝓒) • ev x f i = 0
      rw [h.macro.core.ev_far hx hz]
      obtain rfl | hi := eq_or_ne i 0
      · rw [map_zero, Int.cast_zero, zero_smul]
      · rw [Pack.single_of_ne hi, smul_zero]
    rw [this, norm_zero]
    exact mul_nonneg (tWeight x).property.1 (div_nonneg (Real.exp_pos _).le (span_pos _).le)
  · exact ((h.le (by cost_le [hz])).bound x hx trivial).ev_dCharge

theorem charged_u (hn : Narrow Y r) (hf : Fast r) (hx : x ∈ qSlab.dom) :
    ‖ev x (dCharge r.u)‖ ≤ tWeight x * (exp (-0.14) / span (Frame.z x)) := by
  have h := charged hx (hn.fast hf)
  have hq : dCharge Q = 0 := by
    rw [profile_Q.sole.single, dCharge_single, map_zero, Int.cast_zero, zero_smul, Pack.single_zero]
  rwa [map_sub, hq, sub_zero] at h

theorem commutator (r : Run) (f : Qpkt) :
    r.along (dCharge f) =
      dCharge (r.along f) - (dCharge r.u * dz f + dCharge r.v * da f) :=
  commute _ _ _
where
  commute {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X]
      [NormedSpace 𝓡 X] [Frame X] {b : Tile X}
      (u v f : Packet b) :
      ds (dCharge f) + u * dz (dCharge f) + v * da (dCharge f) =
        dCharge (ds f + u * dz f + v * da f) - (dCharge u * dz f + dCharge v * da f) := by
    rw [eq_sub_iff_add_eq, ds, ds, map_add, map_add,
      LinearMapClass.map_smul_of_tower, dCharge_mul, dCharge_mul, dCharge_dt, dCharge_dz,
      dCharge_da]
    abel

/-- Costing the differentiated source with commutator. -/
theorem comm_cost (hn : Narrow Y r) (hf : Fast r) (hx : x ∈ qSlab.dom)
    {m : ℝ} (hm : 0 ≤ m)
    (he : WAt (r.along f) (tWeight x) x (.const (m / span (Frame.z x))))
    (hz : ‖ev x (dz f)‖ ≤ ‖K‖ * m) (ha : ‖ev x (da f)‖ ≤ ‖K‖ * m) :
    ‖ev x (r.along (dCharge f))‖ ≤ (tWeight x * m) / span (Frame.z x) := by
  simp only [commutator, map_sub, map_add, map_mul, mul_div_assoc]
  refine um_sub he.ev_dCharge ?_
  have hu := charged_u hn hf hx
  have hv := charged hx hn.v
  refine (um_add (norm_mul_le_of_le hu hz) (norm_mul_le_of_le hv ha)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by cost_le [hm]) (tWeight x).property.1

theorem ev_bound {c : ℝ} {w} (h : WAt f w x (.const c)) : ‖ev x f‖ ≤ c := by
  simpa [Cost.top, Cost.const] using h.norm_ev

variable {z : 𝓡} {k : ℝ}

/-- Two sweeps give the weighted estimate, even on a face. -/
theorem sweep_face (hn : Narrow Y r) (hf : Fast r) (hs : Silent f)
    (hm : Macro .wide f) (hk : 0 ≤ k)
    (s : Set 𝓡)
    (he : ∀ a, a ≼ₛ z →
      WOver (r.along f) tWeight (ZPatch a ∩ face s) (.const (k / span a))) :
    ∀ a, a ≼ₛ z → WOver f tWeight (ZPatch a ∩ face s) (.const k) := by
  have back {x a y} (ha : a ≼ₛ z) (hr : x ∈ ZPatch a ∩ face s)
      (hy : HamiltonJacobi.Behind x y) (hd : Frame.z y ≤ Frame.z x) :
      Frame.z y ≼ₛ z ∧ y ∈ ZPatch (Frame.z y) ∩ face s := by
    refine ⟨ha.back (mem_zPatch.mp hr.1) hd, mem_zPatch_self y, ?_⟩
    change y.1.2 ∈ s
    rw [hy.y_same]
    exact hr.2
  -- First sweep: unweighted.
  have h₁ {x a} (ha : a ≼ₛ z) (hx : x ∈ qSlab.dom) (hr : x ∈ ZPatch a ∩ face s) :
      ‖ev x f‖ ≤ k := by
    refine sweep_raw hf hs hx hk fun y hy hd => ?_
    obtain ⟨hyz, hy'⟩ := back ha hr hy hd
    exact ev_bound (he _ hyz y hy.mem hy')
  have hw {a} (ha : a ≼ₛ z) : WOver f 1 (ZPatch a ∩ face s) (.const k) := by
    intro x hx hr i
    rw [Pi.one_apply, Wt.one_eval, Cost.eval_const, one_mul]
    exact ((ev x f).norm_apply_le i).trans (h₁ ha hx hr)
  -- Second sweep: commute with charge; differentiate hw on upstream patches.
  intro a ha x hx hr
  refine WAt.of_ev (h₁ ha hx hr) (sweep_raw hf hs.dCharge hx
    (mul_nonneg (tWeight x).property.1 hk) ?_)
  intro y hy hd
  obtain ⟨hyz, hy'⟩ := back ha hr hy hd
  refine (comm_cost hn hf hy.mem hk (he _ hyz y hy.mem hy')
    (ev_bound (((hw hyz).dz hm.z y hy.mem hy').mono ?_))
    (ev_bound (((hw hyz).da y hy.mem hy').mono ?_))).trans ?_
  · cost_le [hk]
  · cost_le [hk]
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (rampWeight_mono hy.time) hk)
      (span_pos _).le

end

/-!
## Bootstrapping velocity cost

To prove an estimate on one patch by transport, we boot a single
budget on the whole upstream region. We will do this at **different**
costs at different axial positions; a crucial point is that this keeps
the decay on the left even when we have to pay for a persistent wake
on the right.
-/

omit [Scale] in
theorem gain_pos : 0 < gain := Real.exp_pos _

omit [Scale] in
theorem tighten (OK : ℝ → Prop) {k : ℝ} (hk : 0 < k)
    (init : ∀ b, crude ≤ b → OK b)
    (step : ∀ b, k ≤ b → OK b → OK (gain * b)) :
    OK k := by
  have hg : 1 < gain⁻¹ := by tfast
  have aux (n : ℕ) (h : OK (gain⁻¹ ^ n * k)) : OK k := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      apply ih
      have hs := step _ (le_mul_of_one_le_left hk.le (one_le_pow₀ hg.le)) h
      simpa only [pow_succ', mul_assoc, mul_inv_cancel_left₀ gain_pos.ne'] using hs
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (crude / k) hg
  exact aux n (init _ (((div_lt_iff₀ hk).mp hn).le))

namespace Admissible

variable [Challenge] {Y : Duo Qpkt} {r : Duo Run} {z : 𝓡}

theorem sweep_diff (h : Admissible Y r)
    {k} (hk : 0 ≤ k) {f : Duo Qpkt}
    (hs : Silent (duoDiff f)) (hm : Macro .wide (duoDiff f))
    (he : Fast (r .dry) → ∀ a, a ≼ₛ z → Local ((r .dry).along (duoDiff f)) a (k / span a)) :
    ∀ a, a ≼ₛ z → Local (duoDiff f) a k := by
  intro a ha
  by_cases hw : World.dry = .wet
  · rw [duoDiff, hw, sub_self, smul_zero]
    exact WOver.zero.mono (Cost.const_nonneg hk)
  · exact (sweep_face h.dry (h.fast hw) hs hm hk univ (fun x hx =>
      (he (h.fast hw) x hx).restrict inter_subset_left) a ha).restrict fun _ hx =>
        ⟨hx, trivial⟩

theorem silent_ang (h : Admissible Y r) :
    Silent (duoDiff (ang Y r)) := by
  change Silent (duoDiff ((fun w => 2 * Y w) * vr r))
  rw [duoDiff_mul]
  exact (h.dry.silent.mul_left _).add (h.v.silent.mul_left _)

/-- If a single velocity budget can pay the slopes on all patches upstream,
then it's enough at the target patch. -/
theorem velocity (h : Admissible Y r) {s : 𝓡 → ℝ} (hf : ∀ a, Shallow Y r a (s a))
    {k} (hk : ∀ a, a ≼ₛ z → exp 25 * s a ≤ k) :
    Heating Y r z (s z) k := by
  have hz := hk z (.refl z)
  have kp : 0 < k := (mul_pos (Real.exp_pos _) ((Real.exp_pos _).trans_le (hf z).floor)).trans_le hz
  suffices hb : ∀ a, a ≼ₛ z → Speed r a k from
    ⟨h, hf z, hz, hb z (.refl z)⟩
  refine tighten (fun b => ∀ a, a ≼ₛ z → Speed r a b) kp (fun _ hb a _ =>
    ⟨((h.u.diff.le hb).loc _).bound, ((h.v.diff.le hb).loc _).bound⟩) ?_
  intro b hb boot
  have heat (a) (ha : a ≼ₛ z) : Heating Y r a (s a) b :=
    ⟨h, hf a, (hk a ha).trans hb, boot a ha⟩
  have gb := mul_nonneg gain_pos.le (kp.le.trans hb)
  have hu := h.sweep_diff gb h.u.silent h.u.diff.macro fun fast a ha =>
    ((heat a ha).improve fast).1
  have hv := h.sweep_diff gb h.silent_ang h.crude_ang.diff.macro fun fast a ha =>
    ((heat a ha).improve fast).2
  exact fun a ha => ⟨hu a ha, (heat a ha).recover (hv a ha)⟩

end Admissible

/-!
## Continuity and mass estimates

The velocity mismatch drives a transport equation for the mass difference.
A persistent angular divergence in the wake is allowed: correspondingly
the budget can grow like `span` there.
-/

section

/-- Transport on densities. -/
def dilate (r : Run) (f : Qpkt) :=
  r.along f + (dz r.u + da r.v) * f

theorem dilate_eq (r : Run) (f : Qpkt) :
    dilate r f = ds f + dz (f * r.u) + da (f * r.v) := by
  rw [dilate, Run.along, mul_comm (_ + _) f, mul_add, dz, pd_mul, da_mul,
    mul_comm r.v, mul_comm r.u, ds]
  abel

variable [Challenge]

abbrev δm (r : Duo Run) := duoDiff (mr r)

abbrev pushU (r : Duo Run) := (r .wet).m * duoDiff (ur r)

abbrev pushV (r : Duo Run) := (r .wet).m * duoDiff (vr r)

variable {Y : Duo Qpkt} {r : Duo Run}

namespace Admissible

theorem balance (h : Admissible Y r) :
    dilate (r .dry) (δm r) = -(dz (pushU r) + da (pushV r)) := by
  have hc : duoDiff (fun w => Sharp.cont (r w)) = 0 := by
    rw [duoDiff, h.cont, sub_self, smul_zero]
  change duoDiff ((fun w => ds (mr r w)) +
    (fun w => dz ((mr r * ur r) w)) + (fun w => da ((mr r * vr r) w))) = 0 at hc
  rw [duoDiff_add, duoDiff_add, duoDiff_ds, duoDiff_mapC, duoDiff_mapC,
      duoDiff_mul, duoDiff_mul, map_add, map_add, ← add_assoc (ds _),
      add_add_add_comm] at hc
  rw [dilate_eq, eq_neg_iff_add_eq_zero]
  exact hc

/-- The sweep bound also holds for transport on densities (we leave a
little slack in the statement). -/
theorem mass_sweep (h : Admissible Y r)
    {f : Duo Qpkt} (hf : Rough f) {z} {k : ℝ} (hk : 0 < k)
    (he : ∀ a, a ≼ₛ z → Local (dilate (r .dry) (duoDiff f)) a (gain * k / span a)) :
    Bnd .wide (ZPatch z) (duoDiff f) k := by
  suffices ht : ∀ a, a ≼ₛ z → Local (duoDiff f) a k from
    ⟨hf.diff.macro, ht z (.refl z)⟩
  refine tighten (fun b => ∀ a, a ≼ₛ z → Local (duoDiff f) a b)
    hk (fun _ hb a _ => ((hf.diff.le hb).loc _).bound) ?_
  intro b hb boot
  have bp : 0 < b := hk.trans_le hb
  refine h.sweep_diff (mul_nonneg gain_pos.le bp.le) hf.silent hf.diff.macro fun fast a ha => ?_
  have hd := ((h.grad_u fast a).dz .dry).add_same ((h.grad_v a).da .dry)
  rw [← add_sub_cancel_right ((r .dry).along _) ((dz (r .dry).u + da (r .dry).v) * duoDiff f)]
  exact ((he a ha).mono (by cost_le (atoms := [span a]) [span_pos a, hk, bp, hb])).sub_same
      ((hd.mul (boot a ha)).mono (by cost_le (atoms := [span a]) [span_pos a, bp]))

variable {p q : ℝ}

theorem mass (h : Admissible Y r) (hf : ∀ a, Shallow Y r a (shape p q a)) (z) :
    Bnd .wide (ZPatch z) (δm r) (exp 40 * max p (q * span z)) := by
  have hs : 0 < shape p q z := (Real.exp_pos _).trans_le (hf z).floor
  obtain ⟨hp, hq⟩ := lt_min_iff.mp hs
  have hp : 0 < p := (div_pos_iff_of_pos_right (span_pos z)).mp hp
  let m := max p (q * span z)
  have hm : 0 < m := hp.trans_le (le_max_left ..)
  change Bnd _ _ _ (exp 40 * m)
  refine h.mass_sweep h.m (mul_pos (Real.exp_pos _) hm) fun a ha => ?_
  -- Sweeping mass up to z, we can pay for a certain velocity mismatch at a.
  -- That's enough even sweeping velocity up to a: if b ≼ a ≼ z, then span(a)
  -- costs no more than span(b) or span(z).
  have pay (b) (hb : b ≼ₛ a) :
      exp 25 * shape p q b ≤ exp 25 * m / span a := by
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rcases le_max_iff.mp (hb.between ha) with le | le
    · exact min_le_of_left_le (div_le_div₀ hm.le (le_max_left ..) (span_pos _) le)
    · exact min_le_of_right_le ((le_div_iff₀ (span_pos _)).mpr
        (le_max_of_le_right (mul_le_mul_of_nonneg_left le hq.le)))
  have vel := h.velocity hf pay
  change Local (dilate (r .dry) (δm r)) _ _
  rw [h.balance]
  have hw := (h.crude_m.loc (ZPatch a)).wet
  exact ((((hw.mul vel.uVel.diff).dz.add (hw.mul vel.vVel.diff).da).neg).le
    (by cost_le (atoms := [span a, m]) [span_pos a, hm])).bound

/-- Sharp bounds with a given pair of slope parameters. -/
public theorem accuracy (h : Admissible Y r) (hf : ∀ z, Shallow Y r z (shape p q z)) :
    Accuracy Y r p q := by
  have cheap (z) : shape p q z ≤ 1 := (hf z).slow.trans (by cost_le)
  have vel z : Heating Y r z (shape p q z) (exp 25 * q) :=
    h.velocity hf fun _ _ => mul_le_mul_of_nonneg_left (min_le_right ..) (Real.exp_pos _).le
  exact {
    u := DBnd.liftPatch fun z => (vel z).uVel
    v := DBnd.liftPatch fun z => (vel z).vVel.le (cheap z) le_rfl
    m z :=
      let hm := h.crude_m.loc (ZPatch z)
      ⟨hm.dry, hm.wet, h.mass hf z⟩
    rr z :=
      let ht : Heating Y r z (shape p q z) (exp 25) :=
        h.velocity hf fun a _ => mul_le_of_le_one_right (Real.exp_pos _).le (cheap a)
      ht.radial.le le_rfl (by cost_le (atoms := [span z]) [span_pos z])
  }

end Admissible
end

/-!
## Mean mass and momentum

Averaging eliminates the persistent azimuthal divergence source in the
wake. The narrow background is exactly axisymmetric there, so the mean
mass mismatch itself satisfies the transport equation without that source.
This time the sweep gives a uniform bound.
-/

section
variable {x : HamiltonJacobi.StripPoint}

theorem ev_mean (f : Qpkt) (i) :
    ev x (mean f) i = if Label.m i = 0 then ev x f i else 0 := by
  rw [ev_apply, mean_apply]
  split <;> rfl

variable {z} (hx : x ∈ qSlab.dom) (hr : x ∈ ZPatch z) (hz : ‖B‖ < ‖z‖)
include hx hr hz

theorem exterior_mul {f : Qpkt} (hf : Macro .narrow f) (g : Qpkt) :
    ev x (mean (f * g)) = ev x (f * mean g) := by
  refine Pack.ext fun i => ?_
  rw [ev_mean, map_mul, map_mul, hf.core.ev_far hx (far_lt hr hz),
    Pack.single_mul_apply, Pack.single_mul_apply, sub_zero, ev_mean]
  split
  · rfl
  · rw [mul_zero]

theorem exterior_mean {Y r} (h : Narrow Y r) (f : Qpkt) :
    ev x (mean (dilate r f)) = ev x (dilate r (mean f)) := by
  simp only [dilate, Run.along, map_add,
    exterior_mul hx hr hz h.u.macro, exterior_mul hx hr hz h.v.macro,
    exterior_mul hx hr hz (h.u.macro.dz.add h.v.macro.da)]
  simp only [dt, dz, pd_mean, mean_da, da_mean]
  rw [LinearMapClass.map_smul_of_tower]

end

variable [Challenge]

theorem Rough.mean {f} (h : Rough f) : Rough (fun w => Packet.mean (f w)) where
  diff := by rw [duoDiff_mapC]; exact h.diff.mean
  silent := by rw [duoDiff_mapC]; exact h.silent.mean

variable {Y : Duo Qpkt} {r : Duo Run}

namespace Admissible

theorem unit (h : Admissible Y r) : Accuracy Y r (exp (-0.08)) 1 :=
  h.accuracy h.defaultShape

theorem push (h : Admissible Y r) : Bnd .wide univ (pushU r) (exp 25) :=
  (h.crude_m.wet.mul h.unit.u.diff).le (by tfast)

theorem mean_source (h : Admissible Y r) (z) :
    Bnd .wide (ZPatch z) (dilate (r .dry) (mean (δm r))) (gain * exp 55 / span z) := by
  have h₁ := (h.unit.m z).diff.mean
  have hu := (h.dry.u.loc (ZPatch z)).wide
  have hv := (h.dry.v.loc (ZPatch z)).wide
  have hd := ((h₁.ds_patch.add (hu.mul h₁.dz_patch)).add (hv.mul h₁.da)).add
    ((hu.dz.add hv.da).mul h₁)
  rcases le_or_gt ‖z‖ ‖B‖ with hz | hz
  · exact hd.le (by cost_le [hz])
  · refine ((h.push.loc (ZPatch z)).dz_patch.mean.neg.le (by cost_le)).copy hd.macro ?_
    intro x hx hr
    rw [← exterior_mean hx hr hz h.dry, h.balance, map_neg mean, map_add, mean_da, add_zero]

theorem mean_mass (h : Admissible Y r) :
    Bnd .wide univ (mean (δm r)) (exp 55) := by
  rw [δm, ← duoDiff_mapC]
  exact Bnd.liftPatch fun _ => h.mass_sweep h.m.mean (Real.exp_pos _)
    fun z _ => by rw [duoDiff_mapC]; exact (h.mean_source z).bound

theorem advect_flux (h : Admissible Y r) :
    Bnd .wide univ (mean ((r .dry).u * δm r)) (exp 55) := by
  refine Bnd.liftPatch fun z => ?_
  have hu := (h.dry.u.loc (ZPatch z)).wide
  have ha := (hu.mul (h.unit.m z).diff).mean
  rcases le_or_gt ‖z‖ ‖B‖ with hz | hz
  · exact ha.le (by cost_le [hz])
  · exact ((hu.mul (h.mean_mass.loc _)).le (by tfast)).copy ha.macro fun _ hx hr =>
      exterior_mul hx hr hz h.dry.u.macro _

theorem flux (h : Admissible Y r) :
    DBnd univ (fun w => mean ((mr r * ur r) w)) 1 (exp 55) := by
  have hm := h.crude_m.mul h.unit.u
  rw [one_mul] at hm
  refine ⟨hm.dry.mean, hm.wet.mean, ?_⟩
  rw [duoDiff_mapC, duoDiff_mul, map_add, mul_comm (duoDiff _)]
  exact (h.advect_flux.add h.push.mean).le (by tfast)

/-- Main pressure-load, flux and mass bounds. -/
public theorem summary (h : Admissible Y r) : Summary Y r where
  m z := ((h.unit.m z).le (by cost_le) (by cost_le)).bound
  flux := (h.flux.le (by tfast) (by tfast)).bound
  load z := (((h.unit.m z).mul (h.unit.rr z)).le (by cost_le) (by cost_le)).bound

/-!
## Tiny load on a quiet face

Where the geometry (including its mismatch) is tiny, we get tiny load
(including its mismatch). The only troublesome piece of radial acceleration
is the centrifugal one. To pay its mismatch we just need one tiny factor:
we get that from the single (dry) angular momentum transport.
-/

variable {s : Set 𝓡}

theorem path_cost (h : Admissible Y r) {f : Duo Qpkt} {c : ℝ}
    (hf : DBnd (face s) f c c) (hc : 0 ≤ c) :
    DBnd (face s) (path r f) (exp 26 * c) (exp 26 * c) :=
  (((hf.dt.smul P⁻¹).add ((h.unit.u.loc _).mul hf.dz)).add
    ((h.unit.v.loc _).mul hf.da)).le (by cost_le [hc]) (by cost_le [hc])

abbrev tiny : ℝ := exp (-0.007 * Ex.H)

theorem slopes (h : Admissible Y r) (hq : Quiet s Y) :
    DBnd (face s) (path r Y) (exp 26 * tiny) (exp 26 * tiny) ∧
      Bnd .narrow (face s) (da (Y .dry)) tiny := by
  obtain ⟨Y₀, hy, ht, hz, ha, hb⟩ := hq
  have hd := hb.dbnd fun w => (h.area.all w).macro.sub hy.widen
  have he : path r Y = path r (fun w => Y w - Y₀) :=
    funext fun w => by simp only [path, Run.along, map_sub, ht, hz, ha, sub_zero]
  rw [he]
  exact ⟨h.path_cost hd (by tfast),
    by simpa only [map_sub, ha, sub_zero] using hd.dry.da⟩

variable (h : Admissible Y r) (hq : Quiet s Y)
  (hf : Fast (r .dry)) (hm : (r .dry).Motion (Y .dry))
include h hq hf hm

theorem quiet_ang :
    Bnd .narrow (face s) (ang Y r .dry) (exp 2 * tiny) := by
  have hc := h.crude_ang.dry
  refine ⟨hc.macro, fun x hx hr => sweep_face h.dry hf (h.dry.silent.mul_left _)
    hc.wide.macro (by tfast) s ?_ _ (.refl _) x hx ⟨mem_zPatch_self x, hr⟩⟩
  intro z _
  rw [hm.angular]
  exact ((((h.unit.rr z).dry.restrict inter_subset_left).mul
    ((h.slopes hq).2.restrict inter_subset_right)).neg.le (by cost_le)).bound

abbrev tiny' : ℝ := exp (-0.0069 * Ex.H)

theorem quiet_rr : DBnd (face s) (rr Y r) tiny' tiny' := by
  have hi := h.recip.loc (face s)
  have hd : Bnd .narrow (face s) (vr r .dry) (exp 2 * tiny) := by
    rw [← h.recover]
    exact (hi.dry.mul (h.quiet_ang hq hf hm)).le (by tfast)
  have hv := (h.unit.v.loc _).sharpen hd (by tfast)
  have hy := (h.slopes hq).1
  exact ((((h.path_cost hy (by tfast)).mul hi).sub (hy.mul hi).square).sub
    hv.square).le (by tfast) (by tfast)

/-- Very small load on a quiet face. -/
public theorem quiet :
    DWOver (load Y r) tWeight (face s) (.const (exp (-0.003 * Ex.H))) := by
  have hw (z) : DWOver (load Y r) tWeight (ZPatch z ∩ face s)
      (.const (exp (-0.003 * Ex.H))) := by
    have he := ((h.unit.rr z).restrict inter_subset_left).min
      ((h.quiet_rr hq hf hm).restrict inter_subset_right)
    exact ((((h.unit.m z).restrict inter_subset_left).mul he).le
      (by cost_le (atoms := [span z]) [span_low z])
      (by cost_le (atoms := [span z]) [span_low z])).bound
  exact DWOver.cover fun x hx => ⟨ZPatch (Frame.z x) ∩ face s, ⟨mem_zPatch_self x, hx⟩, hw _⟩

end Admissible

end HarmonicTransfer.ElasticDrive.Pad.Sharp

end

end OAI.MathematicalPhysics.NavierStokes
