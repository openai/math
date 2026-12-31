module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSBlocksShooterSeed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shooter.Stair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DecArith

/-!
# Topology of primary amplitude scans

We need a region where a radial shooting theorem exists:
* good amplitudes for each positive width, with slow and long shots;
* approach to a limiting rate profile at zero width;
* all-orders regularity away from the horizon.

Here `base` fixes one launch (radial solver for the primary), `Clear`
is an open region of good parameters in the original plane for that
solver. `load` covers part of it by positive widths and normalized
amplitudes. The diagonal up to criticality lives on the width-zero
boundary in these latter coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped RealArith

open Filter Set Topology
open scoped ContDiff FastInstances FastInstances.Normed Sphere.Shooting.Normed

section
namespace PRS.Shooter

open Sphere Sphere.Shooting

open Sphere.Shooting.Primary

def base : Launch := ⟨2,le_refl 2⟩

open Classical in
/-- A continuous rate proxy, using scale as a lower cutoff. -/
def floorRate (L : Launch) (p : Plane) :=
  if L.Success p then max (scale p) (L.κ p) else scale p

variable {L : Launch} {p : Plane}

theorem floor_gt : scale p < floorRate L p ↔ L.Success p ∧ scale p < L.κ p := by
  unfold floorRate
  split_ifs with h <;> simp [h]

theorem floor_eq (h : scale p < floorRate L p) : floorRate L p = L.κ p := by
  obtain ⟨s,l⟩ := floor_gt.mp h
  rw [floorRate,ite_eq_left s,max_eq_right l.le]

theorem floor_ge (L : Launch) (p : Plane) : scale p ≤ floorRate L p := by
  unfold floorRate
  split_ifs
  · exact le_max_left ..
  · exact le_rfl

theorem scale_one (p : Plane) : scale p < 1 := by rarith [scale_lt p]

theorem floor_le (L : Launch) (p : Plane) : floorRate L p ≤ 1 := by
  unfold floorRate
  split_ifs with h
  · exact max_le (scale_one p).le h.κ_le
  · exact (scale_one p).le

theorem floor_bottom (L : Launch) (h : p.2 = 0) : floorRate L p = 1 := by
  rw [floorRate,ite_eq_left (L.bottom h), L.κ_bottom h,max_eq_right (scale_one p).le]

theorem floor_cont (L : Launch) (p : Plane) : ContinuousAt (floorRate L) p := by
  by_cases h : p ∈ L.closedRegion
  · have s := h.1
    exact ContinuousAt.congr_of_eventuallyEq (f := fun q => max (scale q) (L.κ q))
      ((scale_cont p).max s.κ_cd.continuousAt)
      (s.ev.mono fun _ g => ite_eq_left g)
  refine (scale_cont p).congr_of_eventuallyEq ?_
  filter_upwards [L.isClosed_region.isOpen_compl.mem_nhds h] with q g
  refine le_antisymm (le_of_not_gt fun f => ?_) (floor_ge L q)
  exact g ⟨(floor_gt.mp f).1,(floor_gt.mp f).2.le⟩

def ramp (p : Plane) (s : ℝ) : Plane := (p.1,p.2*s)

/-- Accessible along a scale-clearing vertical ramp from vacuum. -/
def Clear (p : Plane) :=
  ∀ s ∈ Icc 0 1, scale (ramp p s) < floorRate base (ramp p s)

theorem ramp_one (p : Plane) : ramp p 1 = p := Prod.ext rfl (mul_one _)

namespace Clear

variable (h : Clear p)
include h

theorem ev : ∀ᶠ q in 𝓝 p, Clear q := by
  refine ev_compact isCompact_Icc fun s hs => ?_
  have c : ContinuousAt (Function.uncurry ramp) (p,s) :=
    continuousAt_fst.fst.prodMk (continuousAt_fst.snd.mul continuousAt_snd)
  exact c.eventually ((scale_cont _).eventually_lt (floor_cont ..) (h s hs))

theorem gap : scale p < floorRate base p := by
  simpa only [ramp_one] using h 1 (right_mem_Icc.mpr zero_le_one)

theorem success : base.Success p := (floor_gt.mp h.gap).1

theorem rate : scale p < base.κ p := (floor_gt.mp h.gap).2

variable [Primaries]

theorem success_all (L : Launch) : L.Success p := by
  suffices scale p < floorRate L p from (floor_gt.mp this).1
  by_contra! bad
  let f (q : Plane) := 2 * floorRate L q - floorRate base q - scale q
  have c : ContinuousOn (f ∘ ramp p) (Icc 0 1) := by
    intro x _
    have cf : ContinuousAt f (ramp p x) :=
      (((continuousAt_const.mul (floor_cont ..)).sub (floor_cont ..)).sub (scale_cont _))
    exact (cf.comp (f := ramp p)
      (continuousAt_const.prodMk (continuousAt_const.mul continuousAt_id))).continuousWithinAt
  have hl : 0 ≤ f (ramp p 0) := by
    dsimp only [f]
    rw [floor_bottom L (mul_zero _),floor_bottom base (mul_zero _)]
    rarith [scale_one (ramp p 0)]
  have hr : f (ramp p 1) ≤ 0 := by rw [ramp_one]; dsimp only [f]; rarith [h.gap,bad]
  obtain ⟨s,hs,e⟩ := intermediate_value_Icc' zero_le_one c (show 0 ∈ Icc _ _ from ⟨hr,hl⟩)
  dsimp only [Function.comp_apply,f] at e
  have hb := h s hs
  have hl : scale (ramp p s) < floorRate L (ramp p s) := by rarith [hb,e]
  have eq := (Primaries.unique (floor_gt.mp hl).1 (floor_gt.mp hb).1).2.1
  rarith [e,hb,eq,floor_eq hl,floor_eq hb]

theorem cd : ContDiffAt ℝ ∞ base.c p := by
  refine contDiffAt_infty.mpr fun n => ?_
  let L : Launch := ⟨max n 2, le_max_right ..⟩
  have le : n ≤ L.n := le_max_left ..
  refine ((h.success_all L).cd.of_le (by exact_mod_cast le)).congr_of_eventuallyEq ?_
  exact h.ev.mono fun _ g => (Primaries.unique g.success (g.success_all L)).1

theorem κ_cd : ContDiffAt ℝ ∞ base.κ p := by
  refine contDiffAt_infty.mpr fun n => ?_
  let L : Launch := ⟨max n 2, le_max_right ..⟩
  have le : n ≤ L.n := le_max_left ..
  refine ((h.success_all L).κ_cd.of_le (by exact_mod_cast le)).congr_of_eventuallyEq ?_
  exact h.ev.mono fun _ g => (Primaries.unique g.success (g.success_all L)).2.1

theorem high {y : ℝ} (hy : y < base.c p) (n : ℕ) :
    Point.High n (Function.uncurry base.incoming) (p,y) := by
  let L : Launch := ⟨max n 2, le_max_right ..⟩
  have hl := h.success_all L
  have lt := hy.trans_eq (Primaries.unique h.success hl).1
  have H : Point.High L.n (Function.uncurry base.incoming) (p,y) := by
    refine ((hl.low lt.le).high (hl.q_neg lt).ne).congr ?_
    have c : ContinuousAt (base.c ∘ Prod.fst) (p,y) := h.cd.continuousAt.comp continuousAt_fst
    filter_upwards [continuousAt_fst.eventually h.ev, continuousAt_snd.eventually_lt c hy] with z g hz
    exact (Primaries.unique g.success (g.success_all L)).2.2 _ hz
  have lo : n ≤ L.n := le_max_left ..
  have le : (n : WithTop ℕ∞) ≤ L.n := by exact_mod_cast lo
  exact ⟨H.gas, H.q.of_le le,H.k.of_le le,H.r.of_le le,H.l.of_le le,
    fun i hi u => (H.rad i (by omega) u).of_le le⟩

theorem yin_cd {x : ℝ} (hx : 0 < x) : ContDiffAt ℝ ∞ (base.yin · x) p := by
  have hy := h.success.yin_lt hx
  refine contDiffAt_infty.mpr fun n => ?_
  obtain ⟨_,_,cg,_,ev⟩ := implicit_scalar (Nat.succ_pos n)
    (h.high hy (n+1)).q (h.success.run hy.le).dq (neg_ne_zero.mpr (h.success.point hy.le).k.ne)
  refine (cg.of_le (by exact_mod_cast Nat.le_succ n)).congr_of_eventuallyEq ?_
  have c := tendsto_id.prodMk_nhds (h.success.yin_tendsto hx.le tendsto_id tendsto_const_nhds
    (Eventually.of_forall fun _ => hx.le))
  filter_upwards [c.eventually ev,h.success.ev] with q e s
  exact (e.mp ((s.yin_spec hx.le).2.trans (h.success.yin_spec hx.le).2.symm)).symm

end Clear

/-! ## Normalized coordinates and the zero-width limit -/

def normalize (v : ℝ) := Real.exp (-(10^12 / scale (v⁻¹,0))/2)

/-- Load a width and a normalized amplitude into the old parameter plane. -/
def load (x : Knob) : Plane := (x.1⁻¹,normalize x.1 * x.2)

theorem load_cd {x : Knob} (hx : 0 < x.1) : ContDiffAt ℝ ∞ load x := by
  have d := (contDiffAt_fst (𝕜 := ℝ) (n := ∞) (p := x)).inv hx.ne'
  let p (z : Knob) : Plane := (z.1⁻¹,0)
  have s : ContDiffAt ℝ ∞ (scale ∘ p) x := (contDiffAt_infty.mpr fun _ => scale_cd _).comp x
    (f := p) (d.prodMk contDiffAt_const)
  exact d.prodMk ((((contDiffAt_const.div s (scale_pos (p x)).ne').neg.div_const 2).exp).mul contDiffAt_snd)

theorem load_zero (x : Knob) : (load x).2 = 0 ↔ x.2 = 0 :=
  mul_eq_zero.trans (or_iff_right (Real.exp_ne_zero _))

theorem charge (x : Knob) : mass 0 (pulse (load x)) = x.2 ^ 4 := by
  set p := load x
  have e : normalize x.1 ^ 2 * Real.exp (10^12 / scale p) = 1 := by
    rw [normalize,← Real.exp_nat_mul,← Real.exp_add,Real.exp_eq_one_iff]
    change (↑(2:ℕ):ℝ) * (-(10^12 / scale p)/2) + _ = _
    push_cast
    ring
  have e' : p.2 ^ 2 * Real.exp (10^12 / scale p) = x.2 ^ 2 := by
    rw [show p.2 = normalize x.1 * x.2 by rfl, mul_pow,mul_right_comm,e,one_mul]
  rw [pulse,mass_smul,amp, e', div_pow,Real.sq_sqrt (raw_mass p).le,
    div_mul_cancel₀ _ (raw_mass p).ne',← pow_mul]

namespace Edge

def upper : Set Knob := {x | 0 < x.1}

def rate := floorRate base ∘ load

abbrev atZero (a : ℝ) := 𝓝[upper] (0,a)

theorem along (a : ℝ) : Tendsto (fun v => (v,a)) (𝓝[>] 0) (atZero a) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds
    (continuousAt_id.prodMk continuousAt_const), self_mem_nhdsWithin⟩

theorem neBot (a : ℝ) : (atZero a).NeBot := (along a).neBot

theorem thin (a : ℝ) : Tendsto (scale ∘ load) (atZero a) (𝓝 0) := by
  have h : Tendsto Prod.fst (atZero a) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuousAt_fst.continuousWithinAt, self_mem_nhdsWithin⟩
  exact scale_tendsto.comp (tendsto_inv_nhdsGT_zero.comp h)

variable {a r s : ℝ}

theorem cont {x} (hx : x ∈ upper) : ContinuousAt rate x :=
  (floor_cont ..).comp (load_cd hx).continuousAt
private theorem between (hr : MapClusterPt r (atZero a) rate)
    (hs : MapClusterPt s (atZero a) rate)
    (hr0 : 0 ≤ r) (t : ℝ) (rt : r < t) (ts : t < s) :
    ∃ p, Seed.Thin base p (a^4) t := by
  have tp := hr0.trans_lt rt
  have freq : ∃ᶠ x in atZero a, rate x = t := by
    refine frequently_iff.mpr fun {_} hU => ?_
    obtain ⟨ε,hε,sub⟩ := Metric.mem_nhdsWithin_iff.mp hU
    let S := Metric.ball (0,a) ε ∩ upper
    have hS : S ∈ atZero a := Metric.mem_nhdsWithin_iff.mpr ⟨ε,hε,Subset.rfl⟩
    obtain ⟨x,hx,fx⟩ := frequently_iff.mp (hr.frequently (eventually_le_nhds rt)) hS
    obtain ⟨y,hy,fy⟩ := frequently_iff.mp (hs.frequently (eventually_ge_nhds ts)) hS
    have cv : Convex ℝ S := (convex_ball _ _).inter
      ((convex_Ioi _).linear_preimage (LinearMap.fst ℝ ℝ ℝ))
    obtain ⟨z,hz,e⟩ := cv.isPreconnected.intermediate_value hx hy
      (fun _ h => (cont h.2).continuousWithinAt) (show t ∈ Icc _ _ from ⟨fx,fy⟩)
    exact ⟨z,sub hz,e⟩
  obtain ⟨x,hx,hf⟩ := exists_seq_forall_of_frequently
    (freq.and_eventually ((thin a).eventually (eventually_lt_nhds tp)))
  have g (n) : scale (load (x n)) < rate (x n) :=
    lt_of_lt_of_eq (hf n).2 (hf n).1.symm
  refine ⟨load ∘ x, fun n => (floor_gt.mp (g n)).1, (thin a).comp hx, ?_, tp, ?_⟩
  · simp only [Function.comp_apply, charge]
    exact ((continuous_snd.tendsto _).comp (hx.mono_right nhdsWithin_le_nhds)).pow 4
  · exact tendsto_const_nhds.congr fun n => (hf n).1.symm.trans (floor_eq (g n))

variable [Primaries]

private theorem le_cluster (hr : MapClusterPt r (atZero a) rate)
    (hs : MapClusterPt s (atZero a) rate) (hr0 : 0 ≤ r) : s ≤ r := by
  by_contra! h
  obtain ⟨t,rt,ts⟩ := exists_between h
  obtain ⟨u,tu,us⟩ := exists_between ts
  obtain ⟨_,p⟩ := between hr hs hr0 _ rt ts
  obtain ⟨_,q⟩ := between hr hs hr0 _ (rt.trans tu) us
  exact tu.ne (Primaries.limit p q)

/-- Edge value, continued into the half-space. -/
def extended (x : Knob) := limUnder (𝓝[upper] x) rate

theorem tends (a : ℝ) : Tendsto rate (atZero a) (𝓝 (extended (0,a))) := by
  have := neBot a
  have ev : ∀ᶠ x in atZero a, rate x ∈ Icc 0 1 :=
    .of_forall fun _ => ⟨(scale_pos _).le.trans (floor_ge ..),floor_le ..⟩
  obtain ⟨r,hr,h⟩ := isCompact_Icc.exists_mapClusterPt_of_frequently ev.frequently
  have t := isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt ev fun _ hs k =>
    le_antisymm (le_cluster h k hr.1) (le_cluster k h hs.1)
  rw [extended,t.limUnder_eq]
  exact t

end Edge

def rate (x : Knob) := Edge.extended (max x.1 0,x.2)

theorem rate_pos_width {x : Knob} (hx : 0 < x.1) : rate x = floorRate base (load x) := by
  have : (𝓝[Edge.upper] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (subset_closure hx)
  rw [rate,max_eq_left hx.le,Prod.mk.eta]
  exact Tendsto.limUnder_eq ((Edge.cont hx).continuousWithinAt (s := Edge.upper))

section

variable [Primaries]

theorem rate_lim (a : ℝ) : Tendsto Edge.rate (Edge.atZero a) (𝓝 (rate (0,a))) := by
  simpa only [rate,max_self] using Edge.tends a

theorem start : rate (0,0) = 1 := tendsto_nhds_unique ((rate_lim 0).comp (Edge.along 0))
  (tendsto_const_nhds.congr fun v => (floor_bottom _ ((load_zero (v,0)).mpr rfl)).symm)

theorem rate_cont (a : ℝ) : ContinuousAt rate (0,a) := by
  intro W hW
  obtain ⟨V,hV,c,s⟩ := exists_mem_nhds_isClosed_subset hW
  have ev : ∀ᶠ x in 𝓝 (0,a), x ∈ Edge.upper → Edge.rate x ∈ V :=
    eventually_nhdsWithin_iff.mp (rate_lim a hV)
  have t : Tendsto (fun x : Knob => ((0:ℝ),x.2)) (𝓝 (0,a)) (𝓝 (0,a)) :=
    tendsto_const_nhds.prodMk_nhds continuousAt_snd
  show ∀ᶠ x in 𝓝 (0,a), rate x ∈ W
  filter_upwards [ev,t.eventually (eventually_eventually_nhds.mpr ev)] with x g h
  apply s
  rcases lt_or_ge 0 x.1 with hx|hx
  · rw [rate_pos_width hx]; exact g hx
  · have := Edge.neBot x.2
    rw [rate,max_eq_right hx]
    exact c.mem_of_tendsto (Edge.tends x.2) (eventually_nhdsWithin_iff.mpr h)

theorem rate_le (a : ℝ) : rate (0,a) ≤ 1 := by
  have := Edge.neBot a
  exact le_of_tendsto (rate_lim a) (.of_forall fun _ => floor_le ..)

end

/-! Large amplitude forces small edge rate by the primary charge bound.
Small rate forces large length. -/

theorem long (B : ℝ) : ∃ δ > 0, ∀ p : Plane, Clear p → base.κ p < δ → B ≤ base.c p := by
  refine ⟨Real.exp (-100*(B+5)),Real.exp_pos _, fun p h f => ?_⟩
  have l := h.success.length (by rarith [h.rate,scale_pos p])
  rarith [l.1, (Real.log_lt_iff_lt_exp h.success.κ_pos).mpr f]

theorem decay [Primaries] (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ a in atTop, rate (0,a) < ε := by
  let d := ε/2
  let B := -(50 * (10 - Real.log d) + 4)
  have g : Tendsto (fun a : ℝ => Real.exp B ^ 2 * a^4) atTop atTop :=
    (tendsto_pow_atTop (by decide : 4 ≠ 0)).const_mul_atTop (by positivity)
  filter_upwards [g.eventually (eventually_gt_atTop 1)] with a ha
  have := Edge.neBot a
  refine lt_of_le_of_lt (le_of_tendsto (rate_lim a) ?_) (half_lt_self hε)
  have hd : 0 < d := half_pos hε
  have t := ((continuous_snd.tendsto (0,a)).mono_left (nhdsWithin_le_nhds (s := Edge.upper)))
  filter_upwards [((t.pow 4).const_mul (Real.exp B ^ 2)).eventually (eventually_gt_nhds ha),
    (Edge.thin a).eventually (eventually_lt_nhds hd)] with x hg hx
  by_contra! bad
  let p := load x
  have gap : scale p < floorRate base p := lt_trans hx bad
  obtain ⟨s,h⟩ := floor_gt.mp gap
  have lo : d < base.κ p := lt_of_lt_of_eq bad (floor_eq gap)
  have l := s.inbound.r_lower (right_mem_Icc.mpr s.inbound.lt.le)
  rw [s.peak_eq] at l
  have b : B ≤ (base.peak p).o.r := by
    dsimp only [B]
    rarith [l,Real.log_le_log hd lo.le,(s.length (by rarith [h,s.κ_pos])).2]
  apply s.charge.not_ge
  rw [show mass 0 (pulse p) = x.2^4 from charge x]
  exact le_trans (le_of_lt hg) (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr b) _) (by positivity))

/-- Positive widths near the diagonal, up to criticality,
give accessible shots. -/
theorem corridor [Primaries] {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ x ∈ Icc 0 a, 0 < rate (0,x)) :
    ∀ᶠ x : Knob in 𝓝 (0,a), 0 < x.1 → Clear (load x) := by
  suffices g : ∀ᶠ x in 𝓝 (0,a), ∀ s ∈ Icc 0 1, 0 < x.1 →
      scale (ramp (load x) s) < floorRate base (ramp (load x) s) from
    g.mono fun _ k p s hs => k s hs p
  refine ev_compact isCompact_Icc fun s hs => ?_
  have t : Tendsto (fun z : Knob × ℝ => ramp z.1 z.2)
      (𝓝 ((0,a),s)) (𝓝 (0,a*s)) :=
    continuousAt_fst.fst.prodMk (continuousAt_fst.snd.mul continuousAt_snd)
  have f := h (a*s) ⟨mul_nonneg ha hs.1,mul_le_of_le_one_right ha hs.2⟩
  have v : ∀ᶠ x in Edge.atZero (a*s), scale (load x) < Edge.rate x :=
    (Edge.thin _).eventually_lt (rate_lim _) f
  filter_upwards [t.eventually (eventually_nhdsWithin_iff.mp v)] with z g w
  rw [show ramp (load z.1) z.2 = load (ramp z.1 z.2) from Prod.ext rfl (mul_assoc ..)]
  exact g w

end PRS.Shooter
end

/-! ## Additional geometry -/

namespace Sphere.Shooting
open scoped DecArith

theorem Point.core_extend {g : ℝ → Point} {S : Set ℝ} (cv : Convex ℝ S)
    (h : ∀ t ∈ S, Point.Rates g t ∧ (g t).Lock ∧ (g t).Positive ∧ (g t).f = 0)
    {a b : ℝ} (ha : a ∈ S) (start : (g a).Core a) (hb : b ∈ S) :
    (g b).Core b := by
  have vac (t : ℝ) (ht : t ∈ S) : (g t).k = (g t).x ∧ (g t).G = 1 ∧ (g t).dk = 1 := by
    obtain ⟨_,L,_,f⟩ := h t ht
    obtain ⟨_,C,N,W⟩ := Point.vacuum f
    rw [Point.lock_iff,N,W,mul_zero,add_zero,add_zero,add_zero] at L
    exact ⟨L.1,L.2,by rw [Point.dk,L.2,C]; rarith⟩
  have k (t : ℝ) (ht : t ∈ S) : (g t).k = t+1 := by
    have e := constant (f := fun t => (g t).k - t) cv ht ha fun y hy =>
      ((h y hy).1.dk.sub (hasDerivAt_id' y)).congr_deriv (by rw [(vac y hy).2.2,sub_self])
    rarith [e,start.k]
  have l (t : ℝ) (ht : t ∈ S) : t < 0 ∧ (g t).l = -1/t := by
    have P : 2*(g t).p = -t := by
      have e := (vac t ht).1
      rw [Point.x,k t ht] at e
      rarith [e]
    have n : t < 0 := by rarith [P,(h t ht).2.2.1.p]
    have G := (vac t ht).2.1
    rw [Point.G] at G
    exact ⟨n,(eq_div_iff n.ne).mpr (by rarith [P*(g t).l,G])⟩
  refine ⟨(l b hb).1,?_,k b hb,?_,(l b hb).2,(h b hb).2.2.2⟩
  · have e := (g b).G_eq
    rw [(vac b hb).2.1,← (vac b hb).1,k b hb] at e
    rarith [e]
  · have e := constant (f := fun t => (g t).r - Real.log (-t)) cv hb ha fun t ht =>
      ((h t ht).1.dr.sub ((hasDerivAt_id' t).neg.log
        (neg_ne_zero.mpr (l t ht).1.ne))).congr_deriv (by rw [(l t ht).2]; dsimp only [Pi.neg_apply]; ring)
    rarith [e,start.r]

namespace Primary

variable (p : Plane)

theorem upper_lt : upper p < 1.733 := by
  rw [upper,Real.sqrt_lt (by positivity) (by darith)]
  darith [pow_le_pow_left₀ (scale_pos p).le (scale_lt p).le 2]

theorem band_eq (h : p.2 ≠ 0) : prim p = Ioo (√3) (upper p) := by
  have hn : amp p ≠ 0 := div_ne_zero (mul_ne_zero (pow_ne_zero _ h) (Real.exp_ne_zero _))
    (Real.sqrt_pos.mpr (raw_mass p)).ne'
  rw [prim,pulse,occ_smul hn,raw,pack_occ (shelf_sub p)]

theorem prim_nonempty : (prim p).Nonempty ↔ p.2 ≠ 0 := by
  constructor
  · intro h e
    exact not_nonempty_empty ((prim_empty p e) ▸ h)
  · exact fun h => (band_eq p h).symm ▸ nonempty_Ioo.mpr (upper_lo p)

end Primary

namespace Launch.Success

open Primary

variable {L : Launch} {p : Plane} (h : L.Success p) {y : ℝ}
include h

theorem live : L.κ p < 1 ↔ p.2 ≠ 0 :=
  h.active.symm.trans (prim_nonempty p)

theorem q_floor (lo : -6 ≤ y) (hy : y ≤ L.c p) : -20 < (L.incoming p y).q := by
  have f : (-6:ℝ) ≤ -4 := by rarith
  have e := h.q_mono.monotoneOn (lo.trans hy) hy lo
  rarith [e,(h.core f).q]

private theorem empty_cap : -3.5 < L.c p ∧ ∀ y ≤ -3.5, (L.incoming p y).Core y := by
  let b := L.yin p 2
  obtain ⟨hb,e⟩ := h.yin_spec (by rarith : (0:ℝ) ≤ 2)
  have start : -4 ≤ b := (h.q_mono.le_iff_le h.inbound.lt.le hb).mp
    (by rarith [h.inbound.core.q,e])
  have vac (t : ℝ) (tb : t ≤ b) : (L.incoming p t).f = 0 := by
    ext z
    by_contra n
    have ht := tb.trans hb
    have g := (h.run ht).good
    have hz := (g.support _ n).1
    have l := (prim_lo p ((h.gas ht hz).mp ((g.nonneg z).lt_of_ne (Ne.symm n)))).2
    have f := h.q_mono.monotoneOn ht hb tb
    rarith [(div_lt_iff₀ hz).mp l,f,e,hz,sq_nonneg (z-2)]
  have cap (t : ℝ) (tb : t ≤ b) : (L.incoming p t).Core t :=
    Point.core_extend (convex_Iic b) (fun y yb =>
      let hy := le_trans yb hb
      ⟨(h.run hy).toRates,(h.point hy).lock,h.positive hy,vac y yb⟩)
      start h.inbound.core tb
  have lo : -3.5 < b := by
    change (L.incoming p b).q = _ at e
    darith [e,(cap b le_rfl).q,sq_nonneg (b+3)]
  exact ⟨lo.trans_le hb,fun _ hy => cap _ (hy.trans lo.le)⟩

theorem c_lower : -3.5 < L.c p := h.empty_cap.1

theorem core35 (hy : y ≤ -3.5) : (L.incoming p y).Core y := h.empty_cap.2 _ hy

theorem q_near (lo : L.c p - 0.05 ≤ y) (hi : y ≤ L.c p) : -1 < (L.incoming p y).q := by
  have ly : -4 ≤ y := by darith [h.c_lower,lo]
  have e := upper_slope (fun t => (L.incoming p t).q) 5 hi (fun _ ht =>
    ⟨_,(h.run ht.2).dq,by rarith [(h.inbound.interior ⟨ly.trans ht.1, ht.2⟩).k_lower]⟩)
  darith [e,h.inbound.root,lo]

end Launch.Success

end Sphere.Shooting

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
