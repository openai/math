module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Gangway
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.Transcript
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.GraphPreparation
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Ribbon
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Path

/-!
# Playing a pair

* Access values for each course on the parameter range of interest.
* Total error in using the scaled increment as tangent.
* Plugs of the incoming histories for every leg.
* Frame transfers of signals through Fast.
* Tracking quiet zones in transfers.

-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LayerGeneration.Z

open Set Filter VortexLayer Phys
open scoped Topology FastVector

/-! ## Pairs -/

/-- Both values of the pair are in scope. -/
structure Access (c : Course) (p : TierBudgets) (k : ℕ) (u : ℝ) : Prop where
  turns : c.turns u
  pair (i) : c.hits (p.pair u i)
  order : crudeOrder k ≤ c.k
  cost : c.A ∈ Icc (1:ℝ) (p.bond 130000)
  bound : c.r ≤ 1

lemma Eye.see_beta (i : Eye) (p : TierBudgets) (q : Frame) (t x) {v : Bool → R3 → R3}
    (hv : ∀ b, Differentiable ℝ (v b)) :
    i.see p (fun b => q.beta t x (v b)) = q.beta t x (i.see p v) := by
  cases i
  · rfl
  · dsimp only [Eye.see, step]
    rw [Frame.beta_smul _ _ _ _ ((hv _ _).sub (hv _ _)), Frame.beta_sub _ _ _ (hv _ _) (hv _ _)]

lemma Eye.see_along {p : TierBudgets} {u : ℝ} {c : Course}
    {A : Type*} [Sub A] [SMul ℝ A] (i : Eye) (hu : ∀ b, c.hits (p.pair u b))
    {f : ℝ → A} {P : A → Prop} (h : Along c f P) :
    P (i.see p fun j => f (p.pair u j)) := by
  cases i with
  | side i => exact h.base _ (hu i)
  | sec =>
    have hv : c.hits u := hu false
    have := h.sec _ _ hv (hu true)
    rw [p.pair_true_sub, inv_inv] at this
    exact this

lemma access_head (p : TierBudgets) (k : ℕ) {u : ℝ} (hu : |u| ≤ 0.80) :
    Access (head p k) p k u where
  turns := ⟨hu.trans (by dsimp [head]; norm_num), nofun⟩
  pair i := p.abs_pair_le hu i (by dsimp [head]; norm_num)
  order := le_rfl
  cost := by dsimp [head]; constructor <;> payfund []
  bound := by dsimp [head]; norm_num

lemma access_complete (p : TierBudgets) (k : ℕ) {u : ℝ} (hu : |u| ≤ 0.7) :
    Access (complete p k) p k u where
  turns := ⟨hu.trans (by dsimp [complete]; norm_num), nofun⟩
  pair i := p.abs_pair_le hu i (by dsimp [complete]; norm_num)
  order := le_rfl
  cost := by dsimp [complete]; constructor <;> payfund []
  bound := by dsimp [complete]; norm_num

lemma access_euler (p : TierBudgets) (k : ℕ) : Access (euler p k) p k 0 where
  turns := ⟨by simp [Course.hits, euler], fun _ => rfl⟩
  pair i := p.abs_pair_le (r := 0) (by simp) i (by dsimp [euler]; norm_num)
  order := le_rfl
  cost := by dsimp [euler]; constructor <;> payfund []
  bound := le_rfl

section
variable {p : TierBudgets} {k : ℕ} {u : ℝ} {c : Course}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ha : Access c p k u)
include ha

lemma Access.one (i) : |p.pair u i| ≤ 1 :=
  (ha.pair i).trans ha.bound

lemma Access.along {A : Type*} [Sub A] [SMul ℝ A] (i : Eye)
    {f : ℝ → A} {P : A → Prop} (h : Along c f P) :
    P (i.see p fun j => f (p.pair u j)) :=
  i.see_along ha.pair h

variable {f : Fam E} {t : ℝ} {S : Set R3}

lemma Access.error (hf : Shot c f t S) :
    JetBoundOn (crudeOrder k) 1 1
      (step p (fun i => f (p.pair u i) t) - dParam f u t) S
      ((p.bond 144500)⁻¹) := by
  have he := hf.error _ _ ha.turns (ha.pair true)
  rw [p.pair_true_sub] at he
  have h := he.const_smul p.factor
  rw [
    (show (fun x => p.factor • (f (p.pair u true) t - f u t -
          p.factor⁻¹ • dParam f u t) x) =
        step p (fun i => f (p.pair u i) t) - dParam f u t by
      ext; simp [step, TierBudgets.pair, smul_sub,
        smul_inv_smul₀ (p.pos _).ne'])] at h
  exact (h.order ha.order).weaken (by payfund [ha.cost.1, ha.cost.2])

lemma Access.jet (hf : Shot c f t S) (i : Eye) :
    JetBoundOn (crudeOrder k) 1 1 (i.see p fun j => f (p.pair u j) t) S (2*c.A) := by
  have le : (p.bond 144500)⁻¹ ≤ c.A := by payfund [ha.cost.1]
  cases i with
  | side i =>
    exact ((hf.base _ (ha.pair i)).order ha.order).weaken (by payfund [ha.cost.1])
  | sec =>
    have h := ((ha.error hf).weaken le).add ((hf.tan _ ha.turns).order ha.order)
    simpa [two_mul, Eye.see] using h

end

/-! ## Hypotheses for graph propagation -/

/-- Forcing agrees with scan. -/
structure Driven (d : Rigging) (k : ℕ) (vis : Bool) (s : Scan) (f : Pool) : Prop where
  viscous : vis = true →
    (∃ Λ D, s.OK d.p d.plan Λ k D) ∧ f.Driven d s
  euler : vis = false →
    (∃ Λ, ∀ u : ℝ, |u| ≤ 1 → EulerData d.p d.plan Λ k (s.pt u)) ∧
      f.Rivals d s

/-- Physical and scale hypotheses throughout an interval. -/
structure Play (d : Rigging) (k : ℕ) (j : Part) (l : Leg) (c : Course)
    (u : ℝ) (s : Scan) (f : Pool) (g : Plot) : Prop where
  ok : l.OK d j c.vis
  access : Access c d.p k u
  driven : Driven d k c.vis s f
  flows : f.Flows c d.L l.I
  works : g.Works (l.frame d j) f c d.L d.H l.I (j.lit d)
  size : g.Small c l.I (j.lit d) l.M
  light : l.fast = false → f.Light c d.L d.R l.I
  quick : l.fast = true → c = head d.p k ∧ ∃ u₀,
    Fast d k f (l.frame d j) (j.lit d) g u₀

section
variable {d : Rigging} {k : ℕ} {s : Scan} {j : Part}

private lemma Play.slower {l : Leg} {c u f g}
    (h : Play d k j l c u s f g) (l' : Leg)
    (ok : l'.OK d j c.vis) (sub : l'.I ⊆ l.I)
    (slow : l.fast = false) (slow' : l'.fast = false) (big : l.M ≤ l'.M) :
    Play d k j l' c u s f g where
  ok := ok
  access := h.access
  driven := h.driven
  flows := h.flows.mono sub
  works := by
    simpa only [Leg.frame, slow, slow'] using h.works.mono sub
  size u hu _ ht x hx := (h.size u hu _ (sub ht) x hx).trans big
  light _ := (h.light slow).mono sub
  quick hf := by simp [slow'] at hf

variable {Λ : Carriers} {D : Design} {v : Tape} {u₀ : ℝ → R3 → R3}

lemma quick (hv : v.Early d s k u₀) (j : Part) :
    Fast d k v.toPool (j.fast d) (j.lit d) (j.swift v) u₀ := by
  cases j
  · exact hv.fastU
  · exact hv.fastT

lemma early_plot (hv : v.Early d s k u₀) (j : Part) :
    EarlyPlot d k v.toPool (j.slow d) (j.lit d) (j.plot v) := by
  cases j
  · exact hv.slowU
  · exact hv.slowT

variable (hd : d.OK) (hs : s.OK d.p d.plan Λ k D) {u : ℝ}
include hs

private lemma tape_driven (hv : v.Driven d s) :
    Driven d k true s v.toPool where
  viscous _ := ⟨⟨_, _, hs⟩, hv⟩
  euler he := by cases he

include hd

lemma playFast (hv : v.Early d s k u₀) (hu : |u| ≤ 0.80) (j : Part) :
    Play d k j (fastLeg d) (head d.p k) u s v.toPool (j.swift v) where
  ok := fast_ok hd j
  access := access_head d.p k hu
  driven := tape_driven hs hv.toDriven
  flows := hv.flows.mono (Icc_subset_Icc le_rfl hd.gb)
  works := (quick hv j).works
  size u hu t ht x hx := ((quick hv j).size u hu t ht x hx).trans
    (by dsimp [fastCost, fastLeg]; payfund [])
  light h := by cases h
  quick _ := ⟨rfl, _, quick hv j⟩

lemma playEarly (hv : v.Early d s k u₀) (hu : |u| ≤ 0.80) (j : Part) :
    Play d k j (earlyLeg d) (head d.p k) u s v.toPool (j.plot v) where
  ok := early_ok hd j
  access := access_head d.p k hu
  driven := tape_driven hs hv.toDriven
  flows := hv.flows.mono (Icc_subset_Icc hd.rg le_rfl)
  works := (early_plot hv j).works
  size u hu t ht x hx := ((early_plot hv j).size u hu t ht x hx).trans
    (by dsimp [earlyLeg]; payfund [])
  light _ := hv.light
  quick h := by cases h

lemma playCooling (hv : v.Early d s k u₀) (hu : |u| ≤ 0.80) (j : Part) :
    Play d k j (cooling d) (head d.p k) u s v.toPool (j.plot v) :=
  (playEarly hd hs hv hu j).slower _ (cooling_ok hd j) .rfl rfl rfl
    (by dsimp [cooling, earlyLeg]; payfund [])

variable (hv : v.Late d s k)
include hv

lemma playLate (hu : |u| ≤ 0.7) :
    Play d k .T (lateLeg d) (complete d.p k) u s v.toPool v.slowT where
  ok := late_ok hd
  access := access_complete d.p k hu
  driven := tape_driven hs hv.toDriven
  flows := hv.flows.mono (Icc_subset_Icc hd.rb le_rfl)
  works := hv.works
  size u hu t ht x hx := (hv.size u hu t ht x hx).trans
    (by dsimp [lateLeg]; payfund [])
  light _ := hv.light
  quick h := by cases h

lemma playFreeze :
    Play d k .T (freezeLeg d) (complete d.p k) 0 s v.toPool v.slowT :=
  (playLate hd hs hv (u := 0) (by norm_num)).slower _ (freeze_ok hd)
    (Icc_subset_Icc le_rfl hd.sf) rfl rfl (by dsimp [freezeLeg, lateLeg]; payfund [])

lemma playCompare :
    Play d k .T (compareLeg d) (complete d.p k) 0 s v.toPool v.slowT :=
  (playLate hd hs hv (u := 0) (by norm_num)).slower _ (compare_ok hd true)
    (Icc_subset_Icc hd.b_s le_rfl) rfl rfl (by dsimp [compareLeg, lateLeg]; payfund [])

omit hs hv
variable (he : ∀ u : ℝ, |u| ≤ 1 → EulerData d.p d.plan Λ k (s.pt u))
    {q : Plane} {e : Rival} (hr : e.Good q d s k)
include he hr

lemma playEuler :
    Play d k .T (eulerLeg d) (euler d.p k) 0 s e.toPool e.plot where
  ok := euler_ok hd
  access := access_euler d.p k
  driven := ⟨nofun, fun _ => ⟨⟨_, he⟩, hr.toRivals⟩⟩
  flows := hr.flows
  works := hr.works
  size u hu t ht x hx := (hr.size u hu t ht x hx).trans
    (by dsimp [eulerLeg]; payfund [])
  light _ := hr.light
  quick h := by cases h

lemma playRival :
    Play d k .T (compareLeg d) (euler d.p k) 0 s e.toPool e.plot :=
  (playEuler hd he hr).slower _ (compare_ok hd false) .rfl rfl rfl
    (by dsimp [compareLeg, eulerLeg]; payfund [])

end

/-! ## Quiet localization and horizontal rigidity

Trails keep a quiet radius (ordinary label distances wrapped
around the room). We spend a small fixed radius in each step.

Maps like bind or wind carry horizontal disks by exact translation.
We check that proximity of transverse points on such disks,
needed to claim quiet spectrum, carries through to the port. The
disk observation is also used directly to transfer horizontal gauges.

-/

open Rigging

namespace Part

variable (j : Part)

/-- Transverse room proximity. For T this is Reg.near. -/
def quiet (d : Rigging) (x : R3) (r : ℝ) :=
  ∃ y ∈ (j.body d).room true, dist (hor x) (hor y) ≤ r

/-- For the spectrum near quiet points; or the unrestricted spectrum. -/
def trail (d : Rigging) (silent : Bool) (hot r : ℝ) :=
  {x | x ∈ j.hearth d hot ∧ (silent = true → j.quiet d x r)}

variable {d : Rigging} {x : R3} {a b r s : ℝ}

private lemma tube {p q : R3} (e : hor p = hor q) (mem : q ∈ VortexWinding.ctube 1 1) :
    p ∈ VortexWinding.ctube 1 1 := by
  change |hor p 0| ≤ 1 ∧ |hor p 1| ≤ 1
  rw [e]
  exact mem

lemma quiet_point (hx : j.quiet d x r) :
    ∃ X, dist (hor x) X ≤ r ∧ put X (x 2) ∈ (j.body d).room true := by
  obtain ⟨y, mem, le⟩ := hx
  refine ⟨_, le, tube ?_ mem⟩
  simp only [map_sub, Flat.model, hor_zoom, hor_put]

variable (hd : d.OK)
include hd

lemma trail_box {silent w} (hx : x ∈ j.trail d silent a r)
    (num : b ≤ a - 0.0001 ∧ w ≤ 1e4 ∧ w + r ≤ s) :
    box x (j.width d) w ⊆ j.trail d silent b s := by
  intro y hy
  refine ⟨j.shift hd hx.1 ⟨num.1, num.2.1⟩ hy, fun hs => ?_⟩
  obtain ⟨z, hz, le⟩ := hx.2 hs
  have yx : dist (hor y) (hor x) ≤ w := by
    rw [dist_eq_norm, ← map_sub]; exact hor_le_of_mem_box hy
  exact ⟨_, hz, (dist_triangle ..).trans ((add_le_add yx le).trans num.2.2)⟩

lemma rigid {Φ : R3 → R3} {v} (h : Rigging.Maps (j.body d) Φ v)
    (hx : x ∈ j.hearth d 0.15)
    {X : R2} (hX : dist (hor x) X ≤ 4000) :
    Φ (put X (x 2)) = Φ x + (put X (x 2) - x) ∧
    ∀ k, tilt Φ k (put X (x 2)) = tilt Φ k x := by
  let S := box x (j.width d) 5000
  have sub : S ⊆ (j.body d).dom :=
    (j.shift hd hx (by norm_num)).trans (j.lit_chart hd)
  have left : S ∈ 𝓝 x := box_nhds (center_mem_box.mpr (le_refl _)) (by norm_num)
  have right : S ∈ 𝓝 (put X (x 2)) := box_nhds (put_box x hX _) (by norm_num)
  exact ⟨h.shift convex_box sub (mem_of_mem_nhds left) (mem_of_mem_nhds right) (put_2 ..),
    h.tilt_shift convex_box sub left right (put_2 ..)⟩

lemma bind_quiet (hx : x ∈ T.hearth d 0.15) (near : T.quiet d x 4000) :
    U.quiet d (d.bind x) 4000 := by
  obtain ⟨X, le, mem⟩ := T.quiet_point near
  refine ⟨_, hd.bind_room true mem, ?_⟩
  rw [(T.rigid hd hd.insertion.maps hx le).1, map_add, map_sub, hor_put,
    dist_comm, dist_eq_norm, add_sub_cancel_left]
  rwa [← dist_eq_norm, dist_comm]

lemma wind_quiet (hx : x ∈ U.hearth d 0.15) (near : U.quiet d x 4000) :
    2.5 * d.port.e ≤ d.h * d.wind x 0 := by
  obtain ⟨X, le, mem⟩ := U.quiet_point near
  have price : d.h * (put X (x 2) - x) 0 ≤ d.port.e := by
    have dy : (put X (x 2) - x) 0 ≤ 4000 :=
      (le_abs_self _).trans ((PiLp.norm_apply_le _ _).trans (by
        simpa only [box_one, Metric.mem_closedBall, dist_eq_norm] using put_box x le 1))
    exact (mul_le_mul_of_nonneg_left dy (by payfund [hd.pitch])).trans
      (by payfund [hd.pitch, hd.δ_range])
  have h := (abs_le.mp (hd.exit.room true _ mem)).1
  rw [(U.rigid hd hd.exit.maps hx le).1] at h
  change -(0.4 * d.port.e) ≤ d.h * (d.wind x 0 + (put X (x 2) - x) 0) - 4 * d.port.e at h
  linarith only [h, price, show 0 ≤ d.port.e by payfund [hd.δ_range]]

end Part

/-! ## Turning the signal

Before graph transport the longitude entries vanish, and we can convert
the state itself by a matrix.

* At release: wound port cells to U, then to T by binding.
* Throughout Fast: T follows U with a small tilt.
* At end of Fast: change to the slow-moving frame. Its axes are very
  different; however the combined price with the new impulse unit is
  cheap enough for the next Leg.

-/

/-- From port components to vanishing-longitude state. -/
def stow (r : ℝ) (b : R2) : (R3 × R3) →L[ℝ] GS :=
  GS.packL.comp <|
    ((transp (ramp r b)).comp (.fst _ _ _)).prod
      (((aft r b).comp (.snd _ _ _)).prod 0)

lemma stow_apply (r : ℝ) (b : R2) (v : R3 × R3) :
    stow r b v = GS.pack (transp (ramp r b) v.1) (aft r b v.2) 0 0 := rfl

lemma norm_stow_le (r : ℝ) (b : R2) :
    ‖stow r b‖ ≤ 2 * (max 1 |r| + ‖b‖) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  refine (GS.packL.le_opNorm (transp (ramp r b) v.1, aft r b v.2, 0)).trans ?_
  pay [GS.norm_packL_le, norm_transp (ramp r b), norm_ramp_le r b, norm_aft_le r b]

def turn (r : ℝ) (b : R2) : GS →L[ℝ] GS :=
  (stow r b).comp (GS.m.prod GS.w)

lemma norm_turn_le (r : ℝ) (b : R2) :
    ‖turn r b‖ ≤ 2 * (max 1 |r| + ‖b‖) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  refine ((stow r b).le_opNorm (GS.m v, GS.w v)).trans ?_
  pay [norm_stow_le r b, GS.norm_m_le, GS.norm_w_le]

private def preFlat (q : Frame) (v : Tape) (t u : ℝ) :=
  q.still t (v.m u t) (v.w u t)

private lemma pack_scale (a : ℝ) (m w : R3) :
    GS.pack (a • m) (a • w) 0 0 = a • GS.pack m w 0 0 := by
  simpa using map_smul GS.packL a (m, w, 0, 0)

section
variable {q : Frame} {v : Tape} {t u r g : ℝ} {x : R3} {b : R2}

/-- Transfer by a triangular change of frame. -/
private lemma from_stow {D : Mat 3 3} {M W : ℝ} {z : R3}
    (pt : q.F t x = z) (mat : q.col t x = D * ramp r b) (nz : r ≠ 0)
    (nm : (q.m t)⁻¹ = g * M) (nw : q.k t / q.m t = g * (W * r)) :
    preFlat q v t u x = g • stow r b
      (M • transp D (v.m u t z), W • D.inverse (v.w u t z)) := by
  simp only [preFlat, Frame.still, pt, Frame.pullM, Frame.pullW, stow_apply, mat,
    nm, nw, ← pack_scale, aft_eq nz, mat_inverse_mul_rev, transp_mul,
    mul_apply_eq_comp, map_smul, smul_apply, smul_smul]

private lemma from_turn {q' : Frame} {p : TierBudgets} {i : Eye} {y : R3}
    (pt : q.F t x = q'.F t y) (mat : q.col t x = q'.col t y * ramp r b) (nz : r ≠ 0)
    (nm : (q.m t)⁻¹ = g * (q'.m t)⁻¹)
    (nw : q.k t / q.m t = g * (q'.k t / q'.m t * r)) :
    i.see p (fun s => preFlat q v t (p.pair u s) x) =
      (g • turn r b) (i.see p (fun s => preFlat q' v t (p.pair u s) y)) := by
  rw [← Eye.see_map]
  congr 1
  funext s
  rw [from_stow pt mat nz nm nw]
  simp only [smul_apply, turn, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    preFlat, Frame.still, GS.m_pack, GS.w_pack]
  rfl

end

variable {d : Rigging}

private lemma read {q v t u x S} {g : Plot}
    (hr : g.Reads q (Tape.toPool v) u t S) (h : g.ℓ u t = 0) (hx : x ∈ S) :
    g.gs u t x = preFlat q v t u x := by
  have hf : g.forward q u t x = x := by simp [Plot.forward, h]
  have eq := hr.encode x hx
  rw [hf] at eq
  rw [eq]
  change q.readState t (v.m u t) (v.w u t) (g.ℓ u t) x = _
  rw [h, Frame.readState_zero]
  rfl

/-- Package the two cell signals for an increment or side. -/
def Eye.take (i : Eye) (p : TierBudgets) (z : Bool → Purify.Pair) : Purify.Pair where
  m x := i.see p (fun b => (z b).m x)
  W x := i.see p (fun b => (z b).W x)

lemma Eye.take_pair (i : Eye) (p : TierBudgets) (z : Bool → Purify.Pair) (x : R3) :
    ((i.take p z).m x, (i.take p z).W x) =
      i.see p (fun b => ((z b).m x, (z b).W x)) := by
  cases i <;> rfl

def Eye.port (i : Eye) (d : Rigging) (v : Tape) (u : ℝ) :=
  i.take d.p (fun b => v.dock d (d.p.pair u b))

/-- Ratio of vertical units slow to fast at g. -/
def aspect (d : Rigging) := d.Q / d.R d.g ^ 3

/-- Ratio of impulse units fast to slow at g. -/
def gain (d : Rigging) := d.p.a / d.Sc^2 * d.R d.g ^ 3

variable {k : ℕ} {v : Tape} {s : Scan} {u₀ : ℝ → R3 → R3}
    (hd : d.OK) (hv : v.Early d s k u₀)
    {t u : ℝ} (ht : t ∈ Icc release d.g)
    (hu : ∀ b, |d.p.pair u b| ≤ 0.85)
    {x : R3}
include hv hu

include ht in
private lemma fast_read (j : Part) (hx : x ∈ j.lit d) (i : Eye) :
    i.state d.p (j.swift v) u t x =
      i.see d.p (fun b => preFlat (j.fast d) v t (d.p.pair u b) x) := by
  rw [Eye.state, Eye.see_apply]
  congr 1
  have w := (quick hv j).works
  exact funext fun b =>
    read (w.reads _ ht _ (hu b)) (w.fixed _ (hu b) rfl t ht) hx

include hd

lemma release_read (hx : x ∈ d.litU) (i : Eye) :
    i.state d.p v.fastU u release x =
      stow d.q⁻¹ (tilt d.wind d.Q⁻¹ x)
        ((i.port d v u).m (d.wind x), (i.port d v u).W (d.wind x)) := by
  refine (fast_read hv (left_mem_Icc.mpr hd.rg) hu .U hx i).trans ?_
  rw [Eye.port, Eye.take_pair, ← Eye.see_map]
  congr 1
  have dom : x ∈ d.U.dom := Part.U.lit_chart hd hx
  funext b
  rw [← one_smul ℝ (stow _ _ _)]
  refine from_stow (q := d.fastU) (t := release) (g := 1) (M := (d.p.a * d.h^3)⁻¹) (W := d.p.a⁻¹)
    (hd.exit.place x dom) (hd.col_wind dom) (by payfund [hd.q]) ?_ ?_
  · change (d.p.a / d.Sc^2)⁻¹ = _
    payfund [hd.pitch]
  · change d.Q⁻¹ / (d.p.a / d.Sc^2) = _
    payfund [hd.pitch, hd.q]

private lemma graph_read (j : Part) (hx : x ∈ j.lit d) (i : Eye) :
    i.state d.p (j.plot v) u d.g x =
      i.see d.p (fun b => preFlat (j.slow d) v d.g (d.p.pair u b) x) := by
  rw [Eye.state, Eye.see_apply]
  congr 1
  exact funext fun b => read ((early_plot hv j).works.reads _ (left_mem_Icc.mpr hd.gb) _ (hu b))
    ((early_plot hv j).start _ (hu b)) hx

omit hv hu in
lemma bind_lit (hx : x ∈ d.litT) : d.bind x ∈ d.litU := by
  change 0.1 ≤ d.n.U.hot _
  rw [hd.insertion.bind _ (Part.T.lit_chart hd hx)]
  norm_num

include ht in
lemma fast_bind (hx : x ∈ d.litT) (i : Eye) :
    i.state d.p v.fastT u t x =
      turn 1 (tilt d.bind d.Q⁻¹ x) (i.state d.p v.fastU u t (d.bind x)) := by
  refine (fast_read hv ht hu .T hx i).trans (Eq.trans ?_
    (congrArg (turn 1 (tilt d.bind d.Q⁻¹ x)) (fast_read hv ht hu .U (bind_lit hd hx) i).symm))
  have dom := Part.T.lit_chart hd hx
  rw [← one_smul ℝ (turn _ _)]
  refine from_turn rfl (hd.col_bind true ⟨ht.1, ht.2.trans hd.gs⟩ dom) one_ne_zero ?_ ?_
  · rw [one_mul]
    exact Eq.trans (b := (d.p.a / d.Sc^2)⁻¹) rfl rfl
  · rw [one_mul, mul_one]
    exact Eq.trans (b := d.Q⁻¹ / (d.p.a / d.Sc^2)) rfl rfl

lemma change_frame (j : Part) (hx : x ∈ j.lit d) (i : Eye) :
    i.state d.p (j.plot v) u d.g x =
      gain d • turn (aspect d) 0 (i.state d.p (j.swift v) u d.g x) := by
  rw [graph_read hd hv hu j hx, fast_read hv (right_mem_Icc.mpr hd.rg) hu j hx]
  have eq : (j.slow d).col d.g x = (j.fast d).col d.g x * ramp (aspect d) 0 := by
    have er : ramp (aspect d) 0 = vertScale (aspect d) := by
      ext a : 1
      rw [ramp_apply, smul_zero, add_zero, vertScale_apply]
    change fderiv ℝ ((j.chart d).F d.g) x * vertScale (d.R d.g^3)⁻¹ =
      fderiv ℝ ((j.chart d).F d.g) x * vertScale d.Q⁻¹ * _
    have : d.Q⁻¹ * aspect d = (d.R d.g ^ 3)⁻¹ := by
      unfold aspect
      payfund [hd.r_at_g, hd.q, hd.pitch]
    rw [er, mul_assoc, ← this, ← vertScale_comp]; rfl
  rw [← smul_apply]
  refine from_turn rfl eq ?_ ?_ ?_
  · unfold aspect; payfund [hd.r_at_g, hd.q, hd.pitch]
  · change (d.R d.g ^ 3)⁻¹⁻¹ = gain d * (d.p.a / d.Sc^2)⁻¹
    unfold gain; payfund [hd.r_at_g, hd.pitch]
  · change (d.R d.g ^ 3)⁻¹ / (d.R d.g ^ 3)⁻¹ =
      gain d * (d.Q⁻¹ / (d.p.a / d.Sc^2) * aspect d)
    unfold gain aspect
    payfund [hd.r_at_g, hd.pitch, hd.q]

end VorticityPreparation.LayerGeneration.Z

end

end OAI.MathematicalPhysics.NavierStokes
