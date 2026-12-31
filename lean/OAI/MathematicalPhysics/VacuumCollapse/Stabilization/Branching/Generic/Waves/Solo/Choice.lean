module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNearJet

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Solo.Clip
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Focus
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Solo

open scoped Names

open_stabilization_methods

/-!
# Polarization choice for single packets

Cd3, Cf, Xp2.
See also `Clip` (prices/qualities of completed packets).

From a requested event on the central ray we want a *real*
target polarization to be hit as demodulated leading limit of the
complex wave. The pertinent polarization law, also through
focus, is that Lorenz and a conformal pairing class are preserved.
We solve for the seed, noting also the post-focus complex scalar,
nonzero and independent of polarization. For genericity we are pre-focus
and the leading seed can be real.

Also we read the amplitude to joint first derivative for a single
row variation; near the central label the envelope was set up
constant at leading order so label drift does not enter.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Generic SmoothBranching.Generic.Waves

open Set Filter SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg Branching.WJ SmoothBranching.WJ Branching.Stab SmoothBranching.Stab SmoothBranching.Stab.Laser Branching.Stab.Laser SmoothBranching.Stab.Laser.Ray Branching.Stab.Laser.Ray Branching.Wedge SmoothBranching.Wedge Cal
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.Weyl.Fast
open scoped SmoothBranching.FastInstances.Normed WaveFast

sb_fix_matrix

local notation "δ" => Wedge.delta
local notation "Z" => V 4

open EAlg.Reduced

/-! ## Polarization choice -/

structure Pairing (u : Ten ℝ) (k : Z) (L : Mat 10 2) : Prop where
  good : Reduced.Good u
  ne : k ≠ 0
  null : quadChar (body u) k = 0
  lor (a) : proj2 u k *ᵥ (L *ᵥ a) = 0
  gram : ∃ d : ℝ, 0 < d ∧ ∀ a b, bil (tt u) (L *ᵥ a) (L *ᵥ b) = d * (a ⬝ᵥ b)

-- Also in Stretch namespace of Sense/Algebra.

lemma stretch_inv {T : M2} (h : Stretch T) :
    T * T⁻¹ = 1 ∧ T⁻¹ * T = 1 ∧ Stretch T⁻¹ := by
  obtain ⟨d, p, g⟩ := h
  have a : (d⁻¹ • Tᵀ) * T = 1 := by
    rw [smul_mul_assoc, g, inv_smul_smul₀ p.ne']
  have b := mul_eq_one_comm.mp a
  rw [Matrix.inv_eq_left_inv a]
  refine ⟨b, a, _, inv_pos.mpr p, ?_⟩
  rw [Matrix.transpose_smul, Matrix.transpose_transpose, smul_mul_assoc, b]

namespace Pairing

open Matrix
variable {u k L} (p : Pairing u k L)
include p

lemma sc (a) : sC u k *ᵥ (L *ᵥ a) = 0 :=
  (proj2_zero_iff p.good p.ne _).mp (p.lor a)

lemma stretch {fr} (s : IsScreen (body u) k fr) :
    Stretch (face u fr * L) := by
  let T := face u fr * L
  obtain ⟨d, hd, g⟩ := p.gram
  have e (a b) : bil (Tᵀ * T) a b = bil (d • 1) a b := by
    have h (z) := p.sc z
    simp only [sC, ← mulVec_mulVec] at h
    rw [bil, ← mulVec_mulVec, ← mv_dot, bil, smul_mulVec, one_mulVec,
      dotProduct_smul, smul_eq_mul, ← g]
    symm
    rw [bil, tt, smul_mulVec, dotProduct_smul, ← mulVec_mulVec, ← mulVec_mulVec, ← mv_dot,
      s.dewitt_dot p.good.det_ne p.ne p.null (h a) (h b), smul_eq_mul,
      inv_mul_cancel_left₀ (dvol_pos p.good.det_ne).ne']

    simp only [T, face, ← mulVec_mulVec]
  refine ⟨d, hd, ext_of_mulVec_single fun j => funext fun i => ?_⟩
  simpa only [bil, single_dotProduct, one_mul] using e (Pi.single i 1) (Pi.single j 1)

lemma hit {fr} (s : IsScreen (body u) k fr) (y) :
    ∃ a, sC u k *ᵥ (L *ᵥ a) = 0 ∧ face u fr *ᵥ (L *ᵥ a) = y :=
  ⟨(face u fr * L)⁻¹ *ᵥ y, p.sc _, by
    rw [mulVec_mulVec, mulVec_mulVec, (stretch_inv (p.stretch s)).1, one_mulVec]⟩

end Pairing

open Matrix in
lemma symb_eq (A : Mat 4 4) (k : Z) : symb A k = bil A k k := by
  simp only [symb, boxJet, bil, mulVec, dotProduct, Finset.mul_sum, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm ..

lemma null_symb {u k} (g : Reduced.Good u) (h : symb (psym u) k = 0) :
    quadChar (body u) k = 0 :=
  (bil_psym_zero g).mp ((symb_eq ..).symm.trans h)

variable {e : Cal.Env} {r : Rig e}

private lemma endpoint {D} {l : Z → LC SymIx ℝ} {x k y i M} (h : Focus.Follows D l x k y i M) :
    y ∈ D ∧ symb (l y).a i = 0 ∧ i ≠ 0 := by
  induction h with
  | trans => assumption
  | along s t x φ M wa =>
    obtain ⟨mem, _, h, tc⟩ := wa t right_mem_uIcc
    exact ⟨mem, h.self_of_nhds, fun e => tc (by simp [e, LC.tc, LC.vec])⟩

namespace Rig

abbrev u (r : Rig e) := r.τ.u.uncurry

lemma u_encode (r : Rig e) {x} (h : Good (r.u x)) : r.u x = encode (r.s.I x) := (encode_decode h).symm

lemma Solid.grad_event (h : r.Solid) :
    grad r.φ r.pose.e = r.pose.q r.s.site.shell r.pose.e :=
  let ⟨_, he⟩ := h.setup.valid.at_event
  h.setup.valid.grad_center he

open Matrix in
lemma Firm.follow [PolarAPI] (g : r.Firm) {x k y i M L}
    (h : Focus.Follows r.D r.C.l x k y i M) (p : Pairing (r.u x) k L) :
    Pairing (r.u y) i (M * L) := by
  obtain ⟨m, s, ne⟩ := endpoint h
  have cd {x} (hx : x ∈ r.D) := g.background.smooth (g.inner hx)
  have good (x) (hx : x ∈ r.D) : Good (r.u x) :=
    g.background.good (((r.M.mem_D ..).mp (g.inner hx)).1)
  have eq (x) : r.C.l x = form.lin ((Test.state r.τ x).1, j2 r.u x) := by
    rw [Test.state_eq]; exact (Test.l_eq ..).trans (by rw [Test.state_eq])

  have cu (x) (hx : x ∈ r.D) : ContDiffAt ℝ ∞ r.u x :=
    (cd hx).snd.fst.fst.congr_of_eventuallyEq (.of_forall fun _ => by dsimp only; rw [Test.state_eq]; rfl)
  obtain ⟨l, d, hd, b⟩ := h.polar g.fleet.openD
    (fun _ hx => (cd hx).fst.continuousAt.continuousWithinAt)
    (fun x hx => ((cu x hx).of_le (by decide)).contDiffWithinAt) good (fun x _ => eq x)
  rw [eq] at s
  refine ⟨good y m, ne, null_symb (good y m) s, fun a => ?_, ?_⟩
  · rw [← mulVec_mulVec]; exact l _ (p.lor _)
  · obtain ⟨c, hc, u⟩ := p.gram
    refine ⟨_, mul_pos hd hc, fun a e => ?_⟩
    rw [← mulVec_mulVec, ← mulVec_mulVec, b _ _ (p.lor _) (p.lor _), u, mul_assoc]

def L (r : Rig e) : Z → Mat 10 2 := (r.deck ⟨0, 0⟩).run.L 0 ∘ r.f.inv

variable {p : Dir e.θ} {gap : ℝ}

lemma Tuned.L (h : r.Tuned p) (g : 0 < gap) : (r.deck p).L 0 = r.L := by
  have m : (r.deck p).run.Same (r.deck ⟨0, 0⟩).run :=
    (r.deck ⟨0, 0⟩).vary_same p.ν p.song (r.deck p).dP
  rw [Rig.L, TailDeck.L, m.L_eq, (h.works g).ζ_zero]
  rfl

open Matrix in
lemma Tuned.pair (h : r.Tuned p) (g : 0 < gap) {x} (hx : x ∈ r.gate gap) :
    Pairing (r.u x) (grad r.φ x) (r.L x) := by
  have b := h.point g hx
  have e : (r.deck p).u 0 = r.u := TailDeck.u_zero _
  rw [← e, ← h.L g, ← phase_base _ _ _ (h.works g)]
  refine ⟨b.good, b.nonzero, null_symb b.good b.eik.eq, fun a => ?_, ?_⟩
  · change proj2 _ ((r.deck p).k 0 x) *ᵥ _ = _
    rw [mulVec_mulVec, b.lor.eq, Pi.zero_apply, zero_mulVec]
  · refine ⟨_, b.tt_pos, fun a c => ?_⟩
    rw [bil, mv_dot, mulVec_mulVec _ _ _, mulVec_mulVec]
    change _ ⬝ᵥ (r.deck p).gram 0 x *ᵥ c = _
    conv_lhs => rw [b.tt.eq, smul_mulVec, one_mulVec, dotProduct_smul]
    rfl

end Rig

/-! ## Complex-linear action of real matrices -/

section
open Matrix
variable {n m l : ℕ}

abbrev CM (n) := Fin n → ℂ

def liftC : V n →L[ℝ] CM n := fanout Complex.ofRealCLM

def act₀ (M : Mat n m) : CM m →L[ℝ] CM n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => M.map Complex.ofReal *ᵥ x
      map_add' := fun _ _ => mulVec_add ..
      map_smul' := fun _ _ => mulVec_smul .. }

def act : Mat n m →L[ℝ] CM m →L[ℝ] CM n :=
  LinearMap.toContinuousLinearMap
    { toFun := act₀
      map_add' := by
        intro A B
        ext1 x
        change (A + B).map Complex.ofReal *ᵥ _ = _
        rw [show (A + B).map Complex.ofReal = A.map Complex.ofReal + B.map Complex.ofReal
          by ext; simp, add_mulVec]
        rfl
      map_smul' := by
        intro c A
        ext1 x
        change (c • A).map Complex.ofReal *ᵥ _ = _
        rw [Matrix.map_smul Complex.ofReal c (fun _ => Complex.ofRealCLM.map_smul ..), smul_mulVec]
        rfl }

lemma act_smul (M : Mat n m) (c : ℂ) (x) : act M (c • x) = c • act M x :=
  mulVec_smul (M.map Complex.ofReal) c x

lemma act_liftC (M : Mat n m) (x) : act M (liftC x) = liftC (M *ᵥ x) :=
  (funext (Complex.ofRealHom.map_mulVec M x)).symm

lemma act_mul (M : Mat n m) (N : Mat m l) (x) :
    act (M * N) x = act M (act N x) := by
  change (M * N).map Complex.ofRealHom *ᵥ x = _
  rw [Matrix.map_mul, ← mulVec_mulVec]
  rfl

open SmoothBranching.CVec in
lemma act_parts (M : Mat n m) (x) :
    mkV (M *ᵥ reV x) (M *ᵥ imV x) = act M x := by
  funext i
  change _ = ∑ j, (M i j : ℂ) * x j
  apply Complex.ext
  · change (∑ j, M i j * (x j).re) = _
    simp
  · change (∑ j, M i j * (x j).im) = _
    simp

end

/-! ## Incoming reading on the central ray -/

variable {a : Route r} {x : Z}

/-- Zero-label observation on the incoming lane. -/
structure Pin (a : Route r) (x : Z) : Prop where
  gate : x ∈ r.gate a.gap
  axis : ∃ h, r.f.On 0 h 0 x

namespace Drum

variable [Tracks]

/-- Use w=1. -/
abbrev m (d : Drum a) := d.row false

variable (d : Drum a)

/-- The advected page label (first-order family). -/
def adv (s) (y) := r.pageMap (d.m.deck.run.label s (d.m.deck.ζ s y))

def panel (b : EnvFn) (t s : ℝ) (y) :=
  act (d.m.deck.L s y) (b t (d.adv s y))

lemma panel_lead [UIdx] (s : ℝ) (y) :
    d.m.march.leading s (d.m.deck.ζ s y) =
      d.panel d.base K⁻¹ s y + s • (d.price • d.panel (d.tag false) K⁻¹ s y) := by
  refine (act_parts (d.m.deck.L s y) (d.env false s (d.adv s y))).trans ?_
  rw [env, map_add, map_smul, map_smul]
  rfl

def cloud : Hy (ℝ → Wave) :=
  fun s y => d.m.amp s y -
    (d.panel d.base K⁻¹ s y + s • (d.price • d.panel (d.tag false) K⁻¹ s y))

lemma amp_eq [UIdx] (s y) :
    d.m.amp s y = d.cloud s y +
      (d.panel d.base K⁻¹ s y + s • (d.price • d.panel (d.tag false) K⁻¹ s y)) :=
  (sub_add_cancel ..).symm

/-- Frozen field. -/
def satin (s y) := act (d.m.deck.L s y) d.target

namespace OK
open SmoothBranching.Ultra.NearJet.Extensions
open scoped SmoothBranching.Ultra.Grow

variable [Cusp.Engine] [Gear.Climate] {d} (g : d.OK) (p : Pin a x)
include g p
open Function

lemma L_cd : ContDiffAt ℝ (1 : ℕ) (uncurry d.m.deck.L) (0,x) :=
  ((g.sharp false).point p.gate).L_cd.of_le (by decide)

lemma label_val :
    Label.unpack (d.m.deck.ζ 0 x) = 0 := by
  obtain ⟨_, h⟩ := p.axis
  have eq : d.m.deck.ζ 0 = r.f.inv := (g.sharp false).works.ζ_zero
  rw [eq, g.solid.core.toGeometry.inv_eq h, Label.unpack_pack]

lemma adv_val : d.adv 0 x = r.center := by
  rw [adv, TailRun.label_zero]
  exact congrArg r.σ (g.label_val p)

lemma jet_cloud : TJetAt .base d.price March.blur d.cloud x := by
  have t := (g.sharp false).diff p.gate (.const _)
  refine t.congr (.of_forall ?_)
  intro
  exact .of_forall fun y => by dsimp only [cloud, uncurry]; rw [panel_lead]

variable [RetAPI]

lemma adv_cd : ContDiffAt ℝ (1 : ℕ) (uncurry d.adv) (0,x) := by
  have c := (g.sharp false).point p.gate
  have j := (g.sharp false).works.good.smooth_label (c.preimage.symm ▸ p.gate.2)
  have b := j.comp (f := fun y : Sample => (y.1, d.m.deck.ζ y.1 y.2)) (0,x)
    (contDiffAt_fst.prodMk c.ζ_cd)
  have t : Label.unpack (d.m.deck.ζ 0 x) ∈ r.f.tags := by
    rw [c.preimage]; exact p.gate.2.1.trans (by norm_num)
  have a := Prepared.pageMap g.route t
  rw [← TailRun.label_zero d.m.deck.run] at a
  exact (a.comp (0,x) b).of_le (by decide)

lemma near_panel {b} (h : ContDiff ℝ ∞ (uncurry b)) :
    NearJet 1 (uncurry (d.panel b K⁻¹)) (uncurry (d.panel b 0)) (0,x) (0,x) :=
  let e := ((g.L_cd p).nearJet (.const _)).clm act
  let a := (g.adv_cd p).nearJet (.const _)
  e.clm_apply (((NearJet.const inv_K (.const _)).prodMk a).post (h.contDiffAt.of_le (by decide)))

lemma near_base :
    NearJet 1 (uncurry (d.panel d.base K⁻¹)) (uncurry d.satin) (0,x) (0,x) := by
  refine (g.near_panel p g.base.cd).congr (.of_forall .rfl) ?_
  have c := (g.adv_cd p).continuousAt
  have h : Tendsto (uncurry d.adv) (𝓝 (0,x)) (𝓝 r.center) := g.adv_val p ▸ c
  filter_upwards [h.eventually g.center] with y e using congrArg (act _) e

omit p [RetAPI] in
lemma L_eq : d.m.deck.L 0 = r.L :=
  (g.sharp false).tune.L g.route.gap.1

lemma amp_base :
    NearJet 1 (d.m.amp 0) (fun y => act (r.L y) d.target) x x := by
  rw [← g.L_eq]
  have n : NearJet 1 (d.panel d.base K⁻¹ 0) (d.satin 0) x x :=
    ((contDiffAt_const.prodMk contDiffAt_id).nearJet (.const x)).andThen (g.near_base p)
  have j := (g.sharp false).jet_amp p.gate (.const x)
  refine n.trans (j.base 1).cd ?_
  have e [UIdx] : d.m.amp 0 - d.panel d.base K⁻¹ 0 = d.cloud 0 :=
    funext fun y => by rw [Pi.sub_apply, amp_eq, zero_smul, add_zero, add_sub_cancel_right]
  simp only [e, near_zero_iff]
  ugrow [((g.jet_cloud p).base 1).bound, March.blur_small]

lemma demod_base :
    Near (𝓝 (act (r.L x) d.target)) (Focus.demod r.φ d.m.light x) :=
  (g.amp_base p).near.congr (.of_forall (by intro; rw [m, (g.sharp false).demod]))

lemma amp_tag :
    Near (𝓝 ((0 : ℝ) ^ d.cost • act (δ d.m.deck.L x) d.target +
      Complex.I ^ d.cost • act (r.L x) (act (d.symbol false) d.target)))
      (d.price⁻¹ • δ d.m.amp x) := by
  have j := g.jet_cloud p
  have b := g.near_base p
  have t := g.near_panel p (g.tag false).cd
  have v : d.panel (d.tag false) 0 0 x =
      Complex.I ^ d.cost • act (r.L x) (act (d.symbol false) d.target) := by
    rw [panel, g.adv_val p, g.L_eq, ← act_smul]
    exact congrArg _ (funext (g.chief false))
  have u : fderiv ℝ (uncurry d.satin) (0,x) (1,0) = act (δ d.m.deck.L x) d.target := by
    rw [← delta_eq (b.cd₀.differentiableAt (by decide))]
    have h := hasDerivAt_delta ((g.L_cd p).differentiableAt (by decide))
    exact ((act.flip d.target).hasFDerivAt.comp_hasDerivAt 0 h).deriv
  rw [← v, ← u]
  have ne [UIdx] : d.price ≠ 0 := pow_ne_zero _ March.K_pos.ne'
  have cost : Near (𝓝 (0 ^ d.cost)) d.price⁻¹ := by
    simpa only [inv_pow] using inv_K.pow d.cost
  have c : Near (𝓝 0) (d.price⁻¹ • δ d.cloud x) := by
    have k := (j.tan.const_smul (.refl d.price⁻¹))
    have e [UIdx] := inv_mul_cancel_left₀ ne March.blur
    simp only [e] at k
    simp only [near_nhds_iff, dist_zero_right]
    ugrow [k.val, March.blur_small]

  have n := c.add ((cost.smul ((b.near_fderiv le_rfl).clm_apply (.const (1,0)))).add t.near)
  rw [zero_add] at n
  refine n.congr ?_
  filter_upwards [j.diff, b.cd, t.cd] with _ f b t
  have u := b.differentiableAt (by decide)
  rw [← delta_eq u]
  have s := (hasDerivAt_delta f).add ((hasDerivAt_delta u).add
    ((hasDerivAt_id' _).smul ((hasDerivAt_delta (t.differentiableAt (by decide))).const_smul d.price)))
  simp only [zero_smul, one_smul, zero_add, Pi.smul_apply] at s
  have a := (s.congr_of_eventuallyEq (f₁ := fun s => d.m.amp s x)
    (.of_forall fun s => d.amp_eq s x)).deriv
  conv_rhs => rw [Wedge.delta, a, smul_add, smul_add, inv_smul_smul₀ ne]
  rfl

end OK
end Drum

/-! ## Through-focus reading and PBH selection -/

namespace Route.Valid

variable (h : a.Valid)
include h

lemma origin : Pin a (r.C.center a.p.s) := by
  have z : r.f.size 0 = 0 := by simp [Fleet.size]
  have q := h.early (le_of_eq_of_le z h.plan.width_pos.le)
  have m := (add_lt_add_left h.times a.gap).trans q
  have p := h.solid.core.past 0 h.solid.core.zero_label
    ((lt_add_of_pos_right _ h.gap.1).trans m)
  refine ⟨(Rig.mem_gate h.solid.toFirm p.on).mpr ⟨by rw [z]; norm_num, m⟩, _, p.on⟩

lemma pin (s : a.seen r.pose.e) (pre : r.pose.e 0 < r.pose.z 0) : Pin a r.pose.e :=
  ⟨(h.back s pre h.gap.2).2, h.solid.setup.valid.at_event⟩

lemma after (p : a.p.t < r.pose.e 0) : r.f.On 0 .out 0 r.pose.e := by
  obtain ⟨_ | _, g⟩ := h.solid.setup.valid.at_event
  · exact g
  · have t := g.side
    change 0 < -1 * (_ - r.C.vertex 0) at t
    exact False.elim (by linarith only [p, t, h.plan.t_mem.1])

lemma pairing {p} (hp : r.Tuned p) (t : Pin a x) :
    Pairing (r.u x) (grad r.φ x) (r.L x) :=
  hp.pair h.gap.1 t.gate

variable [Tracks] [Cusp.Engine] [Gear.Climate] [PolarAPI] [RetAPI]

lemma sends {p} (hp : r.Tuned p) (s : a.seen r.pose.e) (m : r.pose.e ∈ r.zone) :
    ∃ (z : ℂ) (L : Mat 10 2),
      z ≠ 0 ∧ Pairing (r.u r.pose.e) (grad r.φ r.pose.e) L ∧
      ∀ d : Drum a, d.OK →
        Near (𝓝 (z • act L d.target)) (Focus.demod r.φ d.f r.pose.e) := by
  have b := h.solid.berth m (r.seen_port s)
  rcases h.ends s with e | e
  · have t := h.pin s (e.trans h.vertex.1)
    refine ⟨1, _, one_ne_zero, h.pairing hp t, fun d g => ?_⟩
    rw [one_smul]
    refine (g.demod_base t).congr ?_
    filter_upwards [(g.ray false).ticket] with _ k
    rw [Focus.demod, Focus.demod, k _ b e.le]
  · have on := h.after e
    have c : r.C.center (r.pose.e 0) = r.pose.e := on.eq
    have m : r.C.center (r.pose.e 0) ∈ a.p.endRegion := c.symm ▸ (show r.pose.e ∈ _ from ⟨b.1, e.le⟩)
    have f := h.plan.follows _ on.toPass m
    rw [c] at f
    refine ⟨_, _, h.plan.scale_ne _ on.toPass m,
      h.solid.follow f (h.pairing hp h.origin), fun d g => ?_⟩
    have l := (g.ray false).transfer _ on.toPass m _ (g.demod_base h.origin)
    rw [c] at l
    rw [act_mul]
    exact l

variable [Stage] [RegularityAPI] [TailAdapterAPI] [StateAPI]

omit [PolarAPI] [RetAPI] in
lemma tuned (g : r.SetUp) : r.Tuned (r.dir mute 1) :=
  (mute_right g.vocal.base_on.valid h.solid.rates.κ_pos.le 0).tune g _

theorem choose_pbh [Focus.FadesAPI]
    (g : r.SetUp) (s : a.seen r.pose.e) (m : r.pose.e ∈ r.zone)
    {t : Target} (ht : t.Valid r.s.site.shell r.pose) :
    ∃ d : Drum a, d.OK ∧ ∃ k, t.Hit r.s.site.shell r.pose k ∧ d.Reads k := by
  obtain ⟨z, L, hz, p, sends⟩ := h.sends (h.tuned g) s m
  have u : r.u r.pose.e = encode (r.s.site.shell.i r.pose.e) :=
    (r.u_encode p.good).trans (congrArg encode
      (g.metric ((show r.M.f r.pose.e < 1.9 from m).trans (by norm_num : (1.9 : ℝ) < 2))).symm)
  rw [u, h.solid.grad_event] at p
  obtain ⟨x, lor, eq⟩ := p.hit ht t.a
  obtain ⟨d, g, e⟩ := Drum.launch_alone g h (z⁻¹ • liftC x)
  refine ⟨d, g, _, ⟨lor, eq⟩, ?_⟩
  have n := sends d g
  rw [e, act_smul, act_liftC, smul_inv_smul₀ hz] at n
  exact n

end Route.Valid

/-! ## Combining incoming optical laws through first order

Use one first-order family per voice; these have the same base family and
we need the first-order laws also after combining their tangents. We
include smooth changes of variable (encoded vs actual metric on the
station; freezing; and the chosen normalization of the screen map).
-/

namespace Chord
open SmoothBranching.Extensions

abbrev State := Ten ℝ × Z × Mat 10 2
abbrev Out := ℝ × Mat 4 2 × M2

/-- Null, Lorenz, tracefree Gram defects at right normalization J. -/
def flaw (J : M2) (s : State) : Out :=
  let u := s.1
  let k := s.2.1
  let L := s.2.2 * J
  (quadChar (body u) k, sC u k * L, stf ℝ (Lᵀ * tt u * L))

lemma flaw_cd {J} {s : State} (g : Good s.1) : ContDiffAt ℝ 1 (flaw J) s :=
  let u := (show ContDiffAt ℝ 1 Prod.fst s from contDiffAt_fst)
  let l := contDiffAt_snd.snd.matrix_mul (x := s) (k := 1) (contDiffAt_const (c := J))
  let k : ContDiffAt ℝ 1 (fun s => s.2.1) s := contDiffAt_snd.fst
  (quadChar_cd (body_cd u) k g.det_ne).prodMk <|
    ((sC_cd u k g).matrix_mul l).prodMk <|
      (stf ℝ).toContinuousLinearMap.contDiff.contDiffAt.comp s
        ((l.matrix_transpose.matrix_mul (tt_cd u g)).matrix_mul l)

lemma stf_unit : stf ℝ 1 = 0 := by
  change (1 : M2)ᵀ + _ - _ = _
  simp [two_smul]

section
open _root_.Matrix
variable {θ : Turf} {D : TailDeck θ 1} {y}

def optic (D : TailDeck θ 1) (x : Z) (t : ℝ) : State := (D.u t x, D.k t x, D.L t x)

lemma null (p : D.Point y x) :
    Teq (fun t => quadChar (body (D.u t x)) (D.k t x)) 0 := by
  have u : ContDiffAt ℝ 1 (fun t => D.u t x) 0 :=
    (p.u_cd.of_le (by decide)).comp (f := fun t => (t,x)) _ (contDiffAt_id.prodMk contDiffAt_const)
  have d := den_cd u p.good
  have h := (Teq.refl (d.differentiableAt (by decide))).mul p.eik
  simp only [Pi.zero_apply, mul_zero] at h
  refine h.congr_left ?_
  filter_upwards [d.continuousAt.eventually_ne p.good.den_pos.ne'] with t nt
  change _ = _ * symb (psym (D.u t x)) _
  rw [symb_eq, bil, psym, smul_mulVec, dotProduct_smul, smul_eq_mul, mul_inv_cancel_left₀ nt]
  rfl

lemma clean (p : D.Point y x) {J} (j : Stretch J) :
    Teq (fun t => flaw J (optic D x t)) 0 := by
  have lor : Teq (fun t => sC (D.u t x) (D.k t x) * (D.L t x * J)) 0 := by
    have cd (A : Mat 4 2) : ContDiffAt ℝ 1 (fun A : Mat 4 2 => A * J) A :=
      contDiffAt_id.matrix_mul contDiffAt_const
    have e := p.lor_sC.comp ((cd _).differentiableAt (by decide))
    simp only [Pi.zero_apply, Matrix.zero_mul, Matrix.mul_assoc] at e
    exact e
  refine (null p).prodMk (lor.prodMk ?_)

  have cd (A : M2) : ContDiffAt ℝ 1 (fun A => stf ℝ (Jᵀ * A * J)) A :=
    (stf ℝ).toContinuousLinearMap.contDiff.contDiffAt.comp A
      ((contDiffAt_const.matrix_mul contDiffAt_id).matrix_mul contDiffAt_const)
  have e := p.tt.comp ((cd _).differentiableAt (by decide))
  obtain ⟨d, _, h⟩ := j
  simp only [mul_smul_comm, smul_mul_assoc, mul_one, h, map_smul, stf_unit, smul_zero] at e
  simpa only [transpose_mul, TailDeck.gram, Matrix.mul_assoc] using! e

end

section
variable {ι E F : Type*} [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Sum of tangents, scaled. -/
structure Mix (v : ℝ) (u : ℝ → E) (f : ι → ℝ → E) : Prop where
  base (i) : f i 0 = u 0
  diff (i) : DifferentiableAt ℝ (f i) 0
  slope : HasDerivAt u (v • ∑ i, deriv (f i) 0) 0

variable {v : ℝ} {u : ℝ → E} {f : ι → ℝ → E}

lemma Mix.prodMk (m : Mix v u f) {w : ℝ → F} {g} (n : Mix v w g) :
    Mix v (fun t => (u t, w t)) (fun i t => (f i t, g i t)) where
  base i := Prod.ext (m.base i) (n.base i)
  diff i := (m.diff i).prodMk (n.diff i)
  slope := by
    have e i := ((m.diff i).hasDerivAt.prodMk (n.diff i).hasDerivAt).deriv
    simp only [e]
    refine (m.slope.prodMk n.slope).congr_deriv ?_
    ext <;> simp [Prod.fst_sum, Prod.snd_sum]

lemma Mix.map (m : Mix v u f) {g : E → F} (h : DifferentiableAt ℝ g (u 0)) :
    Mix v (fun t => g (u t)) (fun i t => g (f i t)) := by
  have s i : HasDerivAt (fun t => g (f i t)) (fderiv ℝ g (u 0) (deriv (f i) 0)) 0 :=
    h.hasFDerivAt.comp_hasDerivAt_of_eq 0 (m.diff i).hasDerivAt (m.base i).symm

  refine ⟨fun i => congrArg g (m.base i), fun i => (s i).differentiableAt, ?_⟩
  simp only [(s _).deriv, ← map_sum, ← map_smul]
  exact h.hasFDerivAt.comp_hasDerivAt _ m.slope

lemma Mix.zero (m : Mix v u f) (h : u 0 = 0) (z : ∀ i, Teq (f i) 0) : Teq u 0 := by
  have d i := (Teq.zero_iff.mp (z i)).2.deriv
  exact Teq.zero_iff.mpr ⟨h, by simpa only [d, Finset.sum_const_zero, smul_zero] using m.slope⟩

open Function

lemma cdδ {W : ℝ → Z → E} (h : ContDiffAt ℝ ∞ (uncurry W) (0,x)) :
    ContDiffAt ℝ ∞ (δ W) x := by
  have c := h.fderiv_right (m := ∞) (by decide)

  have d := c.comp (f := fun y => (0,y)) x (contDiffAt_const.prodMk contDiffAt_id)
  refine (d.clm_apply (contDiffAt_const (c := (1,0)))).congr_of_eventuallyEq ?_
  have a : ContinuousAt (fun y : Z => ((0 : ℝ),y)) x := by fun_prop
  filter_upwards [a.eventually ((h.of_le (show 1 ≤ _ from by decide)).eventually (by decide))]
    with y k using delta_eq (k.differentiableAt (by decide))

variable {b : Z → E} {w : ι → ℝ → Z → E}

def fuse (v : ℝ) (b : Z → E) (w : ι → ℝ → Z → E) (s : ℝ) (x : Z) :=
  b x + s • (v • ∑ i, δ (w i) x)

lemma fuse_mix (h : ∀ i, DifferentiableAt ℝ (uncurry (w i)) (0,x))
    (hb : ∀ i, w i 0 x = b x) :
    Mix v (fun s => fuse v b w s x) (fun i s => w i s x) where
  base i := by simp [fuse, hb]
  diff i := (hasDerivAt_delta (h i)).differentiableAt
  slope := hasDerivAt_linearize ..

lemma fuse_cd {s} (hb : ContDiffAt ℝ ∞ b x)
    (h : ∀ i, ContDiffAt ℝ ∞ (uncurry (w i)) (0,x)) :
    ContDiffAt ℝ ∞ (uncurry (fuse v b w)) (s,x) :=
  (hb.comp _ contDiffAt_snd).add <| contDiffAt_fst.smul <|
    contDiffAt_const.smul (ContDiffAt.sum fun i _ => (cdδ (h i)).comp (f := Prod.snd) (s,x) contDiffAt_snd)

lemma dgrad {f : ℝ → Z → E} (h : ContDiffAt ℝ ∞ (uncurry f) (0,x)) :
    HasDerivAt (fun s => grad (f s) x) (grad (δ f) x) 0 :=
  hasDerivAt_pi.mpr (First.dpd (h.of_le (by decide)))

lemma fuse_grad_mix (c : ContDiffAt ℝ ∞ b x)
    (h : ∀ i, ContDiffAt ℝ ∞ (uncurry (w i)) (0,x)) (hb : ∀ i, w i 0 = b) :
    Mix v (fun s => grad (fuse v b w s) x) (fun i s => grad (w i s) x) where
  base i := by
    rw [hb, show fuse v b w 0 = b by funext; simp [fuse]]
  diff i := (dgrad (h i)).differentiableAt
  slope := by
    have e : δ (fuse v b w) = v • fun y => ∑ i, δ (w i) y :=
      funext fun y => (hasDerivAt_linearize (b y) _).deriv
    have d i := (dgrad (h i)).deriv
    refine (dgrad (fuse_cd c h)).congr_deriv ?_
    simp only [e, d]
    funext i
    simp only [grad, Pi.smul_apply, Finset.sum_apply]
    rw [pd_const_smul, pd_fun_sum (fun i _ => (cdδ (h i)).differentiableAt (by decide))]

end

open Function

variable [Tracks] (r : Rig e) (c : Choir)

/-- The ordinary optical data of our carrier. -/
abbrev dir (i) := r.dir (c.voice i) 1
abbrev D (i) := r.deck (dir r c i)

def phase := fuse 1 r.φ (fun i => (D r c i).phase)
def col := fuse 1 r.L (fun i => (D r c i).L)
def bg : Sample → Ten ℝ := background r.s.I (c.metric r.τ)
def state (y : Sample) : State :=
  (bg r c y, grad (phase r c y.1) y.2, col r c y.1 y.2)

lemma bg_zero {x} (h : Good (r.u x)) : bg r c (0,x) = r.u x := by
  simp [bg, background, r.u_encode h]

lemma phase_zero : phase r c 0 = r.φ := by funext; simp [phase, fuse]
lemma col_zero : col r c 0 = r.L := by funext; simp [col, fuse]

def dx (x) := (c.song r.τ).u.uncurry x
def du (i) (x) := (dir r c i).song.u.uncurry x

lemma dx_eq (x) : dx r c x = ∑ i, du r c i x :=
  let p : Song e.θ →ₗ[ℝ] Ten ℝ := {
    toFun v := v.u.uncurry x
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  map_sum p (fun i => (c.voice i).song r.τ 1) _

omit [Tracks] in
lemma decode_diff (u : Ten ℝ) : DifferentiableAt ℝ decode u :=
  (decode_cd (contDiffAt_id (n := 1))).differentiableAt (by decide)

omit [Tracks] in
lemma encode_der (u v : Ten ℝ) (h : Good u) :
    HasDerivAt (fun t : ℝ => encode (decode u + t • fderiv ℝ decode u v)) v 0 := by
  have d : DifferentiableAt ℝ encode (decode u) :=
    (encode_cd (contDiffAt_id (n := 1)) ((sliced_decode _).mpr h)).differentiableAt (by decide)
  have a := d.hasFDerivAt.comp u (decode_diff u).hasFDerivAt
  have eq : id =ᶠ[𝓝 u] encode ∘ decode :=
    (isOpen_good.eventually_mem h).mono fun _ g => (encode_decode g).symm
  have e := (hasFDerivAt_id u).unique (a.congr_of_eventuallyEq eq)
  exact (d.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hasDerivAt_linearize (decode u) (fderiv ℝ decode u v)) (by simp)).congr_deriv
    (DFunLike.congr_fun e.symm v)

lemma deriv_voice (i x) : HasDerivAt (fun t => (D r c i).u t x) (du r c i x) 0 :=
  hasDerivAt_linearize (r.u x) _

lemma bg_mix {x} (h : Good (r.u x)) : Mix 1 (fun t => bg r c (t,x)) (fun i t => (D r c i).u t x) where
  base i := by rw [TailDeck.u_zero, bg_zero r c h]; rfl
  diff i := (deriv_voice r c i x).differentiableAt
  slope := by
    simp only [one_smul, (deriv_voice ..).deriv, ← dx_eq]
    exact encode_der (r.u x) (dx r c x) h

structure Valid (gap : ℝ) : Prop where
  pos : 0 < gap
  mute : r.Tuned (r.dir mute 1)
  tuned (i) : r.Tuned (dir r c i)

namespace Valid

variable {r c} {gap} (h : Valid r c gap) (hx : x ∈ r.gate gap)
include h hx

lemma φ_cd : ContDiffAt ℝ ∞ r.φ x :=
  (h.mute.phase h.pos hx).1

lemma L_cd : ContDiffAt ℝ ∞ r.L x := by
  rw [← h.mute.L h.pos]
  exact (h.mute.point h.pos hx).L_cd.comp (f := fun y => (0,y)) _
    (contDiffAt_const.prodMk contDiffAt_id)

lemma u_cd : ContDiffAt ℝ ∞ r.u x := by
  have e := (h.mute.point h.pos hx).u_cd.comp (f := fun y => (0,y)) _
    (contDiffAt_const.prodMk contDiffAt_id)
  change ContDiffAt ℝ ∞ ((r.deck _).u 0) x at e
  rw [TailDeck.u_zero] at e
  exact e

lemma du_cd (i) : ContDiffAt ℝ ∞ (du r c i) x := by
  have e : δ (D r c i).u = du r c i := funext fun y => (deriv_voice r c i y).deriv
  rw [← e]
  exact cdδ ((h.tuned i).point h.pos hx).u_cd

lemma good_u : Good (r.u x) := by
  have k := (h.mute.point h.pos hx).good
  rw [TailDeck.u_zero] at k
  exact k

lemma bg_cd : ContDiffAt ℝ ∞ (bg r c) (0,x) := by
  have dx : ContDiffAt ℝ ∞ (dx r c) x := by
    rw [funext (dx_eq r c)]
    exact ContDiffAt.sum fun i _ => h.du_cd hx i
  have d : ContDiffAt ℝ ∞ decode (r.u x) := decode_cd contDiffAt_id
  have m : ContDiffAt ℝ ∞ (c.metric r.τ) x :=
    ((d.fderiv_right (m := ∞) (by decide)).comp (f := r.u) x (h.u_cd hx)).clm_apply dx
  have g : ContDiffAt ℝ ∞ r.s.I x := decode_cd (h.u_cd hx)
  refine encode_cd ((g.comp (f := Prod.snd) _ contDiffAt_snd).add
    (contDiffAt_fst.smul (m.comp (f := Prod.snd) _ contDiffAt_snd))) ?_
  simp only [zero_smul, add_zero]
  exact (sliced_decode _).mpr (h.good_u hx)

lemma phase_cd {s} : ContDiffAt ℝ ∞ (uncurry (phase r c)) (s,x) :=
  fuse_cd (h.φ_cd hx) (fun i => ((h.tuned i).point h.pos hx).phase_cd)

lemma col_cd {s} : ContDiffAt ℝ ∞ (uncurry (col r c)) (s,x) :=
  fuse_cd (h.L_cd hx) (fun i => ((h.tuned i).point h.pos hx).L_cd)

lemma state_cd : ContDiffAt ℝ ∞ (state r c) (0,x) :=
  (h.bg_cd hx).prodMk <| ContDiffAt.prodMk
    (contDiffAt_pi.mpr fun _ => (cd_fderiv (h.phase_cd hx) (m := ∞)
      (by decide)).clm_apply contDiffAt_const)
    (h.col_cd hx)

omit hx in
lemma voice_phase (i) : (D r c i).phase 0 = r.φ :=
  ((h.tuned i).works h.pos).phase_zero

lemma state_mix :
    Mix 1 (fun t => state r c (t,x)) (fun i => optic (D r c i) x) :=
  (bg_mix r c (h.good_u hx)).prodMk <|
    (fuse_grad_mix (h.φ_cd hx) (fun i => ((h.tuned i).point h.pos hx).phase_cd)
      h.voice_phase).prodMk <|
      fuse_mix (fun i => ((h.tuned i).point h.pos hx).L_cd.differentiableAt (by decide))
        (fun i => congrFun ((h.tuned i).L h.pos) x)

lemma mute_base :
    state r c (0,x) = optic (r.deck (r.dir Solo.mute 1)) x 0 := by
  rw [state, optic, TailDeck.k, bg_zero r c (h.good_u hx), phase_zero, col_zero, TailDeck.u_zero,
    Rig.phase_base _ _ _ (h.mute.works h.pos), h.mute.L h.pos]
  rfl

lemma good : Good (state r c (0,x)).1 := by
  rw [h.mute_base hx]
  exact (h.mute.point h.pos hx).good

lemma law {J} (j : Stretch J) :
    Teq (fun t => flaw J (state r c (t,x))) 0 := by
  refine ((h.state_mix hx).map ((flaw_cd (h.good hx)).differentiableAt (by decide))).zero ?_
    (fun i => clean ((h.tuned i).point h.pos hx) j)
  rw [h.mute_base hx]
  exact (clean (h.mute.point h.pos hx) j).eq

end Valid
end Chord

section
open ContinuousLinearMap
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Sample → E}

/-- Recover the full first derivative from the observation and slow blocks. -/
lemma joint (h : DifferentiableAt ℝ f (0,x)) :
    fderiv ℝ f (0,x) =
      (fst ℝ ℝ Z).smulRight (deriv (fun s => f (s,x)) 0) +
      (fderiv ℝ (fun y => f (0,y)) x).comp (snd ℝ ℝ Z) := by
  have u := (h.hasFDerivAt.comp_hasDerivAt (f := fun s => (s,x)) _
    ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const _ x))).deriv
  have v := (h.hasFDerivAt.comp (inr ℝ ℝ Z).hasFDerivAt (x := x)).fderiv
  change deriv (fun s => f (s,x)) 0 = _ at u
  change fderiv ℝ (fun y => f (0,y)) x = _ at v
  rw [u, v]
  refine ContinuousLinearMap.ext fun p => ?_
  change _ = p.1 • (fderiv ℝ f (0,x)) (1,0) + fderiv ℝ f (0,x) (0,p.2)
  rw [← map_smul, ← map_add]
  simp

lemma zerojoint (h : DifferentiableAt ℝ f (0,x))
    (z : ∀ᶠ y in 𝓝 x, Teq (fun s => f (s,y)) 0) :
    f (0,x) = 0 ∧ HasFDerivAt f (0 : Sample →L[ℝ] E) (0,x) := by
  obtain ⟨u, d⟩ := Teq.zero_iff.mp z.self_of_nhds
  refine ⟨u, ?_⟩
  have e : (fun y => f (0,y)) =ᶠ[𝓝 x] fun _ => 0 := z.mono fun _ t => t.eq
  simpa only [joint h, d.deriv, e.fderiv_eq, fderiv_fun_const, Pi.zero_apply, zero_comp,
    smulRight_zero, add_zero] using h.hasFDerivAt

lemma zerojoint_project {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : DifferentiableAt ℝ f (0,x)) (z : ∀ᶠ y in 𝓝 x, Teq (fun s => f (s,y)) 0)
    (L : E →L[ℝ] F) (n : ℕ) :
    FirstZero x (L ∘ f ∘ freeze n) := by
  obtain ⟨u, d⟩ := zerojoint h z
  have c : DifferentiableAt ℝ (freeze n) (0,x) := by
    unfold freeze; by_cases i : n = 0 <;> simp only [i, ↓reduceIte] <;> fun_prop
  have e : freeze n (0,x) = (0,x) := by simp [freeze]
  rw [← e] at d
  constructor
  · simp only [Function.comp_apply, e, u, map_zero]
  · rw [(L.hasFDerivAt.comp _ (d.comp _ c.hasFDerivAt)).fderiv, zero_comp, comp_zero]

end

namespace Chord.Valid

variable [Tracks] {c : Choir} {gap} (h : Valid r c gap) (hx : x ∈ r.gate gap)
include h hx

lemma first {J} (j : Stretch J) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : Out →L[ℝ] F) :
    FirstZero x (L ∘ (fun y => flaw J (state r c y)) ∘ freeze c.r) :=
  zerojoint_project
    (((flaw_cd (h.good hx)).comp _ ((h.state_cd hx).of_le (by decide))).differentiableAt
      (by decide))
    (mem_of_superset ((h.mute.gate_open h.pos).mem_nhds hx) fun _ hy => h.law hy j) L c.r

end Chord.Valid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Solo
