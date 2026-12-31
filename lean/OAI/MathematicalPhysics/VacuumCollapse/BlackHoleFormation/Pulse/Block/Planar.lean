module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block.Twin
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.StretchAction
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block.Relay
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.StretchSmooth
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.State.StretchSpeed
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.StretchEquations
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemD
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Transport

/-!
# Dilation and the planar limit

Build the reference solutions for short pulses.
The two key ingredients are

* the dilation covariance including at zero scale;
* invariance to change of tilt at zero scale.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block

set_option autoImplicit false

noncomputable section

open Set Filter AP AP.Scri
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-!
## Whole cells under time dilation

The outgoing solution and charge prescription transform by the same
non-negatively graded scaling. We package exactly what is needed for:

* transforming incoming corner compatibility (also through zero);
* squeezing a stretched solution back to the original scale.
-/

section

/-- Dilation with its time map. We keep the time map as a field
so we can use convenient but equal forms (especially the constant
zero map when freezing). -/
structure Dilation where
  r : ℝ
  t : ℝ → ℝ
  time : t = fun v => 0 + r ^ 2 * v

namespace Dilation

variable (D : Dilation)

def point (z : Pt) : Pt := ((D.t z.v, z.w), z.u)

def sky (z : Sky) : Sky := (D.t z.1, z.2)

def field (s : Pt → State) (z : Pt) : State := (s (D.point z)).stretch D.r

/-! ### Covariance, including through zero -/

lemma zero : D.t 0 = 0 := by simp [D.time]

lemma monotone : Monotone D.t := by
  intro a b h
  rw [D.time]
  dsimp only
  gcongr

lemma hasDerivAt (v : ℝ) : HasDerivAt D.t (D.r ^ 2) v := by
  rw [D.time]
  simpa only [zero_add, mul_one] using (hasDerivAt_id' v).const_mul (D.r ^ 2)

variable {k : ℕ∞ω} {z : Pt} {s : Pt → State}

lemma cd_time : ContDiff ℝ k D.t := by
  rw [D.time]
  exact contDiff_const.add (contDiff_const.mul contDiff_id)

lemma cd_point : ContDiff ℝ k D.point :=
  ((D.cd_time.comp contDiff_fst.fst).prodMk contDiff_fst.snd).prodMk contDiff_snd

lemma cd_field (h : ContDiffAt ℝ k s (D.point z)) : ContDiffAt ℝ k (D.field s) z := by
  have hs := State.contDiff_stretch.comp_contDiffAt z
    ((contDiffAt_const (c := D.r)).prodMk (h.comp z D.cd_point.contDiffAt))
  exact hs

lemma psi (s : Pt → State) (z : Pt) : (D.field s z).ψ 4 = (s (D.point z)).ψ 4 := by
  rw [field, State.stretch_ψ, Nat.sub_self, pow_zero, one_mul]

variable {x : Face} {e : ℝ} {L : Tilt} {S : Beam}

lemma trace (x : Face) (e : ℝ) (L : Tilt) (S : Beam) (p : Sky) :
    pay (D.r * e) (L ∘ D.t) (S ∘ D.sky) 0 (x.stretch D.r).bill p =
      (pay e L S 0 x.bill (D.sky p)).stretch D.r ∧
    broadcast (D.r * e) (L ∘ D.t) (S ∘ D.sky) 0 (x.stretch D.r).bill p =
      (broadcast e L S 0 x.bill (D.sky p)).stretch D.r := by
  rcases D with ⟨r, _, rfl⟩
  have h := trace_stretch r 0 e L S 0 x.bill p
  rw [mul_zero, add_zero] at h
  exact h

lemma solvesAt {T T' : ℝ} {f f' : ℝ → ℝ}
    (hz : (x.problem e L S).SolvesAt ⟨0, T, 0, f⟩ s (D.point z))
    (hs : DifferentiableAt ℝ s (D.point z))
    (hl : DifferentiableAt ℝ (lapse L) (D.point z)) :
    ((x.stretch D.r).problem (D.r * e) (L ∘ D.t) (S ∘ D.sky)).SolvesAt
      ⟨0, T', 0, f'⟩ (D.field s) z := by
  refine ⟨?_, fun he => ?_, fun he => ?_⟩
  · rcases D with ⟨r, _, rfl⟩
    exact FullAt.stretch (r := r) (v₀ := 0) hz.full hs hl
  · rw [psi]
    exact hz.left ((congrArg D.t he).trans D.zero)
  · exact (congrArg (State.stretch D.r) (hz.bot he)).trans
      (D.trace x e L S (z.v, z.u)).2.symm

lemma solves {T T' : ℝ} {f f' : ℝ → ℝ} (hk : k ≠ 0)
    (hs : (x.problem e L S).Solves k ⟨0, T, 0, f⟩ s) (hl : ContDiff ℝ ∞ L)
    (hm : MapsTo D.point (Box.mk 0 T' 0 f').set (Box.mk 0 T 0 f).set) :
    ((x.stretch D.r).problem (D.r * e) (L ∘ D.t) (S ∘ D.sky)).Solves k
      ⟨0, T', 0, f'⟩ (D.field s) :=
  ⟨by rcases D with ⟨r, _, rfl⟩; exact hs.equiv.stretch r 0,
    fun _ hz => D.cd_field (hs.cd _ (hm hz)),
    fun z hz => D.solvesAt (hs.onSet _ (hm hz))
      ((hs.cd _ (hm hz)).differentiableAt hk)
      ((contDiffAt_lapse hl.contDiffAt (hm hz).2.2).differentiableAt (by simp))⟩

/-- Corner compatibility dilates with the face. No uniform neighborhood
is needed. -/
lemma ready {k : ℕ} {b : Shift} (hk : 1 ≤ k) (h : x.Ready k e b) :
    (x.stretch D.r).Ready k (D.r * e) b := by
  let B : Box := ⟨0, 1, 0, 1⟩
  obtain ⟨s, hs⟩ := h.corner
  refine ⟨h.toProper.stretch _, D.field s, fun z hz => ?_⟩
  have he : D.point z = z :=
    Prod.ext (Prod.ext ((congrArg D.t hz.1.2).trans (D.zero.trans hz.1.2.symm)) rfl) rfl
  have hc : ContinuousAt D.point z :=
    (D.cd_point (k := ∞)).continuous.continuousAt
  filter_upwards [hc.eventually (hs _ (show D.point z ∈ B.corner from he.symm ▸ hz))]
    with p hp
  refine ⟨D.cd_field hp.1, fun hq => ?_⟩
  have hq' : D.point p ∈ B.quadrant :=
    ⟨D.zero.symm.le.trans (D.monotone hq.1), hq.2⟩
  have hk' : (k : ℕ∞ω) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt hk)
  exact D.solvesAt (hp.2 hq') (hp.1.differentiableAt hk')
    ((contDiffAt_lapse (k := ∞) contDiffAt_const hq'.2.2).differentiableAt (by simp))

end Dilation

public lemma Face.Ready.stretch {k : ℕ} {x : Face} {e : ℝ} {b : Shift}
    (h : x.Ready k e b) (hk : 1 ≤ k) (r : ℝ) :
    (x.stretch r).Ready k (r * e) b :=
  (Dilation.mk r _ rfl).ready hk h

namespace Dilation

variable (D : Dilation)
variable {P : Type}

/-! ### Carrying a cell through nonzero dilation -/

def cell (c : Cell P) : Cell P :=
  ⟨c.top ∘ D.t, fun p => D.field (c.u p)⟩

def cue (d : Cue P) (T : ℝ) : Cue P :=
  ⟨T, d.L ∘ D.t, fun p => d.S p ∘ D.sky⟩

variable [NormedAddCommGroup P] [NormedSpace ℝ P] {k : ℕ} {K : Set P} {e : P → ℝ}
  {c : Cell P} {d : Cue P} {T : ℝ} {x y : P → Face}

lemma joint {u : P → Pt → State} {z : P × Pt}
    (h : ContDiffAt ℝ k (Function.uncurry u) (z.1, D.point z.2)) :
    ContDiffAt ℝ k (fun y => D.field (u y.1) y.2) z := by
  have hs := State.contDiff_stretch.comp_contDiffAt z ((contDiffAt_const (c := D.r)).prodMk
    (h.comp z (f := fun y => (y.1, D.point y.2))
      (contDiffAt_fst.prodMk (D.cd_point.comp_contDiffAt _ contDiffAt_snd))))
  exact hs

lemma plays (hk : 1 ≤ k) (hr : D.r ≠ 0)
    (h : c.Plays k K e d x y) (ht : D.t T = d.T) (hg : (D.cue d T).Good K) :
    (D.cell c).Plays k K (fun p => D.r * e p) (D.cue d T)
      (fun p => (x p).stretch D.r) (fun p => (y p).stretch D.r) := by
  have hm : MapsTo D.t (Icc 0 T) (Icc 0 d.T) := fun _ hv =>
    ⟨D.zero.symm.le.trans (D.monotone hv.1), (D.monotone hv.2).trans ht.le⟩
  have hc : Continuous D.t := (D.cd_time (k := ∞)).continuous
  refine ⟨hg, ?_, ?_, ?_, ?_⟩
  · refine ⟨hg.pos, fun v hv => h.box.depth _ (hm hv),
      fun _ _ => .of_forall (fun _ => contDiffAt_const), ?_⟩
    intro v hv
    exact (hc.continuousAt.eventually (h.box.cd_top _ (hm hv))).mono
      fun w hw => hw.comp w D.cd_time.contDiffAt
  · intro p hp v hv u hu
    have hd : DifferentiableAt ℝ c.top (D.t v) :=
      (h.box.cd_top _ (hm hv)).self_of_nhds.differentiableAt (by simp)
    change deriv (c.top ∘ D.t) v <
      ((c.u p ((D.t v, c.top (D.t v)), u)).stretch D.r).speed
        (c.top (D.t v)) (tilt d.L (D.t v, u))
    rw [(hd.hasDerivAt.comp v (D.hasDerivAt v)).deriv, State.stretch_speed, mul_comm]
    exact mul_lt_mul_of_pos_left (h.out _ hp _ (hm hv) _ hu) (sq_pos_of_ne_zero hr)
  · intro z hz
    exact D.joint (h.cd _ ⟨hz.1, hm hz.2.1, hz.2.2⟩)
  · obtain ⟨δ, hδ, hsol⟩ := h.margin
    have he : ∀ᶠ ε in 𝓝[>] (0 : ℝ), D.t (T + ε) ≤ d.T + δ :=
      mem_nhdsWithin_of_mem_nhds
        ((hc.comp (continuous_const.add continuous_id)).continuousAt
          (ge_mem_nhds (by simpa [ht] using lt_add_of_pos_right d.T hδ)))
    obtain ⟨ε, hε, hle, hhi⟩ := (Cell.small_pos.and ((Cell.small_le hδ).and he)).exists
    refine ⟨ε, hε, hsol.mono fun p hp =>
      ⟨?_, hp.left.stretch D.r, hp.right.stretch D.r, ?_, ?_⟩⟩
    · have hk' : (k : ℕ∞ω) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt hk)
      refine D.solves hk' hp.solves h.good.cdL ?_
      intro z hz
      exact ⟨⟨D.zero.symm.le.trans (D.monotone hz.1.1), (D.monotone hz.1.2).trans hhi⟩,
        ⟨hz.2.1.1, hz.2.1.2.trans (add_le_add le_rfl hle)⟩, hz.2.2⟩
    · intro u hu
      refine (D.trace (x p) _ _ _ (T, u)).1.trans
        (congrArg (Bill.stretch D.r) (show _ = (y p).bill u from ?_))
      change pay (e p) d.L (d.S p) 0 (x p).bill (D.t T, u) = _
      rw [ht]
      exact hp.paid u hu
    · intro w hw u hu
      refine (D.psi _ _).trans ?_
      change w ∈ Icc 0 (c.top (D.t T) + ε) at hw
      change (c.u p ((D.t T, w), u)).ψ 4 = _
      rw [ht] at hw ⊢
      exact hp.psi w ⟨hw.1, hw.2.trans (add_le_add le_rfl hle)⟩ u hu

end Dilation

public lemma Cell.Plays.squeeze
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {k : ℕ} {K : Set P} {c : Cell P} {d : Cue P} {x y : P → Face} {r : ℝ}
    (hk : 1 ≤ k) (hr : r ≠ 0)
    (h : c.Plays k K (fun _ => r) (d.amp (fun _ => r))
      (fun p => (x p).stretch r) (fun p => (y p).stretch r)) :
    (c.squeeze r).Valid k K (d.pulse r) x y := by
  let D : Dilation := ⟨r⁻¹, fun v => v / r ^ 2, by
    funext v
    rw [div_eq_mul_inv, zero_add, inv_pow, mul_comm]⟩
  have ht : D.t (d.pulse r).T = d.T := mul_div_cancel_left₀ _ (pow_ne_zero _ hr)
  have hg : (d.pulse r).Good K := Cue.good_pulse_of_amp h.good hr
  have H := D.plays hk (inv_ne_zero hr) h ht hg
  have he : D.r * r = 1 := inv_mul_cancel₀ hr
  simp only [← Face.stretch_mul, he, Face.stretch_one] at H
  exact H

end

/-!
## Planar states

At zero angular scale and for states fixed by dilation of factor zero,
the lapse can be changed freely. The transverse Weyl curvature ψ₄ need
not vanish. This will allow a simple reference solution through any
short-pulse lapse profile by freezing a regular incoming face.
-/

section

def Plane (s : State) : Prop := s.stretch 0 = s

lemma tangential (f : Pt → ℂ) (p : Pt) :
    D 0 f p 1 = 0 ∧ D 0 f p 2 = 0 := by simp [D]

lemma curl_lapse (L : Tilt) (p : Pt) (i j : Fin 4) :
    curl 0 (fun z => y (lapse L z)) p i j = 0 := by
  have h (i j : Fin 4) (hne : i ≠ j) : D 0 (fun z => y (lapse L z) j) p i = 0 := by
    by_cases hj : j = 0
    · subst j
      cases i using quadCases
      · contradiction
      · exact (tangential _ _).1
      · exact (tangential _ _).2
      · exact fderiv_fill_dw (fun z => (tilt L z : ℂ)) p
    · cases j using quadCases
      · contradiction
      all_goals exact congrFun (D_const _ 0 _) i
  by_cases he : i = j
  · subst j; exact sub_self _
  · rw [curl, h i j he, h j i (Ne.symm he), sub_self]

lemma wed_zero_left (v : Row) (i j) : wed 0 v i j = 0 := by simp [wed]
lemma wed_zero_right (v : Row) (i j) : wed v 0 i j = 0 := by simp [wed]

namespace Plane

variable {s : State}

lemma speed (h : Plane s) (w l : ℝ) : s.speed w l = 0 := by
  rw [← h, State.stretch_speed]
  simp

lemma a (h : Plane s) : s.a = 0 := by
  rw [← h]
  funext i
  cases i using quadCases <;> simp [State.stretch_a, Stretch.wt]

lemma q (h : Plane s) : s.q = 0 := by
  rw [← h]
  funext i
  cases i using quadCases <;> simp [State.stretch_q, Stretch.wt]

lemma c (h : Plane s) : s.c = 0 := by
  funext i
  rw [← h, State.stretch_c, Complex.ofReal_zero, zero_pow (Nat.succ_ne_zero _), zero_mul]
  rfl

lemma psi (h : Plane s) {j : ℕ} (hj : j < 4) : s.ψ j = 0 := by
  rw [← h, State.stretch_ψ, Complex.ofReal_zero, zero_pow (Nat.sub_pos_of_lt hj).ne', zero_mul]

lemma k (h : Plane s) (w : ℝ) (i) : s.k w i = 0 := by
  simp [State.k, h.a, h.q]

lemma chi (h : Plane s) (w l l' : ℝ) (j : ℕ) (hj : j ≤ 2) (i j') :
    s.chi w l j i j' = s.chi w l' j i j' := by
  simp only [State.chi, h.psi (show j < 4 by omega), h.psi (show j + 1 < 4 by omega), zero_mul]

variable {S : Pt → State} {p : Pt}

/-! ### Why one can change lapse

In `F` the only differentiated y (and so lapse) is through its curl,
now zero. Other explicit dependence on y is multiplied by components of
the state that vanish by dilation weight (or are identically zero). In
the Bianchi equations
the lapse only enters through the `Y` derivative in B. This term vanishes
separately since the other term does, and `Y` only gets scaled. -/

lemma curv (h : Plane (S p)) (L R : Tilt) (i j) :
    F 0 (lapse L) S p i j = F 0 (lapse R) S p i j := by
  have chi (k) (hk) := h.chi p.w (lapse L p) (lapse R p) k hk
  funext k
  simp only [F, Fa, Fb, Fc, Ft, Fq, Fy, curl_lapse, State.fa, State.fb, State.fc,
    State.ft, State.fq, State.fy, chi 0 (by decide), chi 1 (by decide), chi 2 (by decide),
    h.a, h.c, rc_zero, add_zero, wed_zero_left]

lemma nabLow (h : Plane s) (w : ℝ) (j : ℕ) (hj : j < 4) : s.nabLow w j = 0 := by
  funext i
  simp [State.nabLow, h.c, h.psi hj, h.psi (show j - 1 < 4 by omega)]

lemma b (h : Plane (S p)) (l : Pt → ℝ) (j : ℕ) (hj : j < 4) :
    B 0 l S p j = pair (nab 0 S p (j + 1)) ((S p).Y p.w (l p)) := by
  have hz : (S p).Z p.w 3 = 0 := by simp [State.Z, h.k]
  have hp : pair (nab 0 S p j) (rc ((S p).Z p.w)) = 0 := by
    rw [nab, h.nabLow _ _ hj, add_zero]
    simp [pair, rc_0, rc_3, State.Z_0, hz, (tangential _ _).1, (tangential _ _).2]
  rw [B, hp, sub_zero]

lemma pair_Y (s : State) (w l : ℝ) (v : Row) :
    pair v (s.Y w l) = pair v (s.Y w 1) / l := by
  simp only [pair, State.Y, Complex.ofReal_one, div_one, mul_div_assoc', add_div]

lemma full (h : Plane (S p)) {L R : Tilt} (hold : FullAt 0 (lapse L) S p)
    (hr : 0 < lapse R p) : FullAt 0 (lapse R) S p := by
  refine ⟨⟨hr, hold.good.2⟩, fun i j => (h.curv R L i j).trans (hold.curv i j), hold.a, ?_⟩
  intro j hj
  have hb := hold.b j hj
  rw [h.b _ _ hj, pair_Y] at hb ⊢
  rw [(div_eq_zero_iff.mp hb).resolve_right (Complex.ofReal_ne_zero.mpr hold.good.1.ne'), zero_div]

end Plane

/-! ### Planar charges and the trivial plane -/

lemma pay_plane (L : Tilt) (b : Q → Bill) (z : Sky) : pay 0 L 0 0 b z = b z.2 := by
  have src (j) (a b) : source 0 L 0 j a b = 0 := by
    funext q; simp [source, kick]
  refine Bill.ext (pay_zero_mass ..) ?_ ?_
  · rw [pay_third, src, haul_zero]
  · rw [pay_fourth, src, haul_zero]

lemma emit_plane (L R : Tilt) (b : Bill) (z : Sky) :
    emit 0 L 0 z b = emit 0 R 0 z b := by
  simp [emit, dot_zero, weyl0_zero, weyl1_zero, weyl2_zero]

lemma broadcast_plane (L R : Tilt) (b : Q → Bill) (z : Sky) :
    broadcast 0 L 0 0 b z = broadcast 0 R 0 0 b z := by
  rw [broadcast, broadcast, pay_plane, pay_plane, emit_plane L R]

lemma emit_flat (L : Tilt) (z : Sky) : emit 0 L 0 z 0 = flatState := by
  have ht : trip (0 : ℂ) 0 0 = 0 := by funext i; fin_cases i <;> rfl
  have hp : pent (0 : ℂ) 0 0 0 0 = 0 := by funext i; fin_cases i <;> rfl
  simp [emit, dot_zero, weyl0_zero, weyl1_zero, weyl2_zero, Bill.mass, Bill.third, Bill.fourth,
    flatState, State.mk, Conn.mk, toTriple, ht, hp]

namespace Flat

lemma broadcast (L : Tilt) (z : Sky) : Scri.broadcast 0 L 0 0 0 z = flatState := by
  rw [Scri.broadcast, pay_plane, Pi.zero_apply, emit_flat]

lemma equiv : IsEquiv (fun _ => flatState) := by
  have he : fill (Scri.broadcast 0 level 0 0 0) = fun _ => flatState := funext fun _ => broadcast _ _
  rw [← he]
  exact Trace.equiv_broadcast _ _ _ (weight_zero _) cash_zero

lemma nab_eq (p : Pt) (j : ℕ) : nab 0 (fun _ => flatState) p j = 0 := by
  rw [nab, D_const, zero_add]
  funext i
  simp [State.nabLow, psi]

lemma full {L : Tilt} {p : Pt} (hp : 0 < lapse L p) : FullAt 0 (lapse L) (fun _ => flatState) p := by
  have cc (v : Row) (i j) : curl 0 (fun _ => v) p i j = 0 := by simp [curl, D_const]
  have chi (w l : ℝ) (k) (i j) : flatState.chi w l k i j = 0 := by simp [State.chi, psi]
  refine ⟨good _ hp, ?_, ?_, ?_⟩
  · intro i j
    funext k
    simp [F, Fa, Fb, Fc, Ft, Fq, Fy, curl_lapse, State.fa, State.fb, State.fc, State.ft, State.fq, State.fy,
      cc, a, c, t, q, chi, wed_zero_left, wed_zero_right]
  · intro j _; simp [A, nab_eq]
  · intro j _; simp [B, nab_eq]

end Flat

end

/-!
## Reference solutions for short pulses

For an entering ψ₄ from a valid face, dilate that solution to
scale zero. The resulting planar solution works unchanged with
the new lapse profile. Thus we can certify traversability of a
short pulse without a separate analysis of the radial constraint
equations, though the original solution used to certify the face
may have quite a different mass even at entry.

Only this face compatibility or the case of limiting ψ₄=0 (a
trivial plane) is needed. We also record the taper, making the
depth fence strictly outflowing in this frame.
-/

section

namespace taper

variable {W V : ℝ}

lemma cd : ContDiff ℝ ∞ (taper W V) :=
  contDiff_const.add (contDiff_id.mul contDiff_const)

lemma deriv (v : ℝ) : _root_.deriv (taper W V) v = V - W := by
  unfold taper
  simpa only [one_mul] using (((hasDerivAt_id' v).mul_const (V - W)).const_add W).deriv

end taper

namespace Freeze

def freeze : Dilation := ⟨0, 0, by funext; simp⟩

lemma plane (s : Pt → State) (z : Pt) : Plane (freeze.field s z) := by
  rw [Plane, Dilation.field, ← State.stretch_mul]
  rw [zero_mul]
  rfl

/-- Freeze an old solution from its entering face. -/
lemma solves {x : Face} {k : ℕ} {T T' : ℝ} {f f' : ℝ → ℝ} {L R : Tilt} {S : Beam} {s : Pt → State}
    (hk : 1 ≤ k) (hs : (x.problem 1 L S).Solves k ⟨0, T, 0, f⟩ s)
    (hm : MapsTo freeze.point (Box.mk 0 T' 0 f').set (Box.mk 0 T 0 f).set)
    (hl : ContDiff ℝ ∞ L) (hS : ∀ u, u ≠ 0 → S (0, u) = 0)
    (hr : ∀ v u, u ≠ 0 → 0 < tilt R (v, u)) :
    ((x.stretch 0).problem 0 R 0).Solves k ⟨0, T', 0, f'⟩ (freeze.field s) := by
  have h := freeze.solves (Nat.cast_ne_zero.mpr (by omega)) hs hl hm
  rw [mul_one] at h
  refine ⟨h.equiv, h.cd, fun z hz => ?_⟩
  let L' := L ∘ freeze.t
  have hq := h.onSet z hz
  refine ⟨(plane s z).full (L := L') (R := R) hq.full (hr _ _ hz.2.2),
    hq.left, fun hw => (hq.bot hw).trans ?_⟩
  let b := (x.stretch 0).bill
  exact (trace_agree 0 isOpen_univ ordConnected_univ (mem_univ 0) (eqOn_refl L' _)
    (S := S ∘ freeze.sky) (S' := 0) (fun _ _ => hS) (b := b) (b' := b) (fun _ _ => rfl)
    (mem_univ z.v) hz.2.2).2.trans (broadcast_plane L' R b _)

end Freeze

lemma Face.stretch_zero_eq {x y : Face} (he : x.psi = y.psi) : x.stretch 0 = y.stretch 0 := by
  simp [stretch, he]

/-! ### Building the references -/

namespace Cell

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {c : Cell P} {d : Cue P} {k : ℕ} {K : Set P} {x : P → Face}

variable {W V : ℝ}

/-- A quiet planar solution constant in v with taper as roof gives
a block (same face in and out). -/
lemma plays_plane (hd : d.Good K) (ht : d.T = 1) (hS : ∀ p, d.S p = 0)
    (hx : ∀ᶠ p in 𝓝ˢ K, (x p).Proper)
    (hv : 0 < V) (hw : V < W) (he : c.top = taper W V)
    (hp : c.Planar)
    (hstatic : ∀ p v w u, c.u p ((v, w), u) = c.u p ((0, w), u))
    (cd : ∀ z ∈ K ×ˢ (c.box d).set, ContDiffAt ℝ k (Function.uncurry c.u) z)
    {δ : ℝ} (hδ : 0 < δ)
    (hs : ∀ᶠ p in 𝓝ˢ K,
      ((x p).problem 0 d.L 0).Solves k ((c.box d).grow δ) (c.u p)) :
    c.Plays k K 0 d x x := by
  have hm : Antitone c.top := he ▸ taper.antitone hw
  have hh : ContDiff ℝ ∞ c.top := he ▸ taper.cd
  refine ⟨hd, ?_, ?_, cd, δ, hδ, ?_⟩
  · have end_pos : 0 < c.top d.T := by rw [ht, he, taper.finish]; exact hv
    exact ⟨hd.pos, fun v hv => end_pos.trans_le (hm hv.2),
      fun _ _ => Eventually.of_forall fun _ => contDiffAt_const,
      fun _ _ => Eventually.of_forall fun _ => hh.contDiffAt⟩
  · intro p _ v _ u _
    dsimp only
    rw [Plane.speed (hp p _), he, taper.deriv]
    exact sub_neg.mpr hw
  · filter_upwards [hs, hx] with p hs hx
    refine ⟨by rw [Cue.problem, hS]; exact hs, hx, hx,
      fun u _ => by rw [Cue.payEnd, hS]; exact pay_plane ..,
      fun w hw u hu => ?_⟩
    rw [hstatic]
    exact (hs.onSet ((0, w), u)
      ⟨⟨le_rfl, add_nonneg hd.pos.le hδ.le⟩,
        ⟨hw.1, hw.2.trans (add_le_add (hm hd.pos.le) le_rfl)⟩, hu⟩).left rfl

@[expose] public def flat (W V : ℝ) : Cell P := ⟨taper W V, fun _ _ => flatState⟩

public lemma plays_flat (hd : d.Good K) (ht : d.T = 1) (hS : ∀ p, d.S p = 0)
    (hx : ∀ᶠ p in 𝓝ˢ K, (x p).Proper) (hz : ∀ p, (x p).psi = 0)
    (hv : 0 < V) (hw : V < W) :
    (flat W V).Plays k K 0 d (fun p => (x p).stretch 0) (fun p => (x p).stretch 0) := by
  refine plays_plane hd ht hS (hx.mono fun _ hp => hp.stretch _) hv hw rfl
    (fun _ _ => Flat.stretch 0) (fun _ _ _ _ => rfl) (fun _ _ => contDiffAt_const) zero_lt_one ?_
  refine Eventually.of_forall fun p => ⟨Flat.equiv, fun _ _ => contDiffAt_const, fun z hu =>
    ⟨Flat.full (L := d.L) (hd.tilt_pos _ _ hu.2.2), fun _ =>
      (Flat.psi _).trans (congrFun (hz p) _).symm, fun _ => ?_⟩⟩
  have hb : ((x p).stretch 0).bill = 0 := by
    funext u
    simp [Face.bill, Face.stretch, hz]
  change flatState = broadcast 0 d.L 0 0 ((x p).stretch 0).bill (z.v, z.u)
  rw [hb, Flat.broadcast]

open Freeze

/-- For the stretched limit problem we have an exact planar reference,
whether starting from zero ψ₄ or a witness. -/
public lemma exists_plane (hk : 1 ≤ k)
    (hd : d.Good K) (ht : d.T = 1) (hS : ∀ p, d.S p = 0)
    (hx : ∀ᶠ p in 𝓝ˢ K, (x p).Proper)
    (hv : 0 < V) (hw : V < W) (hr : RegularForPulse k K W x) :
    ∃ c : Cell P, c.top = taper W V ∧ c.Planar ∧
      c.Plays k K 0 d (fun p => (x p).stretch 0) (fun p => (x p).stretch 0) := by
  rcases hr with hz | ⟨c, h, a, b, hc, hle, he⟩
  · exact ⟨flat W V, rfl, fun _ _ => Flat.stretch 0, plays_flat hd ht hS hx hz hv hw⟩
  let C : Cell P := ⟨taper W V, fun p => freeze.field (c.u p)⟩
  have le (v : ℝ) (hv : 0 ≤ v) : C.top v ≤ c.top 0 :=
    (taper.upper hw hv).trans hle
  have hp : C.Planar := fun _ _ => plane _ _
  obtain ⟨δ, hδ, hs⟩ := hc.margin
  refine ⟨C, rfl, hp, plays_plane hd ht hS (hx.mono fun _ hp => hp.stretch _) hv hw rfl hp
    (fun _ _ _ _ => rfl) ?_ hδ ?_⟩
  · rintro ⟨p, z⟩ ⟨hp, hv, hw, hu⟩
    have cd := hc.cd (p, freeze.point z)
      ⟨hp, ⟨le_rfl, hc.good.pos.le⟩, ⟨hw.1, hw.2.trans (le _ hv.1)⟩, hu⟩
    exact freeze.joint (z := (p, z)) cd
  · obtain ⟨ε, hε, _, _, he'⟩ := hc.good.ends
    filter_upwards [hs, he'] with p hs he'
    rw [Face.stretch_zero_eq (he p)]
    refine solves hk hs.solves ?_ hc.good.cdL (he' 0 (.inl hε.le)) hd.tilt_pos
    rintro z ⟨hv, hw, hu⟩
    exact ⟨⟨le_rfl, add_nonneg hc.good.pos.le hδ.le⟩,
      ⟨hw.1, hw.2.trans (add_le_add (le _ hv.1) le_rfl)⟩, hu⟩

end Cell

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block
