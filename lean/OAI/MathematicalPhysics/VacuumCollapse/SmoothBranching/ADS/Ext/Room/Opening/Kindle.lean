module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.BoilerHelpers
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorEllCRTools
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KerrK.ExteriorEllKerrKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBEEZoom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.ZoomDiff
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Solver.Ward
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Canals.RRoomCanals
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Fuse

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# The stationary opening

For the pilot (reflecting exterior construction). See ADS
`rattach` for the attachment procedure and `rell` for stationary
corrections. This is a module of general lemmas about the elliptic
response, independent of the wave program, the sweep method and
the details of prices and apertures.

We have a *swept* but not yet stationary-solver-native metric.
It was obtained by editing a preliminary response. We also have
a footprint where sources could be supported leaving the target
exterior clean; and a cutoff guarding approach to this exterior.
The aim is to promote the swept metric to the shadow of a stationary
metric with **real** sources on the allowed footprint/basin, preserving
the swept accuracy and continuing at the right width on the whole
target exterior.

* `Instructions.surgery`: incorporate the edit via light-response
  surgery, adjusting also the gauge source. Both gauge and stress
  sources are masked; the high price achieved on the guard for the
  sweep densities and gauge protects the losses of masking. Thus we
  get a response with very small divergence residual, at high price.
* `Wick.kindle`: represent last sources, correct the stress conservatively
  in real representatives (`Fuse`). This costs Hölder width losses
  and clearance losses covered by that high price. Check hypotheses
  including the two levels of supported-source smallness and comparison
  with a nominal solution; compare corrected and uncorrected responses.
* `Instructions.ignite` combines the two.
* `Kindling` (first part of file) handles continuation.

Even after the final stationary stress correction (still with spatially
compact support), the exterior stays clear. The metric there is defined
by directly shadowing the real response; it inherits the vacuum equation
and gauge, and also continues at no additional width through patches
avoiding the support and the equatorial cluster.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Opening

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix KArith

open Ultra ZoomCalc Ell AxK EE.Spot
open scoped Matrix Matrix.Norms.Elementwise ContDiff Topology
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open Filter

private theorem gaugeDen_zero {w : FieldV} {x}
    (μ) (g) (hv : w =ᶠ[𝓝 x] 0) : DeT.gaugeDen μ g w x = 0 := by
  have d : dv w x = 0 := by
    funext i j
    have hx : (fun _ => (0 : ℝ)) =ᶠ[Cal.hood x] (fun y => w y j) :=
      hv.symm.mono (fun _ h => congrFun h j)
    exact (Cal.D_congr (Cal.nice_const _) hx i).symm.trans (Cal.D_const ..)
  have h : DeT.symD g w x = 0 := by
    ext i j
    simp [DeT.symD, nablaCov, EE.nablaCov, hv.eq_of_nhds, d]
  rw [DeT.gaugeDen, h, EE.rev_zero, EE.raise_zero, smul_zero]

section
variable [Respond]

theorem vacuum_off {h a S H} (s : Safe h a 0 S H) (b : RawOK h)
    (eqn : divDen (cr h a 0 S H) S = 0) {x}
    (hx : belt ∈ 𝓝 x) (z : S x = 0) (y : H x = 0) :
    ricci (cr h a 0 S H) x = 0 ∧ DeT.w (cr h a 0 S H) (Kerr.bl a) x = 0 := by
  let g := cr h a 0 S H
  have hy : Y 0.01 h 0 (divDen (cr h a 0 S H) S) := eqn.symm ▸ Y.zero
  have m := mem_of_mem_nhds hx
  have hv : DeT.w g (Kerr.bl a) - H =ᶠ[𝓝 x] 0 := by
    filter_upwards [hx] with t mt
    exact norm_le_zero_iff.mp ((b.gauge s hy).bound _ mt |>.trans_eq (mul_zero _))
  refine ⟨?_, (sub_eq_zero.mp hv.eq_of_nhds).trans y⟩
  have gm := (b.sol s).metric x m
  have den := ((b.sol s).solves m).trans z
  rw [DeT.redDen, gaugeDen_zero _ g hv, sub_zero] at den
  have ei := (gm.isMetric.density_zero_iff _ gm.vol_ne.isUnit _ _).mp den
  exact ((gm.isMetric.einstein_zero_iff (Fintype.card_fin 4) ..).mp ei).trans (zero_smul ..)

variable [Zoom]

section
variable {E : Type} [NormedAddCommGroup E] {f : Hy (V 4 → E)}
  {W : Hy (Set (V 4))}

omit [Respond] in
theorem off {x} (hx : x ∉ Canals.hull W)
    (s : Ev (Function.support f ⊆ W)) ⦃r : Hy (V 4)⦄ (h : Reads x r) :
    Ev (f r = 0) := by
  by_contra b
  exact hx ⟨_, h, (s.and (ev_not.mpr b)).mono fun ⟨s',bb⟩ => s' bb⟩

omit [Respond] in
private theorem rate_off [NormedSpace ℝ E] {D : Set (KV 4)}
    (u : D ⊆ (Canals.hull W)ᶜ) (s : Ev (Function.support f ⊆ W)) (p q) :
    RateZ f D p q := by
  intro x hx r hr n
  have m := eventually_nearZ_of_reads (fun x => f x = 0) (off (u hx) s)
  have e : Ev (f =ᶠ[𝓝 r] 0) := (mem_nhdsZ.mp m).mem hr
  constructor
  · exact e.mono fun h => contDiffAt_const.congr_of_eventuallyEq h
  · apply thin.of_bound
    refine ⟨1, one_pos, e.mono fun h => ?_⟩
    change |‖iteratedFDeriv ℝ n f r‖| ≤ _
    rw [(h.iteratedFDeriv ℝ n).eq_of_nhds, iteratedFDeriv_zero]
    simp [abs_nonneg]
end

variable [Threshold]

/-- Raw inputs after waste correction. -/
structure Kindling (h : K) (hr ar : Hy ℝ) (S : Hy FieldM) (H : Hy FieldV)
    (W : Hy (Set (V 4))) : Prop extends OnBench h hr ar 0 S H where
  supportS : Ev (Function.support S ⊆ W)
  supportH : Ev (Function.support H ⊆ W)
  conserved : Ev (divDen (cr hr ar 0 S H) S = 0)

/-- A continuation patch. -/
structure Cell (h : K) (W : Hy (Set (V 4))) (p : ℝ) (x : KV 4) : Prop where
  nonneg : 0 ≤ p
  mem : x ∈ kBelt
  patch : Patch h p x
  avoids : disc p x ⊆ (Canals.hull W)ᶜ

/-- Metric on continuation patches. -/
def lit (hr ar : Hy ℝ) (S : Hy FieldM) (H : Hy FieldV) : KFieldM :=
  shadowZ _ _ (cr hr ar 0 S H)

namespace Kindling

variable {h : K} {hr ar : Hy ℝ} {S : Hy FieldM} {H : Hy FieldV} {W : Hy (Set (V 4))}
  {p : ℝ} {x : KV 4}
variable [KRespond] [SealTheory] (k : Kindling h hr ar S H W) (c : Cell h W p x)

local notation "g" => lit hr ar S H
local notation "R" => cr hr ar 0 S H

include k

private theorem sol : Ev (RawSol ar 0 S H R) :=
  (k.fine.and k.safe).mono fun ⟨f,s⟩ => (SealTheory.rawOK f).sol s

include c

theorem rate : RateZ R (disc p x) 0 p :=
  SealTheory.rate k.toOnBench c.mem c.nonneg c.patch
    (rate_off c.avoids k.supportS ..) (rate_off c.avoids k.supportH ..)

variable [TransferTheory]

theorem draws : DrawsAt g R x :=
  let t := (k.rate c).tame
  t.models_shadowZ.drawsAt t (.disc p x)

theorem hol : Hol g (disc p x) := (k.rate c).hol_shadowZ

variable [AxK.Theory]

theorem symm : (g x).IsSymm := by
  have r := (k.draws c).reads (.rep x)
  have rt : Reads (g x)ᵀ ((R) (rep x))ᵀ := fun i j => r j i
  exact rt.eq r ((k.sol.and (kBelt_belt (.rep x) c.mem)).mono fun ⟨s,m⟩ =>
    (s.metric _ m).isSymm)

-- No need to impose that the target point is in another cell:
-- pull its chosen representative back.

theorem toric : ToricAt g x := by
  constructor
  · intro t
    have r := AxK.model_shiftT (Set.mem_univ _)
      ((Reads.rep t).neg.pair (.rep (AxK.shiftT t x)))
    change Reads (shiftT (-t) (shiftT t x)) _ at r
    rw [← AxK.shiftT_add, neg_add_cancel, AxK.shiftT_zero] at r
    refine Reads.ofZ_eq (((k.draws c).reads r).congr ?_)
    refine (k.sol.and (kBelt_belt r c.mem)).mono fun ⟨s,m⟩ => ?_
    have e := (s.toric _ m).time (rep t)
    simpa only [Function.uncurry, ← Ax.shiftT_add, add_neg_cancel, Ax.shiftT_zero] using e.symm
  · intro z
    have r := AxK.model_rot (Set.mem_univ _)
      ((Reads.rep z).neg.pair (.rep (AxK.rot z x)))
    change Reads (rot (-z) (rot z x)) _ at r
    rw [AxK.rot_neg_rot] at r
    have a := AxK.model_rotM (Set.mem_univ _) (.rep z)
    have t : Reads (AxK.rotM z)ᵀ (Ax.rotM (rep z))ᵀ := fun i j => a j i
    refine Reads.ofZ_eq (((a.mul ((k.draws c).reads r)).mul t).congr ?_)
    refine (k.sol.and (kBelt_belt r c.mem)).mono fun ⟨s,m⟩ => ?_
    have e := (s.toric _ m).axial (rep z)
    simpa only [Function.uncurry, Ax.rot_rot_neg] using e.symm

theorem reversible : ReversibleAt g x := by
  have r := AxK.model_rev (Set.mem_univ _) (.rep (AxK.rev x))
  rw [AxK.rev_rev] at r
  refine Reads.ofZ_eq (((AxK.reads_revM.mul ((k.draws c).reads r)).mul AxK.reads_revM).congr ?_)
  refine (k.sol.and (kBelt_belt r c.mem)).mono fun ⟨s,m⟩ => ?_
  have e := s.rev _ m
  unfold Ax.ReversibleAt at e
  rw [Ax.rev_rev] at e
  exact e.symm

omit [TransferTheory] in
theorem real :
    Ev (ricci R (rep x) = 0 ∧ DeT.w R (Kerr.bl ar) (rep x) = 0) := by
  have hx := c.avoids (NearZ.disc _ _).mem
  have b := eventually_nearZ_of_reads (· ∈ belt) (fun _ r => kBelt_belt r c.mem)
  have m := (mem_nhdsZ.mp b).mem (.rep x)
  filter_upwards [k.safe, k.fine, k.conserved, m, off hx k.supportS (.rep x),
    off hx k.supportH (.rep x)] with _ s f d bx z y
  exact vacuum_off s (SealTheory.rawOK f) d bx z y

theorem vacuum (ne : (g x).det ≠ 0) : ricci g x = 0 :=
  (((k.draws c).spot_ricci ne).reads (.rep x)).eq .zero ((k.real c).mono And.left)

theorem gauge [KerrK.Theory] [CRToolsTheory] {a : K} (spin : Reads a ar)
    (small : |a| ≤ 1/2) (ne : (g x).det ≠ 0) :
    DeT.w g (KerrK.bl a) x = 0 := by
  have n : NearZ (a, x) KerrK.outer := by
    refine ⟨0, ?_⟩
    rintro ⟨u, y⟩ (hy : High 0 _)
    have m := kBelt_margin (kBelt_disc c.mem hy.snd)
    have s : High 0 (u-a) := hy.fst
    have t : |u-a| < 1/2 := by zprice +sign [s]
    have u1 : |u| < 1 := by karith [abs_sub_abs_le_abs_sub u a, t, small]
    exact ⟨u1, lt_of_le_of_lt (KerrK.rplus_le u) (lt_trans (by norm_num) m.1)⟩
  have e : DrawsAt (fun y => (a, y)) (fun y => (ar, y)) x :=
    (DrawsAt.const spin).pair .id
  have e' := DrawsAt.comp (f := fun y => (a, y)) (KerrK.model_bl.drawsAt KerrK.tame_bl n) e
  have bg : DrawsAt (KerrK.bl a) (Kerr.bl ar) x := e'
  exact (((k.draws c).w bg ne (KerrK.metric_bl n.mem).det_ne).reads (.rep x)).eq
    .zero ((k.real c).mono And.right)

end Kindling

/-! ## Real expense of lifting the final sources -/

structure Stores (h a : ℝ) (S : FieldM) (H : FieldV) (T : FieldM)
    (θ : ℝ) (W D : Set (V 4)) : Prop where
  allowed : Allowed 0.01 (h ^ (0.05 : ℝ)) h a 0 S H
  basin : Basin h θ W D
  nominal : NomCap h a θ (cr h a 0 S H)
  source : SourceM T
  terminal : Function.support T ⊆ D
  small : Y 0.01 h (θ ^ (10^12 : ℕ)) (S - T)

namespace Stores

omit [Zoom] [Threshold]

omit [Respond] in
private theorem loss {h : ℝ} (p : 0 < h) (b : h ≤ 1) :
    h ^ (-0.001 : ℝ) ≤ h⁻¹ :=
  (Real.rpow_le_rpow_of_exponent_ge p b (show (-1:ℝ) ≤ -0.001 by norm_num)).trans_eq
    (Real.rpow_neg_one _)

private theorem ready {h a S H T θ W D} (s : Stores h a S H T θ W D)
    (raw : RawOK h) (tiny : h ^ (0.04 : ℝ) ≤ 1 / 4)
    {S' H'} (aS : SourceM S') (aH : SourceV H')
    (support : Function.support S' ⊆ W)
    (y : Y 0.01 h (θ ^ (10^12 : ℕ)) (S' - S))
    (z : Y1 0.01 h (θ ^ (10^12 : ℕ)) (H' - H)) :
    Safe h a 0 S' H' ∧
    Fuse.Ready h a 0 S' H' T θ W D (cr h a 0 S H) := by
  let u := θ ^ (10^12 : ℕ)
  let v := θ ^ (5*tieLoss)
  let cap := h ^ (0.01 : ℝ)
  let c := h ^ (0.05 : ℝ)
  have p := raw.pos
  have b := raw.lt_one.le
  have pos := s.basin.clearance
  have le := s.basin.small.trans (pow_le_of_le_one p.le b (by decide))
  have le1 := le.trans b
  have lc : h ≤ c := (Real.rpow_one _).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_ge p b (by norm_num))
  have pc : 0 ≤ cap := (Real.rpow_pos_of_pos p _).le
  have vc : v ≤ c :=
    (pow_le_of_le_one pos.le le1 (show 5*tieLoss ≠ 0 by decide)).trans (le.trans lc)
  have ve : 0 ≤ v := pow_nonneg pos.le _
  have uv : u ≤ h * v := by
    apply le_trans _ (mul_le_mul_of_nonneg_right le ve)
    rw [show θ * v = θ ^ (5*tieLoss+1) from (pow_succ' ..).symm]
    exact pow_le_pow_of_le_one pos.le le1 (by decide)
  have uc : u ≤ c := uv.trans ((mul_le_of_le_one_left ve b).trans vc)
  have cc : c ≤ cap / 4 := by
    dsimp [c]
    rw [show (0.05:ℝ) = 0.01 + 0.04 by norm_num, Real.rpow_add p, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left tiny pc
  have cm : c ≤ cap / 2 := by karith [cc, pc]
  have seq : u + c ≤ cap / 2 := by karith [uc, cc]
  have slack : cap / 2 ≤ cap := half_le_self pc
  have al := s.allowed
  have ac : Allowed 0.01 (cap / 2) h a 0 S' H' := by
    refine ⟨aS, aH, al.spin.trans cm, al.cosmo.trans cm, ?_, ?_⟩
    · exact sub_add_cancel S' S ▸ (y.add al.boundS).mono seq
    · exact sub_add_cancel H' H ▸
        (z.add al.boundH (.of_cd (aH.sub al.sourceH).cd)
          (.of_cd al.sourceH.cd)).mono seq
  have safe := ac.mono slack
  refine ⟨safe, ac, s.basin, s.nominal, ?_, s.source, support, s.terminal, ?_, ?_⟩
  · have lip := raw.lip safe (al.mono (cm.trans slack))
      (by rw [sub_self, abs_zero]; exact y.nonneg) y z
    apply lip.mono
    exact (mul_le_mul_of_nonneg_right (loss p b) y.nonneg).trans
      ((inv_mul_le_iff₀ p).mpr uv)
  · have h2 : h ≤ 1 / 2 := (Real.rpow_one _).symm.trans_le
      ((Real.rpow_le_rpow_of_exponent_ge p b (by norm_num)).trans
        (tiny.trans (by norm_num)))
    have uv2 := uv.trans (mul_le_mul_of_nonneg_right h2 ve)
    rw [← sub_add_sub_cancel S' S T]
    exact (y.add s.small).mono (show u + u ≤ v by karith [uv2])
  · have r := (al.boundS.sub s.small).mono ((add_comm c u).le.trans (seq.trans slack))
    rwa [sub_sub_cancel] at r

end Stores

section
omit [Respond] [Threshold]
variable {w q : ℝ} {h : K} {hr C : Hy ℝ}

private theorem pay (r : Reads h hr) (l : Low w h) (j : C ≲[thin] stepR q) :
    C / hr ≲[thin] stepR (q-w) := by
  simp only [div_eq_mul_inv, sub_eq_add_neg, stepR_add]
  exact j.mul ((r.inv l.ne_zero).price_iff.mp l.inv)

private theorem fits (r : Reads h hr) (l : Low w h) (p : Ev (0 < hr))
    (j : C ≲[thin] stepR q) (z : w < q) : Ev (C ≤ hr) :=
  ((thin_lt (pay r l j) (sub_pos.mpr z)).and p).mono fun ⟨a, b⟩ => by
    simpa only [stepR_zero, div_le_one b] using (le_abs_self _).trans a.le

private theorem tiny_h (r : Reads h hr) (p : 0 < h) (t : High 0 h) (P : ℝ → Prop)
    (j : ∀ᶠ x in 𝓝[>] 0, P x) :
    Ev (P hr ∧ hr ^ (0.04 : ℝ) ≤ 1 / 4) := by
  obtain ⟨δ, dp, hp⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp j
  have qp : 0 < (1/4 : ℝ) ^ (25 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have small {u : ℝ} (up : 0 < u) : Ev (|hr| < u) :=
    r.abs.ev_lt (.real u) (by
      have : 0 < K.real u := by simpa using K.real_strictMono up
      simpa [abs_of_pos this] using t.abs_lt (ExactPrice.real up.ne').low)
  filter_upwards [r.ev_pos p, small dp, small qp] with _ b z w
  refine ⟨hp ⟨b, (abs_lt.mp z).2⟩, ?_⟩
  apply (Real.rpow_le_rpow b.le (abs_lt.mp w).2.le (by norm_num)).trans
  rw [← Real.rpow_mul (by norm_num), show (25:ℝ) * 0.04 = 1 by norm_num, Real.rpow_one]
end

/-! ## Final lift -/

variable [KRespond] [SealTheory]

/-- K anchor produced by surgery. Fee `w`; compare sources at price `t`
against baseline; divergence residual already at the higher price `q`.
The clearance conditions refer only to support. -/
structure Wick (w t q : ℝ) (h a : K) (S : KFieldM) (H : KFieldV)
    (W : Hy (Set (V 4))) (P : KFieldM) (G : KFieldV) : Prop where
  sourceS : KSourceM w P
  sourceH : KSourceV w G
  clearS : Ell.Clear (Function.support P) W
  clearH : Ell.Clear (Function.support G) W
  boundS : KY h t (P - S)
  boundH : KY1 h t (G - H)
  force : KY h q (divDen (kcr h a 0 P G) P)

/-- Preservation of K accuracy where continuing a real response. -/
structure Spark (q : ℝ) (h a : K) (P : KFieldM) (G : KFieldV)
    (hr ar : Hy ℝ) (W : Hy (Set (V 4))) (Sr : Hy FieldM) (Hr : Hy FieldV) : Prop
    extends Kindling h hr ar Sr Hr W where
  close {p x} : Cell h W p x →
    Price q (lit hr ar Sr Hr x - kcr h a 0 P G x)

variable {w t q e v : ℝ} {h a : K} {P S : KFieldM} {G H : KFieldV}
  {hr ar θ : Hy ℝ} {Sr T : Hy FieldM} {Hr : Hy FieldV} {W D : Hy (Set (V 4))}

/-- Applying Fuse to an anchor ready for the final high-priced correction. -/
private theorem spark [Fuse.Theory] [TransferTheory] [AxK.Theory]
    (hot : Hot w h a 0 P G hr ar 0 Sr Hr)
    (size : ∃ c, Reads (c : K) θ ∧ ExactPrice e c)
    {gd : Hy FieldM} (ready : Ev (Fuse.Ready hr ar 0 Sr Hr T θ W D gd))
    (support : Ev (Function.support Hr ⊆ W))
    (force : KY h q (divDen (kcr h a 0 P G) P))
    (large : 10*tieLoss*e + 0.01*w < q)
    (target : v ≤ q - 0.01*w - tieLoss*e - w) :
    ∃ U V, Spark v h a P G hr ar W U V := by
  obtain ⟨B,b⟩ := Fuse.Theory.solve hot size ready ⟨_, large, force⟩
  have k : Kindling h hr ar (Sr+B) Hr W := {
    reads := hot.reads
    pos := hot.pos
    fine := hot.fine
    safe := b.good.mono fun x => x.safe
    supportS := (ready.and b.good).mono fun ⟨x,y⟩ =>
      (Function.support_add ..).trans (Set.union_subset x.support y.support)
    supportH := support
    conserved := b.good.mono fun x => x.equation
  }
  refine ⟨_, _, k, ?_⟩
  intro p x c
  obtain ⟨C,j,y⟩ := b.bound force
  have m := SealTheory.models hot.toOnBench hot.spin hot.cosmo hot.matchS.models hot.matchS.tame
    hot.matchH.models hot.matchH.tame
  refine Price.mono (((((k.draws c).reads (.rep x)).sub
    (m c.mem (.rep x))).price_norm_iff.mpr ?_)) target
  refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_) (pay hot.reads hot.width j)
  filter_upwards [y, hot.fine, k.safe, hot.safe, kBelt_belt (.rep x) c.mem]
    with _ y f s s₀ m
  have raw := SealTheory.rawOK f
  have pos := y.nonneg
  have xlip := raw.lip (d := C) s s₀ (by rw [sub_self, abs_zero]; exact pos)
    (by rw [add_sub_cancel_left]; exact y)
    (by rw [sub_self]; exact Y1.zero.mono pos)
  exact (xlip.bound _ m).trans
    ((mul_le_mul_of_nonneg_right (Stores.loss raw.pos raw.lt_one.le) pos).trans_eq
      (inv_mul_eq_div _ _))

/-- Lift a final anchor and light it. -/
theorem Wick.kindle [Fuse.Theory] [TransferTheory] [AxK.Theory] [BoxTheory]
    (b : Wick w t q h a S H W P G)
    (size : ∃ c, Reads (c : K) θ ∧ ExactPrice e c)
    (rh : Reads h hr) (ra : Reads a ar)
    (s : BeltSize h w) (tiny : High 0 h)
    (sourceS : KSourceM w S) (sourceH : KSourceV w H)
    (matchS : MatchesM S Sr) (matchH : MatchesV H Hr)
    (stock : Ev (Stores hr ar Sr Hr T θ W D))
    (thinly : 10^12 * e < t - 0.01*w)
    (large : 10*tieLoss*e + 0.01*w < q)
    (target : v ≤ q - 0.01*w - tieLoss*e - w) :
    ∃ U V, Spark v h a P G hr ar W U V := by
  have small := tiny_h rh s.pos tiny Fine SealTheory.eventually_fine
  have region := stock.mono fun j => j.basin.toRegion
  obtain ⟨A,mA,uA⟩ := BoxTheory.makeM_clear b.sourceS region b.clearS
  obtain ⟨B,mB,uB⟩ := BoxTheory.makeV_clear b.sourceH region b.clearH
  have r : Ev (Safe hr ar 0 A B ∧
      Fuse.Ready hr ar 0 A B T θ W D (cr hr ar 0 Sr Hr)) := by
    obtain ⟨C,p,y⟩ := ((mA.sub matchS).buy (b.sourceS.sub sourceS).hol rh s.pos s.le_one s.low
      (by norm_num : (0:ℝ)<0.01) (by norm_num)).y b.boundS
    obtain ⟨C',p',z⟩ := ((mB.sub matchH).buy (b.sourceH.sub sourceH).hol rh s.pos s.le_one s.low
      (by norm_num : (0:ℝ)<0.01) (by norm_num)).y1 b.boundH
    obtain ⟨c,rc,pc⟩ := size
    have fits' {X : Hy ℝ} (j : X ≲[thin] stepR (t-0.01*w)) : Ev (X ≤ θ^(10^12 : ℕ)) :=
      fits (rc.pow _) (pc.2.pow _) (stock.mono fun a => pow_pos a.basin.clearance _) j
        (by push_cast; norm_num at thinly ⊢; exact thinly)
    filter_upwards [stock, small, mA.source, mB.source, uA, y, z, fits' p, fits' p']
      with _ i f s₁ s₂ u y z le le'
    exact i.ready (SealTheory.rawOK f.1) f.2 s₁ s₂ u (y.mono le) (z.mono le')
  have hot : Hot w h a 0 P G hr ar 0 A B :=
    ⟨⟨rh, s.pos, r.mono And.left, small.mono And.left⟩, s.low, ra, .zero,
      b.sourceS, b.sourceH, mA, mB⟩
  exact spark hot size (r.mono And.right) uB b.force large target

end

/-! ## Locality -/

variable [Zoom]

abbrev ein (g : KFieldM) : KFieldM := density 0 (vol g) g

section
variable {x : KV 4} {f g k : KFieldM}

theorem center {A : Type} {u v : KV 4 → A} (e : u =ᶠ[nhdsZ x] v) : u x = v x :=
  (mem_nhdsZ.mp e).mem

theorem dm_congr (e : f =ᶠ[nhdsZ x] g) : dm f x = dm g x :=
  funext fun _ => Matrix.ext fun i j =>
    difZ_congr (e.mono fun _ h => Matrix.ext_iff.mpr h i j) _

theorem ddm_congr (e : f =ᶠ[nhdsZ x] g) : ddm f x = ddm g x :=
  funext fun i => funext fun j =>
    congrFun (dm_congr ((eventually_eventually_nhdsZ e).mono fun _ h =>
      congrFun (dm_congr h) j)) i

theorem christ_congr (e : f =ᶠ[nhdsZ x] g) : christ f x = christ g x := by
  rw [christ, christ, dm_congr e, center e]

theorem ein_congr (e : f =ᶠ[nhdsZ x] g) : ein f x = ein g x := by
  unfold ein density vol
  rw [dm_congr e, ddm_congr e, center e]

theorem w_congr (e : f =ᶠ[nhdsZ x] g) : DeT.w f k x = DeT.w g k x := by
  rw [DeT.w, DeT.w, christ_congr e, center e]

theorem redDen_congr (e : f =ᶠ[nhdsZ x] g)
    {H H' : KFieldV} (ee : H =ᶠ[nhdsZ x] H') :
    DeT.redDen 0 (vol f) f k H x = DeT.redDen 0 (vol g) g k H' x := by
  have u : DeT.w f k - H =ᶠ[nhdsZ x] DeT.w g k - H' :=
    EventuallyEq.sub ((eventually_eventually_nhdsZ e).mono fun _ h => w_congr h) ee
  have d : dv (DeT.w f k - H) x = dv (DeT.w g k - H') x :=
    funext fun _ => funext fun j => difZ_congr (u.mono fun _ h => congrFun h j) _
  unfold DeT.redDen density DeT.gaugeDen DeT.symD nablaCov vol
  rw [d, center u, christ_congr e, dm_congr e, ddm_congr e, center e]

end

/-! ## Masking -/

def applyMask {E : Type} [SMul K E] (c : KV 4 → K) (S : KV 4 → E) :=
  fun x => c x • S x

structure Mask (w : ℝ) (c : KV 4 → K) : Prop where
  lifts : Lifts c
  hol : ∀ x, Hol c (disc w x)
  price : ∀ x, Price 0 (c x)
  time : ∀ t x, c (AxK.shiftT t x) = c x
  axial : ∀ z x, c (AxK.rot z x) = c x
  rev : ∀ x, c (AxK.rev x) = c x

variable {w : ℝ} {c : KV 4 → K}

theorem Mask.matrix {S} (a : Mask w c) (b : KSourceM w S) :
    KSourceM w (applyMask c S) where
  symm x := (b.symm x).smul _
  toric x := {
    time t := by unfold applyMask; rw [a.time, (b.toric x).time]
    axial z := by
      unfold applyMask
      rw [a.axial, (b.toric x).axial, mul_smul_comm, smul_mul_assoc]
  }
  rev x := by
    unfold ReversibleAt applyMask
    rw [a.rev, b.rev, mul_smul_comm, smul_mul_assoc]
  lifts := a.lifts.smul b.lifts
  hol x := (a.hol x).smul (b.hol x)
  support _ hx := b.support (fun h => hx (by unfold applyMask; rw [h, smul_zero]))

theorem Mask.vector {v} (a : Mask w c) (b : KSourceV w v) :
    KSourceV w (applyMask c v) where
  time x t := by unfold applyMask; rw [a.time, b.time x t]
  axial z x := by unfold applyMask; rw [a.axial, b.axial, Matrix.mulVec_smul]
  rev x := by unfold applyMask; rw [a.rev, b.rev, Matrix.mulVec_smul]
  lifts := a.lifts.smul b.lifts
  hol x := (a.hol x).smul (b.hol x)
  support _ hx := b.support (fun h => hx (by unfold applyMask; rw [h, smul_zero]))

theorem Mask.mask_price {E : Type} [Prices E] [SMul K E] [PriceSMul K E] (a : Mask w c)
    {p} {S : KV 4 → E} {x} (h : Price p (S x)) :
    Price p (applyMask c S x) :=
  ((a.price x).smul h).mono (zero_add _).ge

/-! ## Updating and cutting -/

variable [KRespond]
variable {h a : K} {S k : KFieldM} {H v : KFieldV} {t q : ℝ} {A Foot : Set (KV 4)}

/-- Input for exterior surgery.

`k` edits a preliminary solution, through the sweep. `v` is the resulting
gap of gauge covectors, in the same background. The edit and gap have price
at least roughly t, and are supported strictly inside (in practice well
inside) A. Gauge gap and edited Einstein density both reach the much higher
price q in A where the cutoff c is nonzero. At this point there are **no**
vacuum requirements inside A where c vanishes or outside A.
-/
structure Instructions
    (w t q : ℝ) (h a : K) (S : KFieldM) (H : KFieldV)
    (k : KFieldM) (v : KFieldV) (c : KV 4 → K) (A Foot : Set (KV 4)) : Prop where
  pos : 0 < t
  width : w ≤ t / 10
  le : t ≤ q
  seed : Light w h a 0 S H
  supported : Function.support S ⊆ A
  gauge_supported : Function.support H ⊆ Foot
  force : KY h (100*q) (divDen (kcr h a 0 S H) S)
  edit : KSourceM w k
  gap : KSourceV w v
  formula : Set.EqOn
    (DeT.w (kcr h a 0 S H + k) (KerrK.bl a) - DeT.w (kcr h a 0 S H) (KerrK.bl a))
    v kBelt
  outside : ∀ x, x ∉ A → k =ᶠ[nhdsZ x] 0
  edit_price : ∀ x ∈ kBelt, Price (100*t) (k x)
  gap_price : ∀ x ∈ kBelt, Price (98*t) (v x)
  mask : Mask w c
  covers : ∀ x ∈ A, x ∉ Foot → c x = 1
  swept : ∀ x ∈ kBelt, x ∈ A → c x ≠ 0 →
    Price (100*q) (ein (kcr h a 0 S H + k) x) ∧ Price (100*q) (v x)

/-- Sources supported on the footprint. Despite masking and solving
anew, we keep a very high divergence price. -/
structure Anchor
    (w t q : ℝ) (h a : K) (S : KFieldM) (H : KFieldV)
    (k : KFieldM) (Foot : Set (KV 4))
    (P : KFieldM) (G : KFieldV) : Prop where
  light : Light w h a 0 P G
  supportP : Function.support P ⊆ Foot
  supportG : Function.support G ⊆ Foot
  closeP : KY h (90*t) (P - S)
  closeG : KY1 h (90*t) (G - H)
  force : KY h (96*q) (divDen (kcr h a 0 P G) P)
  close : KX h (98*q) (kcr h a 0 P G - (kcr h a 0 S H + k))

section
open Ell.Solver

variable [LightTheory] [ArcTheory] [Cal.ZoomTheory] [KerrK.Theory] [AxK.Theory]

theorem fee_dm (l : Light w h a 0 S H) {x} (m : x ∈ kBelt) :
    Price 0 (dm (kcr h a 0 S H) x) := by
  obtain ⟨_,r⟩ := Radius.total l.pos x
  intro i
  rw [show dm (kcr h a 0 S H) x i = Cal.D i _ x from
    Matrix.ext fun _ _ => (((LightTheory.sol l).metric _ m).nice.difZ_D ..).symm]
  exact (light_toll l m r).first i

omit [AxK.Theory] in
private theorem fine_gauge (l : Light w h a 0 S H) :
    FineOnBelt (DeT.w (kcr h a 0 S H) (KerrK.bl a) - H) :=
  fun x m =>
    let hg := Ward.response l
    let hb := Ward.bl l.spin
    (holAt_w (hg.holAt m) (hg.nd m).ne (hb.holAt m) (hb.nd m).ne).sub
      ⟨_, l.sourceH.hol x⟩
end

namespace Instructions

def adjusted (H v : KFieldV) (c : KV 4 → K) : KFieldV :=
  H + (v - applyMask c v)

def masked (S : KFieldM) (c : KV 4 → K) : KFieldM :=
  S - applyMask c S

variable (i : Instructions w t q h a S H k v c A Foot)
include i

local notation "g₀" => kcr h a 0 S H
local notation "H₁" => adjusted H v c
local notation:max "g₁" T:arg => kcr h a 0 T H₁
local notation:max "S₂" T:arg => masked T c

theorem source : KSourceV w H₁ :=
  i.seed.sourceH.add (i.gap.sub (i.mask.vector i.gap))

variable [AxK.Theory]

theorem gap_outside {x} (m : x ∈ kBelt) (hx : x ∉ A) :
    v =ᶠ[nhdsZ x] 0 := by
  filter_upwards [eventually_eventually_nhdsZ (i.outside x hx),
    mem_nhdsZ.mpr (kBelt_wide.near m)] with y ey my
  rw [← i.formula my]
  exact sub_eq_zero.mpr (w_congr (ey.mono fun _ h => by
    rw [Pi.add_apply, h, Pi.zero_apply, add_zero]))

theorem support : Function.support H₁ ⊆ Foot := by
  intro x h
  by_contra n
  have m := kSourceAnn_subset (i.source.support h)
  have z : H x = 0 := of_not_not fun e => n (i.gauge_supported e)
  apply h
  rw [adjusted, Pi.add_apply, z, zero_add, Pi.sub_apply, applyMask]
  by_cases b : x ∈ A
  · rw [i.covers x b n, one_smul, sub_self]
  · rw [center (i.gap_outside m b), Pi.zero_apply, smul_zero, sub_self]

variable [ArcTheory]

private theorem cut_gap : KX h (99*q) (applyMask c v) := by
  have s := i.seed.size
  have hol := fun x (_ : x ∈ kBelt) => (i.mask.vector i.gap).hol x
  have y : KY h (100*q) (applyMask c v) := by
    refine KY.of_price s.pos s.price fun x m => ?_
    by_cases n : c x = 0
    · rw [applyMask, n, zero_smul]; exact .zero
    apply i.mask.mask_price
    by_cases b : x ∈ A
    · exact (i.swept x m b n).2
    · rw [center (i.gap_outside m b)]
      exact Price.zero
  exact ((y.toKY1 s hol).toKX s hol).mono (by karith [i.width, i.le, i.pos])

theorem adjusted_price : KY1 h (97*t) (H₁ - H) := by
  rw [adjusted, add_sub_cancel_left]
  have s := i.seed.size
  have y : KY h (98*t) (v - applyMask c v) :=
    KY.of_price s.pos s.price fun x m =>
      (i.gap_price _ m).sub (i.mask.mask_price (i.gap_price _ m))
  apply (y.toKY1 s (fun x _ => (i.gap.sub (i.mask.vector i.gap)).hol x)).mono
  karith [i.width, i.pos]

theorem edited [LightToolsTheory] :
    ∃ T, Light w h a 0 T H₁ ∧ KY h (97*t) (T - S) ∧
      Set.EqOn (g₁ T) (g₀ + k) kBelt := by
  have s := i.seed.size
  have hol := fun x (_ : x ∈ kBelt) => i.edit.hol x
  have y := KY.of_price s.pos s.price i.edit_price
  have b : KX h (97*t) k :=
    ((y.toKY1 s hol).toKX s hol).mono (by karith [i.width, i.pos])
  obtain ⟨T,b₁,c₁,_,e⟩ := LightToolsTheory.update i.seed (by karith [i.pos]) i.edit b
    i.source i.adjusted_price
  exact ⟨_,b₁,c₁,e⟩

variable [LightTheory] {T : KFieldM}

section
variable (l : Light w h a 0 T (adjusted H v c))
  (e : Set.EqOn (kcr h a 0 T (adjusted H v c)) (kcr h a 0 S H + k) kBelt)

omit [ArcTheory] in
include l e in
theorem supported_pre : Function.support T ⊆ A := by
  intro x n
  by_contra ha
  have m := kSourceAnn_subset (l.sourceS.support n)
  apply n
  have ef : g₁ T =ᶠ[nhdsZ x] g₀ := by
    filter_upwards [mem_nhdsZ.mpr (kBelt_wide.near m), i.outside x ha] with y m h
    rw [e m, Pi.add_apply, h, Pi.zero_apply, add_zero]
  have eh : H₁ =ᶠ[nhdsZ x] H := by
    filter_upwards [i.gap_outside m ha] with y h
    rw [adjusted, Pi.add_apply, Pi.sub_apply, applyMask, h]
    simp
  rw [← (LightTheory.sol l).solves m, redDen_congr ef eh, (LightTheory.sol i.seed).solves m]
  exact of_not_not fun z => ha (i.supported z)

variable [Cal.ZoomTheory] [KerrK.Theory]
include e

private theorem gauge : KX h (99*q) (DeT.w (g₁ T) (KerrK.bl a) - H₁) := by
  have z := (LightTheory.gauge i.seed i.force).mono
    (show 99*q ≤ 100*q by karith [i.le, i.pos])
  apply (z.add i.cut_gap (fine_gauge i.seed)
    (fun x _ => ⟨_, (i.mask.vector i.gap).hol x⟩)).congr
  intro x m
  have ef := w_congr (k := KerrK.bl a) (x := x)
    (eventuallyEq_of_mem (mem_nhdsZ.mpr (kBelt_wide.near m)) e)
  have ew := i.formula m
  rw [Pi.add_apply, Pi.sub_apply, Pi.sub_apply, ef]
  conv_rhs => arg 2; rw [adjusted, Pi.add_apply, Pi.sub_apply, ← ew, Pi.sub_apply]
  abel

include l

/-- Density before cutting stress. -/
theorem defect (x) (m : x ∈ kBelt) : Price (99*q) (ein (g₁ T) x - T x) :=
  let j := (Ell.Solver.Ward.response l).nd m
  (LightTheory.sol l).solves.density_price m
    j.price j.det.low (fee_dm l m) (fine_gauge l _ m) (i.gauge e)

theorem masked_price (x) (m : x ∈ kBelt) : Price (98*q) ((S₂ T) x - T x) := by
  rw [masked, Pi.sub_apply, sub_sub_cancel_left]
  apply Price.neg
  by_cases n : c x = 0
  · rw [applyMask, n, zero_smul]; exact .zero
  apply i.mask.mask_price
  by_cases ha : x ∈ A
  · have he := (i.swept x m ha n).1
    rw [← ein_congr
      (eventuallyEq_of_mem (mem_nhdsZ.mpr (kBelt_wide.near m)) e)] at he
    rw [← sub_sub_cancel (ein (g₁ T) x) (T x)]
    have qp := i.pos.trans_le i.le
    exact (he.mono (by karith [qp])).sub ((i.defect l e x m).mono (by karith [qp]))
  · have t : T x = 0 := of_not_not fun z => ha (i.supported_pre l e z)
    exact t.symm ▸ Price.zero

omit [Cal.ZoomTheory] [KerrK.Theory] [ArcTheory] in
theorem masked_support : Function.support (S₂ T) ⊆ Foot := by
  intro x n
  by_contra hx
  apply n
  rw [masked, Pi.sub_apply, applyMask]
  by_cases ha : x ∈ A
  · rw [i.covers x ha hx, one_smul, sub_self]
  · rw [show T x = 0 from of_not_not fun z => ha (i.supported_pre l e z), smul_zero, sub_self]

theorem stress_edit : KY h (98*q) (S₂ T - T) :=
  KY.of_price l.pos l.size.price (i.masked_price l e)

theorem light : Light w h a 0 (S₂ T) H₁ := by
  obtain ⟨p,hp,y⟩ := l.highS
  refine { l with sourceS := l.sourceS.sub (i.mask.matrix l.sourceS), highS := ?_ }
  refine ⟨min p (98*q), lt_min hp (by karith [i.pos, i.le]), ?_⟩
  exact sub_add_cancel (S₂ T) T ▸
    ((i.stress_edit l e).mono (min_le_right ..)).add (y.mono (min_le_left ..))

theorem response : KX h (98*q) (g₁ (S₂ T) - g₁ T) :=
  LightTheory.lip (i.light l e) l (by rw [sub_self]; exact .zero) (i.stress_edit l e)
    (by rw [sub_self]; exact .zero)

theorem pay_force [EE.Theory] [ElemTheory] :
    KY h (96*q) (divDen (g₁ (S₂ T)) (S₂ T)) := by
  have l₂ := i.light l e
  have n := Ell.Solver.Ward.response l
  have n₂ := Ell.Solver.Ward.response l₂
  have qp := i.pos.trans_le i.le
  have ww : w ≤ q := by karith [i.width, i.le, qp]
  refine KY.of_price l.pos l.size.price fun x hx => ?_
  have disc_mem := (disc_anti l.size.nonneg).trans (kBelt_disc hx)
  have d : EE.MatchDisc w x (98*q) 0 (g₁ (S₂ T)) (g₁ T) := by
    refine ⟨(LightTheory.sol l₂).hol x hx, (LightTheory.sol l).hol x hx, fun y hy => ?_⟩
    have m := disc_mem hy
    exact ⟨(n₂.nd m).price, (n.nd m).price,
      ((i.response l e).bound y m).mono (by rw [zero_add])⟩
  have f : EE.MatchDisc w x (98*q) (-q) (S₂ T) (ein (g₁ T)) := by
    refine ⟨l₂.sourceS.hol x, hol_density d.right (.disc ..)
      (fun _ m => (n.nd (disc_mem m)).det) _, fun y hy => ?_⟩
    have m := disc_mem hy
    have base : Price (-q) (T y) := by
      obtain ⟨p,hp,h⟩ := l.highS
      exact (h.price l.size y m).mono (by karith [qp, ww, hp])
    have left := i.masked_price l e y m
    have right := i.defect l e y m
    constructor
    · rw [← sub_add_cancel (S₂ T y) (T y)]
      exact (left.mono (by karith [qp])).add base
    · rw [← sub_add_cancel (ein _ y) (T y)]
      exact (right.mono (by karith [qp])).add base
    · rw [← sub_sub_sub_cancel_right _ _ (T y)]
      exact (left.mono (by karith [qp])).sub (right.mono (by karith [qp]))
  have p := (d.divDen_at mem_disc_self (n₂.nd hx).det.low (n.nd hx).det.low f).diff
  have hm := (LightTheory.sol l).metric x hx
  unfold ein at p
  rw [hm.divDen_density _ hm.isVolumeAt, sub_zero] at p
  exact p.mono (by karith [ww])

end

/-- Preserve the sweep's edit through the opening, to high price. -/
theorem surgery [EE.Theory] [ElemTheory] [Cal.ZoomTheory] [LightToolsTheory]
    [KerrK.Theory] :
    ∃ P G, Anchor w t q h a S H k Foot P G := by
  obtain ⟨T,l,y,e⟩ := i.edited
  refine ⟨_, _, i.light l e, i.masked_support l e, i.support, ?_,
    i.adjusted_price.mono (by karith [i.pos]), i.pay_force l e, ?_⟩
  · rw [← sub_add_sub_cancel (S₂ T) T S]
    exact ((i.stress_edit l e).mono (by karith [i.le, i.pos])).add
      (y.mono (by karith [i.pos]))
  · refine (i.response l e).congr fun x m => ?_
    rw [Pi.sub_apply, Pi.sub_apply, e m]

end Instructions

/-! ## Surgery plus final lift -/

variable [Respond] [Threshold]
variable {e : ℝ} {Base : KFieldM} {hr ar θ : Hy ℝ} {T Sr : Hy FieldM}
  {Hr : Hy FieldV} {W D : Hy (Set (V 4))}

structure Burning (t q : ℝ) (h : K) (hr ar : Hy ℝ)
    (base target : KFieldM) (W : Hy (Set (V 4))) (Sr : Hy FieldM) (Hr : Hy FieldV) : Prop
    extends Kindling h hr ar Sr Hr W where
  base_close {p x} : Cell h W p x → Price t (lit hr ar Sr Hr x - base x)
  high_close {p x} : Cell h W p x → Price q (lit hr ar Sr Hr x - target x)

omit [KRespond] [Respond] [Threshold] in
private theorem clear_mono (u : Ell.Clear Foot W) {V} (sub : V ⊆ Foot) : Ell.Clear V W :=
  let ⟨_,s⟩ := u
  ⟨_, fun x h => (s x h).mono_right sub⟩

theorem Instructions.ignite [EE.Theory] [ElemTheory] [Cal.ZoomTheory]
    [LightToolsTheory] [LightTheory] [AxK.Theory] [ArcTheory]
    [SealTheory] [Fuse.Theory] [TransferTheory] [BoxTheory]
    (i : Instructions w t q h a S H k v c A Foot)
    [KerrK.Theory]
    (early : Light w h a 0 Base H)
    (buy : KY h (90*t) (S - Base))
    (matchS : MatchesM Base Sr) (matchH : MatchesV H Hr)
    (stock : Ev (Stores hr ar Sr Hr T θ W D))
    (clear : Ell.Clear Foot W)
    (rh : Reads h hr) (ra : Reads a ar)
    (size : ∃ z : K, Reads z θ ∧ ExactPrice e z)
    (cost : 10^12 * e ≤ t) :
    ∃ U V, Burning t q h hr ar (kcr h a 0 Base H) (kcr h a 0 S H + k) W U V := by
  obtain ⟨P,G,r⟩ := i.surgery
  have wick : Wick w (90*t) (96*q) h a Base H W P G := by
    refine ⟨r.light.sourceS, r.light.sourceH, clear_mono clear r.supportP,
      clear_mono clear r.supportG, ?_, r.closeG, r.force⟩
    rw [← sub_add_sub_cancel P S Base]
    exact r.closeP.add buy
  have loss : (tieLoss : ℝ) = 10^6 := by norm_num [tieLoss]
  have tp := i.pos
  have le := i.le
  have width := i.width
  obtain ⟨U,V,burn⟩ := wick.kindle (v := q) size rh ra early.size early.high
    early.sourceS early.sourceH matchS matchH stock (by karith [le, tp, width, cost])
    (by rw [loss]; karith [le, tp, width, cost]) (by rw [loss]; karith [le, tp, width, cost])
  refine ⟨_, _, burn.toKindling, ?_, ?_⟩
  · intro p x m
    have j := LightTheory.lip r.light early (by rw [sub_self]; exact .zero)
      wick.boundS wick.boundH
    rw [← sub_add_sub_cancel _ (kcr h a 0 P G x)]
    exact ((burn.close m).mono le).add ((j.bound _ m.mem).mono (by karith [le, tp]))
  · intro p x m
    rw [← sub_add_sub_cancel _ (kcr h a 0 P G x)]
    exact (burn.close m).add ((r.close.bound _ m.mem).mono (by karith [le, tp]))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Opening
