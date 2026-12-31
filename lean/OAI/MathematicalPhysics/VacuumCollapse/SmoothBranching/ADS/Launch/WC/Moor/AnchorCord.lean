module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC.AnchorForm
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealLinear

/-!
# Anchoring: calculus of bounds; radial movement

For the constraint correction of ADS, launch theorem; also SB ADg2.

* `Cord`: estimate calculus for the family with column knobs
  ranging over a ball. Couplings for three comparisons and also
  continuous dependence.
* `Move`: invariant for moving the error, while preserving wall
  compatibility and inner savings.
* `radial_move`: step from adjustable trial, using radial solvers
  at both ends as prepared above, leaving a fixed intermediate shell
  for remaining constraint errors.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC.Moor

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped RealLinear

open Filter Set Canvas Constraint
open scoped ContDiff Real Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

open Radial Ultra Years

abbrev Index [Dial] := Control × Coeff
abbrev Row [Dial] (Y : Type) := Index → Y

abbrev Lit {E : Type} [NormedAddCommGroup E] (x : Hy E) :=
  Near (𝓝 (shade x)) x

section
open SmoothBranching.Extensions
variable [Request] [Design]

def toll [Moment] := M ^ (0.20 : ℝ)

variable [Scene]

lemma toll_small [Sparse] : toll ≺[.base] 1 :=
  Budget.strict_base.mpr (rate_small (a := 0.20) (by norm_num)).strict

lemma gap [Sparse] : M ≺[b1] toll := by
  simpa only [toll, Real.rpow_one] using rate_step (show (0.20 : ℝ) < 1 by norm_num)

abbrev Ball (b : Hy Coeff) := Ev (b ∈ coeffs)

variable [Dial]

abbrev In (a : Hy Index) := Ev (a ∈ rangeSet)
abbrev Pilot (q : Hy Control) := Ev (q ∈ controlSet)

lemma In.pilot {a : Hy Index} (ha : In a) : Pilot a.1 :=
  ha.mono fun h => h.1
lemma In.ball {a : Hy Index} (ha : In a) : Ball a.2 :=
  ha.mono fun h => h.2

lemma Pilot.pair {q : Hy Control} (hq : Pilot q) {b : Hy Coeff} (hb : Ball b) :
    In (q, b) := hq.and hb
lemma Pilot.at0 {q : Hy Control} (hq : Pilot q) : In (q, 0) :=
  hq.mono pair_zero

variable {E F D : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {f g : Hy (Row (E → F))} {r : E → F} {x : Hy E}

abbrev Reg (f : Hy (Row (E → F))) (x : Hy E) : Prop :=
  ∀ ⦃a : Hy Index⦄, In a →
    Ev (Smooth (f a) x ∧ TendsCAt ∞ (𝓝[rangeSet] a) f (f a) x)

abbrev Lip (f : Hy (Row (E → F))) (x : Hy E) : Prop :=
  ∀ ⦃q : Hy Control⦄, Pilot q → ∀ ⦃b c : Hy Coeff⦄, Ball b → Ball c →
    AllJetAt .base ‖b - c‖ (f (q, b) - f (q, c)) x

abbrev Cheap (f : Hy (Row (E → F))) (x : Hy E) : Prop :=
  ∀ ⦃q : Hy Control⦄, Pilot q → AllJetAt b1 (slack q) (f (q, 0)) x

/-- Bounds on a family f.

* all fields smooth, varying continuously at index level.
* at the hyperpoint in question, the jet limits to that of
  standard reference r; rate `toll`.
* Lipschitz jet bound in b.
* at b=0, fine error at cost slack when compared with guide g.

The last three conditions are written as comparisons of two
fields, so each readily passes through nonlinear operations. -/
structure Cord (f g : Hy (Row (E → F))) (r : E → F) (x : Hy E) : Prop where
  lit : Lit x
  sm : Smooth r (shade x)
  reg : Reg f x
  close {a : Hy Index} (ha : In a) :
    Couple .base toll (f a) r r x (shade x)
  span {q : Hy Control} (hq : Pilot q) {b c : Hy Coeff} (hb : Ball b) (hc : Ball c) :
    Couple .base ‖b - c‖ (f (q, b)) (f (q, c)) r x (shade x)
  fine {q : Hy Control} (hq : Pilot q) :
    Couple b1 (slack q) (f (q, 0)) (g (q, 0)) r x (shade x)

abbrev Free (f : Hy (Row (E → F))) (x : Hy E) :=
  Cord f (fun _ _ => 0) (fun _ => 0) x

namespace Cord

lemma self (h : Cord f g r x) : Cord f f r x :=
  ⟨h.lit, h.sm, h.reg, h.close, h.span, fun hq => .same (h.fine hq).left⟩

lemma lip (h : Cord f g r x) : Lip f x :=
  fun _ hq _ _ hb hc => (h.span hq hb hc).cost

lemma near (h : Cord f g r x) {a : Hy Index} (ha : In a) :
    Near (𝓝 (r (shade x))) (f a x) := (h.close ha).left.near

lemma bound (h : Cord f g r x) {a : Hy Index} (ha : In a) :
    AllJetAt .base 1 (f a) x := (h.close ha).left.all

lemma of_close [Sparse] (hx : Lit x) (hr : Smooth r (shade x)) (hf : Reg f x) (hl : Lip f x)
    (he : ∀ ⦃a : Hy Index⦄, In a → AllJetAt .base toll (f a - r) x) :
    Cord f f r x := by
  have hc {a : Hy Index} (ha : In a) := Couple.of_sub hx hr.cd toll_small (he ha)
  refine ⟨hx, hr, hf, hc, fun hq _ _ hb hc' => ?_, fun hq => .same (hc hq.at0).left⟩
  exact ⟨(hc (hq.pair hb)).left, (hc (hq.pair hc')).left, hl hq hb hc'⟩

lemma trans (h : Cord f g r x) {j : Hy (Row (E → F))} (hk : Cord g j r x) : Cord f j r x :=
  ⟨h.lit, h.sm, h.reg, h.close, h.span, fun hq => ⟨(h.fine hq).left, (hk.fine hq).right,
    ((h.fine hq).cost.add (hk.fine hq).cost).congr (.of_forall
      (Eventually.of_forall fun _ => (sub_add_sub_cancel ..).symm))⟩⟩

lemma cheap (h : Free f x) : Cheap f x :=
  fun _ hq => (h.fine hq).cost.congr (.of_forall
    (Eventually.of_forall fun _ => (sub_zero _).symm))

lemma free [Sparse] (hx : Lit x) (hf : Reg f x) (hl : Lip f x) (he : Cheap f x) :
    Free f x := by
  have h : Cord f f (fun _ => 0) x := by
    refine of_close hx (of_ana contDiffAt_const) hf hl (fun a ha => ?_)
    have h1 := hl ha.pilot ha.ball (.of_forall zero_mem_coeffs)
    simp only [sub_zero] at h1
    have hb : ‖a.2‖ ≺[b1] toll := fun hd => gap (hd.trans (coeff_bound ha.ball).bound)
    have hq : slack a.1 ≺[b1] toll := fun hd => gap (hd.trans (slack_small ha.pilot).bound)
    refine ((h1.mono (Budget.base.of_bound hb.strict.bound)).add (absorb (he ha.pilot) hq)).congr
      (.of_forall (Eventually.of_forall fun _ => (sub_zero _).trans (sub_add_cancel _ _).symm))
  exact ⟨hx, h.sm, hf, h.close, h.span, fun hq =>
    ⟨(h.close hq.at0).left, (h.close hq.at0).right,
      (he hq).congr (.of_forall (Eventually.of_forall fun _ => sub_zero _))⟩⟩

lemma of_cheap_right [Sparse] (h : Cord f g r x) (he : Cheap g x) : Free f x :=
  free h.lit h.reg h.lip fun _ hq => ((h.fine hq).cost.add (he hq)).congr
    (.of_forall (Eventually.of_forall fun _ => (sub_add_cancel _ _).symm))

lemma guide (h : Cord f g r x) {g' : Hy (Row (E → F))}
    (he : ∀ ⦃q : Hy Control⦄, Pilot q → Ev (g (q, 0) =ᶠ[𝓝 x] g' (q, 0))) :
    Cord f g' r x :=
  ⟨h.lit, h.sm, h.reg, h.close, h.span, fun hq =>
    (h.fine hq).congr (.of_forall .rfl) (he hq) .rfl⟩

lemma ref (h : Cord f g r x) {r' : E → F} (he : r =ᶠ[𝓝 (shade x)] r') :
    Cord f g r' x :=
  ⟨h.lit, h.sm.congr he.symm, h.reg,
    fun ha => (h.close ha).congr (.of_forall .rfl)
      (h.lit.ev he.eventuallyEq_nhds) he,
    fun hq _ _ hb hc => (h.span hq hb hc).congr (.of_forall .rfl) (.of_forall .rfl) he,
    fun hq => (h.fine hq).congr (.of_forall .rfl) (.of_forall .rfl) he⟩

lemma congr (h : Cord f g r x) {f' : Hy (Row (E → F))}
    (he : Ev (∀ᶠ y in 𝓝 x, ∀ a ∈ rangeSet, f a y = f' a y)) :
    Cord f' g r x := by
  have hev {a : Hy Index} (ha : In a) : Ev (f a =ᶠ[𝓝 x] f' a) :=
    (he.and ha).mono fun he => he.1.mono fun _ hy => hy _ he.2
  refine ⟨h.lit, h.sm, fun a ha => ?_,
    fun ha => (h.close ha).congr (hev ha) (.of_forall .rfl) .rfl,
    fun hq _ _ hb hc => (h.span hq hb hc).congr (hev (hq.pair hb)) (hev (hq.pair hc)) .rfl,
    fun hq => (h.fine hq).congr (hev hq.at0) (.of_forall .rfl) .rfl⟩
  filter_upwards [h.reg ha, hev ha, he] with i hf h0 he
  refine ⟨hf.1.congr h0.symm, hf.2.congr ?_ h0⟩
  filter_upwards [tendsto_snd.eventually he, tendsto_fst.eventually self_mem_nhdsWithin]
    with y hy h using hy _ h

lemma std (hx : Lit x) (hr : Smooth r (shade x)) :
    Cord (fun _ => r) (fun _ => r) r x :=
  ⟨hx, hr, fun _ _ => (hx.ev hr.eventually).mono fun h => ⟨h, h.cd.tendsCAt⟩,
    fun _ => .standard hx hr.cd, fun _ _ _ _ _ => .standard hx hr.cd,
    fun _ => .standard hx hr.cd⟩

lemma zero (hx : Lit x) : Free (fun _ _ => (0:F)) x :=
  std hx (of_ana contDiffAt_const)

lemma post [CompleteSpace D] {v : F → D}
    (h : Cord f g r x) (hv : Smooth v (r (shade x))) :
    Cord (fun a y => v (f a y)) (fun a y => v (g a y)) (fun y => v (r y)) x :=
  ⟨h.lit, h.sm.mpost hv,
    fun _ ha => ((h.reg ha).and ((h.near ha).ev hv.eventually)).mono fun ⟨⟨h1, h2⟩, hv⟩ =>
      ⟨h1.mpost hv, h2.post hv.cd⟩,
    fun ha => (h.close ha).post hv.cd,
    fun hq _ _ hb hc => (h.span hq hb hc).post hv.cd,
    fun hq => (h.fine hq).post hv.cd⟩

lemma pre {v : D → E} {y : Hy D} (h : Cord f g r (v y))
    (hy : Lit y) (hv : Smooth v (shade y)) :
    Cord (fun a t => f a (v t)) (fun a t => g a (v t)) (fun t => r (v t)) y := by
  have he := shade_eq (hy.map_nhds hv.cd.continuousAt)
  have hs := h.sm
  rw [he] at hs
  have hm := MatchJet.standard hy hv.cd
  refine ⟨hy, hv.mpost hs,
    fun _ ha => ((h.reg ha).and (hy.ev hv.eventually)).mono fun ⟨⟨h1, h2⟩, hv⟩ =>
      ⟨hv.mpost h1, hv.cd.tendsCAt.andThen h2⟩,
    fun ha => ?_, fun hq _ _ hb hc => ?_, fun hq => ?_⟩
  · have hh := h.close ha
    rw [he] at hh
    exact hh.pre hm
  · have hh := h.span hq hb hc
    rw [he] at hh
    exact hh.pre hm
  · have hh := h.fine hq
    rw [he] at hh
    exact hh.pre hm

lemma pair {u v : Hy (Row (E → D))} {s : E → D}
    (h : Cord f g r x) (k : Cord u v s x) :
    Cord (fun a y => (f a y, u a y)) (fun a y => (g a y, v a y)) (fun y => (r y, s y)) x :=
  ⟨h.lit, h.sm.prodMk k.sm,
    fun _ ha => ((h.reg ha).and (k.reg ha)).mono fun ⟨⟨h1, h2⟩, k1, k2⟩ => ⟨h1.prodMk k1, h2.prodMk k2⟩,
    fun ha => (h.close ha).prodMk (k.close ha),
    fun hq _ _ hb hc => (h.span hq hb hc).prodMk (k.span hq hb hc),
    fun hq => (h.fine hq).prodMk (k.fine hq)⟩

lemma pi {ι : Type} [Fintype ι] [Nonempty ι] {u v : Hy (Row (E → ι → F))} {s : E → ι → F}
    (h : ∀ i, Cord (fun a y => u a y i) (fun a y => v a y i) (fun y => s y i) x) :
    Cord u v s x := by
  have hx := (h (Classical.arbitrary ι)).lit
  refine ⟨hx, Smooth.pi (fun i => (h i).sm), fun a ha => ?_,
    fun ha => Couple.pi hx (fun i => (h i).close ha),
    fun hq _ _ hb hc => Couple.pi hx (fun i => (h i).span hq hb hc),
    fun hq => Couple.pi hx (fun i => (h i).fine hq)⟩
  exact (eventually_all.mpr fun i => (h i).reg ha).mono fun _ h =>
    ⟨Smooth.pi (fun i => (h i).1), TendsCAt.pi (fun i => (h i).2)⟩

variable [CompleteSpace F]

protected lemma pd {n : ℕ} {u v : Hy (Row (V n → F))} {s : V n → F} {y : Hy (V n)}
    (h : Cord u v s y) (i : Fin n) :
    Cord (fun a => pd i (u a)) (fun a => pd i (v a)) (pd i s) y :=
  ⟨h.lit, h.sm.pd i,
    fun _ ha => (h.reg ha).mono fun ⟨h1, h2⟩ => ⟨h1.pd i,
      (h2.fderiv_right (m := ∞) (by simp)).post
        (contDiffAt_id.clm_apply (contDiffAt_const (c := Pi.single i 1)))⟩,
    fun ha => (h.close ha).pd i,
    fun hq _ _ hb hc => (h.span hq hb hc).pd i,
    fun hq => (h.fine hq).pd i⟩

lemma fst {u v : Hy (Row (E → F × D))} {s : E → F × D}
    (h : Cord u v s x) :
    Cord (fun a y => (u a y).1) (fun a y => (v a y).1) (fun y => (s y).1) x :=
  h.post (of_ana contDiffAt_fst)

lemma add {u v : Hy (Row (E → F))} {s : E → F}
    (h : Cord f g r x) (k : Cord u v s x) :
    Cord (fun a y => f a y + u a y) (fun a y => g a y + v a y)
      (fun y => r y + s y) x :=
  (h.pair k).post (of_ana (contDiffAt_fst.add contDiffAt_snd))

lemma add_free {u : Hy (Row (E → F))} (h : Cord f g r x) (k : Free u x) :
    Cord (fun a y => f a y + u a y) g r x := by
  simpa only [add_zero] using h.add k

lemma sub {u v : Hy (Row (E → F))} {s : E → F}
    (h : Cord f g r x) (k : Cord u v s x) :
    Cord (fun a y => f a y - u a y) (fun a y => g a y - v a y)
      (fun y => r y - s y) x :=
  (h.pair k).post (of_ana (contDiffAt_fst.sub contDiffAt_snd))

lemma smul {u v : Hy (Row (E → ℝ))} {s : E → ℝ}
    (k : Cord u v s x) (h : Cord f g r x) :
    Cord (fun a y => u a y • f a y) (fun a y => v a y • g a y)
      (fun y => s y • r y) x :=
  (k.pair h).post (of_ana (contDiffAt_fst.smul contDiffAt_snd))

lemma mul_left {v : E → ℝ} (h : Cord f g r x) (hv : Smooth v (shade x)) :
    Cord (fun a y => v y • f a y) (fun a y => v y • g a y)
      (fun y => v y • r y) x :=
  (std h.lit hv).smul h

lemma mul_free {v : E → ℝ} (h : Free f x) (hv : Smooth v (shade x)) :
    Free (fun a y => v y • f a y) x := by
  simpa only [smul_zero] using h.mul_left hv

end Cord

section
variable {G H : Hy ArrayFamily} {R : Tensor} {p : Hy (V 4)} {y : Hy (V 3)}

namespace Cord

protected lemma frame (h : Cord G H R p) :
    Cord (fun a => frame (G a)) (fun a => frame (H a)) (frame R) p :=
  h.pair (pi h.pd)

protected lemma data (hy : Lit y) (h : Cord G H R (tx 0 y)) (hs : Sheet R (tx 0 (shade y))) :
    Cord (fun a => data (G a)) (fun a => data (H a)) (data R) y :=
  (pre (v := tx 0) h.frame hy (Eventually.of_forall fun _ => cd_zero.contDiffAt)).post
    (smooth_forms hs.s)

protected lemma wire [Change.API] (hy : Lit y)
    (h : Cord G H R (tx 0 y)) (hs : Sheet R (tx 0 (shade y))) :
    Cord (fun a => wire (G a)) (fun a => wire (H a)) (wire R) y :=
  (Cord.data hy h hs).post (smooth_enc hs.det_data)

lemma slot {u v : Hy (Row Pair)} {d : Pair} (h : Cord u v d y) :
    Cord (fun a => Change.jet (u a)) (fun a => Change.jet (v a)) (Change.jet d) y :=
  h.pair (pi h.fst.pd)

protected lemma roll [Change.API] (hy : Lit y)
    (h : Cord G H R (tx 0 y)) (hs : Sheet R (tx 0 (shade y))) :
    Cord (fun a => roll (G a)) (fun a => roll (H a)) (roll R) y := by
  have ht : Smooth (tx 0) (shade y) := Eventually.of_forall fun _ => cd_zero.contDiffAt
  exact (std hy ht).pair ((pre h.frame hy ht).pair (Cord.wire hy h hs).slot)

section
variable [CoreAPI]

protected lemma pack (h : Cord G H R p) :
    Cord (fun a => pack (G a)) (fun a => pack (H a)) (pack R) p := by
  have hz : Smooth z (shade p) := Eventually.of_forall fun _ => CoreAPI.smooth_z.contDiffAt
  exact (std h.lit (of_ana contDiffAt_id)).pair
    (h.pair ((pi fun i => (h.pd i).mul_left hz).pair
      (pi fun i => pi fun j => ((h.pd j).pd i).mul_left (hz.pow 2))))

protected lemma Q (h : Cord G H R p) (hs : Sheet R (shade p)) :
    Cord (fun a => Q (G a)) (fun a => Q (H a)) (Q R) p :=
  h.pack.post (CoreAPI.smooth_op (shade p) (jet R (shade p)) hs.m.det)

omit [CoreAPI] in
lemma probe_free (h : Cord G G R p) (hs : Sheet R (shade p))
    (hq : Free (fun a => WC.Q (G a)) p) :
    Free (fun a => probe (G a)) p := by
  have hk := (h.pair hq).post (smooth_project hs.s)
  simp only [map_zero] at hk
  exact hk

end

lemma delta_free (hy : Lit y) (h : Cord G G R (tx 0 y)) (hs : Sheet R (tx 0 (shade y)))
    {u : Hy (Row Pair)} (hu : Cord u (fun a => Moor.data (G a)) (Moor.data R) y)
    (hg : ∀ a : Hy Index, In a → Ev (Sheet (G a) (tx 0 y))) :
    Free (fun a => delta (G a) (u a)) y := by
  have ht : Smooth (tx 0) (shade y) := Eventually.of_forall fun _ => cd_zero.contDiffAt
  have hf := pre h.frame hy ht
  have he := (hf.post (of_ana (cd_gauge contDiffAt_id))).pair hu.slot
  let d (b : Gauge × Slot) := rebuild b.1 b.2.1 b.2.2
  have hr : Cord (fun a => delta (G a) (u a)) (fun a => delta (G a) (Moor.data (G a)))
      (delta R (Moor.data R)) y := by
    refine (he.post (v := d) ?_).sub hf
    refine of_ana (cd_rebuild contDiffAt_fst contDiffAt_snd.fst contDiffAt_snd.snd ?_)
    change Sliced (loom (R (tx 0 (shade y)) |>.col 0) (sliceMetric (R _)))
    rw [loom_eq hs.t.isSymm]
    exact hs.s
  have hz {F : Tensor} {x} (hs : Sheet F (tx 0 x)) :
      delta F (Moor.data F) =ᶠ[𝓝 x] fun _ => 0 := by
    refine (cd_zero.continuous.continuousAt.eventually hs.eventually).mono fun z hz => ?_
    simp [delta, reset_self hz .rfl]
  exact (hr.ref (hz hs)).guide fun q hq => (hg (q, 0) hq.at0).mono fun h => hz h

lemma primitive_cord (h : Cord G G R p) {u : Hy (Row Pair)}
    (hd : Free (fun a => delta (G a) (u a)) (sp p)) :
    Cord (fun a => primitive (G a) (u a)) G R p := by
  let d (b : V 4 × G1) := b.2.1 + b.1 0 • b.2.2 0
  have hc (b : V 4 × G1) : ContDiffAt ℝ ω d b := by
    have h : ContDiffAt ℝ ω (fun y => y) b := contDiffAt_id
    exact h.snd.fst.add ((contDiffAt_pi.mp h.fst 0).smul (contDiffAt_pi.mp h.snd.snd 0))
  have he := ((std h.lit (of_ana contDiffAt_id)).pair
    (hd.pre (v := sp) h.lit (of_ana contDiffAt_id.sp))).post (of_ana (hc _))
  simp only [d, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, smul_zero, add_zero] at he
  exact h.add_free he

end Cord
end

end

/-! ## Fields through a slab -/

abbrev disk : Set (V 3) := {x | rad x ≤ π / 2}
abbrev Base (x : Hy (V 3)) := Ev (x ∈ disk)

lemma Base.lit {x : Hy (V 3)} (hx : Base x) : Lit x := by
  obtain ⟨y, _, hy⟩ := near_of_isCompact (isCompact_rad_le (π / 2)) hx
  unfold Lit
  rwa [shade_eq hy]

lemma Base.shade_mem {x : Hy (V 3)} (hx : Base x) : shade x ∈ disk :=
  (isCompact_rad_le _).isClosed.mem_of_tendsto hx.lit hx

lemma tx_ball {x : V 3} (hx : x ∈ disk) : χ (tx 0 x) ≤ π / 2 := by
  change rad (sp (tx 0 x)) ≤ _
  rw [sp_tx]
  exact hx

section
variable [Request] [Design]

abbrev yard [Moment] := zone (26 * r0)

lemma slice_in [Moment] {x : V 3} (hx : x ∈ disk) : tx 0 x ∈ yard :=
  ⟨by simpa using mul_pos (by norm_num : (0:ℝ)<26) r0_pos, tx_ball hx⟩

variable [Scene]

abbrev Here (p : Hy (V 4)) := Ev (p ∈ yard)

variable {x : Hy (V 3)} {p : Hy (V 4)}

lemma Here.base (hp : Here p) : Base (sp p) := hp.mono fun h => h.2
lemma Base.tx0 (hx : Base x) : Here (tx 0 x) := hx.mono slice_in
lemma Here.canvas [Sparse] (hp : Here p) : OnCanvas p :=
  on_zone (hp.mono fun h => z27 (z26 h))
lemma Here.lit [Sparse] (hp : Here p) : Lit p := hp.canvas.point

variable [Dial]

/-- Estimates and sheets throughout a slab w.r.t. a model. -/
structure Yard (G : Hy ArrayFamily) (R : Tensor) : Prop where
  model {z} (hz : χ z ≤ π / 2) : Sheet R z
  clean {a : Hy Index} {p : Hy (V 4)} (ha : In a) (hp : Here p) : Ev (Sheet (G a) p)
  cord {p : Hy (V 4)} (hp : Here p) : Cord G G R p

variable {G H : Hy ArrayFamily} {R : Tensor} {u : Hy (Row Pair)}

lemma Yard.all (h : Yard G R) : Ev (∀ a ∈ rangeSet, ∀ p ∈ yard, Sheet (G a) p) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun ha => ev_forall.mpr fun _ => ev_imp.mpr (h.clean ha)

lemma Yard.at_shade [Sparse] (h : Yard G R) (hp : Here p) : Sheet R (shade p) :=
  h.model hp.canvas.wall_le

lemma Yard.slice (h : Yard G R) (hx : Base x) : Sheet R (tx 0 (shade x)) :=
  h.model (tx_ball hx.shade_mem)

lemma Yard.raw (h : Yard G R) (hx : Base x) :
    Cord (fun a => data (G a)) (fun a => data (G a)) (data R) x :=
  Cord.data hx.lit (h.cord hx.tx0) (h.slice hx)

lemma Yard.wired [Change.API] (h : Yard G R) (hx : Base x) :
    Cord (fun a => wire (G a)) (fun a => wire (G a)) (wire R) x :=
  Cord.wire hx.lit (h.cord hx.tx0) (h.slice hx)

lemma Yard.rolled [Change.API] (h : Yard G R) (hx : Base x) :
    Cord (fun a => roll (G a)) (fun a => roll (G a)) (roll R) x :=
  Cord.roll hx.lit (h.cord hx.tx0) (h.slice hx)

structure ChangeTo (G : Hy ArrayFamily) (R : Tensor) (u : Hy (Row Pair)) : Prop
    extends Yard G R where
  intent {x : Hy (V 3)} (hx : Base x) :
    Cord u (fun a => data (G a)) (data R) x
  symm {a : Hy Index} {x : Hy (V 3)} (ha : In a) (hx : Base x) :
    Ev (∀ᶠ y in 𝓝 x, (u a y).1.IsSymm ∧ (u a y).2.IsSymm)

lemma ChangeTo.move (h : ChangeTo G R u) (hp : Here p) :
    Cord (fun a => primitive (G a) (u a)) G R p :=
  (h.cord hp).primitive_cord (Cord.delta_free hp.base.lit (h.cord hp.base.tx0)
    (h.slice hp.base) (h.intent hp.base) (fun _ ha => h.clean ha hp.base.tx0))

lemma ChangeTo.yard [Sparse] (h : ChangeTo G R u) :
    Yard (fun a => primitive (G a) (u a)) R := by
  refine ⟨h.model, fun {a p} ha hp => ?_, fun hp => (h.move hp).self⟩
  have hc := h.move hp
  filter_upwards [hc.reg ha, h.clean ha hp, h.clean ha hp.base.tx0, h.symm ha hp.base,
    (hc.near ha).ev (h.at_shade hp).s.eventually_symm, hp] with i hr h1 h2 hs ho hp
  have he : IsTensor (primitive (G a) (u a)) p := by
    refine ⟨hr.1, ?_⟩
    filter_upwards [h1.t.symm, continuous_sp.continuousAt.eventually
      ((cd_zero.continuous.continuousAt.eventually h2.eventually).and
        (eventually_eventually_nhds.mpr hs))] with q h1 ⟨h2, hs⟩ using
      primitive_symm h1 h2.t hs
  exact sheet_basic (he.basic hp.2 (ho he.isSymm))

lemma ChangeTo.realize [Sparse] (h : ChangeTo G R u) {a : Hy Index}
    (ha : In a) (hx : Base x) :
    Ev (data (primitive (G a) (u a)) =ᶠ[𝓝 x] u a) := by
  filter_upwards [h.clean ha hx.tx0, h.yard.clean ha hx.tx0] with i h1 h2
  filter_upwards [cd_zero.continuous.continuousAt.eventually
    (h1.eventually.and h2.eventually)] with y ⟨h1, h2⟩ using data_primitive h1.sm h2.sm h2.s

lemma yard_start [Sparse] [Columns] [EmptyAPI] (h : Adjustable G) :
    Yard G emptyMetric := by
  refine ⟨fun hp => sheet_empty hp, fun {a p} ha hp => ?_, fun hp => ?_⟩
  · filter_upwards [h.regular, ha, hp] with i h ha hp using sheet_basic (h a ha p hp).1
  · refine Cord.of_close hp.lit (sheet_empty hp.canvas.wall_le).sm (fun _ ha => ?_)
      (fun q hq b c hb hc => h.lip (hq.and (hb.and (hc.and hp))))
      (fun _ ha => h.close (ha.and hp))
    filter_upwards [h.regular, h.varies, ha, hp] with i h1 h2 ha hp using
      ⟨(sheet_basic (h1 _ ha _ hp).1).sm, h2 _ ha _ hp⟩

end

/-! ## Support and the pipeline invariant -/

section
variable {p : V 4} {f g : Tensor}

/-- The change vanishes outside the wall, locally there. -/
def Back (f g : Tensor) (p : V 4) : Prop :=
  χ p = π/2 → ∀ᶠ q in 𝓝 p, π/2 < χ q → f q = g q

lemma freq_wall_out (hp : χ p = π/2) : ∃ᶠ q in 𝓝 p, π/2 < χ q := by
  intro hn
  have h : Tendsto (fun a : ℝ => a • p) (𝓝[>] 1) (𝓝 p) :=
    tendsto_nhdsWithin_of_tendsto_nhds (by
      simpa using (tendsto_id (x := 𝓝 (1:ℝ))).smul (tendsto_const_nhds (x := p)))
  obtain ⟨a, ha, hb⟩ := ((eventually_mem_nhdsWithin.and (h.eventually hn))).exists
  apply hb
  change 1 < a at ha
  change π/2 < rad (sp (a • p))
  rw [sp_smul, rad_smul, abs_of_pos (one_pos.trans ha), show rad (sp p) = _ from hp]
  exact lt_mul_of_one_lt_left Real.pi_div_two_pos ha

lemma Back.local_eq (h : Back f g p) (hp : χ p = π/2) :
    ∃ᶠ q in 𝓝 p, f =ᶠ[𝓝 q] g :=
  ((freq_wall_out hp).and_eventually (eventually_eventually_nhds.mpr (h hp))).mono
    fun _ hy => (hy.2.and (continuous_radius.continuousAt.eventually (lt_mem_nhds hy.1))).mono
      fun _ hz => hz.1 hz.2

private lemma freq_order (hf : Smooth f p) (hg : Smooth g p)
    (he : ∃ᶠ q in 𝓝 p, f =ᶠ[𝓝 q] g) (k : ℕ) :
    JOrder k (f - g) p :=
  JOrder.of_frequently (hf.sub hg).cd
    (he.mono fun _ hy => JOrder.zero.congr (hy.mono fun _ hz => sub_eq_zero.mpr hz))

lemma Back.order (hf : Sheet f p) (hg : Sheet g p) (h : Back f g p)
    (hp : χ p = π/2) (k : ℕ) :
    JOrder k (f - g) p :=
  freq_order hf.sm hg.sm (h.local_eq hp) k

lemma Back.compatible [CoreAPI] (hf : Sheet f p) (hg : Sheet g p) (h : Back f g p)
    (hc : Compatible g p) : Compatible f p := by
  intro hp k
  have hd := freq_order (CoreAPI.tensor_Q hf.m).smooth (CoreAPI.tensor_Q hg.m).smooth
    ((h.local_eq hp).mono fun _ hy => hy.eventuallyEq_nhds.mono fun _ he => Q_congr he) (k+1)
  have h1 := hd.add (JOrder.of_jnorm (CoreAPI.tensor_Q hg.m).cd (hc hp k))
  rw [sub_add_cancel] at h1
  exact h1.jnorm_eq (Nat.lt_succ_self k)

end

section
variable [Request] [Design]

/-- Uniform inner saving for all columns here. Elsewhere, pin with
column zero gets exact saving. -/
def Guard [Moment] [Dial] (a : Index) (p : V 4) : Prop :=
  χ p < rim + 0.008 * r1 ∨
  (a.1.1 = 1 ∧ χ p < 8000 * r0) ∨
  (Pin a.1 ∧ a.2 = 0)

variable [Scene] [Dial]

/-- Successful movement step. -/
structure Move (G H : Hy ArrayFamily) : Prop extends Yard H emptyMetric where
  cost {p : Hy (V 4)} (hp : Here p) : Cord H G emptyMetric p
  save : Ev (∀ a ∈ rangeSet, ∀ p ∈ yard, Guard a p → H a p = G a p)
  outside : Ev (∀ a ∈ rangeSet, ∀ p ∈ yard, Back (H a) (G a) p)

variable {G H K : Hy ArrayFamily}

lemma Move.trans (h : Move G H) (k : Move H K) : Move G K := by
  refine ⟨k.toYard, fun hp => (k.cost hp).trans (h.cost hp), ?_, ?_⟩
  · filter_upwards [h.save, k.save] with i g g' using fun a ha p hp hs =>
      (g' a ha p hp hs).trans (g a ha p hp hs)
  · filter_upwards [h.outside, k.outside] with i g g' a ha p hp hw
    filter_upwards [g a ha p hp hw, g' a ha p hp hw] with q g g' hq using (g' hq).trans (g hq)

variable [Columns]

lemma Move.start [Sparse] [EmptyAPI] (h : Adjustable G) : Move G G :=
  ⟨yard_start h, (yard_start h).cord,
    .of_forall (fun _ _ _ _ _ => rfl),
    .of_forall (fun _ _ _ _ _ => Eventually.of_forall fun _ _ => rfl)⟩

lemma Move.regular [CoreAPI] (m : Move G H) (h : Adjustable G) :
    Ev (∀ a ∈ rangeSet, ∀ p ∈ yard,
      Basic 1 ∞ (H a) p ∧ Hem (H a) p ∧ Compatible (H a) p) := by
  filter_upwards [h.regular, m.all, m.outside] with i h1 h2 he a ha p hp
  obtain ⟨hg, hem, hc⟩ := h1 a ha p hp
  have hb := he a ha p hp
  have hs := h2 a ha p hp
  exact ⟨hs.t.basic hp.2 hs.s,
    hem.trans (fun hw => hb.order hs (sheet_basic hg) hw _),
    hb.compatible hs (sheet_basic hg) hc⟩

lemma Move.lead (m : Move G H) (h : Adjustable G) :
    Ev (∀ q ∈ controlSet, ∀ b ∈ coeffs, ∀ c ∈ coeffs, ∀ p ∈ yard,
      Lead (H (q, b) - H (q, c)) (b-c) p) := by
  filter_upwards [h.lead, h.regular, m.all, m.outside] with i hl h1 h2 he q hq b hb c hc p hp hw
  have hd (a : Index) (ha : a ∈ rangeSet) :=
    (he a ha p hp).order (h2 a ha p hp) (sheet_basic (h1 a ha p hp).1) hw 4
  refine ((hl q hq b hb c hc p hp hw).add
    ((hd (q, b) ⟨hq, hb⟩).sub (hd (q, c) ⟨hq, hc⟩))).congr (.of_eq ?_)
  abel

lemma Move.probe [CoreAPI] [Sparse] (m : Move G H) (h : Adjustable G)
    {p : Hy (V 4)} (hp : Ev (p ∈ outer)) :
    Free (fun a => Moor.probe (H a)) p := by
  have here : Here p := hp.mono z_outer
  have hs := m.at_shade here
  exact (m.cord here).probe_free hs (((m.cost here).Q hs).of_cheap_right
    (fun _ hq => h.error (hq.and hp)))

lemma Move.slice_probe [CoreAPI] [Sparse] (m : Move G H) (h : Adjustable G)
    {x : Hy (V 3)} (hp : Ev (tx 0 x ∈ outer)) :
    Free (fun a x => Moor.probe (H a) (tx 0 x)) x := by
  have hx : Base x := hp.mono fun hp => by simpa [χ] using hp.2.1
  exact Cord.pre (v := tx 0) (m.probe h hp) hx.lit (Eventually.of_forall fun _ => cd_zero.contDiffAt)

end

/-! ## Radial movement from both ends -/

lemma order_probe [CoreAPI] {p : V 4} {g : Tensor} (hs : Sheet g p)
    (hc : Compatible g p) (hw : χ p = π/2) (k : ℕ) : JOrder (k+1) (probe g) p := by
  have h : JOrder (k+1) ((fun p => (g p, Q g p)) - (fun p => (g p, 0))) p := by
    refine (JOrder.zero.prodMk
      (JOrder.of_jnorm (CoreAPI.tensor_Q hs.m).cd (hc hw k))).congr ?_
    exact Eventually.of_forall fun _ => Prod.ext (sub_self _) (sub_zero _)
  have ht := h.map_sub_pos (by simp) (hs.sm.cd.prodMk contDiffAt_const)
    (smooth_project hs.s).cd
  simpa only [map_zero, sub_zero] using! ht

lemma probe_eq {f g : Tensor} {p} (he : f =ᶠ[𝓝 p] g) : probe f p = probe g p := by
  rw [probe, probe, Q_congr he, he.eq_of_nhds]

local macro "region " "[" hs:term,* "]" : tactic =>
  `(tactic| rlinear (expand := [Margins, yard, zone, outer, Save, Guard, Keep, rim]) [$hs,*])

lemma time_tx0 (x : V 3) : tx 0 x 0 = 0 := by simp
lemma chi_tx0 (x : V 3) : χ (tx 0 x) = rad x := by simp [χ]

variable [Request] [Design]

def drive [Moment] (s : Side) (g : Tensor) : Source :=
  fun x => if rad x < rim then 0 else request s g x

section

variable [Moment] [Dial]

lemma Guard.eventually {a : Index} {p} (h : Guard a p) : ∀ᶠ q in 𝓝 p, Guard a q := by
  rcases h with h|⟨ha, h⟩|h
  · exact (continuous_radius.continuousAt.eventually (gt_mem_nhds h)).mono fun _ h => .inl h
  · exact (continuous_radius.continuousAt.eventually (gt_mem_nhds h)).mono
      fun _ h => .inr (.inl ⟨ha, h⟩)
  · exact .of_forall fun _ => .inr (.inr h)

/-- On the protected region, projected residual of each trial
vanishes inside the desired exterior (including seam margin). -/
def Ready (g : Tensor) (a : Index) : Prop :=
  ∀ p ∈ outer, Guard a p → probe g p = 0

variable {g : Tensor} {a : Index}

lemma Ready.drive_req (h : Ready g a) (hm : Margins) (s : Side) {x : V 3}
    (hx : tx 0 x ∈ outer) : drive s g x = request s g x := by
  unfold drive
  split
  · rename_i h1
    rw [request, h _ hx (by region [h1, hm, chi_tx0 x]), smul_zero, neg_zero]
  · rfl

lemma Ready.drive_zero (h : Ready g a) (hm : Margins) (s : Side) {x : V 3}
    (hx : x ∈ s.D) (hs : Guard a (tx 0 x)) : drive s g x = 0 := by
  unfold drive
  split
  · rfl
  · rename_i h1
    have ho : tx 0 x ∈ outer := by
      region [hm, h1, D_ball hx, time_tx0 x, chi_tx0 x]
    rw [request, h _ ho hs, smul_zero, neg_zero]

end

omit [Request] [Design] in
lemma sol_out {s : Side} {Φ : Lower Roll} {g : V 3 → Roll} {f v}
    (hv : Solution s Φ g f v) {x} (hx : x ∉ s.D) : v x = 0 :=
  by_contra fun h => hx (hv.support h)

lemma sol_save [Moment] [Dial] {g : Tensor} {a : Index}
    (h : Ready g a) (hm : Margins) {s : Side} {Φ : Lower Roll} {v}
    (hv : Solution s Φ (roll g) (drive s g) v) {x} (hs : Guard a (tx 0 x)) : v x = 0 := by
  by_cases hp : Pin a.1 ∧ a.2 = 0
  · exact hv.early (r := s.w x + 1) (fun _ hy => h.drive_zero hm s hy.1 (.inr (.inr hp)))
      (lt_add_one (s.w x))
  cases s
  · obtain h1|⟨h0, h1⟩|h1 := hs
    · exact hv.early (r := rim + 0.008*r1)
        (fun y hy => h.drive_zero hm _ hy.1 (.inl ((chi_tx0 y).trans_lt hy.2)))
        ((chi_tx0 x).symm.trans_lt h1)
    · exact hv.early (r := 8000*r0)
        (fun y hy => h.drive_zero hm _ hy.1 (.inr (.inl ⟨h0, (chi_tx0 y).trans_lt hy.2⟩)))
        ((chi_tx0 x).symm.trans_lt h1)
    · contradiction
  · apply sol_out hv
    intro hx
    region [hm, hs, hp, chi_tx0 x, hx.1]

lemma flat_drive [Moment] [CoreAPI] (hm : Margins) (s : Side) (g : Tensor)
    (hg : ∀ p ∈ yard, Sheet g p ∧ Compatible g p) : Flat s (drive s g) := by
  intro x hx hw k
  suffices ht : JOrder (k+1) (drive s g) x from ht.jnorm_eq (Nat.lt_succ_self k)
  cases s
  · have hl : rad x < rim := (show rad x = 0 from hw).trans_lt (by region [hm])
    exact JOrder.zero.congr ((continuous_rad.continuousAt.eventually (gt_mem_nhds hl)).mono
      fun _ hy => ite_eq_left hy)
  · have hw' : χ (tx 0 x) = π/2 := by
      have hu := (ratio_mul hx).symm.trans hw
      have ht := (chi_tx0 x).trans_le (D_ball hx)
      exact (z_zero_iff (by region [hm, ht])).mp (by simpa [ratioX, ratio] using hu)
    obtain ⟨hs, hc⟩ := hg _ (slice_in (D_ball hx))
    have h := order_probe hs hc hw' k
    have hl : rim < rad x := by region [hx.1, hm]
    refine (h.comp cd_zero.contDiffAt).neg.congr
      ((continuous_rad.continuousAt.eventually (lt_mem_nhds hl)).mono fun y hy => ?_)
    rw [drive, ite_eq_right (not_lt.mpr hy.le), request]
    simp [ratioX, ratio]

/-- Side solver used with masked residual source. -/
def impulse [Moment] {s : Side} (e : Engine s) (g : Tensor) : Pair :=
  e.solve (roll g) (drive s g)

variable [Scene] [Dial]

lemma ready [Columns] [Sparse] {G : Hy ArrayFamily} (h : Adjustable G) :
    Ev (∀ a ∈ rangeSet, Ready (G a) a) := by
  filter_upwards [margins, h.bottom, h.inner] with i hm hb he a ha p hp hs
  have hz := hb _ ha.1 p hp (by region [hs, hm])
  have hq : Q (G a) p = 0 := by
    by_cases h0 : a.2 = 0
    · rwa [← h0] at hz
    have ht : χ p < 1 := by region [hs, h0, hm]
    refine (Q_congr (h := G (a.1, 0)) ?_).trans hz
    filter_upwards [eventually_zone (z_outer hp),
      continuous_radius.continuousAt.eventually (gt_mem_nhds ht)] with q hq hr
    exact he _ ha q (hq (by region [hr, hm])) hr
  rw [probe, hq, map_zero]

lemma drive_free [CoreAPI] [Columns] [Sparse] [EmptyAPI] {G : Hy ArrayFamily}
    (h : Adjustable G) {s : Side} {x : Hy (V 3)} (hx : Ev (x ∈ s.D)) :
    Free (fun a => drive s (G a)) x := by
  have hb : Base x := hx.mono D_ball
  by_cases hl : Ev (rad x < rim)
  · refine (Cord.zero hb.lit).congr ?_
    filter_upwards [hl] with i hl
    exact (continuous_rad.continuousAt.eventually (gt_mem_nhds hl)).mono
      fun y hy _ _ => (show drive s _ y = 0 from ite_eq_left hy).symm
  have hr : Ev (rim - 0.004*r1 < rad x) := by
    filter_upwards [ev_not.mpr hl, margins] with i hl hm
    region [hm, hl]
  have ho : Ev (tx 0 x ∈ outer) := by
    filter_upwards [hr, hx] with i hr hx
    region [hr, D_ball hx, chi_tx0 x, time_tx0 x]
  have hs := s.compact.isClosed.mem_of_tendsto hb.lit hx
  refine (Cord.mul_free ((Move.start h).slice_probe h ho) (sm_factor hs).neg).congr ?_
  filter_upwards [margins, hr, ready h] with i hm hr he
  filter_upwards [continuous_rad.continuousAt.eventually (lt_mem_nhds hr)] with y hy a ha
  rw [show drive s (G a) y = request s (G a) y from ?_, request]
  · exact neg_smul _ _
  · by_cases h1 : rad y < rim
    · exact (he a ha).drive_req hm s (by region [hm, hy, h1, chi_tx0 y, time_tx0 y])
    exact ite_eq_right h1

structure DriveOK (s : Side) (G : Hy ArrayFamily) : Prop where
  feeds {x : Hy (V 3)} (hx : Ev (x ∈ s.D)) :
    Cord (fun a => roll (G a)) (fun a => roll (G a)) (roll emptyMetric) x
  source {x : Hy (V 3)} (hx : Ev (x ∈ s.D)) : Free (fun a => drive s (G a)) x
  flat {a : Hy Index} (ha : In a) : Ev (Flat s (drive s (G a)))

lemma driveOK [CoreAPI] [Change.API] [Columns] [Sparse] [EmptyAPI] {G : Hy ArrayFamily}
    (h : Adjustable G) (s : Side) : DriveOK s G := by
  refine ⟨fun hx => (yard_start h).rolled (hx.mono D_ball), drive_free h, fun {a} ha => ?_⟩
  filter_upwards [margins, h.regular, ha] with i hm hg ha using
    flat_drive hm s (G a) fun p hp => ⟨sheet_basic (hg _ ha p hp).1, (hg _ ha p hp).2.2⟩

namespace DriveOK

variable {s : Side} {G : Hy ArrayFamily}

lemma ctr (h : DriveOK s G) {a : Hy Index} (ha : In a) :
    Controlled s (roll (G a)) (drive s (G a)) := by
  have hr : Ev (∀ x ∈ s.D, Smooth (roll (G a)) x ∧ Smooth (drive s (G a)) x) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hx =>
      (((h.feeds hx).reg ha).left).and (((h.source hx).reg ha).left)
  refine ⟨?_, fun _ hx => (h.feeds hx).bound ha, fun _ hx => (h.source hx).bound ha⟩
  filter_upwards [hr, h.flat ha] with i hr hf using
    ⟨fun x hx => (hr x hx).1.cd, fun x hx => (hr x hx).2.cd, hf⟩

lemma solutions (h : DriveOK s G) (e : Engine s) :
    Ev (∀ a ∈ rangeSet, Solution s e.kickCut (roll (G a)) (drive s (G a)) (impulse e (G a))) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun ha => (h.ctr ha).good.mono e.law.spec

lemma free [Sparse] (h : DriveOK s G) (e : Engine s) {x : Hy (V 3)} (hx : Base x) :
    Free (fun a => impulse e (G a)) x := by
  refine Cord.free hx.lit ?_ ?_ ?_
  · intro a ha
    have hg : Ev (∀ b ∈ rangeSet, Good s (roll (G b)) (drive s (G b))) :=
      ev_forall.mpr fun _ => ev_imp.mpr fun hb => (h.ctr hb).good
    have ht : Ev (∀ y ∈ s.D,
        TendsCAt ∞ (𝓝[rangeSet] a) (fun b => roll (G b)) (roll (G a)) y ∧
        TendsCAt ∞ (𝓝[rangeSet] a) (fun b => drive s (G b)) (drive s (G a)) y) :=
      ev_forall.mpr fun _ => ev_imp.mpr fun hy =>
        ((h.feeds hy).reg ha).right.and ((h.source hy).reg ha).right
    filter_upwards [hg, ha, ht] with i hg ha ht
    exact ⟨Eventually.of_forall (fun _ => (e.law.spec (hg a ha)).cd.contDiffAt),
      e.law.tends (hg a ha)
        (mem_of_superset self_mem_nhdsWithin (fun b hb => hg b hb))
        (fun y hy => (ht y hy).1) (fun y hy => (ht y hy).2) x⟩
  · intro q hq b c hb hc
    exact e.law.lip (h.ctr (hq.pair hb)) (h.ctr (hq.pair hc))
      (fun _ hy => (h.feeds hy).lip hq hb hc)
      (fun _ hy => (h.source hy).lip hq hb hc) x
  · intro q hq
    exact e.law.bound (h.ctr hq.at0) (fun _ hy => Cord.cheap (h.source hy) hq) x

lemma full [Sparse] (h : DriveOK s G) (e : Engine s)
    {a : Hy Index} {x : Hy (V 3)} (ha : In a) (hx : Ev (x ∈ s.D)) :
    Ev (e.kickCut (plug s (G a) (s.first (impulse e (G a)) x) x) =
        kick s (plug s (G a) (s.first (impulse e (G a)) x) x)) := by
  have hb : Base x := hx.mono D_ball
  have hw := hb.lit.map_nhds (cont_w s).continuousAt
  have hv := (hw.prodMk ((Cord.slot (h.free e hb)).near ha)).map_nhds
    cd_weight.continuous.continuousAt
  have he : weight (s.w (shade x)) (Change.jet (fun _ => 0) (shade x)) = 0 := by
    simp [weight, Change.jet, scaleHK]
    right
    funext i
    change pd i (fun _ => (0:M₃)) (shade x) = 0
    simp [pd]
  change Near (𝓝 (weight (s.w (shade x)) (Change.jet (fun _ => 0) (shade x))))
    (s.first (impulse e (G a)) x) at hv
  rw [he] at hv
  have hm : Near (𝓝 (plug s emptyMetric 0 (shade x)))
      (plug s (G a) (s.first (impulse e (G a)) x) x) :=
    (hw.prodMk ((h.feeds hx).near ha)).prodMk hv
  exact hm.ev (e.full _ (s.compact.isClosed.mem_of_tendsto hb.lit hx))

end DriveOK

omit [Scene] [Dial] in
def advance [Moment] (e : ∀ s, Engine s) (g : Tensor) : Pair :=
  wire g + impulse (e .center) g + impulse (e .wall) g

def radialTarget (e : ∀ s, Engine s) (G : Hy ArrayFamily) : Hy (Row Pair) :=
  fun a => decode (advance e (G a))

def radialOut (e : ∀ s, Engine s) (G : Hy ArrayFamily) : Hy ArrayFamily :=
  fun a => primitive (G a) (radialTarget e G a)

structure March (G : Hy ArrayFamily) : Prop extends Yard G emptyMetric where
  ok (s : Side) : DriveOK s G
  ready : Ev (∀ a ∈ rangeSet, Ready (G a) a)

namespace March

variable [Sparse] [Change.API] {G : Hy ArrayFamily} (h : March G)
include h

lemma wire_step (e : ∀ s, Engine s) {x : Hy (V 3)} (hx : Base x) :
    Cord (fun a => advance e (G a)) (fun a => wire (G a)) (wire emptyMetric) x :=
  ((h.wired hx).add_free ((h.ok _).free (e .center) hx)).add_free
    ((h.ok _).free (e .wall) hx)

variable [SecondAPI]

lemma correct (e : ∀ s, Engine s) : ChangeTo G emptyMetric (radialTarget e G) := by
  refine ⟨h.toYard, fun hx => ?_, fun ha hx => ?_⟩
  · have hs := h.slice hx
    exact (((h.wire_step e hx).post (smooth_dec hs.det_wire)).ref hs.decode_germ).guide
      (fun _ hq => (h.clean hq.at0 hx.tx0).mono fun hg => hg.decode_germ)
  · filter_upwards [(h.ok _).solutions (e .center), (h.ok _).solutions (e .wall),
      ha, h.clean ha hx.tx0] with i hc hw ha hg
    filter_upwards [cd_zero.continuous.continuousAt.eventually hg.eventually] with y hy
    obtain ⟨h1, h2⟩ := hy.symm_wire
    obtain ⟨c1, c2⟩ := (hc _ ha).symm y
    obtain ⟨w1, w2⟩ := (hw _ ha).symm y
    exact symm_dec ((h1.add c1).add w1) ((h2.add c2).add w2)

lemma wire_realize (e : ∀ s, Engine s) {a : Hy Index} (ha : In a) {x : Hy (V 3)} (hx : Base x) :
    Ev (wire (radialOut e G a) =ᶠ[𝓝 x] advance e (G a)) := by
  have hc := h.wire_step e hx
  filter_upwards [(h.correct e).realize ha hx, (hc.reg ha).left,
    (hc.near ha).ev (det_open (h.slice hx).det_wire)] with i he hc hd
  filter_upwards [he, hc.cd.continuousAt.eventually (det_open hd)] with y he hd
  exact (congrArg enc he).trans (Change.enc_dec hd)

end March

omit [Scene] [Dial] in
private lemma coast [Moment] (e : ∀ s, Engine s) {g : Tensor} {p}
    (hs : Sheet g (tx 0 (sp p)))
    (hz : ∀ᶠ x in 𝓝 (sp p), impulse (e .center) g x = 0 ∧ impulse (e .wall) g x = 0) :
    primitive g (decode (advance e g)) p = g p := by
  refine primitive_self hs ?_
  filter_upwards [hz, hs.decode_germ] with x hz he
  simpa only [decode, advance, Pi.add_apply, hz.1, hz.2, add_zero] using he

omit [Scene] in
lemma Guard.spatial [Moment] {a : Index} {p} (hs : Guard a p) : Guard a (tx 0 (sp p)) := by
  unfold Guard
  rw [chi_tx0]; exact hs

namespace March

variable [Sparse] [Change.API] [SecondAPI] {G : Hy ArrayFamily} (h : March G)
include h

lemma move (e : ∀ s, Engine s) : Move G (radialOut e G) := by
  refine ⟨(h.correct e).yard, fun hp => (h.correct e).move hp, ?_, ?_⟩
  · filter_upwards [margins, h.all, h.ready, (h.ok _).solutions (e .center),
      (h.ok _).solutions (e .wall)] with i hm hg hr hc hw a ha p hp hs
    refine coast e (hg _ ha _ (slice_in hp.2)) ?_
    filter_upwards [cd_zero.continuous.continuousAt.eventually hs.spatial.eventually]
      with x hx
    exact ⟨sol_save (hr _ ha) hm (hc _ ha) hx, sol_save (hr _ ha) hm (hw _ ha) hx⟩
  · filter_upwards [h.all, (h.ok _).solutions (e .center), (h.ok _).solutions (e .wall)]
      with i hg hc hw a ha p hp _
    have hs := hg _ ha _ (slice_in (show sp p ∈ disk from hp.2))
    filter_upwards [continuous_sp.continuousAt.eventually
      (cd_zero.continuous.continuousAt.eventually hs.eventually)] with q hs hq
    refine coast e hs ?_
    change π/2 < rad (sp q) at hq
    filter_upwards [continuous_rad.continuousAt.eventually (lt_mem_nhds hq)] with x hx
    exact ⟨sol_out (hc _ ha) (fun h => hx.not_ge (D_ball h)),
      sol_out (hw _ ha) (fun h => hx.not_ge (D_ball h))⟩

lemma solved (e : ∀ s, Engine s) (s : Side) {a : Hy Index} (ha : In a)
    {x : Hy (V 3)} (hx : Ev (x ∈ s.goal)) (hp : Ev (tx 0 x ∈ outer)) :
    Ev (probe (radialOut e G a) (tx 0 x) = 0) := by
  have hd := hx.mono goal_D
  have hb : Base x := hd.mono D_ball
  filter_upwards [ha, hx, hp, (h.ok s).solutions (e s),
    h.clean ha hb.tx0, (h.move e).clean ha hb.tx0, h.wire_realize e ha hb,
    h.ready, (h.ok s).full (e s) ha hd,
    (h.ok _).solutions (e .center), (h.ok _).solutions (e .wall), margins]
    with i ha hx hp hu hg hg' he hr hk hc hw hm
  refine fire hx hg hg' (hu _ ha) (primitive_gauge hg.sm hg'.sm)
    (he.trans ?_) ((hr _ ha).drive_req hm s hp) hk
  cases s
  · filter_upwards [continuous_rad.continuousAt.eventually (gt_mem_nhds hx.2)] with y hy
    rw [advance, Pi.add_apply, sol_out (hw _ ha) (fun h => by linarith [h.1]), add_zero]
  · filter_upwards [continuous_rad.continuousAt.eventually (lt_mem_nhds hx.1)] with y hy
    rw [advance, Pi.add_apply, Pi.add_apply,
      sol_out (hc _ ha) (fun h => by linarith [show rad y ≤ 0.7 from h]), add_zero]
    rfl

end March

/-- Remaining residual localized in fixed shell. -/
def Isolated (H : Hy ArrayFamily) : Prop :=
  Ev (∀ a ∈ rangeSet, ∀ p ∈ outer, χ p < 0.6 ∨ 0.9 < χ p → probe (H a) p = 0)

theorem radial_move [Sparse] [Columns] [SecondAPI] [Change.API]
    [CoreAPI] [EmptyAPI] [Radial.API] {G : Hy ArrayFamily} (h : Adjustable G) :
    ∃ H, Move G H ∧ Isolated H := by
  let e := fun s => (engine s).some
  have k : March G := ⟨yard_start h, driveOK h, ready h⟩
  have hu (s : Side) : Ev (∀ a ∈ rangeSet, ∀ x ∈ s.goal, tx 0 x ∈ outer →
      probe (radialOut e G a) (tx 0 x) = 0) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun ha => ev_forall.mpr fun _ =>
      ev_imp.mpr fun hx => ev_imp.mpr (k.solved e s ha hx)
  refine ⟨radialOut e G, k.move e, ?_⟩
  filter_upwards [margins, hu .center, hu .wall, (k.move e).regular h]
    with i hm hc hw hg a ha p hp hs
  have he : tx 0 (sp p) = p := hp.1 ▸ tx_sp p
  rcases hp.2.1.eq_or_lt with hel | hlt
  · obtain ⟨hb, _, hk⟩ := hg _ ha p (z_outer hp)
    exact (order_probe (sheet_basic hb) hk hel 0).val (by simp)
  rw [← he]
  have ht : tx 0 (sp p) ∈ outer := by rwa [he]
  rcases hs with hs | hs
  · have h0 : 0 < χ p := by region [hp, hm]
    exact hc _ ha _ ⟨h0, hs⟩ ht
  exact hw _ ha _ ⟨hs, hlt⟩ ht

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC.Moor
