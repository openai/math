module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoTorBowl
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# The fast inversion

For optical normalization (AdS construction). Marginal terms
concentrated at the foot are the challenge. The first-order jet
there sees a tangential rotation and a hyperbolic pair normal to
the foot; the tangential rotation alone on the value means we need
to extract a counterterm.

Here are the basic operators we use for the contracting iterations.
We work with the faster of the two rotational motions (round sphere
flow), plus model hyperbolic pair. Since it has explicit inverse kernels
on affine-normal terms and we are free to change quadratic terms, the
equation below holds conveniently on the full window, not just at the
first normal jet.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tor.Fast

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Set
open scoped FastAdd

variable [Zoom]

open Bowl

/-- Round-sphere invariant part, normal-constant. -/
def gamma (f : TS K → K) : TS K → K :=
  Axis.round.conv avg (TS.base f)

/-- Value term of the solution. -/
def value (f : TS K → K) : TS K → K :=
  Axis.round.conv primitive (TS.base f)

/-- Normal coefficient of the solution in either hyperbolic mode. -/
def coeff (σ : K) (f : TS K → K) : TS K → K :=
  Axis.round.conv (wave σ) (TS.normal σ f)

/-- Single hyperbolic mode. -/
def part (σ : K) (f : TS K → K) (z : TS K) : K :=
  z.slot σ * coeff σ f z

/-- Generator correction. -/
def B (f : TS K → K) (z : TS K) : K :=
  value f z + part 1 f z + part (-1) f z

/-- Target correction. -/
def C (f : TS K → K) (z : TS K) : K :=
  f z - TS.jet f z + gamma f z

theorem level_gamma (f) : TS.Level (gamma f) :=
  Axis.round.level (TS.level_base _)

theorem level_value (f) : TS.Level (value f) :=
  Axis.round.level (TS.level_base _)

theorem level_coeff (σ f) : TS.Level (coeff σ f) :=
  Axis.round.level (TS.level_normal _ _)

theorem straight_part (σ f) : TS.Straight (part σ f) :=
  (TS.straight_slot σ).mul (level_coeff _ _)

theorem straight_B (f) : TS.Straight (B f) :=
  ((level_value f).straight.add (straight_part _ _)).add (straight_part _ _)

theorem C_foot (f) (z : TS K) : C f z.foot = gamma f z := by
  rw [C,TS.jet_foot,sub_self,zero_add,level_gamma]

/-- Input condition for the fast inversion. -/
structure Fit (D : Desk) (p : ℝ) (f : TS K → K) : Prop extends Fringe D.deep p f where
  seam : Seam D.deep.s f

variable {D : Desk} {p : ℝ} {f : TS K → K} {z : TS K} {σ : K}

theorem fit_ribbon {o} (h : Ribbon D.deep o p f) (k : Motion.shift 0 lap ∈ o) :
    Fit D p f := ⟨h.toFringe,h.law k⟩

private theorem price_sign (s : σ^2 = 1) : Price 0 σ :=
  (sq_eq_one_iff.mp s).elim (fun e => e.symm ▸ Price.one) (fun e => e.symm ▸ Price.one.neg)

namespace Fit

variable (h : Fit D p f)
include h

theorem base : Fringe D.long p (TS.base f) :=
  h.toFringe.comp D.foot

variable [ArcTheory] [ElemTheory]

theorem normal (s : σ^2 = 1) : Fringe D.long (p-D.w) (TS.normal σ f) :=
  D.normalDeriv h.toFringe (price_sign s)

theorem jet : Fringe D.long (p+D.s-D.w) (TS.jet f) :=
  D.jet h.toFringe

section LawInput
variable {m : Motion} {a : K}

omit h [ArcTheory] [ElemTheory] in
theorem base_law (r : m.Law D.deep.s a f) :
    m.Law D.long.s a (TS.base f) := by
  intro z x y
  rw [TS.base,m.foot_act]
  exact r (D.foot.maps x) (m.foot_act z ▸ D.foot.maps y)

theorem normal_relation (r : m.Law D.deep.s a f) (σ) (x : D.Long z)
    (y : D.Long (m.act z)) :
    TS.normal σ f (m.act z) = a * TS.normal (m.e*σ) f z :=
  (h.toFringe.link D.cozy r (D.foot.maps x) (m.foot_act z ▸ D.foot.maps y)).normal σ

theorem jet_law (r : m.Law D.deep.s a f) :
    m.Law D.long.s a (TS.jet f) :=
  fun z x y =>
    (h.toFringe.link D.cozy r (D.foot.maps x) (m.foot_act z ▸ D.foot.maps y)).jet

theorem normal_law (s : m.e = 1) (r : m.Law D.deep.s a f) (σ) :
    m.Law D.long.s a (TS.normal σ f) :=
  fun _ x y => by rw [h.normal_relation r σ x y,s,one_mul]

end LawInput

end Fit

/-! ### Linearity -/

theorem gamma_line (f g : TS K → K) (a : K) (z) :
    gamma (f + a • g) z = gamma f z + a * gamma g z :=
  Bowl.congr_line fun _ _ => rfl

theorem value_line (f g : TS K → K) (a : K) (z) :
    value (f + a • g) z = value f z + a * value g z :=
  Bowl.congr_line fun _ _ => rfl

namespace Fit
open scoped KArith RealArith

variable [ArcTheory] [ElemTheory] (h : Fit D p f)
include h

section
variable {g : TS K → K} (k : Fit D p g) (a : K)
include k

theorem C_line (x : D.Long z) :
    C (f + a • g) z = C f z + a*C g z := by
  rw [C,C,C,TS.jet_line (h.holAt D.cozy (D.foot.maps x))
    (k.holAt D.cozy (D.foot.maps x)), gamma_line,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  karith

theorem part_line (σ) (x : D.Long z) :
    part σ (f + a • g) z = part σ f z + a * part σ g z := by
  have e : coeff σ (f + a • g) z = coeff σ f z + a * coeff σ g z :=
    Axis.round.conv_line (fun _ y => TS.normal_line _
      (h.holAt D.cozy (D.foot.maps y)) (k.holAt D.cozy (D.foot.maps y))) x
  rw [part,part,part,e,mul_add,mul_left_comm _ a]

theorem B_line (x : D.Long z) :
    B (f + a • g) z = B f z + a * B g z := by
  rw [B,B,B,value_line,h.part_line k a 1 x,h.part_line k a (-1) x]
  karith

end

variable [IntegrationTheory]

/-! ### Output transformation laws -/

section
variable {m : Motion} {a : K} (r : m.Law D.deep.s a f)
include r

theorem gamma_law : m.Law D.long.s a (gamma f) :=
  D.avg_law h.base .round (base_law h.seam) (base_law r)

theorem value_law : m.Law D.long.s (a*m.e) (value f) :=
  D.primitive_law h.base .round (base_law h.seam) (base_law r)

theorem coeff_relation (s : σ^2 = 1)
    (x : D.Long z) (y : D.Long (m.act z)) :
    coeff σ f (m.act z) = (a*m.e) * coeff (m.e*σ) f z := by
  rcases m.e_or with g|g
  · rw [g,mul_one,one_mul]
    exact Axis.round.law_plus g (h.normal_law g r σ) x y
  rw [mul_comm a]
  exact Axis.round.relates_minus g (mild_wave s)
    (fun t ht => by rw [g,wave_reverse s ht,neg_one_mul,neg_one_mul])
    (h.normal_law rfl h.seam σ) (fun _ => h.normal_relation r σ)
    x y ((D.track (h.normal s) .round y).lift.mono (subset_univ _))

theorem part_relation (s : σ^2 = 1)
    (x : D.Long z) (y : D.Long (m.act z)) :
    part σ f (m.act z) = (a*m.e) * part (m.e*σ) f z := by
  rw [part,part,m.slot_act,h.coeff_relation r s x y,mul_left_comm]

theorem B_law : m.Law D.long.s (a*m.e) (B f) := by
  intro z x y
  rw [B,B,h.value_law r x y,h.part_relation r (one_pow _) x y,
    h.part_relation r (σ := -1) (by simp) x y,mul_one,mul_neg_one,mul_add,mul_add]
  rcases m.e_or with g|g
  · rw [g]
  · rw [g,neg_neg,add_right_comm]

theorem C_law : m.Law D.deep.s a (C f) := by
  have i : D.deep.s ⊆ D.long.s := (Pad.Map.of_le D.deep_long).maps
  exact (r.sub ((h.jet_law r).mono i)).add ((h.gamma_law r).mono i)

end

variable [GenericTheory]

/-! ### Output regularity -/

theorem gamma_ok : Fringe D.long p (gamma f) :=
  D.conv h.base .round mild_avg

theorem value_ok : Fringe D.long p (value f) :=
  D.conv h.base .round mild_primitive

theorem coeff_ok (s : σ^2 = 1) : Fringe D.long (p-D.w) (coeff σ f) :=
  D.conv (h.normal s) .round (mild_wave s)

theorem part_ok (s : σ^2 = 1) : Fringe D.long (p+D.s-D.w) (part σ f) :=
  ((D.slot (price_sign s)).mul (h.coeff_ok s)).mono (by rarith)

theorem B_ok : Fringe D.long (p+D.s-D.w) (B f) :=
  ((h.value_ok.mono (by rarith [D.look.le])).add
    (h.part_ok (one_pow _))).add (h.part_ok (by simp))

theorem C_ok : Fringe D.deep (p+D.s-D.w) (C f) :=
  ((h.toFringe.mono (by rarith [D.look.le])).sub (h.jet.restrict D.deep_long)).add
    ((h.gamma_ok.mono (by rarith [D.look.le])).restrict D.deep_long)

/-! ### Output modes and equation -/

theorem gamma_invariant : Axis.round.Invariant D.long.s (gamma f) :=
  D.avg_invariant h.base .round (base_law h.seam)

theorem C_foot_dif (x : D.Deep z) (e : z.foot = z) (v) :
    difZ (C f) z v = difZ (gamma f) z v := by
  have a := h.holAt D.cozy x
  have b := (h.jet.restrict D.deep_long).holAt D.cozy x
  have c := (h.gamma_ok.restrict D.deep_long).holAt D.cozy x
  unfold C
  rw [(((a.hasDifZ v).sub (b.hasDifZ v)).add (c.hasDifZ v)).difZ,
    TS.difZ_jet a e,sub_self,zero_add]

theorem C_noTilt (x : D.Deep z) (e : z.foot = z) : TS.NoTilt (C f) z :=
  ⟨(h.C_foot_dif x e _).trans ((level_gamma f).noTilt z).radial,
    (h.C_foot_dif x e _).trans ((level_gamma f).noTilt z).vertical⟩

theorem value_eq (x : D.Long z) :
    difZ (value f) z (z.U+z.swing) = -TS.base f z + gamma f z := by
  rw [(h.value_ok.holAt D.cozy x).difZ_dir_add,(level_value f).swing,add_zero]
  exact D.slope_primitive h.base .round (base_law h.seam) x

theorem coeff_eq (s : σ^2 = 1) (x : D.Long z) :
    difZ (coeff σ f) z (z.U+z.swing) =
      -TS.normal σ f z - σ * coeff σ f z := by
  rw [((h.coeff_ok s).holAt D.cozy x).difZ_dir_add,(level_coeff σ f).swing,add_zero]
  exact D.slope_wave (h.normal s) .round s (h.normal_law rfl h.seam σ) x

theorem part_eq (s : σ^2 = 1) (x : D.Long z) :
    difZ (part σ f) z (z.U+z.swing) = -(z.slot σ * TS.normal σ f z) := by
  have a := x.crown.holAt_slot σ
  have b := (h.coeff_ok s).holAt D.cozy x
  unfold part
  rw [((a.hasDifZ _).mul (b.hasDifZ _)).difZ,h.coeff_eq s x,
    a.difZ_dir_add,x.crown.slot_U,x.crown.slot_swing s,zero_add]
  karith

/-- Fast inversion. -/
theorem B_eq (x : D.Long z) :
    difZ (B f) z (z.U+z.swing) = -TS.jet f z + gamma f z := by
  have a := h.value_ok.holAt D.cozy x
  have s : (-1:K)^2 = 1 := by simp
  have b := (h.part_ok (one_pow _)).holAt D.cozy x
  have c := (h.part_ok s).holAt D.cozy x
  unfold B
  rw [(((a.hasDifZ _).add (b.hasDifZ _)).add (c.hasDifZ _)).difZ,h.value_eq x,
    h.part_eq (one_pow _) x,h.part_eq s x,
    x.crown.jet (h.holAt D.cozy (D.foot.maps x))]
  karith

theorem solved (x : D.Long z) :
    f z + difZ (B f) z (z.U+z.swing) = C f z := by rw [C,h.B_eq x]; karith

theorem fast : Fringe D.long (p+D.s-D.w)
    (fun z => difZ (B f) z (z.U+z.swing)) :=
  (h.jet.neg.add (h.gamma_ok.mono (by rarith [D.look.le]))).congr fun _ x =>
    (h.B_eq x).symm

theorem round : Fringe D.long (p+D.s-D.w+D.s-D.w)
    (fun z => difZ (B f) z z.U) :=
  ((h.fast.mono (by change _ - D.w ≤ _; rarith [D.look.le])).sub
    (h.B_ok.diff_var D.cozy D.swing)).congr fun _ x => by
      beta_reduce
      rw [(h.B_ok.holAt D.cozy x).difZ_dir_add,add_sub_cancel_right]

end Fit

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tor.Fast
