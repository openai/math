module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.Negative
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.ProbeBudget.World


open OAI.Analysis.AsymptoticField SeparatedParameters
open SpatialIntegral OAI.Analysis.PotentialTheory.BiotSavart
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.StressInverse
open Analysis.AsymptoticField MovingDomain Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

/-!
## Action tails preserve negative currency

Multiply either action by 1−tone (late and paid through one time
derivative). Both tails preserve the through-dot negative price.
Moreover the horizontal representatives are supported late, and can
use tighter support than the marker for Leray feedback.
-/

section

variable [Scale]

namespace ProbeBudget

variable (d : ProbeBudget) (χ : 𝓡 → 𝓡)

def dusk (p : ST) := 1 - χ p.1
def crop (u : Vec) (p : ST) := dusk χ p • u p

/-- Action away from taper. -/
def ash (a : Action) (m : Vec) := crop χ (d.actOn a m)

variable {d χ} {p : ST}

lemma spill_thin {u : ST → 𝓡} {v : Vec}
    (hu : RegularAt u p) (hor : ∀ x, u (p.1, x) = u p) (hv : RegularAt v p) (i : Horiz) :
    d.spill i (fun q => u q • v q) p = u p • d.spill i v p := by
  have e : MovingDomain.freeze u p.1 = fun _ => u p := funext hor
  rw [spill_smul hu hv, anchored, ← MovingDomain.dirDerivWithin_freeze hu,
    e, dirDerivWithin_const, zero_smul, zero_add]

variable [Params]

/-- Optional breakthrough support on late slices. -/
structure Behind (d : ProbeBudget) (a : Action) (Z : Set AsymptoticVector3) : Prop where
  closed : IsClosed Z
  effect : ∀ p ∈ d.D, p.1 ∈ d.late → d.effect a p ≠ 0 → p.2 ∈ Z

namespace Tone

variable (h : d.Tone χ) (c : d.Climate) {a : Action} {u m : Vec} {Z : Set AsymptoticVector3}
include h c

lemma dusk_late (hp : p ∈ d.D) (hn : dusk χ p ≠ 0) : p.1 ∈ d.late := by
  by_contra hz
  exact hn (sub_eq_zero.mpr (h.early (c.time hp) hz).symm)

omit h in
lemma ash_marker (hm : d.Ship m) : MovingDomain.Inside d.D d.K (d.ash χ a m) :=
  (c.act_inside a hm.inside).smul _

lemma ash_inside (b : d.Behind a Z) : MovingDomain.Inside d.D (d.late ×ˢ Z) (d.ash χ a m) := by
  intro p hp hn
  have ht : p.1 ∈ d.late := h.dusk_late c hp fun he =>
    hn (by rw [ash, crop, he, zero_smul])
  exact ⟨ht, b.effect p hp ht fun he => hn (by
    rw [ash, crop, actOn, he, Matrix.zero_mulVec, smul_zero])⟩

variable [HarmonicTransfer.FarApart]

lemma dusk_post : Post d.L (1, 0) 1 (dusk χ) d.tier.G :=
  ((Post.const (1 : 𝓡)).sub (h.tint_post c)).mono (by ratify d.tier [])

lemma crop_reg (hu : RegularOn u d.D) : RegularOn (crop χ u) d.D :=
  ((h.dusk_post c).loan.reg c.sheet).smul hu

variable {t : 𝓡} {C : ℝ}

lemma crop_day (ht : t ∈ d.U) (hu : d.Window t u C) :
    Sent True (d.L.day t) (crop χ u) (d.tier.G * C) := by
  by_cases ht' : t ∈ d.active
  · exact (((h.dusk_post c).restrict (d.L.day_sub t)).smul (hu.post ht')).sent
  refine (Sent.zero.mono (by ratify d.tier [hu.loan.nonneg])).congr
    (c.ok.day ht).open_dom fun p hp => ?_
  have hz : dusk χ p = 0 := by_contra fun hn =>
    ht' ((c.timing.same_active ht hp.2).mp (late_active (h.dusk_late c hp.1 hn)))
  rw [crop, hz, zero_smul]
  rfl

omit h in
lemma dirt {f : Vec} (hi : MovingDomain.Inside d.D d.K f)
    (hj : MovingDomain.Inside d.D (d.late ×ˢ Z) f)
    (hs : Sent True d.L f C) :
    d.Negative True (d.late ×ˢ Z) C f :=
  .soil ⟨hs.loan.filed,
    c.starry_late (fun _ hp hn => hj.eq_zero hp fun hx => hn (late_active hx.1)), hi⟩ hj hs

variable [NearlyInternal.ColKernelTheory]

lemma ash_day (ht : t ∈ d.U) (a) (hm : d.Ship m) (s : d.Window t m C) :
    Sent True (d.L.day t) (d.ash χ a m) (d.tier.G ^ 4 * C) := by
  have u := c.act_window a ht hm s
  exact (h.crop_day c ht u).mono (by ratify d.tier [s.loan.nonneg])

variable {J : Set ST} {r : Vec}

lemma ash_basin (b : d.Behind a Z) (k : d.Basin True J r C) :
    d.Basin True (d.late ×ˢ Z) (d.ash χ a r) (d.tier.G ^ 4 * C) := by
  have hc := k.cost_zero_le c
  refine c.basin (h.crop_reg c (c.act_reg a k.toShip)) (ash_marker c k.toShip)
    (h.ash_inside c b) ?_ (by ratify d.tier [hc]) fun t ht => ?_
  · intro p hp f
    rw [ash, crop, c.act_zero a hp (fun _ hx => k.dry hx f), smul_zero]
  · rw [mul_left_comm]
    exact h.ash_day c ht a k.toShip (k.post trivial _ ht).sent

lemma ash_wet (b : d.Behind a Z) (k : d.Basin True J r C) (i : Horiz) :
    d.Negative True (d.late ×ˢ Z) (d.tier.G ^ 4 * C) (d.ash χ a (d.spill i r)) := by
  have ks := k.spill_ship c i
  have g := h.ash_basin c b k
  -- Subtract off spill after action. Remainder is minus cropped kick.
  let f := d.ash χ a (d.spill i r) - d.spill i (d.ash χ a r)
  have e : EqOn f (-(crop χ (d.kick a r i))) d.D := by
    intro p hp
    change dusk χ p • _ - d.spill i (fun q => _ • _) p = -(dusk χ p • d.kick a r i p)
    rw [spill_thin ((h.dusk_post c).germ hp) (fun _ => rfl) (c.germ (c.act_reg a k.toShip) hp),
      kick, Pi.sub_apply, smul_sub, neg_sub]
  have s : Sent True d.L (crop χ (d.kick a r i)) (d.tier.G ^ 4 * C) := by
    apply c.sent_days (h.crop_reg c (c.kick_reg a k.toWell i))
    intro t ht
    have u := c.kick_window a ht k i
    exact (h.crop_day c ht u).mono
      (by ratify d.tier [k.cost_zero_le c])
  have hi : MovingDomain.Inside d.D d.K f := (ash_marker c ks).sub (g.spill_ship c i).inside
  have hj : MovingDomain.Inside d.D (d.late ×ˢ Z) f := (h.ash_inside c b).sub
    (spill_inside (c.ok.open_dom.sdiff (d.closed_late.prod b.closed)) g.localize i)
  exact ((dirt c hi hj (s.neg.congr c.ok.open_dom e)).add (.wet g i)).congr
    fun _ _ => (sub_add_cancel ..).symm

/-- Crop both actions, with tighter support for feedback. -/
lemma ash_negative (b : d.Behind a Z) (k : d.Negative True J C m) :
    d.Negative True (d.late ×ˢ Z) (d.tier.G ^ 4 * C) (d.ash χ a m) := by
  induction k with
  | soil hm _ s =>
    exact dirt c (ash_marker c hm) (h.ash_inside c b)
      (c.sent_days (h.crop_reg c (c.act_reg a hm)) fun t ht =>
        h.ash_day c ht a hm ((s.post trivial).restrict (d.L.day_sub t)).sent)
  | wet k i => exact h.ash_wet c b k i
  | add km kn hm hn =>
    refine (hm.add hn).congr fun p _ => ?_
    rw [ash, crop, c.act_add a (km.ship c) (kn.ship c), Pi.add_apply, smul_add]
    rfl
  | congr _ e ih =>
    exact ih.congr fun p hp => congrArg (dusk χ p • ·) (c.act_congr a e hp)

end Tone
end ProbeBudget

end

/-!
## Pay for momentum produced by the drive

Auxiliary solves (same equation) from reservoirs. Their spills solve
up to priced commutators; anchoring too requires commutation with the
columns. Driver check now pays the remainder even through the time
derivative. Thus momentum itself is affordable in the negative currency.
-/

section

variable [Scale] [Params]

namespace ProbeBudget

variable {d : ProbeBudget} {p : ST} {m n : Vec}

/-- Force in the drive equation. -/
def winch (d : ProbeBudget) (χ : 𝓡 → 𝓡) (m : Vec) (p : ST) :=
  MovingDomain.haul d.Y m p - tint χ p • d.actOn .feedback m p

variable {χ : 𝓡 → 𝓡}

lemma Rider.winch_eq {a} (h : d.Rider χ m a) : EqOn (d.winch χ m) a d.D :=
  fun _ hp => sub_eq_iff_eq_add.mpr (h.eqn _ hp)

lemma Ship.to_rider {a} (h : d.Ship m) (hw : EqOn (d.winch χ m) a d.D) :
    d.Rider χ m a :=
  ⟨h,  fun _ hp => sub_eq_iff_eq_add.mp (hw hp)⟩

lemma Climate.winch_add [NearlyInternal.ColKernelTheory] (c : d.Climate)
    (hm : d.Ship m) (hn : d.Ship n) (hp : p ∈ d.D) :
    d.winch χ (m + n) p = d.winch χ m p + d.winch χ n p := by
  rw [winch, MovingDomain.haul_add _ (c.germ (hm.reg c) hp) (c.germ (hn.reg c) hp),
    c.act_add _ hm hn, Pi.add_apply, smul_add]
  exact add_sub_add_comm _ _ _ _

lemma Climate.winch_sub [NearlyInternal.ColKernelTheory] (c : d.Climate)
    (hm : d.Ship m) (hn : d.Ship n) (hp : p ∈ d.D) :
    d.winch χ (m - n) p = d.winch χ m p - d.winch χ n p := by
  have h : d.Ship (m - n) := hm.sub hn
  rw [eq_sub_iff_add_eq, ← c.winch_add h hn hp, sub_add_cancel]

lemma Fastened.plus (hm : d.Fastened m) (hn : d.Fastened n) : d.Fastened (m + n) where
  zero h x hx := (congrArg₂ (· + ·) (hm.zero h hx) (hn.zero h hx)).trans (zero_add _)
  launch h x hx i := by
    rw [MovingDomain.oneForm, Pi.add_apply, Matrix.mulVec_add, Pi.add_apply,
      ← MovingDomain.oneForm, ← MovingDomain.oneForm,
        hm.launch h x hx i, hn.launch h x hx i, zero_add]
  done h x hx := by
    rw [MovingDomain.oneForm, Pi.add_apply, Matrix.mulVec_add, Pi.add_apply,
      ← MovingDomain.oneForm, ← MovingDomain.oneForm, hm.done h x hx, hn.done h x hx, zero_add]

/-- Momentum produced by drive, before the launch correction. -/
def Beat (d : ProbeBudget) (χ : 𝓡 → 𝓡) (C : ℝ) (a : Vec) :=
  ∃ m, d.Negative True univ C m ∧ d.Rider χ m a ∧ d.Fastened m

/-- Compact-support independent allowance for a prescribed incident,
zero through pier. -/
structure Blank (d : ProbeBudget) (v : Vec) (C : ℝ) : Prop where
  loan : MovingDomain.LineExtensionBound d.L v C
  through : ∀ p ∈ d.D, p.1 ≤ d.pier → v p = 0

/-- Add incident feedback to a forcing. -/
def hitch (d : ProbeBudget) (χ : 𝓡 → 𝓡) (v f : Vec) (p : ST) :=
  f p + tint χ p • (d.B p *ᵥ v p)

/-- Commutation fees for a single spill. -/
def tax (d : ProbeBudget) (χ : 𝓡 → 𝓡) (r : Vec) (i : Horiz) (p : ST) :=
  d.kick .advect r i p - tint χ p • d.kick .feedback r i p

variable {C : ℝ}

namespace Climate
variable (c : d.Climate)
include c

lemma oneForm_beta (he : d.tier = .E) (j) : MovingDomain.oneForm d.Y m p j = d.beta j p ⬝ᵥ m p := by
  rw [beta, c.frameLate_simple (by simp [he]), ← Matrix.vecMul_transpose _ (asymptoticUnitVec j),
    ← Matrix.dotProduct_mulVec]
  simp [asymptoticUnitVec, MovingDomain.oneForm]

lemma wheel_anchored {t} (he : d.tier = .E) (ht : t ∈ d.U) (i : Horiz) :
    MovingDomain.LineExtensionBound (d.L.day t)
      (d.anchored i (d.wheel t)) (d.tier.G / d.stretch t) := by
  rw [c.anchored_simple (by simp [he]), c.wheel_E he, stretch_E he]
  exact ((c.depth he).horiz t ht).hFrame i i.property

variable [HarmonicTransfer.FarApart]

lemma beta_anchored {t} (he : d.tier = .E) (ht : t ∈ d.U) (i : Horiz) (j) :
    MovingDomain.LineExtensionBound (d.L.day t) (d.anchored i (d.beta j))
      (d.tier.G / d.stretch t * d.flare t j) := by
  have r := (c.wheel_bill ⟨ht, .inl he⟩).1.reg (c.ok.day ht).sheet
  rw [← c.norm_ray ht, show d.beta j = fun p => _ from funext fun p => (wheel_ray t p j).symm]
  refine ((c.wheel_anchored he ht i).mulVec
    (LineExtensionBound.const _ _)).congr fun p hp => ?_
  beta_reduce
  have hr := r.regAt ((c.ok.day ht).open_dom.mem_nhds hp)
  rw [anchored, hr.cdr.dirDerivWithin_mulVec (RegularAt.const _).cdr,
    dirDerivWithin_const, Matrix.mulVec_zero, add_zero]
  rfl

variable {r : Vec}

/-- If m and r are anchored (selected column pairings vanish), then
m − spill r still has cheap boundary value against that column: the
derivative moves onto the column and gains a factor of inverse depth,
balancing the reservoir's stretch. -/
lemma anchor_tax (he : d.tier = .E) (k : d.Well r C)
    {t} (ht : t ∈ d.U) (j) (i : Horiz) {x} (hx : x ∈ d.era)
    (hm : MovingDomain.oneForm d.Y m (t, x) j = 0)
      (hr : ∀ y ∈ d.era, MovingDomain.oneForm d.Y r (t, y) j = 0) :
    ‖MovingDomain.oneForm d.Y (m - d.spill i r) (t, x) j‖ ≤ d.flare t j * (d.tier.G * C) := by
  have hp : (t, x) ∈ d.D := c.era_sub ht hx
  have a := c.germ (c.beta_reg j) hp
  have b := c.germ (k.reg c) hp
  have e : d.anchored i (d.beta j) (t, x) ⬝ᵥ r (t, x) +
      d.beta j (t, x) ⬝ᵥ d.spill i r (t, x) = 0 := by
    have g : RegularAt (fun p => d.beta j p ⬝ᵥ r p) (t, x) :=
      RegularAt.sum fun l _ => (a.apply l).mul (b.apply l)
    have h := c.spill_slice_zero hp g (fun y hy => (c.oneForm_beta he j).symm.trans
      (hr y ((c.fiber_era (by simp [he]) ht).le hy))) i
    rw [spill, anchored, a.dirDerivWithin_dotProduct b] at h
    rw [spill, dotProduct_add, dotProduct_smul, ← add_assoc]
    exact h
  rw [c.oneForm_beta he, Pi.sub_apply, dotProduct_sub, ← c.oneForm_beta he, hm, zero_sub,
    ← eq_neg_of_add_eq_zero_left e]
  refine (((c.beta_anchored he ht i j).dot (k.day t ht)).bound (c.ok.day_mem hp)).trans ?_
  ratify d.tier [k.cost_zero_le c, c.stretch_pos ht, c.flare_pos ht j]

variable [NearlyInternal.ColKernelTheory]

lemma spill_winch (hm : d.Ship m) (h : d.Tone χ) (i : Horiz) (hp : p ∈ d.D) :
    d.spill i (d.winch χ m) p - d.winch χ (d.spill i m) p = d.tax χ m i p := by
  have g := c.germ (hm.reg c) hp
  have gd : RegularAt (MovingDomain.dot m) p := g.cd _
  have a := c.germ (c.act_reg .advect hm) hp
  have b := c.germ (c.act_reg .feedback hm) hp
  have k := (h.tint_post c).germ hp
  let form (u : Vec) (q) := MovingDomain.dot u q + d.actOn .advect u q -
    tint χ q • d.actOn .feedback u q
  change d.spill i (form m) p - form _ p = _
  unfold form
  rw [spill_sub (gd.add a) (k.smul b), spill_add gd a, c.dot_spill hp g,
    spill_thin k (fun _ => rfl) b, tax, kick, kick, Pi.sub_apply, Pi.sub_apply, smul_sub]
  abel

/-- Compare the solve from spill u with spill of the auxiliary solve
from u. Their difference solves with cheap force (the commutation tax)
and qualifies for the plain estimate. -/
lemma check_wet {u : Vec} {i : Horiz} (h : d.Tone χ)
    (rm : d.Rider χ m (d.spill i u)) (fm : d.Fastened m)
    (k : d.Basin True univ r C) (rr : d.Rider χ r u) (fr : d.Fastened r) :
    d.Check χ (m - d.spill i r) (d.tax χ r i) (d.tier.G ^ 3 * C) := by
  have hc := k.cost_zero_le c
  have hl : d.tier.G * C ≤ d.tier.G ^ 3 * C := by ratify d.tier [hc]
  have s := k.spill_ship c i
  constructor
  · refine Ship.to_rider (rm.toShip.sub s) ?_
    intro p hp
    have e : Filter.EventuallyEq (nhds p) (d.winch χ r) u :=
      (c.ok.open_dom.eventually_mem hp).mono fun _ hx => rr.winch_eq hx
    rw [c.winch_sub rm.toShip s hp, rm.winch_eq hp, ← spill_congr e]
    exact c.spill_winch k.toShip h i hp
  · refine (c.kick_bill .advect k i).sub_same ?_
    exact ((h.tint_lineExtensionBound c).smul (c.kick_bill .feedback k i)).mono (one_mul _).le
  · intro he p hp hn
    refine ⟨0, by ratify d.tier [hc], fun _ => rfl, ?_⟩
    have f : ¬d.Flow p.1 := fun w => hn (w.resolve_left he).2
    rw [Matrix.mulVec_zero, tax, c.kick_dry _ k.toWell i hp f,
      c.kick_dry _ k.toWell i hp f, smul_zero, smul_zero, sub_zero, sub_zero]
    ratify d.tier [hc]
  · intro he x hx
    change m _ - d.spill i r _ = 0
    exact sub_eq_zero.mpr ((fm.zero he hx).trans
      (c.spill_slice_zero hx (c.germ (k.reg c) hx) (fun _ hy => fr.zero he hy) i).symm)
  · intro he x hx j
    refine (c.anchor_tax he k.toWell c.timing.start j i hx
      (fm.launch he x hx j) (fun y hy => fr.launch he y hy j)).trans ?_
    rw [flare_h j.property, ← stretch_E he, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr (c.stretch_pos c.timing.start).le)
  · intro he x hx
    refine (c.anchor_tax he k.toWell c.timing.done_mem 2 i hx
      (fm.done he x hx) (fr.done he)).trans ?_
    rwa [flare_two, c.stretch_one c.timing.done_days, one_pow, one_mul]

lemma beat_wet [Driver] (h : d.Tone χ) {u} (hu : d.Well u C) (i : Horiz) :
    d.Beat χ (d.tier.rate 2 * C) (d.spill i u) := by
  have hc := hu.cost_zero_le c
  obtain ⟨m, rm, fm⟩ := (c.driving h).run (hu.spill_ship c i)
  obtain ⟨r, k, rr, fr, hd⟩ := (c.driving h).aux hu
  have b : d.Basin True univ r (d.tier.rate 1 * C) :=
    ⟨k, fun _ _ _ => trivial, fun _ t ht =>
      Post.make (c.ok.day ht).sheet (k.day t ht) (by rw [one_mul]; exact hd t ht)⟩
  have s := (c.driving h).check (c.check_wet h rm fm b rr fr)
  have z : d.Negative True univ (d.tier.rate 2 * C) (m - d.spill i r) :=
    .soil (rm.toShip.sub (k.spill_ship c i)) (fun _ _ _ => trivial)
      (s.sent.mono (by ratify d.tier [hc]))
  refine ⟨m, ?_, rm, fm⟩
  rw [← sub_add_cancel m (d.spill i r)]
  exact z.add (.wet (b.mono c (by ratify d.tier [hc])) i)

end Climate

namespace Climate
variable (c : d.Climate) [HarmonicTransfer.FarApart]
include c

/-- Drive solve from a raw field (including tapered incident feedback).
The momentum is affordable directly. -/
lemma beat_raw [Driver] (h : d.Tone χ) {v f} (hv : d.Blank v C) (hf : d.Raw f C) :
    d.Beat χ (d.tier.rate 2 * C) (d.hitch χ v f) := by
  have kc := hf.loan.nonneg
  have kg : C ≤ d.tier.G * C := by ratify d.tier [kc]
  have k0 := kc.trans kg
  have vs : d.Glass v := ⟨hv.loan.filed, c.starry_zero hv.through⟩
  have fs : d.Ship f := ⟨hf.loan.filed, hf.lit, hf.inside⟩
  have a : d.Ship (d.hitch χ v f) :=
    fs.add ((h.tint_glass c).smul_ship (c.skew_ship.mulVec_glass vs))
  obtain ⟨m, rm, fm⟩ := (c.driving h).run a
  have check : d.Check χ m (d.hitch χ v f) (d.tier.G * C) := by
    refine ⟨rm, (hf.loan.mono kg).add_same ?_, ?_, fm.zero, ?_, ?_⟩
    · exact ((h.tint_lineExtensionBound c).smul (c.belt.curl.mulVec hv.loan)).mono (one_mul _).le
    · intro _ p hp hn
      refine ⟨v p, (hv.loan.bound hp).trans kg, hv.through p hp, ?_⟩
      rw [hitch, tint, add_sub_cancel_right]
      refine ((hf.early p.1 (c.time hp) hn).bound (c.ok.day_mem hp)).trans ?_
      ratify d.tier [kc]
    · intro he x hx i
      rw [fm.launch he x hx, norm_zero, ← stretch_E he]
      exact div_nonneg k0 (c.stretch_pos c.timing.start).le
    · intro he x hx
      rwa [fm.done he x hx, norm_zero]
  exact ⟨m, .soil rm.toShip (fun _ _ _ => trivial)
    (((c.driving h).check check).sent.mono (by ratify d.tier [kc])), rm, fm⟩

variable [NearlyInternal.ColKernelTheory]

omit [HarmonicTransfer.FarApart] in
lemma beat_add {a b} (ha : d.Beat χ C a) (hb : d.Beat χ C b) : d.Beat χ C (a + b) := by
  obtain ⟨m, k, r, f⟩ := ha
  obtain ⟨n, l, s, g⟩ := hb
  refine ⟨_, k.add l, (r.toShip.add s.toShip).to_rider fun p hp => ?_, f.plus g⟩
  exact (c.winch_add r.toShip s.toShip hp).trans
    (congrArg₂ (· + ·) (r.winch_eq hp) (s.winch_eq hp))

/-- Solve from a stream (including tapered incident feedback), by
additivity. -/
lemma beat_stream [Driver] (h : d.Tone χ)
    {X v f} (hv : d.Blank v C) (hf : d.Stream X f C) :
    d.Beat χ (d.tier.rate 2 * C) (d.hitch χ v f) := by
  obtain ⟨u, b, g⟩ := hf.spill
  have base := c.beat_raw h hv g
  let a := d.hitch χ v (f - ∑ i, d.spill i (u i))
  have add (s : Finset Horiz) : d.Beat χ (d.tier.rate 2 * C) (a + ∑ i ∈ s, d.spill i (u i)) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, add_zero]; exact base
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, add_left_comm]
      exact c.beat_add (c.beat_wet h (b i) i) ih
  have e : d.hitch χ v f = a + ∑ i, d.spill i (u i) := by
    funext p
    unfold a hitch
    rw [Pi.add_apply, Pi.sub_apply, add_right_comm, sub_add_cancel]
  rw [e]
  exact add _

end Climate
end ProbeBudget

end

/-!
## Strong slice estimate going back through E

Through the pier, the incident is not yet active and feedback is full.
On the enlarged disk, add back the circle impulse. Its forcing is now
covered by the stream's through-depth weight, its vertical/terminal
data are affordable even including the driven momentum by the negative
estimate, and the tour estimate gives an affordable launch.

Uses zero extension for the compact impulse. In particular, the estimate
is for the actual combined launch datum everywhere, not only in the
workspace.
-/

section

variable [Scale] [p : Params]

/-- Price before launch filtering. -/
abbrev summit := Real.exp (p.B 410)

namespace ProbeBudget

/-- Through-disk setting for E. -/
structure East (d : ProbeBudget) (I : Set 𝓡) (Δ : Set AsymptoticVector3) (r : Vec)
    (g : AsymptoticVector3 → 𝓡) : Prop where
  k : d.Climate
  e : d.tier = .E
  cir : d.Circle I Δ r g

variable {d : ProbeBudget} {I : Set 𝓡} {Δ : Set AsymptoticVector3}
  {r : Vec} {g : AsymptoticVector3 → 𝓡}

namespace East
variable (h : d.East I Δ r g) {t : 𝓡}
include h

lemma nonK : d.tier ≠ .K := by simp [h.e]

lemma depth : d.Depth := (h.k.depth h.e).toDepth

lemma pos (ht : t ∈ d.U) : 0 < d.depth t := zero_lt_one.trans_le (h.depth.lo t ht)

omit h in
lemma outside_marker (k : d.Climate) {x} (hx : x ∉ MovingDomain.fibre d.K t) :
    ∀ᶠ y in nhds x, y ∉ MovingDomain.fibre d.K t := by
  by_cases he : x ∈ MovingDomain.fibre d.D t
  · have op := k.layout.complement.preimage
      (show Continuous (fun y : AsymptoticVector3 => (t, y)) by fun_prop)
    exact (op.eventually_mem ⟨he, hx⟩).mono fun _ hy => hy.2
  obtain ⟨_, o, u, v⟩ := (k.layout.inlage.slice t).gap
  exact (o.isOpen.eventually_mem (u he)).mono fun _ hx => v hx

lemma marker_disk : MovingDomain.fibre d.K d.launch ⊆ d.disk := by
  intro x hx
  simpa only [zero_smul, add_zero] using h.cir.filter_disk x (.inr hx) 0
    (by rw [norm_zero]; exact inv_nonneg.mpr (Real.exp_pos _).le)

lemma extended (ht : t ∈ d.U) : MovingDomain.fibre d.D t ⊆ Δ :=
  (h.k.fiber_era h.nonK ht).le.trans h.cir.workspace

lemma place (ht : t ∈ I) : MovingDomain.Place Δ (MovingDomain.freeze d.Y t) :=
  (MovingDomain.fibre_prod_of_mem ht Δ) ▸ h.cir.move.place t

lemma times (ht : t ∈ Icc d.launch d.pier) : t ∈ d.U ∩ I :=
  have hu := h.k.timing.ord.out h.k.timing.start h.k.timing.pier_mem ht
  ⟨hu, h.cir.times ⟨hu, ht.2⟩⟩

omit p h in
lemma region : (d.U ∩ I) ×ˢ Δ ⊆ I ×ˢ Δ := prod_mono inter_subset_right Subset.rfl

lemma move : MovingDomain.Move ((d.U ∩ I) ×ˢ Δ) d.Y := by
  refine h.cir.move.mono ?_ region
  have e : (d.U ∩ I) ×ˢ Δ = (d.U ×ˢ univ) ∩ (I ×ˢ Δ) := by
    ext z; simp only [mem_prod, mem_inter_iff, mem_univ, and_true, and_assoc]
  rw [e]
  exact (h.k.open_U.prod .univ).inter h.cir.move.op

lemma showOnDisk (ht : t ∈ d.U ∩ I) {m : Vec}
    (hi : MovingDomain.Inside Δ (MovingDomain.fibre d.D t) (MovingDomain.freeze m t)) :
    d.showAt t m = MovingDomain.put Δ (MovingDomain.freeze d.Y t) (MovingDomain.freeze m t) :=
  (h.place ht.2).put_restrict (h.k.open_fibre _) (h.extended ht.1) hi

lemma put_outer (ht : t ∈ d.U ∩ I) (m : Vec) :
    MovingDomain.put Δ (MovingDomain.freeze d.Y t)
      (MovingDomain.freeze (d.D.indicator m) t) = d.showAt t m := by
  rw [← h.showOnDisk ht]
  · exact (h.k.move.place t).put_congr (fun _ _ => rfl)
      fun _ hy => indicator_of_mem (show (t, _) ∈ d.D from hy) _
  · exact fun _ _ ne => by_contra fun hz => ne
      (indicator_of_notMem (show (t, _) ∉ d.D from hz) _)

lemma stress_depart {x} (ht : t ∈ I) (hx : x ∈ Δ) (no : x ∉ MovingDomain.fibre d.K d.launch) :
    MovingDomain.sdivY d.Y d.circleS (t, x) = 0 := by
  have e : Filter.EventuallyEq (nhds (t, x)) d.circleS (fun _ => 0) :=
    ((h.cir.move.isOpen.eventually_mem ⟨ht, hx⟩).and
      (continuous_snd.continuousAt.eventually (outside_marker h.k no))).mono fun _ hq =>
        h.cir.inside_stress.eq_zero hq.1 fun he => hq.2 he.2
  rw [MovingDomain.sdivY_congr (Filter.EventuallyEq.refl _ _) e, MovingDomain.sdivY_const]

end East

/-- Add back circle impulse on disk. -/
def duskless (d : ProbeBudget) (r : Vec) (X : 𝓡) (m : Vec) := d.D.indicator m + X • r

/-- Driven momentum through E alongside the circle. The inequality
records the weighted force bound up to pier; minus scaled circle
stress divergence accounts for the add-back. -/
structure Morning (d : ProbeBudget) (I : Set 𝓡)
    (Δ : Set AsymptoticVector3) (r : Vec) (g : AsymptoticVector3 → 𝓡)
    (X : 𝓡) (m : Vec) : Prop extends d.East I Δ r g where
  alpha : d.Alpha X 1
  cost : d.Negative True univ d.tier.diagnose m
  anchor : d.Fastened m
  through : ∀ z ∈ d.D, z.1 ≤ d.pier →
    ‖MovingDomain.haul d.Y m z - d.B z *ᵥ d.light m z - X • MovingDomain.sdivY d.Y d.circleS z‖ ≤
      (weight * d.tier.H / (d.depth z.1) ^ 3) * d.tier.diagnose

namespace Morning
variable [HarmonicTransfer.FarApart] {X : 𝓡} {m : Vec} {t : 𝓡}
variable (h : d.Morning I Δ r g X m)
include h

lemma ship : d.Ship m := h.cost.ship h.k

lemma outer : RegularOn (d.D.indicator m) (d.U ×ˢ univ) :=
  h.k.layout.inlage.reg_indicator (h.ship.reg h.k) h.ship.inside

lemma outer_inside (ht : t ∈ d.U) :
    MovingDomain.Inside Δ (MovingDomain.fibre d.K d.launch)
      (MovingDomain.freeze (d.D.indicator m) t) :=
  ((h.ship.inside.indicator.slice t).mono fun _ _ => trivial).weaken (h.k.fiber_K h.nonK ht).le

lemma disk_outer (ht : t ∈ d.U) : MovingDomain.Inside Δ d.disk
    (MovingDomain.freeze (d.D.indicator m) t) :=
  (h.outer_inside ht).weaken h.marker_disk

omit [HarmonicTransfer.FarApart] in
lemma disk_r (ht : t ∈ I) : MovingDomain.Inside Δ d.disk (MovingDomain.freeze r t) :=
  fun _ hx hn => (h.cir.inside ⟨ht, hx⟩ hn).2

/-- On the disk the projection splits into light and scaled circle velocity. -/
lemma proj [NearlyInternal.ColKernelTheory] (ht : t ∈ d.U ∩ I) {x} (hx : x ∈ Δ) :
    NearlyInternal.cLeray (MovingDomain.put Δ (MovingDomain.freeze d.Y t)
      (MovingDomain.freeze (d.duskless r X m) t)) (d.Y (t, x)) =
      d.light m (t, x) + X • d.circleV (t, x) := by
  let v := MovingDomain.put Δ (MovingDomain.freeze d.Y t) (MovingDomain.freeze r t)
  have j := h.place ht.2
  have k := h.cir.inset
  have i := h.disk_r ht.2
  have vr : Regular v :=
    j.regular_put k ((h.cir.reg.freeze t).mono (fun _ hy => ⟨ht.2, hy⟩)) i
  have b : BoundedSupport v := j.supp_put k i
  have boat := h.ship.boat h.k t
  have add : NearlyInternal.cLeray (d.showAt t m + X • v) =
      NearlyInternal.cLeray (d.showAt t m) + NearlyInternal.cLeray (X • v) :=
    NearlyInternal.cLeray_op.add (boat.show_regular h.k) ((RegularOn.const X).smul vr)
      (boat.show_compact h.k) (b.smul_left (fun _ => X))
  change NearlyInternal.cLeray (MovingDomain.put _ _ (fun y =>
    MovingDomain.freeze (d.D.indicator m) t y + X • MovingDomain.freeze r t y)) _ = _
  rw [MovingDomain.put_add, h.put_outer ht, MovingDomain.put_smul]
  change NearlyInternal.cLeray (d.showAt t m + X • v) _ = _
  rw [add, NearlyInternal.cLeray_op.smul _ vr b]
  exact congrArg (fun z => d.light m (t, x) + X • z) (h.cir.project t ht.2 x hx)

omit h p [HarmonicTransfer.FarApart] in
lemma haul_const {z} (hr : RegularAt r z) :
    MovingDomain.haul d.Y (X • r) z = X • MovingDomain.haul d.Y r z := by
  change dirDerivWithin univ _ (fun q => X • r q) z + _ *ᵥ (X • _) = X • (_ + _)
  rw [(RegularAt.const _).cdr.dirDerivWithin_smul hr.cdr, dirDerivWithin_const, zero_smul, zero_add,
    Matrix.mulVec_smul, smul_add]

lemma parent_germ {z} (ht : z.1 ∈ d.U) : RegularAt (d.D.indicator m) z :=
  h.outer.regAt ((h.k.open_U.isOpen.prod isOpen_univ).mem_nhds ⟨ht, trivial⟩)

lemma evolution {z} (hz : z ∈ ((d.U ∩ I) ×ˢ Δ)) :
    MovingDomain.haul d.Y (d.duskless r X m) z = MovingDomain.haul d.Y (d.D.indicator m) z +
      X • (d.B z *ᵥ d.circleV z - MovingDomain.sdivY d.Y d.circleS z) := by
  have a := East.region hz
  have b := h.cir.reg.regAt (h.cir.move.isOpen.mem_nhds a)
  have eb : MovingDomain.haul d.Y r z = _ := h.cir.evolution z a
  have b' : RegularAt (X • r) z := (RegularAt.const _).smul b
  rw [duskless, MovingDomain.haul_add _ (h.parent_germ hz.1.1) b', haul_const b, eb]

omit [HarmonicTransfer.FarApart] in
lemma haul_mem {z} (hz : z ∈ d.D) : MovingDomain.haul d.Y
    (d.D.indicator m) z = MovingDomain.haul d.Y m z := by
  have e : Filter.EventuallyEq (nhds z) (d.D.indicator m) m :=
    (h.k.ok.open_dom.eventually_mem hz).mono fun _ hx => indicator_of_mem hx _
  rw [MovingDomain.haul, MovingDomain.haul, indicator_of_mem hz,
    MovingDomain.dot, MovingDomain.dirDerivWithin_congr e]

lemma haul_out {z} (ht : z.1 ∈ d.U) (hx : z.2 ∉ d.era) :
    MovingDomain.haul d.Y (d.D.indicator m) z = 0 := by
  have e (t) : d.D.indicator m (t, z.2) = 0 :=
    indicator_of_notMem (fun hy => hx ((h.k.fiber_era h.nonK (h.k.time hy)).le hy)) _
  have ez : d.D.indicator m z = 0 := e _
  rw [MovingDomain.haul, static_dot (h.parent_germ ht)
    (fun t => (e t).trans ez.symm), ez, Matrix.mulVec_zero,
    zero_add]

abbrev mast := Real.exp (p.B 408)

/-- Strong weighted estimate on the through-pier forcing, on the disk:
circle terms combine into minus scaled stress divergence. Outside the
workspace both skew and stress vanish. -/
lemma force [NearlyInternal.ColKernelTheory] (ht : t ∈ Icc d.launch d.pier) {x} (hx : x ∈ Δ) :
    ‖MovingDomain.haul d.Y (d.duskless r X m) (t, x) - d.B (t, x) *ᵥ
      NearlyInternal.cLeray (MovingDomain.put Δ (MovingDomain.freeze d.Y t)
        (MovingDomain.freeze (d.duskless r X m) t)) (d.Y (t, x))‖ ≤
      mast / (d.depth t) ^ 2 := by
  have t' := h.times ht
  rw [h.proj t' hx, h.evolution ⟨t', hx⟩, Matrix.mulVec_add, Matrix.mulVec_smul,
    smul_sub, ← add_sub_assoc, sub_right_comm, add_sub_add_right_eq_sub]
  by_cases he : x ∈ d.era
  · have hz : (t, x) ∈ d.D := h.k.era_sub t'.1 he
    rw [h.haul_mem hz]
    exact (h.through _ hz ht.2).trans (by ratify h.e [h.depth.lo _ t'.1])
  · have no : x ∉ MovingDomain.fibre d.K d.launch := fun hm => he (h.k.sub hm)
    have vz : d.B (t, x) = 0 :=
      h.cir.inside_skew.eq_zero ⟨t'.2, hx⟩ fun hq => no hq.2
    rw [h.haul_out t'.1 he, h.stress_depart t'.2 hx no, vz, Matrix.zero_mulVec,
      smul_zero, sub_zero, sub_zero]
    ratify h.e [h.pos t'.1]

omit h p [HarmonicTransfer.FarApart] in
lemma oneForm_eq (z) :
    MovingDomain.oneForm d.Y (d.duskless r X m) z = MovingDomain.oneForm d.Y
      (d.D.indicator m) z + X • MovingDomain.oneForm d.Y r z := by
  rw [MovingDomain.oneForm, duskless, Pi.add_apply,
    Pi.smul_apply, Matrix.mulVec_add, Matrix.mulVec_smul]
  rfl

lemma terminal {x} (hx : x ∈ Δ) :
    ‖MovingDomain.oneForm d.Y (d.duskless r X m) (d.pier, x) 2‖ ≤ mast := by
  have hp := h.k.timing.pier_mem
  have bs : ‖MovingDomain.oneForm d.Y (d.D.indicator m) (d.pier, x) 2‖ ≤ mast := by
    by_cases hz : (d.pier, x) ∈ d.D
    · rw [h.k.oneForm_beta h.e, indicator_of_mem hz]
      have b := h.k.beta_day ⟨hp, .inl h.e⟩ 2
      have n := (b.dot (h.cost.day h.k hp)).bound (h.k.ok.day_mem hz)
      rw [flare_two, stretch_E h.e] at n
      exact n.trans (by ratify h.e [h.pos hp, h.depth.receipt _ hp le_rfl])
    · rw [MovingDomain.oneForm, indicator_of_notMem hz, Matrix.mulVec_zero, Pi.zero_apply]
      ratify h.e []
  have br : ‖MovingDomain.oneForm d.Y r (d.pier, x) 2‖ ≤ d.tier.G :=
    (norm_le_pi_norm _ _).trans (h.cir.end_bound x hx)
  rw [oneForm_eq, Pi.add_apply, Pi.smul_apply]
  ratify h.e [bs, br, h.alpha.size]

end Morning

/-- Total vertical launch after circle add-back, defined even off the disk. -/
def peak (d : ProbeBudget) (g : AsymptoticVector3 → 𝓡) (X : 𝓡) (m : Vec) (x : AsymptoticVector3) :=
  MovingDomain.oneForm d.Y (d.D.indicator m) (d.launch, x) 2 + X * g x

namespace Morning
variable {X : 𝓡} {m : Vec} (h : d.Morning I Δ r g X m)
include h

lemma vertical_peak (x) :
    vertical (d.peak g X m) x =
      MovingDomain.oneForm d.Y (d.D.indicator m) (d.launch, x) + X • vertical g x := by
  rw [vertical, peak, add_smul, mul_smul]
  refine congrArg (· + _) ?_
  by_cases hx : (d.launch, x) ∈ d.D
  · rw [MovingDomain.oneForm, indicator_of_mem hx, ← MovingDomain.oneForm]
    funext i
    by_cases hi : i = 2
    · simp [hi, asymptoticUnitVec]
    · simpa [asymptoticUnitVec, hi] using (h.anchor.launch h.e x hx ⟨i, hi⟩).symm
  · rw [MovingDomain.oneForm, indicator_of_notMem hx, Matrix.mulVec_zero, Pi.zero_apply, zero_smul]

lemma launch {x} (hx : x ∈ Δ) :
    MovingDomain.oneForm d.Y (d.duskless r X m) (d.launch, x) = vertical (d.peak g X m) x := by
  have e : MovingDomain.oneForm d.Y r (d.launch, x) = _ := h.cir.start x hx
  rw [oneForm_eq, e, h.vertical_peak]

variable [HarmonicTransfer.FarApart]

lemma peak_off {x} (no : x ∉ MovingDomain.fibre d.K d.launch) : d.peak g X m x = X * g x := by
  have e : d.D.indicator m (d.launch, x) = 0 :=
    h.ship.inside.indicator.eq_zero (mem_univ _) no
  rw [peak, MovingDomain.oneForm, e, Matrix.mulVec_zero, Pi.zero_apply, zero_add]

lemma peak_support : Function.support (d.peak g X m) ⊆
    Function.support g ∪ MovingDomain.fibre d.K d.launch :=
  fun _ hx => or_iff_not_imp_right.mpr fun no hz => hx (by rw [h.peak_off no, hz, mul_zero])

/-- Unlike peak itself, its curl is localized in the launch marker:
outside it only the circle contributes and has zero curl. -/
lemma peak_curl :
    Function.support (ccurl univ (vertical (d.peak g X m))) ⊆ MovingDomain.fibre d.K d.launch := by
  intro x hx
  by_contra no
  have e : Filter.EventuallyEq (nhds x) (vertical (d.peak g X m)) (fun y => X • vertical g y) :=
    (East.outside_marker h.k no).mono fun _ hy => by
      rw [vertical, h.peak_off hy, mul_smul]
      rfl
  have z : ccurl univ (vertical g) x = 0 := by_contra fun hn => no (h.cir.curl hn)
  exact hx (by rw [ccurl_congr e, ccurl_smul_post, z, smul_zero])

lemma peak_hasLineExtensionBound : MovingDomain.HasLineExtensionBound
    (space d.tier.H (d.z d.launch)) (d.peak g X m) := by
  have f : MovingDomain.HasLineExtensionBound d.L (MovingDomain.oneForm d.Y (d.D.indicator m)) :=
    (h.k.belt.jac.transpose.mulVec
      (h.ship.glass.loan.congr (fun _ hp => indicator_of_mem hp _))).filed
  have i : MovingDomain.Inside d.L.blank.dom d.K (MovingDomain.oneForm d.Y (d.D.indicator m)) := by
    refine (h.ship.inside.indicator.mono (subset_univ _)).of_imp fun _ _ e => ?_
    rw [MovingDomain.oneForm, e, Matrix.mulVec_zero]
  have t := h.k.timing.start
  have b := (f.blank h.k.ok h.k.layout.inlage i).slice h.k.ok.blank t
  have sub : (space d.tier.H (d.z d.launch)).Sub (d.L.blank.slice d.launch) :=
    ⟨fun _ _ => ⟨t, trivial⟩, fun _ => Subset.rfl⟩
  exact (((b.loan.restrict sub).apply 2).add
    ((LineExtensionBound.const _ X).mul h.cir.filed.loan)).filed

variable [NearlyInternal.ColKernelTheory]

lemma tour : d.Tour (d.U ∩ I) Δ d.disk (d.duskless r X m) mast where
  times _ := h.times
  move := h.move
  cheap _ ht := h.cir.cheap _ (h.times ht).2 (h.times ht).1
  reg := (h.outer.mono fun _ hz => ⟨hz.1.1, trivial⟩).add
    ((RegularOn.const _).smul (h.cir.reg.mono East.region))
  inset := h.cir.inset
  inside _ ht :=
    (h.disk_outer (h.times ht).1).add ((h.disk_r (h.times ht).2).smul (fun _ => X))
  launch x hx i := by simp [h.launch hx, vertical, asymptoticUnitVec, i.property]
  price := (Real.exp_pos _).le
  end_bound _ := h.terminal
  force _ ht _ := h.force ht

/-- Vertical launch price from the tour estimate. -/
lemma peak_bill {χ} (drv : d.Driving χ) :
    MovingDomain.LineExtensionBound (space d.tier.H (d.z d.launch)) (d.peak g X m) summit := by
  apply space_improve h.peak_hasLineExtensionBound
  intro x
  by_cases hx : x ∈ Δ
  · have b := drv.tour h.e h.tour x hx
    rw [h.launch hx] at b
    simpa [vertical, asymptoticUnitVec] using b.trans (show _ ≤ summit by ratify h.e [])
  · have z : d.peak g X m x = 0 := by_contra fun hn =>
      hx (h.cir.inset.sub ((union_subset h.cir.support h.marker_disk) (h.peak_support hn)))
    rw [z, norm_zero]
    exact (Real.exp_pos _).le

end Morning
end ProbeBudget

end

end PressureFeedback.StressInverse

end

end OAI.MathematicalPhysics.NavierStokes
