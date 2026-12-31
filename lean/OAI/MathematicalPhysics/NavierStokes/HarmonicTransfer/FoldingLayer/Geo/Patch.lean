module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Vehicle

/-!
# Tools to patch the folds

Clipping to exact similarity and patching in site-dependent changes
while keeping covariance and pricing.
-/

open OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.FoldingLayer.Geo

open Analysis.AsymptoticField Meridian Pricing Long Set
open scoped FastNormed FastCol FastAv Topology

variable [Scale]

/-!
## Clipping triangular maps to a similarity

We edit the maps only inside small disks. First change their vertical
component to `a*v` near zero. Because its old derivative is larger than a,
the residual `old - a*v` is monotone along vertical lines; so we can
switch off this residual near zero while preserving monotonicity.
Then precompose with a horizontal edit of identity (constructed the same way).
The operation preserves oddness.

Some margins in the exponents (base = log N):
* The input price 400 gives a lower-Lipschitz reciprocal at price 2400.
* Thus subtracting slope a at price -2500 still leaves a map
  separating points at the 2400 price, by absorption. We put the cutoff
  at exponent -2600 in this residual coordinate: away from radius of
  exponent -100 in the input there can be no change.
* Inside a radius of exponent -3000 (strict, in Archimedean comparison)
  the switch is fully off, by 400 upper Lipschitz price.
* We charge 10000 for each vertical or horizontal edit.
-/

/-- Common dilation near the site after clipping. -/
abbrev sigma := (tab 2500)⁻¹

/-- Specification of clipping F to M. -/
structure Clipped (s : Set 𝓡) (F M : 𝓡 → Plane → Plane) : Prop
    extends Paid (tab 20000) s M where
  odd {t} : t ∈ s → Function.Odd (M t)
  inner {t} : t ∈ s → ∀ x, cmag x ≺ₐ (tab 20000)⁻¹ → M t x = sigma • x
  outer {t} : t ∈ s → ∀ x, (tab 100)⁻¹ ≼ₐ rad x → M t x = F t x

namespace Clip

/-- The switch depends on width (image horizontal coordinate) and residual. -/
def knob (x y : 𝓡) := cstep (tab 5200 * (x ^ 2 + y ^ 2) - 1)

/-- Vertical trim. -/
def trim (f : Plane → Plane) (a : 𝓡) (x : Plane) :=
  let w := u (f x)
  let e := v (f x) - a * v x
  point w (a * v x + e * knob w e)

/-- Clip a map with horizontal expansion β. -/
def cut (f : Plane → Plane) (β : 𝓡) (x : Plane) :=
  trim f sigma (-perp (trim _root_.id (sigma / β) (perp x)))

lemma trim_odd {f} (h : Function.Odd f) (a) : Function.Odd (trim f a) := by
  intro x
  have he (x y : 𝓡) : -x - -y = -(x - y) := by ring
  simp only [trim, h x, map_neg, mul_neg, he, knob, even_two.neg_pow, neg_mul,
    ← neg_add, point_neg]

lemma damp_mono (w) : Monotone (fun y => y * knob w y) := by
  intro y z h
  have ht : 0 ≤ tab 5200 := by ctrop
  have nn a : 0 ≤ knob w a := cstep_nonneg _
  have le {a b} (he : a ^ 2 ≤ b ^ 2) : knob w a ≤ knob w b :=
    monotone_cstep (sub_le_sub_right (mul_le_mul_of_nonneg_left (add_le_add le_rfl he) ht) _)
  rcases le_total 0 y with hy | hy
  · exact mul_le_mul h (le (pow_le_pow_left₀ hy h _)) (nn _) (hy.trans h)
  rcases le_total 0 z with hz | hz
  · exact (mul_nonpos_of_nonpos_of_nonneg hy (nn _)).trans (mul_nonneg hz (nn _))
  · have he : z ^ 2 ≤ y ^ 2 := sq_le_sq.mpr (by simpa [abs_of_nonpos, hy, hz])
    exact (mul_le_mul_of_nonneg_right h (nn y)).trans (mul_le_mul_of_nonpos_left (le he) hz)

open Filter in
lemma dv_lb {g : Plane → 𝓡} (hg : Regular g) {a} :
    (∀ x, a ≤ dv g x) ↔ ∀ w, Monotone (fun y => g (point w y) - a * y) := by
  constructor
  · intro h w y z hle
    obtain ⟨p, he⟩ := mvt_v hg w y z
    have k := mul_le_mul_of_nonneg_left (h p) (sub_nonneg.mpr hle)
    linear_combination k - he
  intro h
  suffices hr : ∀ w y, a ≤ dv g (point w y) by
    intro x; simpa using hr (u x) (v x)
  intro w y
  have hz : HasRegularDerivAlongAt y 1 (fun t => point w t) ev := by
    simpa [point] using
      (HasRegularDerivAlongAt.const (w • eu)).add
        ((HasRegularDerivAlongAt.id (x := y) (v := 1)).smul (HasRegularDerivAlongAt.const ev))
  have hc := hz.after _ hg.atPoint
  have hd : HasDerivAt (fun y => g (point w y)) (dv g (point w y)) y := by
    rw [dv, ← hc.eqn, dirDerivWithin_univ]
    exact hc.reg.diff.hasDerivAt
  rw [← sub_nonneg]
  exact col_deriv_nonneg (hd.sub (by simpa using (hasDerivAt_id' y).const_mul a))
    (eventually_mem_nhdsWithin.mono fun _ hz => h w (le_of_lt hz))

/-- Inputs to a vertical trim: an odd triangular map with controlled horizontal
expansion and price, and a vertical target slope a close in size to sigma. -/
structure Ready (s : Set 𝓡) (F : 𝓡 → Plane → Plane) (β a : 𝓡) : Prop
    extends Paid (tab 400) s F where
  tri {t} : t ∈ s → Tri β (F t)
  odd {t} : t ∈ s → Function.Odd (F t)
  beta_lo : 1 ≤ β
  beta_hi : β ≤ tab 10
  pos : 0 < a
  lo : (tab 2510)⁻¹ ≼ₐ a
  hi : a ≼ₐ sigma

variable {s : Set 𝓡} {F : 𝓡 → Plane → Plane} {β : 𝓡}

namespace Ready
variable {a : 𝓡} (h : Ready s F β a)
include h

lemma beta_pos : 0 < β := zero_lt_one.trans_le h.beta_lo

lemma program_trim : Program s (fun t => trim (F t) a) := by
  have hw := h.joint.clm u
  have hc : Program s (fun _ x => a * v x) :=
    (RegularOn.const a).mul (RegularOn.id.snd.clm v)
  have he := (h.joint.clm v).sub hc
  exact (hw.smul (.const _)).add ((hc.add (he.mul ((((RegularOn.const _).mul
    ((hw.pow 2).add (he.pow 2))).sub (.const _)).cstep))).smul (.const _))

variable {t : 𝓡}

lemma dv_trim (ht : t ∈ s) :
    ∀ x, a ≤ dv (fun y => v (trim (F t) a y)) x := by
  have hd x : a ≤ dv (fun y => v (F t y)) x := by
    rw [← mul_le_mul_iff_right₀ h.beta_pos,
      ← (h.tri ht).jac_formula (h.reg ht)]
    ctrop [h.beta_lo, h.beta_hi, h.hi, (h.fare ht x).pos, (h.fare ht x).fat]
  rw [dv_lb ((h.program_trim.regSlice ht).clm v)]
  intro w y z hy
  have hy' := (dv_lb ((h.reg ht).clm v)).mp hd w hy
  simp only [trim, v_point, h.tri ht _, u_point, add_sub_cancel_left]
  exact damp_mono _ hy'

lemma upper (ht : t ∈ s) (x) : cmag (F t x) ≼ₐ tab 400 * cmag x := by
  simpa [(h.odd ht).map_zero] using h.lip ht x 0

lemma inner (ht : t ∈ s) {x} (hx : cmag x ≺ₐ (tab 3000)⁻¹) :
    trim (F t) a x = point (β * u x) (a * v x) := by
  have e : knob (u (F t x)) (v (F t x) - a * v x) = 0 := by
    apply cstep_zero_of_nonpos
    rw [sub_nonpos]
    ptrop [hx, h.upper ht x, abs_u (F t x), abs_v (F t x), h.hi, abs_v x]
  simp only [trim, e, mul_zero, add_zero]
  rw [h.tri ht x]

variable [Band s]

/-- If F(x) could lie within switch range, low price of the inverse
forces x itself to be small. -/
lemma outer (ht : t ∈ s) {x} (hx : (tab 100)⁻¹ ≼ₐ rad x) :
    trim (F t) a x = F t x := by
  have hl := h.inv.lip ht (F t x) (F t 0)
  rw [h.undo_apply ht, h.undo_apply ht] at hl
  rw [(h.odd ht).map_zero, sub_zero, sub_zero] at hl
  have e : knob (u (F t x)) (v (F t x) - a * v x) = 1 := by
    apply cstep_one_of_one_le
    rw [le_sub_iff_add_le]
    ptrop [hx, hl, rad_uv (F t x), h.hi, abs_v x]
  simp only [trim, e, mul_one, add_sub_cancel, point_uv]

lemma toll (ht : t ∈ s) (x) :
    Toll (tab 10000)⁻¹ (trim (F t) a) x 1 := by
  rcases lt_or_ge 1 (rad x) with hx | hx
  · apply ((h.fare ht x).mono (by ctrop)).toll.congr
    filter_upwards [continuous_rad.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    exact h.outer ht (by ctrop [hy])
  let c := tab 400
  have hf : JetBill c⁻¹ (F t) x c :=
    ((h.fare ht x).toll.mono (by ctrop)).vjet (by ptrop [hx, h.upper ht x])
  have hi : JetBill c⁻¹ (fun y => y) x 1 :=
    .id (by ptrop [hx]) (coin_le (by ctrop))
  have hc : JetBill c⁻¹ (fun y => a * v y) x c :=
    ((VJet.const (A := 1) (by ptrop [h.hi])).mul (Asymptotic.VJet.axisV hi)).mono (by ctrop)
  have he := (Asymptotic.VJet.axisV hf).sub hc
  have hw := Asymptotic.VJet.axisU hf
  let d := (tab 8000)⁻¹
  have hd : d ≼ₐ c⁻¹ := by ctrop
  have hk : JetBill d (fun y => knob (u (F t y)) (v (F t y) - a * v y)) x 1 :=
    (Asymptotic.VJetOffset.save
      (((VJet.const (A := tab 5200) (by ptrop)).mul ((hw.pow 2).add (he.pow 2))).sub
      (.const (by ptrop))).offset hd (by ctrop)).cstep
  have ho : JetBill d (trim (F t) a) x c :=
    Asymptotic.VJet.packPoint (hw.mono_set (coin_le hd)) ((hc.mono_set (coin_le hd)).add
      (((he.mono_set (coin_le hd)).mul hk).mono (by ctrop)))
  exact Asymptotic.VJetOffset.save ho.offset (by ctrop) (by ctrop)

lemma paid : Paid (tab 10000) s (fun t => trim (F t) a) := by
  let G t := trim (F t) a
  have htri t (ht : t ∈ s) : Tri β (G t) := by
    intro x; simp [G, trim, h.tri ht x]
  have hg : Program s G := h.program_trim
  refine ⟨hg, fun {t} ht x => ?_⟩
  refine ⟨by ctrop, h.toll ht x, ?_, ?_⟩ <;>
    rw [(htri t ht).jac_formula (hg.regSlice ht)] <;>
    ctrop [h.beta_lo, h.dv_trim ht x, h.pos, h.lo]

end Ready

private lemma paid_perp : Paid 1 s (fun _ => perp) := by
  refine ⟨by unfold Program; fun_prop, fun _ x => ?_⟩
  have h (d) : fderiv 𝓡 perp x d = perp d := by
    rw [← dirDerivWithin_univ]
    exact (Asymptotic.CDAt.perp HasRegularDerivAlongAt.id).eqn
  have e : jac perp x = 1 := by simp [jac, h, wedge, perp]
  refine ⟨by ctrop, ?_, e.symm ▸ zero_lt_one, by ctrop [e]⟩
  have hi : Toll 1⁻¹ (fun y => y) x 1 := .id (coin_le (by ctrop))
  exact hi.snd.neg.prod hi.fst

lemma clipped [Band s]
    (hf : Paid (tab 400) s F)
    (ht : ∀ {t}, t ∈ s → Tri β (F t))
    (ho : ∀ {t}, t ∈ s → Function.Odd (F t))
    (hlo : 1 ≤ β) (hhi : β ≤ tab 10) :
    Clipped s F (fun t => cut (F t) β) := by
  have h : Ready s F β sigma :=
    ⟨hf, ht, ho, hlo, hhi, by ctrop, by ctrop, by ctrop⟩
  have hu : Ready s (fun _ => id) 1 (sigma / β) :=
    ⟨⟨RegularOn.id.snd, fun _ x => (Fare.identity x).mono (by ctrop)⟩,
      fun _ _ => (one_mul _).symm, fun _ _ => rfl,
      le_rfl, by ctrop, by ctrop [hlo], by ctrop [hlo, hhi], by ctrop [hlo]⟩
  let J (_ : 𝓡) x := -perp (trim id (sigma / β) (perp x))
  have hminus : Paid 1 s (fun _ x => -perp x) := by
    simpa using (paid_perp.chain (paid_perp.chain (paid_perp (s := s))))
  have hJ : Paid (tab 10000) s J :=
    (hminus.chain (hu.paid.chain paid_perp)).raise (by ctrop)
  have hodd {t} (ht : t ∈ s) : Function.Odd (J t) := by
    intro x; unfold J
    rw [perp_neg, trim_odd (hu.odd ht), perp_neg]
  refine ⟨(h.paid.chain hJ).raise (by ctrop), ?_, ?_, ?_⟩
  · intro t ht x
    change trim _ _ (J t (-x)) = _
    rw [hodd ht, trim_odd (h.odd ht)]
    rfl
  · intro t ht x hx
    have htiny : cmag (J t x) ≺ₐ (tab 3000)⁻¹ := by
      have hb := hJ.lip ht x 0
      rw [(hodd ht).map_zero, sub_zero, sub_zero] at hb
      ptrop [hb, hx]
    change trim _ _ (J t x) = _
    rw [h.inner ht htiny]
    unfold J
    rw [hu.inner ht (by ptrop [hx])]
    apply uv_ext <;> simp [u_perp, v_perp, ← mul_assoc, mul_div_cancel₀ _ h.beta_pos.ne']
  · intro t ht x hx
    rw [cut, hu.outer ht (by simpa)]
    rw [id_eq, perp_perp, neg_neg, h.outer ht hx]

end Clip

/-!
## Patching at the branch sites

Replace a diffeomorphism on small disks at all sites using local maps,
with exact covariance and costs. We use the same radius and same relative
replacement map at every lift of a given site. Periodization gives
joint regularity.
-/

def changeAt (p : Plane) (f g : Plane → Plane) (x : Plane) :=
  g x - recenter f p x

/-- Replace f locally (recentered at each site) by the corresponding g. -/
def patch (f : Plane → Plane) (g : Corner → Plane → Plane) (x : Plane) :=
  f x + pins Finset.univ (fun i => per (changeAt (post i) f (g i))) x

/-- Data at a step. -/
structure Patches (a : 𝓡) (r : Corner → 𝓡) (f : Plane → Plane)
    (g : Corner → Plane → Plane) : Prop where
  small (i) : r i < 1 / 4
  cov : Cov a f
  odd (i) : Function.Odd (g i)
  same (i) {x} (hx : r i ≤ rad x) : g i x = recenter f (post i) x

namespace Patches

variable {a : 𝓡} {r : Corner → 𝓡} {f : Plane → Plane} {g : Corner → Plane → Plane}
    (h : Patches a r f g) {i : Corner} {p x : Plane}

include h

lemma buttons : Buttons r (fun i => changeAt (post i) f (g i)) :=
  ⟨fun i => (h.small i).le, fun i _ hx => sub_eq_zero.mpr (h.same i hx)⟩

lemma exterior (hx : Away r x) : patch f g x = f x := by
  rw [patch, h.buttons.zero hx, add_zero]

lemma around (hp : Site i p) (hx : rad (x - p) < 1 / 4) :
    patch f g x = f p + g i (x - p) := by
  rw [patch, h.buttons.near (Finset.mem_univ _) hp hx, changeAt, ← h.cov.recenter_post hp,
    recenter, add_sub_cancel]
  abel

lemma near (hp : Site i p) (hx : rad x < 1 / 4) :
    patch f g (p + x) = f p + g i x := by
  simpa using h.around hp (x := p + x) (by simpa using hx)

lemma patch_cov : Cov a (patch f g) where
  power := h.cov.power
  odd x := by
    rw [patch, patch, neg_add, h.cov.odd]
    congr 1
    refine pins_odd (fun _ => per_periodic) (fun i => per_odd (fun y => ?_))
    rw [changeAt, changeAt, h.odd i, h.cov.recenter_odd (post_center i)]
    abel
  deck x _ hk := by
    rw [patch, patch, h.cov.deck _ hk, add_right_comm (f x) (expand _ _)]
    congr 2
    exact pins_deck (fun i => per_periodic) hk

lemma shift_back (hp : Site i p) (hx : r i ≤ rad (x - p)) :
    f p + g i (x - p) = f x := by
  rw [h.same _ hx, ← h.cov.recenter_post hp, recenter, add_sub_cancel, add_sub_cancel]

lemma around_germ (hp : Site i p) (hx : rad (x - p) < 1 / 4) :
    patch f g =ᶠ[𝓝 x] fun y => f p + g i (y - p) := by
  have hc : Continuous (fun y => rad (y - p)) :=
    continuous_rad.comp (continuous_id.sub continuous_const)
  exact (hc.continuousAt.eventually (gt_mem_nhds hx)).mono (fun _ => h.around hp)

lemma exterior_germ (hx : ∀ i p, Site i p → r i < rad (x - p)) :
    patch f g =ᶠ[𝓝 x] f :=
  (away_eventually hx).mono (fun _ => h.exterior)

lemma patch_fare {C} (hf : Fare C f x) (hg : ∀ i x, Fare C (g i) x) :
    Fare C (patch f g) x := by
  by_cases hx : ∃ i p, Site i p ∧ rad (x - p) < 1 / 4
  · obtain ⟨i, p, hp, hx⟩ := hx
    apply Fare.congr _ (h.around_germ hp hx)
    simpa [sub_eq_neg_add] using (Fare.translate (f p) _).comp
      ((hg i _).comp (Fare.translate (-p) x))
  push Not at hx
  exact hf.congr (h.exterior_germ (fun i p hp => (h.small i).trans_le (hx i p hp)))

lemma jac_near (hp : Site i p) (hx : rad x < 1 / 4) :
    jac (patch f g) (p + x) = jac (g i) x := by
  rw [jac_congr (h.around_germ hp (by simpa using hx))]
  unfold jac
  simp only [sub_eq_neg_add, fderiv_const_add, fderiv_comp_add_left]
  simp

end Patches

/-- Family patch data, including regularity and prices. -/
structure Patchwork (C : 𝓡) (s : Set 𝓡) (a : 𝓡) (r : Corner → 𝓡)
    (F : 𝓡 → Plane → Plane) (G : Corner → 𝓡 → Plane → Plane) : Prop where
  patches {t} : t ∈ s → Patches a r (F t) (fun i => G i t)
  base : Paid C s F
  pieces (i) : Paid C s (G i)

namespace Patchwork
variable {C : 𝓡} {s : Set 𝓡} {a : 𝓡} {r : Corner → 𝓡}
  {F : 𝓡 → Plane → Plane} {G : Corner → 𝓡 → Plane → Plane}
  (h : Patchwork C s a r F G)
include h

variable [Band s]

lemma program : Program s (fun t => patch (F t) (fun i => G i t)) := by
  unfold patch
  refine h.base.joint.add (program_pins
    (f := fun t i => per (changeAt (post i) (F t) (G i t))) (fun i => ?_))
  have h₁ : Program s (fun t => changeAt (post i) (F t) (G i t)) :=
    (h.pieces i).joint.sub (h.base.recenter (.const _)).joint
  exact h₁.periodize Band.good (fun _ ht => (h.patches ht).buttons.short i)

lemma paid : Paid C s (fun t => patch (F t) (fun i => G i t)) where
  joint := h.program
  fare ht x := (h.patches ht).patch_fare (h.base.fare ht x) (fun i => (h.pieces i).fare ht)

end Patchwork

end HarmonicTransfer.FoldingLayer.Geo

end

end OAI.MathematicalPhysics.NavierStokes
