module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Agenda
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Shield.CupMask
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.RoomLaw
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.MovingDomain.AwakeAPI
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.Press
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Enter

/-!
# Shield lighting criterion

Use the vanguard root for the directional prefix (sun), and just
a valuation comparison for the dwell (moon). In particular, on
support in the sun box, one **fixed** covector is required as
proxy via the colocated root, along the vertical disc. This avoids
a circularity with early color filing of reciprocals.

Criterion for `Shield.Guards.lit`.
-/

open OAI.Analysis.AsymptoticField GaugeSpace
open SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.FinalInsertion.Light

open PortEnvironment MovingDomain NonlinearStack DifferentialLayer SymbolAlgebra
open Analysis.AsymptoticField Cadence Set
open BufferedCylinder (Day Hall)
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

section
variable [Params] [BufferedCylinder.Day] [BufferedCylinder.Hall] [Act] [Encore]
variable [InsertionBounds] [Room]

abbrev Z := AsymptoticVector3 × Ang
def here : Set Z := Room.world.W ×ˢ univ
abbrev sun := Icc (t2.start nodeV) (t2.gate (nodeV + 1))
abbrev moon := Icc (t2.start nodeV) Era.rise

def basis (z : Z) (t) (k) :=
  (MovingDomain.frame InsertionBounds.base.Y (t, z.1)).adjugate.transpose *ᵥ k

def wind (z : Z) (h : 𝓡) : Z := (z.1 + h • asymptoticUnitVec 2, z.2)

/-- Along each masked label, the moon nonvanishing and size test;
on masked points of its wind neighborhood, the sun proxy test. -/
structure IfLit (mask : Z → Prop) (y : Z → 𝓡 → AsymptoticVector3) : Prop where
  low : ∀ z ∈ here, mask z → ∀ t ∈ moon, ∀ s ∈ moon,
    ‖s - t‖ ≤ Era.low → ‖y z s‖ = ‖y z t‖
  nz : ∀ z ∈ here, mask z → ∀ t ∈ moon, y z t ≠ 0
  proxy : ∀ z ∈ here, mask z →
    ∃ k ρ, ρ < 1 ∧
      ∀ h, ‖h‖ < Era.wind⁻¹ →
        let x := wind z h
        x ∈ here → mask x → ∀ t ∈ sun, ‖y x t - basis x t k‖ ≤ ρ * ‖basis x t k‖

abbrev star := Room.world.cameo InsertionBounds.spot

end

/-! ## Recovering sunlight from the original placement -/

section
variable [Params] [InsertionBounds] [Room] {dark : Bool}

omit [Params] [Room] in
lemma spot_mem : InsertionBounds.spot ∈ (desk false).stars := rfl

lemma stars_sun : (pantry false).stars = {star} := image_singleton

variable [Opened]

lemma star_box {s} (hs : s ∈ (pantry dark).stars) : s.box ⊆ Room.world.S := by
  rw [← (Opened.pantry_ok dark).dom]
  exact ((Opened.pantry_ok dark).epoch.fit hs).sub

private lemma star_lit {Y : Type} [AddCommGroup Y] [Module 𝓡 Y] {f : 𝓡 × AsymptoticVector3 → Y}
    (h : Lit InsertionBounds.spot f) :
    Lit star (fun p => f (p.1, p.2.1)) :=
  fun _ hz => h ((Opened.patch false).cameo_sub spot_mem hz).1

variable [AwakeAPI]

lemma inverse_lit (k) :
    Lit star (fun p => (clen (MovingDomain.frame InsertionBounds.base.Y (p.1, p.2.1) *ᵥ k))⁻¹) ∧
    Lit star (fun p => (clen (basis p.2 p.1 k))⁻¹) := by
  have s := spot_mem
  have c := Opened.climate false
  have a := c.ribbon.awake _ s
  have g := c.fit s
  have f := c.chart_glass.filed
  have v := fun p hp => c.move.vol p (g.sub hp)
  exact ⟨star_lit (a.inv_len_frame g f v k), star_lit (a.inv_len_cofactor g f v k)⟩

end

/-! ## Wind lines on the sunlight window -/

section
wvariable Room Settled
variable {p q : 𝓡 × 𝓡} {d : 𝓡}

lemma sunlight : Era.Sun star.color := Settled.sun

lemma star_axis : star.axis = (asymptoticUnitVec 2, 0) :=
  Prod.ext (show InsertionBounds.spot.axis = asymptoticUnitVec 2 by rw [Settled.spot]; rfl) rfl

lemma period : star.color.period = Light.sun := by
  rw [Color.period, sunlight.start, sunlight.stop]

lemma line (z : Z) (p : 𝓡 × 𝓡) (d : 𝓡) :
    star.line z d p = (p.1, wind z (p.2 * d)) := by
  rw [Sky.line, star_axis]
  simp [wind, Prod.ext_iff]

lemma wind_small (hp : ‖p.2‖ < 1) (hd : ‖d‖ < star.color.width) :
    ‖p.2 * d‖ < Era.wind⁻¹ := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hp.le).trans_lt (sunlight.width ▸ hd)

lemma line_rel (z : Z) (hp : ‖p.2‖ < 1) (hq : ‖q.2‖ < 1) (hd : ‖d‖ < star.color.width) :
    ∃ h, ‖h‖ < Era.wind⁻¹ ∧ wind (star.line z d p).2 h = (star.line z d q).2 := by
  refine ⟨q.2 * d - p.2 * d, ?_, ?_⟩
  · rw [← dist_eq_norm]
    refine (IsUltrametricDist.dist_triangle_max _ 0 _).trans_lt ?_
    rw [dist_zero_right, dist_zero_left]
    exact max_lt (wind_small hq hd) (wind_small hp hd)
  · rw [line, line]
    simp [wind, sub_smul]

end

/-!
## Masked illumination

Sun: to check `Glow` on a hue line, use the proxy from any
nonzero mask point there. Wherever the numerator can be nonzero,
the denominator is close (relative error less than one) to that
of the proxy, whose reciprocal length is illuminated as above.

Moon: check on a line with label fixed, using only the constant
valuation size to invert (dwell characterization).
-/

private lemma invert {c : Color} {r} (h : c.Dwell r)
    {d : 𝓡} (hd : ‖d‖ < c.width) {q : 𝓡 → 𝓡}
    (hq : Glow (c.hue hd) (fun p => q p.1)) (nz : ∀ t ∈ c.period, q t ≠ 0)
    (eq : ∀ t ∈ c.period, ∀ s ∈ c.period, ‖s - t‖ ≤ r → ‖q s‖ = ‖q t‖) :
    Glow (c.hue hd) (fun p => (q p.1)⁻¹) := by
  obtain ⟨n, l⟩ := (h.glow q hd).mp hq
  refine (h.glow _ hd).mpr ⟨n.inv nz, ?_⟩
  intro t a ha ht
  obtain ⟨_, b⟩ := l t a ha ht
  have e (z : 𝓡) (hz : ‖z‖ < 1) :=
    eq _ (ht 0 (by simp)) _ (ht z hz) (by
      rw [zero_mul, add_zero, add_sub_cancel_left, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg a) hz.le).trans ha)
  have g := b.disc.inv_of_norm_le fun z hz => (e z hz).le
  refine ⟨‖q (t + 0 * a)‖⁻¹, g.bdisc fun z hz => ?_⟩
  rw [norm_inv, e z hz]

wvariable Room Settled
variable {m : Z → Prop} {f : 𝓡 × Z → 𝓡} {y : 𝓡 × Z → AsymptoticVector3}
variable {dark : Bool}

abbrev lunar := Room.world.cameo (Era.moon InsertionBounds.moon)

lemma stars {s} (hs : s ∈ (pantry dark).stars) : s = star ∨ s = lunar := by
  obtain ⟨s, hs, rfl⟩ := hs
  cases dark
  · exact Or.inl (congrArg _ hs)
  rw [station_eq] at hs
  rcases hs with h | ⟨c, h, rfl⟩
  · exact Or.inl (congrArg _ (h.trans Settled.spot.symm))
  · change c ∈ some InsertionBounds.moon at h
    cases h
    exact Or.inr rfl

wvariable Opened

lemma IfLit.moon (hs : lunar ∈ (pantry dark).stars)
    (g : IfLit m (fun z t => y (t, z))) (hf : Lit lunar f)
    (hy : Lit lunar y) (hm : ∀ p ∈ Room.world.S, f p ≠ 0 → m p.2) :
    Lit lunar (fun p => f p * (y p ⬝ᵥ y p)⁻¹) := by
  have s : Era.Moon lunar.color := Settled.moon
  have i : lunar.color.period = Light.moon := by rw [Color.period, s.start, s.stop]
  simp only [Lit, Sky.line, show lunar.axis = 0 from rfl, smul_zero, add_zero] at hf hy ⊢
  intro z hz d hd
  by_cases a : m z
  · have lit := hy hz hd
    refine (hf hz hd).mul (invert s.dwell hd (q := fun t => y (t, z) ⬝ᵥ y (t, z))
      (lit.dot lit) ?_ ?_)
    · intro t ht
      simp [← sq_clen, g.nz z hz a t (i ▸ ht)]
    · intro t ht u hu h
      simp only [← sq_clen, norm_pow, norm_clen, g.low z hz a t (i ▸ ht) u (i ▸ hu) h]
  · refine (Glow.const 0).congr fun p hp => ?_
    exact mul_eq_zero_of_left (not_ne_iff.mp fun b => a (hm (p.1, z) (star_box hs ⟨hp.1, hz⟩) b)) _

variable [AwakeAPI]

lemma IfLit.sun (g : IfLit m (fun z t => y (t, z))) (hf : Lit star f)
    (hy : Lit star y) (hm : ∀ p ∈ Room.world.S, f p ≠ 0 → m p.2) :
    Lit star (fun p => f p * (y p ⬝ᵥ y p)⁻¹) := by
  intro z hz d hd
  let H := hueBox star.color.launch star.color.gate
  let j := star.line z d
  have hs : star ∈ (pantry false).stars := stars_sun.symm ▸ rfl
  have box := ((Opened.pantry_ok false).epoch.fit hs).stable.maps hz hd
  have mask : ∀ p ∈ H, f (j p) ≠ 0 → m (j p).2 :=
    fun _ hp => hm _ (star_box hs (box hp))
  by_cases e : ∀ p ∈ H, f (j p) = 0
  · refine (Glow.const 0).congr fun p hp => ?_
    exact mul_eq_zero_of_left (e p hp) _
  push Not at e
  obtain ⟨p, hp, p0⟩ := e
  obtain ⟨k, ρ, r, a⟩ := g.proxy _ (box hp).2 (mask p hp p0)
  let x : 𝓡 × Z → AsymptoticVector3 := fun q => basis q.2 q.1 k
  have hi : Lit star (fun q => (x q ⬝ᵥ x q)⁻¹) := by
    simpa only [inv_pow, sq_clen] using (inverse_lit k).2.pow 2
  refine (hf hz hd).dot_mask (hy hz hd) (hi hz hd) ⟨ρ, r, ?_⟩
  intro q hq q0
  obtain ⟨h, hh, w⟩ := line_rel z hp.2 hq.2 hd
  specialize a h hh
  rw [w] at a
  exact a (box hq).2 (mask q hq q0) _ (period ▸ (box hq).1)

/-- The color test for the shield guard. -/
lemma shield (dark) {mask χ K} :
    (pantry dark).Ready χ → DifferentialLayer.VPred (pantry dark).Ready K →
    (∀ p ∈ Room.world.S, χ (Room.world.here p) ≠ 0 → mask p.2) →
    IfLit mask (fun z t => Shield.atPt K (t, z)) →
      ∀ s ∈ (pantry dark).stars, Lit s (Shield.mu χ K) := by
  intro hr hv hm g s hs
  have f := hr.lit s hs
  have y : Lit s (Shield.atPt K) := Lit.pi fun j => (hv j).lit s hs
  rcases stars hs with rfl | rfl
  · exact g.sun f y hm
  · exact g.moon hs f y hm

end PressureFeedback.FinalInsertion.Light

end

end OAI.MathematicalPhysics.NavierStokes
