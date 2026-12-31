module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.GraphPreparation
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Envelope
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.PrescribingOutputHorizontalCurl

/-! # Signed area

Static encoding for a given layout, and trace at the end of fast
winding. Paper I §42.

The trace uses estimates through two derivatives for the region of the
actual state. Initial accuracy at release suffices **in value** relative
to proxies. There are no spectral assumptions here.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LayerGeneration

open Set VortexLayer
open scoped FastVector ContDiff

/-! ## The message of the target -/

private lemma half {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {j : ℕ} {r σ A : ℝ} {f g : E → ℂ}
    (hf : JetBoundOn j σ r f univ A) (hg : JetBoundOn j σ r g univ A) :
    JetBoundOn j σ r (fun x => (2 : ℝ)⁻¹ • (f x - g x)) univ A :=
  ((hf.sub hg).const_smul _).weaken (by norm_num; exact le_of_eq (by ring))

lemma TargetOK.tangent {s : Scan} {p P Λ k}
    (h : ∀ u : ℝ, |u| ≤ 1 → TargetOK p P Λ k (s.pt u).f) :
    TargetOK p P Λ k s.tan.f := by
  let f := (s.pt 1).f
  let g := (s.pt (-1)).f
  have hf : TargetOK p P Λ k f := h 1 (by simp)
  have hg : TargetOK p P Λ k g := h (-1) (by simp)
  have : s.tan.f = (2 : ℝ)⁻¹ • (f - g) := by simp only [f, g, Scan.pt]; module
  rw [this]
  exact {
    horiz a ha z j := half (hf.horiz a ha z j) (hg.horiz a ha z j)
    mixed a ha := half (hf.mixed a ha) (hg.mixed a ha)
    per a ha x := by simp only [Pi.smul_apply, Pi.sub_apply, hf.per a ha x, hg.per a ha x]
    conj a ha x := by rw [Pi.smul_apply]; simp [hf.conj a ha, hg.conj a ha]
    smooth a ha := ((hf.smooth a ha).sub (hg.smooth a ha)).const_smul (2 : ℝ)⁻¹
    support a ha x hn := by
      by_cases hx : f a x = 0
      · exact hg.support a ha x (fun hy => hn (by simp [hx, hy]))
      · exact hf.support a ha x hx
  }

/-- At the fast-stage endpoint, a vertical-integral accuracy test.
Used also with first variations. -/
def Reported (p : TierBudgets) (raw expect : R3 → R3) (loci : Set R3) : Prop :=
  ∀ x ∈ loci, ∀ h ∈ Icc 0 p.V⁻¹,
    ‖∫ t in 0..h, (raw (x + t • ez) - expect (x + t • ez))‖ ≤
      p.D ^ (0.4 : ℝ) * h + p.V ^ (-1.25 : ℝ)

/-- An envelope estimate used also in U (with looser `mixed` allowance
than T). -/
abbrev Letters (p : TierBudgets) (k : ℕ) (Λ : Carriers) (f : Target) (mixed : ℝ) : Prop :=
  Target.Bounds f Λ 2 p.κ p.P (p.Λ ^ (0.5 : ℝ)) (high k) mixed

/-- Vertical step allowed in the envelope transfer. -/
def Soft (p : TierBudgets) (d mixed : ℝ) : Prop :=
  0 < d ∧ 1 ≤ mixed ∧ d * mixed * p.Λ ≤ 1

/-- Estimates on the message and the profile of envelopes, including
spectral proxy on local boxes. -/
def Spell (k : ℕ) (p : TierBudgets) : Prop :=
  ∀ {Λ : Carriers} {f d mixed}, Palette p Λ → Letters p k Λ f mixed → Soft p d mixed →
    Envelope.Delivery (high k - 3) p.κ (p.Λ ^ (0.5 : ℝ))
      (p.tierBudget 159999) (p.tierBudget 171000) d Λ f

theorem spell (k : ℕ) : ∀ᶠ p in funded, Spell k p := by
  obtain ⟨C, post⟩ := Envelope.postage (high k - 3) le_rfl
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp post
  filter_upwards [pennies B, steep (C * 10000), steep C] with p large roof power
  intro Λ f d mixed hc hf hs
  have band := roof 159999 160000 (by decide)
  rw [Real.rpow_mul (p.pos _).le, Real.rpow_natCast] at band
  have sep := power 170000 170001 (by decide)
  rw [Real.rpow_natCast] at sep
  unfold Letters at hf
  rw [← Nat.sub_add_cancel (show 3 ≤ high k by unfold high; omega)] at hf
  obtain ⟨hd, hm, hs⟩ := hs
  exact hB _ (by payfund [large]) (p.pos _) (by payfund []) (by payfund []) (p.pos _)
    (by payfund [band, pow_nonneg (p.pos 159999).le C])
    (by rw [← pow_mul, mul_comm, pow_mul]; payfund [sep, pow_nonneg (p.pos 170000).le C])
    hc (Nat.ceil_pos.mpr (p.pos _)) hf hd hm (by payfund [hd, hm, hs])

namespace Area

open Phys Z

/-! ## Static programs -/

/-- Derived target envelopes in U. They carry the T message, with extra
payload only on wing labels. -/
structure Lifted (d : Rigging) (k : ℕ) (Λ : Carriers) (f up : Target) : Prop where
  letters : Letters d.p k Λ up (d.p.tierBudget 221000)
  per (a : ℝ) : a ∈ Λ.base → Function.Periodic (up a) (d.U.per • ez)
  smooth (a : ℝ) : a ∈ Λ.base → ContDiff ℝ ∞ (up a)
  support (a : ℝ) : a ∈ Λ.base → ∀ x, up a x ≠ 0 →
    (∃ y, d.n.T.hot y = 1 ∧ d.U.Rel (d.bind y) x) ∨ d.wingBase.hot x = 1
  agrees (x) : x ∈ d.T.dom →
    letter (profile Λ up) (d.bind x) = letter (profile Λ f) x

/-- Cartesian release cell point under a flat label. -/
def tile (d : Rigging) (x : R3) : R3 := d.h⁻¹ • d.U.F release x

/-- Value predicted by the signed area mechanism in flat units. -/
def ink (d : Rigging) (Δ : R3 → ℝ) (L : R3 → R3) (x : R3) : R3 :=
  (d.p.a * d.q * Δ x) • L (tile d x)

/-- Static calibration. Here `L` is the letter of the horizontal curl
request, in Cartesian cell lengths. Integrate the signed area prediction
vertically to recover the letter in U. -/
structure Painted (d : Rigging) (k : ℕ) (Λ : Carriers)
    (Δ : R3 → ℝ) (f up : Target) (L : R3 → R3) : Prop
    extends Lifted d k Λ f up where
  jet : JetBoundOn 1 1 1 L univ 1
  calibrate (x : R3) (h : ℝ) (hh : h ∈ Icc 0 d.p.V⁻¹)
      (in_body : ∀ t ∈ Icc 0 h, x + t • ez ∈ d.U.dom) :
    ‖∫ t in 0..h, (ink d Δ L (x + t • ez) - letter (profile Λ up) (x + t • ez))‖ ≤
      d.p.D * h + d.p.V ^ (-1.27 : ℝ)

/-- Programs: from T target, make a U target, and also
envelopes for horizontal curl request. -/
structure Scheme where
  up : Target →ₗ[ℝ] Target
  req : Target →ₗ[ℝ] Target

structure Scheme.Good (g : Scheme) (d : Rigging) (k : ℕ) (Λ : Carriers)
    (r : Ripple) (K : Set R3) : Prop where
  request (f : Target) : TargetOK d.p d.plan Λ k f →
    Purify.RequestOK d.p d.port K Λ.base (g.req f)
  paint (f : Target) : TargetOK d.p d.plan Λ k f →
    Painted d k Λ (r.area d) f (g.up f) (letter (Purify.signal Λ.base (g.req f)))

/-! ## Propagation -/

/-- Needed estimate from the spectral argument, through variation. -/
def Span (d : Rigging) (u : ℝ) (f : Tape) : Prop :=
  ∀ t ∈ Icc release d.g, ∀ i : Eye, DJetOn 2 (depth d t)
    (i.state d.p f.fastU u t) (Part.U.hearth d 0.60) (d.p.T ^ (0.01 : ℝ))

/-- Signed area trace through variation. Uses slow plots at the boundary
for flat-label normalization. -/
structure Trace (d : Rigging) (Λ : Carriers) (g : Scheme)
    (s : Scan) (u : ℝ) (f : Tape) : Prop where
  U (i : Eye) : Reported d.p (select ∘ i.state d.p f.slowU u d.g)
    (letter (profile Λ (g.up (i.mail d.p s u)))) (Part.U.hearth d 0.61)
  T (i : Eye) : Reported d.p (select ∘ i.state d.p f.slowT u d.g)
    (letter (profile Λ (i.mail d.p s u))) (Part.T.hearth d 0.61)

end Area

/-! ## Room geometry -/

/-- Separation, used both in T and U. -/
lemma Flat.room_gap (c : Flat) {x y : R3} (hx : x ∈ c.room false) (hy : y ∈ c.room true) :
    2 ≤ |c.w⁻¹| * dist (hor x) (hor y) := by
  have h : 2 ≤ hor (c.model y - c.model x) 0 := by
    have lo : -1 ≤ c.model y 0 - 4 := (abs_le.mp hy.1).1
    have hi : c.model x 0 - 0 ≤ 1 := (abs_le.mp hx.1).2
    change 2 ≤ c.model y 0 - c.model x 0
    linarith
  have le : 2 ≤ ‖hor (c.model y - c.model x)‖ :=
    h.trans ((le_abs_self _).trans (PiLp.norm_apply_le (hor _) 0))
  rwa [← map_sub, model, hor_zoom, norm_smul, map_sub, ← dist_eq_norm,
    dist_comm, Real.norm_eq_abs] at le

end VorticityPreparation.LayerGeneration

end

end OAI.MathematicalPhysics.NavierStokes
