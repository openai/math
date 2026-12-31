module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Duct.FourthRaysDelivery
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Duct.Delivery.Transit -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Duct.ThirdLensDuctUse

-- internal

/-!
# Propagation in the duct: estimates and identities

Aperture bounds in clock and label derivatives separately.
Implementation: Delivery.Exact then Delivery.Transit.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Duct

set_option autoImplicit false

open ER Fourth Ep
open scoped Matrix Matrix.Norms.Elementwise

namespace Delivery

/-! ## Single-point estimates and WKB -/

variable [Epoch] {d : ℋ Duct} {g : ℋ TenF} {s : ℋ Frozen}
variable (h : Delivery d s g) {q : ℋ (X 4)}
include h

lemma det_pos (hq : Here d q) : Ev (0 < d.det q) := /-impl-/
  (h.perfect hq).mono fun hp => hp.pos

lemma flux_pos (hq : Here d q) : Ev (0 < d.flux g q) := /-impl-/
  (h.perfect hq).mono fun hp => hp.flux

lemma bulk_neg (hq : Here d q) : Ev (d.bulk g q < 0) := /-impl-/
  (h.clear.sound hq).works.mono fun hw => bulk_negative hw

lemma det_mag (hq : Here d q) : K.Mag 0 (d.det q) := /-impl-/
  det_mag' (h.clear.sound hq)

lemma flux_mag (hq : Here d q) : K.Mag 0 (d.flux g q) := /-impl-/
  flux_mag' (h.clear.sound hq)

lemma bulk_mag (hq : Here d q) : K.Mag 0 (d.bulk g q) := /-impl-/
  bulk_mag' (h.clear.sound hq)

/-- Exact transport operator after conjugation by the carrier. -/
lemma wkb (hq : Here d q) (k : Shape) :
    Ev (∀ (B : X 4 → k.Idx → ℂ) (m : ℝ), CAt 2 B (d.emb q) →
      let x := d.emb q
      let w := fun z => Complex.exp (Complex.I * m * d.phase z)
      let L := fun A => pds [0, 0] A x - (k.wave s g x).acc A x
      L (fun z => w z • B z) = w x • (L B +
        (Complex.I * m * d.bulk g q) •
          (pd 0 (B ∘ d.emb) q - (d.gen k s g q).map Complex.ofReal *ᵥ B x))) := /-impl-/ by
  have z := h.clear.sound hq
  evt [z.works, z.back 1 le_top, z.emb 1 le_top, z.phase_drift.uc 2 le_top] with hw hb he hp
  exact wkb_point hw k s (hb.differentiableAt (by decide)) (he.differentiableAt (by decide)) hp

section
variable (hq : Here d q) {t y : ℝ} (hy : 0.81 * a ≤ y) (ht : y ≤ t)
  (hS : Sound d (tensor g) q t y)
include hq hy ht hS

-- Uniform hypotheses for all single-point estimates.

section
set_option linter.unusedSectionVars false

lemma det_sym : K.g.Sym ⊤ d.det q (cap t y) 1 := /-impl-/
  det_sym' hS

lemma flux_sym : K.g.Sym ⊤ (d.flux g) q (cap t y) 1 := /-impl-/
  flux_sym' hS

lemma bulk_sym : K.g.Sym ⊤ (d.bulk g) q (cap t y) 1 := /-impl-/
  h.bulk_sym' hq hS
end

lemma aux_sym : K.g.Sym ⊤ (s.a ∘ d.emb) q (cap t y) 1 := /-impl-/
  h.aux_sym' hq hS hy ht

lemma f_sym : K.g.Sym ⊤ (s.f ∘ d.emb) q (cap t y) 1 := /-impl-/
  h.f_sym' hq hS hy ht

/-- Generator may cost one full clock derivative already in size. -/
lemma gen_sym (k : Shape) : K.g.Sym ⊤ (d.gen k s g) q (cap t y) (K.val ^ t) := /-impl-/
  h.gen_sym' hq hS hy ht k

end

/-! ## Transport identities and qualitative regularity -/

variable {u v : ℋ ℝ} {x : ℋ (X 3)} (hu : Here d (X.cons u x)) (hv : Here d (X.cons v x))
include hu

lemma prop_self (k : Shape) :
    Ev (d.prop k s g u u x = 1) := /-impl-/
  (h.perfect hu).mono fun hp => hp.prop_self k

include hv

lemma prop_mul {w : ℋ ℝ} (hw : Here d (X.cons w x)) (k : Shape) :
    Ev (d.prop k s g v w x * d.prop k s g u v x = d.prop k s g u w x) := /-impl-/
  (h.transit k).mul hu hv hw

/-- Thus columns solve the amplitude transport equation in `wkb`. -/
lemma prop_deriv (k : Shape) :
    Ev (HasDerivAt (fun b => d.prop k s g u b x)
      (d.gen k s g (X.cons v x) * d.prop k s g u v x) v) := /-impl-/
  (h.window hu hv).mono fun w => w.prop_deriv k

lemma prop_deriv_start (k : Shape) :
    Ev (HasDerivAt (fun b => d.prop k s g b v x)
      (-(d.prop k s g u v x * d.gen k s g (X.cons u x))) u) := /-impl-/
  (h.transit k).deriv_start hu hv

/-- Propagation on the two subsidiary layers by intertwining,
on TT by parallel transport with scalar gain. -/
lemma flag :
    Ev (let p := d.emb (X.cons u x)
        let r := d.emb (X.cons v x)
        Action.Flag (g p) (g r) (d.cov p) (d.cov r) (d.parallel g u v x)
          (d.gain g u v x) (d.prop .red s g u v x) (d.prop .c s g u v x) (d.prop .x s g u v x)) := /-impl-/
  (h.window hu hv).mono fun w => w.flag

lemma gain_pos : Ev (0 < d.gain g u v x) := /-impl-/
  (h.window hu hv).mono fun w => w.gain_pos

/-- Gain has expected exponential order up to subpowers. -/
lemma gain_mag : K.Mag 0 (d.gain g u v x * Real.exp (u - v)) := /-impl-/
  gain_mag' (h.clear.sound hu) (h.clear.sound hv) h hu hv

lemma prop_uc (k : Shape) :
    UCAt ⊤ (fun p : ℝ × ℝ × X 3 => d.prop k s g p.1 p.2.1 p.2.2) (u, v, x) := /-impl-/
  (h.transit k).uc hu hv

/-! ## Differentiated estimates -/

variable {t₁ t₂ t y : ℝ} (hy : 0.81 * a ≤ y)
include hy

lemma gain_sym (h₁ : y ≤ t₁) (h₂ : y ≤ t₂)
    (hu' : Sound d (tensor g) (X.cons u x) t₁ y)
    (hv' : Sound d (tensor g) (X.cons v x) t₂ y) :
    K.g.Sym ⊤ (fun p => d.gain g p.1 p.2.1 p.2.2)
      (u, v, x) (rates t₁ t₂ y) (Real.exp (v - u)) := /-impl-/ by
  simp_rw [rates_eq]
  exact gain_sym' hu' hv' h hu hv
    ((mul_pos (by norm_num) apos).le.trans hy) h₁ h₂

variable (ht : y ≤ t)
include ht

section

variable (hc : Clear d (tensor g) t y) (hR : K.Lo (-y) d.radius)
  (hf : ∃ C : ℝ, Ev (u ≤ v + C))
include hc hR hf

/-- Main differentiated transmission through many lenses.
Forward or bounded-length backward.

* Sharp label cost `K^y` as in the clear aperture.
* Along the duct the clock cost is `K^t`; on top of the scale gain we pay
  two such factors on the reduced system. On the two subsidiary systems
  we have exponential decay. See `size`.
* On endpoint derivatives we can even use cheaper local clock costs
  (`K^t₁`, `K^t₂`) if available (e.g., at a gate). -/

lemma prop_sym (h₁ : y ≤ t₁) (h₂ : y ≤ t₂)
    (hu' : Sound d (tensor g) (X.cons u x) t₁ y)
    (hv' : Sound d (tensor g) (X.cons v x) t₂ y) (k : Shape) :
    K.g.Sym ⊤ (fun p => d.prop k s g p.1 p.2.1 p.2.2)
      (u, v, x) (rates t₁ t₂ y) (size k t u v) := /-impl-/ by
  have H : Wide d s g t y := ⟨h, hy, ht, hR, hc⟩
  have L : Leg d u v x := ⟨hu, hv, hf⟩
  exact H.reduce L (H.label_estimate L) h₁ h₂ hu' hv' k

lemma prop_sym_all (k : Shape) :
    K.g.Sym ⊤ (fun p => d.prop k s g p.1 p.2.1 p.2.2)
      (u, v, x) (rates t t y) (size k t u v) := /-impl-/ by
  exact h.prop_sym hu hv hy ht hc hR hf ht ht (hc.sound hu) (hc.sound hv) k

end

variable (hs : ∀ r : ℋ ℝ, Ev (r ∈ Set.uIcc u v) → Sound d (tensor g) (X.cons r x) t y)
  (hd : ¬ K.Lo (-t) (v - u))
include hs hd

/-- Short estimates (when length power-finer than inverse clock cost):
no initial loss; good costs needed only on this interval. -/
lemma prop_sym_short (k : Shape) :
    K.g.Sym ⊤ (fun p => d.prop k s g p.1 p.2.1 p.2.2)
      (u, v, x) (rates t t y) 1 := /-impl-/ by
  simp_rw [rates_eq]
  exact h.short hu hv hy ht hs hd k

end Delivery

/-! ## Covariance under period shifts -/

variable (d : Duct) {t : ℝ} {s : Frozen} {g : TenF}
  (hg : ∀ x, g (x + X.cons t 0) = g x) (hs : ∀ x, s.a (x + X.cons t 0) = s.a x)

include hg
lemma bulk_shift (q : X 4) :
    (d.shift t).bulk g (q + X.cons t 0) = d.bulk g q := /-impl-/
  Delivery.bulk_shift d hg q

include hs
lemma gen_shift (k : Shape) (q : X 4) :
    (d.shift t).gen k s g (q + X.cons t 0) = d.gen k s g q := /-impl-/
  Delivery.gen_shift d hg hs k q

lemma prop_shift (k : Shape) (u v : ℝ) (x : X 3) :
    (d.shift t).prop k s g (u+t) (v+t) x = d.prop k s g u v x := /-impl-/
  Delivery.prop_shift d hg hs k u v x

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Duct
