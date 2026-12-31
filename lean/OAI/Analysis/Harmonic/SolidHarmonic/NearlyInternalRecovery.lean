module

public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalCalculus
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalPotential

/-! # Expansion by harmonic velocity jets: interface in nearly-internal calculus

Incoming: Taylor expansion for a vacuum (harmonic potential) field.
Outgoing: exterior expansion for a global decay field with bounded
vorticity support (e.g. velocity induced by a compact solenoidal source).

Each reading recovers coefficients independent of reading radius.
On sharp separation of radii, there's also a power-law remainder.
-/

open OAI.Analysis.NormEstimates OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus

namespace OAI.Analysis.Harmonic

@[expose] public noncomputable section

namespace SolidHarmonic

open AsymptoticField Bornology Filter Set VJet
open scoped Topology FastNormed FastVector FastRealJet FastCol FastVJet

/-! ## Incoming -/

namespace VJet

variable [Scale]

/-- Used on open sets. -/
structure Vacuum (v : AsymptoticVector3 → AsymptoticVector3) (U : Set AsymptoticVector3) : Prop where
  regOn : RegularOn v U
  cdiv : ∀ x ∈ U, cdiv univ v x = 0
  ccurl : ∀ x ∈ U, ccurl univ v x = 0

/-- Open Euclidean ball for integration; not the same as a metric ball. -/
def eball (r : 𝓡) : Set AsymptoticVector3 := {x | clen x < r}

end VJet

class HarmColRecovery : Prop where
  represents_iteratedPartialDeriv_ceval [Scale] {d} {j' : ℕ → VJet d}
    {j : Col (VJet d)} {x' : ℕ → R3} {x : AsymptoticVector3}
      (hj : Represents j' j) (hx : VRep x' x) (is) :
    VRep (fun n => iteratedPartialDeriv is (j' n).eval (x' n))
      (cds univ (is.map asymptoticUnitVec) (ceval j) x)
  ext_cds [Scale] {d} {j k : Col (VJet d)}
      (h : ∀ vs : List AsymptoticVector3, vs.length ≤ d →
        cds univ vs (ceval j) 0 = cds univ vs (ceval k) 0) :
    j = k

  cds_cin [Scale] (d) {r} (hr : 0 < r) {v} (hv : Vacuum v (eball r)) (s)
      {vs : List AsymptoticVector3} (hk : vs.length ≤ d) :
    cds univ vs (ceval (cin d r s v)) 0 =
      cds univ vs (fun x => v (s • x)) 0
  cin_ceval [Scale] {d} (j : Col (VJet d)) (e) {r} (hr : 0 < r) (s) :
    cin e r s (ceval j) = cscale s (ccut e j)
  cin_tail [Scale] (d) {r} (hr : 0 < r) {v} (hv : Vacuum v (eball r))
      {A : ℝ} (hb : ∀ x ∈ eball r, ‖v x‖ ≤ A)
      {a : ℝ} (h₁ : a < ‖r‖) {x} (hx : ‖x‖ ≤ a) :
    JetBound {y | ‖y‖ ≤ a} (fun y => v y - ceval (cin d r 1 v) y) x
      (A * (a / ‖r‖) ^ (d + 1))

namespace VJet

export HarmColRecovery (represents_iteratedPartialDeriv_ceval ext_cds cds_cin cin_ceval cin_tail)

variable [Scale] [HarmColRecovery]

theorem ceval_injective (d) : Function.Injective (ceval (d := d)) :=
  fun _ _ h => ext_cds fun _ _ => by rw [h]

theorem cds_cin_one (d) {r} (hr : 0 < r) {v} (hv : Vacuum v (eball r))
    {vs : List AsymptoticVector3} (hk : vs.length ≤ d) :
    cds univ vs (ceval (cin d r 1 v)) 0 = cds univ vs v 0 := by
  simpa only [one_smul] using cds_cin d hr hv 1 hk

theorem cin_indep (d) {r t} (hr : 0 < r) (ht : 0 < t) {v}
    (h : Vacuum v (eball r)) (h' : Vacuum v (eball t)) (s) :
    cin d r s v = cin d t s v := by
  apply ext_cds
  intro vs hv
  rw [cds_cin d hr h s hv, cds_cin d ht h' s hv]

end VJet

/-! ## Outgoing -/

namespace VJet

variable [Scale]

structure Outgoing (v : AsymptoticVector3 → AsymptoticVector3) (r : 𝓡) : Prop where
  reg : Regular v
  div : cdiv univ v = 0
  curl : ∀ x, r < clen x → ccurl univ v x = 0
  decay : Tendsto v (cobounded AsymptoticVector3) (𝓝 0)

theorem Outgoing.mono {r R v} (h : Outgoing v r) (hr : r ≤ R) : Outgoing v R :=
  ⟨h.reg, h.div, fun x hx => h.curl x (hr.trans_lt hx), h.decay⟩

theorem cout_rescale [ColShiftAlgebra] (d) (r s v) :
    cout d r s v = cscaleOut s (cout d r 1 v) := by
  rw [cout, cout, cscaleOut_cscaleOut, one_div, div_eq_inv_mul]

theorem cout_scale (d) (r s) (v : AsymptoticVector3 → AsymptoticVector3) {n : 𝓡} (hn : n ≠ 0) :
    cout d r s (fun x => v (n • x)) = cout d (n * r) (n * s) v := by
  simp only [cout, mul_div_mul_left _ _ hn, smul_smul]

end VJet

class HarmColOutgoing : Prop where
  outgoing_cBs [Scale] {r} {f : AsymptoticVector3 → AsymptoticVector3} (hf : Regular f)
      (hs : ∀ x, r < clen x → f x = 0) (hd : cdiv univ f = 0) : Outgoing (NearlyInternal.cBs f) r

  cout_indep [Scale] (d) {r R} (hr : 0 < r) {v} (hv : Outgoing v r) (hR : r ≤ R) (s) :
    cout d R s v = cout d r s v

  cout_shift [Scale] (d) {r R} (hr : 0 < r) {v} (hv : Outgoing v r) {p} (hR : clen p + r ≤ R) :
    cout d R 1 (fun x => v (p + x)) = ctranslateOut p (cout d r 1 v)

  cout_tail [Scale] (d) {r} (hr : 0 < r) {v} (hv : Outgoing v r)
      {A : ℝ} (hb : ∀ y, ‖y‖ = ‖r‖ → ‖v y‖ ≤ A)
      {x} (hx : ‖r‖ < ‖x‖) :
    JetBound {z | ‖z‖ ≤ ‖x‖} (fun y => v y - couter (cout d r 1 v) y) x
      (A * (‖r‖ / ‖x‖) ^ (d + 4))

  cout_couter [Scale] {d} (j : Col (VJet d)) (e) {r} (hr : 0 < r) (s) :
    cout e r s (couter j) = cscaleOut s (ccut e j)

  cout_couter_shift [Scale] {d} (j : Col (VJet d)) (e) {p r} (hr : clen p < r) :
    cout e r 1 (fun x => couter j (p + x)) = ctranslateOut p (ccut e j)

  ctranslateOut_tail [Scale] {d} (j : Col (VJet d)) {p} (hp : ‖p‖ < 1) {x} (hx : 1 < ‖x‖) :
    JetBound {z | ‖z‖ ≤ ‖x‖} (fun y => couter j (p + y) - couter (ctranslateOut p j) y) x
      (‖j‖ * ‖x‖⁻¹ ^ (d + 4))

namespace VJet

export HarmColOutgoing (outgoing_cBs cout_indep cout_shift cout_tail
  cout_couter cout_couter_shift ctranslateOut_tail)

end VJet

end SolidHarmonic

end

end OAI.Analysis.Harmonic
