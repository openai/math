module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge.Red
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge.EngineAPI

/-!
# Interface: crossing the redshift rectangle
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge

set_option autoImplicit false
noncomputable section

open SmoothBranching

open Filter Set
open scoped Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open AP

namespace Red

def range := Ioo (2.9 : ℝ) 3.1

/-- Pointwise conditions on the AP model needed for radial outgoing fronts.
Here x is the adapted radial coordinate 3−U. -/
def Model (m L : ℝ) (s : Pt → State) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ range, ∀ u : Q, u ≠ 0 →
    let z := ((t,x⁻¹),u)
    let Y := (s z).Y x⁻¹ L
    let Z := (s z).Z x⁻¹
    ContDiffAt ℝ 3 s z ∧
    (s z).Good x⁻¹ L ∧
    Y 1 = 0 ∧ Y 2 = 0 ∧ Z 3 = 0 ∧
    L * x^2 * (Y 3).re = (3-x)^2 / (2*m - t*(3-x))

end Red

class RedAPI : Prop where
  radius_cd {m : ℝ} (hm : m ∈ Red.masses) {β : ℝ} (hb : β ∈ Red.params) :
    ContDiffAt ℝ ∞ (Red.radius m) β
  radius_zero {m : ℝ} (hm : m ∈ Red.masses) :
    Red.radius m 0 = 2

  exact_red {m L : ℝ} {s : Pt → State}
    (hm : m ∈ Red.masses) (hs : Red.Model m L s) {β : ℝ} (hb : β ∈ Red.params) :
      let H := engine 1 (fun _ => L) s
      let f := Front.round (3 - Red.initial m β)
      H.Cross 0 f 1 ∧
      ∀ t ∈ Icc (0:ℝ) 1,
        |Red.U m β t| < 0.01 ∧ H.advance 0 f t = .round (3 - Red.U m β t)

  stable {P ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {p : P} {l : Filter ι}
    {k : ℕ∞ω} (h2 : 2 ≤ k) (hk : k ≤ ∞)
    {m L : ℝ} {s : Pt → State}
    (hm : m ∈ Red.masses) (hs : Red.Model m L s)
    {β : P → ℝ} (hb : ∀ᶠ q in 𝓝 p, β q ∈ Red.params)
    {Li : ι → P → Pt → ℝ} {si : ι → P → Pt → State}
    (hc : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ Red.range, ∀ u : Q, u ≠ 0 →
      let z := ((t,x⁻¹),u)
      TendsCAt (k+1) l (fun i => Function.uncurry (Li i)) (fun _ => L) (p,z) ∧
      TendsCAt (k+1) l (fun i => Function.uncurry (si i)) (fun y => s y.2) (p,z))
    {F : ι → P → Front}
    (hf : Front.Tends k l F (fun q => .round (3 - Red.initial m (β q))) p) :
      let H i q := engine 1 (Li i q) (si i q)
      (∀ᶠ z in l ×ˢ 𝓝 p,
        let f := F z.1 z.2
        let G := H z.1 z.2
        f.OnSphere →
          G.Cross 0 f 1 ∧ G.Clear 0 f 1 {w | w.2.2.1 ∈ Red.range}) ∧
      Front.Tends k l (fun i q => (H i q).advance 0 (F i q) 1)
        (fun q => .round (3 - Red.U m (β q) 1)) p

  /-- Change of radial affine parameter and time. -/
  gauge {H H' : Ham} {s t s' t' : ℝ} {f : Front}
    (h : H.Cross s f t)
    {D : Set ℝ} (ho : IsOpen D)
    (hc : H.Clear s f t {w | w.2.2.1 ∈ D})
    (T a b : ℝ → ℝ) (hT : T s' = s)
    (hd : ∀ v ∈ uIcc s' t',
      T v ∈ uIcc s t ∧ b v ≠ 0 ∧
      DifferentiableAt ℝ T v ∧ DifferentiableAt ℝ a v ∧ DifferentiableAt ℝ b v)
    (he : ∀ v ∈ uIcc s' t', ∀ n : V 3, n ≠ 0 → ∀ x ∈ D, ∀ p : V 3,
      let z := (v,n,a v + b v * x, b v • p)
      ContDiffAt ℝ 3 H'.val z ∧
      H' z = deriv a v + deriv b v * x + b v * deriv T v * H (T v,n,x,p)) :
      let f' := f.affine (a s') (b s')
      H'.Cross s' f' t' ∧
      ∀ v ∈ uIcc s' t',
        H'.advance s' f' v = (H.advance s f (T v)).affine (a v) (b v)

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge
