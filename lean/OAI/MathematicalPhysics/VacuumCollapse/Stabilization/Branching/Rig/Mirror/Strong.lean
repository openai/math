module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.IVRenderCut
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Mirror.Stage
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.RigNPolygonDance
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigNStrongDial
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.CorePlacement
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Flight.Payload
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Mirror

/-!
# Strong stage

Challenge at the first placement (Nb, Xl). We are given a background
disk as basis, plus thresholds, after which we choose a repetition,
a profile, and how large a geometric budget and optical windows we
need. The challenge offers the selection of windows and scales, and
then responses to arrays. `StrongLaw`: such an offer is impossible,
because of the barrier for successful programs.

This is phrased internally; intended use with the basis standard,
then a large repetition, with large windows and small scales even
compared with the repetition.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Rig

open Cal SmoothBranching.Hb Branching.Cyl SmoothBranching.Cyl Set Filter
open scoped Topology Matrix.Norms.Elementwise

structure Forte where
  p : ℕ
  d : ℝ
  g : ℝ → Fabric
  Y : ℝ → V 4 → V 4
  I : ℕ
  ρ : ℝ
  ε : ℝ
  w : ℝ

/-- Centers of holes reserved at the strong placement. -/
def slotSet (k : Kit) : Set (V 4) :=
  {z | ∃ i, k.has i ∧ z = toI (k.vertex i).x}

namespace Forte

variable (f : Forte) (m : Brief)

def hall : Placement.Hall :=
  ⟨f.p, cutAll 0.2019, cutAll 0.201⟩

def mid : ℝ :=
  (cutAll 0.201 + cutAll 0.2019) / 2

def basis : Placement.Basis ℝ :=
  ⟨f.hall, Icc (-f.d) f.d, f.g, f.Y⟩

def bg (x : ℝ) : Shell :=
  ⟨f.p, f.g x, f.g x⟩

def dial (b : ℝ) (x : Param) : ℝ :=
  b ^ 950000 * x 0

structure Order (n : ℕ) (p : Profile) (B b r : ℝ) (a : KitFamily Param) : Prop where
  cube : a.K = Strong.cube
  request : Placement.StrongRequest f.I m.θ.S B b r f.ρ f.ε f.basis n p a
  bg : ∀ x ∈ Strong.cube, (a.d x).g = f.g (dial b x)
  tube : ∀ x ∈ Strong.cube, ∀ i, (a.d x).has i →
    ((a.d x).vertex i).x ∈ domI ∧ rad (sp (toI ((a.d x).vertex i).x)) < f.w

def won (b : ℝ) (a : KitFamily Param) (x : Param) (s : Shell) (q : Program) : Prop :=
  Marked m .base s q ∧ ∃ Y, Board m b f.w (slotSet (a.d x)) Y s q

structure Payload (J : ℕ) (L W b r : ℝ) (k : Kit) (s : Shell)
    (H : Optic.Phases) : Prop where
  power : Optic.Power J 1000000 W b r k s.g s.f H
  phases : Placement.Ends 8 b k H
  dirty : ∀ z ∈ s.dirty, ∃ y ∈ slotSet k, dist z y ≤ b ^ 900000
  close : ∀ z, rad (sp z) ≤ 0.14 → dist (s.i z) (gi k.g z) ≤ b ^ (0.0001 : ℝ)
  physical : ∀ z ∈ X, dist (met s.g z) (met k.g z) ≤ b ^ (0.0001 : ℝ)
  ballist : Flight.Ballist (f.bg 0) s b
  recut : Flight.Recut (f.bg 0) s L

variable [SiteCore]

structure Trouble (n : ℕ) (L W b r : ℝ) (a : KitFamily Param) (d : Bad Param) : Prop where
  legal : d.Legal m.φ 0.200 (f.p * n) m.order Strong.cube (· 0) (f.won m b a)
  payload : ∃ J ≥ 12, ∃ H : Param → Optic.Phases,
    (∀ t ∈ d.T, f.Payload J L W b r (a.d (d.σ t)) (d.shell t) (H t)) ∧
    ∀ t ∈ d.T, ∀ i ∈ (a.d (d.σ t)).slots, ∀ v, rad v = 1 →
      ∀ h z, TendsCAt 8 (𝓝[d.T] t ×ˢ 𝓝[{y | rad y = 1}] v)
        (fun x => H x.1 i h x.2) (H t i h v) z

def Contract (n : ℕ) (p : Profile) (B L W b r : ℝ) : Prop :=
  ∀ a, f.Order m n p B b r a → ∃ d, f.Trouble m n L W b r a d

structure Hire : Prop where
  basis : f.basis.Good f.I m.θ.S
  order : m.order ≤ f.I
  header : ∀ x ∈ f.basis.K, Header m.φ 0.2019 (f.bg x)
  extra : Dance.Extra m.θ.S mid f.g f.Y
  d : 0 < f.d
  ρ : 0 < f.ρ
  ε : 0 < f.ε
  w : f.w ∈ Ioo 0 m.φ.rho
  pay : ∀ n, 0 < n → ∀ p, Placement.StrongProfile p →
    ∀ B ≥ 1, ∀ L ≥ B, ∃ W ≥ L, ∃ᶠ b in 𝓝[>] (0 : ℝ),
      |b| ^ 950000 ≤ f.d ∧ ∃ r ∈ Ioc 0 (b ^ 1000000001), f.Contract m n p B L W b r

end Forte

class StrongLaw [SiteCore] : Prop where
  exclude (m : Brief) (f : Forte) : m.Valid → ¬f.Hire m

/-- Contradiction after solving. -/
theorem Bad.Stop.reject {d : Bad Param} {P : Param → Shell → Program → Prop}
    (h : d.Stop Strong.cube (· 0) P) {W : Set Param} (hw : Strong.Reap d.T d.σ W)
    {q : Param → Program} (hq : ContinuousOn q W)
    (hp : ∀ t ∈ W, P (d.σ t) (d.shell t) (q t)) : False := by
  obtain ⟨Y, hY, ys, yf, B, e, hn, hk, hb, he, hm, he0, hit⟩ := hw.hit
  obtain ⟨C, hC, hW⟩ := hw.closed
  let D := d.total (Bad.box B) e ∩ Prod.snd ⁻¹' C
  have hd : MapsTo Prod.snd D W := hW ▸ fun _ hu => ⟨hu.1.2.1, hu.2⟩
  obtain ⟨A, hA, hF, f, hf, hfT, heq⟩ := h B hn hk hb e he.continuousOn hm
    (fun x _ => he0 x) D ⟨_, hC.preimage continuous_snd, rfl⟩
    (q ∘ Prod.snd) (hq.comp continuous_snd.continuousOn hd)
    (fun u hu => hu.1.2.2 ▸ hp u.2 (hd hu))
  obtain ⟨x, hx, hx'⟩ := hit A hF f hf hfT fun x hx => (heq x hx).1
  rw [hW] at hx'
  exact (heq x hx).2 ⟨⟨hA hx, hx'.1, (heq x hx).1⟩, hx'.2⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Mirror
