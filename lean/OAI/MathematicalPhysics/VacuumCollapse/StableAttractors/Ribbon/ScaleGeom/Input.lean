module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ScaleGeom.Frame
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Test.Growth
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzDef

/-!
# Geometry hypotheses for the scaled tube argument

We collect local inputs to the geometry estimates of
ERibbon. Around each tube point,
* rescale the pulled metric by a diagonal matrix, getting H;
* divide the transverse embedding columns by d^α, getting V;
* use exact axial null alignment for H.

For consequences (`Ready.geo`, `Ready.damping`, etc.), see ScaleGeom.API.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ScaleGeom

set_option autoImplicit false
@[expose] public section
noncomputable section

open Topology Filter ER

/-- Tube-specialized versions of the Frame inputs. -/
abbrev gOf (g : Tube) := G g.base g.emb
abbrev vOf (s : Span) (g : Tube) := V s g.emb
abbrev hOf (s : Span) (g : Tube) := H s g.base g.emb

lemma vOf_u (s : Span) (g : Tube) (x) : (vOf s g x).tp 0 = pd 0 g.emb x :=
  funext fun _ => div_one _

lemma vOf_t (s : Span) (g : Tube) (x) : (vOf s g x).tp 3 = pd 3 g.emb x :=
  funext fun _ => div_one _

/-- Vanishings on axis, for H. -/
structure Aligned (H : X 4 → Mat 4) (x : X 4) : Prop where
  tt : H x 3 3 = 0
  tA (i : Fin 2) : H x 3 (tx i) = 0
  dtt (i : Fin 2) : pd (tx i) (fun y => H y 3 3) x = 0

def fee (s : Span) := s.R0 ^ (0.00000001 : ℝ)

variable {P ι F : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (T : Test ι) (p : ℋ P) (g : ℋ (P → Tube))

/-- `cheap.J` with a few spacetime derivatives prepaid (at small power cost). -/
def Reserve (x : ℋ (X 4)) (k : ℕ) (f : ℋ (P → X 4 → F)) (a : ℋ ℝ) : Prop :=
  ∀ w : List (Fin 4), w.length ≤ k →
    T.cheap.J p (fun q => pds w (f q)) x (x 3) (T.s.slow T.R x)
      (a * fee T.s ^ w.length)

/-- Regularity and estimates for an ambient field. Bounds: low orders
in ambient coordinates; reserve for its ambient partials pulled to the tube.
Here k counts ambient derivatives before such pullback. -/
structure AmbientAt (x : ℋ (X 4)) (k : ℕ) (f : ℋ (P → X 4 → F)) : Prop where
  uc : UCAt ⊤ (fun z : P × X 4 => f z.1 z.2) (p, (g p).emb x)
  low : ordinary.Sym k (f p) ((g p).emb x) 1 1
  high (w : List (Fin 4)) (hw : w.length ≤ k) :
    Reserve T p x 3 (fun q z => pds w (f q) ((g q).emb z)) 1

/-- At a tube point x: qualitative regularity and inversion, nondegeneracy,
estimates on H and V and ambient fields, and agreement with our frame.
Identities needed as germs are explicit (`regular`, `leftInv`, etc.); bounds here
just at the point (to be tested over the tube in `Ready`). -/
structure Point (x : ℋ (X 4)) : Prop where
  metric : AmbientAt T p g x 3 (fun q => (g q).base.metric)
  clock : AmbientAt T p g x 1 (fun q => (g q).base.clock)
  settings : AmbientAt T p g x 2 (fun q => (g q).base.a)
  regular : Ev (∀ᶠ z : P × X 4 in 𝓝 (p, (g p).emb x),
    Oriented ((g z.1).base.metric z.2) ((g z.1).base.clock z.2) ∧
    ∃ l : ScalF, CAt 4 l z.2 ∧
      (fun y => Raw.z ((g z.1).base.a y)) =ᶠ[𝓝 z.2] grad4 l)
  g_det : ordinary.Dom (1 : ℋ ℝ) (gOf (g p) x).det
  timelike :
    let τ : ℋ (X 4) := (g p).base.clock ((g p).emb x)
    ordinary.Dom (1 : ℋ ℝ) ((gOf (g p) x).inv.bil τ τ)
  emb : UCAt ⊤ (fun z : P × X 4 => (g z.1).emb z.2) (p, x)
  back : UCAt ⊤ (fun z : P × X 4 => (g z.1).back z.2) (p, (g p).emb x)
  leftInv : Ev (∀ᶠ z : P × X 4 in 𝓝 (p, x), (g z.1).back ((g z.1).emb z.2) = z.2)
  rightInv : Ev (∀ᶠ z : P × X 4 in 𝓝 (p, (g p).emb x),
    (g z.1).emb ((g z.1).back z.2) = z.2)
  h_compact : ordinary.Dom (hOf T.s (g p) x) 1
  h_det : ordinary.Dom (1 : ℋ ℝ) (hOf T.s (g p) x).det
  v_compact : ordinary.Dom (vOf T.s (g p) x) 1
  v_time : ordinary.Dom (1 : ℋ ℝ) ‖(vOf T.s (g p) x).tp 3‖
  h_high : Reserve T p x 4 (fun q => hOf T.s (g q)) 1
  v_high : Reserve T p x 3 (fun q => vOf T.s (g q)) 1
  frame : Ev (∀ᶠ z : P × X 4 in 𝓝 (p, x),
    (g z.1).frm z.2 = frame T.s (g z.1).base (g z.1).emb z.2)

/-- On-axis assumptions. Two low-order derivative gains give an integrable
transverse propagation matrix on the whole axial interval. -/
structure Axis (c : ℝ) (z : ℋ (ℝ × ℝ)) : Prop where
  aligned : Ev (∀ᶠ y : P × (ℝ × ℝ) in 𝓝 (p, z),
    Aligned (hOf T.s (g y.1)) (axisPt y.2))
  d_tA (i j : Fin 2) : ordinary.Dom
    (pd (tx i) (fun x => hOf T.s (g p) x 3 (tx j)) (axisPt z))
    (T.s.d z.2 ^ c)
  dd_tt (i j : Fin 2) : ordinary.Dom
    (pd (tx i) (pd (tx j) (fun x => hOf T.s (g p) x 3 3)) (axisPt z))
    (T.s.d z.2 ^ c)

/-- Initial time `lo`: selected entries negligible in tube jets. -/
structure Faded : Prop where
  v_u : T.Fades p (fun q x => (vOf T.s (g q) x).tp 0)
  dv : T.Fades p (fun q => pd 0 (vOf T.s (g q)))
  tt : T.Fades p (fun q x => hOf T.s (g q) x 3 3)
  uu : T.Fades p (fun q x => hOf T.s (g q) x 0 0)
  tA (i : Fin 2) : T.Fades p (fun q x => hOf T.s (g q) x 3 (tx i))
  uA (i : Fin 2) : T.Fades p (fun q x => hOf T.s (g q) x 0 (tx i))

/-- The main plot assumptions: `Point` throughout, plus vanishing and decay
on axis (`Axis`), and fading on the initial section (`Faded`). -/
structure Ready : Prop where
  valid : T.Valid
  future : ∃ t₁ : ℝ, Ev (T.hi ≤ t₁)
  point (x : ℋ (X 4)) (hx : T.In x) : Point T p g x
  axis : ∃ c : ℝ, 0 < c ∧ ∀ z : ℋ (ℝ × ℝ), T.In (axisPt z) → Axis T p g c z
  faded : Faded T p g

/-- Inputs to damping only (separate to allow geometry use without). -/
structure Damps (g₀ : ℋ Tube) (N : ℋ (X 4 → Norms)) (t₀ : ℝ) : Prop where
  balance : Ev (T.s.m = 1 / T.s.κ - (T.s.α 0 + T.s.α 1) / 2)
  z_t (z : ℋ (ℝ × ℝ)) (hz : T.In (axisPt z)) (ht : Ev (z.2 ≤ t₀)) :
    Ev (Raw.z (g₀.base.a (g₀.emb (axisPt z))) ⬝ᵥ pd 3 g₀.emb (axisPt z) = -1)
  damp (z : ℋ (ℝ × ℝ)) (hz : T.In (axisPt z)) (ht : Ev (z.2 ≤ t₀)) :
    Ev (let y := g₀.emb (axisPt z)
        CAt 1 N y ∧ g₀.base.frozen.Damped g₀.base.G N y ∧
        1/2 ≤ deriv (fun t => g₀.emb (axisPt (z.1, t)) 0) z.2)
  coercive (z : ℋ (ℝ × ℝ)) (hz : T.In (axisPt z)) (ht : Ev (z.2 ≤ t₀)) (v : ℋ (X 4)) :
    let n : ℋ Norms := N (g₀.emb (axisPt z))
    T.K.g.Dom n 1 ∧
    T.K.g.Dom (‖v‖ ^ 2) (Raw.quad n.1 v) ∧ T.K.g.Dom (‖v‖ ^ 2) (Raw.quad n.2 v)

/-- Supplementary bounds for consumers of Geo, with the ordinary gauge.
Packages several convenient outputs (not all needed downstream). -/
structure Bounds (g₀ : ℋ Tube) : Prop where
  frm {x : ℋ (X 4)} (hx : T.In x) : ordinary.Dom (g₀.frm x) 1
  frm_inv {x : ℋ (X 4)} (hx : T.In x) : ordinary.Dom (g₀.frm x).inv 1
  dj {x : ℋ (X 4)} (hx : T.In x) : ordinary.Dom (g₀.dj T.s x) 1
  djFrame {x : ℋ (X 4)} (hx : T.In x) : ordinary.Dom (g₀.djFrame T.s x) 1
  djFrame_lo {x : ℋ (X 4)} (hx : T.In x) :
    ordinary.Dom (1 : ℋ ℝ) (g₀.djFrame T.s x 0 0)
  A {x : ℋ (X 4)} (hx : T.In x) : ordinary.Dom (g₀.A T.s x) 1
  elliptic {x : ℋ (X 4)} (hx : T.In x) (v : ℋ (X 2)) :
    ordinary.Dom (‖v‖ ^ 2) (Test.ellipticForm T.s x (g₀.A T.s x) v)
  ham {z : ℋ (ℝ × ℝ)} (hz : T.In (axisPt z)) :
    ordinary.Dom ((Quad.mkOf (g₀.A T.s)).ham z) 1
  M_lo {z : ℋ (ℝ × ℝ)} (hz : T.In (axisPt z)) (i : Fin 2) :
    ordinary.Dom (T.s.ti z.2 i ^ 2) ((Quad.mkOf (g₀.A T.s)).M z i i)

/-- Good data for `axFrame`, e.g., as used for initial matching. -/
structure AxOK (G : Mat 4) (n u v : X 4) : Prop where
  symm : G.Symm
  ray : G.mv n ≠ 0
  null : G.bil n n = 0
  ortho1 : G.bil u n = 0
  ortho2 : G.bil v n = 0
  gram : (G.pull (Mat.tp ![u, v])).PosDef

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ScaleGeom
