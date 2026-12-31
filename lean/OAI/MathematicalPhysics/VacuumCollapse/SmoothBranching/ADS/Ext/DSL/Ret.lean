module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Rule
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.ChirpPair.KPair

/-!
# Retarded chart profiles for a chirp pairing

This is the interface (contract `DSL.RetTheory`).

Recall `DSL.Palette.Ret`: profiles admitted in the grammar when
viewed in the chart at frozen strip offset, with a width requirement
(including a particular, possibly wider disc in the offset variable).
We set up a `ChirpPair.Request` with this as the one-point class,
using the **slope** variable itself as pairing variable.

This theorem is to be used *at an active ticket*, where movement
in a fixed palette can be iterated freely.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc ChirpPair

namespace Palette

variable [Zoom] {α β ρ σ : Type} {ι : α → Type}

/-- Evaluate a slope-coordinate function on the tent. -/
def onTent (Y : β → (ρ → K) → Coord K → K) : β → Tent ι ρ × K → K :=
  fun b z => Y b z.1.2.1 (z.1.2.2.2, z.2)

/-- Directions in the strip offset and launch. -/
def dirs : Set (Tent ι ρ) :=
  {z | z.1 = 0 ∧ z.2.1 = 0}

/-- Profile with child light marker and directional guard. -/
def fence (p : Palette β ρ) (s : Side) (n : ℕ) : β → Tent ι ρ × K → KC :=
  fun b z => (p.rule b z.1.2.1).weight s n n (z.1.2.2.2, z.2)

/-- Pairing request with the retarded class. -/
def request (p : Palette β ρ) (r u : ℝ)
    (D : Set (MI σ)) (G : Grammar σ β ι ρ)
    (leg : β → (ρ → K) → Coord K → K)
    (U : ℝ) (B : K) (pay : Prop)
    (program : MI σ → FieldOn β (OnePt (Tent ι ρ)) → Prop) :
    Request σ β (Tent ι ρ) where
  D := D
  U := U
  B := B
  g := onTent (fun b v => (p.warp b v).g)
  L := onTent leg
  dirs := dirs
  Guard s F := ∃ n, F = p.fence s n
  pay := pay
  Ret a := p.Ret r u (G a)
  Program := program

variable [LinearOrder α] [Finite α] [∀ a, Finite (ι a)]

/-- Geometry and widths to use a palette in chirp pairing. -/
structure Ready (p : Palette β ρ)
    (A : Ground β ρ → Prop)
    (leg : β → (ρ → K) → Coord K → K)
    (w η cost W r u U : ℝ) : Prop where
  shape : 0 ≤ U
  out : U + cost ≤ p.band
  probe : p.band + cost ≤ W
  width : 16*w + 4*(p.band + cost) ≤ r
  offset : u ≤ r
  quality : p.Quality w η cost
  basis : BasisSet A
  installed : p.Installed W A
  g_price (b v l) {y} : Price 0 y → Price (-w) ((p.warp b v).g (l, y))
  L_price (b v l) {y} : Price 0 y → Price (-w) (leg b v (l, y))
  dif_leg (b v a) : difZ (leg b v) a (0,1) = (p.warp b v).g a
  L (b) : UniformZ w (Function.uncurry (leg b))
  L_admit : p.Allows A
    (fun b z => (leg b z.1 ((p.warp b z.1).bend z.2) : KC))

/-- Grammar with edges active. -/
structure Active (p : Palette β ρ) (A : Ground β ρ → Prop)
    (D : Set (MI σ)) (s : Set α) (G : Grammar σ β ι ρ) : Prop where
  sound : Sound D s G
  base {c} : A c → G.base c
  hol {a f} : a ∈ D → G a f → ∀ b z, HolAt (f b) z
  edge {a f op} : op ∈ p.edges → a ∈ D → G a f → G a (op f)

/-- Condition on the program inputs (as in `Request.Setup`). -/
structure License (q : Request σ β (Tent ι ρ)) : Prop where
  ret {a f} : q.pay → a ∈ q.D → q.Program a f → q.Ret a f
  access {a a' f f'} : q.pay → a + a' ∈ q.D → q.Program a f → q.Program a' f' →
    f ≠ 0 → f' ≠ 0 → q.Accessible f ∨ q.Accessible f'

/-- Application ready to request a pairing (at any compatible
phase multiplier and with any licensed programs), along with
light marker. -/
structure Rig (p : Palette β ρ) (r u : ℝ)
    (D : Set (MI σ)) (G : Grammar σ β ι ρ)
    (leg : β → (ρ → K) → Coord K → K)
    (cost U : ℝ) : Prop where
  setup {b B pay program} :
    r + 4*(p.band+cost) < b →
    ExactPrice (-2*b) B →
    License (p.request r u D G leg U B pay program) →
    (p.request r u D G leg U B pay program).Setup p.band cost r b
  light (n) : p.Ret r u (G 0) (fun b z =>
    let v := z.1.2.1
    flare n ((p.chart b v).light ((p.warp b v).unbend (z.1.2.2.2, z.2))))

end Palette

class RetTheory : Prop where
  rig : ∀ [Zoom] {α β ρ σ : Type} {ι : α → Type} [LinearOrder α] [Finite α]
    [∀ a, Finite (ι a)] [Finite ρ]
    {p : Palette β ρ} {A leg w η cost W r u U} {D s} {G : Grammar σ β ι ρ},
    p.Ready A leg w η cost W r u U → p.Active A D s G →
      p.Rig r u D G leg cost U

namespace Palette.Ready
export RetTheory (rig)
end Palette.Ready

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL
