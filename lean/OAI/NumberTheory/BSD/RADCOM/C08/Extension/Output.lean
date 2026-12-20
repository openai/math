module
public import OAI.NumberTheory.BSD.RADCOM.C08.Renew.Event
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Family.Defs
public import OAI.NumberTheory.BSD.RADCOM.Pencil.ProdDefs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Renew

/-- Output data: neutral pencil, renewal, pencils over test profile slots. -/
structure Output (W D : Coh) (S : GoodSet) (G : QGroup) (T : Tower) where
  J : Pen T D.C
  renew : HMat ℕ → PhaseRF W S G → PhaseRF D S G
  pen : PhaseRF W S G → Box → Profile G → ℝ → Pen T D.C

variable {W D : Coh} {S : GoodSet} {G : QGroup} {T : Tower}

section
variable [D.C.Linear KB] {x : ℕ}

/-- Unary (bundle) family. -/
structure Unary (x : ℕ) (K : Pen T D.C) : Prop extends K.Family where
  supp : K.supp = {x}

namespace Unary
variable {K : Pen T D.C} (h : Unary x K)
include h

theorem family : K.Family := h.toFamily

theorem dom_eq : K.dom = Pen.all {x} := h.supp ▸ h.family.dom

theorem mem_iff {u : HMat ℕ} : u ∈ K.dom ↔ u.Width {x} := by rw [h.dom_eq]; rfl

theorem mem {u : HMat ℕ} (hu : u.Width {x}) : u ∈ K.dom := h.mem_iff.mpr hu

theorem bundle {u : HMat ℕ} (hu : u.Width {x}) : D.Bundle (K.obj u) := h.bun (h.mem hu)

end Unary

variable [W.Here] [D.Here]

/-- A slot pencil on a given renewal. -/
structure OnLayer (i : W.Map D) (x : ℕ)
    (J : Pen T D.C) (F : PhaseRF W S G) (F' : HMat ℕ → PhaseRF D S G)
    (B : Box) (P : Profile G) (w : ℝ) (K : Pen T D.C) : Prop where
  unary : Unary x K
  layer {u : HMat ℕ} (hu : u.Width {x}) :
    Layer i (J.obj u) (u.diagonal x) F (F' u) B P w (K.obj u)
  map {u v : HMat ℕ} (hu : u.Width {x}) (hv : v.Width {x}) {s} (hs : s ∈ T.H (v-u)) :
    D.η.arr (K.map u v s) =
      (i.g.ob (W.η.ob (F.PS B P w))).id * D.η.arr (J.map u v s)

/-- Properties of extension. RF predicates will be readiness. -/
structure Output.Valid (o : Output W D S G T) (i : W.Map D)
    (old : PhaseRF W S G → Prop) (new : PhaseRF D S G → Prop) (x : ℕ) : Prop where
  neutral : Unary x o.J
  event {u : HMat ℕ} (hu : u.Width {x}) :
    Event i old new (o.J.obj u) (u.diagonal x) (o.renew u)
  pen {F} (hF : old F) {B : Box} {P} (hp : F.Test P) (hb : P ≤ B.profile) (w : ℝ) :
    OnLayer i x o.J F (fun u => o.renew u F) B P w (o.pen F B P w)

end

/-- Mixed degree test. -/
structure Output.Mixes (o : Output W D S G T)
    (old : PhaseRF W S G → Prop) (x y : ℕ) (H : Pen T D.C) (g : Z G → ℝ) : Prop where
  eq {F} (hF : old F) {B : Box} {P} (hp : F.Test P) (hb : P ≤ B.profile) (w : ℝ) :
    D.d (((o.pen F B P w).prod H).obj (QMat.unitRow x + QMat.unitRow y).sq) =
      D.d ((o.pen F B P w).obj 0) + F.fam.ρ * ∫ z, g z * P z ∂kappa G

end OAI.NumberTheory.BSD.RADCOM.Renew
