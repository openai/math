module
public import OAI.NumberTheory.BSD.RADCOM.C14.Pad.Defs
public import OAI.NumberTheory.BSD.RADCOM.C14.Lodge.Defs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C14
open Sheet OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.HeckeWeil.Information
open scoped Real

structure Gadget (W : Coh) [W.Metric] (p : Param) (G : Type) extends Pad W G where
  pkt : book.Enc (p.Pkt G)
  X : W.G.Back.Cut

def orbitRel (p : Param) (G : Type) [AddCommGroup G] : Setoid (p.Labels G) where
  r r s := ∃ e : G ≃+ G, ∀ i, e (r i) = s i
  iseqv := {
    refl _ := ⟨AddEquiv.refl _, fun _ => rfl⟩
    symm := by
      rintro _ _ ⟨e,h⟩
      exact ⟨e.symm, fun i => e.symm_apply_eq.mpr (h i).symm⟩
    trans := by
      rintro _ _ _ ⟨e,h⟩ ⟨f,k⟩
      exact ⟨e.trans f, fun i => by rw [AddEquiv.trans_apply, h, k]⟩ }

namespace Gadget
variable {W : Coh} [W.Metric] {p : Param} {G α : Type} (g : Gadget W p G)

def flag : W.G.Back.NFlag := (W.H g.sep).indic g.X

variable [AddCommGroup G]

/-- The shifted separating cut on the box and separator register. -/
def out (b : g.book.Enc α) (f : α → G) : W.G.Back.Cut :=
  (g.shift b f).map ((W.H b.box).full * g.X)

def lodge (Z : Sector W (p.Labels G)) : Lodge W (p.Labels G) where
  rel := orbitRel p G
  pkt := g.pkt.box
  sep := g.sep
  g σ := g.move g.pkt (fun w => p.dotPkt w σ)
  X := g.X
  Z := Z

/-- Stability for shifts controlled by a reading into β. -/
def Stable (β : Type) (τ : ℝ) : Prop :=
  ∀ {α : Type} (b : g.book.Enc α) {t : α → β}, Uniform t →
    ∀ f : β → G,
      let y := ((p.L / 2) • b.read t) * g.flag
      ((g.shift b (f ∘ t)).act y).d₁ y ≤ τ

structure Good (τ : ℝ) : Prop where
  card : Nat.card G = p.D ^ 2
  aux : W.Register g.aux
  regular : W.Regular g.sep g.X
  stable : g.Stable G τ
  digits : g.Stable p.Digits τ

end Gadget

class Collision : Prop where
  edge {W : Coh} [W.Metric] [W.Strict] [W.TensorCompat] {v : W.Place} (n : v.Normal)
    {p : Param} {G : Type} [AddCommGroup G] [Fintype G]
    {g : Gadget W p G} {τ err : ℝ}
    (hτ : 1/p.L ≤ τ) (good : g.Good τ)
    {Z : Sector W (p.Labels G)} (lodge : (g.lodge Z).Good v)
    (win : (g.lodge Z).WinPrice p v 0.1 (3*τ) err) :
    ∃ e : Fin p.d → ℤ, IsEdge e ∧
      ∀ {α : Type} (b : g.book.Enc α) (digit : α → ℤ),
        (∀ a, |(digit a : ℝ)| ≤ √p.P) →
        Z.price v p.T (b.box * g.sep)
          (fun σ => g.out b (fun a => digit a • p.dotE e σ))
          ≤ 10 * W.fee p.T g.sep g.X + 100 * τ + err

end OAI.NumberTheory.BSD.RADCOM.C14
