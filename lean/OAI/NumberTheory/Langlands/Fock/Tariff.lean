module

public import OAI.NumberTheory.Langlands.Fock.SlotAssembly
import OAI.NumberTheory.Langlands.Price.Complete
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.Price.Scale
import OAI.NumberTheory.Langlands.Price.Product.ProductBasic
import OAI.NumberTheory.Langlands.DG.Exact

/-! A tariff is a scaled probe price over passive coefficients. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Fock

open DG Probe _root_.CategoryTheory

set_option backward.isDefEq.lazyProjDelta false

variable [PricingAPI] {A : DGCat.{0}} [Stable A]

section
open Slots
variable (δ : Dial) (P : Val A)

theorem product_after [FrontAPI] {m : Bia A A A} (h : P.1.Product P.1 P.1 m.tri) :
    P.1.Product (after δ A P) (after δ A P) (m.shade (axis δ)).tri := by
  let g := m.shade (axis δ)
  have sq (x) :
      (card δ A).Square (card δ A) (m.tri.obj x) (g.tri.obj x) :=
    fun y Z => ⟨eqToIso (m.shade_ob x Z (corner δ.d y))⟩
  have u : Complex.I ∈ Price.uhp := one_pos.trans_eq Complex.I_im.symm
  rw [← run_card δ A P]
  exact (Probe.law.product (f := m.tri.flip) (g := g.tri.flip)
    sq (fun x => ⟨g.left x, ⟨Iso.refl _⟩⟩)
    (fun y => (g.right y).exact) h.flip u).flip

end

variable {α : Type} [Fintype α] (d : α → ℕ)

def Tariff (P : Val A) (T : Price (cat ℚ d A).triCat) : Prop :=
  ∃ z ∈ upper, ∃ k : ℝ, 0 < k ∧ ∃ θ, T = (price d P z).scale k θ

@[instance_reducible]
def tuner {z : α → ℂ} (hz : z ∈ upper) {k : ℝ} (hk : 0 < k) (θ : ℝ) : Dial where
  ι := α
  d := d
  z := z
  mem := hz
  k := k
  pos := hk
  rot := θ

namespace Tariff

variable {d} {P : Val A} {T : Price (cat ℚ d A).triCat}

theorem scale (t : Tariff d P T) {l : ℝ} (hl : 0 < l) (β : ℝ) :
    Tariff d P (T.scale l β) := by
  obtain ⟨z,hz,k,hk,θ,rfl⟩ := t
  exact ⟨z,hz,k*l,mul_pos hk hl,θ+β, Price.scale_scale _ hk hl θ β⟩

theorem complete (t : Tariff d P T) : T.Complete := by
  obtain ⟨z,-,k,hk,θ,rfl⟩ := t
  exact (Probe.complete d P z).scale hk θ

theorem product [FrontAPI] (t : Tariff d P T)
    {m : Bia A A A} (h : P.1.Product P.1 P.1 m.tri) :
    P.1.Product T T (m.shade (shape ℚ d)).tri := by
  obtain ⟨_,hz,_,hk,θ,rfl⟩ := t
  exact product_after (tuner d hz hk θ) P h

end Tariff

variable {B : DGCat.{0}} [Stable B]

/-- Display into a tariff. -/
structure Lit (π : Enh B (cat ℚ d A)) (P : Val A) (Q : Price B.triCat) : Prop where
  complete : Q.Complete
  display : ∃ T, Tariff d P T ∧ Q.Display T π.af.trio

namespace Lit

variable {d} {π : Enh B (cat ℚ d A)} {P : Val A} {Q : Price B.triCat}

theorem scale (h : Lit d π P Q) {l : ℝ} (hl : 0 < l) (β : ℝ) :
    Lit d π P (Q.scale l β) where
  complete := h.complete.scale hl β
  display := h.display.imp' (fun T => T.scale l β)
    (fun _ x => ⟨x.1.scale hl β, x.2.scale hl β⟩)

variable [FrontAPI]

theorem positive (h : Lit d π P Q) (s : Strand π) (k : P.1.Product P.1 P.1 s.prod.tri) :
    P.1.Product Q Q s.act.tri := by
  obtain ⟨T,t,v⟩ := h.display
  have g := t.product k
  let e (X Y) : π.af.trio.obj ((s.act.tri.obj X).obj Y) ≅
      (((s.prod.shade _).tri.obj X).obj (π.af.trio.obj Y)) :=
    (s.cell.link X Y).iso
  refine ⟨fun Y => (s.act.right Y).exact, fun X => (s.act.left X).exact, ?_, ?_, ?_⟩
  · intro X Y
    rw [← v.charge, T.Z_iso (e X Y), g.charge, v.charge]
  · intro _ _ X Y x y
    exact v.ge_iff.mp fun _ a => T.high_iso (g.ge x (v.ge_iff.mpr y) a) (e X Y).symm
  · intro _ _ X Y x y
    exact v.low_iff.mp (T.low_iso (g.low x (v.low_iff.mpr y)) (e X Y).symm)

end Lit
end OAI.NumberTheory.Langlands.Fock
