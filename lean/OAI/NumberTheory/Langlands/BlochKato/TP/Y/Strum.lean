module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Harp
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Ticket
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.CoreRadius

/-!
# Unary CRT for Gauge
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open ED Pad Shape
open Cap hiding Cost

variable {R : Type} [CommRing R] [Algebra K0 R] [IsReduced R]
variable {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
variable [IsOrderedAddMonoid P] [PosSMulMono ℝ P]
variable {A : Chart P} {w : Widths} {B : Budget R (Cost P)}
variable {E : Point} [Module E.R R]
variable [B.toSpectrum.Resonates E] [B.FiniteLength E] [B.Scalar]
variable [SMulCommClass K0 E.R R] [Quartic] [Package] [RadAPI]
variable (M : ℕ) [NeZero M]

theorem get_unary (pack : Pack.Statement) (h : Excellent A w B E) :
    Unary A w B E M := by
  intro x d ι _ p hp apart width H r hH hr y hy read
  choose a _ ad z gauge meet using read
  have hv := harp_valid h ⟨hp, apart⟩ width ad
  have hd := screen_slot h (J M)
  refine hv.redeem pack hH hr ?_ (fun i => ⟨z i, gauge i, fun _ => ?_⟩)
  · change y ∈ slotRead B E (J M) (flat B ℝ) d 1
    rw [hd.flat, Budget.mem_slot h.radial.closed]
    exact hy
  · simp only [Bazaar.ticket, harp, hd.unary x (hp i), Mark.far, widen.singleton]
    refine (nick_valid hd.mono x (hp i)).anti _ (sub_le_self 1 (sq_nonneg _)) ?_
    rw [nick_one, Budget.mem_slot h.radial.closed, ← neg_sub y]
    exact neg_mem (meet i)

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
