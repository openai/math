module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.CarrierBound
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartSupport

/-!
# Carrier geometry interface
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Slots

open Langlands

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space}
variable [T2Space G] [SecondCountableTopology G]
variable [Zoom] [ZoomGeometry]

/-- Geometry of carriers at a fixed split. -/
structure CGrid (A : Slots G ι S) (e : ℝ) (W : Chart G ι → Cut S) (t : ℝ) : Prop where
  hi {Q : Chart G ι} : Q.width = t → A.Carrier e W Q (A.obj Q).hi
  from_test {P Q : Chart G ι} {F : MP G ι} {y} (hy : (A.obj Q).Has y)
      (hq : Q.width = t) (hpq : P.wire ≠ Q.wire) (hpy : Apart P y)
      (hp : P.width = e) (hf : F.mass = Q.width)
      (hc : A.Carried W P Q F y) :
    A.Carrier e W Q y
  inf {Q : Chart G ι} {x y} : Q.width = t →
    A.Carrier e W Q x → A.Carrier e W Q y → A.Carrier e W Q (x ⊓ y)
  smul {Q : Chart G ι} {x} (g : Sym) : Q.width = t →
    A.Carrier e W Q x → A.Carrier e W (g • Q) (g • x)
  image {Q R : Chart G ι} {x a} : Q.width = t → R.width = t → A.HIso Q R a →
    A.Carrier e W Q x → A.Carrier e W R (a.image x)
  res_ker {P R : Chart G ι} {a} (ha : A.Good P R a)
      (hp : P.width = e) (hk : W P ≤ a.ker)
      {F : MP G ι} (hf : (P.cut F).width = t) (hr : F.mass < R.width) :
    A.Carrier e W (P.cut F) (A.res R F a).ker

/-- Intermediate interface established by the seam invariant method. -/
structure CLayer (A : Slots G ι S) : Prop where
  grid {e W} (hw : A.Invariant e W) {t} (ht : 0 < t) (he : t < e) : A.CGrid e W t
  divisor {e W} {D : A.Divisor}
    (hle : ∀ P : Chart G ι, P.width = e → W P ≤ D P)
    {Q : Chart G ι} (hq : D.deg < Q.width) (he : Q.width < e) :
    A.Carrier e W Q (D Q)

/-- Intermediate interface established by synthesis. -/
def Synth (A : Slots G ι S) : Prop :=
  ∀ ⦃e W⦄, A.Invariant e W → ∀ ⦃t⦄, 0 < t → t < e →
    ∀ F : MP G ι, F.mass < t - A.carryInf e W t →
      ∀ ⦃P : Chart G ι⦄, P.width = e →
        ∃ R a, R.width = e - t ∧ A.Good P R a ∧ W P ≤ a.ker ∧ A.slot P F ≤ a.ker

variable {A : Slots G ι S} {e t : ℝ} {W : Chart G ι → Cut S}
variable {P Q R T : Chart G ι} {a b : Cut S}
variable {x y : Cut S}

namespace CGrid

variable (g : A.CGrid e W t)
include g

lemma least (hq : Q.width = t) (hx : A.Carrier e W Q x)
    (he : (A.obj Q).size x ≤ A.carryInf e W t)
    (hy : A.Carrier e W Q y) : x ≤ y := by
  apply inf_eq_left.mp
  exact Ivl.eq_of_le_of_size_ge inf_le_left (he.trans (hq ▸ (g.inf hq hx hy).bound))

lemma inv (h : A.Mobile) (hq : Q.width = t) (hx : A.Carrier e W Q x)
    (he : (A.obj Q).size x ≤ A.carryInf e W t) : A.Inv Q x where
  has := hx.has
  image u _ ha := by
    refine Ivl.eq_of_le_of_size_ge (I := A.obj (u • Q))
      (g.least (Q := u • Q) hq (g.image hq hq ha hx)
        ((ha.iso.size_image hx.has).trans_le he) (g.smul u hq hx)) ?_
    rw [ha.iso.size_image hx.has, ← h.smul_obj, Ivl.size_def,Ivl.smul_lo,
      Cut.rk_smul,Cut.rk_smul,Ivl.size_def]

lemma exists_small [A.DetectionLaws] (h : A.Scene) (hq : Q.width = t)
    {d} (hd : A.carryInf e W t < d) :
    ∃ y, A.Carrier e W Q y ∧ (A.obj Q).size y < d := by
  have hn : (A.costs e W t).Nonempty := ⟨_,Q,hq,_,g.hi hq,rfl⟩
  obtain ⟨_,⟨R,hr,y,hy,rfl⟩,hs⟩ := exists_lt_of_csInf_lt hn hd
  obtain ⟨u,hu⟩ := h.exists_iso (hr.trans hq.symm)
  exact ⟨_,g.image hr hq hu hy,(hu.iso.size_image hy.has).trans_lt hs⟩

end CGrid
end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
