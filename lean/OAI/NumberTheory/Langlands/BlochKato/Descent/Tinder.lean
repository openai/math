module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Thin
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotPack
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.AxisCopyRank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutExact
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.CutPocket

/-!
# Warming predicate

Full approximate active coverage by the shadow.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Descent

open ArithmeticIntersections.Packet _root_.Filter
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
  {J : Type} {S : Space} (A : Slots G J S) (k : J) (P : Pack)

def Sparkles (V U : Cut S) : Prop :=
  ∀ᶠ t in thin (1 : TimeGroup G), U ⊗ᵤ A.atPack P (.single k t.profile) ≤ V

structure Tinder (V U : Cut S) : Prop where
  apart : Apart U P.wire
  approx (ε : ℝ) (pos : 0 < ε) :
    ∃ u ≤ U, U.rk ≤ u.rk + ε ∧ Apart u P.wire ∧ Sparkles A k P V u

namespace Tinder

variable {A k P} {V U V' U' : Cut S}

theorem of (a : Apart U P.wire) (s : Sparkles A k P V U) : Tinder A k P V U :=
  ⟨a, fun _ pos => ⟨_, le_rfl, le_add_of_nonneg_right pos.le, a, s⟩⟩


theorem mono (h : Tinder A k P V U) (le : V ≤ V') : Tinder A k P V' U := by
  refine ⟨h.apart, fun ε pos => ?_⟩
  obtain ⟨u,l,r,a,s⟩ := h.approx ε pos
  exact ⟨u,l,r,a,s.mono fun _ e => e.trans le⟩

theorem sup (m : A.Mobile) (h : Tinder A k P V U) (h' : Tinder A k P V' U') :
    Tinder A k P (V ⊔ V') (U ⊔ U') := by
  refine ⟨(h.apart.symm.supK h'.apart.symm).symm, fun ε pos => ?_⟩
  obtain ⟨u,l,r,a,s⟩ := h.approx _ (half_pos pos)
  obtain ⟨v,k',q,b,t⟩ := h'.approx _ (half_pos pos)
  refine ⟨u⊔v, sup_le_sup l k', ?_, (a.symm.supK b.symm).symm, ?_⟩
  · rw [Cut.rk_sup, Cut.rk_sup]; linarith [Cut.rk_mono (inf_le_inf l k')]
  · filter_upwards [s,t] with x hx hy
    rw [Cut.sup_tensor _ (m.apart_atPack P a _).symm (m.apart_atPack P b _).symm]
    · exact sup_le_sup hx hy
    · exact Cut.In.of_le (A.bare_obj P.chart) (A.atPack_le ..)

theorem bot : Tinder A k P V ⊥ :=
  of (by exact Apart.symm ((supported_wire _).apart (by intro g _; simp)))
    (by simp [Sparkles])
open Cut

private theorem assoc_one {s t : Set Key} {X Y Z : Cut S} (x : X ≤ unit)
    (y : Y.In s) (z : Z.In t) (d : DirectKeys s t) :
    X ⊗ᵤ Y ⊗ᵤ Z = X ⊗ᵤ (Y ⊗ᵤ Z) :=
  tensor_assoc_of (le_unit.mp x) y z (DirectKeys.singleton_right _ _).symm
    (by simpa) d (DirectKeys.singleton_right _ _).symm

theorem _root_.OAI.NumberTheory.Langlands.BlochKato.Descent.Sparkles.badge {X : Cut S} (x : X ≤ unit)
    {s : Set Key} (d : DirectKeys s P.keys) (u : U.In s) (h : Sparkles A k P V U) :
    Sparkles A k P (X ⊗ᵤ V) (X ⊗ᵤ U) := by
  filter_upwards [h] with t ht
  rw [assoc_one x u (le_axis.mp (A.atPack_le ..)) d]
  exact tensor_mono le_rfl ht

theorem axis (h : Tinder A k P V U) (x : U ≤ unit)
    {D : Finset Key} (d : DirectKeys P.keys D) (a : Apart (Cut.axis D : Cut S) P.wire) :
    Tinder A k P (V ⊗ᵤ Cut.axis D) (U ⊗ᵤ Cut.axis D) := by
  refine ⟨(h.apart.symm.tensorK a.symm).symm, fun ε pos => ?_⟩
  obtain ⟨δ, δp, small⟩ : ∃ δ : ℝ, 0 < δ ∧ D.card * δ < ε := by
    refine ⟨ε / (D.card+1), by positivity, ?_⟩
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    linarith

  obtain ⟨u,l,r,b,s⟩ := h.approx _ δp
  refine ⟨_, tensor_mono l le_rfl, ?_, (b.symm.tensorK a.symm).symm, ?_⟩
  · rw [rk_tensor_axis (le_unit.mp x) (DirectKeys.singleton_right _ _).symm,
        rk_tensor_axis (le_unit.mp (l.trans x)) (DirectKeys.singleton_right _ _).symm]
    linarith [mul_le_mul_of_nonneg_left r (Nat.cast_nonneg (α:=ℝ) D.card)]
  · filter_upwards [s] with t ht
    rw [assoc_one (l.trans x) (le_axis.mp le_rfl) (le_axis.mp (A.atPack_le ..)) d.symm,
        tensor_comm (Cut.axis D),
        ← assoc_one (l.trans x) (le_axis.mp (A.atPack_le ..)) (le_axis.mp le_rfl) d]
    exact tensor_mono ht le_rfl

theorem badge {X : Cut S} (h : Tinder A k P V U)
    (x : X ≤ unit) (a : Apart X P.wire)
    {s : Set Key} (d : DirectKeys s P.keys) (u : U.In s) :
    Tinder A k P (V ⊗ᵤ X) (U ⊗ᵤ X) := by
  refine ⟨(h.apart.symm.tensorK a.symm).symm, fun ε pos => ?_⟩
  obtain ⟨y,l,r,b,t⟩ := h.approx ε pos
  refine ⟨_, tensor_mono l le_rfl, ?_, (b.symm.tensorK a.symm).symm, ?_⟩
  · have e : y ⊓ (U ⊗ᵤ X) ≤ y ⊗ᵤ X := by
      intro z hz
      exact (mem_tensor_of_le_unit x).mpr ⟨hz.1, ((mem_tensor_of_le_unit x).mp hz.2).2⟩
    have le := Cut.rk_mono (sup_le l (tensor_le_of_le_unit x U))
    rw [Cut.rk_sup] at le
    linarith [Cut.rk_mono e]
  · rw [tensor_comm V, tensor_comm y]
    exact Sparkles.badge x d (u.of_le l) t

end Tinder
end Descent
end OAI.NumberTheory.Langlands.BlochKato
