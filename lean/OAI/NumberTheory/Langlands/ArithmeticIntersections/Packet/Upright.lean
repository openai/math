module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotPack
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutExact
public import OAI.NumberTheory.Langlands.RankPP.Window
public import OAI.NumberTheory.Langlands.CutObs

/-!
# Vertical cuts for pricing
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

variable {S : Space}

/-- Cut on a vertical wire. -/
structure Upright (p : Pack) (X : Cut S) : Prop where
  le : X ≤ Cut.axis p.keys
  supports : Supports {p.wire} X

namespace Upright

variable {p : Pack} {X X' Y Y' : Cut S}

theorem axis (p : Pack) : Upright p (Cut.axis p.keys : Cut S) :=
  ⟨le_rfl, p.supports_axis⟩

theorem bare (x : Upright p X) : X.Bare :=
  (Cut.le_axis.mp x.le).mono fun _ => p.snd_of_mem_keys

theorem apart (x : Upright p X) (a : Apart p.wire Y) : Apart X Y :=
  ((apart_singleton.mpr a.symm).of_support (Local.singleton _) x.supports).symm

theorem sup (x : Upright p X) (x' : Upright p X') : Upright p (X ⊔ X') :=
  ⟨sup_le x.le x'.le, x.supports.supK x'.supports⟩

theorem inf (x : Upright p X) (x' : Upright p X') : Upright p (X ⊓ X') :=
  ⟨inf_le_left.trans x.le, x.supports.infK x'.supports⟩

theorem rk (x : Upright p X) (a : Apart p.wire Y) : (X ⊗ᵤ Y).rk = X.rk * Y.rk := by
  rw [Cut.tensor_comm, Cut.rk_tensor x.bare (x.apart a), mul_comm]

theorem axis_rk (a : Apart p.wire Y) :
    (Cut.axis p.keys ⊗ᵤ Y).rk = p.size * Y.rk := by
  rw [(axis p).rk a, Cut.rk_axis, Pack.card_keys]; rfl

theorem sup_tensor (x : Upright p X) (x' : Upright p X') (a : Apart p.wire Y) :
    (X ⊔ X') ⊗ᵤ Y = (X ⊗ᵤ Y) ⊔ (X' ⊗ᵤ Y) := by
  rw [Cut.tensor_comm, Cut.tensor_comm X, Cut.tensor_comm X',
    Cut.tensor_sup x.bare x'.bare (x.apart a).symm (x'.apart a).symm]

theorem tensor_sup (x : Upright p X) (a : Apart p.wire Y) (a' : Apart p.wire Y') :
    X ⊗ᵤ (Y ⊔ Y') = (X ⊗ᵤ Y) ⊔ (X ⊗ᵤ Y') := by
  rw [Cut.tensor_comm, Cut.sup_tensor x.bare (x.apart a) (x.apart a'),
    Cut.tensor_comm Y, Cut.tensor_comm Y']

theorem inf_tensor (x : Upright p X) (x' : Upright p X') (a : Apart p.wire Y) :
    (X ⊓ X') ⊗ᵤ Y = (X ⊗ᵤ Y) ⊓ (X' ⊗ᵤ Y) := by
  rw [Cut.tensor_comm, Cut.tensor_comm X, Cut.tensor_comm X',
    Cut.tensor_inf x.bare x'.bare (x.apart a).symm (x'.apart a).symm]

theorem tensor_inf (x : Upright p X) (a : Apart p.wire Y) (a' : Apart p.wire Y') :
    X ⊗ᵤ (Y ⊓ Y') = (X ⊗ᵤ Y) ⊓ (X ⊗ᵤ Y') := by
  rw [Cut.tensor_comm, Cut.inf_tensor x.bare (x.apart a) (x.apart a'),
    Cut.tensor_comm Y, Cut.tensor_comm Y']

theorem gap_tensor (x : Upright p X) (x' : Upright p X') (a : Apart p.wire Y) :
    (X ⊗ᵤ Y).gap (X' ⊗ᵤ Y) = X.gap X' * Y.rk := by
  rw [Cut.tensor_comm, Cut.tensor_comm X',
    Cut.tensor_gap x.bare x'.bare (x.apart a).symm (x'.apart a).symm, mul_comm]

theorem tensor_gap (x : Upright p X) (a : Apart p.wire Y) (a' : Apart p.wire Y') :
    (X ⊗ᵤ Y).gap (X ⊗ᵤ Y') = X.rk * Y.gap Y' := by
  rw [Cut.tensor_comm, Cut.tensor_comm X, Cut.gap_tensor x.bare (x.apart a) (x.apart a'), mul_comm]

theorem inf_tensor_inf (x : Upright p X) (x' : Upright p X')
    (a : Apart p.wire Y) (a' : Apart p.wire Y') :
    (X ⊓ X') ⊗ᵤ (Y ⊓ Y') = (X ⊗ᵤ Y) ⊓ (X' ⊗ᵤ Y') := by
  rw [Cut.tensor_comm, Cut.tensor_comm X, Cut.tensor_comm X']
  exact Cut.inf_tensor_inf x.bare x'.bare
    (((x.apart a).prod (x.apart a')).symm.prod ((x'.apart a).prod (x'.apart a')).symm)

theorem spec (x : Upright p X) (a : Apart p.wire Y) {W : S.Window} (h : W.Rect) :
    W.cut (X ⊗ᵤ Y) = W.cut X ⊗ᵤ W.cut Y := by
  rw [Cut.tensor_comm, Cut.tensor_comm (W.cut X)]
  obtain ⟨_, _, _, _, _, _, rfl, rfl, d, k⟩ := (x.apart a).symm.exists_direct x.bare
  rw [Cut.tensor_place_of d, Obs.cut_place, Obs.cut_place, Obs.cut_place, Cut.tensor_place_of d,
    h _ _ k]

end Upright

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G]
variable {ι : Type}

theorem Slots.Mobile.upright {A : Slots G ι S} (m : A.Mobile) (p : Pack) (f) :
    Upright p (A.atPack p f) :=
  ⟨A.atPack_le .., m.supports_atPack p f⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
