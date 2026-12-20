module
public import OAI.NumberTheory.HeckeWeil.G.Power

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

/-! # The commutative monoid of points modulo gates -/

variable {F : Frame} {W : Web F} {A B : F}

def packetSetoid (W : Web F) : Setoid (Σ A : F, W A) where
  r x y := ∃ g : x.1 ⟶ᵍ y.1, g ▷ᵍ x.2 = y.2
  iseqv := {
    refl _ := ⟨_, W.act_id _⟩
    symm := by
      rintro x y ⟨g, h⟩
      exact ⟨g⁻¹ᵍ, by rw [← h, Web.inv_act]⟩
    trans := by
      rintro x y z ⟨g, h⟩ ⟨j, k⟩
      exact ⟨g ≫ᵍ j, by rw [W.act_seq, h, k]⟩
  }

/-- A point up to gates (retains register up to isomorphism). -/
def Packet (W : Web F) := Quotient (packetSetoid W)

def packet (x : W A) : Packet W := Quotient.mk _ ⟨A, x⟩

lemma packet_eq {x : W A} {y : W B} :
    packet x = packet y ↔ ∃ g : A ⟶ᵍ B, g ▷ᵍ x = y :=
  Quotient.eq

@[simp] lemma packet_act (g : A ⟶ᵍ B) (x : W A) : packet (g ▷ᵍ x) = packet x :=
  (packet_eq.mpr ⟨g, rfl⟩).symm

@[elab_as_elim, cases_eliminator] theorem Packet.ind {motive : Packet W → Prop}
    (p : Packet W) (packet : ∀ A (x : W A), motive (packet x)) : motive p :=
  Quotient.inductionOn p fun x => packet x.1 x.2

def Packet.lift {C : Sort*} (f : ∀ {A}, W A → C)
    (hf : ∀ {A B} (g : A ⟶ᵍ B) (x : W A), f (g ▷ᵍ x) = f x) :
    Packet W → C :=
  Quotient.lift (fun x => f x.2) (by
    rintro x y ⟨g, h⟩
    rw [← h, hf])

instance : Zero (Packet W) := ⟨packet (W.o F.unit)⟩

lemma packet_zero : packet (W.o F.unit) = 0 := rfl

instance : Add (Packet W) where
  add := Quotient.lift₂ (fun x y => packet (x.2 ⊗ᵍ y.2)) (by
    rintro x y x' y' ⟨g, h⟩ ⟨j, k⟩
    rw [← h, ← k, ← W.act_par, packet_act])

@[simp] lemma packet_ten (x : W A) (y : W B) :
    packet (x ⊗ᵍ y) = packet x + packet y := rfl

instance : AddCommMonoid (Packet W) where
  nsmul := nsmulRec
  add_assoc p q r := by
    cases p; cases q; cases r
    exact packet_eq.mpr ⟨_, W.act_assoc ..⟩
  add_comm p q := by
    cases p; cases q
    exact packet_eq.mpr ⟨_, W.act_swap ..⟩
  add_zero p := by
    cases p
    exact packet_eq.mpr ⟨_, W.act_unitor ..⟩
  zero_add p := by
    cases p with
    | packet A x =>
      exact (packet_eq.mpr ⟨_, W.act_swap (W.o F.unit) x⟩).trans
        (packet_eq.mpr ⟨_, W.act_unitor ..⟩)

@[simp] lemma packet_powPt (x : W A) (n : ℕ) : packet (powPt x n) = n • packet x := by
  induction n with
  | zero => rw [zero_smul]; rfl
  | succ n ih => rw [powPt_succ, packet_ten, ih, succ_nsmul']

end OAI.NumberTheory.HeckeWeil.G
