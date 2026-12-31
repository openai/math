module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Anvil

/-!
# A pattern stencil for horizontal motion

We fix a finite collection of rays. For each print we hire an array, with the
columns indexed by our rays. The year print (tray, value) determines array,
badges, and all raw grid geometry.

Bare applications use the coordinates of a face; paid applications all rays
of a fitting counter. In either case the geometry of each axis is determined
before we pick the fee books.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
open LatticeModifications PIT Supply Probe

structure Pattern (σ D : Type) [AddCommGroup D] where
  face : Face
  index : σ ↪ ℕ
  dim : σ → ℕ
  width : σ → Qty
  fee : σ → (ℚ →+ D)

namespace Pattern

variable {σ D : Type} [AddCommGroup D] (p : Pattern σ D)

def ray (I : Type) (a : σ) : ℚ →+ Entry I D where
  toFun t := ⟨t • p.width a, fun _ => t • p.width a, p.fee a t⟩
  map_zero' := by simp; rfl
  map_add' := by intros; simp [add_smul]; rfl

abbrev shape (a : σ) : Blueprint := ⟨p.dim a, p.width a, none⟩

abbrev line := Line ℚ p.dim

abbrev mark (t : Print) := t.tray.mark p.face

abbrev mold (t : Print) (a : σ) : Mold :=
  .fit (Design.plan t) (p.index a) p.face (p.shape a)

end Pattern

/-- Material input, year by year. We specify the coins for all rays and pitches.
Only the pitch of the mold is consumed on each ray. -/
structure Ink (σ : Type) {B : Bench} (R : Graded B.N Grade) where
  aux : ℝ → B.N
  coin (a : σ) (pitch : ℕ) (A : Tokens) : R.Mover A

namespace Pattern
variable {σ D : Type} [AddCommGroup D] (p : Pattern σ D)

section
variable {B : Bench} {R : Graded B.N Grade} (t : Print) (x : Ink σ R)

abbrev smith (a : σ) : Smith R := ⟨x.aux, x.coin a (p.mold t a).k⟩

abbrev capsule (a : σ) := (p.mold t a).capsule (p.shape a) (p.smith t x a)

end

variable {I : Type} {M : Machine I}
variable (t : I → Print) (x : ∀ i, Ink σ (M.R i))

abbrev Policy (σ : Type) (M : Machine I) :=
  σ → ∀ i, ℕ → ButtonPass (M.R i)

def permissive (σ : Type) (M : Machine I) : Policy σ M :=
  fun _ _ _ _ _ => True

@[instance_reducible]
def forge (r : Policy σ M) (a : σ) : Forge M where
  n := p.dim a
  x := p.width a
  allow i k _ := r a i k

def wheel (r : Policy σ M) : Forge.Wheel (p.forge r) :=
  fun a i => p.capsule (t i) (x i) a

def stamp : Stamp M :=
  ⟨fun i => p.mark (t i), fun i => (x i).aux (t i).value⁻¹⟩

def count [Finite σ] : Abacus M D p.line :=
  ⟨p.stamp t x, (p.wheel t x (permissive σ M)).ruler (p.ray I)⟩

end Pattern

namespace Design
variable (d : Design)

abbrev pattern : Pattern d.f Idle where
  face := d.f
  index := ⟨Encodable.encode, Encodable.encode_injective⟩
  dim := d.f.degrees d.s
  width := d.f.rays
  fee _ := 0

abbrev ink {B : Bench} {R : Graded B.N Grade} (x : Smith R) : Ink d.f R :=
  ⟨x.aux, fun _ _ => x.coin⟩

lemma anvil_eq_count {I : Type} {M : Machine I}
    (t : I → Print) (x : ∀ i, Smith (M.R i)) :
    d.anvil t x = d.pattern.count t (fun i => d.ink (x i)) :=
  rfl

end Design
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
