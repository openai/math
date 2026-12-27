module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Morphism
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FrameGrid.BlochPt

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

namespace FrameGrid

variable {R S A B : Type} [CommRing R] [CommRing S] [AddCommGroup A] [AddCommGroup B]
variable {P : FrameGrid R A A} {Q : FrameGrid S B B} {r : ℕ}

/-- Points to be marked, and chosen lifts. -/
@[ext] structure Seat (P : FrameGrid R A A) (r : ℕ) where
  y : Fin r → A
  h : Fin r → Fin r → P.E
  fst (i j) : P.fst (h i j) = y i
  snd (i j) : P.snd (h i j) = y j

namespace Seat

attribute [simp] fst snd

/-- The free mark lattice. -/
abbrev Row (r : ℕ) := Fin r → ℤ

def dot (y : Fin r → A) : Row r →+ A :=
  AddMonoidHom.mk' (fun z => ∑ i, z i • y i) (fun _ _ => by simp [add_smul,Finset.sum_add_distrib])

theorem dot_apply (y : Fin r → A) (z) : dot y z = ∑ i, z i • y i := rfl

@[simp] theorem dot_single (y : Fin r → A) (i a) : dot y (Pi.single i a) = a • y i := by
  simp [dot_apply,Pi.single_apply]

variable (M : Seat P r)

def point : Row r →+ A := dot M.y

abbrev J := P.BlochPt M.y

def hit (i : Fin r) : M.J := ⟨M.y i,M.h i,M.fst i,M.snd i⟩

def u : Row r →+ M.J := dot M.hit

/-- Generation test modulo n. -/
def Generates (n : ℕ) : Prop :=
  ∀ x : M.J, ∃ z : Row r, ∃ w, x = n • w + M.u z

@[simp] theorem point_single (i a) : M.point (Pi.single i a) = a • M.y i := dot_single ..
@[simp] theorem u_single (i a) : M.u (Pi.single i a) = a • M.hit i := dot_single ..
@[simp] theorem hit_base (i) : (M.hit i).base = M.y i := rfl
@[simp] theorem hit_frame (i j) : (M.hit i).frame j = M.h i j := rfl

@[simp] theorem u_base (z) : (M.u z).base = M.point z := by
  simp [u,dot_apply,point]

theorem u_frame (z j) : (M.u z).frame j = P.h.sum (M.y j) (fun i => P.h.mul (z i) (M.h i j)) := by
  simp [u,dot_apply]

abbrev tor := BlochPt.torus P M.y

@[instance_reducible]
def image {φ : Rˣ →* Sˣ} {g : A →+ B} (F : P.Hom Q φ g g) : Seat Q r where
  y i := g (M.y i)
  h i j := F.app (M.h i j)
  fst := by simp
  snd := by simp

end Seat

end FrameGrid

namespace Biext

variable {R S : Type} [CommRing R] [CommRing S] {G : GS R} (B : Biext G G) {r : ℕ}

/-- Extending markings to points over another ring. -/
@[instance_reducible]
def atSeat (M : (B.obj (.id R)).Seat r) (f : R →+* S) : (B.obj f).Seat r :=
  M.image (B.mapHom f rfl)

end Biext
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
