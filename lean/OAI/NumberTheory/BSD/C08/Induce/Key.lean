module

public import OAI.NumberTheory.BSD.C07.Profile.Masks
public import OAI.NumberTheory.BSD.C08.Diag.Cost
import OAI.NumberTheory.BSD.C03.Ops

public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage OAI.NumberTheory.HeckeWeil.AR Function

namespace OAI.NumberTheory.BSD
open AC

/-- A key to index both box slots and profile slots. -/
inductive SlotKey (G : PhaseGroup)
  | full
  | part (P : Profile G)

variable {G : PhaseGroup}

@[expose] def SlotKey.profile (K : SlotKey G) (B : Box) : Profile G :=
  match K with
  | .full => B.profile G
  | .part P => P

@[simp] theorem SlotKey.profile_full (G : PhaseGroup) (B : Box) :
    (SlotKey.full : SlotKey G).profile B = B.profile G := rfl

@[simp] theorem SlotKey.profile_part (P : Profile G) (B : Box) :
    (SlotKey.part P).profile B = P := rfl

structure Cost.KeyRegular (c : Cost G) (B : Box) (K : SlotKey G) : Prop where
  le : K.profile B ≤ B.profile G
  regular : c.Regular (K.profile B)

variable {A : AC} {pr : Set Nat.Primes} {x : RDiag A pr}

namespace Masks

/-- Auxiliary: quotient by a good cut. -/
def keyQuot (C : A.Bundle) (X : C.Cut) : Σ D : A.Bundle, C ⟶ᵦ D :=
  open Classical in
  if h : C.Good X then ⟨C.quot X h, C.proj X h⟩ else ⟨C, C.id⟩

variable (M : Masks x G)

structure BagGood (B : Box) (K : SlotKey G) : Prop where
  le : K.profile B ≤ B.profile G
  lsc : (K.profile B).Lsc
  slotGood : M.SlotGood B (K.profile B)

variable (B : Box) (K : SlotKey G) (w : ℝ)

@[implicit_reducible, expose]
def bag (B : Box) (K : SlotKey G) (w : ℝ) : A.Bundle :=
  match K with
  | .full => x.slot B w
  | .part P => (keyQuot (x.slot B w) (M.slotKer B w P)).1

@[expose]
def bagProj (B : Box) (K : SlotKey G) (w : ℝ) :
    x.slot B w ⟶ᵦ M.bag B K w :=
  match K with
  | .full => (x.slot B w).id
  | .part P => (keyQuot (x.slot B w) (M.slotKer B w P)).2

theorem bag_full :
    M.bag B .full w = x.slot B w := rfl

theorem bagProj_full :
    M.bagProj B .full w = (x.slot B w).id := rfl

private theorem keyQuot_surj (C : A.Bundle) (X : C.Cut) :
    Surjective (keyQuot C X).2.obj ∧ Surjective (keyQuot C X).2.fiber := by
  unfold keyQuot
  by_cases h : C.Good X
  · rw [dite_eq_left h]
    exact ⟨(C.sat X).proj_surjective, X.proj_surjective⟩
  · rw [dite_eq_right h]
    exact ⟨fun a => ⟨a, rfl⟩, fun b => ⟨b, rfl⟩⟩

theorem bagProj_surjective : Surjective (M.bagProj B K w).obj := by
  cases K with
  | full => exact fun a => ⟨a, rfl⟩
  | part P => exact (keyQuot_surj (x.slot B w) (M.slotKer B w P)).1

theorem bagProj_fiber_surjective : Surjective (M.bagProj B K w).fiber := by
  cases K with
  | full => exact fun a => ⟨a, rfl⟩
  | part P => exact (keyQuot_surj (x.slot B w) (M.slotKer B w P)).2

private theorem keyQuot_ker (C : A.Bundle) (X : C.Cut) (h : C.Good X) :
    (keyQuot C X).2.fiber.ker = X := by
  rw [keyQuot, dite_eq_left h]
  exact X.ker_proj

theorem ker_bagProj_part (P : Profile G) (h : (x.slot B w).Good (M.slotKer B w P)) :
    (M.bagProj B (.part P) w).fiber.ker = M.slotKer B w P :=
  keyQuot_ker _ _ h

@[expose]
def brad (B : Box) (K : SlotKey G) (p : pr) {a b : ℝ} (h : a ≤ b) :
    M.bag B K a ⟶ᵦ M.bag B K b :=
  match K with
  | .full => x.srad B p h
  | .part P =>
    letI : Nonempty (M.bag B (.part P) a ⟶ᵦ M.bag B (.part P) b) := ⟨0⟩
    Classical.epsilon fun f => M.bagProj B (.part P) b ∘ᵦ x.srad B p h =
      f ∘ᵦ M.bagProj B (.part P) a

theorem bagProj_rad_of_exists (p : pr) {a b : ℝ} (h : a ≤ b)
    (e : ∃ f, M.bagProj B K b ∘ᵦ x.srad B p h = f ∘ᵦ M.bagProj B K a) :
    M.bagProj B K b ∘ᵦ x.srad B p h = M.brad B K p h ∘ᵦ M.bagProj B K a := by
  cases K with
  | full =>
    change (x.slot B b).id ∘ᵦ x.srad B p h = x.srad B p h ∘ᵦ (x.slot B a).id
    rw [Bundle.Hom.id_comp, Bundle.Hom.comp_id]
  | part P => exact Classical.epsilon_spec e

@[expose, implicit_reducible]
def bagRad (B : Box) (K : SlotKey G) : RadDiag A pr :=
  RadDiag.mk (M.bag B K) (fun p _ _ h => M.brad B K p h)

theorem bagRad_full : M.bagRad B .full = x.slotRad B := rfl

/-- Bag laws at a key (too early to identify `M.law` with Haar). -/
structure BagLaw [A.Tensor] (V : PlaceEnv A pr) (B : Box) (K : SlotKey G) : Prop where
  ker_bagProj (w : ℝ) :
    (M.bagProj B K w).fiber.ker = M.slotKer B w (K.profile B)
  bagProj_rad (p : pr) {a b : ℝ} (h : a ≤ b) :
    M.bagProj B K b ∘ᵦ x.srad B p h = M.brad B K p h ∘ᵦ M.bagProj B K a
  sharp (p : pr) {a b : ℝ} (h : a ≤ b) :
    (M.brad B K p h).Sharp (V.place p)
  radLaw : (M.bagRad B K).RadLaw
  rank_law (w : ℝ) :
    (M.bag B K w).rank = x.rho * M.law.mass (K.profile B)
  mass_law (w v : ℝ) :
    (M.bag B K v).mass =
      (M.bag B K w).mass + (v - w) * (x.rho * M.law.comass (K.profile B))
  mass_eq (w : ℝ) :
    (M.bag B K w).mass = M.slotCost B w (K.profile B)

end Masks

class BagAPI : Prop where
  bagGood_full {A : AC} [A.Tensor] [A.TorsionComplete] {pr} {V : PlaceEnv A pr}
      {x : RDiag A pr} {G : PhaseGroup} {M : Masks x G} (h : M.Base V) (B : Box) :
    M.BagGood B .full
  bagLaw {A : AC} [A.Tensor] [A.TorsionComplete] {pr} {V : PlaceEnv A pr}
      {x : RDiag A pr} {G : PhaseGroup} {M : Masks x G} (h : M.Base V)
      {B : Box} {K : SlotKey G} (hk : M.BagGood B K) :
    M.BagLaw V B K

namespace Masks.Base
export BagAPI (bagGood_full bagLaw)
end Masks.Base

end OAI.NumberTheory.BSD
