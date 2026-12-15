module

public import OAI.NumberTheory.Beal.Jets.LateGhost
public import Mathlib.Order.Filter.Finite

/-!
# Witt vectors of germs to germs of truncated Witt vectors

Simple infrastructure for local jet coefficient maps. We use dependent
ring families (the stage ring varies).
-/

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.ABC.Witt Filter

variable {ι : Type}
variable (u : Filter ι) (X : ι → Type) [∀ i, CommRing (X i)]

private def germIdeal : Ideal (∀ i, X i) where
  carrier := {x | ∀ᶠ i in u, x i = 0}
  zero_mem' := Eventually.of_forall fun _ => rfl
  add_mem' := by
    intro x y hx hy
    exact (hx.and hy).mono fun i hi => by simp [hi]
  smul_mem' := by
    intro c x hx
    exact hx.mono fun i hi => by simp [hi]

def GermRing : Type :=
  (∀ i, X i) ⧸ germIdeal u X
deriving CommRing

namespace GermRing

variable {X}

def mk : (∀ i, X i) →+* GermRing u X := Ideal.Quotient.mk _

lemma surj : Function.Surjective (mk u (X := X)) :=
  Ideal.Quotient.mk_surjective

variable {u}

lemma eq_zero {x : ∀ i, X i} :
    mk u x = 0 ↔ ∀ᶠ i in u, x i = 0 :=
  Ideal.Quotient.eq_zero_iff_mem

lemma eq {x y : ∀ i, X i} :
    mk u x = mk u y ↔ ∀ᶠ i in u, x i = y i := by
  rw [← sub_eq_zero, ← map_sub, eq_zero]
  simp [sub_eq_zero]

lemma cast_zero {n : ℕ} (h : ∀ i, (n : X i) = 0) :
    (n : GermRing u X) = 0 := by
  rw [← map_natCast (mk u), eq_zero]
  simpa only [Pi.natCast_apply] using Eventually.of_forall h

variable {Y : ι → Type} [∀ i, CommRing (Y i)]

def map (f : ∀ i, X i →+* Y i) : GermRing u X →+* GermRing u Y :=
  Ideal.Quotient.lift _ ((mk u).comp (RingHom.pi fun i => (f i).comp (Pi.evalRingHom X i)))
    (fun _ hx => eq_zero.mpr (hx.mono fun i hi => (congrArg (f i) hi).trans (map_zero _)))

@[simp] lemma map_mk (f : ∀ i, X i →+* Y i) (x : ∀ i, X i) :
    map f (mk u x) = mk u (fun i => f i (x i)) := by
  rw [map]
  exact Ideal.Quotient.lift_mk ..

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

private def rawW : W p n (∀ i, X i) →+* GermRing u (fun i => W p n (X i)) :=
  (mk u).comp (RingHom.pi fun i => W.map (Pi.evalRingHom X i))

private def descW : W p n (GermRing u X) →+* GermRing u (fun i => W p n (X i)) :=
  RingHom.liftOfSurjective (W.map (p := p) (s := n) (mk (X := X) u))
    (W.map_surj (p := p) (n := n) (mk (X := X) u) (surj u (X := X))) ⟨rawW, by
    intro x hx
    rw [RingHom.mem_ker] at hx ⊢
    have h : ∀ᶠ i in u, ∀ j, x.slot j i = 0 := by
      refine eventually_all.mpr fun j => eq_zero.mp ?_
      rw [← W.slot_map, hx, W.slot_zero]
    exact eq_zero.mpr (h.mono fun i hi => W.ext fun j => (hi j).trans (W.slot_zero _).symm)⟩

private lemma descW_map (x : W p n (∀ i, X i)) :
    descW (W.map (mk u) x) = rawW x :=
  RingHom.liftOfSurjective_comp_apply ..

def witt : WittVector p (GermRing u X) →+* GermRing u (fun i => W p n (X i)) :=
  descW.comp W.ofFull

lemma witt_teich (x : ∀ i, X i) :
    witt (n := n) (WittVector.teichmuller p (mk u x)) =
      mk u (fun i => W.teich (x i)) := by
  change descW (W.teich (mk u x)) = _
  rw [← W.map_teich, descW_map, rawW]
  simp only [RingHom.comp_apply]
  refine congrArg (mk u) (funext fun i => W.map_teich (Pi.evalRingHom X i) x)

end GermRing
end OAI.NumberTheory.Beal.Jets
