module

public import OAI.NumberTheory.Langlands.Bose.Route
import OAI.NumberTheory.Langlands.Tensor.BasicOps

/-! # Steps between contexts -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Bose

open Tensor
open _root_.MeasureTheory Filter Topology


variable {K : Type} [Field K] {A : Type} [CommRing A] [Algebra K A] {B : Type} [CommRing B] [Algebra K B]
  {s : Back Space K A} {t : Back Space K B} {x : Sheet Space A} {z : Sheet Space B}

variable (σ : Stage Space K)

def Push (s : Back Space K A) (x : Sheet Space A) (t : Back Space K B)
    (z : Sheet Space B) (φ : A →ₐ[K] B) : Prop :=
  ∀ ⦃w c⦄, Pays σ.p s x w c → Pays σ.p t z (w.map φ) c

def Pull (s : Back Space K A) (x : Sheet Space A) (t : Back Space K B)
    (z : Sheet Space B) (φ : A →ₐ[K] B) : Prop :=
  ∀ ⦃w c⦄, Pays σ.p t z (w.map φ) c → Pays σ.p s x w c

structure Step (s : Back Space K A) (x : Sheet Space A) (t : Back Space K B)
    (z : Sheet Space B) (φ : A →ₐ[K] B) : Prop where
  push : Push σ s x t z φ
  pull : Pull σ s x t z φ

variable {σ} {D : Type} [CommRing D] [Algebra K D] {r : Back Space K D}
  {v : Sheet Space D} {φ : A →ₐ[K] B} {ψ : B →ₐ[K] D}

theorem Push.trans (h : Push σ s x t z φ) (k : Push σ t z r v ψ) :
    Push σ s x r v (ψ.comp φ) := by
  intro _ _ p
  have := k (h p)
  rw [Sheet.map_map] at this
  exact this

theorem Pull.trans (h : Pull σ s x t z φ) (k : Pull σ t z r v ψ) :
    Pull σ s x r v (ψ.comp φ) := by
  intro _ _ p
  apply h; apply k
  rw [Sheet.map_map]
  exact p

theorem Step.trans (h : Step σ s x t z φ) (k : Step σ t z r v ψ) :
    Step σ s x r v (ψ.comp φ) :=
  ⟨h.push.trans k.push, h.pull.trans k.pull⟩

theorem Step.refl : Step σ s x s x (AlgHom.id K A) where
  push := by intro _ _; rw [AlgHom.coe_id, Sheet.map_id]; exact id
  pull := by intro _ _; rw [AlgHom.coe_id, Sheet.map_id]; exact id

theorem Push.right (h : Push σ s x t z φ) (u) : Push σ s x t (z*u) φ :=
  fun _ _ p => (h p).right u

theorem Pull.of_bill (d : ℝ)
    (e : ∀ w, bill σ.p s (x*w) = bill σ.p t (z*w.map φ) + d) :
    Pull σ s x t z φ := by
  intro w c p u
  rw [mul_assoc, e, e, Sheet.map_mul_hom, ← mul_assoc, add_right_comm _ _ (c : EReal)]
  exact add_le_add (p _) le_rfl

theorem Pull.drop {u} (h : Pull σ s (x*u) t z φ)
    (f : Free σ.p s x u) (d : Under σ.p s 1 u) :
    Pull σ s x t z φ := by
  intro _ _ p
  simpa only [zero_add] using (pays_zero.mpr f).of_append (h p) d

namespace Push

variable (h : Push σ s x t z φ)
include h

theorem taps {y a} (k : Taps σ s x y a) : Taps σ t z (φ y) a := by
  have := h (pays_zero.mpr k.free)
  rw [tap_map] at this
  exact pays_zero.mp this

theorem covers {y F} (k : Covers σ s x y F) : Covers σ t z (φ y) F :=
  fun _ i => h.taps (k _ i)

theorem has {y} {C : Route} (k : C.Has σ s x y) : C.Has σ t z (φ y) := by
  obtain ⟨u, e, k⟩ := k
  exact ⟨fun i => φ (u i), by rw [← map_sum, e], fun i => h.covers (k i)⟩

end Push

abbrev Roots.lift (K) [Field K] (A) [CommRing A] [Algebra K A] (ι) :
    A →ₐ[K] MvPolynomial ι A := IsScalarTower.toAlgHom K _ _

open MvPolynomial in
theorem Roots.push {ι} [Fintype ι] (R : Roots Space ι) :
    Push σ s x (R.extend σ.b s) (x.map C) (Roots.lift K A ι) := by
  intro w c p u
  change bill _ _ (x.map C * w.map C * _) ≤ _
  rw [← Sheet.map_mul_hom, R.bill_extend, R.bill_extend, R.lower_mul, R.lower_mul]
  exact p _

end OAI.NumberTheory.Langlands.Bose
