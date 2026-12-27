module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Trio
public import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Module.SnakeLemma

/-!
# Short exact sequences of trios

`Ses f g`: short exact on each term, in the format of
`Injective`, `Function.Exact`, `Surjective`.
We give the usual connecting homomorphisms (`δ01`, `δ12`),
long exact sequence, and naturality. We use the positive
connecting sign: lift, differentiate, read in left term.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

namespace Trio

open Function

variable {R : Type} [CommRing R] {A B C : Trio R}

lemma exact_d0' (A : Trio R) : Exact (LinearMap.ker A.d0).subtype A.d0' :=
  fun x => ⟨fun h => ⟨⟨x, congrArg Subtype.val h⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact Subtype.ext y.2⟩

lemma exact_q1 (A : Trio R) : Exact A.d0' A.q1 := fun _ => A.q1_eq_zero'

lemma exact_d1 (A : Trio R) : Exact A.Z.subtype A.d1 :=
  fun x => ⟨fun h => ⟨⟨x, h⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.2⟩

lemma exact_q2 (A : Trio R) : Exact A.d1 A.q2 := fun _ => A.q2_eq_zero

structure Ses (f : Hom A B) (g : Hom B C) : Prop where
  inj0 : Injective f.f0
  exact0 : Exact f.f0 g.f0
  surj0 : Surjective g.f0
  inj1 : Injective f.f1
  exact1 : Exact f.f1 g.f1
  surj1 : Surjective g.f1
  inj2 : Injective f.f2
  exact2 : Exact f.f2 g.f2
  surj2 : Surjective g.f2

namespace Ses

variable {f : Hom A B} {g : Hom B C} (h : Ses f g)
include h

lemma inj_h0 : Injective f.h0 := Map.h0_injective h.inj0

lemma exact_h0 : Exact f.h0 g.h0 := by
  intro y
  constructor
  · intro hy
    obtain ⟨x, hx⟩ := (h.exact0 _).mp (congrArg Subtype.val hy)
    have : A.d0 x = 0 := h.inj1 (by rw [← f.comm0, map_zero, hx]; exact y.2)
    exact ⟨⟨x, this⟩, Subtype.ext hx⟩
  · rintro ⟨x, rfl⟩
    exact Subtype.ext (h.exact0.apply_apply_eq_zero _)

lemma inj_z : Injective f.z := Map.z_injective h.inj1

lemma exact_z : Exact f.z g.z := by
  intro y
  constructor
  · intro hy
    obtain ⟨x, hx⟩ := (h.exact1 _).mp (congrArg Subtype.val hy)
    have : A.d1 x = 0 := h.inj2 (by rw [← f.comm1, map_zero, hx]; exact y.2)
    exact ⟨⟨x, this⟩, Subtype.ext hx⟩
  · rintro ⟨x, rfl⟩
    exact Subtype.ext (h.exact1.apply_apply_eq_zero _)

lemma exact_h1 : Exact f.h1 g.h1 := by
  intro y
  constructor
  · obtain ⟨u, rfl⟩ := B.q1_surjective y
    rw [g.h1_q1, C.exact_q1]
    rintro ⟨b, hb⟩
    obtain ⟨a, rfl⟩ := h.surj0 b
    rw [g.comm0'] at hb
    have : g.z (u - B.d0' a) = 0 := by rw [map_sub, hb, sub_self]
    obtain ⟨x, hx⟩ := (h.exact_z _).mp this
    exact ⟨A.q1 x, by rw [f.h1_q1, hx, map_sub, B.q1_d0', sub_zero]⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨u, rfl⟩ := A.q1_surjective x
    rw [f.h1_q1, g.h1_q1, h.exact_z.apply_apply_eq_zero, map_zero]

lemma exact_h2 : Exact f.h2 g.h2 := by
  intro y
  constructor
  · obtain ⟨u, rfl⟩ := B.q2_surjective y
    rw [g.h2_q2, C.exact_q2]
    rintro ⟨b, hb⟩
    obtain ⟨a, rfl⟩ := h.surj1 b
    rw [g.comm1] at hb
    have : g.f2 (u - B.d1 a) = 0 := by rw [map_sub, hb, sub_self]
    obtain ⟨x, hx⟩ := (h.exact2 _).mp this
    exact ⟨A.q2 x, by rw [f.h2_q2, hx, map_sub, B.q2_d1, sub_zero]⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨u, rfl⟩ := A.q2_surjective x
    rw [f.h2_q2, g.h2_q2, h.exact2.apply_apply_eq_zero, map_zero]

lemma surj_h2 : Surjective g.h2 := Map.h2_surjective h.surj2

/-- Positive connecting homomorphism. -/
def δ01 : C.H0 →ₗ[R] A.H1 :=
  SnakeLemma.δ' A.d0' B.d0' C.d0' _ _ h.exact0 _ _ h.exact_z
    (LinearMap.ext fun x => (f.comm0' x).symm)
    (LinearMap.ext fun x => (g.comm0' x).symm)
    _ C.exact_d0' _ A.exact_q1 h.surj0 h.inj_z

lemma δ01_eq (x : C.H0) (y : B.X0) (hy : g.f0 y = x.val)
    (z : A.Z) (hz : f.f1 z = B.d0 y) :
    h.δ01 x = A.q1 z := by
  unfold δ01
  apply SnakeLemma.δ'_eq (y := y) (hy := hy)
  exact Subtype.ext hz

lemma exact_h0_δ01 : Exact g.h0 h.δ01 := by
  unfold δ01
  apply SnakeLemma.exact_δ'_right (hι₂ := B.exact_d0')
  · rfl
  · exact Subtype.val_injective

lemma exact_δ01_h1 : Exact h.δ01 f.h1 := by
  unfold δ01
  apply SnakeLemma.exact_δ'_left (hπ₂ := B.exact_q1)
  · rfl
  · exact A.q1_surjective

private def δZ : C.Z →ₗ[R] A.H2 :=
  SnakeLemma.δ' A.d1 B.d1 C.d1 _ _ h.exact1 _ _ h.exact2
    (LinearMap.ext fun x => (f.comm1 x).symm)
    (LinearMap.ext fun x => (g.comm1 x).symm)
    _ C.exact_d1 _ A.exact_q2 h.surj1 h.inj2

private lemma exact_z_δZ : Exact g.z (δZ h) := by
  unfold δZ
  apply SnakeLemma.exact_δ'_right (hι₂ := B.exact_d1)
  · rfl
  · exact Subtype.val_injective

private lemma exact_δZ_h2 : Exact (δZ h) f.h2 := by
  unfold δZ
  apply SnakeLemma.exact_δ'_left (hπ₂ := B.exact_q2)
  · rfl
  · exact A.q2_surjective

/-- Positive connecting homomorphism. -/
def δ12 : C.H1 →ₗ[R] A.H2 :=
  C.lift1 (δZ h) (by
    intro x
    obtain ⟨b, rfl⟩ := h.surj0 x
    rw [g.comm0', (exact_z_δZ h).apply_apply_eq_zero])

private lemma δ12_q1 (x : C.Z) : h.δ12 (C.q1 x) = δZ h x :=
  rfl

lemma δ12_eq (x : C.Z) (y : B.X1) (hy : g.f1 y = x.val)
    (z : A.X2) (hz : f.f2 z = B.d1 y) :
    h.δ12 (C.q1 x) = A.q2 z := by
  rw [δ12_q1]
  unfold δZ
  apply SnakeLemma.δ'_eq (y := y) (hy := hy)
  exact hz

lemma exact_h1_δ12 : Exact g.h1 h.δ12 := by
  intro x
  constructor
  · obtain ⟨u, rfl⟩ := C.q1_surjective x
    rw [δ12_q1, exact_z_δZ h]
    rintro ⟨v, rfl⟩
    exact ⟨B.q1 v, g.h1_q1 v⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨v, rfl⟩ := B.q1_surjective y
    rw [g.h1_q1, δ12_q1, (exact_z_δZ h).apply_apply_eq_zero]

lemma exact_δ12_h2 : Exact h.δ12 f.h2 := by
  intro x
  rw [exact_δZ_h2 h]
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨C.q1 u, δ12_q1 h u⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨u, rfl⟩ := C.q1_surjective y
    exact ⟨u, (δ12_q1 h u).symm⟩

/-! ### Naturality -/

lemma δ01_lift (x : C.H0) :
    ∃ y : B.X0, g.f0 y = x.val ∧ ∃ z : A.Z, f.f1 z = B.d0 y := by
  obtain ⟨y, hy⟩ := h.surj0 x
  have : g.z (B.d0' y) = 0 := Subtype.ext (by
    rw [g.z_val, B.d0'_val, ← g.comm0, hy]
    exact x.2)
  obtain ⟨z, hz⟩ := (h.exact_z _).mp this
  exact ⟨y, hy, z, congrArg Subtype.val hz⟩

lemma δ12_lift (x : C.Z) :
    ∃ y : B.X1, g.f1 y = x.val ∧ ∃ z : A.X2, f.f2 z = B.d1 y := by
  obtain ⟨y, hy⟩ := h.surj1 x
  exact ⟨y, hy, (h.exact2 _).mp (by rw [← g.comm1, hy]; exact x.2)⟩

variable {S : Type} [CommRing S] {A' B' C' : Trio S}
  {f' : Hom A' B'} {g' : Hom B' C'} (h' : Ses f' g')
  {σ : R →+* S} (a : Map σ A A') (b : Map σ B B') (c : Map σ C C')

lemma δ01_naturality (hf : ∀ x, f'.f1 (a.f1 x) = b.f1 (f.f1 x))
    (hg : ∀ x, g'.f0 (b.f0 x) = c.f0 (g.f0 x)) (x) :
    h'.δ01 (c.h0 x) = a.h1 (h.δ01 x) := by
  obtain ⟨y, hy, z, hz⟩ := h.δ01_lift x
  rw [h.δ01_eq x y hy z hz, a.h1_q1]
  apply h'.δ01_eq _ (b.f0 y)
  · rw [hg, hy, c.h0_val]
  · rw [a.z_val, hf, hz, b.comm0]

lemma δ12_naturality (hf : ∀ x, f'.f2 (a.f2 x) = b.f2 (f.f2 x))
    (hg : ∀ x, g'.f1 (b.f1 x) = c.f1 (g.f1 x)) (x) :
    h'.δ12 (c.h1 x) = a.h2 (h.δ12 x) := by
  obtain ⟨x, rfl⟩ := C.q1_surjective x
  obtain ⟨y, hy, z, hz⟩ := h.δ12_lift x
  rw [h.δ12_eq x y hy z hz, a.h2_q2, c.h1_q1]
  apply h'.δ12_eq _ (b.f1 y)
  · rw [hg, hy, c.z_val]
  · rw [hf, hz, b.comm1]

end Ses
end Trio
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
