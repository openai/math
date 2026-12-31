module

public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Topology.Sets.Closeds
import Mathlib.RingTheory.Localization.Ideal

/-!
# Compatible masks

Ideals of identity-testing on pure branches at each level; as the level
increases, each test is weakened but they remain jointly faithful. If
each clopen can be masked up to a scalar on some level, this specifies
Boolean masks after localization. Any cleared-mask identity may also be
tested before localization.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.R

open TopologicalSpace Classical

variable {A : Type*} [CommRing A]

structure Prism (Λ G : Type*) [SemilatticeSup Λ] (z : A) where
  view : Λ → G → Ideal A
  mono {i j : Λ} (h : i ≤ j) (g : G) : view i g ≤ view j g
  saturated (i : Λ) (g : G) (a : A) : z*a ∈ view i g → a ∈ view i g
  detect (i : Λ) (a : A) : (∀ g, a ∈ view i g) → a = 0

namespace Prism

variable {Λ G : Type*} [SemilatticeSup Λ] [TopologicalSpace G] {z : A}
  (P : Prism Λ G z)

@[expose] def Shows (i : Λ) (U : Clopens G) (a b : A) : Prop :=
  ∀ g, (g ∈ U → b - a ∈ P.view i g) ∧ (g ∉ U → b ∈ P.view i g)

@[expose] def Resolves (i : Λ) (U : Clopens G) : Prop :=
  ∃ (a b : A) (n : ℕ), a ∣ z^n ∧ P.Shows i U a b

@[expose] def Enough : Prop :=
  ∀ U, ∃ i, P.Resolves i U

variable {L : Type*} [CommRing L] [Algebra A L] [IsLocalization.Away z L]
local notation "ℓ" => algebraMap A L

private lemma unit : IsUnit (ℓ z) :=
  IsLocalization.map_units L (⟨z,1,pow_one z⟩ : Submonoid.powers z)

private abbrev test (i : Λ) (g : G) := Ideal.Quotient.mk ((P.view i g).map ℓ)

omit [TopologicalSpace G] in
private lemma check (i : Λ) (g : G) (a : A) : P.test i g (ℓ a) = 0 ↔ a ∈ P.view i g := by
  rw [Ideal.Quotient.eq_zero_iff_mem]
  refine ⟨fun h => ?_, Ideal.mem_map_of_mem _⟩
  rw [IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers z)] at h
  obtain ⟨_,⟨n,rfl⟩,h⟩ := h
  change z^n * a ∈ _ at h
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ',mul_assoc] at h
    exact ih (P.saturated _ _ _ h)

omit [TopologicalSpace G] in
private lemma separate (i : Λ) (x y : L) (h : ∀ g, P.test i g x = P.test i g y) : x = y := by
  obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj z (x-y)
  have he : a = 0 := by
    refine P.detect i _ fun g => ?_
    rw [← P.check (L := L), ← ha, map_mul, map_sub, h, sub_self, zero_mul]
  rw [he,map_zero,sub_mul,sub_eq_zero] at ha
  exact (unit.pow n).mul_right_cancel ha

private def Lit (i : Λ) (U : Clopens G) (x : L) : Prop :=
  ∀ g, P.test i g x = if g ∈ U then 1 else 0

variable {P} {i j : Λ} {U : Clopens G} {x y : L} {a b : A}

omit [IsLocalization.Away z L] in
private lemma Lit.mono (h : P.Lit i U x) (e : i ≤ j) : P.Lit j U x := by
  intro g
  have hi : P.test i g x = P.test i g (if g ∈ U then 1 else 0) := by rw [h g]; split <;> simp
  have hj : P.test j g x = P.test j g (if g ∈ U then 1 else 0) :=
    Ideal.Quotient.eq.mpr (Ideal.map_mono (P.mono e g) (Ideal.Quotient.eq.mp hi))
  rw [hj]; split <;> simp

private lemma Lit.unique (hx : P.Lit i U x) (hy : P.Lit j U y) : x = y := by
  refine P.separate (i ⊔ j) x y fun g => ?_
  rw [hx.mono le_sup_left g, hy.mono le_sup_right g]

private lemma Shows.value (h : P.Shows i U a b) (g : G) :
    P.test i g (ℓ b) = if g ∈ U then P.test i g (ℓ a) else 0 := by
  split
  · rw [← sub_eq_zero, ← map_sub, ← map_sub, P.check]
    exact (h g).1 ‹_›
  · exact (P.check ..).mpr ((h g).2 ‹_›)

private lemma Resolves.exists_lit (h : P.Resolves i U) : ∃ x : L, P.Lit i U x := by
  obtain ⟨a,b,n,hz,hs⟩ := h
  obtain ⟨w,hw⟩ : ℓ a ∣ 1 := by
    refine (map_dvd ℓ hz).trans ?_
    rw [map_pow]
    exact (unit.pow n).dvd
  refine ⟨ℓ b * w,fun g => ?_⟩
  rw [map_mul, hs.value g]
  split
  · rw [← map_mul, ← hw, map_one]
  · rw [zero_mul]

namespace Enough

variable (h : P.Enough)

include h in
private lemma exists_lit (U : Clopens G) : ∃ x : L, ∃ i, P.Lit i U x :=
  let ⟨_,hi⟩ := h U
  let ⟨_,hx⟩ := hi.exists_lit (L := L)
  ⟨_,_,hx⟩

def mask (U : Clopens G) : L := (h.exists_lit U).choose

private lemma lit (U : Clopens G) : ∃ i, P.Lit i U (h.mask (L := L) U) :=
  (h.exists_lit U).choose_spec

private lemma eq (hx : P.Lit i U x) : h.mask U = x :=
  let ⟨_,hi⟩ := h.lit (L := L) U
  hi.unique hx

lemma shows_iff (hr : P.Resolves i U) :
    P.Shows i U a b ↔ ℓ b = ℓ a * h.mask U := by
  obtain ⟨x,hx⟩ := hr.exists_lit (L := L)
  rw [h.eq hx]
  constructor
  · intro hs
    refine P.separate i _ _ fun g => ?_
    rw [map_mul,hx g,hs.value g]
    split <;> simp
  · intro he g
    constructor <;> intro hg <;>
      simp [← P.check (L := L),he,hx g,hg]

lemma mask_bot : h.mask (L := L) ⊥ = 0 :=
  let ⟨i,_⟩ := h ⊥
  h.eq (i := i) fun g => by rw [ite_eq_right (show g ∉ (⊥ : Clopens G) from id),map_zero]

lemma mask_top : h.mask (L := L) ⊤ = 1 :=
  let ⟨i,_⟩ := h ⊤
  h.eq (i := i) fun g => by rw [ite_eq_left (show g ∈ (⊤ : Clopens G) from trivial),map_one]

lemma mask_inf (U V : Clopens G) : h.mask (L := L) (U ⊓ V) = h.mask U * h.mask V := by
  obtain ⟨i,hi⟩ := h.lit (L := L) U
  obtain ⟨j,hj⟩ := h.lit (L := L) V
  refine h.eq (i := i ⊔ j) fun g => ?_
  rw [map_mul,hi.mono le_sup_left g,hj.mono le_sup_right g]
  simp only [show g ∈ U ⊓ V ↔ g ∈ U ∧ g ∈ V from Iff.rfl, ite_and]
  split <;> simp

lemma mask_compl (U : Clopens G) : h.mask (L := L) Uᶜ = 1 - h.mask U := by
  obtain ⟨i,hi⟩ := h.lit (L := L) U
  refine h.eq (i := i) fun g => ?_
  rw [map_sub,map_one,hi g]
  simp only [show g ∈ Uᶜ ↔ g ∉ U from Iff.rfl, ite_not]
  split <;> simp

end Enough
end Prism
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.R
