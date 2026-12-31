module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Side
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Light
public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Prints
import OAI.NumberTheory.Langlands.BlochKato.TP.ColorFactor

/-!
# Local representative matrices

`sheen ρ m` is a Light matrix of integer prints on rays: approximate
the values of ρ on absolute face representatives modulo p^m.
`Shows` is agreement on all rays of Light matrices with given (possibly
non-step) p-adic values mod p^m.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace ENV

open Local BKF

variable {p : ℕ} [Fact p.Prime] {I J H : Type}

/-- Ray of a matrix. -/
abbrev onRay (x : Ray p) (A : Matrix I J (Light p)) := A.map (Steps.eval x)

/-- Check a matrix congruence on rays. -/
theorem cong_of_onRay {d : Light p} {A B : Matrix I J (Light p)}
    (h : ∀ x, CongMat (d x) (onRay x A) (onRay x B)) : CongMat d A B :=
  .of_entry fun i j ↦ Steps.dvd_iff.mpr fun x ↦ (h x).entry i j

/-- Entries of A agree with a modulo p^m, at all rays. -/
def Shows (m : ℕ) (A : Matrix I J (Light p)) (a : Ray p → Matrix I J ℤ_[p]) : Prop :=
  ∀ x, CongMat ((p : AinfC p) ^ m) (onRay x A) ((a x).map (algebraMap _ _))

namespace Shows

variable {m n : ℕ} {A B : Matrix I J (Light p)} {a b : Ray p → Matrix I J ℤ_[p]}

theorem congr (h : Shows m A a) (e : ∀ x, a x = b x) : Shows m A b :=
  funext e ▸ h

theorem mono (h : Shows m A a) (le : n ≤ m) : Shows n A a :=
  fun x ↦ (h x).mono (pow_dvd_pow _ le)

theorem agree (h : Shows m A a) (k : Shows m B a) :
    CongMat ((p : Light p) ^ m) A B := by
  apply cong_of_onRay
  intro x
  change CongMat (Steps.eval x ((p : Light p) ^ m)) _ _
  rw [map_pow, map_natCast]
  exact (h x).trans (k x).symm

theorem one [DecidableEq I] : Shows m (1 : Matrix I I (Light p)) (fun _ ↦ 1) := by
  intro x
  rw [onRay, mmap_one, mmap_one]
  exact .refl

theorem mul [Fintype J] {C : Matrix J H (Light p)} {c}
    (h : Shows m A a) (k : Shows m C c) : Shows m (A * C) (fun x ↦ a x * c x) := by
  intro x
  rw [onRay, Matrix.map_mul, Matrix.map_mul]
  exact (h x).mul (k x)

end Shows

theorem Prints.map {m} {Z : Matrix I J ℤ} {a : Matrix I J ℤ_[p]}
    (h : Prints m Z a) {S : Type*} [CommRing S] (f : ℤ_[p] →+* S) :
    CongMat ((p : S) ^ m) (Z.map (Int.castRingHom _)) (a.map f) := by
  have he := h.padic.symm.map f
  have he' : (Z.map (Int.castRingHom _)).map f = Z.map (Int.castRingHom _) :=
    Matrix.ext fun _ _ ↦ map_intCast f _
  rwa [map_pow, map_natCast, he'] at he

open Raster

theorem step_face_side {X : Type*} (f : AbsGal ℚ → X) (hf : IsLocallyConstant f) :
    Step (fun w : Face p ↦ f w.side) := by
  obtain ⟨L,h⟩ := (eventually_factors_proj hf).exists
  obtain ⟨K,k⟩ := Face.step_side p L
  exact ⟨K, fun _ _ e ↦ h (k e)⟩

variable (ρ : AbsGal ℚ → Matrix I J ℤ_[p])

/-- A stencil of integer matrices on faces derived from values of ρ mod p^m.
Defined even if ρ wasn't continuous. -/
def stencil (m : ℕ) : Steps (Face p) (Matrix I J ℤ) := by
  classical
  exact if h : Step (fun w : Face p ↦ shot m (ρ w.side)) then
    ⟨_,h⟩ else Steps.const 0

/-- The corresponding Light matrix. -/
def sheen (m : ℕ) : Matrix I J (Light p) :=
  Matrix.of fun i j ↦ ⟨fun x ↦ stencil ρ m x.face i j,
    ((stencil ρ m).step.comp Ray.refining_face).map (fun A ↦ (A i j : AinfC p))⟩

theorem onRay_sheen (m) (x : Ray p) :
    onRay x (sheen ρ m) = (stencil ρ m x.face).map (Int.castRingHom _) := rfl

variable {ρ}

section
variable [Finite I] [Finite J]

theorem stencil_eq (h : Continuous ρ) (m) (w : Face p) :
    stencil ρ m w = shot m (ρ w.side) := by
  have hs : Step (fun w : Face p ↦ shot m (ρ w.side)) :=
    step_face_side _ ((locallyConstant_shot m).comp_continuous h)
  erw [stencil, dite_eq_left hs]
  rfl

theorem prints_stencil (h : Continuous ρ) (m) (w : Face p) :
    Prints m (stencil ρ m w) (ρ w.side) :=
  stencil_eq h m w ▸ prints_shot m _

theorem shows_sheen (h : Continuous ρ) (m) :
    Shows m (sheen ρ m) (fun x ↦ ρ x.face.side) := by
  intro x
  rw [onRay_sheen]
  exact (prints_stencil h m x.face).map _

theorem sheen_coherent (h : Continuous ρ) {m n : ℕ} (le : m ≤ n) :
    CongMat ((p : Light p) ^ m) (sheen ρ n) (sheen ρ m) :=
  ((shows_sheen h n).mono le).agree (shows_sheen h m)

end

section

variable [Finite I] [DecidableEq I] [Fintype J] {τ : AbsGal ℚ → Matrix J I ℤ_[p]}

theorem sheen_inverse (h : Continuous ρ) (k : Continuous τ)
    (e : ∀ g, ρ g * τ g = 1) (m) :
    CongMat ((p : Light p) ^ m) (sheen ρ m * sheen τ m) 1 :=
  (((shows_sheen h m).mul (shows_sheen k m)).congr (fun _ ↦ e _)).agree .one

end

open Filter

/-- The integer stencil factors through any sufficiently broad field. -/
theorem eventually_stencil (ρ : AbsGal ℚ → Matrix I J ℤ_[p]) (m) :
    ∀ᶠ L : GField in atTop, ∀ u v : Face p, u.loc L = v.loc L →
      stencil ρ m u = stencil ρ m v := by
  obtain ⟨K,h⟩ := (Face.step_iff _).mp (stencil ρ m).step
  exact (eventually_ge_atTop K).mono fun _ le _ _ e ↦ h (Face.loc_eq_below le e)

theorem sheen_piece {m} {Z : Matrix I J ℤ} {U : Sector p}
    (h : ∀ x ∈ U, stencil ρ m x.face = Z) :
    U.ind • sheen ρ m = U.ind • Z.map (Int.castRingHom _) := by
  apply Matrix.ext
  intro i j
  apply (U.idemp_mul_eq_iff _ _).mpr
  intro x hx
  change (stencil ρ m x.face i j : AinfC p) = Steps.eval x (Z i j : Light p)
  rw [map_intCast, h x hx]

end ENV
end OAI.NumberTheory.Langlands.BlochKato.TP
