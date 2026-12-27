module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Meter

/-!
# Slot data for profiles

Interface for choosing slots, radices, restriction.
See the [laws for echoes](Part.lean) and the [sharpness results](VoiceAPI.lean).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter MeasureTheory
open scoped Topology

namespace BSD.P2.Tape
open H
variable {A : Arith}

variable (T : Tape A)

/-- Nonnegative profile, rational kernels at all widths,
kernel costs with affine asymptote of the expected slope. -/
structure Echo (p : Profile) : Prop extends T.Tuned p where
  limit : ∃ ξ, Tendsto (fun w => -cutDeg (T.kernel w p) - w * p.nu) atTop (𝓝 ξ)

def overtone (p : Profile) : ℝ :=
  limUnder atTop (fun w => -cutDeg (T.kernel w p) - w * p.nu)

lemma Echo.tendsto {T : Tape A} {p} (hp : T.Echo p) :
    Tendsto (fun w => -cutDeg (T.kernel w p) - w * p.nu)
      atTop (𝓝 (T.overtone p)) := by
  obtain ⟨ξ,h⟩ := hp.limit
  rw [overtone, h.limUnder_eq]
  exact h

namespace Choir

structure Arrangement where
  X (w : ℝ) (p : Profile) : A.C
  bundle (w p) : Bundle (X w p)
  ι (w p) : face (T.kernel w p) ⟶ X w p
  φ (r : Nat.Primes) (w v p) : X w p ⟶ X v p
  restrict (w p q) : X w p ⟶ X w q

variable {T} (S : Arrangement T)

structure Laws (p : Profile) : Prop where
  rank (w) : mass (S.X w p) = p.mu
  degree_ge (w) : w * p.nu + T.overtone p ≤ deg (S.X w p)
  degree {w} (hw : 0 ≤ w) : deg (S.X w p) = w * p.nu + T.overtone p

  mono_ι (w) : Mono (S.ι w p)
  mono_φ (r) {w v} (h : w ≤ v) : Mono (S.φ r w v p)
  self (r w) : S.φ r w w p = 𝟙 _
  comp (r) {w v u} (h : w ≤ v) (k : v ≤ u) :
    S.φ r w v p ≫ S.φ r v u p = S.φ r w u p
  commute (r s) {w v u v'} (h : w ≤ v) (k : v ≤ u) (e : v-w = u-v') :
    S.φ r w v p ≫ S.φ s v u p = S.φ s w v' p ≫ S.φ r v' u p
  face (r) {w v} (h : w ≤ v) :
    S.ι w p ≫ S.φ r w v p = faceMap (T.radix r w v) _ _ ≫ S.ι v p

  res_self (w) : S.restrict w p p = 𝟙 _
  res_comp {q t} (hq : T.Echo q) (ht : T.Echo t)
      (le1 : q ≤ᵐ[volume] p) (le2 : t ≤ᵐ[volume] q) (w) :
    S.restrict w p q ≫ S.restrict w q t = S.restrict w p t
  res_φ {q} (hq : T.Echo q) (le : q ≤ᵐ[volume] p)
      (r) {w v} (h : w ≤ v) :
    S.restrict w p q ≫ S.φ r w v q = S.φ r w v p ≫ S.restrict v p q
  res_face {q} (hq : T.Echo q) (le : q ≤ᵐ[volume] p) (w) :
    S.ι w p ≫ S.restrict w p q = faceMap (𝟙 _) _ _ ≫ S.ι w q

variable (T)

instance : Nonempty (Arrangement T) := by
  open MonoidalCategory in
  exact ⟨⟨fun _ _ => 𝟙_ _, fun _ _ => inferInstance,
    fun _ _ => 0, fun _ _ _ _ => 0, fun _ _ _ => 0⟩⟩

def arrangement : Arrangement T :=
  Classical.epsilon fun S => ∀ p, T.Echo p → Laws S p

end Choir
open Choir

/-- Slot in primal orientation. (`Echo` profiles.) -/
def slot (w : ℝ) (p : Profile) : A.C :=
  (arrangement T).X w p

instance (w p) : Bundle (T.slot w p) :=
  (arrangement T).bundle w p

/-- Comparison to the slot, from the tape divided by the saturated kernel. -/
def toSlot (w p) : face (T.kernel w p) ⟶ T.slot w p :=
  (arrangement T).ι w p

def eval (w p) : T.obj w ⟶ T.slot w p :=
  faceπ _ ≫ T.toSlot w p

def slotRadix (r : Nat.Primes) (w v p) : T.slot w p ⟶ T.slot v p :=
  (arrangement T).φ r w v p

/-- When `q ≤ p` a.e. -/
def slotRestrict (w p q) : T.slot w p ⟶ T.slot w q :=
  (arrangement T).restrict w p q

/-- A profile addressed in one box, with rational kernel and finite
degree asymptote. Here we say "box" regardless of field level:
a short band × height, all colors. Colors can be imposed by
reducing the profile inside this box. -/
structure Spoken (T : Tape A) (p : Profile) : Prop extends T.Echo p where
  small : ∃ x : ℝ, ∀ᵐ z ∂volume, p z ≠ 0 → z.t ∈ Set.Icc x (x + 0.54)

end BSD.P2.Tape

end OAI.NumberTheory.BirchSwinnertonDyer
