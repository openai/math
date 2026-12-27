module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Device
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Label

/-!
# Gates: emission and thermal anchors

Basic definitions, including the translation-only form of estimate EA
(`Device.EA`), the shear test `Emit`, `Device.Coil` (anchors with controlled
permutation and EA), and the structure `Therm` supporting the full calculus.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory MonoidalCategory
open BSD.P2.Count

namespace BSD.H2

universe u

namespace Label

variable {σ : Option Scale} {A B : Label σ}

/-- Shear as an isomorphism. -/
def S (f : Map A B) : A ⊗ B ≅ A ⊗ B :=
  iso (shear f).e

@[simp] theorem S_hom (f : Map A B) : (S f).hom = shear f := rfl

@[simp] theorem S_inv_apply (f : Map A B) (n) (x : (A ⊗ B) n) :
    (S f).inv n x = (x.1, x.2 + -f n x.1) := rfl

def control (g : ∀ n, A n → Equiv.Perm (B n)) : A ⊗ B ≅ A ⊗ B :=
  iso (controlled g).e

@[simp] theorem control_apply (g : ∀ n, A n → Equiv.Perm (B n)) (n) (x : (A ⊗ B) n) :
    (control g).hom n x = (x.1, g n x.1 x.2) := rfl

end Label

open Label (Map)

section

variable {σ : Option Scale} {A B : Label σ} {X : Device (Label σ)}

/-- Shear displacement at a tensor of states. -/
def displacement (x : X.pt A) (f : Map A B) (y : X.pt B) : ℝ :=
  dist (Label.S f ◃ (x ⊗ₛ y)) (x ⊗ₛ y)

/-- Emission `x →[f] y`. -/
def Emit (x : X.pt A) (f : Map A B) (y : X.pt B) : Prop :=
  Label.S f ◃ (x ⊗ₛ y) = x ⊗ₛ y

abbrev Emits (x y : X.pt A) : Prop := Emit x (fun _ a => a) y

@[simp] theorem displacement_eq_zero (x : X.pt A) (f : Map A B) (y : X.pt B) :
    displacement x f y = 0 ↔ Emit x f y := dist_eq_zero

namespace Device

/-- Translation-only estimate EA for the family `c`. -/
def EA (c : X.Family) : Prop :=
  ∀ ⦃A B C⦄ (f : Map A B) (g : Map B C) (x : X.pt A),
    displacement x (fun n => g n ∘ f n) (c C) ≤ 4 * displacement x f (c B)

/-- Every controlled permutation fixes `c A ⊗ d B`. -/
def Control (c d : X.Family) : Prop :=
  ∀ ⦃A B⦄ (g : ∀ n, A n → Equiv.Perm (B n)),
    Label.control g ◃ (c A ⊗ₛ d B) = c A ⊗ₛ d B

theorem Control.emit {c d : X.Family} (h : Control c d) (f : Map A B) :
    Emit (c A) f (d B) :=
  h (fun n a => Equiv.addRight (f n a))

theorem EA.emit {c : X.Family} (h : EA c) {C : Label σ}
    {x : X.pt A} {f : Map A B} (hf : Emit x f (c B)) (g : Map B C) :
    Emit x (fun n => g n ∘ f n) (c C) := by
  rw [← displacement_eq_zero]
  exact le_antisymm ((h f g x).trans (by rw [(displacement_eq_zero ..).mpr hf, mul_zero]))
    dist_nonneg

/-- Coherent anchor families on a temperature range, with control and EA. -/
structure Coil (S : Set ℝ) (c : ℝ → X.Family) : Prop where
  coherent (t : ℝ) (ht : t ∈ S) : Coherent (c t)
  control {s t : ℝ} (hs : s ∈ S) (ht : t ∈ S) (h : t ≤ s) : Control (c s) (c t)
  ea (t : ℝ) (ht : t ∈ S) : EA (c t)

end Device
end

/-- Device with anchors and jointly injective tensor on states.
Used for the gate calculus (selected states). -/
structure Therm (σ : Scale) extends Device.{0,0,u} (Label σ) where
  c : ℝ → toDevice.Family
  coil : Device.Coil Set.univ c
  c_eq {A : Label σ} (h : A.rate = 0) (s t : ℝ) : c s A = c t A
  ten_injective {A B : Label σ} {x x' : pt A} {y y' : pt B}
    (h : ten x y = ten x' y') : x = x' ∧ y = y'

namespace Therm
variable {σ : Scale} (T : Therm σ) {A B : Label σ}

theorem coherent (t : ℝ) : Device.Coherent (T.c t) :=
  T.coil.coherent t trivial

theorem control {s t : ℝ} (h : t ≤ s) : Device.Control (T.c s) (T.c t) :=
  T.coil.control trivial trivial h

theorem ea (t : ℝ) : Device.EA (T.c t) :=
  T.coil.ea t trivial

@[simp] theorem act_c (t : ℝ) (e : A ≅ B) :
    e ◃ T.c t A = T.c t B := (T.coherent t).act e

theorem c_tensor (t : ℝ) (A B : Label σ) :
    T.c t (A ⊗ B) = T.c t A ⊗ₛ T.c t B :=
  (T.coherent t).tensor A B

/-- Lower cap at temperature `t`. -/
def Low (t : ℝ) (x : T.pt A) : Prop :=
  Emits x (T.c t A)

/-- Upper cap at temperature `t`. -/
def High (t : ℝ) (x : T.pt A) : Prop :=
  Emits (T.c t A) x

def Lower (x : T.pt A) : Prop := ∃ t, T.Low t x
def Upper (x : T.pt A) : Prop := ∃ t, T.High t x

/-- Bounds by two temperatures. We use this even for states
which aren't yet known to be emitters. -/
structure Bounds (a b : ℝ) (x : T.pt A) : Prop where
  low : T.Low a x
  high : T.High b x

structure Capped (x : T.pt A) : Prop where
  lower : T.Lower x
  upper : T.Upper x

structure Emitter (x : T.pt A) : Prop extends T.Capped x where
  self_emit : Emits x x

theorem low_c {s t : ℝ} (h : s ≤ t) : T.Low s (T.c t A) :=
  (T.control h).emit _

theorem high_c {s t : ℝ} (h : s ≤ t) : T.High t (T.c s A) :=
  T.low_c h

variable {T} {x : T.pt A} {t a b : ℝ}

theorem Low.emits (h : T.Low t x) : Emits x (T.c t A) := h
theorem High.emits (h : T.High t x) : Emits (T.c t A) x := h
theorem Low.lower (h : T.Low t x) : T.Lower x := ⟨_,h⟩
theorem High.upper (h : T.High t x) : T.Upper x := ⟨_,h⟩
theorem Bounds.lower (h : T.Bounds a b x) : T.Lower x := h.low.lower
theorem Bounds.upper (h : T.Bounds a b x) : T.Upper x := h.high.upper
theorem Bounds.capped (h : T.Bounds a b x) : T.Capped x := ⟨h.lower,h.upper⟩
theorem Emitter.capped (h : T.Emitter x) : T.Capped x := h.toCapped

theorem Capped.exists_bounds (h : T.Capped x) : ∃ a b, T.Bounds a b x := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := h
  exact ⟨a,b,ha,hb⟩

variable (T)

theorem bounds_c (ha : a ≤ t) (hb : t ≤ b) : T.Bounds a b (T.c t A) :=
  ⟨T.low_c ha, T.high_c hb⟩

theorem emitter_c (t : ℝ) (A : Label σ) : T.Emitter (T.c t A) :=
  ⟨(T.bounds_c le_rfl le_rfl).capped, T.low_c le_rfl⟩

end Therm

namespace Device
variable {σ : Option Scale} {X Y : Device (Label σ)} {S : Set ℝ}

/-- Transport the anchor rules to a subdevice (allowing rescaling). -/
theorem Coil.induce {c : ℝ → X.Family} {d : ℝ → Y.Family}
    (h : Coil S d) (i : ∀ A, X.pt A → Y.pt A)
    (r : ℝ) (hr : 0 < r)
    (hi : ∀ {A} (x y : X.pt A), dist (i A x) (i A y) = r * dist x y)
    (ha : ∀ {A B} (e : A ≅ B) (x : X.pt A), i B (e ◃ x) = e ◃ i A x)
    (hm : ∀ {A B} (x : X.pt A) (y : X.pt B), i _ (x ⊗ₛ y) = i A x ⊗ₛ i B y)
    (hc : ∀ t ∈ S, ∀ A, i A (c t A) = d t A) : Coil S c := by
  have inj (A) : Function.Injective (i A) := fun x y eq =>
    dist_eq_zero.mp ((mul_eq_zero.mp ((hi x y).symm.trans (dist_eq_zero.mpr eq))).resolve_left hr.ne')
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    refine ⟨?_, ?_⟩
    · intro A B e
      apply inj
      rw [ha, hc _ ht, hc _ ht, (h.coherent _ ht).act]
    · intro A B
      apply inj
      rw [hm, hc _ ht, hc _ ht, hc _ ht, (h.coherent _ ht).tensor]

  · intro s t hs ht hle A B g
    apply inj
    rw [ha, hm, hc _ hs, hc _ ht]
    exact h.control hs ht hle g
  · intro t ht A B C f g x
    have aux {D} (p : Map A D) :
        r * displacement x p (c t D) = displacement (i A x) p (d t D) := by
      rw [displacement, ← hi, ha, hm, hc _ ht]
      rfl
    apply (mul_le_mul_iff_right₀ hr).mp
    rw [mul_left_comm _ 4, aux, aux]
    exact h.ea _ ht f g _

variable {R : Type*} [Category R] [MonoidalCategory R] [SymmetricCategory R]
variable {R' : Type*} [Category R'] [MonoidalCategory R'] [SymmetricCategory R']

/-- Applying to a composite labeling. -/
theorem coil_pull_comp (Z : Device R') (F : Label σ ⥤ R) [F.Braided] (G : R ⥤ R')
    [G.Braided] (c : ℝ → (Z.pull (F ⋙ G)).Family)
    (h : Coil (X := (Z.pull G).pull F) S c) : Coil S c :=
  h.induce (fun _ x => x) 1 one_pos (fun _ _ => (one_mul _).symm)
    (fun _ _ => rfl) (fun _ _ => pull_comp_ten ..) (fun _ _ _ => rfl)

end Device
end BSD.H2

end OAI.NumberTheory.BirchSwinnertonDyer
