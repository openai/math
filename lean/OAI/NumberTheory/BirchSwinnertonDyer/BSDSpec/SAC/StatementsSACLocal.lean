module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.StatementsSACRiemannRoch


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

/-- Effective pin. -/
abbrev PinCut := {A : Pole // 0 ≤ A ∧ Pin A}

/-- Prescription with compact effective seam and pin on the first axis. -/
structure Prescription where
  s : Seam
  nonneg : 0 ≤ s
  compact : s.Compact
  pin : PinCut

def Apart (P Q : Prescription) : Prop :=
  (∀ z, P.s.val z * Q.s.val z = 0) ∧
  (∀ l, P.pin.val.val l * Q.pin.val.val l = 0)

namespace Local

abbrev Z (F : Level) := ℝ × Gal(F/ℚ)

variable {F : Level}

def Defines (h : Place F → ℝ) (A : PinCut) : Prop :=
  ∀ v : Place Qbar, ∀ w : Place F, (∀ x : F, v.val x = w.val x) →
    A.val.val (.inl v) = h w

/-- Presentation at a level. -/
structure Presentation (F : Level) (P : Prescription) where
  p : Z F → ℝ
  h : Place F → ℝ
  seam : ∀ t g, P.s.val (t,g) = p (t, F.res g)
  pin : Defines h P.pin

/-! ## Local terms -/

open scoped Classical ENNReal
open ENNReal (ofReal)
open MeasureTheory NumberField

variable (w : Place F)

/-- Act on absolute values. -/
def act (g : Gal(F/ℚ)) : Place F :=
  ⟨w.val.comp (f := g.symm.toAlgHom.toRingHom) g.symm.injective, by
    change Arch (fun a => w.val (g.symm a)) ∨ ∃ p, Padic p (fun a => w.val (g.symm a))
    simp_rw [map_ratCast]
    exact w.prop⟩

/-- At an infinite place: conjugation (the unique nonidentity stabilizer element). -/
def conj : Gal(F/ℚ) :=
  Classical.epsilon (fun g => g ≠ 1 ∧ act w g = w)

/-- At a finite place: prime below w. -/
def prime : ℕ := Classical.epsilon fun p => Padic p (base w)

def period : ℝ := Real.log (prime w)

def maximal : Ideal (𝓞 F) :=
  Ideal.span {x | w.val (x : F) < 1}

/-- The lower ramification groups, i ≥ 0; 0 gives inertia. -/
def lower (i : ℕ) : Set Gal(F/ℚ) :=
  {g | ∀ x : 𝓞 F, g • x - x ∈ maximal w ^ (i+1)}

def d : ℕ := Nat.card (lower w 0)

def upper (u : ℝ) : Set Gal(F/ℚ) :=
  lower w <| sInf {i | u ≤ ∑ j ∈ Finset.range i, (Nat.card (lower w (j+1)) : ℝ) / d w}

/-- Arithmetic Frobenius coset (j-th power). -/
def frob (j : ℤ) : Set Gal(F/ℚ) :=
  {g | ∃ φ : Gal(F/ℚ),
    (∀ x : 𝓞 F, φ • x - x ^ prime w ∈ maximal w) ∧
    (φ ^ j)⁻¹ * g ∈ lower w 0}


/-- Integration against γ_w off the identity, for nonnegative functions. -/
def gamma (f : Z F → ℝ≥0∞) : ℝ≥0∞ :=
  if Arch (base w) then
    (∫⁻ t, f (t,1) / (2 * ofReal |1 - Real.exp (-t)|)) +
    (∫⁻ t, f (t,conj w) / (2 * ofReal (1 + Real.exp (-t))))
  else
    ∑' j : ℤ, ∑' g,
      let t := j * period w
      f (t,g) * ofReal (period w) *
        (if j = 0 then
          if g = 1 then 0 else
          ∫⁻ u in Set.Ioi (-1), if g ∈ upper w u then (Nat.card (upper w u) : ℝ≥0∞)⁻¹ else 0
        else
          if g ∈ frob w j then ofReal (min 1 (Real.exp t)) / d w else 0)

variable {A B : Prescription} (P : Presentation F A) (Q : Presentation F B)

/-- Local intersection number I_w. -/
def contact : ℝ≥0∞ :=
  ofReal (placeMass F w) * (∑' g, ∫⁻ t,
    ofReal (Real.exp t) *
      (gamma w (fun y => ofReal (P.p (t,g) * Q.p (t+y.1,g*y.2))) +
        ofReal (P.p (t,g) * Q.h (act w g)) +
        ofReal (Q.p (t,g) * P.h (act w g)))) / degree F

/-! ## Costs -/

/-- A label or the pin. -/
abbrev Point (F : Level) := Option (Z F)

def plusPin (s : Set (Z F)) : Set (Point F) := insert none (some '' s)

def radius : Point F → ℝ≥0∞
  | none => ⊤
  | some x => ofReal (Real.exp x.1)

def depth (P : Presentation F A) (v : Place F) : Point F → ℝ
  | none => P.h v
  | some x => P.p x

def weight (v : Place F) : Point F → ℝ≥0∞
  | none => ofReal ((P.h v + Q.h v) * d w / period w)
  | some x => ofReal (P.p x + Q.p x)


def wild : Point F → Point F → ℝ≥0∞
  | some x, some y =>
    ∫⁻ u in Set.Ioi 0,
      if x.1 = y.1 ∧ x.2⁻¹ * y.2 ∈ upper w u then (Nat.card (upper w u) : ℝ≥0∞)⁻¹ else 0
  | _, _ => 0

def M (x y : Point F) : ℝ≥0∞ :=
  if x = y then ⊤ else
    ofReal (period w) * min (radius x) (radius y) * ((d w : ℝ≥0∞)⁻¹ + wild w x y)

def ray (g : Gal(F/ℚ)) (z : ℝ) : ℝ≥0∞ :=
  ∫⁻ t, ofReal (P.p (t,g) + Q.p (t,g)) / ofReal |Real.exp (-t) - z|

def coord (g : Gal(F/ℚ)) : Point F → ℝ
  | none => 0
  | some x => if x.2 = g then Real.exp (-x.1) else -Real.exp (-x.1)

def cost : ℝ≥0∞ :=
  if Arch (base w) then
    ⨆ g : Gal(F/ℚ),
      let v := act w g
      let S := plusPin {x : Z F | x.2 = g ∨ x.2 = g * conj w}
      ⨆ x ∈ S, ⨆ y ∈ S, ⨆ (_ : 0 < depth P v x ∧ 0 < depth Q v y),
        ⨅ z ∈ Set.uIoo (coord g x) (coord g y),
          ofReal (P.h v + Q.h v) / ofReal |z| +
            (ray P Q g z + ray P Q (g * conj w) (-z)) / 2
  else
    ⨆ b : Z F,
      let v := act w b.2
      let S := plusPin {y : Z F | ∃ j : ℤ,
        y.1 - b.1 = j * period w ∧ b.2⁻¹ * y.2 ∈ frob w j}
      ⨆ x ∈ S, ⨆ y ∈ S, ⨆ (_ : 0 < depth P v x ∧ 0 < depth Q v y),
        ∑' z : S, weight w P Q v z * min (M w x y) (M w x z)

/-- Meets the costs at some common level. -/
def Guard (A B : Prescription) (V : PinCut) : Prop :=
  ∃ (F : Level) (P : Presentation F A) (Q : Presentation F B) (r : Place F → ℝ),
    Defines r V ∧ ∀ w, cost w P Q ≤ ofReal (r w)

end Local



def noPin : PinCut := ⟨0, le_refl _, fun _ => rfl⟩

open CategoryTheory Limits MonoidalCategory Local

attribute [local instance 2000] Preorder.smallCategory

variable {C : Type 1} [SmallCategory C] [Abelian C] [MonoidalCategory C] [Length C]
variable (w : Weights) (W : Pole ⥤ C)

def lowered (A B : Pole) (U V : PinCut) : Subobject (W.obj A ⊗ W.obj B) :=
  imageSubobject (inc W (sub_le_self A U.prop.1) ⊗ₘ inc W (sub_le_self B V.prop.1))

/-- Kernel on imposing P as well as V (pin on second axis). -/
def imposed (A B : Pole) (P : Prescription) (V : PinCut) :=
  lowered W A B P.pin V ⊓ jointKernel W P.s A B

/-- Bounded combination of seams; bound on pin mass. -/
def Controlled {n} (s : Fin n → Seam) (c : ℝ) (P : Prescription) : Prop :=
  w.width P.pin.val ≤ c ∧
  ∃ a : Fin n → ℝ, (∀ i, |a i| ≤ c) ∧ P.s = ∑ i, a i • s i

structure Sharp : Prop extends Vanishing w W where
  rules {n : ℕ} (s : Fin n → Seam) (c : ℝ) :
    ∃ r : ℝ, ∀ A B, r ≤ w.width A → r ≤ w.width B →
      ∀ P, Controlled w s c P →
      (∀ V : PinCut, w.width V.val ≤ c →
        size (imposed W A B P V) =
          (w.width A - w.μ P.s - w.width P.pin.val) *
            (w.width B - w.ν P.s - w.width V.val) - w.energy P.s) ∧
      (∀ Q, Controlled w s c Q → Apart P Q → ∀ V, Guard P Q V →
        lowered W A B noPin V ≤
          imposed W A B P noPin ⊔ imposed W A B Q noPin)
  /-- Also: guards exist. In particular we get common-level
  presentations as needed to read the intersection formula below. -/
  guard (P Q) (h : Apart P Q) : ∃ V, Guard P Q V


/-! ## Categorification -/

def condition (P : Prescription) : Divisor 2 :=
  pair P.pin.val 0 P.s

lemma condition_nonneg (P : Prescription) : 0 ≤ condition P :=
  ⟨fun _ => by simp only [condition,pair]; split; exact P.pin.prop.1; rfl,
    fun _ => P.nonneg⟩

variable [Abelian (Ind C)] [(Ind.yoneda (C := C)).PreservesZeroMorphisms]
variable (R : Cohomology C)


/-- Synthetic intersection via cohomology.
See `Sharp.guard` for existence of presentations for apart prescriptions. -/
def Categorifies : Prop :=
  ∀ P Q, Apart P Q → ∀ D,
    let slot := doubleSlot R D (condition_nonneg P) (condition_nonneg Q)
    (∀ k, k ≠ 0 → IsZero (slot.homology k)) ∧
    ∃ X : C, Nonempty (Ind.yoneda.obj X ≅ slot.homology 0) ∧
      len X = chi R D - chi R (D - condition P) - chi R (D - condition Q)
        + chi R (D - condition P - condition Q) ∧
      ∀ (F : Level) (a : Presentation F P) (b : Presentation F Q),
        ENNReal.ofReal (len X) = ∑' w, contact w a b

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC
