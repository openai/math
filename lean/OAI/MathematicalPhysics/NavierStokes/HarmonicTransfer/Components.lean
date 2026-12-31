module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.Definition
public import OAI.Analysis.AsymptoticField.Vector
public import OAI.Analysis.AsymptoticField.AnalyticDisc.RestrictedRegularity
public import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.Analysis.AsymptoticField.Periodic

/-!
# Air column components

Operations connecting a column to its scalar components.
Also the cylindrical ↔ Cartesian conversion of velocities and its
compatibility with jet bounds.
-/

open OAI.Analysis.AsymptoticField AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.FiberEquations

open Analysis.AsymptoticField
open scoped FastCol

section Cylindrical
variable [Scale]

namespace Trip

/-- Cylindrical orthonormal components (radial, axial, angular). -/
def cyl (a : 𝓡) (v : AsymptoticVector3) : Trip 𝓡 :=
  .mk (ccos a * v 0 + csin a * v 1) (v 2) (-csin a * v 0 + ccos a * v 1)

def cart (a : 𝓡) (u : Trip 𝓡) : AsymptoticVector3 :=
  ![ccos a * u.r - csin a * u.a, csin a * u.r + ccos a * u.a, u.z]

@[simp] theorem cyl_cart (a : 𝓡) (u : Trip 𝓡) : cyl a (cart a u) = u := by
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · change ccos a * (ccos a * u.r - csin a * u.a)
      + csin a * (csin a * u.r + ccos a * u.a) = u.r
    linear_combination u.r * csin_sq_add_ccos_sq a
  · change -csin a * (ccos a * u.r - csin a * u.a)
      + ccos a * (csin a * u.r + ccos a * u.a) = u.a
    linear_combination u.a * csin_sq_add_ccos_sq a

@[simp] theorem cart_cyl (a : 𝓡) (v : AsymptoticVector3) : cart a (cyl a v) = v := by
  funext i
  fin_cases i
  · change ccos a * (ccos a * v 0 + csin a * v 1)
      - csin a * (-csin a * v 0 + ccos a * v 1) = v 0
    linear_combination v 0 * csin_sq_add_ccos_sq a
  · change csin a * (ccos a * v 0 + csin a * v 1)
      + ccos a * (-csin a * v 0 + ccos a * v 1) = v 1
    linear_combination v 1 * csin_sq_add_ccos_sq a
  · rfl

theorem cyl_add (a : 𝓡) (v w) : cyl a (v + w) = cyl a v + cyl a w := by
  simp only [cyl, mk, Pi.add_apply, Prod.mk_add_mk, Prod.mk.injEq, true_and]
  constructor <;> ring

theorem cyl_smul (a c : 𝓡) (v) : cyl a (c • v) = c • cyl a v := by
  simp only [cyl, mk, Pi.smul_apply, smul_eq_mul, Prod.smul_mk,
    Prod.mk.injEq, true_and]
  constructor <;> ring

theorem cart_add (a : 𝓡) (u v) : cart a (u + v) = cart a u + cart a v := by
  apply Function.LeftInverse.injective (cart_cyl a)
  simp [cyl_add]

theorem cart_smul (a c : 𝓡) (u) : cart a (c • u) = c • cart a u := by
  apply Function.LeftInverse.injective (cart_cyl a)
  simp [cyl_smul]

theorem cart_dot (a : 𝓡) (u) (v : AsymptoticVector3) :
    v ⬝ᵥ cart a u = u.r * (cyl a v).r + u.z * (cyl a v).z + u.a * (cyl a v).a := by
  simp [cart, dotProduct, Fin.sum_univ_succ, cyl, mk, r, z, Trip.a]
  ring

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]

/-- Conversion to Cartesian coordinates preserves the jet bound when
angular derivatives have norm ≤ 1. -/
theorem cjet_cart {f : X → Trip 𝓡} {a : X → 𝓡}
    {P : Set X} {x : X} {A : ℝ}
    (h : JetBound P f x A) (ha : PositiveOrderJetBound P a x {v | ‖v‖ ≤ 1}) :
    JetBound P (fun y => cart (a y) (f y)) x A := by
  have c := (cjet_ccos _).comp ha
  have s := (cjet_csin _).comp ha
  exact JetBound.vec3
    (((c.mul h.fst).sub (s.mul h.snd.snd)).mono (by simp))
    (((s.mul h.fst).add (c.mul h.snd.snd)).mono (by simp))
    h.snd.fst

end Trip

def Air.cyl (a : 𝓡) (φ : 𝓡) (v : AsymptoticVector3) : Air 𝓡 :=
  .mk φ (Trip.cyl a v)

end Cylindrical

namespace Air

/-- Potential, radial, axial, angular. -/
inductive Key
  | pot
  | r
  | z
  | a
  deriving DecidableEq

namespace Key

variable {A B : Type}

/-- Select a scalar component. -/
def get : Key → Air A → A
  | pot => fun u => u.φ
  | r => fun u => u.v.r
  | z => fun u => u.v.z
  | a => fun u => u.v.a

variable (k : Key)

theorem via (f : A → B) (u : Air A) :
    k.get (u.via f) = f (k.get u) := by cases k <;> rfl

theorem eq_via {f : A → B} {u v : Air A} (h : u.via f = v.via f) :
    f (k.get u) = f (k.get v) := by rw [← k.via f, ← k.via f, h]

theorem zero [Zero A] : k.get (0 : Air A) = 0 := by cases k <;> rfl

theorem get_add [Add A] (u v : Air A) : k.get (u + v) = k.get u + k.get v := by
  cases k <;> rfl

theorem get_smul {R : Type} [SMul R A] (r₀ : R) (u : Air A) :
    k.get (r₀ • u) = r₀ • k.get u := by cases k <;> rfl

theorem star_get [Star A] (u : Air A) : star (k.get u) = k.get (star u) := by cases k <;> rfl

variable {P : A → Prop} {u v : Air A}

theorem ext (h : ∀ k : Key, k.get u = k.get v) : u = v :=
  Prod.ext (h pot) (Prod.ext (h r) (Prod.ext (h z) (h a)))

theorem all (h : u.All P) : P (k.get u) := by
  cases k
  · exact h.φ
  · exact h.v.r
  · exact h.v.z
  · exact h.v.a

theorem all_of_get (h : ∀ k : Key, P (k.get u)) : u.All P :=
  ⟨h pot, h r, h z, h a⟩

theorem v_all : u.v.All P ↔ ∀ i : Key, i ≠ pot → P (i.get u) := by
  constructor
  · intro h i hi
    cases i
    · contradiction
    · exact h.r
    · exact h.z
    · exact h.a
  · exact fun h => ⟨h r (by simp), h z (by simp), h a (by simp)⟩

theorem norm_le [NormedAddCommGroup A] {M} (h : ∀ k : Key, ‖k.get u‖ ≤ M) : ‖u‖ ≤ M :=
  max_le (h pot) (max_le (h r) (max_le (h z) (h a)))

section Operators

variable [Scale] [NormedAddCommGroup A] [NormedSpace 𝓒 A]
  [NormedAddCommGroup B] [NormedSpace 𝓒 B]

/-- Select a component. -/
def pick : Air A →L[𝓒] A where
  toFun := k.get
  map_add' := k.get_add
  map_smul' := k.get_smul
  cont := by
    cases k
    · exact continuous_fst
    · exact continuous_snd.fst
    · exact continuous_snd.snd.fst
    · exact continuous_snd.snd.snd

def bundle (v₀ : Key → A →L[𝓒] B) : A →L[𝓒] Air B :=
  (v₀ pot).prod ((v₀ r).prod ((v₀ z).prod (v₀ a)))

theorem get_bundle (v₀ : Key → A →L[𝓒] B) (x : A) :
    k.get (bundle v₀ x) = v₀ k x := by cases k <;> rfl

end Operators

variable [Scale] [NormedAddCommGroup A] [NormedSpace 𝓡 A]
  {f : 𝓡 → Air A}

theorem disc (h : Disc f) : Disc (fun z => k.get (f z)) := by
  cases k
  · exact h.fst
  · exact h.snd.fst
  · exact h.snd.snd.fst
  · exact h.snd.snd.snd

theorem disc_of_get (h : ∀ k : Key, Disc (fun z => k.get (f z))) : Disc f :=
  (h pot).prodMk ((h r).prodMk ((h z).prodMk (h a)))

end Key
end Air
end HarmonicTransfer.FiberEquations

end

end OAI.MathematicalPhysics.NavierStokes
