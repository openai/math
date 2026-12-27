module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Beat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GraphBasic

/-!
# The cochain equations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Rig

open Plate Cord Function
open scoped TensorProduct

variable {G : Mesh} {m : ℤ}

variable {b : Beat m}

section

variable {v w : G.V} (g : G.E v w)
abbrev χ (g : G.E v w) (i : ℤ) : ℂ := ((G.wave g ^ i : ℂˣ) : ℂ)

theorem χ_add (i j : ℤ) : χ g (i+j) = χ g i * χ g j := by
  simp [χ,zpow_add]

theorem χ_zero : χ g 0 = 1 := by simp [χ]

theorem χ_ne (i : ℤ) : χ g i ≠ 0 := Units.ne_zero _

end

/-- Absolute cochain in degree one. -/
structure Note (P : Cord G) where
  geo : ∀ v, P v →ₗ[ℚ] ℚ
  ari : ∀ {v w}, G.E v w → ℂ

variable {P : Cord G}

abbrev C (X : Cord G) (v : G.V) := ℂ ⊗[ℚ] X v
abbrev Note.gC (a : Note P) (v) : C P v →ₗ[ℂ] ℂ := BC.row (a.geo v)

/-- Absolute cochains in bidegree (1,1), evaluated at the *source* argument p
(i.e. writing in target coordinates their value on p is here denoted a(g,g⁻¹p)). -/
abbrev Hue (P : Cord G) := ∀ ⦃v w⦄, G.E v w → C P v → ℂ

def diff11 (i : ℤ) (a : Note P) : Hue P :=
  fun {_ _} g p => a.gC _ (P.fly g p) - χ g i * a.gC _ p

def mul11 (i : ℤ) (a' a : Note P) : Hue P :=
  fun {_ _} g p => a'.ari g * (χ g i * a.gC _ p) - a'.gC _ (P.fly g p) * a.ari g

/-- Product qp with augmentation subtractions ε(q)p + qε(p) for diff. -/
abbrev Dimple (P : Cord G) := ∀ v, P v → P v → P v

abbrev Score (b : Beat m) (P : Cord G) := b.X → Note P

open scoped Classical in
/-- Degree-two equations; labels y then z (differential takes product in order z * y). -/
structure Tuned (η : Score b P) (μ : Dimple P) (s : Hue P)
    (x : b.X) : Prop where
  GG (v p r) : (η x).geo v (μ v p r) =
    ∑ y, ∑ z, b.q x y z * ((η z).geo v r * (η y).geo v p)
  AG {v w} (g : G.E v w) (p) :
    diff11 (b.wt x) (η x) g p + (if x = b.star then s g p else 0) =
      ∑ y, ∑ z, b.q x y z * mul11 (b.wt y) (η z) (η y) g p

/-- Evaluation with top product representing s. -/
def Audible (b : Beat m) (μ : Dimple P) (s : Hue P) : Prop :=
  ∃ η : Score b P, ∀ x, Tuned η μ s x

abbrev FMap (X Y : Cord G) := ∀ v, X v →ₗ[ℚ] Y v
abbrev FSec (X : Cord G) := ∀ v, X v
abbrev FForm (X Y : Cord G) := ∀ v, X v →ₗ[ℚ] Y v →ₗ[ℚ] ℚ

open ExtQ

/-- A splitting and off-diagonal blocks of an extension by H. -/
structure Split {H U : Cord G}
    (ι : FMap H U) (p : FMap U (unit G)) where
  sec : FSec U
  block : ∀ {v w}, G.E v w → C H w
  proj v : p v (sec v) = (1 : ℚ)
  left {v w} (g : G.E v w) :
    (ι w).baseChange ℂ (block g) = U.fly g (emb ℂ (sec v)) - emb ℂ (sec w)

/-- Mixed term. -/
def Split.hue {H U : Cord G} {ι : FMap H U} {p : FMap U (unit G)}
    (d : Split ι p) (test : FForm H P) (k : ℚ) : Hue P :=
  fun {_ w} g q => k * aug ℂ (ext₂ ℂ (test w) (d.block g) (P.fly g q))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Rig
