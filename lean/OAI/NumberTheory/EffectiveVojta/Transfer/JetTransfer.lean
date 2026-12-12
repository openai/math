module

public import OAI.NumberTheory.EffectiveVojta.Transfer.Determinant
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldOperations

/-!
# Transferring the jet estimate

Here we simply transfer the estimate itself to a model. The body is formally
first order; the main work (to come) is in showing this raw transfer gives the right
results about *external* notions of finite tuples, smallness, independence etc.
We also transfer some elementary rules for jets and for `Pair`.
-/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational

universe u

variable {C : Type u}

open ManySortedModel

variable {M : ManySortedModel C}

def Whole (q : M.Q) : Prop :=
  M.fn (.rat ⟶ₛ .prop) (tag% "Rat.Whole") (fun _ => World.Whole) q

def Jet (d : M.N) (x : Vec M) (ξ : Mat M) (D L : M.R)
    (v : M.Q) (t : Vec M) : Prop :=
  M.fn (.nat ⟶ₛ vec ⟶ₛ mat ⟶ₛ .real ⟶ₛ .real ⟶ₛ .rat ⟶ₛ vec ⟶ₛ .prop)
    (tag% "Rat.Jet") (fun _ => World.Jet) d x ξ D L v t

def Pair (d : M.N) (x y : Vec M) (L : M.R) (n : M.N) (a b : M.Q) : Prop :=
  M.fn (.nat ⟶ₛ vec ⟶ₛ vec ⟶ₛ .real ⟶ₛ .nat ⟶ₛ .rat ⟶ₛ .rat ⟶ₛ .prop)
    (tag% "Rat.Pair") (fun _ => World.Pair) d x y L n a b

def cost (d : M.N) (y : Vec M) (v : M.Place .rat) : M.R :=
  M.fn (.nat ⟶ₛ vec ⟶ₛ Fam.rat.place ⟶ₛ .real)
    (tag% "Rat.cost") (fun _ => World.cost) d y v

-- Repeat World.Estimate with internal types.
def Estimate (T : M.ty (.real ⟶ₛ .real)) : Prop :=
  ∀ (d s : M.N) (n c H : M.R) (D : M.N),
    0 < d → 0 < s → M.ofNat d ≤ n → M.ofNat s ≤ n →
    10 ≤ n → 1 ≤ c → 0 ≤ H → T (n + c) ≤ H → T n ≤ M.ofNat D →
  ∀ (x : Vec M),
    (∀ y b, Pair d x y (H / c) (D + M.pow (D + 1) d) 0 b → b = 0) →
    (∀ i < d, Whole (x i) ∧ M.height (x i) ≤ H) →
  ∀ (ξ : Mat M) (z : M.Q) (t : Vec M),
    det d ξ ≠ 0 → z ≠ 0 →
    Jet d x ξ n (H / T (n + c)) z t →
  ∀ (y : Mat M) (η : M.ty (.nat ⟶ₛ mat)),
    (∀ a < s, det d (η a) ≠ 0) →
    (∀ a < s, ∀ i < d, Whole (y a i) ∧ y a i ≠ 0 ∧ M.height (y a i) ≤ H) →
    (∀ a < s, ∀ i < d, ∃ t',
      Jet d x ξ n (H / T (n + c)) (z * y a i) t' ∧
      ∀ j < d, t' j = z * (y a i * η a j i) + y a i * t j) →
  ∀ (f : M.Cost .rat),
    (∀ v, ∃ a, a < s ∧ f v = M.logAbs (det d (η a)) v - cost d (y a) v) →
    M.mean f ≤ H / n

def tower (k : M.N) : M.ty (.real ⟶ₛ .real) :=
  M.fn (.nat ⟶ₛ .real ⟶ₛ .real) (tag% "Rat.tower") (fun _ k => Real.exp^[k]) k

/-- The fixed tower height from `Jacobian.IntegerJacobianBound`. -/
def T (M : ManySortedModel C) : M.ty (.real ⟶ₛ .real) := tower (10 ^ 2)

def estimate (hg : Jacobian.IntegerJacobianBound) :
    Event (fun M : ManySortedModel C => Estimate (T M)) := by
  transfer
  intro _
  exact World.estimate hg

variable (M)

/-- A finite list of rules we'll use for jets and avoidance. -/
class Rules : Prop where
  pair_zero {d : M.N} {x y L a b} :
    Pair d x y L 0 a b → a = b ∧ M.height a ≤ L
  pair_succ {d : M.N} {x y L n a b} :
    Pair d x y L (n + 1) a b →
      Pair d x y L n a b ∨
      (∃ u v s t, Pair d x y L n u v ∧ Pair d x y L n s t ∧ a = u + s ∧ b = v + t) ∨
      (∃ u v i, Pair d x y L n u v ∧ i < d ∧ a = u * x i ∧ b = v * y i)
  mono {d : M.N} {x ξ D D' L L' v t} :
    Jet d x ξ D L v t → D ≤ D' → L ≤ L' → Jet d x ξ D' L' v t
  const {d : M.N} {x ξ v} {t : Vec M} :
    Whole v → (∀ j < d, t j = 0) → Jet d x ξ 0 (M.height v) v t
  coord {d : M.N} {x : Vec M} {ξ : Mat M} {t : Vec M} {i} :
    i < d → (∀ j < d, t j = ξ j i) → Jet d x ξ 1 0 (x i) t
  neg {d : M.N} {x ξ D L v t₁} {t : Vec M} :
    Jet d x ξ D L v t₁ → (∀ j < d, t j = -t₁ j) → Jet d x ξ D L (-v) t
  add {d : M.N} {x ξ D D' L L' v w t₁ t₂} {t : Vec M} :
    Jet d x ξ D L v t₁ → Jet d x ξ D' L' w t₂ →
    (∀ j < d, t j = t₁ j + t₂ j) →
      Jet d x ξ (max D D') (1 + max L L') (v + w) t
  mul {d : M.N} {x ξ D D' L L' v w t₁ t₂} {t : Vec M} :
    Jet d x ξ D L v t₁ → Jet d x ξ D' L' w t₂ →
    (∀ j < d, t j = v * t₂ j + w * t₁ j) →
      Jet d x ξ (D + D') (L + L') (v * w) t

def rules : Event (fun M : ManySortedModel C => Rules M) := by
  at_generic M =>
  constructor <;> transfer <;> intro c
  · intro d x y L a b h; rwa [World.Pair] at h
  · intro d x y L n a b h
    rw [World.Pair.eq_def] at h
    exact h
  · exact fun h => World.Jet.mono h
  · exact fun h => World.jet_const h
  · exact fun h => World.jet_coord h
  · exact fun h => World.Jet.neg h
  · exact fun h => World.Jet.add h
  · exact fun h => World.Jet.mul h

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational
