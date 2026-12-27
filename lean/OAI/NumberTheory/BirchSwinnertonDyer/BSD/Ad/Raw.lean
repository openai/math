module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.DCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Ambient.ConvOn

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad


open H.Row CAT _root_.Filter Filter Topology
open scoped ENNReal

/-- The fixed thermal universe for finite experiments. -/
structure World where
  a : Ambient
  k : ℕ
  hk : 0 < k

namespace World

abbrev e (S : World) : Env := S.a.env

/-- Metric rescaling from cloud to D units. -/
def μ (S : World) : ℝ := Real.sqrt 2 / S.k

theorem k_pos (S : World) : 0 < (S.k : ℝ) := by exact_mod_cast S.hk

theorem μ_pos (S : World) : 0 < S.μ := div_pos (by positivity) S.k_pos

theorem μ_sq (S : World) : S.μ ^ 2 = 2 / (S.k : ℝ) ^ 2 := by
  simp [μ, div_pow]

/-- A bottom-limit ultrafilter, constant across worlds. -/
def deep : Ultrafilter ℕ := Ultrafilter.of atTop

theorem deep_le : (deep : Filter ℕ) ≤ atTop := Ultrafilter.of_le _


/-- Spectator register (`slot`) and reference point (`seat`) per step. -/
structure Layout (S : World) where
  slot : ℕ → Slot
  [live (n : ℕ) : Live (slot n)]
  seat (n : ℕ) : Core S.e (slot n)

attribute [instance] Layout.live

/-- Middle-four reshuffle. -/
def braid (A B C D : Slot) : Reindex (A*B*(C*D)) (A*C*(B*D)) :=
  fun _ => Equiv.prodProdProdComm ..

/-- Swap first factors of a tensor with itself. -/
def twin (A B : Slot) : Reindex (A*B*(A*B)) (A*B*(A*B)) :=
  ((braid A B A B).trans ((Reindex.swap A A).mul (.refl _))).trans (braid A A B B)

/-- Swap first with last. -/
def tailSwap (A B : Slot) : Reindex (A*B*A) (A*B*A) :=
  fun _ => {
    toFun := fun p => ((p.2,p.1.2),p.1.1)
    invFun := fun p => ((p.2,p.1.2),p.1.1)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

variable {S : World} {A B C D : Slot} [Live A] [Live B] [Live C] [Live D]

namespace Layout

variable (w v : S.Layout)

abbrev pair : S.Layout where
  slot n := w.slot n * v.slot n
  seat n := w.seat n ⊗ₛ v.seat n

abbrev blank (S : World) : S.Layout where
  slot _ := 1
  seat _ := 0

instance : Inhabited S.Layout := ⟨blank S⟩

/-- An assignment over layout w. -/
abbrev Shot (A : Slot) [Live A] := (n : ℕ) → Core S.e (A * w.slot n)

/-- Padding first into paired layout. -/
def pad (a : w.Shot A) : (w.pair v).Shot A :=
  fun n => (.assoc A _ _) ◂ₛ (a n ⊗ₛ v.seat n)

/-- Padding second into paired layout. -/
def pad' (b : v.Shot A) : (w.pair v).Shot A :=
  fun n => (Reindex.refl A).mul (.swap _ _) ◂ₛ v.pad w b n

/-- Cross-layout distance, without the scale factor μ.
In particular `w.cross w a a` tests spectator support rather than
vanishing identically. -/
def cross (a : w.Shot A) (b : v.Shot A) (n : ℕ) : ℝ :=
  dist (w.pad v a n) (w.pad' v b n)

/-- Supportedness: changing to fresh spectators displaces negligibly. -/
def Calm (a : w.Shot A) : Prop :=
  Tendsto (w.cross w a a) deep (𝓝 0)

/-- Product assignment. -/
def pairs (a : w.Shot A) (b : v.Shot B) : (w.pair v).Shot (A*B) :=
  fun n => braid _ _ _ _ ◂ₛ (a n ⊗ₛ b n)

end Layout

/-- The stabilized space characterized by representatives in varying layouts.
Construction hidden at interface stage to lighten builds. -/
structure Pod (S : World) (A : Slot) [Live A] where
  X : Type 1
  [space : EMetricSpace X]
  [complete : CompleteSpace X]
  /-- Representability by assignment. -/
  R : X → (w : S.Layout) → w.Shot A → Prop
  represented (x) : ∃ w a, R x w a
  funded (w : S.Layout) (a : w.Shot A) : (∃ x, R x w a) ↔ w.Calm a
  absorb {x w a} (v : S.Layout) (b : v.Shot A) : R x w a →
    Tendsto (w.cross v a b) deep (𝓝 0) → R x v b

  absorb_same {x} {w : S.Layout} {a b : w.Shot A} : R x w a →
    Tendsto (fun n => dist (a n) (b n)) deep (𝓝 0) → R x w b
  edist_lim {x y w a b} : R x w a → R y w b →
    Tendsto (fun n => ENNReal.ofReal (S.μ * dist (a n) (b n))) deep (𝓝 (edist x y))
  pad {x w a} (v) : R x w a → R x (w.pair v) (w.pad v a)
  pad' {x v b} (w : S.Layout) : R x v b → R x (w.pair v) (w.pad' v b)
  reindex {x w a} (v : S.Layout) : R x w a →
    ∀ r : (n : ℕ) → Reindex (w.slot n) (v.slot n),
    (∀ n, r n ◂ₛ w.seat n = v.seat n) →
    R x v (fun n => (Reindex.refl A).mul (r n) ◂ₛ a n)

end World
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
