module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Bill
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Kit.KitOrder

/-!
# Outer ultrafilter and worlds

The outer ultrafilter needn't be on ℕ, only support a rank tending to
infinity (e.g., when it also orders sample parameters). The raw and
diagonal engine works in this generality; for applications on ordinary
sequences take rank = id.

A `Stage` fixes all background data; its worlds are sequences of kits.
The background probe stays immutable (in particular never depends on
oscillator names). If we change stage by multiplying the background, the
resources of each world can only grow; this will allow replay of finite
templates even in additional ambient contexts.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator Filter
open scoped NNRat

/-- Role alphabet and (sample-dependent) casts of actual labels.

Bits in the *model* use the fixed alphabet; a raw representative uses the
actual labels, so can even distinguish labels playing the same role.
This permits uniformity in the number and placement of labels at the
measurement level; no fixed bound along the ultrafilter. -/
abbrev Casting {Ω : Type} (Ls : Ω → Type) (L : Type) := ∀ n, Ls n → L

/-- When labels are taken fixed, one per role. -/
abbrev Casting.fixed (L : Type) : Casting (fun _ : ℕ => L) L :=
  fun _ => id

/-- Fixes all background data for the raw model. -/
structure Stage (p : ℕ) [Fact p.Prime] (N : Type) {L Ω : Type} {Ls : Ω → Type} (κ : Casting Ls L)
    [Finite L] [∀ n, Finite (Ls n)] where
  U : Ultrafilter Ω
  rank : Ω → ℕ
  tail : Tendsto rank U atTop
  c : Ω → LocalScene p N
  bg : ∀ n, Probe (c n).D.data (Ls n)

/-- A raw signal over the outer ultrafilter is represented by any sequence
of component signals. No estimates necessary at this stage; the usability
predicate will take care of these. -/
abbrev Raw (p : ℕ) [Fact p.Prime] {Ω : Type} (Ls : Ω → Type) := ∀ n, Signal p (Ls n)

/-- When label type is fixed and the index is ℕ. -/
abbrev FixedRaw (p : ℕ) [Fact p.Prime] (L : Type) :=
  Raw p (fun _ : ℕ => L)

/-- (Componentwise) renaming. -/
abbrev Perms (Ω : Type) := Ω → Equiv.Perm Var

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}

namespace Raw

/-- Indicator. -/
def bit (κ : Casting Ls L) (u : Set L) : Raw p Ls := fun n => Vertical.bit (κ n ⁻¹' u)

/-- Varying scalars. -/
def scalars : (Ω → QpBar p) →+* Raw p Ls where
  toFun a n _ := MvPolynomial.C (a n)
  map_zero' := by funext n l; simp
  map_one' := by funext n l; simp
  map_add' _ _ := by funext n l; simp
  map_mul' _ _ := by funext n l; simp

def rename (e : Perms Ω) : Raw p Ls →+* Raw p Ls where
  toFun x n l := MvPolynomial.rename (e n) (x n l)
  map_zero' := by funext n l; simp
  map_one' := by funext n l; simp
  map_add' _ _ := by funext n l; simp
  map_mul' _ _ := by funext n l; simp

def pull {L' : Ω → Type} (f : ∀ n, L' n → Ls n) : Raw p Ls →+* Raw p L' where
  toFun x n l := x n (f n l)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

end Raw

lemma Stage.thick [Finite L] (D : Stage p N (.fixed L)) :
    D.U.toFilter ≤ atTop := by
  apply tendsto_id'.mp
  apply tendsto_atTop.2
  intro i
  obtain ⟨m,hm⟩ := ((Set.finite_Iio i).image D.rank).bddAbove
  filter_upwards [D.tail.eventually (eventually_gt_atTop m)] with n hn
  exact le_of_not_gt (fun h => hn.not_ge (hm ⟨n,h,rfl⟩))

variable [Finite L] [∀ n, Finite (Ls n)] (D : Stage p N κ)

/-- A world is a raw sequence. We use no germ quotient; all the relevant
predicates will only depend on germ. -/
@[ext] structure World where
  k : ∀ n, Kit (D.c n).s p N (Ls n)
  good : ∀ᶠ n in D.U, (k n).Good

namespace Stage

abbrev Basket := ∀ n, Set (Offer (D.c n).s p N (Ls n))

/-- Singleton baskets: one step of exponentiation. -/
def step (x : Book N) (Z : Raw p Ls) (b : ℝ) (q : ℚ≥0) : Basket D :=
  fun n => {Offer.step (D.c n).frame x (Z n) b q}

def full (x : Book N) (Z : Raw p Ls) (b : ℝ) : Basket D :=
  fun n => Vertical.full (D.c n).frame x (Z n) b

def record (x : Book N) (u : Set L) : Basket D :=
  fun n => {Offer.record x (κ n ⁻¹' u)}

end Stage

variable {D}

namespace World

instance : Preorder (World D) where
  le w v := ∀ᶠ n in D.U, (w.k n).Sub (v.k n)
  le_refl _ := Eventually.of_forall (fun _ => .refl _)

  le_trans _ _ _ h h' := (h.and h').mono (fun _ g => g.1.trans g.2)

variable (w : World D)

/-- Extension with a budget bound (outer-limit upper bound on Spend). -/
def Cost (v : World D) (c : ℝ) : Prop :=
  ∀ r, c < r → ∀ᶠ n in D.U, Spend (D.c n) (D.bg n) (w.k n) (v.k n) r

/-- A free extension. -/
abbrev Free (v : World D) := w.Cost v 0

/-- Component legitimacy predicates. -/
def Open (Z : Raw p Ls) : Prop :=
  ∀ᶠ n in D.U, (w.k n).Open (Z n)

def Here (t : ℝ) (Z : Raw p Ls) : Prop :=
  ∀ᶠ n in D.U, (w.k n).Here t (Z n)

def LiveAt (t : ℝ) (Z : Raw p Ls) : Prop :=
  ∀ᶠ n in D.U, (w.k n).Live t (Z n)

def Legal (S : D.Basket) : Prop :=
  ∀ᶠ n in D.U, (w.k n).Legal (S n)

/-- Outer-limit cost bound for adding a basket. -/
def Afford (S : D.Basket) (c : ℝ) : Prop :=
  ∀ r, c < r → ∀ᶠ n in D.U, Charge (D.c n) (D.bg n) (w.k n) (S n) r

/-- Basket is free. -/
abbrev Has (S : D.Basket) := w.Afford S 0

/-- Price secured for a signal. Uses all *standard* rational steps; requires
infinitesimal cost for consenting to arbitrary integer powers for any fixed
step and any strictly lower intercept. -/
def Read (x : Book N) (Z : Raw p Ls) (b : ℝ) : Prop :=
  ∀ d, d < b → ∀ q, w.Has (D.step x Z d q)

/-- Stronger version, with each component allowed to use all rational steps. -/
def Full (x : Book N) (Z : Raw p Ls) (b : ℝ) : Prop :=
  ∀ d, d < b → w.Has (D.full x Z d)

/-- Usable signal at vertical time. -/
structure Live (t : ℝ) (Z : Raw p Ls) : Prop where
  liveAt : w.LiveAt t Z
  bounded : ∃ b, w.Full (0,t) Z b

/-- Bit is held. -/
def Holds (x : Book N) (u : Set L) : Prop :=
  w.Has (D.record x u)

/-- Renaming old components is trivial. -/
def Fixes (e : Perms Ω) : Prop :=
  ∀ᶠ n in D.U, (w.k n).Fixes (e n)

/-- No common new variables. -/
def Apart (u v : World D) : Prop :=
  ∀ᶠ n in D.U, (w.k n).Apart (u.k n) (v.k n)

end World
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

