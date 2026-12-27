module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Poles
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Algebra.Monoid.Defs

/-!
# Laurent specification: geography of places, stars and sectors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent

set_option autoImplicit false

open SAC

abbrev G := Gal(Qbar/ℚ)

/-- Unramified outside S, via discriminant. -/
def Unram (S : Finset Nat.Primes) (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ p : Nat.Primes, p ∉ S → ¬ (p : ℤ) ∣ NumberField.discr K

/-- Kernel for passage to the unramified-outside-S quotient. -/
def Trivial (S : Finset Nat.Primes) (g : G) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Unram S K → ∀ (j : K →ₐ[ℚ] Qbar) x, g (j x) = j x

/-- Places above S or infinity. -/
abbrev Here (S : Finset Nat.Primes) (K : Type) [Field K] :=
  {v : Place K // Arch (base v) ∨ ∃ p ∈ S, Padic p.val (base v)}

/-- Translate an absolute place. -/
def shift (u : Place Qbar) (g : G) : Place Qbar :=
  ⟨u.val.comp (f := g.symm.toAlgHom.toRingHom) g.symm.injective, by
    change Arch (fun a => u.val (g.symm a)) ∨ ∃ p, Padic p (fun a => u.val (g.symm a))
    simp_rw [map_ratCast]
    exact u.prop⟩

/-- A clopen among prolongations, presented by the test it induces on
translates of the chosen prolongation u. -/
structure Zone (u : Place Qbar) where
  test : G → Prop
  lc : IsLocallyConstant test
  invariant {g h} : shift u g = shift u h → test g = test h

instance {u} : Top (Zone u) :=
  ⟨⟨fun _ => True, .const _, fun _ => rfl⟩⟩

instance {u} : Compl (Zone u) :=
  ⟨fun U => ⟨(¬ U.test ·), U.lc.comp Not, fun h => congrArg _ (U.invariant h)⟩⟩

/-- Place indices and reference prolongations.
Also, specified poles: indicator of the zone, zero on time-labels. -/
structure World (S : Finset Nat.Primes) where
  V : Type
  [finite : Finite V]
  place : V ≃ Here S ℚ
  ref : V → Place Qbar
  base_ref (v) : base (ref v) = base (place v).val
  pin : ∀ v, Zone (ref v) → Pole
  onZone (v) (U) (g) :
    (pin v U).val (.inl (shift (ref v) g)) =
      {h | U.test h}.indicator 1 g
  offZone (v) (U) (u) : base u ≠ base (ref v) → (pin v U).val (.inl u) = 0
  tick (v) (U) : Pin (pin v U)
  nonneg (v) (U) : 0 ≤ pin v U

attribute [instance] World.finite

variable {S : Finset Nat.Primes}

/-- Meromorphic or Laurent. -/
inductive Mode (W : World S)
  | glob
  | laur (v : W.V)

abbrev Paint := ℝ → G

variable {W : World S}

namespace Mode

/-- Through the palette. -/
def Agree : Mode W → G → G → Prop
  | .glob, a, b => Trivial S (a⁻¹ * b)
  | .laur _, a, b => a = b

/-- Decomposition condition on right-translations. -/
def Dec : Mode W → G → Prop
  | .glob, _ => True
  | .laur v, g => shift (W.ref v) g = W.ref v

/-- Equivalence relevant to labels on a face: same relative colors
through the palette; and in Laurent mode same root place. -/
def Rel (m : Mode W) (F : Finset ℝ) (x y : Paint) : Prop :=
  ∃ d, m.Dec d ∧ ∀ i ∈ F, m.Agree (x i * d) (y i)

variable {X : Type*}

/-- A function on the label space. -/
structure Label (m : Mode W) (F : Finset ℝ) (f : Paint → X) : Prop where
  lc : IsLocallyConstant f
  eq_of {x y} : m.Rel F x y → f x = f y

structure Hue (m : Mode W) (f : G → X) : Prop where
  lc : IsLocallyConstant f
  eq_of {a b} : m.Agree a b → f a = f b

end Mode

/-- Star. Face inside I, root in the face. Windows on all axes, only
the leaves relevant; disconnected or zero windows allowed. A window
is a compact nonnegative seam: smooth in time and locally constant
dependence on color.

Time argument leaf minus root, color argument leaf / root;
depth measured in leaf units. -/
structure Shape (I : Finset ℝ) where
  face : Finset ℝ
  sub : face ⊆ I
  root : ℝ
  root_mem : root ∈ face
  seam : ℝ → Seam
  compact (i) : (seam i).Compact
  nonneg (i) : 0 ≤ seam i

variable {I : Finset ℝ}

namespace Shape

variable (a : Shape I)

def Leaf (i : ℝ) : Prop := i ∈ a.face ∧ i ≠ a.root

def wind (i : ℝ) (g : G) (t : ℝ) : ℝ :=
  (a.seam i).val (t, g)

/-- Mask on times, depths and colors. -/
def mask (t d : ℝ → ℝ) (x : Paint) : Prop :=
  (∀ i ∈ a.face, 0 < d i) ∧
    ∀ i, a.Leaf i →
      d i + Real.exp (t a.root - t i) * d a.root <
        a.wind i (x i * (x a.root)⁻¹) (t i - t a.root)

/-- The order reads left to right: restriction **to** the right. -/
instance : Preorder (Shape I) where
  le a b := a.face ⊆ b.face ∧ b.mask ≤ a.mask
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1, k.2.trans h.2⟩

def Good (x : Paint) : Prop :=
  ∀ i, a.Leaf i → a.wind i (x i * (x a.root)⁻¹) ≠ 0

/-- Shortness in each leaf, uniformly in color. -/
def Short (ℓ : ℝ) : Prop :=
  ∀ i, a.Leaf i →
    ∃ l h, h - l < ℓ ∧ ∀ g t, 0 < a.wind i g t → t ∈ Set.Icc l h

end Shape

def reach (S : Finset Nat.Primes) : ℝ :=
  ⨅ p : {p : Nat.Primes // p ∉ S}, Real.log (p.val : ℕ)

/-- Admissibility: on meromorphic, palette and horizon restrictions. -/
def Mode.Ok : Mode W → Shape I → Prop
  | .glob, a => (∀ i, (Mode.glob (W := W)).Hue (a.wind i)) ∧ a.Short (reach S)
  | .laur _, _ => True

/-! ## Number fields -/

/-- Embedding into Qbar and prolongations at places over S. -/
structure Survey (S : Finset Nat.Primes) (K : Type) [Field K] [NumberField K] where
  j : K →ₐ[ℚ] Qbar
  ref : Here S K → Place Qbar
  extends_ref (w) (x : K) : (ref w).val (j x) = w.val.val x

/-- A compact Hausdorff group. -/
structure Team where
  carrier : Type
  [group : Group carrier]
  [top : TopologicalSpace carrier]
  [topGroup : IsTopologicalGroup carrier]
  [compact : CompactSpace carrier]
  [t2 : T2Space carrier]

instance : CoeSort Team Type := ⟨Team.carrier⟩
attribute [instance] Team.group Team.top Team.topGroup Team.compact Team.t2

/-- Geography over K. Places over S, absolute Galois H with its
quotient Q unramified outside S, and decomposition groups D at
the chosen prolongations. -/
structure Nation (W : World S) (K : Type) [Field K] [NumberField K] where
  survey : Survey S K
  V : Type
  [finite : Finite V]
  place : V ≃ Here S K
  down : V → W.V
  below (w) : base (place w).val = base (W.place (down w)).val
  H : Team
  Q : Team
  D : V → Team
  emb : H →ₜ* G
  emb_inj : Function.Injective emb
  emb_range (g) : g ∈ Set.range emb ↔ ∀ x, g (survey.j x) = survey.j x
  proj : H →ₜ* Q
  proj_surj : Function.Surjective proj
  proj_ker (h) : proj h = 1 ↔ Trivial S (emb h)
  loc : ∀ w, D w →ₜ* H
  loc_inj (w) : Function.Injective (loc w)
  loc_range (w) (h) : h ∈ Set.range (loc w) ↔
    shift (survey.ref (place w)) (emb h) = survey.ref (place w)

attribute [instance] Nation.finite

namespace Nation

variable {K : Type} [Field K] [NumberField K] (N : Nation W K)

/-- Global tags: tuple in Q obtained as follows. Write colors on F
as a tuple in H up to simultaneous right translation by an element
of G (thus requiring all relative colors in H), then project. -/
def Global (F : Finset ℝ) (x : Paint) (g : ℝ → N.Q) : Prop :=
  ∃ u, ∀ i ∈ F, ∃ h, N.emb h = x i * u ∧ N.proj h = g i

/-- Local tags: tuple g in H. Recover each color by multiplying g
on the right by a common element carrying the reference place at
`down w` to the chosen prolongation at w. Thus the place obtained
by acting by that color on the reference is a place over w. -/
def Local (w : N.V) (F : Finset ℝ) (x : Paint) (g : ℝ → N.H) : Prop :=
  ∃ u, shift (N.survey.ref (N.place w)) u = W.ref (N.down w) ∧
    ∀ i ∈ F, N.emb (g i) = x i * u

end Nation

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent
