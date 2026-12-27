module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.ScreenBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Tight
public import Mathlib.Algebra.Module.CharacterModule
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CohomCharacter

/-!
# Testing linear problems on finite modules

Ingredients for a presentation lemma in the patch argument.
-/
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch

lemma card_characterModule (M : Type*) [AddCommGroup M] [Finite M] :
    Nat.card (CharacterModule M) = Nat.card M :=
  Common.QModZ.card_dual M

scoped instance (M : Type*) [AddCommGroup M] [Finite M] : Finite (CharacterModule M) :=
  inferInstanceAs (Finite (Common.QModZ.Dual M))

/-- An assignment of solution predicates on all modules, not necessarily
preserved by maps. `U` is an index set (not necessarily finite). -/
structure Problem (R U : Type) [CommRing R] where
  Good {M : Type} [AddCommGroup M] [Module R M] : (U → M) → Prop

variable {R U V : Type} [CommRing R]

namespace Problem

variable (P : Problem R U) (Q : Problem R V)

/-- The solution set at `M`. -/
abbrev Solutions (M : Type) [AddCommGroup M] [Module R M] :=
  {x : U → M // P.Good x}

/-- Properties *only on finite modules* needed for the presentation lemma. -/
structure Testable : Prop where
  zero : ∀ {M : Type} [AddCommGroup M] [Module R M] [Finite M], P.Good (0 : U → M)
  add : ∀ {M : Type} [AddCommGroup M] [Module R M] [Finite M] {x y : U → M},
    P.Good x → P.Good y → P.Good (x + y)
  map : ∀ {M N : Type} [AddCommGroup M] [Module R M] [Finite M]
    [AddCommGroup N] [Module R N] [Finite N] {x : U → M}
    (f : M →ₗ[R] N), P.Good x → P.Good (f ∘ x)
  reflect : ∀ {M N : Type} [AddCommGroup M] [Module R M] [Finite M]
    [AddCommGroup N] [Module R N] [Finite N] {x : U → M}
    (f : M →ₗ[R] N), Function.Injective f → P.Good (f ∘ x) → P.Good x
  finite : ∀ (M : Type) [AddCommGroup M] [Module R M] [Finite M], Finite (P.Solutions M)

/-- Condition for all solutions to be controlled by finite solutions. -/
def Rises : Prop :=
  ∀ {M : Type} [AddCommGroup M] [Module R M] (x : U → M),
    P.Good x ↔
     ∃ S : Submodule R M, S.FG ∧ ∃ y : U → S, S.subtype ∘ y = x ∧
      ∀ {N : Type} [AddCommGroup N] [Module R N] [Finite N] (f : S →ₗ[R] N),
        P.Good (f ∘ y)

/-- Greenberg–Wiles-type numerical identity. -/
def Counts (d : ℕ) : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Module R M] [Finite M],
    Nat.card (P.Solutions (CharacterModule M)) = Nat.card M ^ d * Nat.card (Q.Solutions M)

namespace Testable

variable {P} (h : P.Testable)
  {M N : Type} [AddCommGroup M] [Module R M] [Finite M] [AddCommGroup N] [Module R N] [Finite N]

include h

lemma nonempty : Nonempty (P.Solutions M) := ⟨⟨0, h.zero⟩⟩

lemma card_pos : 0 < Nat.card (P.Solutions M) :=
  have : Nonempty (P.Solutions M) := h.nonempty
  have := h.finite M
  Nat.card_pos

lemma neg {x : U → M} (hx : P.Good x) : P.Good (-x) :=
  h.map (-LinearMap.id : M →ₗ[R] M) hx

lemma sub {x y : U → M} (hx : P.Good x) (hy : P.Good y) : P.Good (x-y) := by
  rw [sub_eq_add_neg]
  exact h.add hx (h.neg hy)

lemma map_iff {x : U → M} {f : M →ₗ[R] N} (hf : Function.Injective f) :
    P.Good (f ∘ x) ↔ P.Good x :=
  ⟨h.reflect f hf, h.map f⟩

def push (f : M →ₗ[R] N) (x : P.Solutions M) : P.Solutions N :=
  ⟨f ∘ x.val, h.map f x.property⟩

lemma push_injective {f : M →ₗ[R] N} (hf : Function.Injective f) :
    Function.Injective (h.push f) :=
  fun _ _ e => Subtype.ext (funext fun _ => hf (congrFun (congrArg Subtype.val e) _))

lemma card_le {f : M →ₗ[R] N} (hf : Function.Injective f) :
    Nat.card (P.Solutions M) ≤ Nat.card (P.Solutions N) :=
  have := h.finite N
  Nat.card_le_card_of_injective _ (h.push_injective hf)

lemma prod {x : U → M} {y : U → N} (hx : P.Good x) (hy : P.Good y) :
    P.Good (fun u => (x u, y u)) := by
  convert h.add (h.map (LinearMap.inl R M N) hx) (h.map (LinearMap.inr R M N) hy) using 1
  ext <;> simp

end Testable
end Problem

namespace Screen

variable (S : Screen R U) (P : Problem R U)

/-- Problem encoded by a screen. -/
def problem : Problem R U := ⟨S.Accepts⟩

lemma testable : S.problem.Testable where
  zero := S.accepts_zero
  add := Accepts.add
  map f hx := hx.map f
  reflect _ hf := (S.accepts_map_iff hf _).mp
  finite M := inferInstanceAs (Finite (S.space M))

lemma rises [TopologicalSpace R] [Tight R] : S.problem.Rises := by
  intro M _ _ x
  constructor
  · intro h
    change S.Accepts x at h
    let D := Submodule.span R (Set.range x)
    let y : U → D := fun u => ⟨x u, Submodule.subset_span ⟨u, rfl⟩⟩
    have g : S.Accepts y := (S.accepts_map_iff D.subtype_injective y).mp h
    exact ⟨D, h.fg, y, rfl, fun f => g.map f⟩
  · rintro ⟨D, h, y, rfl, H⟩
    have := Module.Finite.iff_fg.mpr h
    exact (S.accepts_separate y fun m k => Tight.separate R D (fun f => k f (H f))).map _

def RealizesFinite : Prop :=
  ∀ {M : Type} [AddCommGroup M] [Module R M] [Finite M] (x : U → M),
    S.Accepts x ↔ P.Good x

def Realizes : Prop :=
  ∀ {M : Type} [AddCommGroup M] [Module R M] (x : U → M),
    S.Accepts x ↔ P.Good x

variable {S P}

lemma Realizes.finite (h : S.Realizes P) : S.RealizesFinite P := fun x => h x

lemma RealizesFinite.realizes [TopologicalSpace R] [Tight R]
    (h : S.RealizesFinite P) (r : P.Rises) : S.Realizes P := by
  intro M _ _ x
  refine (S.rises x).trans (Iff.trans ?_ (r x).symm)
  constructor
  · rintro ⟨D, g, y, k, H⟩
    exact ⟨D, g, y, k, fun f => (h _).mp (H f)⟩
  · rintro ⟨D, g, y, k, H⟩
    exact ⟨D, g, y, k, fun f => (h _).mpr (H f)⟩

end Screen

/-! ## Equation problems -/

namespace Problem
variable {I J : Type} [Fintype J] (D : Matrix I J R)

def eqns : Problem R J :=
  ⟨fun x => act D x = 0⟩

lemma testable_eqns : (eqns D).Testable where
  zero := act_zero _
  add hx hy := (act_add ..).trans (by rw [hx, hy, zero_add])
  map f hx := by
    simp only [eqns] at hx ⊢
    rw [← map_act, hx]
    exact funext fun _ => map_zero f
  reflect f hf hx := funext fun i => hf
    ((congrFun ((map_act f ..).trans hx) i).trans (map_zero f).symm)
  finite _ := inferInstance

variable (P : Problem R U) (Q : Problem R V)

/-- The test-finite counts match. -/
def Matches : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Module R M] [Finite M],
    Nat.card (P.Solutions M) = Nat.card (Q.Solutions M)

variable {P Q}
lemma Matches.symm (h : P.Matches Q) : Q.Matches P := fun M _ _ _ => (h M).symm

lemma Matches.trans {W : Type} {P' : Problem R W} (h : P.Matches Q)
    (h' : Q.Matches P') : P.Matches P' :=
  fun M _ _ _ => (h M).trans (h' M)

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Screen.RealizesFinite.matches_eqns {S : Screen R U}
    (h : S.RealizesFinite P) : P.Matches (eqns S.D) := by
  intro M _ _ _
  rw [← Nat.card_congr (Equiv.subtypeEquivRight (fun x : U → M => h x))]
  exact Nat.card_congr (S.spaceEquiv M).symm.toEquiv

/-! ## A test and its support -/

variable (R) in
abbrev hull {M : Type} [AddCommGroup M] [Module R M] (x : U → M) : Submodule R M :=
  Submodule.span R (Set.range x)

variable (R) in
lemma mem_hull {M : Type} [AddCommGroup M] [Module R M] (x : U → M) (u : U) :
    x u ∈ hull R x := Submodule.subset_span ⟨u, rfl⟩

variable {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

lemma hull_map (f : M →ₗ[R] N) (x : U → M) :
    (hull R x).map f = hull R (f ∘ x) := by
  simp only [hull, Submodule.map_span, Set.range_comp]

lemma hull_top_iff {S : Submodule R M} (x : U → S) :
    hull R x = ⊤ ↔ hull R (S.subtype ∘ x) = S := by
  rw [← hull_map, ← (Submodule.map_injective_of_injective S.subtype_injective).eq_iff]
  simp

lemma map_zero_of_hull {x : U → M} (hx : hull R x = ⊤) {f : M →ₗ[R] N}
    (h : f ∘ x = 0) : f = 0 := by
  have : hull R x ≤ LinearMap.ker f := by
    rw [hull, Submodule.span_le]
    rintro _ ⟨u, rfl⟩
    exact congrFun h u
  simpa [hx] using this

abbrev restrictTo (S : Submodule R M) (x : U → M) (h : hull R x ≤ S) :
    U → S := fun u => ⟨x u, h (mem_hull R x u)⟩

lemma restrict_full (S : Submodule R M) (x : U → M) (h : hull R x = S) :
    hull R (restrictTo S x h.le) = ⊤ :=
  (hull_top_iff _).mpr h

lemma Testable.restrict [Finite M] (h : P.Testable) {x : U → M} (hx : P.Good x)
    (S : Submodule R M) (k : hull R x ≤ S) :
    P.Good (restrictTo S x k) :=
  h.reflect _ S.subtype_injective hx

/-- A finite solution whose coordinates generate the coefficient module. -/
structure Packet (P : Problem R U) where
  Carrier : Type
  [add : AddCommGroup Carrier]
  [modl : Module R Carrier]
  [fin : Finite Carrier]
  x : U → Carrier
  good : P.Good x
  full : hull R x = ⊤

attribute [instance] Packet.add Packet.modl Packet.fin

def Packet.Covers (a : P.Packet) (x : U → M) : Prop :=
  ∃ f : a.Carrier →ₗ[R] M, f ∘ a.x = x

lemma Testable.cover [Finite M] (h : P.Testable) {x : U → M} (hx : P.Good x) :
    ∃ a : P.Packet, a.Covers x :=
  ⟨⟨hull R x, restrictTo _ x le_rfl, h.restrict hx _ le_rfl, restrict_full _ _ rfl⟩,
    (hull R x).subtype, rfl⟩

lemma Packet.Covers.trans {a b : P.Packet} (h : a.Covers b.x)
    {x : U → M} (h' : b.Covers x) : a.Covers x := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := h'
  exact ⟨g.comp f, by rw [LinearMap.coe_comp, Function.comp_assoc, hf, hg]⟩

lemma Testable.packet (h : P.Testable) : Nonempty P.Packet :=
  let ⟨a, _⟩ := h.cover (h.zero (M := Unit))
  ⟨a⟩

lemma Testable.cover_pair (h : P.Testable) (a b : P.Packet) :
    ∃ c : P.Packet, c.Covers a.x ∧ c.Covers b.x := by
  obtain ⟨c, f, hf⟩ := h.cover (h.prod a.good b.good)
  refine ⟨c, ⟨(LinearMap.fst _ _ _).comp f, ?_⟩, ⟨(LinearMap.snd _ _ _).comp f, ?_⟩⟩ <;>
    rw [LinearMap.coe_comp, Function.comp_assoc, hf] <;> rfl

lemma Testable.directed (h : P.Testable) {X : Type*} (s : P.Packet → Set X)
    (hmono : ∀ a b : P.Packet, a.Covers b.x → s a ⊆ s b) :
    Directed (· ⊇ ·) s := fun a b =>
  let ⟨c, h1, h2⟩ := h.cover_pair a b
  ⟨c, hmono _ _ h1, hmono _ _ h2⟩

end Problem
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch
