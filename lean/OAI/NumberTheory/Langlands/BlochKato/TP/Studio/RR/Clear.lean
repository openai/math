module

public import Mathlib.Basic.ENNReal.Operations
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Compact

/-!
Working with separated Point modules: closure of zero is zero.
This will allow changing ambient freely (no need for Stone ambient
or topology).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

open scoped ENNReal

class Clear (E : Point) (A : Type) [AddCommGroup A] [Module E.R A] : Prop where
  sep : E.close (⊥ : Submodule E.R A) = ⊥

variable {E : Point} {A B C : Type}
  [AddCommGroup A] [Module E.R A] [AddCommGroup B] [Module E.R B]
  [AddCommGroup C] [Module E.R C]

theorem clear_of_stone (s : E.Stone A) : Clear E A := ⟨s.close_eq E.compact_zero⟩

theorem close_ker [Clear E B] (f : A →ₗ[E.R] B) : E.close f.ker = f.ker := by
  change E.close ((⊥ : Submodule E.R B).comap f) = _
  rw [E.close_comap, Clear.sep]
  rfl

theorem clear_of_injective [Clear E B] (f : A →ₗ[E.R] B) (hf : Function.Injective f) :
    Clear E A := by
  constructor
  rw [← LinearMap.ker_eq_bot.mpr hf, close_ker]

theorem clear_sub [Clear E A] (U : Submodule E.R A) : Clear E U :=
  clear_of_injective U.subtype Subtype.val_injective

theorem clear_quot (N : Submodule E.R A) (c : E.close N = N) : Clear E (A ⧸ N) := by
  constructor
  apply Submodule.comap_injective_of_surjective N.mkQ_surjective
  rw [← E.close_comap]
  change E.close N.mkQ.ker = N.mkQ.ker
  rwa [Submodule.ker_mkQ]

theorem clear_pi {ι : Type} {X : ι → Type} [∀ i, AddCommGroup (X i)]
    [∀ i, Module E.R (X i)] [∀ i, Clear E (X i)] : Clear E (∀ i, X i) := by
  constructor
  apply bot_unique
  intro x hx
  change x = 0
  funext i
  let f : (∀ j, X j) →ₗ[E.R] X i := LinearMap.proj i
  exact show x ∈ f.ker from ((E.close_mono bot_le).trans (close_ker f).le) hx

theorem clear_elem (h : ∀ x : A, ∃ U : Submodule E.R A, x ∈ U ∧ Clear E U) :
    Clear E A := by
  constructor
  apply bot_unique
  intro x hx
  obtain ⟨U,xu,c⟩ := h x
  have r : (⟨x,xu⟩ : U) ∈ (E.close ⊥).comap U.subtype := hx
  rw [← E.close_comap] at r
  change _ ∈ E.close U.subtype.ker at r
  rw [Submodule.ker_subtype, Clear.sep] at r
  exact congrArg Subtype.val (show (⟨x,xu⟩ : U) = 0 from r)

/-- In a finite Stone domain a closed submodule is compact. -/
theorem compact_closed (s : E.Stone A) (p : E.length A ≠ ⊤)
    (U : Submodule E.R A) (c : E.close U = U) : E.Compact (U : Set A) := by
  rw [← c]
  exact s.compact_close (ne_top_of_le_ne_top p (E.length_submodule_le U))

theorem stone_surj [Clear E B] (s : E.Stone A) (p : E.length A ≠ ⊤)
    (f : A →ₗ[E.R] B) (hf : Function.Surjective f) : E.Stone B :=
  s.of_ker f hf (compact_closed s p _ (close_ker f))

@[ext]
structure Pebble (E : Point) (A : Type) [AddCommGroup A] [Module E.R A] where
  sub : Submodule E.R A
  stone : E.Stone sub
  finite : E.length sub ≠ ⊤

namespace Pebble

variable {x y : Pebble E A}

theorem ext_sub : Function.Injective (sub : Pebble E A → _) := by rintro ⟨⟩ ⟨⟩ h; cases h; rfl

instance : Membership A (Pebble E A) := ⟨fun x a => a ∈ x.sub⟩

instance : PartialOrder (Pebble E A) := PartialOrder.lift sub ext_sub

instance : OrderBot (Pebble E A) where
  bot := ⟨⊥, Point.Stone.subsingleton, by rw [E.length_bot]; exact ENNReal.zero_ne_top⟩
  bot_le _ := show (⊥ : Submodule E.R A) ≤ _ from bot_le

theorem sub_le : x.sub ≤ y.sub ↔ x ≤ y := Iff.rfl

theorem sub_bot : (⊥ : Pebble E A).sub = ⊥ := rfl

theorem compact (x : Pebble E A) : E.Compact (x.sub : Set A) := by
  have h := x.stone.linear_range x.sub.subtype
  rwa [Submodule.range_subtype] at h

def of_surj [Clear E B] (s : E.Stone A) (p : E.length A ≠ ⊤)
    (U : Submodule E.R B) (f : A →ₗ[E.R] U) (hf : Function.Surjective f) :
    Pebble E B :=
  have : Clear E U := clear_sub U
  ⟨U, stone_surj s p f hf, ne_top_of_le_ne_top p (E.length_le_of_surjective f hf)⟩

def of_range [Clear E B] (s : E.Stone A) (p : E.length A ≠ ⊤)
    (U : Submodule E.R B) (f : A →ₗ[E.R] B) (hf : f.range = U) : Pebble E B :=
  of_surj s p U (f.codRestrict U fun a => hf.le ⟨a,rfl⟩) (by
    intro b
    obtain ⟨a,e⟩ := hf.ge b.property
    exact ⟨a,Subtype.ext e⟩)

def send [Clear E B] (f : A →ₗ[E.R] B) (x : Pebble E A) : Pebble E B :=
  of_range x.stone x.finite (x.sub.map f) (f.comp x.sub.subtype)
    (by rw [LinearMap.range_comp, Submodule.range_subtype])

theorem sub_send [Clear E B] (f : A →ₗ[E.R] B) (x : Pebble E A) :
    (send f x).sub = x.sub.map f := rfl

variable [Clear E A]

def cup (x y : Pebble E A) : Pebble E A :=
  of_range (x.stone.prod y.stone)
    (by rw [E.length_prod]; exact ENNReal.add_ne_top.mpr ⟨x.finite,y.finite⟩)
    (x.sub ⊔ y.sub) (x.sub.subtype.coprod y.sub.subtype)
    (by rw [LinearMap.range_coprod, Submodule.range_subtype, Submodule.range_subtype])

instance : SemilatticeSup (Pebble E A) where
  sup := cup
  le_sup_left x y := show x.sub ≤ x.sub ⊔ y.sub from le_sup_left
  le_sup_right x y := show y.sub ≤ x.sub ⊔ y.sub from le_sup_right
  sup_le x y z h k := show x.sub ⊔ y.sub ≤ z.sub from sup_le h k

theorem sub_sup (x y : Pebble E A) : (x ⊔ y).sub = x.sub ⊔ y.sub := rfl

omit [Clear E A] in
theorem comap_compact_of_le (h : x ≤ y) :
    E.Compact (x.sub.comap y.sub.subtype : Set y.sub) := by
  have r := x.stone.linear_range (Submodule.inclusion (show x.sub ≤ y.sub from h))
  rwa [Submodule.range_inclusion] at r

omit [Clear E A] in
theorem close_eq_of_le (h : y ≤ x) :
    x.sub ⊓ E.close y.sub = y.sub := by
  refine le_antisymm ?_ (le_inf h (E.le_close _))
  intro a ha
  have r : (⟨a,ha.1⟩ : x.sub) ∈ (E.close y.sub).comap x.sub.subtype := ha.2
  rw [← E.close_comap, x.stone.close_eq (comap_compact_of_le h)] at r
  exact r

theorem close_rel (x y : Pebble E A) :
    x.sub ⊓ E.close y.sub = x.sub ⊓ y.sub := by
  conv_lhs =>
    rw [← inf_eq_left.mpr (sub_le.mpr (le_sup_left (a := x) (b := y)))]
  rw [inf_assoc, close_eq_of_le le_sup_right]

/-- Package any closed-in-a-pebble submodule. -/
def of_closed (x : Pebble E A) (U : Submodule E.R A)
    (eq : x.sub ⊓ E.close U = U) : Pebble E A :=
  let V := (E.close U).comap x.sub.subtype
  of_range (x.stone.submodule (A := V) (compact_closed x.stone x.finite _
      (by unfold V; rw [E.close_comap,E.close_close])))
    (ne_top_of_le_ne_top x.finite (E.length_submodule_le _)) U (x.sub.subtype.comp V.subtype)
    (by rw [LinearMap.range_comp, Submodule.range_subtype]
        unfold V
        rw [Submodule.map_comap_eq, Submodule.range_subtype, eq])

def shade (N : Submodule E.R A) (x : Pebble E A) : Pebble E A :=
  of_closed x (x.sub ⊓ E.close N) (by
    rw [E.close_inf, E.close_close, ← inf_assoc, inf_eq_left.mpr (E.le_close _)])

theorem sub_shade (N : Submodule E.R A) (x : Pebble E A) :
    (shade N x).sub = x.sub ⊓ E.close N := rfl

instance : SemilatticeInf (Pebble E A) where
  inf x y := of_closed x (x.sub ⊓ y.sub) (by
    rw [E.close_inf, ← inf_assoc, inf_eq_left.mpr (E.le_close _), close_rel])
  inf_le_left x y := show x.sub ⊓ y.sub ≤ _ from inf_le_left
  inf_le_right x y := show x.sub ⊓ y.sub ≤ _ from inf_le_right
  le_inf x y z h k := show x.sub ≤ y.sub ⊓ z.sub from le_inf h k

instance : Lattice (Pebble E A) where

theorem sub_inf (x y : Pebble E A) : (x ⊓ y).sub = x.sub ⊓ y.sub := rfl

end Pebble
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
