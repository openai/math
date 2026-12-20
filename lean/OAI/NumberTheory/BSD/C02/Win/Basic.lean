module
public import OAI.NumberTheory.BSD.C02.Win.Defs

/-!
# Basic box operations: slice, homomorphisms, concrete boxes
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.HeckeWeil G

namespace OAI.NumberTheory.BSD.C02.Win

universe u v

namespace Box

variable {B : Box} {C : Box} {D : Box}

/-- Slice along an axis. Meaningful on axis-full boxes. -/
def slice (B : Box) (I J : Slots) (i : I) (z : B (I.prod J)) : B J :=
  have : Nonempty (B J) := ⟨⊥⟩
  Classical.epsilon fun x => B.axis I J i x = z ⊓ B.axis I J i ⊤

lemma AxisFull.axis_slice (h : B.AxisFull) (I J : Slots) (i : I) (z : B (I.prod J)) :
    B.axis I J i (B.slice I J i z) = z ⊓ B.axis I J i ⊤ :=
  Classical.epsilon_spec (h I J i _ inf_le_right)

lemma slice_of_exists {I J : Slots} {i : I} {z : B (I.prod J)}
    (h : ∃ x, B.axis I J i x = z ⊓ B.axis I J i ⊤) :
    B.axis I J i (B.slice I J i z) = z ⊓ B.axis I J i ⊤ :=
  Classical.epsilon_spec h

/-- Axis injectivity. -/
def AxisInj (B : Box) : Prop :=
  ∀ (I J : Slots) (i : I), Function.Injective (B.axis I J i)

lemma AxisInj.eq_slice (h : B.AxisInj) {I J : Slots} {i : I} {z : B (I.prod J)} {x : B J}
    (hx : B.axis I J i x = z ⊓ B.axis I J i ⊤) :
    x = B.slice I J i z :=
  h I J i (hx.trans (slice_of_exists ⟨x, hx⟩).symm)

namespace Hom

def id (B : Box) : B.Hom B where
  app _ x := x
  map_bot _ := rfl
  map_top _ := rfl
  map_inf _ _ _ := rfl
  map_sup _ _ _ := rfl
  map_mix _ _ _ := rfl
  map_perm _ _ _ _ := rfl
  map_block _ _ _ := rfl

def comp (g : C.Hom D) (f : B.Hom C) : B.Hom D where
  app I x := g I (f I x)
  map_bot _ := by rw [map_bot, map_bot]
  map_top _ := by rw [map_top, map_top]
  map_inf _ _ _ := by rw [map_inf, map_inf]
  map_sup _ _ _ := by rw [map_sup, map_sup]
  map_mix _ _ _ := by rw [map_mix, map_mix]
  map_perm _ _ _ _ := by rw [map_perm, map_perm]
  map_block _ _ _ := by rw [map_block, map_block]

variable (f : B.Hom C)

lemma mono (I : Slots) : Monotone (f I) := by
  intro x y h
  rw [← inf_eq_left, ← f.map_inf, inf_eq_left.mpr h]

lemma le_iff (hf : ∀ I, Function.Injective (f I)) {I : Slots} {x y : B I} :
    f I x ≤ f I y ↔ x ≤ y := by
  rw [← inf_eq_left, ← f.map_inf, (hf I).eq_iff, inf_eq_left]

lemma map_axis (I J : Slots) (i : I) (x : B J) :
    f _ (B.axis I J i x) = C.axis I J i (f J x) := by
  rw [axis, axis, f.map_block]
  congr 1
  funext j
  unfold Slots.only
  split
  · rfl
  · exact f.map_bot J

lemma map_slice_aux (h : B.AxisFull) (I J : Slots) (i : I) (z : B (I.prod J)) :
    C.axis I J i (f J (B.slice I J i z)) = f _ z ⊓ C.axis I J i ⊤ := by
  rw [← f.map_axis, h.axis_slice, f.map_inf, f.map_axis, f.map_top]

lemma map_slice (h : B.AxisFull) (k : C.AxisInj) (I J : Slots) (i : I)
    (z : B (I.prod J)) :
    f J (B.slice I J i z) = C.slice I J i (f _ z) :=
  k.eq_slice (f.map_slice_aux h I J i z)

lemma transfer_full (h : B.AxisFull) (surj : ∀ I, Function.Surjective (f I)) :
    C.AxisFull := by
  intro I J i z hz
  obtain ⟨y, rfl⟩ := surj _ z
  exact ⟨_, (f.map_slice_aux h I J i y).trans (inf_eq_left.mpr hz)⟩

end Hom

section concrete

variable (V : Type u) [AddCommGroup V] [Module ℚ V]

lemma mem_block (I J : Slots) (x : I → Submodule ℚ (J → V)) (z : I.prod J → V) :
    z ∈ (subspaces V).block I J x ↔
      ∀ i, (fun j => z (i, j)) ∈ x i := by
  change (∀ i ∈ Set.univ, (fun j => z (i,j)) ∈ x i) ↔ _
  simp

lemma mem_perm (I J : Slots) (e : I ≃ J) (x : Submodule ℚ (I → V)) (z : J → V) :
    z ∈ (subspaces V).perm I J e x ↔
      (fun i => z (e i)) ∈ x := by
  change (∃ y ∈ x, (fun j => y (e.symm j)) = z) ↔ _
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro h
    exact ⟨_, h, funext fun j => congrArg z (e.apply_symm_apply j)⟩

/-- Injection onto an axis. -/
def single (I J : Slots) (i : I) : (J → V) →ₗ[ℚ] I.prod J → V where
  toFun x p := I.only i (x p.2) 0 p.1
  map_add' x y := by funext p; simp [Slots.only, apply_ite₂ (· + ·)]
  map_smul' c x := by funext p; simp [Slots.only, smul_ite]

lemma single_apply (I J : Slots) (i : I) (x : J → V) (p) :
    single V I J i x p = I.only i (x p.2) 0 p.1 := rfl

lemma single_injective (I J : Slots) (i : I) :
    Function.Injective (single V I J i) := by
  intro x y e
  funext j
  simpa [single, Slots.only] using congrFun e (i, j)

lemma axis_subspaces (I J : Slots) (i : I) (x : Submodule ℚ (J → V)) :
    (subspaces V).axis I J i x = x.map (single V I J i) := by
  apply Submodule.ext
  intro z
  rw [axis, mem_block, Submodule.mem_map]
  constructor
  · intro h
    refine ⟨fun j => z (i,j), ?_, ?_⟩
    · simpa [Slots.only] using h i
    · funext ⟨i', j⟩
      by_cases e : i' = i
      · simp [single, Slots.only, e]
      · have he : (fun j => z (i',j)) = 0 := by simpa [Slots.only, e] using h i'
        simpa [single, Slots.only, e] using (congrFun he j).symm
  · rintro ⟨y, hy, rfl⟩ i'
    by_cases e : i' = i
    · simpa [single, Slots.only, e] using hy
    · simpa [single, Slots.only, e] using (show (fun _ : J => 0) = (0 : J → V) from rfl)

lemma inj_subspaces : (subspaces V).AxisInj := by
  intro I J i x y e
  rw [axis_subspaces, axis_subspaces] at e
  exact Submodule.map_injective_of_injective (single_injective V I J i) e

lemma axis_comap (I J : Slots) (i : I) (z : Submodule ℚ (I.prod J → V)) :
    (subspaces V).axis I J i (z.comap (single V I J i)) =
      z ⊓ (subspaces V).axis I J i ⊤ := by
  rw [axis_subspaces, axis_subspaces, Submodule.map_comap_eq, inf_comm]
  rw [LinearMap.range_eq_map]

lemma full_subspaces : (subspaces V).AxisFull := by
  intro I J i z h
  exact ⟨_, (axis_comap V I J i z).trans (inf_eq_left.mpr h)⟩

lemma slice_subspaces (I J : Slots) (i : I) (z : Submodule ℚ (I.prod J → V)) :
    (subspaces V).slice I J i z = z.comap (single V I J i) :=
  ((inj_subspaces V).eq_slice (axis_comap V I J i z)).symm

lemma linear_subspaces (V : Type 1) [AddCommGroup V] [Module ℚ V] :
    (subspaces V).Linear where
  full := full_subspaces V
  rep := ⟨{ V := V, enc := Hom.id _, inj := fun _ => Function.injective_id }⟩

end concrete

namespace Rep

variable (e : B.Rep)

include e in
lemma axisInj : B.AxisInj := by
  intro I J i x y h
  apply e.inj J
  apply inj_subspaces e.V I J i
  rw [← e.enc.map_axis, ← e.enc.map_axis, h]

lemma enc_le {I : Slots} {x y : B I} : e.enc I x ≤ e.enc I y ↔ x ≤ y :=
  e.enc.le_iff e.inj

def restrict (f : C.Hom B) (hf : ∀ I, Function.Injective (f I)) : C.Rep where
  V := e.V
  enc := e.enc.comp f
  inj I := (e.inj I).comp (hf I)

end Rep

lemma Linear.axisInj (h : B.Linear) : B.AxisInj :=
  h.rep.some.axisInj

lemma Linear.restrict (h : B.Linear) (f : C.Hom B) (hf : ∀ I, Function.Injective (f I))
    (k : C.AxisFull) : C.Linear where
  rep := h.rep.map fun e => e.restrict f hf
  full := k

end Box
end OAI.NumberTheory.BSD.C02.Win
