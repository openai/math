module
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Equiv.Basic

/-! Finitely supported permutations of axes, for marker transfer. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer

open Finset

def finiteSupportSubgroup : Subgroup (Equiv.Perm ℕ) where
  carrier := {σ | ∃ s : Finset ℕ, ∀ i ∉ s, σ i = i}
  one_mem' := ⟨∅,fun _ _ => rfl⟩
  mul_mem' := by
    rintro σ τ ⟨s,hs⟩ ⟨t,ht⟩
    refine ⟨s ∪ t, fun i hi => ?_⟩
    rw [Equiv.Perm.mul_apply, ht i (fun h => hi (mem_union_right s h))]
    exact hs i (fun h => hi (mem_union_left t h))
  inv_mem' := by
    rintro σ ⟨s,hs⟩
    exact ⟨s,fun i hi => σ.injective ((σ.apply_symm_apply i).trans (hs i hi).symm)⟩

/-- Group of finitely supported permutations. -/
def FPerm : Type := finiteSupportSubgroup

instance : Group FPerm := inferInstanceAs (Group finiteSupportSubgroup)

namespace FPerm

def equiv (σ : FPerm) : Equiv.Perm ℕ := σ.val

instance : CoeFun FPerm (fun _ => ℕ → ℕ) := ⟨fun σ => σ.equiv⟩

@[ext] theorem ext {σ τ : FPerm} (h : ∀ i, σ i = τ i) : σ = τ :=
  Subtype.ext (Equiv.ext h)

theorem inj (σ : FPerm) : Function.Injective σ := σ.equiv.injective
@[simp] theorem coe_one : ⇑(1 : FPerm) = id := rfl
theorem coe_mul (σ τ : FPerm) : ⇑(σ * τ) = σ ∘ τ := rfl
@[simp] theorem mul_apply (σ τ : FPerm) (i : ℕ) : (σ * τ) i = σ (τ i) := rfl
@[simp] theorem inv_apply (σ : FPerm) (i : ℕ) : σ⁻¹ (σ i) = i := σ.equiv.symm_apply_apply _
@[simp] theorem apply_inv (σ : FPerm) (i : ℕ) : σ (σ⁻¹ i) = i := σ.equiv.apply_symm_apply _

/-- Supported on `s`. -/
def On (σ : FPerm) (s : Finset ℕ) : Prop := ∀ ⦃i⦄, i ∉ s → σ i = i

theorem exists_on (σ : FPerm) : ∃ s, σ.On s := σ.property

variable {σ τ : FPerm} {s t : Finset ℕ}

theorem On.mono (h : σ.On s) (sub : s ⊆ t) : σ.On t := fun _ hi => h (hi <| sub ·)

theorem on_one (s) : (1 : FPerm).On s := fun _ _ => rfl

theorem On.mul (h : σ.On s) (k : τ.On s) : (σ * τ).On s :=
  fun i hi => by rw [mul_apply, k hi, h hi]

theorem On.inv (h : σ.On s) : σ⁻¹.On s :=
  fun _ hi => σ.inj ((apply_inv ..).trans (h hi).symm)

theorem On.mem (h : σ.On s) {i} (hi : i ∈ s) : σ i ∈ s := by
  by_contra hn
  exact hn ((σ.inj (h hn)).symm ▸ hi)

theorem On.image (h : σ.On s) : s.image σ = s := by
  ext i
  rw [mem_image]
  exact ⟨by rintro ⟨j,hj,rfl⟩; exact h.mem hj, fun hi => ⟨_,h.inv.mem hi,apply_inv ..⟩⟩

theorem On.fix (h : σ.On s) (d : Disjoint s t) {i} (hi : i ∈ t) : σ i = i :=
  h (fun e => disjoint_left.mp d e hi)

theorem On.comm (h : σ.On s) (k : τ.On t) (d : Disjoint s t) : σ * τ = τ * σ := by
  ext i
  rw [mul_apply, mul_apply]
  by_cases his : i ∈ s
  · rw [k.fix d.symm his, k.fix d.symm (h.mem his)]
  by_cases hit : i ∈ t
  · rw [h his, h.fix d (k.mem hit)]
  rw [k hit, h his, k hit]

theorem On.ext (h : σ.On s) (k : τ.On s) (e : ∀ i ∈ s, σ i = τ i) : σ = τ :=
  FPerm.ext fun i => if hi : i ∈ s then e i hi else (h hi).trans (k hi).symm

/-- Finite subgroup supported on `s`. -/
def supported (s : Finset ℕ) : Subgroup FPerm where
  carrier := {σ | σ.On s}
  one_mem' := on_one _
  mul_mem' := On.mul
  inv_mem' := On.inv

instance (s) : Finite (supported s) :=
  Finite.of_injective (fun σ i => (⟨σ.val i.val, On.mem σ.property i.property⟩ : s) : _ → s → s)
    (fun σ τ e => Subtype.ext (On.ext σ.property τ.property
      (fun i hi => congrArg Subtype.val (congrFun e ⟨i,hi⟩))))

def swap (i j : ℕ) : FPerm :=
  ⟨Equiv.swap i j, {i,j}, fun k hk =>
    Equiv.swap_apply_of_ne_of_ne
      (fun h => hk (by simp [h]))
      (fun h => hk (by simp [h]))⟩

theorem extends_inj (s : Finset ℕ) {f : ℕ → ℕ} (hf : Function.Injective f) :
    ∃ σ : FPerm, Set.EqOn σ f s := by
  induction s using Finset.induction with
  | empty => exact ⟨1,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨σ,hσ⟩ := ih
    refine ⟨swap (σ i) (f i) * σ,fun j hj => ?_⟩
    change Equiv.swap (σ i) (f i) (σ j) = f j
    rcases mem_insert.mp hj with rfl | hj
    · exact Equiv.swap_apply_left ..
    have ne : j ≠ i := fun h => hi (h ▸ hj)
    rw [Equiv.swap_apply_of_ne_of_ne (σ.inj.ne ne)]
    · exact hσ hj
    · exact fun h => hf.ne ne ((hσ hj).symm.trans h)

section push

theorem push_aux (h : σ.On s) (e : ℕ ↪ ℕ) {i} (hi : i ∉ s.image e) :
    σ.equiv.viaEmbedding e i = i := by
  by_cases hr : i ∈ Set.range e
  · obtain ⟨j,rfl⟩ := hr
    rw [Equiv.Perm.viaEmbedding_apply]
    exact congrArg e (h (hi <| mem_image_of_mem _ ·))
  · exact Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hr

/-- Push support along an embedding. -/
def push (σ : FPerm) (e : ℕ ↪ ℕ) : FPerm :=
  ⟨σ.equiv.viaEmbedding e,
    let ⟨s,h⟩ := σ.exists_on
    ⟨s.image e,fun _ => push_aux h e⟩⟩

@[simp] theorem push_apply (σ : FPerm) (e : ℕ ↪ ℕ) (i) : σ.push e (e i) = e (σ i) :=
  Equiv.Perm.viaEmbedding_apply _ _ _

theorem push_miss (σ : FPerm) (e : ℕ ↪ ℕ) {i} (h : i ∉ Set.range e) : σ.push e i = i :=
  Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ h

theorem On.push (h : σ.On s) (e : ℕ ↪ ℕ) : (σ.push e).On (s.image e) :=
  fun _ => push_aux h e

@[simp] theorem push_one (e) : (1 : FPerm).push e = 1 :=
  Subtype.ext (map_one (Equiv.Perm.viaEmbeddingHom e))

theorem push_mul (σ τ : FPerm) (e) : (σ * τ).push e = σ.push e * τ.push e :=
  Subtype.ext (map_mul (Equiv.Perm.viaEmbeddingHom e) σ.equiv τ.equiv)

@[simp] theorem push_refl (σ : FPerm) : σ.push (.refl _) = σ :=
  ext fun i => push_apply σ (.refl _) i

theorem push_push (σ : FPerm) (e f) : (σ.push e).push f = σ.push (e.trans f) := by
  obtain ⟨s,h⟩ := σ.exists_on
  have he : (s.image e).image f = s.image (e.trans f) := image_image ..
  apply ((h.push e).push f).ext (he.symm ▸ h.push (e.trans f))
  rw [he]
  intro i hi
  obtain ⟨j,-,rfl⟩ := mem_image.mp hi
  rw [push_apply σ]
  change (σ.push e).push f (f (e j)) = f (e (σ j))
  rw [push_apply, push_apply]

theorem On.intertwine {e : ℕ ↪ ℕ} (h : σ.On s) (ext : Set.EqOn τ e s) :
    τ * σ = σ.push e * τ := by
  apply FPerm.ext
  intro i
  rw [mul_apply, mul_apply]
  by_cases hi : i ∈ s
  · rw [ext (h.mem hi), ext hi, push_apply]
  · rw [h hi, h.push e]
    intro hn
    obtain ⟨j,hj,hji⟩ := mem_image.mp hn
    exact hi ((τ.inj ((ext hj).trans hji)) ▸ hj)

end push
end FPerm
end OAI.NumberTheory.BSD.RADCOM.C06.Transfer
