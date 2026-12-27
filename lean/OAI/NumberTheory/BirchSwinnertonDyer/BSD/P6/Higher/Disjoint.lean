module
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Spanning by disjoint representations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
open Module Function


variable {G V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module ℂ V] [Module ℂ W]

/-- Simple for a family of operators (we allow zero module here too). -/
def Simple (r : G → End ℂ V) : Prop :=
  ∀ p : Submodule ℂ V, (∀ g, ∀ x ∈ p, r g x ∈ p) → p = ⊥ ∨ p = ⊤

/-- No nonzero intertwiners. -/
def Apart (r : G → End ℂ V) (s : G → End ℂ W) : Prop :=
  ∀ f : V →ₗ[ℂ] W, (∀ g x, f (r g x) = s g (f x)) → f = 0

variable {r : G → End ℂ V} {s : G → End ℂ W} {f : V →ₗ[ℂ] W}

theorem Simple.injective (h : Simple r)
    (hf : ∀ g x, f (r g x) = s g (f x)) (hne : f ≠ 0) : Injective f := by
  have hp : ∀ g, ∀ x ∈ f.ker, r g x ∈ f.ker := by simp +contextual [hf]
  rcases h _ hp with h|h
  · exact LinearMap.ker_eq_bot.mp h
  · exact (hne (LinearMap.ker_eq_top.mp h)).elim

theorem Simple.surjective (h : Simple s)
    (hf : ∀ g x, f (r g x) = s g (f x)) (hne : f ≠ 0) : Surjective f := by
  have hp : ∀ g, ∀ y ∈ f.range, s g y ∈ f.range := by
    rintro g _ ⟨x,rfl⟩
    exact ⟨r g x,hf g x⟩
  rcases h _ hp with h|h
  · exact (hne (LinearMap.range_eq_bot.mp h)).elim
  · exact LinearMap.range_eq_top.mp h

variable {A : Type*} [AddCommGroup A] [Module ℂ A]

theorem Apart.not_le (h : Apart r s) (hr : Simple r)
    (t : G → End ℂ A) (u : A →ₗ[ℂ] V) (v : A →ₗ[ℂ] W)
    (hu : ∀ g x, u (t g x) = r g (u x))
    (hv : ∀ g x, v (t g x) = s g (v x)) (hne : v ≠ 0) :
    ¬ u.ker ≤ v.ker := by
  intro le
  have hn : u ≠ 0 := by
    rintro rfl
    rw [LinearMap.ker_zero,top_le_iff,LinearMap.ker_eq_top] at le
    contradiction
  have surj := hr.surjective hu hn
  choose c hc using (fun x => surj x)
  have eq (x) : v (c (u x)) = v x := by
    rw [←sub_eq_zero, ←map_sub]
    exact le (by simp [hc])
  let e : V →ₗ[ℂ] W := {
    toFun := fun x => v (c x)
    map_add' := fun x y => by
      obtain ⟨x,rfl⟩ := surj x
      obtain ⟨y,rfl⟩ := surj y
      rw [←map_add u,eq,eq,eq,map_add]
    map_smul' := fun a x => by
      obtain ⟨x,rfl⟩ := surj x
      rw [←map_smul u,eq,eq,map_smul]; rfl
  }
  have eq : ∀ x, e (u x) = v x := eq
  have he : e = 0 := by
    apply h
    intro g x
    obtain ⟨x,rfl⟩ := surj x
    rw [←hu,eq,eq,hv]
  exact hne (LinearMap.ext fun x => by rw [←eq,he]; rfl)

variable {ι : Type*} {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
  {ρ : ∀ i, G → End ℂ (M i)}

theorem span_many (hs : ∀ i, Simple (ρ i))
    (hd : Pairwise fun i j => Apart (ρ i) (ρ j))
    (t : G → End ℂ A) (u : ∀ i, A →ₗ[ℂ] M i)
    (hu : ∀ i g x, u i (t g x) = ρ i g (u i x))
    (s : Finset ι) (hn : ∀ i ∈ s, u i ≠ 0)
    (v : ∀ i, M i) : ∃ x, ∀ i ∈ s, u i x = v i := by
  classical
  induction s using Finset.induction_on generalizing A v with
  | empty => exact ⟨0,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨x,hx⟩ := (hs i).surjective (hu i) (hn i (by simp)) (v i)
    let t' (g : G) : End ℂ (u i).ker := (t g).restrict (by simp +contextual [hu])
    let u' (j) := u j ∘ₗ (u i).ker.subtype
    have hn' (j) (hj : j ∈ s) : u' j ≠ 0 := by
      intro he
      apply (hd (show i ≠ j by rintro rfl; contradiction)).not_le (hs i) t (u i) (u j)
        (hu i) (hu j) (hn j (by simp [hj]))
      intro y hy
      exact DFunLike.congr_fun he ⟨y,hy⟩
    obtain ⟨y,hy⟩ := ih t' u' (fun j g x => hu j g x) hn' (fun j => v j - u j x)
    refine ⟨y + x,fun j hj => ?_⟩
    rw [map_add]
    rcases Finset.mem_insert.mp hj with rfl|hj
    · rw [show u j y = 0 from y.2,zero_add,hx]
    · rw [show u j y = _ from hy j hj,sub_add_cancel]

theorem span_orbits [Monoid G] [Finite ι]
    (hs : ∀ i, Simple (ρ i)) (hd : Pairwise fun i j => Apart (ρ i) (ρ j))
    (one : ∀ i, ρ i 1 = 1)
    (mul : ∀ i g h, ρ i (g*h) = ρ i g * ρ i h)
    (p : (∀ i, M i) → Prop)
    (zero : p 0) (add : ∀ x y, p x → p y → p (x+y))
    (smul : ∀ (a : ℂ) x, p x → p (a • x))
    (hp : ∀ i, ∃ x : ∀ j, M j, x i ≠ 0 ∧ ∀ g, p (fun j => ρ j g (x j))) :
    ∀ x, p x := by
  let r (g) : End ℂ (∀ i, M i) :=
    { toFun := fun x i => ρ i g (x i)
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  let s : Submodule ℂ (∀ i, M i) :=
    { carrier := {x | ∀ g, p (r g x)}
      zero_mem' := fun g => (map_zero (r g)).symm ▸ zero
      add_mem' := fun h k g => by rw [map_add]; exact add _ _ (h g) (k g)
      smul_mem' := fun a _ h g => by rw [map_smul]; exact smul _ _ (h g) }
  have he (g h x) : r (h*g) x = r h (r g x) := by
    ext i
    exact DFunLike.congr_fun (mul i h g) (x i)
  let t (g) : End ℂ s := (r g).restrict (by
    intro x hx h
    rw [←he]
    exact hx _)
  let u (i) : s →ₗ[ℂ] M i := {
    toFun := fun x => x.val i
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have hn (i) : u i ≠ 0 := by
    obtain ⟨x,hx,h⟩ := hp i
    intro he
    exact hx (DFunLike.congr_fun he ⟨x,h⟩)
  let := Fintype.ofFinite ι
  intro x
  obtain ⟨y,hy⟩ := span_many hs hd t u (fun _ _ _ => rfl)
    Finset.univ (fun _ _ => hn _) x
  have eq : r 1 y = x := by
    ext i
    change ρ i 1 (u i y) = x i
    rw [one,End.one_apply]
    exact hy i (Finset.mem_univ _)
  rw [←eq]
  exact y.2 1

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
