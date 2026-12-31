module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout.Root

/-!
# Saturation over countable tuples
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout

open Set

variable {W : Field} {α β : Type}

theorem eval_project {A : Obs W β} {x : β → X W} (h : x ∈ eval A)
    (f : α → β) (hf : Function.Injective f) :
    x ∘ f ∈ eval (A.project f hf) :=
  eval_sub.mp (eval_mono (B := (A.project f hf).sub f) (fun _ _ t => ⟨_,t,rfl⟩) h)

/-- Exact projection for compact constraint systems. -/
theorem solve [Countable α] [Countable β] (T : System W (α ⊕ β)) (x : α → X W)
    (ok : ∀ A ∈ T.basis, x ∈ eval A.left) :
    ∃ y, T.sat (Sum.elim x y) := by
  obtain ⟨a,ha⟩ := Countable.exists_injective_nat α
  obtain ⟨b,hb⟩ := Countable.exists_injective_nat β
  let u := Set.univ (α := ℕ)
  let j : α → u := fun i => ⟨a i,trivial⟩
  have ij : Function.Injective j := fun _ _ h => ha (congrArg Subtype.val h)
  let L : Label W := ⟨u,T.sub (Sum.map j b)⟩
  let p : u → Var W := Function.extend j (name ∘ x) (fun _ => Classical.ofNonempty)
  let n := Node.make L 0 true p
  have eq : var ∘ p ∘ j = x := funext fun i =>
    (congrArg var (ij.extend_apply (name ∘ x) (fun _ => Classical.ofNonempty) i)).trans (named _)
  have nact : n ∈ active := by
    apply activate rfl
    rintro _ ⟨A,h,rfl⟩
    apply (eval_inst p).mp
    have t : var ∘ p ∈ eval (A.left.sub j) := eval_sub.mpr (by
      rw [Function.comp_assoc,eq]
      exact ok _ h)
    refine eval_mono ?_ t
    intro i z hz
    obtain ⟨y,hy⟩ := Obs.mem_left.mp hz
    apply Obs.mem_left.mpr
    let y' := Function.extend b y (fun _ => Classical.ofNonempty)
    refine ⟨y',?_⟩
    have en : Sum.elim z y' ∘ Sum.map j b = Sum.elim (z ∘ j) y :=
      funext (by
        rintro (_|k)
        · rfl
        · exact hb.extend_apply y (fun _ => Classical.ofNonempty) k)
    change Sum.elim z y' ∘ Sum.map j b ∈ A.test i
    rwa [en]
  refine ⟨fun i => var (n,b i),fun A h => ?_⟩
  have need : Need (full W) ((A.sub (Sum.map j b)).sub n.vars) :=
    (Conj.gen (show _ ∈ full W from ⟨n,trivial,nact,_,⟨A,h,rfl⟩,rfl⟩)).need
  have r := eval_sub.mp ((eval_inst _).mpr need)
  have e : (var ∘ n.vars) ∘ Sum.map j b = Sum.elim x (fun i => var (n,b i)) := by
    funext t
    cases t with
    | inl i => exact congrFun eq i
    | inr => rfl
  exact e ▸ r

/-- Induction extending a starting base. -/
theorem propagate {s : Set (Node W)} (P : Node W → Prop) (base : Base s)
    (init : ∀ n ∈ s, P n)
    (step : ∀ t, Base t → s ⊆ t → (∀ n ∈ t, P n) →
      ∀ n ∉ t, Ready t n → P n) : ∀ n, P n := by
  let S := {t | Base t ∧ ∀ n ∈ t, P n}
  let t := ⋃₀ S
  have b : Base t := Base.sUnion S (fun _ h => h.1)
  have le : s ⊆ t := subset_sUnion_of_mem ⟨base,init⟩
  have ok : ∀ n ∈ t, P n := by rintro n ⟨_,h,g⟩; exact h.2 _ g
  have : t = univ := all_ready t (by
    intro n r
    by_contra h
    exact h ⟨_,⟨b.insert r, by
      rintro _ (e|g)
      · exact e ▸ step t b le ok _ h r
      · exact ok _ g⟩,mem_insert ..⟩)
  exact fun n => ok n (this ▸ trivial)

end OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout
