module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Carry
public import Mathlib.LinearAlgebra.Basis.Basic

/-! # Homogeneous bases and Künneth -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

namespace GAlg

open Function Module

variable {K : Type} [CommRing K] {ι κ : Type 1} {d : ι → ℕ} {n : ℕ}
  {A B C : GAlg K}

def Frame (B : GAlg K) (d : ι → ℕ) (v : ∀ i, B (d i)) : Prop :=
  ∀ n, ∃ b : Basis (Fiber d n) K (B n), ∀ i, b i = atFiber B v i

abbrev Fiber.reindex (d : ι → ℕ) (r : κ → ι) (i : Fiber (d ∘ r) n) : Fiber d n :=
  ⟨r i,i.2⟩

lemma atFiber_reindex (d : ι → ℕ) (v : ∀ i, B (d i)) (r : κ → ι)
    (i : Fiber (d ∘ r) n) :
    atFiber B (d := d ∘ r) (fun j => v (r j)) i =
      atFiber B v (i.reindex d r) := rfl

variable {v : ∀ i, B (d i)}

lemma Frame.linear_independent (h : Frame B d v) (n) :
    LinearIndependent K (atFiber B v (n:=n)) := by
  obtain ⟨b,e⟩ := h n
  rw [← funext e]
  exact b.linearIndependent

lemma Frame.lin_inj (h : Frame B d v) (r : κ → ι) (hr : Injective r) (n)
    [Fintype (Fiber (d ∘ r) n)] :
    Injective (fun x : Fiber (d ∘ r) n → K =>
      ∑ i, x i • atFiber B v (i.reindex d r)) := by
  have e : Injective (Fiber.reindex (n:=n) d r) :=
    fun _ _ e => Subtype.ext (hr (congrArg (Subtype.val (p := fun i => d i=n)) e))
  exact fun x y hxy => funext (Fintype.linearIndependent_iffₛ.mp
    ((h.linear_independent n).comp _ e) x y hxy)

lemma Frame.support (h : Frame B d v) (x : B n) :
    ∃ S : Finset ι, ∀ N : Submodule K (B n),
      (∀ i : Fiber d n, i.val ∈ S → atFiber B v i ∈ N) → x ∈ N := by
  classical
  obtain ⟨b,e⟩ := h n
  refine ⟨(b.repr x).support.image Subtype.val, fun N h => ?_⟩
  rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply,Finsupp.sum]
  refine N.sum_mem fun i hi => N.smul_mem _ ?_
  rw [e]
  exact h i (Finset.mem_image_of_mem _ hi)

lemma Frame.lin_surj (h : Frame B d v) (x : B n) :
    ∃ S : Finset ι, ∀ {κ : Type 1} (r : κ → ι) [Fintype (Fiber (d ∘ r) n)],
      (∀ i ∈ S, i ∈ Set.range r) →
      ∃ y : Fiber (d ∘ r) n → K,
        ∑ i, y i • atFiber B v (i.reindex d r) = x := by
  classical
  obtain ⟨S,h⟩ := h.support x
  refine ⟨S,?_⟩
  intro κ r inst hr
  let L := Fintype.linearCombination K (fun i : Fiber (d ∘ r) n =>
    atFiber B v (i.reindex d r))
  have hx : x ∈ LinearMap.range L := by
    apply h
    rintro ⟨i,e⟩ hi
    obtain ⟨j,rfl⟩ := hr i hi
    refine ⟨Pi.single ⟨j,e⟩ 1,?_⟩
    dsimp [L]
    rw [Fintype.linearCombination_apply_single,one_smul]
  exact hx

open scoped TensorProduct

abbrev tensors (A B : GAlg K) (n) :=
  ∀ t : GMod.Split n, A t.i ⊗[K] B t.j

abbrev pureTensor (A B : GAlg K) {i j} (e : i+j=n) :
    A i →ₗ[K] B j →ₗ[K] tensors A B n := GMod.tmul _ _ e

section

variable [Finite ι] (A B : GAlg K) (d : ι → ℕ) (v : ∀ i, B (d i))

def expandTensor (n) :
    (∀ s : Slot d n, A s.j) →ₗ[K] tensors A B n :=
  ∑ s, ((pureTensor A B s.eq).flip (v s.i)).comp (LinearMap.proj s)

lemma expandTensor_apply (x) :
    expandTensor A B d v n x = ∑ s, pureTensor A B s.eq (x s) (v s.i) := by
  simp [expandTensor,LinearMap.sum_apply]

lemma expandTensor_single [DecidableEq (Slot d n)] (s : Slot d n) (x) :
    expandTensor A B d v n (Pi.single s x) = pureTensor A B s.eq x (v s.i) := by
  rw [expandTensor_apply,Fintype.sum_eq_single s,Pi.single_eq_same]
  intro t ht
  rw [Pi.single_eq_of_ne ht,map_zero,LinearMap.zero_apply]

end

lemma Frame.tensorSupport (h : Frame B d v) (w : tensors A B n) :
    ∃ S : Finset ι, ∀ {κ : Type 1} [Finite κ] (r : κ → ι),
      (∀ i ∈ S, i ∈ Set.range r) →
      w ∈ LinearMap.range (expandTensor A B (d ∘ r) (fun i => v (r i)) n) := by
  classical
  induction w using GMod.tensor_induction (A := A.toGMod) (B := B.toGMod) with
  | zero =>
    refine ⟨∅,?_⟩
    intro κ _ r _
    exact Submodule.zero_mem _
  | add x y hx hy =>
    obtain ⟨S,hS⟩ := hx
    obtain ⟨T,hT⟩ := hy
    refine ⟨S ∪ T,?_⟩
    intro κ _ r hr
    exact Submodule.add_mem _ (hS r (fun i hi => hr i (Finset.mem_union_left _ hi)))
      (hT r (fun i hi => hr i (Finset.mem_union_right _ hi)))
  | @tmul l m e x y =>
    obtain ⟨S,hS⟩ := h.support y
    refine ⟨S,?_⟩
    intro κ _ r hr
    refine hS (Submodule.comap (pureTensor A B e x)
      (LinearMap.range (expandTensor A B (d ∘ r) (fun i => v (r i)) n))) ?_
    rintro ⟨i,rfl⟩ hi
    obtain ⟨j,rfl⟩ := hr i hi
    exact ⟨_,expandTensor_single A B (d ∘ r) (fun i => v (r i)) ⟨j,l,e⟩ x⟩

variable (f : A.Hom C) (g : B.Hom C)

def liftCross (n) : tensors A B n →ₗ[K] C n :=
  GMod.lift (A := A.toGMod) (B := B.toGMod) (fun _ _ e => cross f g e)

lemma liftCross_tmul {i j} (e : i+j=n) (x y) :
    liftCross f g n (pureTensor A B e x y) = C.cup e (f i x) (g j y) :=
  GMod.lift_tmul (A := A.toGMod) (B := B.toGMod) (fun _ _ e => cross f g e) e x y

variable (d v)

lemma liftCross_expand [Finite ι] (x) :
    liftCross f g n (expandTensor A B d v n x) =
      expand f d (fun i => g _ (v i)) n x := by
  rw [expand_apply,expandTensor_apply,map_sum]
  exact Finset.sum_congr rfl fun _ _ => liftCross_tmul ..

lemma liftCross_inj [Finite ι]
    (h : Injective (expand f d (fun i => g _ (v i)) n))
    (w) (hw : w ∈ LinearMap.range (expandTensor A B d v n))
    (e : liftCross f g n w = 0) : w = 0 := by
  obtain ⟨x,rfl⟩ := hw
  rw [liftCross_expand] at e
  rw [h (e.trans (map_zero _).symm), map_zero]

variable {d v}

lemma Frame.kunneth [Finite ι] (h : Frame B d v)
    (e : BasisOver f d (fun i => g _ (v i))) :
    GMod.Kunneth (cross f g) := by
  intro n
  change Bijective (liftCross f g n)
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro w
    obtain ⟨_,h⟩ := h.tensorSupport w
    exact liftCross_inj d v f g (e n).1 w (h _root_.id (fun i _ => ⟨i,rfl⟩))
  · intro z
    obtain ⟨x,rfl⟩ := (e n).2 z
    exact ⟨_,liftCross_expand d v f g x⟩

abbrev part (d : ι → ℕ) (S : Finset ι) := d ∘ (Subtype.val : S → ι)

lemma Frame.kunneth_parts (h : Frame B d v)
    (hi : ∀ S n, Injective (expand f (part d S) (fun i => g _ (v i)) n))
    (hs : ∀ n z, ∃ S x, expand f (part d S) (fun i => g _ (v i)) n x = z) :
    GMod.Kunneth (cross f g) := by
  intro n
  change Bijective (liftCross f g n)
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro w
    obtain ⟨S,h⟩ := h.tensorSupport w
    exact liftCross_inj (part d S) (fun i => v i) f g (hi S n) w
      (h Subtype.val (fun i h => ⟨⟨i,h⟩,rfl⟩))
  · intro z
    obtain ⟨S,x,rfl⟩ := hs n z
    exact ⟨_,liftCross_expand (part d S) _ f g x⟩

lemma Frame.finite [Nontrivial K] (h : Frame B d v)
    (hf : ∀ n, Module.Finite K (B n)) (m) (hb : ∀ n, m < n → Subsingleton (B n)) :
    Finite ι := by
  have this (n) : Finite (Fiber d n) := Module.Finite.finite_basis (h n).choose
  apply Finite.of_surjective
    (fun x : (Σ n : Fin (m+1), Fiber d n.val) => (x.2.val : ι))
  intro i
  have e : d i < m+1 := by
    by_contra! g
    exact ((h (d i)).choose.ne_zero ⟨i,rfl⟩) ((hb _ g).allEq _ _)
  exact ⟨⟨⟨d i,e⟩,⟨i,rfl⟩⟩,rfl⟩

lemma exists_frame (B : GAlg K) [∀ n, Module.Free K (B n)] :
    ∃ (ι : Type 1) (d : ι → ℕ), ∃ v, Frame B d v := by
  let I n := Module.Free.ChooseBasisIndex K (B n)
  let b n : Basis (I n) K (B n) := Module.Free.chooseBasis _ _
  let d : Sigma I → ℕ := Sigma.fst
  refine ⟨_,d, fun i => b _ i.2,fun n => ?_⟩
  let r : I n → Fiber d n := fun i => ⟨⟨n,i⟩,rfl⟩
  have h : Bijective r := by
    constructor
    · intro i j h
      cases h; rfl
    · rintro ⟨⟨_,i⟩,rfl⟩
      exact ⟨i,rfl⟩
  let e := Equiv.ofBijective r h
  refine ⟨(b n).reindex e, ?_⟩
  rintro i
  obtain ⟨i,rfl⟩ := e.surjective i
  simp; rfl

end GAlg

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
