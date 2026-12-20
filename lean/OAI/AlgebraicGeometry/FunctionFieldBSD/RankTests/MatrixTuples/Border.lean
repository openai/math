module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.RankTests.MatrixTuples.Lift

/-!
# From approximation to stable border blocks

A bounded hierarchy of lines suffices (no general Zariski closure needed). Perturbations
pass through lines termwise; splitting adds one line by contracting off-diagonal entries.
The final normal form says that some positive number of copies has finite-depth border
membership: belongs, via these lines, to direct sums of template blocks up to global
perturbation.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Coding
open Function
open Module (finrank)

variable {k : Type} [Field k]


variable {Λ : Type} {t u v : Tuple k Λ} {C : Catalog k Λ}
  {δ e e' : ℝ} {n : ℕ}

abbrev Tuple.step (t : Tuple k Λ) (d : Λ → Module.End k t.V) (x : k) : Tuple k Λ :=
  { t with op := t.op + x • d }

/-- Depth-n line closure of global perturbations of direct sums of templates. -/
def Border (C : Catalog k Λ) (e : ℝ) : ℕ → Tuple k Λ → Prop
| 0, t => ∃ (I : Type) (_ : Fintype I) (f : I → C.Idx),
    (Tuple.pi (fun i => C.item (f i))).Near t e
| n+1, t => ∃ d, ∀ x : k, x ≠ 0 → Border C e n (t.step d x)

/-- After some replication. -/
def Stable (C : Catalog k Λ) (e : ℝ) (t : Tuple k Λ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (n : ℕ),
    Border C e n (t.copies I)

namespace Border

theorem near (h : Border C e n t) (hu : t.Near u δ) (le : e+δ ≤ e') :
    Border C e' n u := by
  induction n generalizing t u with
  | zero =>
    obtain ⟨I,g,f,b⟩ := h
    exact ⟨I,g,f,(b.trans hu).mono le⟩
  | succ n ih =>
    obtain ⟨d,h⟩ := h
    obtain ⟨f,S,p,b⟩ := hu
    refine ⟨fun a => f.conj (d a), fun x hx => ih (h x hx) ⟨f,S,?_,b⟩⟩
    intro a v hv
    simp [Tuple.step, p a v hv]

theorem iso (h : Border C e n t) (hu : t.Iso u) : Border C e n u :=
  h.near (.of_iso hu) (by simp)

theorem mono (h : Border C e n t) {m} (le : n ≤ m) : Border C e m t := by
  induction m, le using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact ⟨0, fun x _ => by simpa [Tuple.step]⟩

theorem pi {I : Type} [Finite I] {t : I → Tuple k Λ}
    (h : ∀ i, Border C e n (t i)) :
    Border C e n (Tuple.pi t) := by
  let := Fintype.ofFinite I
  induction n generalizing t with
  | zero =>
    simp only [Border] at h
    choose J g f b using h
    let cells := fun i j => C.item (f i j)
    have iso : (Tuple.pi (fun p : Σ i, J i => cells p.1 p.2)).Iso
        (Tuple.pi fun i => Tuple.pi (cells i)) :=
      ⟨LinearEquiv.piCurry k (fun i j => (cells i j).V), fun _ _ => rfl⟩
    exact ⟨Σ i, J i, inferInstance, fun p => f p.1 p.2,
      ((Tuple.Near.of_iso iso).trans (.pi b)).mono (by simp)⟩
  | succ n ih =>
    simp only [Border] at h
    choose d hd using h
    exact ⟨fun a => LinearMap.pi fun i => d i a ∘ₗ LinearMap.proj i,
      fun x hx => (ih (fun i => hd i x hx)).iso ⟨.refl .., fun _ _ => rfl⟩⟩

theorem split (h : Border C e n u) (ex : t.SES u v) : Border C e (n+1) (t.prod v) := by
  obtain ⟨f,g,p,q,i,s,l⟩ := ex
  have exactness : Exact f g := fun y =>
    show y ∈ LinearMap.ker g ↔ y ∈ LinearMap.range f from by rw [l]
  obtain ⟨r,hr⟩ := g.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr s)
  obtain ⟨b, rfl, rfl⟩ := exactness.splitSurjectiveEquiv i ⟨r,hr⟩
  let cross := fun a =>
    LinearMap.fst k t.V v.V ∘ₗ b.conj (u.op a) ∘ₗ LinearMap.inr k t.V v.V
  have equation a w : b (u.op a w) =
      (t.op a (b w).1 + cross a (b w).2, v.op a (b w).2) := by
    refine Prod.ext ?_ (q a w)
    obtain ⟨⟨y,z⟩, rfl⟩ := b.symm.surjective w
    rw [b.apply_symm_apply]
    change _ = t.op a y + cross a z
    have e : b (u.op a (b.symm (y,0))) = (t.op a y,0) :=
      (congrArg b (p a y).symm).trans (b.apply_symm_apply _)
    rw [show (y,z) = (y,0)+(0,z) by simp, map_add, map_add, map_add, e]
    rfl
  refine ⟨fun a => LinearMap.inl k t.V v.V ∘ₗ cross a ∘ₗ LinearMap.snd k t.V v.V,
    fun x hx => h.iso ⟨b.trans ((LinearEquiv.smulOfNeZero k t.V x hx).prodCongr (.refl ..)),
      fun a w => ?_⟩⟩
  change (x • (b (u.op a w)).1, (b (u.op a w)).2) =
    (t.op a (x • (b w).1), v.op a (b w).2) + x • (cross a (b w).2, 0)
  simp [equation, smul_add]

end Border

variable {I : Type} [Finite I]

theorem Tuple.flatten {J K : Type} [Finite J] [Finite K]
    (s : I × J ≃ K) :
    ((t.copies J).copies I).Iso (t.copies K) :=
  ⟨(LinearEquiv.curry k t.V I J).symm.trans
    (LinearEquiv.piCongrLeft' k (fun _ => t.V) s), fun _ _ => rfl⟩

theorem Stable.pi {t : I → Tuple k Λ} (h : ∀ i, Stable C e (t i)) :
    Stable C e (Tuple.pi t) := by
  classical
  let := Fintype.ofFinite I
  unfold Stable at h
  choose J g a n b using h
  let K := ∀ i, J i
  have common i : Border C e (Finset.univ.sup n) ((t i).copies K) :=
    let eq := ((Equiv.piSplitAt i J).trans (Equiv.prodComm _ _)).symm
    ((Border.pi (fun _ => b i)).iso (Tuple.flatten eq)).mono
      (Finset.le_sup (f := n) (Finset.mem_univ _))
  exact ⟨K, inferInstance, inferInstance, _, (Border.pi common).iso
    ⟨(Lift.swap (fun i => (t i).V)).symm, fun _ _ => rfl⟩⟩

theorem App.stable (h : App C e t) : Stable C e t := by
  induction h with
  | item i =>
    exact ⟨Unit, inferInstance, inferInstance, 0, Unit, inferInstance, fun _ => i, .of_iso (.refl _)⟩
  | pi _ ih => exact Stable.pi ih
  | @of_copies _ I _ _ _ _ ih =>
    obtain ⟨J,g,a,n,b⟩ := ih
    exact ⟨J × I, Fintype.ofFinite _, inferInstance, n, b.iso (Tuple.flatten (.refl _))⟩
  | near _ hu le ih =>
    obtain ⟨J,g,a,n,b⟩ := ih
    exact ⟨J,g,a,n,b.near (.pi (fun _ => hu)) le⟩
  | @split _ t _ v _ ex ih =>
    obtain ⟨J,g,a,n,b⟩ := ih
    exact ⟨J,g,a,n+1, (b.split (ex.copies J)).iso ⟨(Lift.dist t.V v.V).symm, fun _ _ => rfl⟩⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Coding
