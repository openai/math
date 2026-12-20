module

public import OAI.NumberTheory.BSD.Cat.Mat.Defs
public import Mathlib.Basic.Finite.Sum

/-!
# Reindexing biproducts in stages

`piPull p X` pullback morphism along any index map.

Isomorphisms (unqualified names in `OAI.NumberTheory.ShaFiniteness.Stage.Obj`):
* `piEquiv e X` reindexing, covariant;
  `Hom.piEquiv e f`, `Iso.piEquiv e f` combined with maps.
* `copiesEquiv e X` const family.
* `piOne`, `piProd`, `piSigma`, `piSum`, `piFiber`, `piSet`.
* `piSwap` pi-pi interchange; `piProdPi` pi-binary product interchange.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj
open Function

variable {C : Stage} {ι κ : Type}

section
variable [Finite ι] [Finite κ]
variable {A : ι → C.Obj} {B : κ → C.Obj}

def piPull (p : ι → κ) (B : κ → C.Obj) :
    C.pi B ⟶ₒ C.pi (fun i => B (p i)) :=
  Hom.pi fun i => eval B (p i)

@[simp] lemma piPull_apply (p : ι → κ) (x : C.pi B) (i) :
    piPull p B x i = x (p i) := rfl

lemma piPull_injective {p : ι → κ} (hp : Surjective p) :
    Injective (piPull p B) := by
  intro x y h
  funext j
  obtain ⟨i,rfl⟩ := hp j
  exact congrFun h i

lemma piPull_surjective {p : ι → κ} (hp : Injective p) :
    Surjective (piPull p B) := by
  classical
  cases nonempty_fintype ι
  intro x
  refine ⟨∑ i, single B (p i) (x i), ?_⟩
  funext i
  change eval B (p i) (∑ _, _) = _
  rw [map_sum, Fintype.sum_eq_single i]
  · simp
  · intro j hj; simp [hp.ne hj.symm]

def piPullIso (e : ι ≃ κ) (B : κ → C.Obj) :
    C.pi B ≅ₒ C.pi (fun i => B (e i)) :=
  ⟨piPull e B, piPull_injective e.surjective, piPull_surjective e.injective⟩

def piEquiv (e : ι ≃ κ) (B : κ → C.Obj) :
    C.pi (fun i => B (e i)) ≅ₒ C.pi B :=
  (piPullIso e B).symm

@[simp] lemma piEquiv_apply (e : ι ≃ κ) (x : C.pi (fun i => B (e i))) (i) :
    piEquiv e B x (e i) = x i :=
  congrFun ((piPullIso e B).apply_symm_apply x) i

@[simp] lemma piEquiv_symm_apply (e : ι ≃ κ) (y : C.pi B) (i) :
    (piEquiv e B).symm y i = y (e i) := by
  rw [← piEquiv_apply e ((piEquiv e B).symm y) i, Iso.apply_symm_apply]

def Hom.piEquiv (e : ι ≃ κ) (f : ∀ i, A i ⟶ₒ B (e i)) :
    C.pi A ⟶ₒ C.pi B :=
  (Obj.piEquiv e B).hom.comp (piMap f)

@[simp] lemma Hom.piEquiv_apply (e : ι ≃ κ) (f : ∀ i, A i ⟶ₒ B (e i))
    (x : C.pi A) (i) :
    piEquiv e f x (e i) = f i (x i) :=
  Obj.piEquiv_apply e _ i

def Iso.piEquiv (e : ι ≃ κ) (f : ∀ i, A i ≅ₒ B (e i)) :
    C.pi A ≅ₒ C.pi B :=
  (Iso.pi f).trans (Obj.piEquiv e B)

lemma Iso.piEquiv_hom (e : ι ≃ κ) (f : ∀ i, A i ≅ₒ B (e i)) :
    (piEquiv e f).hom = Hom.piEquiv e (fun i => (f i).hom) := rfl

@[simp] lemma Iso.piEquiv_apply (e : ι ≃ κ) (f : ∀ i, A i ≅ₒ B (e i))
    (x : C.pi A) (i) :
    piEquiv e f x (e i) = f i (x i) :=
  Obj.piEquiv_apply e _ i

@[simp] lemma Iso.piEquiv_symm_apply (e : ι ≃ κ) (f : ∀ i, A i ≅ₒ B (e i))
    (y : C.pi B) (i) :
    (piEquiv e f).symm y i = (f i).symm (y (e i)) := by
  apply (f i).injective
  rw [Iso.apply_symm_apply, ← piEquiv_apply e f, Iso.apply_symm_apply]

def copiesEquiv (e : ι ≃ κ) (X : C.Obj) : C.copies ι X ≅ₒ C.copies κ X :=
  piPullIso e.symm (fun _ => X)

@[simp] lemma copiesEquiv_apply (e : ι ≃ κ) {X : C.Obj} (x : C.copies ι X) (j) :
    copiesEquiv e X x j = x (e.symm j) := rfl

lemma copiesEquiv_eq (e : ι ≃ κ) (X : C.Obj) :
    copiesEquiv e X = piEquiv e (fun _ => X) := by
  ext x
  funext j
  obtain ⟨i,rfl⟩ := e.surjective j
  rw [copiesEquiv_apply, Equiv.symm_apply_apply, piEquiv_apply]

@[simp] lemma copiesEquiv_symm_apply (e : ι ≃ κ) {X : C.Obj} (y : C.copies κ X) (i) :
    (copiesEquiv e X).symm y i = y (e i) := by
  rw [copiesEquiv_eq, piEquiv_symm_apply]

end

section
variable [Unique ι] (A : ι → C.Obj)

def piOne : C.pi A ≅ₒ A default :=
  ⟨eval A default, by
    constructor
    · intro x y h
      funext i
      have hi : i = default := Subsingleton.elim ..
      subst i
      exact h
    · classical
      exact fun y => ⟨single A default y, by simp⟩⟩

@[simp] lemma piOne_apply (x) : piOne A x = x default := rfl

@[simp] lemma piOne_symm_apply (x) : (piOne A).symm x default = x :=
  (piOne A).apply_symm_apply _

end

variable [Finite ι] [Finite κ]

section
variable (A : ι × κ → C.Obj)

def piProd :
    C.pi A ≅ₒ C.pi (fun i => C.pi (fun j => A (i,j))) :=
  ⟨Hom.pi fun i => piPull (Prod.mk i) A,
    ⟨fun _ _ h => funext fun _ => congrFun (congrFun h _) _,
     fun y => ⟨fun ij => y ij.1 ij.2, rfl⟩⟩⟩

@[simp] lemma piProd_apply (x i j) : piProd A x i j = x (i,j) := rfl

@[simp] lemma piProd_symm_apply (y) (ij : ι × κ) :
    (piProd A).symm y ij = y ij.1 ij.2 :=
  congrFun (congrFun ((piProd A).apply_symm_apply y) ij.1) ij.2

end

section
variable {K : ι → Type} [∀ i, Finite (K i)] (A : Sigma K → C.Obj)

def piSigma :
    C.pi A ≅ₒ C.pi (fun i => C.pi (fun j => A ⟨i,j⟩)) :=
  ⟨Hom.pi fun i => piPull (Sigma.mk i) A,
    ⟨fun _ _ h => funext fun _ => congrFun (congrFun h _) _,
     fun y => ⟨fun ij => y ij.1 ij.2, rfl⟩⟩⟩

@[simp] lemma piSigma_apply (x i j) : piSigma A x i j = x ⟨i,j⟩ := rfl

@[simp] lemma piSigma_symm_apply (y) (ij : Sigma K) :
    (piSigma A).symm y ij = y ij.1 ij.2 :=
  congrFun (congrFun ((piSigma A).apply_symm_apply y) ij.1) ij.2

end

section
variable (A : ι ⊕ κ → C.Obj)

def piSum :
    C.pi A ≅ₒ C.pi (fun i => A (.inl i)) ×ₒ C.pi (fun j => A (.inr j)) :=
  ⟨(piPull Sum.inl A).prod (piPull Sum.inr A), by
    constructor
    · intro x y h
      funext i
      cases i with
      | inl i => exact congrFun (congrArg Prod.fst h) i
      | inr j => exact congrFun (congrArg Prod.snd h) j
    · intro y
      exact ⟨(fun | .inl i => y.1 i | .inr j => y.2 j), rfl⟩⟩

@[simp] lemma piSum_apply (x) :
    piSum A x = (fun i => x (.inl i), fun j => x (.inr j)) := rfl

@[simp] lemma piSum_symm_apply_inl (y i) : (piSum A).symm y (.inl i) = y.1 i :=
  congrFun (congrArg Prod.fst ((piSum A).apply_symm_apply y)) i

@[simp] lemma piSum_symm_apply_inr (y j) : (piSum A).symm y (.inr j) = y.2 j :=
  congrFun (congrArg Prod.snd ((piSum A).apply_symm_apply y)) j

end

section
variable (p : ι → κ) (A : ι → C.Obj)

def piFiber :
    C.pi A ≅ₒ C.pi (fun j => C.pi (fun i : {i // p i = j} => A i.val)) :=
  ⟨Hom.pi fun _ => piPull Subtype.val A, by
    constructor
    · intro x y h
      funext i
      exact congrFun (congrFun h (p i)) ⟨i,rfl⟩
    · intro y
      refine ⟨fun i => y (p i) ⟨i,rfl⟩, ?_⟩
      funext j i
      rcases i with ⟨i,rfl⟩
      rfl⟩

@[simp] lemma piFiber_apply (x j i) : piFiber p A x j i = x i.val := rfl

@[simp] lemma piFiber_symm_apply (y i) :
    (piFiber p A).symm y i = y (p i) ⟨i,rfl⟩ :=
  congrFun (congrFun ((piFiber p A).apply_symm_apply y) (p i)) ⟨i,rfl⟩

end

section
variable (s : Set ι) (A : ι → C.Obj)

def piSet :
    C.pi A ≅ₒ C.pi (fun i : s => A i) ×ₒ C.pi (fun i : ↥(sᶜ) => A i) :=
  ⟨(piPull Subtype.val A).prod (piPull Subtype.val A), by
    classical
    constructor
    · intro x y h
      funext i
      by_cases hi : i ∈ s
      · exact congrFun (congrArg Prod.fst h) ⟨i,hi⟩
      · exact congrFun (congrArg Prod.snd h) ⟨i,hi⟩
    · intro y
      refine ⟨fun i => if hi : i ∈ s then y.1 ⟨i,hi⟩ else y.2 ⟨i,hi⟩, ?_⟩
      apply Prod.ext
      · funext i
        simp [i.property]
      · funext i
        simp [show i.val ∉ s from i.property]⟩

@[simp] lemma piSet_apply (x) :
    piSet s A x = (fun i : s => x i.val, fun i : ↥(sᶜ) => x i.val) := rfl

lemma piSet_symm_apply_mem (y) {i} (hi : i ∈ s) :
    (piSet s A).symm y i = y.1 ⟨i,hi⟩ :=
  congrFun (congrArg Prod.fst ((piSet s A).apply_symm_apply y)) ⟨i,hi⟩

lemma piSet_symm_apply_notMem (y) {i} (hi : i ∉ s) :
    (piSet s A).symm y i = y.2 ⟨i,hi⟩ :=
  congrFun (congrArg Prod.snd ((piSet s A).apply_symm_apply y)) ⟨i,hi⟩

end

section
variable (A : ι → κ → C.Obj)

def piSwap :
    C.pi (fun i => C.pi (A i)) ≅ₒ C.pi (fun j => C.pi (fun i => A i j)) :=
  ⟨Hom.pi (fun j => Hom.piMap (fun i => eval (A i) j)),
    ⟨fun _ _ h => funext fun i => funext fun j => congrFun (congrFun h j) i,
     fun y => ⟨fun i j => y j i, rfl⟩⟩⟩

@[simp] lemma piSwap_apply (x j i) : piSwap A x j i = x i j := rfl

@[simp] lemma piSwap_symm_apply (y i j) : (piSwap A).symm y i j = y j i :=
  congrFun (congrFun ((piSwap A).apply_symm_apply y) j) i

end

section
variable (A B : ι → C.Obj)

def piProdPi :
    C.pi (fun i => A i ×ₒ B i) ≅ₒ C.pi A ×ₒ C.pi B :=
  ⟨(Hom.piMap fun _ => fst ..).prod (Hom.piMap fun _ => snd ..),
    ⟨fun _ _ h => funext fun i =>
        Prod.ext (congrFun (congrArg Prod.fst h) i) (congrFun (congrArg Prod.snd h) i),
     fun y => ⟨fun i => (y.1 i, y.2 i), rfl⟩⟩⟩

@[simp] lemma piProdPi_apply (x) :
    piProdPi A B x = (fun i => (x i).1, fun i => (x i).2) := rfl

@[simp] lemma piProdPi_symm_apply (y i) : (piProdPi A B).symm y i = (y.1 i, y.2 i) := by
  obtain ⟨x,rfl⟩ := (piProdPi A B).surjective y
  rw [Iso.symm_apply_apply]; rfl

end

end OAI.NumberTheory.ShaFiniteness.Stage.Obj
