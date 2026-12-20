module

public import OAI.NumberTheory.BSD.Cat.Mat.Reindex
public import OAI.NumberTheory.BSD.Cat.CutPi

/-! # Biproduct reindexing on cuts -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj
open Function
variable {C : Stage} {ι κ : Type} {X Y : C.Obj}

lemma Iso.map_eq_of_mem (e : X ≅ₒ Y) {U : X.Cut} {V : Y.Cut}
    (h : ∀ x, x ∈ U ↔ e x ∈ V) :
    e.hom.map U = V := by
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [Hom.mem_map, ← h x]
  constructor
  · rintro ⟨z,hz,he⟩
    exact e.injective he ▸ hz
  · exact fun hx => ⟨x,hx,rfl⟩

section
variable (A : Bool → C.Obj)

/-- Bool biproduct. -/
def piBool : C.pi A ≅ₒ A false ×ₒ A true :=
  ⟨(eval A false).prod (eval A true), by
    constructor
    · intro x y h
      funext i
      cases i
      · exact congrArg Prod.fst h
      · exact congrArg Prod.snd h
    · intro y
      exact ⟨(fun | false => y.1 | true => y.2),rfl⟩⟩

@[simp] lemma piBool_apply (x) : piBool A x = (x false,x true) := rfl

lemma piBool_map_pi {A : Bool → C.Obj} (U : ∀ i, (A i).Cut) :
    (piBool A).hom.map (Cut.pi U) = (U false).prod (U true) :=
  (piBool A).map_eq_of_mem (fun x => by simp)
end

lemma piOne_map_pi [Unique ι] {A : ι → C.Obj} (U : ∀ i, (A i).Cut) :
    (piOne A).hom.map (Cut.pi U) = U default :=
  Cut.eval_map_pi ..

variable [Finite ι] [Finite κ] {A : ι → C.Obj} {B : κ → C.Obj}

lemma Iso.pi_map_pi {B : ι → C.Obj} (e : ∀ i, A i ≅ₒ B i) (U : ∀ i, (A i).Cut) :
    (Iso.pi e).hom.map (Cut.pi U) = Cut.pi (fun i => (e i).hom.map (U i)) :=
  Cut.piMap_map_pi (fun i => (e i).hom) U

lemma piPull_map_pi_le (p : ι → κ) (U : ∀ j, (B j).Cut) :
    (piPull p B).map (Cut.pi U) ≤ Cut.pi (fun i => U (p i)) :=
  Hom.map_le.mpr fun _ hx i => hx (p i)

lemma piPull_map_pi {p : ι → κ} (hp : Injective p) (U : ∀ j, (B j).Cut) :
    (piPull p B).map (Cut.pi U) = Cut.pi (fun i => U (p i)) := by
  classical
  cases nonempty_fintype ι
  apply le_antisymm (piPull_map_pi_le p U)
  intro x hx
  rw [Hom.mem_map]
  refine ⟨∑ i, single B (p i) (x i), sum_mem (fun i _ => ?_), ?_⟩
  · exact Cut.single_mem_pi.mpr (hx i)
  · funext i
    change eval B (p i) (∑ _, _) = _
    rw [map_sum, Fintype.sum_eq_single i]
    · simp
    · intro j h; simp [hp.ne h.symm]

lemma piPull_comap_pi {p : ι → κ} (hp : Surjective p) (U : ∀ j, (B j).Cut) :
    (piPull p B).comap (Cut.pi (fun i => U (p i))) = Cut.pi U := by
  ext x
  exact (hp.forall (p := fun j => x j ∈ U j)).symm

lemma piEquiv_map_pi (e : ι ≃ κ) (U : ∀ j, (B j).Cut) :
    (piEquiv e B).hom.map (Cut.pi (fun i => U (e i))) = Cut.pi U := by
  apply Iso.map_eq_of_mem
  intro x
  rw [Cut.mem_pi, Cut.mem_pi, ← e.forall_congr_right]
  simp

lemma piEquiv_comap_pi (e : ι ≃ κ) (U : ∀ j, (B j).Cut) :
    (piEquiv e B).hom.comap (Cut.pi U) = Cut.pi (fun i => U (e i)) := by
  ext x
  rw [Hom.mem_comap, Cut.mem_pi, Cut.mem_pi, ← e.forall_congr_right]
  simp [Iso.hom_apply]

lemma Hom.piEquiv_map_pi (e : ι ≃ κ) (f : ∀ i, A i ⟶ₒ B (e i))
    (U : ∀ i, (A i).Cut) (V : ∀ j, (B j).Cut)
    (h : ∀ i, (f i).map (U i) = V (e i)) :
    (piEquiv e f).map (Cut.pi U) = Cut.pi V := by
  rw [Hom.piEquiv, Hom.comp_map, Cut.piMap_map_pi]
  simp_rw [h]
  exact Obj.piEquiv_map_pi e V

lemma Hom.piEquiv_comap_pi (e : ι ≃ κ) (f : ∀ i, A i ⟶ₒ B (e i))
    (V : ∀ j, (B j).Cut) :
    (piEquiv e f).comap (Cut.pi V) = Cut.pi (fun i => (f i).comap (V (e i))) := by
  rw [Hom.piEquiv, Hom.comp_comap, Obj.piEquiv_comap_pi, Cut.piMap_comap_pi]

lemma Iso.piEquiv_map_pi (e : ι ≃ κ) (f : ∀ i, A i ≅ₒ B (e i))
    (U : ∀ i, (A i).Cut) (V : ∀ j, (B j).Cut)
    (h : ∀ i, (f i).hom.map (U i) = V (e i)) :
    (piEquiv e f).hom.map (Cut.pi U) = Cut.pi V :=
  Hom.piEquiv_map_pi e (fun i => (f i).hom) U V h

lemma copiesEquiv_map_pi (e : ι ≃ κ) (U : ι → X.Cut) :
    (copiesEquiv e X).hom.map (Cut.pi U) = Cut.pi (fun j => U (e.symm j)) :=
  piPull_map_pi e.symm.injective U

lemma piProd_map_pi {A : ι × κ → C.Obj} (U : ∀ i, (A i).Cut) :
    (piProd A).hom.map (Cut.pi U) = Cut.pi (fun i => Cut.pi (fun j => U (i,j))) :=
  (piProd A).map_eq_of_mem (fun x => by simp)

lemma piSigma_map_pi {K : ι → Type} [∀ i, Finite (K i)]
    {A : Sigma K → C.Obj} (U : ∀ i, (A i).Cut) :
    (piSigma A).hom.map (Cut.pi U) = Cut.pi (fun i => Cut.pi (fun j => U ⟨i,j⟩)) :=
  (piSigma A).map_eq_of_mem (fun x => by simp [Sigma.forall])

lemma piSum_map_pi {A : ι ⊕ κ → C.Obj} (U : ∀ i, (A i).Cut) :
    (piSum A).hom.map (Cut.pi U) =
      (Cut.pi (fun i => U (.inl i))).prod (Cut.pi (fun j => U (.inr j))) :=
  (piSum A).map_eq_of_mem (fun x => by simp)

lemma piFiber_map_pi (p : ι → κ) (U : ∀ i, (A i).Cut) :
    (piFiber p A).hom.map (Cut.pi U) =
      Cut.pi (fun j => Cut.pi (fun i : {i // p i = j} => U i)) :=
  (piFiber p A).map_eq_of_mem fun _ =>
    ⟨fun h _ i => h i, fun h i => h _ ⟨i,rfl⟩⟩

lemma piSet_map_pi (s : Set ι) (U : ∀ i, (A i).Cut) :
    (piSet s A).hom.map (Cut.pi U) =
      (Cut.pi (fun i : s => U i)).prod (Cut.pi (fun j : ↥(sᶜ) => U j)) :=
  (piSet s A).map_eq_of_mem fun _ =>
    ⟨fun h => ⟨fun i => h i, fun i => h i⟩, fun h i => by
      by_cases hi : i ∈ s
      · exact h.1 ⟨i,hi⟩
      · exact h.2 ⟨i,hi⟩⟩

lemma piSwap_map_pi {A : ι → κ → C.Obj} (U : ∀ i j, (A i j).Cut) :
    (piSwap A).hom.map (Cut.pi (fun i => Cut.pi (U i))) =
      Cut.pi (fun j => Cut.pi (fun i => U i j)) :=
  (piSwap A).map_eq_of_mem fun _ => ⟨fun h j i => h i j, fun h i j => h j i⟩

lemma piProdPi_map_pi {B : ι → C.Obj} (U : ∀ i, (A i).Cut) (V : ∀ i, (B i).Cut) :
    (piProdPi A B).hom.map (Cut.pi (fun i => (U i).prod (V i))) =
      (Cut.pi U).prod (Cut.pi V) :=
  (piProdPi A B).map_eq_of_mem (fun x => by simp [forall_and])

end OAI.NumberTheory.ShaFiniteness.Stage.Obj
