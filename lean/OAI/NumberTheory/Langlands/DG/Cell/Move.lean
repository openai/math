module

public import OAI.NumberTheory.Langlands.DG.Cell.State
public import OAI.NumberTheory.Langlands.DG.Cell.Select

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Cell

open Shape

variable {K : Shape}


variable {C : DGCat} {D : DGCat} {x y : K.Obj → C.Obj} {w z : K.Obj → D.Obj}

def both (r : K.Co C x y) (s : K.Co D w z) : Zone K := fun i j => Van r i j ⊓ Van s i j

theorem both₁ (r : K.Co C x y) (s : K.Co D w z) : Null (both r s) r := fun _ _ _ h => h.1

theorem both₂ (r : K.Co C x y) (s : K.Co D w z) : Null (both r s) s := fun _ _ _ h => h.2

abbrev Coeff (x y : K.Obj → C.Obj) (w z : K.Obj → D.Obj) :=
  ∀ i j, Module.End ℚ (C.hom (x i) (y j) × D.hom (w i) (z j))

variable {U : Band x y} {V : Band w z} {m n : ℤ} {P : Coeff x y w z}

def Feasible (U : Band x y) (V : Band w z) (m n : ℤ)
    (P : Coeff x y w z) (r : K.Co C x y) (s : K.Co D w z) : Prop :=
  ∀ ⦃i j t⦄ ⦃a : K.edge i j⦄, Ready (both r s) t a →
    ∃ u v, Deg (m+t) u ∧ Deg (n+t) v ∧ u ∈ U i j ∧ v ∈ V i j ∧
      P i j (u,v) = (val r a, val s a)

theorem move {r s} (h : Feasible U V m n P r s) (hr : Deg (m+1) r) (hs : Deg (n+1) s) :

    ∃ u v, Deg m u ∧ Deg n v ∧ InBand U u ∧ InBand V v ∧
      Null (both r s) u ∧ Null (both r s) v ∧
      ∀ ⦃i j t⦄ ⦃a : K.edge i j⦄, Ready (both r s) t a →
        P i j (val u a,val v a) = (val r a,val s a) := by
  choose H e using fun i j => selector m n (U i j) (V i j) (P i j)
  let L i j := H i j ∘ₗ (val r).prod (val s)
  let u := mkCo (fun {i j} => (LinearMap.fst _ _ _) ∘ₗ L i j)
    (f := x) (g := y) m (fun i j {_ _} ha => (e i j (hr.val ha) (hs.val ha)).1.1)
  let v := mkCo (fun {i j} => (LinearMap.snd _ _ _) ∘ₗ L i j)
    (f := w) (g := z) n (fun i j {_ _} ha => (e i j (hr.val ha) (hs.val ha)).2.1.1)
  have eq {i j} (a : K.edge i j) :
      (val u a,val v a) = H i j (val r a, val s a) := rfl
  have low {i j} {a : K.edge i j} (ha : a ∈ both r s i j) : (val u a,val v a) = 0 := by
    rw [eq,both₁ r s ha,both₂ r s ha]
    exact map_zero _
  refine ⟨u,v,deg_co.mpr ?_,deg_co.mpr ?_, InBand.of_pure ?_, InBand.of_pure ?_,
    fun _ _ _ ha => congrArg Prod.fst (low ha), fun _ _ _ ha => congrArg Prod.snd (low ha), ?_⟩

  · intro i j _ _ ha; exact (e i j (hr.val ha) (hs.val ha)).1.1
  · intro i j _ _ ha; exact (e i j (hr.val ha) (hs.val ha)).2.1.1
  · intro i j _ _ ha; exact (e i j (hr.val ha) (hs.val ha)).1.2
  · intro i j _ _ ha; exact (e i j (hr.val ha) (hs.val ha)).2.1.2
  · intro i j _ _ ha
    rw [eq]
    exact (e i j (hr.val ha.deg) (hs.val ha.deg)).2.2 (h ha)

end Cell
end OAI.NumberTheory.Langlands.DG
