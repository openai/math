module

public import OAI.NumberTheory.Langlands.AG.Net
import OAI.NumberTheory.Langlands.AG.QCFlat
import OAI.NumberTheory.Langlands.AG.PointEq
public import OAI.NumberTheory.Langlands.IsBCExact

/-! # Direct-sum decompositions at points -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.AG.Mesh.MD
open _root_.CategoryTheory Space

variable {k : Type} [CommRing k]
variable {X : Space k} {G : GD X} {A B : CommAlgCat.{0} k}

section
variable {ι : Type} [Fintype ι]
variable {L : ι → MD G.mesh} {M N : MD G.mesh}
variable (f : ∀ i, L i ⟶ M)

def rain (x : X A) : (∀ i, (L i).obj x) →ₗ[A] M.obj x where
  toFun v := ∑ i, (f i).app x (v i)
  map_add' v w := by simp [Finset.sum_add_distrib]
  map_smul' r v := by simp [Finset.smul_sum]

def Rains (x : X A) := Function.Bijective (rain f x)

variable {x : X A} {y : X B} {φ : A ⟶ B}

lemma rain_map (a : G.Step φ x y) :
    (M.map a).comp (rain f x) =
      (rain f y).comp (piMapSL fun i => (L i).map a) := by
  refine LinearMap.ext fun v => ?_
  change M.map a (∑ i, (f i).app _ (v i)) = ∑ i, _
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => (f i).nat _ _

variable {f}

lemma rains_iff {g : ∀ i, L i ⟶ N}
    (e : M.obj x →ₗ[A] N.obj x) (h : Function.Bijective e)
    (a : ∀ i v, e ((f i).app x v) = (g i).app x v) :
    Rains f x ↔ Rains g x := by
  unfold Rains
  rw [show (rain g x : _ → _) = e ∘ (rain f x) by
    funext v; simp [rain,a]]
  exact (h.of_comp_iff' _).symm

lemma Rains.map (r : Rains f x) (l : ∀ i, (L i).Cart)
    (a : G.Step φ x y) (b : IsBC (M.map a)) :
    Rains f y := by
  apply IsBC.bijective_iff.mp
  apply (IsBC.piMap (fun i => l i a)).of_comp
  rw [← rain_map]
  exact b.comp (IsBC.bijective_iff.mpr r)

lemma Rains.field (r : Rains f y) (l : ∀ i, (L i).Cart) (m : M.Cart)
    (a : IsField A) (h : Set.range (point x) ⊆ Set.range (point y)) :
    Rains f x := by
  apply IsBC.bijective_iff.mp
  apply IsBC.descend
  intro p
  obtain ⟨q,E⟩ := h (Set.mem_range_self p)
  obtain ⟨D,φ,ψ,t,w,_,z⟩ := (point_eq_iff ..).mp E.symm
  let u := G.step z
  refine ⟨D,inferInstance,ring φ,?_,⟨t,w⟩,_,_,_,_, m u,?_⟩
  · let := a.toField
    let := (ring φ).toAlgebra
    exact (inferInstance : Module.Flat A D)
  change IsBC ((M.map u).comp (rain f x))
  rw [rain_map]
  let v := G.step (φ := ψ) (x := y) rfl
  exact (IsBC.bijective_iff.mpr (r.map l v (m v))).comp (IsBC.piMap fun i => l i u)

lemma rains_field_of_open (c : G.CanNet) (l : ∀ i, (L i).Cart) (m : M.Cart)
    {U : Set X.Pt} (o : IsOpen U)
    (h : ∀ ⦃A⦄ (x : X A), Flat (ofPoint x) → Set.range (point x) ⊆ U → Rains f x)
    (a : IsField A) (p : PrimeSpectrum A) (s : point x p ∈ U) : Rains f x := by
  obtain ⟨B,y,b,v⟩ := c.atlas
  obtain ⟨t,e⟩ := v.pt (point x p)
  rw [ptMap_ofPoint] at e
  obtain ⟨r,n,d⟩ := ((pt_isOpen_iff_near _).mp o y _ (e.symm ▸ s)).exists_away
  have w := h _ (by
    rw [ofPoint_map]
    exact ((openImm_toAway r).locally _).comp b) (Set.range_subset_iff.mpr d)
  obtain ⟨q,u⟩ := exists_primeMap_toAway n
  apply w.field l m a
  rintro _ ⟨z,rfl⟩
  let := a.toField
  rw [Subsingleton.elim z p]
  exact ⟨q, by rw [point_map,u,e]⟩

end
end OAI.NumberTheory.Langlands.AG.Mesh.MD
