module

public import OAI.NumberTheory.Langlands.AG.CArt.Projection
public import OAI.NumberTheory.Langlands.IsBC.MapTensor

/-!
# A two-step layer between two cuts
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace CArt

open Function Space Mesh BComplex

variable {k : Type} [CommRing k] {X : Space k} {G : GD X}
variable {s t : EStamp G} {u : Set X.Pt}
variable {A B C : CommAlgCat.{0} k} {φ : A ⟶ B} {ψ : B ⟶ C}
variable {x : X A} {y : X B} {z : X C}

lemma descent {L M N : MD G.mesh} (f : L ⟶ M) (g : L ⟶ N)
    (sur : ∀ ⦃A⦄ (x : X A), Surjective (f.app x))
    (ker : ∀ ⦃A⦄ (x : X A) v, f.app x v = 0 → g.app x v = 0) :
    ∃ j : M ⟶ N, ∀ ⦃A⦄ (x : X A) v, j.app x (f.app x v) = g.app x v := by
  have ex ⦃A⦄ (x : G.mesh.pt A) : ∃ l : M.obj x →ₗ[A] N.obj x, ∀ v, l (f.app x v) = g.app x v := by
    choose v hv using sur x
    have e (w : L.obj x) (m) (hw : f.app x w = m) : g.app x (v m) = g.app x w :=
      sub_eq_zero.mp ((map_sub _ _ _).symm.trans
        (ker x _ (by rw [map_sub, hv, hw, sub_self])))
    refine ⟨⟨⟨fun m => g.app x (v m), ?_⟩, ?_⟩, fun _ => e _ _ rfl⟩
    · exact fun _ _ => (e _ _ (by rw [map_add, hv, hv])).trans (map_add ..)
    · exact fun _ _ => (e _ _ (by rw [map_smul, hv]; rfl)).trans (map_smul ..)
  choose l h using ex
  refine ⟨⟨fun x => l x, ?_⟩, fun _ x => h x⟩
  intro A B φ x y a v
  obtain ⟨v, rfl⟩ := sur x v
  rw [h, f.nat, h, g.nat]

variable (s t)
open TensorProduct

def layer : MD G.mesh where
  obj x := tensorMod ((line s).obj x) ((salt t).obj x)
  map a := TensorProduct.map ((line s).map a) ((salt t).map a)
  comp a b v := by
    induction v using TensorProduct.inductionOn with
    | add _ _ i j => rw [map_add, map_add, map_add, i, j]
    | tmul => rw [map_tmul, map_tmul, map_tmul, MD.comp, MD.comp]

lemma layer_cart : (layer s t).Cart :=
  fun _ _ _ _ _ a => (s.L.bun.cart a).tensor (salt_cart t a)

def cutLineAt (x : X A) :=
  let f : A →ₗ[A] (salt t).obj x := (reduce t).app x
  (f.lTensor ((line s).obj x)).comp (TensorProduct.rid A _).symm.toLinearMap

def cutLine : line s ⟶ layer s t where
  app := cutLineAt s t
  nat {A B φ x y} a v := by
    change TensorProduct.map _ _ (v ⊗ₜ[A] ((reduce t).app x (1 : A))) =
      _ ⊗ₜ[B] ((reduce t).app y (1 : B))
    erw [map_tmul, (reduce t).nat, show (one G).map a (1 : A) = (1 : B) from map_one (ring φ)]
    rfl

lemma cutLine_sur (x : X A) : Surjective ((cutLine s t).app x) :=
  (LinearMap.lTensor_surjective _ (reduce_sur t x)).comp (TensorProduct.rid A _).symm.surjective

lemma cutLine_bij (zero : I t x = ⊥) : Bijective ((cutLine s t).app x) := by
  refine ⟨?_, cutLine_sur s t x⟩
  let := (s.L.bun.fp x).projective
  exact (Module.Flat.lTensor_preserves_injective_linearMap _ (reduce_bij zero).injective).comp
    (TensorProduct.rid A _).symm.injective

def leftFactor (x : X A) : (line (s.mul t)).obj x →ₗ[A] (line s).obj x :=
  (TensorProduct.rid A _).toLinearMap.comp ((mark t x).lTensor _)

lemma cutLine_exact (x : X A) : Exact (leftFactor s t x) ((cutLine s t).app x) := by
  let e := TensorProduct.rid A ((line s).obj x)
  let f : A →ₗ[A] (salt t).obj x := (reduce t).app x
  have ex : Exact (mark t x) f := reduce_exact t x
  intro v
  change f.lTensor _ (e.symm v) = 0 ↔ ∃ w, e ((mark t x).lTensor _ w) = v
  rw [lTensor_exact _ ex (reduce_sur t x)]
  simp only [LinearEquiv.eq_symm_apply, Set.mem_range]

lemma leftFactor_inc (x : X A) (w) :
    (inc s).app x (leftFactor s t x w) = (inc (s.mul t)).app x w := by
  let g := mark s x
  let f := show ((line s).obj x ⊗[A] (line t).obj x) →ₗ[A] A from
    g.comp (leftFactor s t x)
  let j := show ((line s).obj x ⊗[A] (line t).obj x) →ₗ[A] A from mark (s.mul t) x
  have e : f = j := TensorProduct.ext' (fun v w =>
    (g.map_smul (mark t x w) v).trans ((mul_comm _ _).trans (mark_mul s t v w).symm))
  exact DFunLike.congr_fun e w

lemma exists_layerIn : ∃ f : layer s t ⟶ salt (s.mul t), ∀ ⦃A⦄ (x : X A) v,
    f.app x ((cutLine s t).app x v) = (reduce (s.mul t)).app x ((inc s).app x v) := by
  apply descent (cutLine s t) (inc s ≫ reduce (s.mul t)) (fun _ x => cutLine_sur s t x)
  intro A x v h
  obtain ⟨w, rfl⟩ := (cutLine_exact s t x v).mp h
  exact (reduce_exact ..).mpr ⟨w, (leftFactor_inc ..).symm⟩

lemma exists_layerOut : ∃ g : salt (s.mul t) ⟶ salt s, ∀ ⦃A⦄ (x : X A) v,
    g.app x ((reduce (s.mul t)).app x v) = (reduce s).app x v := by
  apply descent (reduce (s.mul t)) (reduce s) (fun _ x => reduce_sur _ x)
  intro A x v h
  obtain ⟨w, rfl⟩ := (reduce_exact ..).mp h
  exact (reduce_exact ..).mpr ⟨_, leftFactor_inc ..⟩

def layerIn := (exists_layerIn s t).choose
def layerOut := (exists_layerOut s t).choose

lemma enter_layer (x : X A) (v) :
    (layerIn s t).app x ((cutLine s t).app x v) =
      (reduce (s.mul t)).app x ((inc s).app x v) :=
  (exists_layerIn s t).choose_spec x v

lemma leave_layer (x : X A) (v) :
    (layerOut s t).app x ((reduce (s.mul t)).app x v) = (reduce s).app x v :=
  (exists_layerOut s t).choose_spec x v

lemma layer_zero (x : X A) (w) :
    (layerOut s t).app x ((layerIn s t).app x w) = 0 := by
  obtain ⟨v, rfl⟩ := cutLine_sur s t x w
  rw [enter_layer, leave_layer]
  exact (reduce_exact ..).mpr ⟨_, rfl⟩

lemma layer_short (x : X A) (h : Injective ((inc s).app x)) :
    ShortSeq ((layerIn s t).app x) ((layerOut s t).app x) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_, ?_, ?_⟩
  · intro w e
    obtain ⟨v, rfl⟩ := cutLine_sur s t x w
    rw [enter_layer] at e
    obtain ⟨w, b⟩ := (reduce_exact ..).mp e
    exact (cutLine_exact ..).mpr ⟨w, h ((leftFactor_inc ..).trans b)⟩
  · intro v
    refine ⟨fun e => ?_, by rintro ⟨w, rfl⟩; exact layer_zero ..⟩
    obtain ⟨v, rfl⟩ := reduce_sur _ x v
    rw [leave_layer] at e
    obtain ⟨w, rfl⟩ := (reduce_exact ..).mp e
    exact ⟨_, enter_layer ..⟩
  · intro v
    obtain ⟨w, rfl⟩ := reduce_sur _ x v
    exact ⟨_, leave_layer ..⟩

abbrev pocket := MD.pair (layerIn s t)

lemma pocket_cart : (pocket s t).Cart :=
  pair_cart _ (layer_cart s t) (salt_cart (s.mul t))

def spill : pocket s t ⟶ brine s :=
  foldPair _ (layerOut s t) (fun _ x => layer_zero s t x)

lemma spill_qi (h : s.SharpAt x) : ((spill s t).app x).QI := by
  unfold spill
  exact fold_qi (layer_short s t x h)

def pack : pair s ⟶ pocket s t where
  app x := coneMap (a := ((cutLine s t).single 0).app x)
    (b := ((reduce (s.mul t)).single 0).app x)
    (map_ext (fun v => (enter_layer s t x v).symm))
  nat a := rel_ext fun _ => Prod.ext ((reduce _).nat a _) ((cutLine s t).nat a _)

lemma pack_qi (h : s.SharpAt x) : ((pack s t).app x).QI := by
  apply (spill_qi s t h).cancel_left
  exact (collapse_qi s h).congr (rel_ext fun _ => (leave_layer ..).symm)

lemma smaller {s t : EStamp G} (e : t.ideal ≤ s.ideal) (h : I s x = ⊥) : I t x = ⊥ :=
  le_bot_iff.mp ((e x).trans (le_of_eq h))

lemma pack_eqv (h : I t x = ⊥) : ((pack s t).app x).IsEqv :=
  isEqv_of_bijective ((reduce_bij (smaller (s.mul_le_right t) h)).prodMap
    (cutLine_bij s t h))

end CArt
end OAI.NumberTheory.Langlands.AG
