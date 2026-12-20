module

public import OAI.NumberTheory.BSD.Cat.Seed

/-!
# Biproduct calculations with additive seeds

* Iso constructors `prodAssoc`, `prodComm`, `shear`.
* The product of cuts `Model.prodCut`.
* See also `OAI.NumberTheory.BSD.Cat.SeedDist` for distributivity (tensor seeds)
and the model image of the structural isos.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.AddSeed

variable (S : AddSeed) {x y z : S.Obj}

/-! ## Constructors of isomorphisms -/

/-- Change of brackets for biproducts. -/
def prodAssoc (x y z : S.Obj) : S.prod (S.prod x y) z ≅ₚ S.prod x (S.prod y z) where
  hom := S.pair (S.fst x y ∘ₚ S.fst _ _) (S.pair (S.snd x y ∘ₚ S.fst _ _) (S.snd _ _))
  inv := S.pair (S.pair (S.fst _ _) (S.fst y z ∘ₚ S.snd _ _)) (S.snd y z ∘ₚ S.snd _ _)
  hom_inv := by
    refine S.prod_ext ?_ (S.prod_ext ?_ ?_) <;> simp [S.assoc, S.pair_comp]
  inv_hom := by
    refine S.prod_ext (S.prod_ext ?_ ?_) ?_ <;> simp [S.assoc, S.pair_comp]

theorem prodAssoc_hom (x y z : S.Obj) : (S.prodAssoc x y z).hom =
    S.pair (S.fst x y ∘ₚ S.fst _ _) (S.pair (S.snd x y ∘ₚ S.fst _ _) (S.snd _ _)) := rfl

theorem prodAssoc_inv (x y z : S.Obj) : (S.prodAssoc x y z).inv =
    S.pair (S.pair (S.fst _ _) (S.fst y z ∘ₚ S.snd _ _)) (S.snd y z ∘ₚ S.snd _ _) := rfl

/-- Swap. -/
def prodComm (x y : S.Obj) : S.prod x y ≅ₚ S.prod y x where
  hom := S.pair (S.snd x y) (S.fst x y)
  inv := S.pair (S.snd y x) (S.fst y x)
  hom_inv := by apply S.prod_ext <;> simp [S.pair_comp]
  inv_hom := by apply S.prod_ext <;> simp [S.pair_comp]

theorem prodComm_hom (x y : S.Obj) :
    (S.prodComm x y).hom = S.pair (S.snd x y) (S.fst x y) := rfl

theorem prodComm_inv (x y : S.Obj) :
    (S.prodComm x y).inv = S.pair (S.snd y x) (S.fst y x) := rfl

/-- Shear (x,y) ↦ (x, f x + y). -/
def shear (f : x ⟶ₚ y) : S.prod x y ≅ₚ S.prod x y where
  hom := S.pair (S.fst x y) (f ∘ₚ S.fst x y + S.snd x y)
  inv := S.pair (S.fst x y) (-(f ∘ₚ S.fst x y) + S.snd x y)
  hom_inv := by apply S.prod_ext <;> simp [S.pair_comp, S.add_comp, S.assoc]
  inv_hom := by apply S.prod_ext <;> simp [S.pair_comp, S.add_comp, S.assoc]

theorem shear_hom (f : x ⟶ₚ y) :
    (S.shear f).hom = S.pair (S.fst x y) (f ∘ₚ S.fst x y + S.snd x y) := rfl

theorem shear_inv (f : x ⟶ₚ y) :
    (S.shear f).inv = S.pair (S.fst x y) (-(f ∘ₚ S.fst x y) + S.snd x y) := rfl

/-- Factor a seed arrow via a shear. -/
theorem snd_shear_inl (f : x ⟶ₚ y) : S.snd x y ∘ₚ (S.shear f).hom ∘ₚ S.inl x y = f := by
  simp [shear_hom, S.pair_comp, S.add_comp, S.assoc]

/-! ## Cuts -/

namespace Model
open HeckeWeil.AR Stage

variable {S} {C : Stage} (m : S.Model C)

theorem map_duo (g : y ⟶ₚ z) (f : x ⟶ₚ y) (p : m.obj x) :
    m.map g (m.map f p) = m.map (g ∘ₚ f) p := by rw [m.map_comp]; rfl

theorem prodIso_map_pair (f : x ⟶ₚ y) (g : x ⟶ₚ z) (p : m.obj x) :
    m.prodIso y z (m.map (S.pair f g) p) = (m.map f p, m.map g p) := by
  rw [prodIso_apply, m.map_duo, m.map_duo, S.fst_pair, S.snd_pair]

variable (U : (m.obj x).Cut) (V : (m.obj y).Cut)

/-- The binary product of cuts. -/
def prodCut : (m.obj (S.prod x y)).Cut :=
  (m.prodIso x y).symm.hom.map (U.prod V)

theorem mem_prodCut {p : m.obj (S.prod x y)} :
    p ∈ m.prodCut U V ↔ m.map (S.fst x y) p ∈ U ∧ m.map (S.snd x y) p ∈ V := by
  rw [prodCut, Obj.Hom.mem_map]
  change _ ↔ m.prodIso x y p ∈ U.prod V
  constructor
  · rintro ⟨q, hq, rfl⟩
    rwa [Obj.Iso.hom_apply, Obj.Iso.apply_symm_apply]
  · exact fun h => ⟨_, h, Obj.Iso.symm_apply_apply _ _⟩

theorem prodCut_eq_inf : m.prodCut U V =
    (m.map (S.fst x y)).comap U ⊓ (m.map (S.snd x y)).comap V := by
  ext
  exact m.mem_prodCut _ _

theorem inl_comap_prodCut : (m.map (S.inl x y)).comap (m.prodCut U V) = U := by
  ext
  rw [Obj.Hom.mem_comap, m.mem_prodCut, m.map_duo, m.map_duo]
  simp

theorem inr_comap_prodCut : (m.map (S.inr x y)).comap (m.prodCut U V) = V := by
  ext
  rw [Obj.Hom.mem_comap, m.mem_prodCut, m.map_duo, m.map_duo]
  simp

theorem fst_map_prodCut : (m.map (S.fst x y)).map (m.prodCut U V) = U := by
  apply le_antisymm
  · rw [m.prodCut_eq_inf, Obj.Hom.gc]
    exact inf_le_left
  · intro p hp
    refine Obj.Hom.mem_map.mpr ⟨m.map (S.inl x y) p, ?_, ?_⟩
    · rwa [← Obj.Hom.mem_comap, m.inl_comap_prodCut]
    · rw [m.map_duo]; simp

theorem snd_map_prodCut : (m.map (S.snd x y)).map (m.prodCut U V) = V := by
  apply le_antisymm
  · rw [m.prodCut_eq_inf, Obj.Hom.gc]
    exact inf_le_right
  · intro p hp
    refine Obj.Hom.mem_map.mpr ⟨m.map (S.inr x y) p, ?_, ?_⟩
    · rwa [← Obj.Hom.mem_comap, m.inr_comap_prodCut]
    · rw [m.map_duo]; simp

theorem prodCut_eq_sup : m.prodCut U V =
    (m.map (S.inl x y)).map U ⊔ (m.map (S.inr x y)).map V := by
  apply le_antisymm
  · rw [prodCut, Obj.Hom.map_le]
    intro p hp
    rw [Obj.Iso.hom_apply, prodIso_symm_apply]
    exact Obj.Cut.mem_sup.mpr
      ⟨_, (m.map _).map_mem hp.1, _, (m.map _).map_mem hp.2, rfl⟩
  · rw [sup_le_iff, Obj.Hom.gc, Obj.Hom.gc, m.inl_comap_prodCut, m.inr_comap_prodCut]
    exact ⟨le_rfl, le_rfl⟩

theorem len_prodCut : len (m.prodCut U V) = len U + len V :=
  (Obj.Hom.len_map_of_injective (m.prodIso x y).symm.bijective.1 _).trans (U.len_prod V)

theorem prodCut_bot_right : m.prodCut U ⊥ = (m.map (S.inl x y)).map U := by
  rw [m.prodCut_eq_sup, Obj.Hom.map_bot, sup_bot_eq]

theorem prodCut_top_left : m.prodCut ⊤ V = (m.map (S.snd x y)).comap V := by
  rw [m.prodCut_eq_inf, Obj.Hom.comap_top, top_inf_eq]

variable (W : (m.obj (S.prod x y)).Cut)

/-- Split along the left axis, meet calculation. -/
theorem prodCut_inf_left :
    m.prodCut ⊤ ⊥ ⊓ W = m.prodCut ((m.map (S.inl x y)).comap W) ⊥ := by
  rw [m.prodCut_bot_right, m.prodCut_bot_right, ← Obj.Hom.map_inf_comap, top_inf_eq]

/-- Split along the left axis, join calculation. -/
theorem prodCut_sup_left :
    m.prodCut ⊤ ⊥ ⊔ W = m.prodCut ⊤ ((m.map (S.snd x y)).map W) := by
  rw [m.prodCut_top_left, m.prodCut_top_left, ← Obj.Hom.comap_sup_map, bot_sup_eq]

end Model
end OAI.NumberTheory.ShaFiniteness.AddSeed
