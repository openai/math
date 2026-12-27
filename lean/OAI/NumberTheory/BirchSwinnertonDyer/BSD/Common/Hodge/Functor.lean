module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Air
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.LeftExact

/-!
# Functoriality and the potentially crystalline case
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

open CategoryTheory Function Module

variable {p : Nat.Primes} {V W X : CRep ℚ_[p] (Gp p)}

namespace Air

variable (p)

/-- Functoriality of potential crystalline periods. -/
def map (f : V ⟶ W) : Air p V →ₗ[Snow p] Air p W where
  toFun x :=
    ⟨Periods.map p f.hom x.val,
     x.property.1.mono fun g h => by
       rw [Periods.gal_map (base p) V W g f.hom (f.comm g), h],
     fun l => x.mem_cris (l.comp f.hom)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {p}

lemma val_map (f : V ⟶ W) (x : Air p V) :
    (map p f x).val = Periods.map p f.hom x.val := rfl

lemma map_injective {f : V ⟶ W} (hf : Injective f.hom) :
    Injective (map p f) :=
  fun _ _ h => ext (Periods.map_injective hf (congrArg val h))

lemma map_comp (f : V ⟶ W) (g : W ⟶ X) :
    map p (f ≫ g) = (map p g).comp (map p f) := rfl

lemma map_id : map p (𝟙 V) = LinearMap.id := rfl

variable (p) in
def mapIso (e : V ≅ W) : Air p V ≃ₗ[Snow p] Air p W where
  __ := map p e.hom
  invFun := map p e.inv
  left_inv x := by
    change map p e.inv (map p e.hom x) = _
    rw [← LinearMap.comp_apply, ← map_comp, e.hom_inv_id, map_id, LinearMap.id_apply]
  right_inv x := by
    change map p e.hom (map p e.inv x) = _
    rw [← LinearMap.comp_apply, ← map_comp, e.inv_hom_id, map_id, LinearMap.id_apply]

lemma map_ofCris (f : V ⟶ W) (K : Base p) (x) :
    map p f (ofCris V K x) = ofCris W K (Cris.map K (f.res K.iota) x) := rfl

lemma gal_map (g : Gp p) (f : V ⟶ W) (x : Air p V) :
    gal p W g (map p f x) = map p f (gal p V g x) :=
  ext (Periods.gal_map (base p) V W g f.hom (f.comm g) _)

lemma bijective_Cris_res {f : V ⟶ W} (h : Bijective (map p f)) (K : Base p) :
    Bijective (Cris.map K (f.res K.iota)) := by
  constructor
  · intro x y e
    apply ofCris_injective V K
    apply h.1
    rw [map_ofCris, map_ofCris, e]
  intro y
  obtain ⟨z,hz⟩ := h.2 (ofCris W K y)
  obtain ⟨x,rfl⟩ := (range_ofCris K z).mpr fun g =>
    h.1 (by rw [← gal_map, hz, ofCris_gal])
  exact ⟨x,ofCris_injective W K hz⟩

lemma bijective_Cris {f : V ⟶ W} (h : Bijective (map p f)) :
    Bijective (Cris.map (base p) f) :=
  bijective_Cris_res h (base p)

variable [Module.Finite ℚ_[p] V] [Module.Finite ℚ_[p] W]

lemma phi_map (f : V ⟶ W) (x : Air p V) :
    phi p W (map p f x) = map p f (phi p V x) := rfl

lemma zpow_phi_map (f : V ⟶ W) (n : ℤ) (x : Air p V) :
    (phi p W ^ n) (map p f x) = map p f ((phi p V ^ n) x) := by
  induction n using int_induction with
  | h => rw [zpow_zero, zpow_zero]; rfl
  | hs i =>
    rw [add_comm, zpow_add, zpow_add, zpow_one, zpow_one,
      LinearEquiv.mul_apply, LinearEquiv.mul_apply,
      ← phi_map, (phi p W).injective.eq_iff]

lemma weil_map (w : WeilP p) (f : V ⟶ W) (x : Air p V) :
    weil p W w (map p f x) = map p f (weil p V w x) := by
  rw [weil_apply, weil_apply, zpow_phi_map, gal_map]

end Air

lemma Air.dim_Cris_le (p : Nat.Primes) (V : CRep ℚ_[p] (Gp p))
    [Module.Finite ℚ_[p] V] (K : Base p) :
    finrank K.unr (Cris K (V.res K.iota)) ≤ finrank (Snow p) (Air p V) := by
  have := D.crisFinite (K := K) (V := V.res K.iota)
  rw [← Fintype.card_fin (finrank K.unr _)]
  exact ((linearIndependent_ofCris_iff K _).mpr
    (finBasis K.unr (Cris K (V.res K.iota))).linearIndependent)
    |>.fintype_card_le_finrank

lemma IsCris.isPCris (h : IsCris (base p) V) : IsPCris p V :=
  ⟨base p,h⟩

namespace IsPCris

lemma finite (h : IsPCris p V) : Module.Finite ℚ_[p] V :=
  let ⟨_,h⟩ := h
  h.finite

lemma iso (h : IsPCris p V) (e : V ≅ W) : IsPCris p W :=
  let ⟨K,h⟩ := h
  ⟨K,h.iso ((CRep.resFunctor K.iota).mapIso e)⟩

lemma isPotST (h : IsPCris p V) : IsPotST (base p) V :=
  let ⟨K,h⟩ := h
  isPotST_base.mpr ⟨K,h.isST⟩

/-- Potentially crystalline implies full dimension for `Air`. -/
lemma finrank_eq (h : IsPCris p V) :
    finrank (Snow p) (Air p V) = finrank ℚ_[p] V := by
  have := h.finite
  refine (Air.finrank_le p V).antisymm ?_
  obtain ⟨K,h⟩ := h
  exact h.finrank_D.ge.trans (Air.dim_Cris_le p V K)

end IsPCris
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge
