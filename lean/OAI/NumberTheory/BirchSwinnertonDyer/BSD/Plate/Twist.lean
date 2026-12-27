module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Tensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Subobject
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Conj

/-!
# Twists of realizations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open TensorProduct Filter Function ExtQ
open scoped Topology

theorem cycl₂_qbarConj : cycl₂ qbarConj = -1 := by
  rw [cycl₂_apply, cycl₂unit, Common.cyc_qbarConj]
  simp

namespace Rzn

variable {V : Type} [AddCommGroup V] [Module ℚ V]
  {W : Type} [AddCommGroup W] [Module ℚ W]
  {T : Type} [AddCommGroup T] [Module ℚ T]
variable (X : Rzn V) (Y : Rzn W) (Z : Rzn T)
  {l : Filter (GalAbs ℚ)}

@[simp] theorem twist_zero : X.twist 0 = X := by
  apply Rzn.ext
  · ext x; simp [twist_D]
  · rw [twist_H]; simp [Hodge.twist]
  · funext g; simp [twist_ρ]

theorem twist_twist (m n : ℤ) :
    (X.twist m).twist n = X.twist (m+n) := by
  apply Rzn.ext
  · ext x; simp [twist_D,zpow_add₀ tpi_ne_zero,mul_smul]
  · rw [add_comm m n]
    simp [twist_H, Hodge.twist, mul_add, add_assoc]
  · funext g
    rw [twist_ρ,twist_ρ,twist_ρ,add_comm,zpow_add₀ (cycl₂_ne_zero g),mul_smul]

@[simp] theorem tate_zero : tate 0 = unit := twist_zero unit

theorem twist_tate (m n : ℤ) : (tate m).twist n = tate (m+n) :=
  twist_twist ..

variable {X Y Z}

theorem Hom.twist {f : V →ₗ[ℚ] W} (hf : X.Hom Y f l) (m : ℤ) :
    (X.twist m).Hom (Y.twist m) f l where
  d := by
    intro x hx
    rw [twist_D,←map_smul]
    exact hf.d hx
  mh := ⟨fun _ => hf.mh.w _, fun _ => hf.mh.f _, fun _ => hf.mh.g _⟩
  gal := by
    filter_upwards [hf.gal] with _ h; simp [twist_ρ,h]

theorem hom_twist_iff {f : V →ₗ[ℚ] W} (m : ℤ) :
    (X.twist m).Hom (Y.twist m) f l ↔ X.Hom Y f l :=
  ⟨fun h => by simpa [twist_twist] using h.twist (-m),fun h => h.twist m⟩

theorem Piece.twist (hx : X.Piece Y) (m : ℤ) :
    (X.twist m).Piece (Y.twist m) := by
  obtain ⟨A,_,_,hi,hp,ii,sp⟩ := hx
  exact ⟨(A.X.twist m).pack,_,_,hi.twist m,hp.twist m,ii,sp⟩

theorem Pair.twist {f : V →ₗ[ℚ] W →ₗ[ℚ] T} (hf : X.Pair Y Z f l) (m n : ℤ) :
    (X.twist m).Pair (Y.twist n) (Z.twist (m+n)) f l where
  d := by
    intro x y hx hy
    rw [twist_D] at *
    simpa [zpow_add₀ tpi_ne_zero,smul_smul,mul_comm] using hf.d hx hy
  mh := by
    rw [twist_H,twist_H,twist_H]
    constructor <;> intro i j x hx y hy <;> simp only [Hodge.twist] at *
    · simpa only [mul_add,add_assoc,add_left_comm,add_comm] using hf.mh.w _ _ _ hx _ hy
    · simpa only [add_assoc,add_left_comm,add_comm] using hf.mh.f _ _ _ hx _ hy
    · simpa only [add_assoc,add_left_comm,add_comm] using hf.mh.g _ _ _ hx _ hy
  gal := by
    filter_upwards [hf.gal] with g h x y
    simp [twist_ρ,h,zpow_add₀ (cycl₂_ne_zero g),smul_smul,mul_comm]

variable (X Y) in
theorem tensor_twist (m n : ℤ) :
    (X.twist m).tensor (Y.twist n) = (X.tensor Y).twist (m+n) := by
  exact Hom.id_eq (((X.pair_tensor Y).twist m n).hom (fun _ _ => rfl))

theorem Stable.twist {p} (hp : X.Stable p l) (le : 𝓝 1 ≤ l) (m : ℤ) :
    (X.twist m).Stable p l := by
  simpa using ((hp.hom_subtype (hp.mono le)).twist m).range

/-! ## The unit -/

theorem unit_mem_D (a : ℚ) : emb ℂ a ∈ unit.D := by
  rw [unit_D,aug_emb]
  simp

theorem unit_F (i : ℤ) : unit.F i = if i ≤ 0 then ⊤ else ⊥ := by
  simp [F,unit_H,Hodge.tate,Hodge.spot]

theorem tate_F (m i : ℤ) : (tate m).F i = if i ≤ -m then ⊤ else ⊥ := by
  simp [F,tate_H,Hodge.tate,Hodge.spot]

theorem ext₂_lsmul (k : Type) [Field k] [CharZero k] (a x) :
    ext₂ k (LinearMap.lsmul ℚ V) a x = aug k a • x := by
  induction a using induction_emb <;> simp [*,add_smul,mul_smul]
  induction x using induction_emb <;> simp [*]
  · rename_i a x
    simpa using (IsScalarTower.algebraMap_smul k a (emb k x)).symm
  · rw [smul_comm]

variable (X)

theorem pair_unit : unit.Pair X X (LinearMap.lsmul ℚ V) l where
  d := by
    intro a x ha hx
    rw [ext₂_lsmul]
    exact X.D.smul_mem (⟨_,unit_D.mp ha⟩ : alg) hx
  mh := by
    constructor <;> intro i j a ha x hx <;> rw [ext₂_lsmul] <;>
      simp [unit_H,Hodge.tate,Hodge.spot] at ha
    · split_ifs at ha
      · exact X.good.w_mono (show j ≤ i+j by omega) ((X.H.W j).smul_mem _ hx)
      · simp [show a = 0 from ha]
    · split_ifs at ha
      · exact X.good.f_anti (show i+j ≤ j by omega) ((X.H.F j).smul_mem _ hx)
      · simp [show a = 0 from ha]
    · split_ifs at ha
      · exact X.good.g_anti (show i+j ≤ j by omega) ((X.H.G j).smul_mem _ hx)
      · simp [show a = 0 from ha]
  gal := by simp [ext₂_lsmul]

theorem pair_tate (m : ℤ) :
    (tate m).Pair X (X.twist m) (LinearMap.lsmul ℚ V) l := by
  simpa [tate] using (X.pair_unit (l := l)).twist m 0

theorem hom_lid : (unit.tensor X).Hom X (TensorProduct.lid ℚ V).toLinearMap l :=
  X.pair_unit.hom (by simp)

theorem hom_rid : (X.tensor unit).Hom X (TensorProduct.rid ℚ V).toLinearMap l :=
  X.pair_unit.flip.hom (by simp)

theorem hom_lid_tate (m : ℤ) :
    ((tate m).tensor X).Hom (X.twist m) (TensorProduct.lid ℚ V).toLinearMap l :=
  (X.pair_tate m).hom (by simp)

theorem hom_rid_tate (m : ℤ) :
    (X.tensor (tate m)).Hom (X.twist m) (TensorProduct.rid ℚ V).toLinearMap l :=
  (X.pair_tate m).flip.hom (by simp)

variable {X}

theorem Pair.apply_unit {f : ℚ →ₗ[ℚ] V →ₗ[ℚ] W} (hf : unit.Pair X Y f l) :
    X.Hom Y (f 1) l := by
  have e : f 1 = TensorProduct.lift f ∘ₗ (TensorProduct.lid ℚ V).symm.toLinearMap := by
    ext; simp
  rw [e]
  exact hf.lift.comp X.hom_lid.symm

theorem Pair.apply {f : V →ₗ[ℚ] W →ₗ[ℚ] T} (hf : X.Pair Y Z f l)
    {x : ℚ →ₗ[ℚ] V} (hx : unit.Hom X x l) :
    Y.Hom Z (f (x 1)) l :=
  (hf.compl₁₂ hx Hom.id).apply_unit

private theorem bc_one (k : Type) [Field k] [CharZero k] (x : ℚ →ₗ[ℚ] V) (a) :
    x.baseChange k a = aug k a • emb k (x 1) := by
  have e : a = aug k a • emb k 1 := (aug k).injective (by simp)
  nth_rw 1 [e]
  rw [map_smul,baseChange_emb]

theorem unit_hom (x : ℚ →ₗ[ℚ] V)
    (d : emb ℂ (x 1) ∈ X.D)
    (w : emb ℂ (x 1) ∈ X.H.W 0)
    (f : emb ℂ (x 1) ∈ X.F 0)
    (g : emb ℂ (x 1) ∈ X.H.G 0)
    (gal : ∀ᶠ σ in l, X.ρ σ (emb ℚ_[2] (x 1)) = emb ℚ_[2] (x 1)) :
    unit.Hom X x l := by
  constructor
  · intro a ha
    rw [bc_one]
    exact X.D.smul_mem (⟨_,unit_D.mp ha⟩ : alg) d
  · constructor <;> intro i a ha <;> simp [unit_H,Hodge.tate,Hodge.spot] at ha
    · split_ifs at ha with hi
      · rw [bc_one]
        exact (X.H.W i).smul_mem _ (X.good.w_mono hi w)
      · simp [show a = 0 from ha]
    · split_ifs at ha with hi
      · rw [bc_one]
        exact (X.H.F i).smul_mem _ (X.good.f_anti hi f)
      · simp [show a = 0 from ha]
    · split_ifs at ha with hi
      · rw [bc_one]
        exact (X.H.G i).smul_mem _ (X.good.g_anti hi g)
      · simp [show a = 0 from ha]
  · filter_upwards [gal] with _ h
    simp [bc_one,h]

/-! ## Auxiliary properties -/

theorem unit_acts {G} : unit.Acts G := by intro _ _ _ _; simp

theorem unit_real : unit.IsRealOp LinearMap.id where
  gal := by rw [LinearMap.baseChange_id,unit_ρ]; rfl
  filtration i x hx := by
    rw [unit_F] at *
    split_ifs at *
    · trivial
    · simp [show x = 0 from hx]

theorem unit_realGood : unit.RealGood := ⟨_,unit_real⟩

theorem tate_rationalF (m : ℤ) : (tate m).RationalF := by
  intro i
  rw [tate_F]
  split_ifs
  · exact (tate m).form.defined_top
  · exact definedOver_bot

theorem unit_rationalF : unit.RationalF := tate_zero ▸ tate_rationalF 0

theorem RationalF.twist (hx : X.RationalF) (m : ℤ) : (X.twist m).RationalF :=
  ((tate_rationalF m).tensor hx).of_surj (X.hom_lid_tate (l := ⊤) m)
    (TensorProduct.lid ℚ V).surjective

theorem Acts.twist {G} (hx : X.Acts G) (m : ℤ) : (X.twist m).Acts G := by
  intro g h hg hh
  simp [twist_ρ,hx hg hh,mul_zpow,smul_smul,mul_comm (cycl₂ g ^ m)]

theorem IsRealOp.twist {c} (hc : X.IsRealOp c) (m : ℤ) :
    (X.twist m).IsRealOp (((-1 : ℚ) ^ m) • c) where
  gal := by
    rw [LinearMap.baseChange_smul,hc.gal,twist_ρ,cycl₂_qbarConj,
      ← IsScalarTower.algebraMap_smul ℚ_[2] ((-1 : ℚ) ^ m)]
    simp
  filtration i x hx := by
    rw [LinearMap.baseChange_smul,twist_F]
    exact (X.F (i+m)).smul_of_tower_mem ((-1 : ℚ) ^ m) (hc.filtration _ hx)

theorem RealGood.twist (hx : X.RealGood) (m : ℤ) : (X.twist m).RealGood :=
  let ⟨_,hc⟩ := hx
  ⟨_,hc.twist m⟩

theorem tate_acts {G} (m : ℤ) : (tate m).Acts G := unit_acts.twist m

theorem tate_realGood (m : ℤ) : (tate m).RealGood := unit_realGood.twist m

end Rzn

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
