module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BC
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Kunneth

/-!
# Base change, tensors and pairings
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace DG
open Function

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {σ : R →+* S} {τ : S →+* T}
  {A B C D A' B' C' : DG} {i j k : ℤ}
  [Module R A] [Module R B] [Module R C] [Module S A'] [Module S B'] [Module S C']
  [A.Linear R] [B.Linear R] [C.Linear R] [A'.Linear S] [B'.Linear S] [C'.Linear S]
  {u : A.Hom A' i} {v : B.Hom B' j} {w : C.Hom C' k}

theorem Hom.BC.tensorMap (hu : u.BC σ) (hv : v.BC σ) :
    (tensor.map u v σ hu.semilinear hv.semilinear).BC σ := by
  have hu' : IsBC σ (u ∘ A.par j) :=
    hu.pre ⟨map_add _, A.par_smul j⟩ ((show Involutive (A.par j) from by intro; simp).bijective)
  exact hu'.tensor hv (tensor.map u v σ hu.semilinear hv.semilinear).toAddMonoidHom
    (tensor.map_tmul u v σ hu.semilinear hv.semilinear)

theorem Hom.QBC.tensorMap (hu : u.QBC σ) (hv : v.QBC σ)
    (h : Bijective (kappa R A B)) (h' : Bijective (kappa S A' B')) :
    (tensor.map u v σ hu.semilinear hv.semilinear).QBC σ :=
  ⟨tensor.map_semilinear _ _ _ _ _,
    (hu.bc.tensorMap hv.bc).transport
      (kappa_linear R A B).sl (kappa_linear S A' B').sl h h'
      (kappa_map u v σ hu.semilinear hv.semilinear)⟩

theorem Hom.BC.tensorMap₀ {u : A.Hom A'} {v : B.Hom B'}
    (hu : u.BC σ) (hv : v.BC σ) :
    (tensor.map₀ u v σ hu.semilinear hv.semilinear).BC σ :=
  hu.tensorMap hv

theorem Hom.QBC.tensorMap₀ {u : A.Hom A'} {v : B.Hom B'}
    (hu : u.QBC σ) (hv : v.QBC σ)
    (h : Bijective (kappa R A B)) (h' : Bijective (kappa S A' B')) :
    (tensor.map₀ u v σ hu.semilinear hv.semilinear).QBC σ :=
  (hu.tensorMap hv h h').congr (fun _ => rfl)

namespace Pair

variable {p : A.Pair B C} {p' : A'.Pair B' C'}

theorem H_naturality (e : ∀ x y, p' (u (A.par j x)) (v y) = w (p x y)) (x : A.H) (y : B.H) :
    p'.H (u.H (A.H.par j x)) (v.H y) = w.H (p.H x y) := by
  obtain ⟨x,hx,rfl⟩ := A.exists_cl x
  obtain ⟨y,hy,rfl⟩ := B.exists_cl y
  simp [e]

omit [Module R C] [Module S C'] [C.Linear R] [C'.Linear S] in
theorem liftTensor_map
    (hp : p.Balanced R) (hp' : p'.Balanced S)
    (hu : u.Semilinear σ) (hv : v.Semilinear σ)
    (e : ∀ x y, p' (u (A.par j x)) (v y) = w (p x y))
    (z) : p'.liftTensor hp' (tensor.map u v σ hu hv z) = w (p.liftTensor hp z) := by
  induction z using tensor.induction with
  | tmul => simp [e]
  | add _ _ h k => rw [map_add,map_add,h,k,map_add,map_add]

namespace Kunneth

theorem QBC_output
    (hp : p.Kunneth R) (hp' : p'.Kunneth S)
    (hu : u.QBC σ) (hv : v.QBC σ) (hw : w.Semilinear σ)
    (e : ∀ x y, p' (u (A.par j x)) (v y) = w (p x y)) : w.QBC σ :=
  ⟨hw,(hu.bc.tensorMap hv.bc).transport
    hp.bilinear.H.linear_liftTensor.sl hp'.bilinear.H.linear_liftTensor.sl
    hp.bijective hp'.bijective
    (liftTensor_map _ _ _ _ (H_naturality e))⟩

theorem transfer (hp : p.Kunneth R) (hp' : p'.Bilinear S)
    (hu : u.QBC σ) (hv : v.QBC σ) (hw : w.QBC σ)
    (e : ∀ x y, p' (u (A.par j x)) (v y) = w (p x y)) : p'.Kunneth S :=
  ⟨hp',(hu.bc.tensorMap hv.bc).transfer_bijective hw.bc
    hp.bilinear.H.linear_liftTensor.map hp'.H.linear_liftTensor.map
    (liftTensor_map _ _ _ _ (H_naturality e)) hp.bijective⟩

theorem descend (hp' : p'.Kunneth S) (hp : p.Bilinear R)
    (hu : u.QBC σ) (hv : v.QBC σ) (hw : w.QBC σ) (hσ : σ.FaithfullyFlat)
    (e : ∀ x y, p' (u (A.par j x)) (v y) = w (p x y)) : p.Kunneth R :=
  ⟨hp, ((hu.bc.tensorMap hv.bc).bijective_iff hw.bc
    hp.H.linear_liftTensor.map hp'.bilinear.H.linear_liftTensor.map
    (liftTensor_map _ _ _ _ (H_naturality e)) hσ).mp hp'.bijective⟩

end Kunneth
end Pair

end DG
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
