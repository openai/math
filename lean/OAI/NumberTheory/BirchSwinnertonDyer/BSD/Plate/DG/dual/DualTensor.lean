module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.EZTensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.PerfectDual
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Pair.Kunneth

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG

/-!
Pairing of duals over the integers.
-/

namespace dual

open Function

variable {A B : DG} {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
  {i j : ℤ}

theorem ext_tensor {φ ψ : (tensor ℤ A B).dual M}
    (h : ∀ x y, φ (tmul ℤ A B x y) = ψ (tmul ℤ A B x y)) : φ = ψ := by
  ext t
  induction t using tensor.induction with
  | add _ _ hx hy => rw [map_add,map_add,hx,hy]
  | tmul => exact h ..

namespace Aux
variable (p : M →+ N →+ P) (φ : A.dual M) (ψ : B.dual N)

def addHom : tensor ℤ A B →+ P :=
  TensorProduct.liftAddHom {
    toFun x := (p (φ x)).comp ψ.val.toAddMonoidHom
    map_zero' := by ext; simp
    map_add' _ _ := by ext; simp
  } (fun r x y => by rw [map_zsmul,map_zsmul]; rfl)

@[simp] theorem addHom_tmul (x y) : addHom p φ ψ (tmul ℤ A B x y) = p (φ x) (ψ y) := by
  rfl

def prod : (tensor ℤ A B).dual P :=
  mk (addHom p φ ψ) (by
    obtain ⟨s,hs⟩ := dualOver.degFinite φ
    obtain ⟨t,ht⟩ := dualOver.degFinite ψ
    refine ⟨Finset.image₂ (· + ·) s t, fun k hk z hz => ?_⟩
    refine tensor.deg_induction hz ?_ (by intros; rw [map_add]; simp [*])
    rintro i j rfl x y hx hy
    rw [addHom_tmul]
    by_cases hi : i ∈ s
    · rw [ht j (fun hj => hk (Finset.mem_image₂_of_mem hi hj)) y hy, map_zero]
    · rw [hs i hi x hx, map_zero]; rfl)

@[simp] theorem prod_tmul (x y) : prod p φ ψ (tmul ℤ A B x y) = p (φ x) (ψ y) :=
  addHom_tmul ..

theorem deg (hφ : (A.dual M).Deg i φ) (hψ : (B.dual N).Deg j ψ) :
    ((tensor ℤ A B).dual P).Deg (i+j) (prod p φ ψ) := by
  rw [dualOver.deg_iff]
  refine fun z => tensor.degree_induction z ?_ ?_
  · intro k l x y hx hy
    rw [((tmul ℤ A B).deg hx hy).part]
    split
    · rfl
    · rw [map_zero,prod_tmul]
      by_cases h : k = -i
      · rw [hψ.dual_zero hy (by omega),map_zero]
      · rw [hφ.dual_zero hx h,map_zero]; rfl
  · intro z w hz hw; rw [map_add,map_add,hz,hw,map_add]

theorem d : ((tensor ℤ A B).dual P).d (prod p φ ψ) =
    prod p ((A.dual M).d φ) ψ + prod p ((A.dual M).odd φ) ((B.dual N).d ψ) :=
  ext_tensor fun x y => by
    rw [dualOver.d_apply, Pair.d_apply]
    simp

end Aux

variable (A B)

def outerWith (p : M →+ N →+ P) :
    (A.dual M).Pair (B.dual N) ((tensor ℤ A B).dual P) :=
  ⟨{
    toFun φ := {
      toFun := Aux.prod p φ
      map_zero' := ext_tensor fun _ _ => by simp
      map_add' _ _ := ext_tensor fun _ _ => by simp
    }
    map_zero' := AddMonoidHom.ext fun _ => ext_tensor fun _ _ => by simp
    map_add' _ _ := AddMonoidHom.ext fun _ => ext_tensor fun _ _ => by simp
  }, fun _ _ _ _ h k => Aux.deg p _ _ h k, Aux.d p⟩

@[simp] theorem outerWith_tmul (p : M →+ N →+ P) (φ ψ x y) :
    outerWith A B p φ ψ (tmul ℤ A B x y) = p (φ x) (ψ y) := Aux.prod_tmul ..

variable (M) (R : Type) [CommRing R] [Module R M]

/-- Tensor-dual pairing (module coefficients on left). -/
def outer : (A.dual M).Pair (B.dual R) ((tensor ℤ A B).dual M) :=
  outerWith A B AddMonoidHom.smul.flip

@[simp] theorem outer_tmul (φ ψ x y) :
    outer A B M R φ ψ (tmul ℤ A B x y) = ψ y • φ x := outerWith_tmul ..

theorem outer_bilinear : (outer A B M R).Bilinear R :=
  ⟨fun r φ ψ => ext_tensor fun x y => by simp; exact smul_comm _ _ _,
   fun r φ ψ => ext_tensor fun x y => by simp [mul_smul]⟩

abbrev join :
    (tensor R (A.dual M) (B.dual R)).Hom ((tensor ℤ A B).dual M) :=
  (outer A B M R).liftTensor (outer_bilinear ..).balanced

theorem join_tmul (φ ψ) : join A B M R (tmul R _ _ φ ψ) = outer A B M R φ ψ :=
  Pair.liftTensor_tmul ..

namespace Aux
variable {A B M}

theorem eval_finite (θ : (tensor ℤ A B).dual M) (y : B) :
    A.DegFinite (fun x => θ (tmul ℤ A B x y)) := by
  induction y using DG.induction with
  | deg j y hy =>
    obtain ⟨s,hs⟩ := dualOver.degFinite θ
    refine ⟨s.image (· - j), fun i hi x hx => hs (i+j) ?_ _ ((tmul ℤ A B).deg hx hy)⟩
    exact fun h => hi (Finset.mem_image.mpr ⟨_,h,add_sub_cancel_right _ _⟩)
  | add y z hy hz =>
    obtain ⟨s,hs⟩ := hy
    obtain ⟨t,ht⟩ := hz
    refine ⟨s ∪ t, fun i hi x hx => ?_⟩
    rw [Finset.mem_union, not_or] at hi
    dsimp only at hs ht ⊢
    rw [map_add,map_add,hs i hi.1 x hx,ht i hi.2 x hx,add_zero]

def atRight (y : B) : (tensor ℤ A B).dual M →+ A.dual M where
  toFun θ := mk (θ.val.toAddMonoidHom.comp ((tmul ℤ A B).toAddMonoidHom.flip y)) (eval_finite θ y)
  map_zero' := dualOver.ext fun _ => rfl
  map_add' _ _ := dualOver.ext fun _ => rfl

@[simp] theorem atRight_apply (y : B) (θ : (tensor ℤ A B).dual M) (x) :
    atRight y θ x = θ (tmul ℤ A B x y) := rfl

@[simp] theorem atRight_outer (y : B) (φ : A.dual M) (ψ : B.dual R) :
    atRight y (outer A B M R φ ψ) = ψ y • φ :=
  dualOver.ext fun _ => outer_tmul ..

variable {ι : Type} (b : Module.Basis ι ℤ B)

theorem ext_atRight {θ θ' : (tensor ℤ A B).dual M}
    (h : ∀ i, atRight (b i) θ = atRight (b i) θ') : θ = θ' := by
  refine ext_tensor fun x y => ?_
  let curry (φ : (tensor ℤ A B).dual M) :=
    φ.val.comp (tmul ℤ A B x).toIntLinearMap
  have : curry θ = curry θ' := b.ext fun i => DFunLike.congr_fun (h i) x
  exact DFunLike.congr_fun this y

variable [Module.Finite ℤ B] [DecidableEq ι]

def unit (i : ι) : B.dual R :=
  (dualOver.coords B ℤ R R b).symm (Pi.single i 1)

@[simp] theorem unit_apply (i j : ι) : unit R b i (b j) = if j = i then 1 else 0 := by
  change dualOver.coords B ℤ R R b (unit R b i) j = _
  rw [unit, LinearEquiv.apply_symm_apply, Pi.single_apply]

variable [Fintype ι]

theorem sum_unit (ψ : B.dual R) : ∑ i, ψ (b i) • unit R b i = ψ := by
  apply (dualOver.coords B ℤ R R b).injective
  ext j
  simp [dualOver.sum_apply]

def unjoin (θ : (tensor ℤ A B).dual M) : tensor R (A.dual M) (B.dual R) :=
  ∑ i, tmul R _ _ (atRight (b i) θ) (unit R b i)

theorem join_unjoin (θ : (tensor ℤ A B).dual M) :
    join A B M R (unjoin R b θ) = θ :=
  ext_atRight b (fun i => by simp [unjoin,ite_smul])

theorem unjoin_join (z : tensor R (A.dual M) (B.dual R)) :
    unjoin R b (join A B M R z) = z := by
  induction z using tensor.induction with
  | tmul φ ψ =>
    rw [join_tmul,unjoin]
    simp_rw [atRight_outer,(tmul_bilinear R _ _).balanced _ _ _]
    rw [← map_sum,sum_unit]
  | add z w hz hw =>
    rw [map_add]
    refine Eq.trans ?_ (congrArg₂ (· + ·) hz hw)
    simp [unjoin, Finset.sum_add_distrib]

end Aux

theorem bijective_join [Module.Free ℤ B] [Module.Finite ℤ B] :
    Bijective (join A B M R) :=
  let b := Module.finBasis ℤ B
  ⟨LeftInverse.injective (Aux.unjoin_join R b),
   RightInverse.surjective (Aux.join_unjoin R b)⟩

private theorem kunneth_aux [Module.Free ℤ B] [Module.Finite ℤ B]
    (hk : Bijective (kappa R (A.dual M) (B.dual R))) :
    (outer A B M R).Kunneth R :=
  (Pair.kunneth_iff_of_bijective (outer_bilinear ..) hk).mpr
    ((join A B M R).qi_of_bijective (bijective_join ..))

private theorem kunneth_he {B B' : DG} {f : B.Hom B'} (h : f.HE ℤ) :
    (outer A B' M R).Kunneth R ↔ (outer A B M R).Kunneth R := by
  have p := h.dualMap R R
  have q := (h.mapRight A).dualMap R M
  refine Pair.kunneth_congr_QI (A.dual M).id _ _ (id_linear _ _) p.linear
    (Hom.qi_of_bijective _ bijective_id) p.qi (outer_bilinear ..) (outer_bilinear ..) q.qi ?_
  exact fun φ ψ => ext_tensor fun x y => by simp


variable [Module.Free ℤ B] [Module.Finite ℤ B.H]

theorem outer_kunneth_free [Module.Free ℤ B.H] :
    (outer A B M R).Kunneth R := by
  obtain ⟨f,hf,hq,-⟩ := B.exists_formality ℤ
  refine (kunneth_he A M R (hq.he ℤ hf)).mp (kunneth_aux _ _ _ _ ?_)
  have hc : ∀ x, (B.H.dual R).Cycle x :=
    fun x => (dualOver.cycle_iff x).mpr (fun _ => by simp)
  have := dualOver.free_module B.H ℤ R R
  rw [kappa_bijective_comm, ← kappaLeft_bijective_iff _ _ _ hc]
  exact bijective_kappaLeft ..

variable (K : Type) [Field K] [Module K M]

theorem outer_kunneth : (outer A B M K).Kunneth K := by
  obtain ⟨C,_,_,f,h⟩ := B.exists_finite_he_int
  exact (kunneth_he A M K h).mpr (kunneth_aux _ _ _ _ (kappa_bijective ..))

end dual
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG
