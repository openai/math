module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ok
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Volume
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Multiplication samples: tensoring over axes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sample

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open SharedCat _root_.CategoryTheory CategoryTheory MonoidalCategory

/-! ## Tensor products of sums -/

section
open tensorPi Function

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C]
  [SymmetricCategory C] [TensorExact C]
variable {I : Type*} [Fintype I] {X Y : I → C}

private lemma tensor_zero (i : I) (f : ∀ i, X i ⟶ Y i) (h : f i = 0) :
    map f = 0 := by
  rw [← cancel_mono (extract i Y).hom, extract_naturality,h,tensorHom_def]
  simp

lemma tensor_sum [DecidableEq I] {J : I → Type*} [∀ i, Fintype (J i)]
    (g : ∀ i, J i → (X i ⟶ Y i)) :
    map (fun i => ∑ j, g i j) = ∑ k : ∀ i, J i, map (fun i => g i (k i)) := by
  have add [DecidableEq I] (f : ∀ i, X i ⟶ Y i) (i : I) (x y : X i ⟶ Y i) :
      map (update f i (x+y)) = map (update f i x) + map (update f i y) := by
    have away (z) : (fun j : {j // j ≠ i} => update f i z j.val) =
        (fun j : {j // j ≠ i} => f j.val) := by
      funext j; rw [update_of_ne j.property]
    rw [← cancel_mono (extract i Y).hom, Preadditive.add_comp]
    simp only [extract_naturality, update_self, away, tensorHom_def,
      MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, Preadditive.comp_add]
  let m : MultilinearMap ℕ (fun i => X i ⟶ Y i) (tensorPi X ⟶ tensorPi Y) :=
    { toFun := map
      map_update_add' := add
      map_update_smul' := by
        intro _ f i n x
        induction n with
        | zero =>
          rw [zero_smul, zero_smul]
          exact tensor_zero i _ (update_self ..)
        | succ n ih => rw [succ_nsmul, succ_nsmul, add, ih] }
  exact m.map_sum g

end

variable {C : Type*} [Category* C] [Abelian C] [Length C] [MonoidalCategory C]
  [SymmetricCategory C] [TensorExact C] [Length.Multiplicative C]
variable {A : Type} [Fintype A] {V : A → C} (s : ∀ i, Sample (V i))

open scoped Classical

def product : Sample (tensorPi V) where
  D := tensorPi (fun i => (s i).D)
  pos := by rw [len_tensorPi]; exact Finset.prod_pos (fun i _ => (s i).pos)
  I := ∀ i, (s i).I
  e j := tensorPi.map (fun i => (s i).e (j i))
  proj j := tensorPi.map (fun i => (s i).proj (j i))
  idem j := by rw [tensorPi.map_map]; simp_rw [idem]
  orth := by
    intro j k ne
    obtain ⟨i,h⟩ := Function.ne_iff.mp ne
    rw [tensorPi.map_map]
    exact tensor_zero i _ ((s i).orth h)
  proj_sum := by
    rw [← tensor_sum (fun i => (s i).proj)]
    simp [proj_sum]

lemma len_product : len (product s).D = ∏ i, len (s i).D :=
  len_tensorPi _

lemma mu_product :
    (tensorPi.distribute V V).hom ≫ (product s).mu =
      tensorPi.map (fun i => (s i).mu) ≫ (tensorPi.distribute _ V).hom := by
  rw [mu, Preadditive.comp_sum]
  simp only [mu]
  rw [tensor_sum, Preadditive.sum_comp]
  exact Finset.sum_congr rfl (fun j _ => (tensorPi.distribute_naturality _ _).symm)

omit [TensorExact C] in
private lemma len_extract (V : A → C) (i : A) :
    len (tensorPi V) =
      len (V i) * len (tensorPi (fun j : {j // j ≠ i} => V j.val)) :=
  (len_iso (tensorPi.extract i V)).trans (len_tensor _ _)

open Subobject in
lemma err_product (R S T : ∀ i, Subobject (V i)) :
    (product s).err (tensorAll R) (tensorAll S) (tensorAll T) ≤
      ∑ i, (s i).err (R i) (S i) (T i) *
        len (tensorPi (fun j : {j // j ≠ i} => V j.val)) := by
  rw [err_eq, div_le_iff₀ (product s).pos]
  rw [← push_tensorAll_distribute, ← push_comp]
  erw [mu_product]
  change dirDist
    (push ((tensorPi.map fun i => (s i).mu) ≫ (tensorPi.distribute _ V).hom) _)
    (Subobject.tensor ⊤ _) ≤
    _ * len (tensorPi (fun i => (s i).D))
  rw [← tensorAll_top, ← push_tensorAll_distribute, push_comp, push_tensorAll, dirDist_push_of_mono]
  refine (dirDist_tensorAll_le ..).trans (le_of_eq ?_)
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [err_eq, len_extract (fun i => (s i).D) i,
    len_iso (tensorPi.distribute _ _), len_tensor]
  have := (s i).pos
  field_simp

/-- Success of all samples on each requested subobject. -/
def Success {W : C} (s : Sample W) (U : Subobject W) : Prop :=
  ∀ j, len s.D / len W * size U ≤ rk (U.arrow ≫ s.e j)

omit [MonoidalCategory C] [SymmetricCategory C] [TensorExact C]
    [Length.Multiplicative C] in
private lemma indices {W : C} (s : Sample W) (hp : 0 < len W) : Nonempty s.I := by
  by_contra! h
  have : 𝟙 W = 0 := by rw [← s.proj_sum]; simp
  exact hp.ne' (len_eq_zero.mpr ((Limits.IsZero.iff_id_eq_zero W).mpr this))

lemma success_of_product (hp : ∀ i, 0 < len (V i)) (i : A) (U : Subobject (V i))
    (h : (product s).Success (Subobject.cylinder V i U)) :
    (s i).Success U := by
  intro j
  let k := Function.update (fun i => ((s i).indices (hp i)).some) i j
  let D := fun i => (s i).D
  have le : len (tensorPi D) / len (tensorPi V) * size (Subobject.cylinder V i U) ≤
      size (Subobject.cylinder D i (U.push ((s i).e (k i)))) :=
    (h k).trans (size_mono (Subobject.push_cylinder_le (fun i => (s i).e (k i)) i U))
  rw [size_cylinder, size_cylinder, len_extract D i, len_extract V i,
    show k i = j from Function.update_self ..] at le
  have d : 0 < len (tensorPi (fun j : {j // j ≠ i} => D j.val)) := by
    rw [len_tensorPi]
    exact Finset.prod_pos (fun j _ => (s _).pos)
  have v : 0 < len (tensorPi (fun j : {j // j ≠ i} => V j.val)) := by
    rw [len_tensorPi]
    exact Finset.prod_pos (fun j _ => hp _)
  apply (mul_le_mul_iff_left₀ d).mp
  refine le_trans ?_ le
  apply le_of_eq
  dsimp only [D]
  rw [mul_div_mul_comm, mul_mul_mul_comm _ _ (size U),
    div_mul_cancel₀ _ v.ne']

open Filter Topology

lemma synchronize [Nonempty A]
    {Ω : Type*} (l : Filter Ω) [l.NeBot] (sample : Ω → ∀ i, Sample (V i))
    (hp : ∀ i, 0 < len (V i))
    (small : ∀ i, Tendsto (fun x => len (sample x i).D) l (𝓝 0))
    (good : ∀ U, ∀ᶠ x in l, (product (sample x)).Success U) :
    ∃ (p : ∀ i, Sampling (V i)) (q : Sampling (tensorPi V)),
      (∀ i, (p i).filter = map (fun x => sample x i) l) ∧
      ∀ (R S T : ∀ i, Subobject (V i)), (∀ i, (p i).Ok (R i) (S i) (T i)) →
        q.Ok (Subobject.tensorAll R) (Subobject.tensorAll S) (Subobject.tensorAll T) := by
  let p i : Sampling (V i) :=
    { pos := hp i
      filter := map (fun x => sample x i) l
      small := tendsto_map'_iff.mpr (small i)
      rk_bound U := eventually_map.mpr
        ((good _).mono fun x => success_of_product (sample x) hp i U) }
  let q : Sampling (tensorPi V) :=
    { pos := by rw [len_tensorPi]; exact Finset.prod_pos (fun i _ => hp i)
      filter := map (fun x => product (sample x)) l
      small := by
        rw [tendsto_map'_iff]
        change Tendsto (fun x => len (product (sample x)).D) _ _
        simpa [len_product, zero_pow Fintype.card_ne_zero] using
          tendsto_finsetProd Finset.univ (fun i _ => small i)
      rk_bound U := eventually_map.mpr (good U) }
  refine ⟨p,q,fun _ => rfl,fun R S T h => ?_⟩
  apply Sampling.ok_iff.mpr
  apply tendsto_map'_iff.mpr
  have ht (i) : Tendsto (fun x => (sample x i).err (R i) (S i) (T i)) l (𝓝 0) :=
    tendsto_map'_iff.mp (Sampling.ok_iff.mp (h i))
  refine squeeze_zero (fun x => err_nonneg ..) (fun x => err_product _ _ _ _) ?_
  simpa using tendsto_finsetSum Finset.univ (fun i _ =>
    (ht i).mul_const (len (tensorPi (fun j : {j // j ≠ i} => V j.val))))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sample
