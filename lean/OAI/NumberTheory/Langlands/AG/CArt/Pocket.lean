module

public import OAI.NumberTheory.Langlands.AG.CArt.Layer

/-!
# Solid comparison for a pocket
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

variable (s t)
open TensorProduct

lemma killed {M : ModuleCat.{0} A} (h : ∀ r ∈ I s x, ∀ v : M, r • v = 0) :
    Bijective (((reduce s).app x).lTensor M) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_,
    LinearMap.lTensor_surjective _ (reduce_sur s x)⟩
  intro v e
  obtain ⟨w, rfl⟩ := (lTensor_exact M (reduce_exact s x) (reduce_sur s x) v).mp e
  change ((mark s x).lTensor M) w = 0
  clear e
  induction w with
  | add _ _ i j => rw [map_add, i, j, zero_add]
  | tmul u z =>
    rw [LinearMap.lTensor_tmul]
    apply (TensorProduct.rid A M).injective
    rw [map_zero]
    exact h _ ⟨z, rfl⟩ u

lemma killed_salt (r : A) (h : r ∈ I s x) (v : (salt s).obj x) : r • v = 0 := by
  change Q s x at v
  have k : q s x r = 0 := show r ∈ RingHom.ker (cut s x).q.hom by rwa [(cut s x).ker]
  change q s x r * v = 0
  rw [k, zero_mul]

lemma killed_pocket (r : A) (h : r ∈ I (s.mul t) x) (v : ((pocket s t).obj x).M) :
    r • v = 0 := by
  have i (w : (line s).obj x ⊗[A] (salt t).obj x) : r • w = 0 := by
    induction w with
    | add => simp [*]
    | tmul => rw [←tmul_smul, killed_salt t r ((s.mul_le_right t) x h), tmul_zero]
  exact Prod.ext (killed_salt _ _ h _) (i v.2)

abbrev reduceMap (x : X A) : BComplex.Hom (unit A) ((brine s).obj x) :=
  ((reduce s).single 0).app x

lemma pocket_bij (x : X A) :
    (((pocket s t).obj x).id.tensor (reduceMap (s.mul t) x)).IsEqv :=
  isEqv_of_bijective (killed _ (killed_pocket s t))

lemma spill_term (h : s.SharpAt x) :
    (((spill s t).app x).tensor ((brine (s.mul t)).obj x).id).QI := by
  have e : ((((brine s).obj x).id).tensor (reduceMap (s.mul t) x)).IsEqv :=
    isEqv_of_bijective (killed _ fun _ hr =>
      killed_salt _ _ ((s.mul_le_left t) x hr))
  have p : (unit A).IsPerf := (ELine.one G).bun.fp x
  exact qi_right (pocket_bij s t x).qi ((e.qi.comp ((spill_qi s t h).tensor p)).congr
    ((tensor_comp_rel ..).trans (tensor_comp_rel ..).symm))

lemma spill_resident (P : WPerf (s.mul t).cut (s.mul t).cutGD.steps) (sharp : s.Sharp) :
    NetQI ((spill s t).tensor (𝟙 (resident P.cd))) :=
  fun _ x => qi_band (M := (salt _).obj x.val) (spill_term s t (sharp _ x.property))
    (band_restrict (P.perf _) _)

lemma pocket_solid (a : G.Step φ x y) (h : s.SharpAt x) (j : I t y = ⊥) :
    Solid (scalarC (ring φ)) ((pocket s t).obj x) :=
  ⟨_, pair_perf s x, _, pack_qi s t h,
    (qi_base ((pack s t).nat a) (pair_cartesian s a) (pocket_cart s t a)).mpr
      (pack_eqv s t j).qi⟩

lemma pocket_resident_solid (P : WPerf (s.mul t).cut (s.mul t).cutGD.steps)
    (a : G.Step φ x y) (h : s.SharpAt x) (j : I t y = ⊥) :
    Solid (scalarC (ring φ)) (((pocket s t).tensor (resident P.cd)).obj x) := by
  let L := (salt s).obj x
  let M := (salt (s.mul t)).obj x
  let g : A →ₗ[A] M := (reduce _).app x
  have i : Bijective (g.lTensor L) :=
    killed _ fun _ hr => killed_salt _ _ ((s.mul_le_left t) x hr)
  refine solid_band_quot (M := M) (L := L) (q := (spill s t).app x) (spill_term s t h)
    ((salt_perf s h).congr ((TensorProduct.rid A L).symm.trans (LinearEquiv.ofBijective _ i)))
    ?_ (band_restrict (P.perf _) _)
  exact ((pocket_solid s t a h j).of_eqv ((isEqv_comm ..).comp
      isEqv_lun)).of_eqv (pocket_bij s t x)

end CArt
end OAI.NumberTheory.Langlands.AG
