module

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SchematicImage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Periods.Limit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SquareLog
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BddFamilies
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.HodgeJet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SemiAV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BddLift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.TorsionBdd

/-!
# Jet tangent readings

Apply division limits to a semiabelian variety over a p-adic field.
We can work one Lie coordinate at a time.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open CategoryTheory Hodge
open scoped TensorProduct

namespace GS

section Change

variable {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]

lemma mem_reductionKernel_of_map_eq_zero (X : GS R) [Algebra R A]
    (j : A →+* B) (hj : Function.Surjective j)
    {b : R →+* B} (w : j.comp (algebraMap R A) = b)
    {x} (h : X.map j w x = 0) : x ∈ X.reductionKernel (RingHom.ker j) := by
  let q := Ideal.Quotient.mk (RingHom.ker j)
  let i := RingHom.liftOfSurjective j hj ⟨q,fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr hx⟩
  have e : i.comp j = q := RingHom.ext fun _ => by simp only [i,RingHom.comp_apply,RingHom.liftOfSurjective_comp_apply]
  have wi : i.comp b = q.comp (algebraMap _ _) := by rw [← w, ← RingHom.comp_assoc,e]
  have h' : X.map i wi (X.map j w x) = 0 := by rw [h,map_zero]
  rw [map_map] at h'
  exact (X.map_congr e.symm x).trans h'


lemma sqExp_bc (G : GS R) [G.IsSmooth] (a : R →+* S)
    [Algebra R A] [Algebra S B] (i : A →+* B)
    (e : i.comp (algebraMap R _) = (algebraMap S B).comp a)
    {I : Ideal A} {J : Ideal B} (hI : I^2 = ⊥) (hJ : J^2 = ⊥)
    (m : I) (hm : i m.val ∈ J) (w : G.Lie) :
    G.map i e ((G.sqLog I hI).symm (m ⊗ₜ w)).val =
      (((G.bc a).sqLog J hJ).symm
        ((⟨i m.val,hm⟩ : J) ⊗ₜ G.lieBaseChange a w)).val := by
  rw [sqLog_symm_tmul,sqLog_symm_tmul,map_map]
  have hw : (G.lieBaseChange a w).val =
      G.map _ (lieMap_triangle (f := .id R) (g := a) a rfl) w.val := rfl
  rw [hw]
  symm
  refine (G.map_map ..).trans (G.map_congr (RingHom.ext fun x => ?_) _)
  rw [RingHom.comp_apply,RingHom.comp_apply,DualNum.evalSq_apply,DualNum.evalSq_apply,
    map_add,map_mul]
  have h (y : R) : i (algebraMap R _ y) = _ := RingHom.congr_fun e y
  rw [h,h]
  rfl

lemma sqCoord_exp (G : GS R) [G.IsSmooth] [Algebra R A] {I : Ideal A}
    (hI : I^2 = ⊥) (l : G.Lie →ₗ[R] R) (m : I) (w : G.Lie) :
    G.sqLogCoord I hI l ((G.sqLog I hI).symm (m ⊗ₜ w)) = l w • m := by simp [sqLogCoord_apply]

lemma sqCoord_bc (G : GS R) [G.IsSmooth] (a : R →+* S)
    [Algebra R A] [Algebra S B] (i : A →+* B)
    (e : i.comp (algebraMap R _) = (algebraMap S B).comp a)
    {I : Ideal A} {J : Ideal B} (hI : I^2 = ⊥) (hJ : J^2 = ⊥) (hi : I ≤ J.comap i)
    (l : G.Lie →ₗ[R] R) (l' : (G.bc a).Lie →ₗ[S] S)
    (hl : ∀ w, l' (G.lieBaseChange a w) = a (l w))
    (x : G.reductionKernel I) :
    ((G.bc a).sqLogCoord J hJ l'
      ⟨G.map i e x.val, map_mem_modKer i e hi x.property⟩).val =
      i (G.sqLogCoord I hI l x).val := by
  let f : G.reductionKernel I →+ (G.bc a).reductionKernel J :=
    ((G.map i e).comp (G.reductionKernel I).subtype).codRestrict
      ((G.bc a).reductionKernel J) (fun y => map_mem_modKer i e hi y.property)
  change ((G.bc a).sqLogCoord J hJ l' (f x)).val = _
  obtain ⟨t,rfl⟩ := (G.sqLog I hI).symm.surjective x
  induction t with
  | add u v hu hv => simp [hu,hv]
  | tmul m w =>
    have hf : f ((G.sqLog I hI).symm (m ⊗ₜ w)) =
        ((G.bc a).sqLog J hJ).symm (⟨i m.val,hi m.property⟩ ⊗ₜ G.lieBaseChange a w) :=
      Subtype.ext (G.sqExp_bc a i e hI hJ m (hi m.property) w)
    rw [hf]
    rw [sqCoord_exp,sqCoord_exp,hl]
    change a _ • i m.val = i (_ • m.val)
    rw [Algebra.smul_def,Algebra.smul_def,map_mul]
    congr 1
    exact RingHom.congr_fun e.symm _

end Change

section Bounded
open bddArrays

variable {R A B : Type} [CommRing R] [SeminormedCommRing A] [SeminormedCommRing B]
  [Algebra R A] [Algebra R B] (G : GS R) [G.IsSmooth] [G.Separated]

private lemma sqCoord_bound {ι : Type} (j : A →ₐ[R] B)
    (hb : Bounded j.toRingHom) (hs : BoundSurj j.toRingHom)
    (hJ : RingHom.ker j ^ 2 = ⊥)
    (l : G.Lie →ₗ[R] R)
    (x : ι → G.reductionKernel (RingHom.ker j))
    (hx : (fun i => (x i).val) ∈ G.bddFamiliesOver _ _)
    (he : ∀ i, G.mapPts j (x i).val = 0) :
    ∃ C, ∀ i, ‖(G.sqLogCoord _ hJ l (x i)).val‖ ≤ C := by
  obtain ⟨y,hy⟩ := (G.mem_bddFamiliesOver _).mp hx
  let f := bddArrays.map (ι := ι) _ hb
  have wf : f.comp (algebraMap R _) = algebraMap R _ := map_triangle hb j.comp_algebraMap
  have hy0 : G.map f wf y = 0 := by
    apply G.readArrays_injective
    rw [map_zero]
    funext i
    exact (G.readArrays_map _ hb _ y i).trans
      ((congrArg (G.mapPts j) (hy i)).trans (he i))
  let y' : G.reductionKernel (RingHom.ker f) := ⟨y,G.mem_reductionKernel_of_map_eq_zero f
    (bddArrays.map_surjective _ hb hs) wf hy0⟩
  have hI : RingHom.ker f ^ 2 = ⊥ := map_ker_pow hb hJ
  obtain ⟨C,hC⟩ := (G.sqLogCoord _ hI l y').val.property
  refine ⟨C,fun i => ?_⟩
  have hi : RingHom.ker f ≤ (RingHom.ker j).comap (eval R i) :=
    fun _ hh => congrArg (eval R i) (show f _ = 0 from hh)
  have hk := G.sqLogCoord_map hI (eval R i) hi hJ l y'
  have he' : (⟨_, G.mapPts_mem_reductionKernel (eval R i) hi y'⟩ :
      G.reductionKernel (RingHom.ker j)) = x i := Subtype.ext (hy i)
  rw [← he',hk]
  exact hC i

end Bounded

end GS

namespace Hodge.Jet

abbrev tangentIdeal (p : Nat.Primes) : Ideal (Jet p 2) :=
  RingHom.ker θ

lemma tangentIdeal_sq (p : Nat.Primes) : tangentIdeal p ^ 2 = ⊥ := by
  rw [sq]
  refine le_bot_iff.mp (Ideal.mul_le.mpr (fun x hx y hy => ?_))
  obtain ⟨x,rfl⟩ := surjective p 2 x
  obtain ⟨y,rfl⟩ := surjective p 2 y
  rw [tangentIdeal,RingHom.mem_ker, θ_algebraMap, ← t_dvd_iff] at hx hy
  rw [← map_mul, Ideal.mem_bot,eq_zero,sq]
  exact mul_dvd_mul hx hy

variable (p : Nat.Primes)

private lemma bounded : bddArrays.Bounded (θ (p := p) (n := 2)).toRingHom :=
  fun c => ⟨c,fun x hx => (norm_θ_le x).trans hx⟩

private lemma boundSurj : bddArrays.BoundSurj (θ (p := p) (n := 2)).toRingHom := by
  let f : Jet p 2 →L[ℚ_[p]] Cp p :=
    ⟨(θ.restrictScalars _).toLinearMap,continuous_θ p⟩
  obtain ⟨b,hb,h⟩ := f.exists_preimage_norm_le (θ_surjective p)
  refine fun c => ⟨b*c,fun y hy => ?_⟩
  obtain ⟨x,hx,hx'⟩ := h y
  exact ⟨x,hx,hx'.trans (mul_le_mul_of_nonneg_left hy hb.le)⟩

end Hodge.Jet

namespace GS

variable {p : Nat.Primes} (K : Base p) (Y : GS K)

abbrev thetaPt : Y.pts (Jet p 2) →+ Y.pts (Cp p) :=
  Y.mapPts (Jet.θ.restrictScalars K)

lemma mem_tangentIdeal (x : Y.pts (Jet p 2)) (h : Y.thetaPt K x = 0) :
    x ∈ Y.reductionKernel (Jet.tangentIdeal p) :=
  Y.mem_reductionKernel_of_map_eq_zero Jet.θ.toRingHom (Jet.θ_surjective p) _ h

open P4.Periods

section
variable [Y.IsSmooth] (l : Y.Lie →ₗ[K] K)

open scoped Classical in
def jetDelta (x : Y.pts (Jet p 2)) : Jet p 2 :=
  if h : Y.thetaPt K x = 0 then
    (Y.sqLogCoord _ (Jet.tangentIdeal_sq p) l ⟨x,Y.mem_tangentIdeal K x h⟩).val
  else 0

lemma jetDelta_eq {x} (h : Y.thetaPt K x = 0) :
    Y.jetDelta K l x =
      (Y.sqLogCoord _ (Jet.tangentIdeal_sq p) l ⟨x,Y.mem_tangentIdeal K x h⟩).val := by
  rw [jetDelta,_root_.dite_eq_left h]

lemma theta_jetDelta (x) : Jet.θ (Y.jetDelta K l x) = 0 := by
  unfold jetDelta
  split
  · exact (Y.sqLogCoord _ (Jet.tangentIdeal_sq p) l _).property
  · rw [map_zero]

lemma jetDelta_bound {ι : Type} {f : ι → Y.pts (Jet p 2)}
    (hf : f ∈ Y.bddFamiliesOver _ _) (he : ∀ i, Y.thetaPt K (f i) = 0) :
    ∃ C, ∀ i, ‖Y.jetDelta K l (f i)‖ ≤ C := by
  have := Y.separated_field
  simp only [jetDelta_eq K Y l (he _)]
  exact sqCoord_bound Y (Jet.θ.restrictScalars K) (Jet.bounded p) (Jet.boundSurj p)
    (Jet.tangentIdeal_sq p) l (fun i => ⟨f i,Y.mem_tangentIdeal K _ (he i)⟩) hf he

def jetReading : TangentReading (Y.pts (Jet p 2)) (Y.pts (Cp p)) (Jet p 2) where
  π := Y.thetaPt K
  δ := Y.jetDelta K l
  sub {x y} hx hy := by
    rw [jetDelta_eq K Y l hx,jetDelta_eq K Y l hy,
      jetDelta_eq K Y l (by rw [map_sub,hx,hy,sub_self])]
    have h := congrArg Subtype.val (map_sub (Y.sqLogCoord _ (Jet.tangentIdeal_sq p) l)
      ⟨x,Y.mem_tangentIdeal K _ hx⟩ ⟨y,Y.mem_tangentIdeal K _ hy⟩)
    exact h
  bdd := Y.bddFamiliesOver (Jet p 2)
  comp hf := Y.comp_mem_bddFamilies hf
  bound := Y.jetDelta_bound K l

end

variable [Y.IsSemiAV] (l : Y.Lie →ₗ[K] K)

lemma jet_hasLifts : (Y.jetReading K l).HasLifts p := by
  let F := algebraMap K (Cp p)
  have : (Y.bc F).IsSplitSemiAV := by
    obtain ⟨T,A,i,j,hT,h⟩ := IsSemiAV.exists_extension (G := Y)
    have : (T.bc F).IsSplitTorus := ⟨hT.geometric_split _⟩
    exact .of_extension _ _ (A.bc F) (h.bc F)
  let f (i : Tate p (Y.pts (Cp p)) × ℕ) := i.1 i.2
  have hf : f ∈ Y.bddFamiliesOver _ _ :=
    (Y.bc F).bddFamilies_torsion (RingHom.id _) f (fun i => isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨_,pow_pos p.prop.pos _,i.1.pow_smul i.2⟩)
  obtain ⟨g,hg,h⟩ := Y.lift_bddFamilies Jet.θ.toRingHom (Jet.bounded p)
    (Jet.θ.restrictScalars K).comp_algebraMap (Jet.boundSurj p)
    ⟨2, Jet.tangentIdeal_sq p⟩ hf
  exact ⟨fun v n => g (v,n),hg,fun v n => h (v,n)⟩

end GS
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
