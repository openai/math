module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.FrobAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Reduction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Recover.Mixed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Sight.Sight
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.NOSGlobal

/-!
# The CM generators
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open Common
open Nat (Primes)

open NumberField

section
variable [Plate]

theorem norm_gOrder (a : Gauss ℤ) : Algebra.norm ℤ (gOrder a) = gNorm a := by
  classical
  let c := GalAbs.quotient gField.val qbarConj
  have hf : 1 ≠ c := by
    intro h
    have e := GalAbs.quotient_apply gField.val qbarConj ⟨gQa,gQa_mem⟩
    unfold c at h
    rw [← h] at e
    exact conj_not_mem ((mem_gSub _).mpr e.symm)
  have un : Finset.univ = {1,c} := by
    symm
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_pair hf, ← Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank, gField_finrank]
  have ca : c (gVal a) = gVal (star a) :=
    congrArg (fun x : 𝓞 gField => (x : gField)) (quotient_smul_gOrder a conj_not_mem)
  apply Int.cast_injective (α := ℚ)
  rw [Algebra.coe_norm_int,val_gOrder,Int.cast_natCast]
  apply (algebraMap ℚ gField).injective
  rw [Algebra.norm_eq_prod_automorphisms, un, Finset.prod_pair hf,
    AlgEquiv.one_apply,ca,← map_mul, ← gNorm_in, map_natCast,map_natCast]

theorem absNorm_span (a : Gauss ℤ) : Ideal.absNorm (Ideal.span {gOrder a}) = gNorm a := by
  rw [Ideal.absNorm_span_singleton,norm_gOrder, Int.natAbs_natCast]

end

variable [Palette] {q : Primes}

structure Sailing (w : FPlace gField) (a : Gauss ℤ) : Prop where
  sound : Sound w.p
  norm : gNorm a = w.q
  beta {p : Primes} : p ≠ w.p →
    (Prim.beta p (gaussGal w.arithFrob)).val = gCast _ a

private theorem rat_driver (hq : Sound q) (w : FPlace gField) (hw : w.p = q) :
    ∃ a : Gauss ℤ, gNorm a = w.q ∧ ∀ p : Primes, p ≠ q →
      (beta p ((ratPlace q).arithFrob ^ w.inertiaDeg ℚ)).val = gCast _ a := by
  rw [w.q_eq_p_pow,hw]
  rcases split_or_inert hq with ⟨π,h⟩ | h
  · rw [degree_split q hq (fun g => g.frob h.frob) w hw,pow_one,pow_one]
    exact ⟨π,h.norm,fun _ hp => h.beta hp⟩
  rw [(degree_inert q h w hw).1]
  exact ⟨-q.val, by simp, fun p hp => by rw [h.beta hp,map_neg,map_natCast]⟩

theorem exists_sailing (w : FPlace gField) (h : Sound w.p) :
    ∃ a, Sailing w a := by
  obtain ⟨a,hn,hb⟩ := rat_driver h w rfl
  obtain ⟨t,s⟩ := exists_shadow _ w rfl
  refine ⟨skew t a,h,?_,fun {p} hp => ?_⟩
  · rw [gNorm_skew,hn]
  · apply (skew t).injective
    rw [gCast_skew,skew_skew,← val_skewU,← beta_conjugate _ _ (gaussGal_mem _)]
    let g := (ratPlace w.p).arithFrob ^ w.inertiaDeg ℚ
    rw [← inv_mul_cancel_right (_ * t⁻¹) g, beta_mul, beta_inertia h hp s.frob,
      one_mul, skewU_pos (inertia_mem h s.frob)]
    exact hb _ hp

open Recover

variable {w : FPlace gField} {a : Gauss ℤ}

theorem Sailing.mem (h : Sailing w a) : gOrder a ∈ w.asIdeal := by
  obtain ⟨p,hp⟩ := exists_ne w.p
  apply (w.abs_lt_one_iff_mem _).mp
  refine Sight.oriented AK ?_ w ?_ p hp (cmEnd a) ?_ _ (cmEnd_lie a)
  · rw [AK, AV.dim_bc,refE.dim_eq_one]
  · refine (AK.goodAt_iff_inertia w p hp).mpr fun g hg =>
      LinearMap.ext fun y => (mem_inertiaSpace (AK.ρV p) w.inertia).mp ?_ _ hg
    rw [full h.sound hp rfl]
    trivial
  · apply LinearMap.ext
    intro y
    obtain ⟨z,rfl⟩ := (toT p).surjective y
    rw [act_toT, h.beta hp]
    exact (cm_toT (p := p) a z).symm

theorem Sailing.span (h : Sailing w a) : Ideal.span {gOrder a} = w.asIdeal := by
  obtain ⟨I,hI⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr h.mem)
  have e := absNorm_span a
  rw [hI,map_mul,h.norm,w.q_eq] at e
  have := Ideal.absNorm_eq_one_iff.mp
    (mul_left_cancel₀ (Ideal.absNorm_eq_zero_iff.not.mpr w.toPrime.ne_bot)
      (e.trans (mul_one _).symm))
  rw [hI,this, ← Ideal.one_eq_top,mul_one]

theorem Sailing.betaMod (h : Sailing w a) {d} (hd : ¬ w.p.val ∣ d) :
    (Prim.betaMod d (gaussGal w.arithFrob)).val = gCast _ a :=
  betaMod_of_all (fun _ hp => h.beta hp) hd

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim
