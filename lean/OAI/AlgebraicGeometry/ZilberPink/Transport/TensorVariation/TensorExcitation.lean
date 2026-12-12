module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.TensorVariation.Generator
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.ShortBasis

/-!
Atomic tensor excitation, using Metric.ShortWords.
-/

@[expose] public noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Transport

open Tangent OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups
open Matrix OAI.NumberTheory.Transcendence.MumfordTate.Spec

open VariationTuple PeriodCalibration
open scoped Kronecker

namespace SeedFamily.Ready

variable {n : Type} [Fintype n] [DecidableEq n] {d : ℕ}
variable {f : SeedFamily n} (r : f.Ready d) (a b : Arc f.B)

abbrev front := (r.side a).tensor (r.side b).dual
abbrev back := (r.side a).dual.tensor (r.side b)

private lemma fixLeft {R : Type} [CommRing R] (g : GL n R) :
    (g.val ⊗ₖ (glDual g).val) *ᵥ vec 1 = vec 1 := by
  rw [kronecker_mulVec_vec,mul_one,glDual_val, ← transpose_mul,Units.mul_inv,transpose_one]
private lemma fixRight {R : Type} [CommRing R] (g : GL n R) :
    ((glDual g).val ⊗ₖ g.val) *ᵥ vec 1 = vec 1 := fixLeft (glDual g)

omit [Fintype n] in
private lemma cast {R : Type} [CommRing R] :
    (fun i => ((vec (1 : Matrix n n ℤ) i : ℤ) : R)) = vec 1 := by
  ext i; simp [vec,one_apply]

private lemma front_heart : (r.front a b).InvariantVector (vec 1) where
  clef := by
    obtain ⟨q,g,h⟩ := OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrame.of_positive (r.good.positive f.G.cp)
    let u := h.isUnit.unit
    have h : OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrame f.V.pair _ q u.val := h
    refine ⟨_,_,vec 1,h.tensor h.glDual,by rw [cast,fixLeft],?_,?_⟩
    · rintro ⟨i,j⟩ w; cases eq_or_ne j i with
      | inl e => subst j; simp at w
      | inr e => exact one_apply_ne e
    · rintro ⟨i,j⟩; simp [vec,one_apply]; split <;> simp
  fixed e := by
    rw [cast]
    exact fixLeft ((r.side a).tr e.l.route)

private lemma back_heart : (r.back a b).InvariantVector (vec 1) where
  clef := by
    obtain ⟨q,g,h⟩ := OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrame.of_positive (r.good.positive f.G.cp)
    let u := h.isUnit.unit
    have h : OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrame f.V.pair _ q u.val := h
    refine ⟨_,_,vec 1,h.glDual.tensor h,by rw [cast,fixRight],?_,?_⟩
    · rintro ⟨i,j⟩ w; cases eq_or_ne j i with
      | inl e => subst j; simp at w
      | inr e => exact one_apply_ne e
    · rintro ⟨i,j⟩; simp [vec,one_apply]; split <;> simp
  fixed e := by
    rw [cast]
    exact fixRight ((r.side a).tr e.l.route)

def fee (d : ℕ) :=
  (d*d+1)^(d*d) + (d+2)*(d*d) + d*d + d + d + 2

private lemma word (w : List ↥f.G.loops) :
    let g := (w.map (fun i : ↥f.G.loops => r.generator i)).prod
    (∀ a, (r.side a).Drive ((d+2)*w.length+1) g) ∧
    ∀ i j, (g.val i j).natAbs ≤ (d*d+1)^w.length := by
  induction w with
  | nil =>
    simp only [List.map_nil,List.prod_nil,List.length_nil,mul_zero,zero_add,pow_zero]
    exact ⟨fun _ => TensorPresentation.drive_one _,by intros; simp [one_apply]; split <;> simp⟩
  | cons p w ih =>
    dsimp only [List.map_cons,List.prod_cons,List.length_cons]
    rw [mul_add,mul_one,add_comm _ (d+2),add_assoc]
    refine ⟨fun a => (r.ride a p.prop).mul (ih.1 a),fun i j => ?_⟩
    rw [List.map_cons,List.prod_cons,Units.val_mul,mul_apply,pow_succ']
    refine (Int.natAbs_sum_le ..).trans ((Finset.sum_le_card_nsmul _ _
      (d*(d*d+1)^w.length) (fun k _ => ?_)).trans ?_)
    · rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (r.genSize p.prop ..) (ih.2 ..)
    · rw [smul_eq_mul,Finset.card_univ,← mul_assoc]
      exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right d r.rank).trans (by omega))

private lemma build (V : TensorPresentation ((f.limb a).join (f.limb b)) (n × n))
    (width : V.B.L ≤ d+d)
    (e : Equiv.Perm (n × n))
    (sp : ∀ g, (∀ x, (r.side x).Drive ((d+2)*(d*d)+1) g) →
      V.CuspComparison (fee d) (fun i => g.val (e i).1 (e i).2)) :
    V.CenteredVariation (fee d) where
  center := fun | .inl _ => r.center | .inr _ => r.center
  geometry := fun
    | .inl _ => r.cost.trans (by unfold fee; omega)
    | .inr _ => r.cost.trans (by unfold fee; omega)
  factors := by change Fintype.card (Unit ⊕ Unit) ≤ _; simp; unfold fee; omega
  width := width.trans (by unfold fee; omega)
  rank := (Fintype.card_prod ..).le.trans
    ((Nat.mul_le_mul r.rank r.rank).trans (by unfold fee; omega))
  matrix := by
    let α : ↥f.G.loops → GL n ℤ := fun p => r.generator p
    let ι : GL n ℤ →* Matrix n n ℂ := (Units.coeHom _).comp (integer ℂ)
    have gen : Algebra.adjoin ℂ (Set.range (ι ∘ α)) = ⊤ := by
      refine top_unique (r.top.ge.trans (Algebra.adjoin_mono ?_))
      rintro _ ⟨p,h,rfl⟩
      exact ⟨⟨p,h⟩,rfl⟩
    obtain ⟨b,h⟩ := HodgeMetric.basis_short (stdBasis ℂ n n) _ gen
    choose w len col using h
    let g j := ((w j).map α).prod
    let M := Matrix.of fun i j => (g j).val (e i).1 (e i).2
    have len' j : (w j).length ≤ d*d :=
      (len j).trans (by simpa [Module.finrank_matrix] using Nat.mul_le_mul r.rank r.rank)
    refine ⟨M,?_,fun i j => ?_,fun j => sp (g j) (fun x =>
      ((r.word _).1 x).mono (Nat.add_le_add_right (Nat.mul_le_mul_left _ (len' j)) 1))⟩
    · let D : Matrix n n ℂ →ₗ[ℂ] n × n → ℂ :=
        { toFun := fun M i => M (e i).1 (e i).2
          map_add' := by intros; rfl
          map_smul' := by intros; rfl }
      have inj : Function.Injective D := by
        intro x y h
        ext i j
        have u := congrFun h (e.symm (i,j))
        change x (e (e.symm (i,j))).1 (e (e.symm (i,j))).2 =
          y (e (e.symm (i,j))).1 (e (e.symm (i,j))).2 at u
        simpa using u
      have li := b.linearIndependent.map' D (LinearMap.ker_eq_bot.mpr inj)
      apply mt (fun h => show (Int.castRingHom ℂ) M.det = 0 from by rw [h,map_zero])
      rw [RingHom.map_det, ← ne_eq, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
        ← linearIndependent_cols_iff_isUnit]
      convert! li using 1
      ext j i
      dsimp only [Function.comp_apply]
      rw [← col, ← List.map_map, ← map_list_prod]
      rfl
    · refine ((r.word _).2 _ _).trans ((Nat.pow_le_pow_right (by omega) (len' j)).trans ?_)
      unfold fee; omega

lemma bright_front : (r.front a b).CenteredVariation (fee d) := by
  apply build r a b _ (add_le_add r.width r.width) (.refl _)
  intro g h
  exact ⟨_,_,front_heart r a b, ((h a).tensor (TensorPresentation.drive_one _)).mono
    (by unfold fee; omega), by
      rw [glTens_val, kronecker_mulVec_vec, Units.val_one,
        one_mul,one_mul]; rfl⟩

lemma bright_back : (r.back a b).CenteredVariation (fee d) := by
  apply build r a b _ (add_le_add r.width r.width) (Equiv.prodComm ..)
  intro g h
  exact ⟨_,_,back_heart r a b, ((TensorPresentation.drive_one _).tensor (h b)).mono
    (by unfold fee; omega), by
      rw [glTens_val, kronecker_mulVec_vec, Units.val_one,
        transpose_one,mul_one,mul_one]; rfl⟩

end SeedFamily.Ready
end OAI.AlgebraicGeometry.ZilberPink.Transport
