module
public import OAI.NumberTheory.BSD.RADCOM.EC.Unary.Factor
public import OAI.NumberTheory.BSD.RADCOM.EC.Unary.Sections
import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Natural
import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Linear
import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Rational
import OAI.NumberTheory.BSD.RADCOM.EC.Metric.Extend

/-! Multiplication fibers. -/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open AG CategoryTheory Function

public class UnaryDivide : Prop where
  divide {E : Curve} {F : Type} [Field F] [E.Smooth F]
    {L : Line (E.X F)} {s : (E.X F).Fn} (hs : s ∈ L.sects)
    {ι : Type} [Fintype ι] (x : ι → E.Point F) (hi : Injective x)
    (hx : ∀ i, s (R := .self F) (x i).toProj = 0) :
    ∃ u ∈ (L - ∑ i, E.thetaAt (x i).toProj).sects, s = (∏ i, E.zAt (x i).toProj) * u

variable {E : Curve} {F : Type} [Field F] [E.Smooth F] {n : ℤ}

private def pullZ (n : ℤ) (a : E.Point F) : (E.X F).Fn :=
  (n • 𝟙 (E.X F)).comap (E.zAt a.toProj)

private lemma pullZ_mem (a : E.Point F) :
    pullZ n a ∈ ((E.thetaAt a.toProj).pull (n • 𝟙 _)).sects :=
  Line.comap_mem _ _ (E.zAt_mem _)

private lemma pullZ_zero (a y : E.Point F) :
    pullZ n a (R := .self F) y.toProj = 0 ↔ n • y = a := by
  rw [← Curve.zAt_eq_zero_point]
  have e : (n • y).toProj = n • y.toProj := map_zsmul (E.project F) _ _
  rw [e]
  rfl

private lemma pullZ_jet {a y : E.Point F} (hy : n • y = a) :
    E.jet y.toProj 1 (pullZ n a) = n := by
  rw [Curve.jet_def, Curve.taylor_apply, pullZ, Space.Hom.comap_apply,
    Curve.zAt_apply, Space.Hom.zsmul_apply, Space.id_apply, Curve.arcAt]
  have e : n • y.toProj = a.toProj := by rw [← hy]; exact (map_zsmul (E.project F) _ _).symm
  rw [smul_add, ← Curve.Proj.map_zsmul, e,
    show algebraMap F (LR.of F (PowerSeries F)) = PowerSeries.C from rfl, add_sub_cancel_right,
    Curve.coeff_one_arc_zsmul]

variable [IsAlgClosed F]

private lemma unit_of {L : Line (E.X F)} {s : (E.X F).Fn} (hs : s ∈ L.sects)
    (h : ∀ x : E.Point F, s (R := .self F) x.toProj ≠ 0) : IsUnit s := by
  apply (Line.unit_iff_point hs).mpr
  intro x
  obtain ⟨p,rfl⟩ := (E.project F).surjective x
  exact h p

private lemma pullZ_factor [UnaryDivide] (hn : (n:F) ≠ 0) (a : E.Point F)
    {ι : Type} [Fintype ι] (x : ι → E.Point F) (hi : Injective x)
    (hx : ∀ y, y ∈ Set.range x ↔ n • y = a) :
    ∃ u ∈ ((E.thetaAt a.toProj).pull (n • 𝟙 _) - ∑ i, E.thetaAt (x i).toProj).sects,
      IsUnit u ∧ pullZ n a = u * ∏ i, E.zAt (x i).toProj := by
  obtain ⟨u,hu,e⟩ := UnaryDivide.divide (pullZ_mem (n := n) a) x hi
    (fun i => (pullZ_zero ..).mpr ((hx _).mp ⟨i,rfl⟩))
  refine ⟨u,hu,unit_of hu ?_, e.trans (mul_comm ..)⟩
  intro y hz
  have hy : n • y = a := by
    rw [← pullZ_zero, e, Space.Fn.mul_apply, hz, mul_zero]
  have v : E.Van y.toProj 1 (∏ i, E.zAt (x i).toProj) := by
    rw [Curve.van_one_iff_eval _ (Line.prod_mem _ _ (fun i _ => E.zAt_mem (x i).toProj)),
      Curve.prod_zAt_eq_zero_point]
    obtain ⟨i,hi⟩ := (hx y).mpr hy
    exact ⟨i,Finset.mem_univ _,hi.symm⟩
  apply hn
  rw [← pullZ_jet hy, e, v.jet_mul_right,
    (Curve.associated_jet_zero y.toProj hu).eq_zero_iff.mpr hz, mul_zero]

private lemma point_infinite (E : Curve) (F : Type) [Field F] [IsAlgClosed F] [E.Smooth F] :
    Infinite (E.Point F) := by
  apply Infinite.of_surjective (fun p => p.x)
  intro x
  obtain ⟨y,hy⟩ : ∃ y, E.On x y := IsAlgClosed.exists_pow_nat_eq _ (by decide)
  exact ⟨E.affine x y hy,rfl⟩

variable [CubeLaw] [Unary]

private lemma point_surj (hn : n ≠ 0) : Surjective ((n • ·) : E.Point F → E.Point F) := by
  intro a
  by_contra! h
  have e := ((Line.HasDiv.thetaAt a).pull_int n).pic_eq_zero_iff.mp
    (Line.pic_eq_zero.mpr ⟨_,pullZ_mem a,unit_of (pullZ_mem a) (fun x hx => h x ((pullZ_zero ..).mp hx))⟩)
  exact (pow_ne_zero 2 hn) (by simpa using e.1)

private lemma point_finite [UnaryDivide] (hn : n ≠ 0) (a : E.Point F) :
    Finite {x : E.Point F // n • x = a} := by
  by_contra h
  have := not_finite_iff_infinite.mp h
  let m := (n^2).toNat + 1
  let emb : Fin m ↪ {x : E.Point F // n • x = a} :=
    (Fin.valEmbedding).trans (Infinite.natEmbedding _)
  let x : Fin m → E.Point F := Subtype.val ∘ emb
  obtain ⟨u,hu,e⟩ := UnaryDivide.divide (pullZ_mem (n := n) a) x
    (Subtype.val_injective.comp emb.injective)
    (fun i => (pullZ_zero ..).mpr (emb i).property)
  have hs := (((Line.HasDiv.thetaAt a).pull_int n).sub
    (Line.HasDiv.sum_thetaAt Finset.univ x)).subsingleton_neg (by
      rw [one_mul, Finset.card_univ, Fintype.card_fin]; omega)
  have uz : u = 0 := congrArg Subtype.val (hs.allEq ⟨u,hu⟩ 0)
  have := point_infinite E F
  obtain ⟨b,hb⟩ := exists_ne a
  obtain ⟨y,rfl⟩ := point_surj hn b
  apply hb
  rw [← pullZ_zero, e, uz, mul_zero]
  rfl

private lemma point_card [UnaryDivide] [UnaryFactor] (hn : (n:F) ≠ 0) (a : E.Point F) :
    (Nat.card {x : E.Point F // n • x = a} : ℤ) = n^2 := by
  have := point_finite (n := n) (by rintro rfl; simp at hn) a
  let := Fintype.ofFinite {x : E.Point F // n • x = a}
  let x : {x : E.Point F // n • x = a} → E.Point F := Subtype.val
  obtain ⟨u,hu,v,-⟩ := UnaryFactor.factor hn a x Subtype.val_injective
    (by simp [x])
  have e := ((Line.HasDiv.sum_thetaAt Finset.univ x).pic_eq_iff
    ((Line.HasDiv.thetaAt a).pull_int n)).mp (Line.pic_eq.mpr ⟨_,hu,v⟩)
  simpa [Nat.card_eq_fintype_card] using e.1

end OAI.NumberTheory.BSD.RADCOM

namespace OAI.NumberTheory.BSD.RADCOM

public theorem unaryFactor [UnaryDivide] : UnaryFactor where
  factor := pullZ_factor

public theorem unaryCover [UnaryDivide] [CubeLaw] [Unary] [UnaryFactor] :
    UnaryCover where
  surjective _ _ _ _ _ := point_surj
  finite _ _ _ _ _ := point_finite
  card _ _ _ _ _ := point_card
  infinite := point_infinite

end OAI.NumberTheory.BSD.RADCOM
