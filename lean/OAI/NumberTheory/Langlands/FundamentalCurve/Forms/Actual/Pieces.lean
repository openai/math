module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual.RPt
public import OAI.NumberTheory.Langlands.FundamentalCurve.LCQBasic

/-!
# Locally constant scalars, by finite product decomposition
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual

open CategoryTheory ED

variable {k : Type} [Field k] {R S T : CommAlgCat.{0} k}

/-- The scalar becomes a constant after restriction. -/
def Const (z : LCQ R) (f : R ⟶ S) (c : ℚ) : Prop :=
  LCQ.map f.hom.toRingHom z = algebraMap ℚ (LCQ S) c

lemma Const.comp {z : LCQ R} {f : R ⟶ S} {c} (h : Const z f c) (g : S ⟶ T) :
    Const z (f ≫ g) c := by
  unfold Const
  change LCQ.map (g.hom.toRingHom.comp f.hom.toRingHom) _ = _
  rw [LCQ.map_comp, h, AlgHom.commutes]

/-- Finite splitting property. -/
class Pieces (k : Type) [Field k] : Prop where
  split {R : CommAlgCat.{0} k} (z : LCQ R) :
    ∃ (B : Set.range z → CommAlgCat.{0} k) (f : ∀ i, R ⟶ B i),
      Function.Bijective (fun r : R => fun i => f i r) ∧
      (∀ i, Const z (f i) i.val) ∧
      ∀ {S : CommAlgCat.{0} k} [Nontrivial S] (g : R ⟶ S) (c), Const z g c →
        ∃ (i : Set.range z) (h : B i ⟶ S), i.val = c ∧ f i ≫ h = g

namespace RPt

variable [Curve] [Algebra K0 k] [Good k] [Pieces k]

lemma eq_of_const (z : LCQ R) {p q : RPt R}
    (h : ∀ {S} (f : R ⟶ S) (c), Const z f c → map f p = map f q) : p = q := by
  obtain ⟨B, f, hf, hc, -⟩ := Pieces.split z
  have := z.range_finite.fintype
  apply (bijective f hf).injective
  funext i
  exact h _ _ (hc i)

lemma eq_of_const₂ (z w : LCQ R) {p q : RPt R}
    (h : ∀ {S} (f : R ⟶ S) (c d), Const z f c → Const w f d → map f p = map f q) :
    p = q := by
  refine eq_of_const z fun f c hc => ?_
  refine eq_of_const (LCQ.map f.hom.toRingHom w) fun g d hd => ?_
  rw [← map_comp, ← map_comp]
  apply h _ c d (hc.comp _)
  unfold Const
  change LCQ.map (g.hom.toRingHom.comp f.hom.toRingHom) _ = _
  rw [LCQ.map_comp]
  exact hd

lemma exists_smul (z : LCQ R) (p : RPt R) :
    ∃ q : RPt R, ∀ {S} (g : R ⟶ S) (c), Const z g c → map g q = c • map g p := by
  obtain ⟨B, f, hf, -, hc⟩ := Pieces.split z
  have := z.range_finite.fintype
  obtain ⟨q, hq⟩ := (bijective f hf).surjective (fun i => i.val • map (f i) p)
  refine ⟨q, ?_⟩
  intro S g c hg
  cases subsingleton_or_nontrivial S
  · exact Subsingleton.elim ..
  obtain ⟨i, h, rfl, rfl⟩ := hc g c hg
  have he : map (f i) q = i.val • map (f i) p := congrFun hq i
  rw [map_comp, map_comp, he, map_smul]

instance : SMul (LCQ R) (RPt R) := ⟨fun z p => (exists_smul z p).choose⟩

lemma const_smul {z : LCQ R} {f : R ⟶ S} {c} (hc : Const z f c) (p : RPt R) :
    map f (z • p) = c • map f p :=
  (exists_smul z p).choose_spec f c hc

instance : Module (LCQ R) (RPt R) where
  one_smul p := by
    have hc : Const (1 : LCQ R) (𝟙 _) 1 := by simp [Const]
    simpa using const_smul hc p
  zero_smul p := by
    have hc : Const (0 : LCQ R) (𝟙 _) 0 := by simp [Const]
    simpa using const_smul hc p
  smul_zero z := by
    refine eq_of_const z fun f c hc => ?_
    rw [const_smul hc, map_zero, smul_zero]
  smul_add z p q := by
    refine eq_of_const z fun f c hc => ?_
    rw [const_smul hc, map_add, map_add, const_smul hc, const_smul hc, smul_add]
  mul_smul z w p := by
    refine eq_of_const₂ z w fun f c d hc hd => ?_
    have h : Const (z*w) f (c*d) := by unfold Const; rw [map_mul, map_mul, hc, hd]
    rw [const_smul h, const_smul hc, const_smul hd, mul_smul]
  add_smul z w p := by
    refine eq_of_const₂ z w fun f c d hc hd => ?_
    have h : Const (z+w) f (c+d) := by unfold Const; rw [map_add, map_add, hc, hd]
    rw [const_smul h, map_add, const_smul hc, const_smul hd, add_smul]

lemma i_lcq_smul (z : LCQ R) (p : RPt R) : i (z • p) = z • i p := by
  refine eq_of_const z fun f c hc => ?_
  rw [map_i, const_smul hc, const_smul hc, map_i, map_smul]

lemma map_lcq_smul (f : R ⟶ S) (z : LCQ R) (p : RPt R) :
    map f (z • p) = LCQ.map f.hom.toRingHom z • map f p := by
  refine eq_of_const (LCQ.map f.hom.toRingHom z) fun g c hc => ?_
  have h : Const z (f ≫ g) c := (LCQ.map_comp ..).trans hc
  rw [← map_comp, const_smul h, const_smul hc, map_comp]

end RPt

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual
