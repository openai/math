module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft.Ink
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity.Total
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Towers
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfBasic
import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.ConeLES


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Annulus

open _root_.CategoryTheory CategoryTheory Limits Probe Parity Weft

variable {P : Probe.{0}}

/-- Finiteness of summed homology length, expressed via the two products. -/
def Fined (Y : CochainComplex P.RAb ℤ) : Prop :=
  ∀ i : ZMod 2, (tot (Y.homology ·) i).entropy ≠ ⊤

/-- Signed sum of homology lengths, odd minus even. Used for `Fined` complexes. -/
def ν (Y : CochainComplex P.RAb ℤ) : ℝ :=
  (tot (Y.homology ·) 1).entropy.toReal - (tot (Y.homology ·) 0).entropy.toReal

/-- Small coefficient lattice. -/
structure Light (p : ℕ) (A : P.RAb) : Prop where
  tf : Mono (p • 𝟙 A)
  toll : (cokernel (p • 𝟙 A)).entropy ≠ ⊤
  complete : SharedCat.Adic.Complete p A

/-- Conditions for annulus vanishing. The homology killing power need not
be uniform in the degree. -/
structure Clean (p : ℕ) {X : ℤ → P.RAb} (D : Ink X) : Prop where
  terms (i) : Light p (X i)
  killed (U : P.RAb ⥤ P.RAb) [U.Additive]
      (z : U ⟶ U) (i : ℤ) :
    ∃ k : ℕ, p ^ k • 𝟙 ((D.complex U z).homology i) = 0


/-! ## Bookkeeping -/

open SharedCat _root_.CochainComplex CochainComplex HomologicalComplex

variable {X Y : CochainComplex P.RAb ℤ}

lemma entropy_iso (e : X ≅ Y) (i : ZMod 2) :
    (tot (X.homology ·) i).entropy = (tot (Y.homology ·) i).entropy := by
  have := tot.isIso_map (homologyMap e.hom ·) i (fun _ => inferInstance)
  exact RAb.entropy_iso (asIso (tot.map (homologyMap e.hom ·) i))

lemma Fined.of_iso (h : Fined X) (e : X ≅ Y) : Fined Y := by
  intro i
  rw [← entropy_iso e]
  exact h i

lemma ν_iso (e : X ≅ Y) : ν X = ν Y := by
  rw [ν, ν, entropy_iso e, entropy_iso e]

private lemma rk {A B C : P.RAb} {f : A ⟶ B} {g : B ⟶ C}
    (h : ExactPair f g) (hB : B.entropy ≠ ⊤) :
    B.entropy.toReal = (erk f).toReal + (erk g).toReal := by
  have r : erk f + erk g = B.entropy := erk_add_erk h.exact
  rw [← r] at hB ⊢
  obtain ⟨h₁,h₂⟩ := ENNReal.add_ne_top.mp hB
  exact ENNReal.toReal_add h₁ h₂

/-- Cone additivity in the finite case. -/
lemma cone [P.Saturated] (f : X ⟶ Y) (hx : Fined X) (hy : Fined Y) :
    Fined (mappingCone f) ∧ ν (mappingCone f) = ν Y - ν X := by
  let s := mappingCone.les f
  let u := tot.map (homologyMap f ·)
  let v := tot.map (homologyMap (mappingCone.inr f) ·)
  let w := tot.shift s.δ'
  have uv i : ExactPair (u i) (v i) := tot.exact_map s.exact₂
  have vw i j h : ExactPair (v i) (w i j h) := tot.exact_shift_right s.exact₃
  have wu i j h : ExactPair (w i j h) (u j) := tot.exact_shift_left s.exact₁
  have hc : Fined (mappingCone f) := fun i =>
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hy i,hx (i+1)⟩)
      (elen_le_of_exact (vw i _ rfl).exact)
  refine ⟨hc, ?_⟩
  rw [ν, ν, ν, rk (uv 1) (hy 1), rk (uv 0) (hy 0),
    rk (vw 1 0 (by decide)) (hc 1), rk (vw 0 1 (by decide)) (hc 0),
    rk (wu 1 0 (by decide)) (hx 0), rk (wu 0 1 (by decide)) (hx 1)]
  abel


open P5.Delta

variable [P.Saturated] {A B : P.RAb} {a b : A ⟶ B} {L : ℤ → P.RAb}

lemma cone_eval (D : Glide L a b) (z : 𝟭 P.RAb ⟶ 𝟭 P.RAb)
    (hy : Fined (D.complex _ z)) {d : A ⟶ B}
    (hd : a + (show A ⟶ B from b ≫ z.app B) = d)
    (hx : Fined (Model d)) :
    Fined (D.cone.complex _ z) ∧ ν (D.cone.complex _ z) = ν (D.complex _ z) - ν (Model d) := by
  subst d
  obtain ⟨h,c⟩ := cone (D.arrow _ z) hx hy
  exact ⟨h.of_iso (D.coneIso _ z).symm, (ν_iso (D.coneIso _ z)).trans c⟩

lemma cone_sat0 (D : Glide L a b) (hy : Fined D.sat0) (hx : Fined (Model a)) :
    Fined D.cone.sat0 ∧ ν D.cone.sat0 = ν D.sat0 - ν (Model a) :=
  cone_eval D 0 hy (by simp) hx

lemma cone_sat1 (D : Glide L a b) (hy : Fined D.sat1) (hx : Fined (Model (a+b))) :
    Fined D.cone.sat1 ∧ ν D.cone.sat1 = ν D.sat1 - ν (Model (a+b)) :=
  cone_eval D (𝟙 _) hy (by simp) hx

omit [P.Saturated] in
lemma model_fee (d : A ⟶ B) (hd : Mono d) (hc : (cokernel d).entropy ≠ ⊤) :
    Fined (Model d) ∧ ν (Model d) = -(cokernel d).entropy.toReal := by
  let H := ((Model d).homology ·)
  have even : (tot H 0).entropy = (cokernel d).entropy := by
    have h0 : ((2 : ℤ) : ZMod 2) = 0 := by decide
    have : IsIso (tot.π H 2 h0) :=
      tot.isIso_π _ _ (fun _ _ => Model.vanishing d hd _)
    let e : H 2 ≅ cokernel d :=
      (Model.ses d hd).isCokernel.coconePointUniqueUpToIso (colimit.isColimit _)
    exact RAb.entropy_iso (asIso (tot.π H 2 h0) ≪≫ e)
  have odd i (hi : i ≠ 0) : (tot H i).entropy = 0 := by
    refine RAb.entropy_eq_zero.mpr (tot.isZero _ (fun n hn => Model.vanishing d hd _ ?_))
    rintro rfl
    exact hi (hn.symm.trans (by decide))
  constructor
  · intro i
    rcases eq_or_ne i 0 with rfl|hi
    · rwa [even]
    · rw [odd i hi]
      simp
  · rw [ν, even, odd 1 (by decide), ENNReal.toReal_zero, zero_sub]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Annulus
