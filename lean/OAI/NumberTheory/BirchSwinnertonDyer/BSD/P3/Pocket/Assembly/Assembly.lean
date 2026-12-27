module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Characteristic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Growth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.BoxOffice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Win
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FM.ProLimits
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FaceBaseChange
import OAI.NumberTheory.BirchSwinnertonDyer.IndExact
import OAI.NumberTheory.BirchSwinnertonDyer.MapIso
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Echo.API

/-!
# Assembling the computation

Transfer from an Euler-game win on collapsed faces
to the literal principal characteristic; budgeting the uniform game.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Assembly

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Common Raw Formal SharedCat _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex
open scoped Formal.Lengths
attribute [local instance] Abelian.hasFiniteBiproducts

section Collapse

variable {B D : Type*} [Category* B] [Category* D] [Abelian B] [Abelian D]

private abbrev H (X : Finset ℝ ⥤ B) (V : Finset ℝ) (i : ℤ) : B :=
  ((faceCochain (-1) V).obj X).homology i

variable {X : Finset ℝ ⥤ B} {Y : Finset ℝ ⥤ D} (V : Finset ℝ) (i : ℤ)

private def Hpost (F : B ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (e : X ⋙ F ≅ Y) : F.obj (H X V i) ≅ H Y V i :=
  (((faceCochain (-1) V).obj X).mapHomologyIso F i).symm ≪≫
    homologyMapIso (faceCochain.post (-1) V F X ≪≫ (faceCochain (-1) V).mapIso e) i

variable {C : P4.Context}
private lemma collapseH
    (X : Finset ℝ ⥤ Pro (Book C)) {A : Finset ℝ ⥤ Book C} {E : Finset ℝ ⥤ PIP C}
    (eA : X ⋙ Pro.extension (𝟭 (Book C)) ≅ A) (eE : X ⋙ Pro.map Ind.yoneda ≅ E)
    (hc : Pro.const.essImage (H X V i)) :
    Nonempty (Pro.const.obj (Ind.yoneda.obj (H A V i)) ≅ H E V i) := by
  obtain ⟨Z, ⟨e⟩⟩ := hc
  let a : H A V i ≅ Z := (Hpost V i _ eA).symm ≪≫
    (Pro.extension (𝟭 (Book C))).mapIso e.symm ≪≫ (Pro.constCompExtensionIso _).app _
  exact ⟨Pro.const.mapIso (Ind.yoneda.mapIso a) ≪≫
    (Pro.mapConstIso Ind.yoneda Z).symm ≪≫
    (Pro.map Ind.yoneda).mapIso e ≪≫ Hpost V i _ eE⟩

end Collapse

private lemma length_eq {C : P4.Context} {X : Book C} {Y : PIP C}
    (e : Pro.const.obj (Ind.yoneda.obj X) ≅ Y) (hx : FinLen X) :
    plen Y = plen X := by
  obtain ⟨Z,⟨f⟩⟩ := (admitsLen_iff_const X).mp hx.admitsLen
  let g : (guests C).obj Z ≅ Y := Pro.const.mapIso (Ind.yoneda.mapIso f) ≪≫ e
  rw [← plen_iso g, guest_length, ← plen_iso f, plen_const]

private lemma transfer {S : Finset Nat.Primes} {C : P4.Context}
    {V : Finset ℝ} (sub : ↑V ⊆ C.model.axes)
    {M : FRep (GalS ℚ S)} {D : Sheet C} {F : Finset ℝ ⥤ Book C}
    (matchFF : MatchesFace ((rational S).M M) D F) {budget : ℝ}
    (win : Win (faceIncl V ⋙ F) budget) :
    (∀ i : ℤ, i ≤ V.card - 4 → FinLen (principal M D V i)) ∧
    |truncated M D V| ≤ 14 * budget / D.volume := by
  have eq (i : ℤ) (hi : i ≤ V.card - 4) :
      plen (principal M D V i) = plen (ambientH (faceIncl V ⋙ F) i) := by
    refine length_eq (Classical.choice ?_) (win.1 i hi)
    obtain ⟨FF,⟨e⟩,rfl,h⟩ := matchFF
    exact collapseH V i FF (.refl _) e (h V sub i (by omega))
  constructor
  · intro i hi
    rw [FinLen, eq i hi]
    exact win.1 i hi
  unfold truncated
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div, abs_div, abs_of_pos D.volume_pos]
  refine div_le_div_of_nonneg_right ?_ D.volume_pos.le
  refine le_trans (le_of_eq (congrArg abs (Finset.sum_congr rfl ?_))) win.2
  intro i hi
  rw [Finset.mem_range] at hi
  simp only [flen, eq i (by omega)]

private lemma coaches (P : Profile) :
    Coaches (fun i : {Y : Yard // Y.toProfile = P} => i.val.n) (fun i => i.val.pool) where
  zero i := i.val.pool_zero
  bound := by
    refine ⟨P.T + 4, ?_⟩
    rintro ⟨Y, rfl⟩ w hw
    exact Y.pool_bound hw
  smooth k := by
    obtain ⟨g,h⟩ := Yard.pool_uniform P k
    exact ⟨g, fun i => h _ i.property⟩

open scoped Echo

lemma bound (P : Profile) {S : Finset Nat.Primes} (hS : P.T + 20 ≤ Node.reach S)
    (M : FRep (GalS ℚ S)) :
    ∃ g : Growth, ∀ (C : P4.Context) (Y : Yard), Y.toProfile = P → ↑Y.V ⊆ C.model.axes →
      ∀ D : Sheet C, (∀ x ∈ Y.V, D.width x = P.b) →
      (∀ i : ℤ, i ≤ Y.n - 4 → FinLen (principal M D Y.V i)) ∧
      |truncated M D Y.V| ≤ g Y.n * (10 * Real.exp 1 / P.b)^Y.n := by
  obtain ⟨fee, one, arena⟩ := uniform S M P.b (P.T + 10) P.b_pos
    (by linarith only [P.T_ge]) (by linarith only [hS]) _ _ _ (coaches P)
  obtain ⟨cost, price⟩ := Echo.price_uniform P fee
  obtain ⟨rounds, time⟩ := Sweep.rounds_uniform P
  refine ⟨Growth.const 14 * rounds * cost, ?_⟩
  rintro C Y rfl sub D w
  obtain ⟨A, agree, volume⟩ := arena C ⟨Y,rfl⟩ Y.V rfl sub D w
  change Arena (Book C) (Y.fielding (fee Y.n)) at A
  have paid := price Y rfl _ (le_refl _) A
  let unit := cost Y.n * (10 * Real.exp 1 / Y.b)^Y.n * A.volume
  have nn : 0 ≤ unit := by
    have := Y.b_pos
    unfold unit
    exact mul_nonneg (mul_nonneg (cost.nonneg _) (by positivity)) A.basic.volume_pos.le
  have course := Y.course (one _) nn paid
  have := FM.pro_limits (Curr C)
  obtain ⟨G⟩ := (Echo.ready A).play course.toLegal
  obtain ⟨fin, le⟩ := transfer sub agree (G.win course)
  refine ⟨fin, le.trans ((div_le_iff₀ D.volume_pos).mpr ?_)⟩
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (time Y rfl) nn) (by norm_num)).trans_eq ?_
  unfold unit
  simp only [volume, Growth.mul_apply, Growth.const_apply,
    abs_of_nonneg (show (0:ℝ) ≤ 14 by norm_num), mul_assoc]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Assembly
