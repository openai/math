module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceTate.Exclusion
public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.CurveDetection
public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.AdicCoord
public import OAI.NumberTheory.Transcendence.Deep.Et.SchPairLES
import all OAI.NumberTheory.Transcendence.Deep.Et.SchPairLES

/-!
# Passing the Bound to rational cohomology

Suppose `P = (X,D)` satisfies `Bound` for `q` and `f`, with H¹(D)
free of Frobenius eigenvalue `q`. Any rational eigenvector on X whose
curve pullbacks vanish thus lifts to a rational eigenvector on the
pair. Clearing denominators in the relative group, the bound now
applies at all finite levels.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Mu

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function


open Deep OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces SurfaceTate

variable {ℓ : ℕ} [Fact ℓ.Prime]


lemma fin_mid {A B C : Type*} [AddGroup B] [AddGroup C] [Finite A] [Finite C]
    (f : A → B) (g : B →+ C) (e : Exact f g) : Finite B := by
  apply Finite.of_surjective (fun x : A × Set.range g => f x.1 + x.2.property.choose)
  intro b
  let c : Set.range g := ⟨_,b,rfl⟩
  obtain ⟨a,ha⟩ := (e (b - c.property.choose)).mp
    (by rw [map_sub, c.property.choose_spec]; exact sub_self _)
  exact ⟨⟨a,c⟩,sub_eq_iff_eq_add.mp ha.symm |>.symm⟩

open scoped nonZeroDivisors

lemma clear {A : ATower ℓ} (f : A.Hom A) (q : ℕ) (x : A.Rat) (hx : f.rat x = q • x) :
    ∃ (a : ℚ_[ℓ]) (_ : a ≠ 0) (y : A.Lim),
      A.toRat y = a • x ∧ f.lim y = q • y := by
  obtain ⟨⟨z,s⟩,e⟩ := IsLocalizedModule.surj ℤ_[ℓ]⁰ A.toRat x
  change s.val • x = _ at e
  have h : A.toRat (f.lim z) = A.toRat (q • z) := by
    rw [← f.rat_toRat, map_nsmul, ← e, ← IsScalarTower.algebraMap_smul ℚ_[ℓ] s.val x,
      map_smul, hx, smul_comm]
  obtain ⟨t,k⟩ := IsLocalizedModule.exists_of_eq (S := ℤ_[ℓ]⁰) h

  exact ⟨_, (IsLocalization.map_units ℚ_[ℓ] (t*s)).ne_zero, t.val • z,
    by rw [map_smul, ← e, ← mul_smul, IsScalarTower.algebraMap_smul]; rfl,
    by rw [map_smul, smul_comm q]; exact k⟩

lemma lift_tower {A B C D : ATower.{1} ℓ} (b : A.Hom B) (pr : B.Hom C) (i : C.Hom D)
    (f : A.Hom A) (g : B.Hom B) (k : C.Hom C)
    (bf : g.comp b = b.comp f) (pk : pr.comp g = k.comp pr)
    (les : ∀ n, Exact (b.f n) (pr.f n)) (les' : ∀ n, Exact (pr.f n) (i.f n))
    (fin : ∀ n, Finite (A n)) (fin' : ∀ n, Finite (C n))
    (q : ℕ) (surj : Function.Surjective (fun y => f.rat y - q • y))
    (x : C.Rat) (hx : k.rat x = q • x) (h0 : i.rat x = 0) :
    ∃ (a : ℚ_[ℓ]) (_ : a ≠ 0) (v : B.Lim),
      C.toRat (pr.lim v) = a • x ∧ g.lim v = q • v := by
  have _ (n) : Finite (B n) := fin_mid _ (pr.f n) (les n)
  obtain ⟨v,hv⟩ := ((pr.rat_exact i les') x).mp h0
  have ex := b.rat_exact pr les
  obtain ⟨w,hw⟩ := (ex (g.rat v - q • v)).mp (by
    rw [map_sub, ← LinearMap.comp_apply, ← ATower.Hom.comp_rat, pk, ATower.Hom.comp_rat,
      LinearMap.comp_apply, hv, hx, map_nsmul, hv, sub_self])
  obtain ⟨u,rfl⟩ := surj w

  obtain ⟨a,ne,v',e,h⟩ := clear g q (v - b.rat u) (by
    rw [map_sub, smul_sub, sub_eq_sub_iff_sub_eq_sub, ← hw, map_sub, map_nsmul]
    rw [← LinearMap.comp_apply, ← ATower.Hom.comp_rat, ← bf, ATower.Hom.comp_rat]
    rfl)
  refine ⟨a,ne,v',?_,h⟩
  rw [← pr.rat_toRat, e, map_smul, map_sub, hv, (ex _).mpr ⟨_,rfl⟩, sub_zero]

lemma eigen_lift [EtIntegralBC.{0}]
    {P : Et.SchPair} (f : P.Hom P) (q : ℕ)
    (surj : Function.Surjective (fun x => Et.pullQ ℓ 1 f.bound x - q • x))
    (fin : EtaleRealization.IsFinite P.X ℓ) (finB : EtaleRealization.IsFinite P.B ℓ)
    (x : Et.cohomQ P.X ℓ 2)
    (hx : Et.pullQ ℓ 2 f.map x = q • x) (h0 : Et.pullQ ℓ 2 P.inc x = 0) :
    ∃ (a : ℚ_[ℓ]) (_ : a ≠ 0) (v : (P.tower ℓ 2).Lim),
      (Et.tower P.X ℓ 2).toRat ((P.πTower ℓ 2).lim v) = a • x ∧
      (f.pullTower ℓ 2).lim v = q • v := by
  let b := P.boundaryTower ℓ (show (1:ℤ)+1=2 from rfl)
  let pr := P.πTower ℓ 2
  exact lift_tower b pr (Et.pullTower ℓ 2 P.inc)
    (Et.pullTower ℓ 1 f.bound) (f.pullTower ℓ 2) (Et.pullTower ℓ 2 f.map)
    (ATower.Hom.ext fun n y => f.pull_boundary (ZMod (ℓ^n)) (i := 1) (j := 2) rfl y)
    (f.π_pullTower ℓ 2)
    (fun n => P.exact_boundary_π (ZMod (ℓ^n)) (i := 1) (j := 2) rfl)
    (fun n => P.exact_π_inc _ _) (finB.tower 1) (fin.tower 2) q surj x hx h0


variable {k : Type} [Field k] [IsAlgClosed k]

public lemma bound_eigen [Curves] [EtIntegralBC.{0}]
    {P : Et.SchPair} (s : P.X ⟶ Sp k) [IsSFT s]
    (f : P.Hom P) (hf : f.map ≫ s = s) (q : ℕ)
    (hℓ : (ℓ : k) ≠ 0) (hb : Bound s ℓ q f)
    (surj : Function.Surjective (fun x => Et.pullQ ℓ 1 f.bound x - q • x))
    (fin : EtaleRealization.IsFinite P.X ℓ) (finB : EtaleRealization.IsFinite P.B ℓ)
    (y : HQ ℓ P.X 2)
    (hy : pullQ ℓ 2 f.map y = q • y) (h0 : pullQ ℓ 2 P.inc y = 0)
    (hk : CurveKernel ⟨_,s⟩ y) : toBrQ ℓ P.X y = 0 := by
  obtain ⟨z⟩ := OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.EtBasis.nonempty hℓ
  obtain ⟨x,rfl⟩ := (expQ z s 2).surjective y
  rw [pullQ_expQ, hf, ← map_nsmul, EmbeddingLike.apply_eq_iff_eq] at hy
  rw [pullQ_expQ, map_eq_zero_iff _ (expQ ..).injective] at h0
  obtain ⟨a,ne,v,e,h⟩ := eigen_lift f q surj fin finB x hy h0
  let c := (P.πTower ℓ 2).lim v
  have e' : toQ ℓ _ 2 (expZ z s 2 c) = a • expQ z s 2 x := by
    rw [← expQ_toRat, e, map_smul]


  have curve (n) : CurveZero s (v n) := by
    intro C g hg _ _ _ dim
    have t : pullZ ℓ 2 g (expZ z s 2 c) = 0 := by
      apply curve_inj C.π dim hℓ
      rw [← pullQ_toQ, map_zero, e', map_smul]
      have r : pullQ ℓ 2 g _ = 0 := hk C dim ⟨g,hg⟩
      rw [r, smul_zero]
    rw [pullZ_expZ, map_eq_zero_iff _ (expZ ..).injective] at t
    exact congrArg (fun a : Et.cohomZ C.X ℓ 2 => a n) t

  obtain ⟨B,hB⟩ := hb
  have kill : B.factorial • toBrZ ℓ P.X (expZ z s 2 c) = 0 := by
    refine ATower.Lim.ext fun n => Subtype.ext ?_
    change B.factorial • (toBrZ ℓ P.X (expZ z s 2 c) n).val = 0
    rw [toBrZ_val, expZ_val, toBr_exp]
    obtain ⟨b,pos,le,hb⟩ := hB n (z.atLevel n).sp _ (curve n)
      (congrArg (fun w : (P.tower ℓ 2).Lim => w n) h)
    obtain ⟨m,hm⟩ := Nat.dvd_factorial pos le
    change B.factorial • absBr ((z.atLevel n).sp.pull s) (v n) = 0
    rw [hm, mul_comm, mul_smul, hb, smul_zero]

  have eq := congrArg (brToQ ℓ P.X) kill
  rw [map_zero, map_nsmul, ← toBrQ_toQ, e', map_smul, ← Nat.cast_smul_eq_nsmul ℚ_[ℓ],
    ← mul_smul, smul_eq_zero] at eq
  exact eq.resolve_left (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne') ne)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Mu
