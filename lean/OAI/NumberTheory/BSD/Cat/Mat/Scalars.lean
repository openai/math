module

public import OAI.NumberTheory.BSD.Cat.Mat.KLin
public import OAI.NumberTheory.BSD.Cat.Mat.Matrix
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Scalar and rational-stage API

Scalar systems act on elements and Hom groups. Because an object
(resp. Hom group) can carry many different actions, module structures
are available as definitions, *not* instances. For example, with
`S : C.Scalars K`, use `letI := S.homModule X Y` before using `•`
on `X ⟶ₒ Y`, or use `S.act` directly.

Positive naturals acting bijectively suffice to construct rational
scalars (`Rational.of_bijective`); on strict stages injectivity suffices by
rank additivity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage
open Function Obj

variable {C D : Stage} {X Y Z : C.Obj}

namespace Scalars

section
variable {K : Type*} [Semiring K] (S : C.Scalars K)

@[simp] lemma act_zero (r : K) : S.act r (0 : X ⟶ₒ Y) = 0 := Hom.comp_zero _

@[simp] lemma zero_act (f : X ⟶ₒ Y) : S.act 0 f = 0 := by simp [act]

@[simp] lemma one_act (f : X ⟶ₒ Y) : S.act 1 f = f := by ext; simp

lemma act_add (r : K) (f g : X ⟶ₒ Y) :
    S.act r (f + g) = S.act r f + S.act r g := Hom.comp_add ..

lemma add_act (r s : K) (f : X ⟶ₒ Y) :
    S.act (r + s) f = S.act r f + S.act s f := by ext; simp

@[simp] lemma act_neg (r : K) (f : X ⟶ₒ Y) : S.act r (-f) = -S.act r f := by ext; simp

lemma act_sub (r : K) (f g : X ⟶ₒ Y) :
    S.act r (f - g) = S.act r f - S.act r g := by
  rw [sub_eq_add_neg, act_add, act_neg, sub_eq_add_neg]

lemma mul_act (r s : K) (f : X ⟶ₒ Y) :
    S.act (r * s) f = S.act r (S.act s f) := by ext; simp

lemma act_sum {ι : Type*} (r : K) (s : Finset ι) (f : ι → X ⟶ₒ Y) :
    S.act r (∑ i ∈ s, f i) = ∑ i ∈ s, S.act r (f i) := by ext; simp

lemma sum_act {ι : Type*} (r : ι → K) (s : Finset ι) (f : X ⟶ₒ Y) :
    S.act (∑ i ∈ s, r i) f = ∑ i ∈ s, S.act (r i) f := by ext; simp

lemma act_id (X : C.Obj) (r : K) : S.act r X.id = S.map X r := rfl

lemma act_comp (r : K) (g : Y ⟶ₒ Z) (f : X ⟶ₒ Y) :
    S.act r g ∘ₒ f = S.act r (g ∘ₒ f) := rfl

lemma comp_act (r : K) (g : Y ⟶ₒ Z) (f : X ⟶ₒ Y) :
    g ∘ₒ S.act r f = S.act r (g ∘ₒ f) := by
  ext
  exact S.comm_apply g _ _

lemma comm_iso_apply (e : X ≅ₒ Y) (r : K) (x : X) :
    e (S.map X r x) = S.map Y r (e x) := S.comm_apply e.hom r x

lemma act_eq (r : K) (f : X ⟶ₒ Y) :
    S.act r f = f ∘ₒ S.map X r := (S.comm f r).symm

lemma act_end (r : K) (f : X.End) : S.act r f = S.map X r * f := rfl

lemma commute (r : K) (f : X.End) : Commute (S.map X r) f := (S.comm f r).symm

lemma stable (r : K) (U : X.Cut) :
    (S.map X r).Stable U := by
  apply Hom.map_le.mpr
  intro x hx
  change S.map X r (U.incl ⟨x,hx⟩) ∈ U
  rw [← S.comm_apply]
  exact U.incl_mem _

lemma map_mem (r : K) {U : X.Cut} {x} (hx : x ∈ U) : S.map X r x ∈ U :=
  (S.stable r U).mem hx

lemma map_pi {ι : Type} [Finite ι] (A : ι → C.Obj) (r : K) :
    S.map (C.pi A) r = Hom.piMap (fun i => S.map (A i) r) := by
  ext
  funext i
  exact S.comm_apply (eval A i) _ _

lemma map_prod (X Y : C.Obj) (r : K) :
    S.map (X ×ₒ Y) r = (S.map X r).prodMap (S.map Y r) := by
  apply Hom.ext
  intro x
  exact Prod.ext (S.comm_apply (fst X Y) _ _) (S.comm_apply (snd X Y) _ _)

@[implicit_reducible] def homModule (X Y : C.Obj) : Module K (X ⟶ₒ Y) where
  smul := S.act
  mul_smul := S.mul_act
  one_smul := S.one_act
  smul_zero := S.act_zero
  smul_add := S.act_add
  add_smul := S.add_act
  zero_smul := S.zero_act

lemma homModule_smul (r : K) (f : X ⟶ₒ Y) : letI := S.homModule X Y; r • f = S.act r f :=
  rfl

end

section
variable {K : Type*} [Ring K] (S : C.Scalars K)

@[simp] lemma neg_act (r : K) (f : X ⟶ₒ Y) :
    S.act (-r) f = -S.act r f := by ext; simp

lemma sub_act (r s : K) (f : X ⟶ₒ Y) :
    S.act (r - s) f = S.act r f - S.act s f := by rw [sub_eq_add_neg, add_act, neg_act, sub_eq_add_neg]

end

@[implicit_reducible] def endAlgebra {K : Type*} [CommSemiring K] (S : C.Scalars K)
    (X : C.Obj) : Algebra K X.End :=
  (S.map X).toAlgebra' (fun r x => S.commute r x)

end Scalars

section
variable {K : Type*} [Semiring K]

@[implicit_reducible] def Obj.pointModule (X : C.Obj) (ρ : K →+* X.End) : Module K X where
  smul r x := ρ r x
  mul_smul r s x := by change ρ (r * s) x = _; rw [map_mul]; rfl
  one_smul x := by change ρ 1 x = _; simp
  smul_add r x y := map_add (ρ r) x y
  smul_zero r := map_zero (ρ r)
  add_smul r s x := by change ρ (r + s) x = _; rw [map_add]; rfl
  zero_smul x := by change ρ 0 x = _; simp

namespace Scalars
variable (S : C.Scalars K)

abbrev pointModule (X : C.Obj) : Module K X := X.pointModule (S.map X)

lemma pointModule_smul (r : K) (x : X) : letI := S.pointModule X; r • x = S.map X r x :=
  rfl

def asLinear (f : X ⟶ₒ Y) : letI := S.pointModule X; letI := S.pointModule Y; X →ₗ[K] Y := by
  letI := S.pointModule X
  letI := S.pointModule Y
  exact ⟨f.toAdd, S.comm_apply f⟩

def asSubmodule (U : X.Cut) : letI := S.pointModule X; Submodule K X := by
  letI := S.pointModule X
  exact { U.sg with smul_mem' := fun r _ h => S.map_mem r h }

end Scalars
end

namespace Obj

lemma Hom.isUnit_iff_bijective (f : X.End) : IsUnit f ↔ Bijective f := by
  constructor
  · rintro ⟨u,rfl⟩
    have h : LeftInverse u.inv u.val := DFunLike.congr_fun u.inv_val
    have h' : RightInverse u.inv u.val := DFunLike.congr_fun u.val_inv
    exact ⟨h.injective, h'.surjective⟩
  · intro h
    let e : X ≅ₒ X := ⟨f,h⟩
    exact ⟨⟨f,e.symm.hom,Hom.ext e.apply_symm_apply,Hom.ext e.symm_apply_apply⟩,rfl⟩

lemma scalar_bijective {K : Type*} [Semiring K] (ρ : K →+* X.End)
    {r : K} (hr : IsUnit r) :
    Bijective (ρ r) :=
  (Hom.isUnit_iff_bijective _).mp (hr.map ρ)

lemma nsmul_bijective (ρ : ℚ →+* X.End) {n : ℕ} (hn : n ≠ 0) :
    Bijective (fun x : X => n • x) := by
  have h := scalar_bijective ρ (r := n) (isUnit_iff_ne_zero.mpr (by exact_mod_cast hn))
  rw [map_natCast] at h
  simpa only [← End.natCast_apply] using h

lemma rat_map_spec (ρ : ℚ →+* X.End) (q : ℚ) (x : X) :
    q.den • ρ q x = q.num • x := by
  have h := congrArg ρ (Rat.den_mul_eq_num q)
  rw [map_mul, map_natCast, map_intCast] at h
  simpa using DFunLike.congr_fun h x

lemma Hom.comm_rat (ρ : ℚ →+* X.End) (ρ' : ℚ →+* Y.End)
    (f : X ⟶ₒ Y) (q : ℚ) :
    f ∘ₒ ρ q = ρ' q ∘ₒ f := by
  ext x
  apply (nsmul_bijective ρ' (Rat.den_ne_zero q)).injective
  change q.den • f (ρ q x) = q.den • ρ' q (f x)
  rw [← map_nsmul, rat_map_spec, rat_map_spec, map_zsmul]

end Obj

namespace Scalars
variable {K : Type*} [Semiring K] (S : C.Scalars K)

lemma map_map_of_isUnit {r : K} (hr : IsUnit r) (U : X.Cut) :
    (S.map X r).map U = U := by
  apply le_antisymm (S.stable _ _)
  obtain ⟨r,rfl⟩ := hr
  intro x hx
  exact Hom.mem_map.mpr ⟨_, S.map_mem r.inv hx, by
    rw [← Hom.mul_apply, ← map_mul, r.val_inv, map_one, Hom.one_apply]⟩

instance : Subsingleton (C.Scalars ℚ) :=
  ⟨fun S T => Scalars.ext (fun X r => DFunLike.congr_fun
      (Subsingleton.elim (S.map X) (T.map X)) r)⟩

instance : Subsingleton (C.Scalars ℤ) :=
  ⟨fun S T => Scalars.ext (fun X r => DFunLike.congr_fun
      (Subsingleton.elim (S.map X) (T.map X)) r)⟩

lemma rational_of_charZero {L : Type*} [DivisionRing L] [CharZero L] (T : C.Scalars L) :
    C.Rational :=
  ⟨⟨T.restrict (Rat.castHom L)⟩⟩

end Scalars

/-- A ring where positive naturals are units receives the rationals. -/
lemma rat_ringHom_nonempty {R : Type*} [Ring R]
    (h : ∀ n : ℕ, n ≠ 0 → IsUnit (n : R)) :
    Nonempty (ℚ →+* R) := by
  have hc (n : ℕ) (hn : n ≠ 0) : IsUnit (n : Subring.center R) := by
    obtain ⟨u, hu⟩ := h n hn
    have h' : u.inv ∈ Subring.center R := Subring.mem_center_iff.mpr fun x => by
      have : Commute x (u : R) := hu.symm ▸ (Nat.cast_commute n x).symm
      exact this.units_inv_right
    refine isUnit_iff_exists_inv.mpr ⟨⟨u.inv,h'⟩, ?_⟩
    apply Subtype.ext
    rw [Subring.coe_mul, Subring.coe_natCast, ← hu]
    exact u.val_inv
  have hz (n : ℤ) (hn : n ≠ 0) : IsUnit (n : Subring.center R) := by
    cases n with
    | ofNat m =>
      have : m ≠ 0 := by rintro rfl; exact hn rfl
      simpa using hc m this
    | negSucc m => simpa using (hc m.succ (Nat.succ_ne_zero _)).neg
  have hh (n : nonZeroDivisors ℤ) :
      IsUnit (Int.castRingHom (Subring.center R) n) :=
    hz _ (nonZeroDivisors.ne_zero n.property)
  exact ⟨(Subring.center R).subtype.comp (IsLocalization.lift hh)⟩

namespace Rational

lemma intCast_bijective [C.Rational] (X : C.Obj) (z : ℤ) (hz : z ≠ 0) :
    Bijective (z : X.End) := by
  have h : IsUnit (z : ℚ) := isUnit_iff_ne_zero.mpr (by exact_mod_cast hz)
  simpa only [map_intCast] using scalar_bijective (C.rat.map X) h

lemma natCast_bijective [C.Rational] (X : C.Obj) (n : ℕ) (hn : n ≠ 0) :
    Bijective (n : X.End) := by
  have h : IsUnit (n : ℚ) := isUnit_iff_ne_zero.mpr (by exact_mod_cast hn)
  simpa only [map_natCast] using scalar_bijective (C.rat.map X) h

lemma zsmul_bijective [C.Rational] (X : C.Obj) (z : ℤ) (hz : z ≠ 0) :
    Bijective (fun x : X => z • x) := by
  simpa only [← End.intCast_apply] using intCast_bijective X z hz

lemma of_obj (h : ∀ X : C.Obj, Nonempty (ℚ →+* X.End)) : C.Rational :=
  ⟨⟨⟨fun X => (h X).some, fun f q => f.comm_rat _ _ q⟩⟩⟩

lemma nsmul_bijective [C.Rational] (X : C.Obj) (n : ℕ) (hn : n ≠ 0) :
    Bijective (fun x : X => n • x) :=
  Obj.nsmul_bijective (C.rat.map X) hn

lemma of_bijective (h : ∀ (X : C.Obj) (n : ℕ), n ≠ 0 → Bijective (fun x : X => n • x)) :
    C.Rational := by
  apply of_obj
  intro X
  apply rat_ringHom_nonempty
  intro n hn
  rw [Hom.isUnit_iff_bijective]
  simpa only [← End.natCast_apply] using h X n hn

lemma iff_bijective : C.Rational ↔
    ∀ (X : C.Obj) (n : ℕ), n ≠ 0 → Bijective (fun x : X => n • x) :=
  ⟨fun _ => nsmul_bijective, of_bijective⟩

lemma of_injective [C.Strict]
    (h : ∀ (X : C.Obj) (n : ℕ), n ≠ 0 → Injective (fun x : X => n • x)) :
    C.Rational := by
  apply of_obj
  intro X
  apply rat_ringHom_nonempty
  intro n hn
  rw [Hom.isUnit_iff_bijective]
  have hi : Injective (n : X.End) := by
    simpa only [← End.natCast_apply] using h X n hn
  refine ⟨hi, Hom.range_eq_top.mp (HeckeWeil.AR.eq_of_len_eq le_top ?_)⟩
  exact Hom.len_map_of_injective hi ⊤

lemma of_unit [C.Tensor] (ρ : ℚ →+* C.unit.End) :
    C.Rational :=
  ⟨⟨(KLin.ofUnit ρ).toScalars⟩⟩

lemma push [C.Tensor] [D.Tensor] [C.Rational] (F : AddFun C D) [F.Monoidal] :
    D.Rational :=
  of_unit ((klinLinkRing F.unitLink).comp (C.rat.map C.unit))

end Rational

namespace AddFun
variable (F : AddFun C D)

lemma linear_of_subsingleton {K : Type*} [Semiring K]
    (h : ∀ X : C.Obj, Subsingleton (K →+* (F.obj X).End))
    (S : C.Scalars K) (T : D.Scalars K) :
    F.Linear S T := by
  intro X r
  let l : F.Link X (F.obj X) := ⟨.refl _⟩
  have := h X
  ext x
  have he := DFunLike.congr_fun
    (Subsingleton.elim ((klinLinkRing l).comp (S.map X)) (T.map (F.obj X))) r
  rw [← he]
  exact (klin_link_formula l (S.map X r) x).symm

lemma linear_int : F.Linear C.int D.int :=
  F.linear_of_subsingleton (fun _ => inferInstance) _ _

lemma linear_rat [C.Rational] [D.Rational] :
    F.Linear C.rat D.rat :=
  F.linear_of_subsingleton (fun _ => inferInstance) _ _

end AddFun

def intKLin (C : Stage) [C.Tensor] : C.KLin ℤ where
  toScalars := C.int
  map_tens X Y r := (Y.tensRight.linear_int X r).symm

def ratKLin (C : Stage) [C.Tensor] [C.Rational] : C.KLin ℚ where
  toScalars := C.rat
  map_tens X Y r := (Y.tensRight.linear_rat X r).symm

namespace Obj
variable {ι κ : Type} {A : ι → C.Obj} {B : κ → C.Obj}

lemma Hom.map_pi_le_iff [Finite ι] [Finite κ] (f : C.pi A ⟶ₒ C.pi B)
    (U : ∀ j, (A j).Cut) (V : ∀ i, (B i).Cut) :
    f.map (Cut.pi U) ≤ Cut.pi V ↔ ∀ i j, (f.entry i j).map (U j) ≤ V i := by
  classical
  simp only [map_le, Cut.mem_pi]
  constructor
  · intro h i j x hx
    rw [entry_apply]
    refine h ?_ i
    intro k
    rcases eq_or_ne k j with rfl | h
    · simpa
    · simp [h]
  · intro h x hx i
    cases nonempty_fintype ι
    rw [← sum_entry_apply]
    exact sum_mem (fun j _ => h i j (hx j))

section
variable {K : Type*} [Semiring K]

lemma matrix_map_pi_le_iff [Finite ι] [Finite κ] (ρ : K →+* X.End)
    (M : Matrix κ ι K) (U : ι → X.Cut) (V : κ → X.Cut) :
    (X.matrix ρ M).map (Cut.pi U) ≤ Cut.pi V ↔ ∀ i j, (ρ (M i j)).map (U j) ≤ V i := by
  simp only [Hom.map_pi_le_iff, entry_matrix]

lemma matrixIso_map_pi [Fintype ι] [DecidableEq ι] (ρ : K →+* X.End)
    (M : (Matrix ι ι K)ˣ) (U : X.Cut) (hU : ∀ r, (ρ r).Stable U) :
    (X.matrixIso ρ M).hom.map (Cut.pi (fun _ => U)) = Cut.pi (fun _ => U) := by
  have h (N : (Matrix ι ι K)ˣ) :
      (X.matrixIso ρ N).hom.map (Cut.pi (fun _ => U)) ≤ Cut.pi (fun _ => U) := by
    rw [matrixIso_hom, matrix_map_pi_le_iff]
    exact fun _ _ => hU _
  apply le_antisymm (h M)
  intro x hx
  have hn := h M⁻¹
  rw [matrixIso_inv] at hn
  exact Hom.mem_map.mpr ⟨_, Hom.map_le.mp hn hx, Iso.apply_symm_apply _ x⟩

end

end Obj

namespace Scalars
variable {K : Type*} [Semiring K] (S : C.Scalars K)
variable {ι κ : Type}

lemma matrix_map_pi_le [Finite ι] [Finite κ]
    (M : Matrix κ ι K) (U : X.Cut) :
    (X.matrix (S.map X) M).map (Cut.pi (fun _ => U)) ≤ Cut.pi (fun _ => U) := by
  rw [matrix_map_pi_le_iff]
  exact fun _ _ => S.stable _ _

lemma matrixIso_map_pi [Fintype ι] [DecidableEq ι]
    (M : (Matrix ι ι K)ˣ) (U : X.Cut) :
    (X.matrixIso (S.map X) M).hom.map (Cut.pi (fun _ => U)) = Cut.pi (fun _ => U) :=
  Obj.matrixIso_map_pi _ _ _ (fun _ => S.stable _ _)

end Scalars
end OAI.NumberTheory.ShaFiniteness.Stage
