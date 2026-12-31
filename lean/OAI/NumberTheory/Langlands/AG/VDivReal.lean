module

public import OAI.NumberTheory.Langlands.AG.Effective
public import OAI.NumberTheory.Langlands.AG.RealCoeff

/-!
# Real coefficients on equivariant Picard and vertical groups
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open CategoryTheory
open scoped TensorProduct

variable {k : Type} [CommRing k] {X Y Z : Space k} {G : GD X} {H : GD Y} {I : GD Z}

variable {t : Parameter G} {u : Parameter H} {v : Parameter I}
  {f : X ⟶ Y} {g : Y ⟶ Z}

abbrev EPicR (G : GD X) := RealCoeff (EPic G)
abbrev VDivR (t : Parameter G) := RealCoeff (VDiv t)

namespace EPicR

def cls (L : ELine G) : EPicR G := RealCoeff.of L.cls

def pull (a : GD.Map G H f) : EPicR H →ₗ[ℝ] EPicR G :=
  RealCoeff.map (EPic.pull a)

@[simp] lemma pull_of (a : GD.Map G H f) (x) :
    pull a (RealCoeff.of x) = RealCoeff.of (EPic.pull a x) :=
  RealCoeff.map_of _ _

@[simp] lemma pull_cls (a : GD.Map G H f) (L) :
    pull a (cls L) = cls (L.pull a) := pull_of ..

lemma pull_comp (a : GD.Map G H f) (b : GD.Map H I g) (x) :
    pull (a.trans b) x = pull a (pull b x) :=
  DFunLike.congr_fun
    (show pull (a.trans b) = (pull a).comp (pull b) from
      RealCoeff.ext (by simp [EPic.pull_comp])) x

@[simp] lemma pull_id (x : EPicR G) : pull (GD.refl G) x = x :=
  DFunLike.congr_fun
    (show pull (GD.refl G) = .id from RealCoeff.ext (by simp)) x

end EPicR

namespace VDivR

def cls : VDivR t →ₗ[ℝ] EPicR G := RealCoeff.map VDiv.cls

def scalar (t : Parameter G) : VDivR t := RealCoeff.of (VDiv.scalar t)

def pull (a : GD.Map G H f) (h : t.Away u f) : VDivR u →ₗ[ℝ] VDivR t :=
  RealCoeff.map (VDiv.pull a h)

@[simp] lemma pull_of (a : GD.Map G H f) (h : t.Away u f) (x) :
    pull a h (RealCoeff.of x) = RealCoeff.of (VDiv.pull a h x) :=
  RealCoeff.map_of _ _

@[simp] lemma cls_of (x : VDiv t) : cls (RealCoeff.of x) = RealCoeff.of (VDiv.cls x) :=
  RealCoeff.map_of _ _

@[simp] lemma cls_scalar : cls (scalar t) = 0 := by simp [scalar]

lemma cls_pull (a : GD.Map G H f) (h : t.Away u f) (x) :
    cls (pull a h x) = EPicR.pull a (cls x) :=
  DFunLike.congr_fun
    (show cls.comp (pull a h) = (EPicR.pull a).comp cls from
      RealCoeff.ext (by simp [VDiv.cls_pull])) x

lemma pull_comp (a : GD.Map G H f) (h : t.Away u f) (b : GD.Map H I g)
    (j : u.Away v g) (x) :
    pull (a.trans b) (h.comp j) x = pull a h (pull b j x) :=
  DFunLike.congr_fun
    (show pull (a.trans b) (h.comp j) = (pull a h).comp (pull b j) from
      RealCoeff.ext (by simp [VDiv.pull_comp a h b j])) x

@[simp] lemma pull_id (h : t.Away t (𝟙 _)) (x : VDivR t) : pull (GD.refl G) h x = x :=
  DFunLike.congr_fun
    (show pull (GD.refl G) h = .id from RealCoeff.ext (by simp)) x

lemma pull_scalar (a : GD.Map G H f) (h : t.Away u f) (m : ℕ)
    (h' : ∀ ⦃A⦄ (x : X A), u.val (f.app x) = t.val x ^ m) :
    pull a h (scalar u) = m • scalar t := by
  rw [scalar,pull_of,VDiv.pull_scalar a h m h',map_nsmul,scalar]

/-- Rational effective -/
def Eff (x : VDivR t) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ a : VDiv t, a.Effective ∧ n • x = RealCoeff.of a

/-- Support (only intended for Eff and dense fiber) -/
def supp (x : VDivR t) : Set X.Pt :=
  {p | ∃ n : ℕ, 0 < n ∧ ∃ a : VDiv t,
    a.Effective ∧ n • x = RealCoeff.of a ∧ p ∈ a.supp}

/-- Real effective -/
inductive Effective : VDivR t → Prop
  | eff {x} : Eff x → Effective x
  | add {x y} : Effective x → Effective y → Effective (x+y)
  | smul {x} {r : ℝ} : Effective x → 0 ≤ r → Effective (r • x)

variable {x y : VDivR t}

lemma eff_of {a : VDiv t} (ha : a.Effective) : Eff (RealCoeff.of a) :=
  ⟨1,one_pos,a,ha,one_smul _ _⟩

lemma eff_zero : Eff (0 : VDivR t) := by simpa using eff_of (VDiv.effective_zero (t := t))

lemma eff_scalar (t : Parameter G) : Eff (scalar t) := eff_of (VDiv.effective_scalar t)

lemma Eff.rational : Eff x → RealCoeff.Rational x :=
  fun ⟨n,hn,a,_,h⟩ => ⟨n,hn,a,h⟩

lemma Eff.add : Eff x → Eff y → Eff (x+y) := by
  rintro ⟨n,hn,a,ha,h⟩ ⟨m,hm,b,hb,j⟩
  refine ⟨m*n,mul_pos hm hn,m • a + n • b,(ha.nsmul _).add (hb.nsmul _),?_⟩
  rw [smul_add,mul_smul,h,mul_comm,mul_smul,j,map_add,map_nsmul,map_nsmul]

lemma Eff.smul {q : ℚ} : Eff x → 0 ≤ q → Eff (q • x) := by
  rintro ⟨n,hn,a,ha,h⟩ hq
  refine ⟨q.den*n,mul_pos q.den_pos hn,q.num.toNat • a,ha.nsmul _,?_⟩
  have he : (q.num.toNat : ℚ) = q.num := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)
  rw [mul_smul, smul_comm n q, ← Nat.cast_smul_eq_nsmul ℚ, ← mul_smul, Rat.den_mul_eq_num,
    h, ← he,Nat.cast_smul_eq_nsmul,map_nsmul]

lemma Eff.pull (a : GD.Map G H f) (h : t.Away u f) {z} : Eff z → Eff (pull a h z) :=
  fun ⟨n,i,b,j,k⟩ => ⟨n,i,_,j.pull a h,by rw [← map_nsmul,k,pull_of]⟩

lemma Eff.effective (h : Eff x) : Effective x := .eff h

lemma effective_zero : Effective (0 : VDivR t) := eff_zero.effective

lemma Effective.pull (a : GD.Map G H f) (h : t.Away u f) {z} (hz : Effective z) :
    Effective (pull a h z) := by
  induction hz with
  | eff i => exact .eff (i.pull a h)
  | add _ _ i j => rw [map_add]; exact .add i j
  | smul _ i j => rw [map_smul]; exact .smul j i

end VDivR
end OAI.NumberTheory.Langlands.AG
