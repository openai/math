module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.HasQ
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Red
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

/-! The modular function field. -/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF

open Auto UpperHalfPlane CongruenceSubgroup
open scoped LaurentSeries MatrixGroups

@[expose] public section

lemma mem_gamma {N : ℕ} (γ : SL(2,ℤ)) : γ ∈ Γ(N) ↔ red N γ = 1 := by
  rw [Gamma_mem',← GL2.sl_injective.eq_iff,map_one]
  rfl

namespace Mer

def Invariance (f : Mer) (N : ℕ) :=
  ∀ γ ∈ Γ(N), slash (GQ.int γ) f = f

structure IsModular (f : Mer) : Prop where
  level : ∃ N : ℕ, 0 < N ∧ Invariance f N
  growth_int (γ : SL(2,ℤ)) : (slash (GQ.int γ) f).Growth

variable {f g : Mer} {M N : ℕ}

namespace Invariance

lemma mono (h : f.Invariance N) (e : N ∣ M) : f.Invariance M := by
  intro γ hγ
  apply h
  rw [mem_gamma,← cast_red e,(mem_gamma _).mp hγ,map_one]

lemma slash (h : f.Invariance N) (γ : SL(2,ℤ)) :
    (slash (GQ.int γ) f).Invariance N := by
  intro a ha
  have m := h _ ((Gamma_normal N).conj_mem a ha γ)
  calc
    _ = Mer.slash (GQ.int γ) (Mer.slash (GQ.int (γ*a*γ⁻¹)) f) := by
      rw [← slash_mul, ← slash_mul, ← map_mul,← map_mul,
          inv_mul_cancel_right]
    _ = _ := by rw [m]


lemma same (h : f.Invariance N) {γ δ : SL(2,ℤ)} (e : red N γ = red N δ) :
    Mer.slash (GQ.int γ) f = Mer.slash (GQ.int δ) f := by
  have k := h (γ*δ⁻¹) (by rw [mem_gamma]; simp [e])
  rw [show γ = γ*δ⁻¹*δ from (inv_mul_cancel_right ..).symm,map_mul,slash_mul,k]

lemma period (h : f.Invariance N) : f.Period N := by
  have e : GQ.upper N = GQ.int (ModularGroup.T ^ (N:ℤ)) := by
    ext i j
    rw [GQ.int_apply,ModularGroup.coe_T_zpow]
    fin_cases i <;> fin_cases j <;> simp
  rw [Period,e]
  apply h
  simpa only [Int.natAbs_natCast] using ModularGroup_T_pow_mem_Gamma N N dvd_rfl

lemma add (h : f.Invariance N) (k : g.Invariance N) : (f+g).Invariance N :=
  fun γ e ↦ by rw [map_add,h γ e,k γ e]
lemma mul (h : f.Invariance N) (k : g.Invariance N) : (f*g).Invariance N :=
  fun γ e ↦ by rw [map_mul,h γ e,k γ e]
lemma inv (h : f.Invariance N) : (f⁻¹).Invariance N :=
  fun γ e ↦ by rw [map_inv₀,h γ e]

end Invariance

lemma invariance_const (c : ℂ) : Invariance (algebraMap ℂ Mer c) N :=
  fun _ _ ↦ AlgEquiv.commutes _ _

namespace IsModular

lemma growth (h : f.IsModular) : f.Growth := by
  simpa [slash_one] using h.growth_int 1


lemma both (h : f.IsModular) (k : g.IsModular) :
    ∃ N : ℕ, 0 < N ∧ f.Invariance N ∧ g.Invariance N := by
  obtain ⟨N,n,x⟩ := h.level
  obtain ⟨M,m,y⟩ := k.level
  exact ⟨N*M,Nat.mul_pos n m,x.mono (dvd_mul_right ..),y.mono (dvd_mul_left ..)⟩

lemma q_slash (h : f.IsModular) (l : f.Invariance N) (n : 0 < N) (γ : SL(2,ℤ)) :
    ∃ s, (slash (GQ.int γ) f).HasQ N s :=
  (h.growth_int γ).exists_q n (l.slash γ).period

lemma add (h : f.IsModular) (k : g.IsModular) : (f+g).IsModular := by
  obtain ⟨N,n,x,y⟩ := h.both k
  refine ⟨⟨N,n,x.add y⟩,fun γ ↦ ?_⟩
  rw [map_add]
  exact ((h.q_slash x n γ).choose_spec.add (k.q_slash y n γ).choose_spec).growth

lemma mul (h : f.IsModular) (k : g.IsModular) : (f*g).IsModular := by
  obtain ⟨N,n,x,y⟩ := h.both k
  refine ⟨⟨N,n,x.mul y⟩,fun γ ↦ ?_⟩
  rw [map_mul]
  exact ((h.q_slash x n γ).choose_spec.mul (k.q_slash y n γ).choose_spec).growth

lemma inv (h : f.IsModular) : (f⁻¹).IsModular := by
  obtain ⟨N,n,x⟩ := h.level
  refine ⟨⟨N,n,x.inv⟩,fun γ ↦ ?_⟩
  rw [map_inv₀]
  exact (h.q_slash x n γ).choose_spec.inv.growth


open OnePoint in
lemma growth_slash (h : f.IsModular) (a : GQ) : (slash a f).Growth := by
  obtain ⟨γ,e⟩ := GQ.exists_int (a • (∞ : OnePoint ℚ))
  rw [← mul_inv_cancel_left (GQ.int γ) a,slash_mul]
  apply (h.growth_int γ).slash
  rw [← GQ.smul_infty_eq,mul_smul,← e, inv_smul_smul]

lemma slash (h : f.IsModular) (a : GQ) : (slash a f).IsModular := by
  refine ⟨?_,fun γ ↦ by rw [← slash_mul]; exact h.growth_slash _⟩
  obtain ⟨N,n,x⟩ := h.level
  have : NeZero N := ⟨n.ne'⟩
  obtain ⟨M,m,k⟩ := exists_Gamma_le_conj a.gl N
  refine ⟨M,Nat.pos_of_ne_zero m,fun γ hγ ↦ ?_⟩
  obtain ⟨δ,hδ,e⟩ := k γ hγ
  have q : GQ.int δ = a * GQ.int γ * a⁻¹ := by
    apply GQ.toGL_injective
    rw [map_mul,map_mul,map_inv]
    exact e
  rw [← slash_mul,← inv_mul_cancel_right (a*GQ.int γ) a,← q,slash_mul,x δ hδ]

end IsModular

lemma isModular_const (c : ℂ) : IsModular (algebraMap ℂ Mer c) where
  level := ⟨1,by decide,invariance_const _⟩
  growth_int γ := by
    rw [AlgEquiv.commutes]
    exact (q_const (by decide : 0 < 1) c).growth

end Mer
end


private def core : IntermediateField ℂ Mer where
  carrier := {f | f.IsModular}
  add_mem' := Mer.IsModular.add
  mul_mem' := Mer.IsModular.mul
  algebraMap_mem' := Mer.isModular_const
  inv_mem' _ := Mer.IsModular.inv

public def F : Type := core

namespace F
public section

@[no_expose] instance : Field F := inferInstanceAs (Field core)
@[no_expose] instance : Algebra ℂ F := inferInstanceAs (Algebra ℂ core)

def mer : F →ₐ[ℂ] Mer := core.val

lemma modular (f : F) : f.mer.IsModular := (f : core).property


instance : CharZero F := charZero_of_injective_algebraMap (algebraMap ℂ _).injective
instance : CharZero Mer := charZero_of_injective_algebraMap (algebraMap ℂ _).injective

def mk (f : Mer) (h : f.IsModular) : F := (⟨f,h⟩ : core)
@[simp] lemma mer_mk (f : Mer) (h) : mer (mk f h) = f := by rfl

@[ext] lemma ext {f g : F} (h : f.mer = g.mer) : f = g := mer.injective h

private def transfer (a : GQ) (f : F) : F := mk _ (f.modular.slash a)
private lemma raw (a : GQ) (f : F) : mer (transfer a f) = Mer.slash a f.mer := by rfl

def slash (a : GQ) : F ≃ₐ[ℂ] F where
  toFun := transfer a
  invFun := transfer a⁻¹
  left_inv _ := ext (by rw [raw,raw,← Mer.slash_mul,mul_inv_cancel,Mer.slash_one])
  right_inv _ := ext (by rw [raw,raw,← Mer.slash_mul,inv_mul_cancel,Mer.slash_one])
  map_mul' _ _ := ext (by simp [raw])
  map_add' _ _ := ext (by simp [raw])
  commutes' _ := ext (by simp [raw])

@[simp] lemma mer_slash (a : GQ) (f : F) : mer (slash a f) = Mer.slash a f.mer := by rfl

lemma slash_one (f : F) : slash 1 f = f := ext (by rw [mer_slash,Mer.slash_one])
lemma slash_mul (a b : GQ) (f : F) :
    slash (a*b) f = slash b (slash a f) := ext (by simp [Mer.slash_mul])
lemma slash_symm (a : GQ) (f : F) : (slash a).symm f = slash a⁻¹ f := by rfl


lemma slash_scalar (a : ℚˣ) (f : F) : slash (GQ.scalar a) f = f := ext (by
  rw [mer_slash,Mer.slash_scalar])

variable {f g : F} {M N : ℕ}

@[expose] def Level (f : F) (N : ℕ) :=
  ∀ γ ∈ Γ(N), slash (GQ.int γ) f = f

lemma level_iff : f.Level N ↔ f.mer.Invariance N :=
  forall_congr' fun _ ↦ forall_congr' fun _ ↦ by rw [← mer_slash]; exact mer.injective.eq_iff.symm

lemma level (f : F) : ∃ N : ℕ, 0 < N ∧ f.Level N := by
  simpa only [level_iff] using f.modular.level

lemma level_const (c : ℂ) : Level (algebraMap ℂ F c) N := fun _ _ ↦ AlgEquiv.commutes _ _

namespace Level

lemma mono (h : f.Level N) (e : N ∣ M) : f.Level M := level_iff.mpr ((level_iff.mp h).mono e)

lemma period (h : f.Level N) : f.mer.Period N := (level_iff.mp h).period

lemma same (h : f.Level N) {γ δ : SL(2,ℤ)} (e : red N γ = red N δ) :
    slash (GQ.int γ) f = slash (GQ.int δ) f :=
  ext (by simp [(level_iff.mp h).same e])

lemma slash (h : f.Level N) (γ : SL(2,ℤ)) :
    (slash (GQ.int γ) f).Level N := level_iff.mpr (by
  rw [mer_slash]; exact (level_iff.mp h).slash γ)


lemma add (h : f.Level N) (k : g.Level N) : (f+g).Level N :=
  fun γ e ↦ by rw [map_add,h γ e,k γ e]
lemma mul (h : f.Level N) (k : g.Level N) : (f*g).Level N :=
  fun γ e ↦ by rw [map_mul,h γ e,k γ e]
lemma inv (h : f.Level N) : (f⁻¹).Level N := fun γ e ↦ by rw [map_inv₀,h γ e]

end Level

@[expose] def levelField (N : ℕ) : IntermediateField ℂ F where
  carrier := {f | f.Level N}
  add_mem' := Level.add
  mul_mem' := Level.mul
  inv_mem' _ := Level.inv
  algebraMap_mem' := level_const

lemma mem_levelField : f ∈ levelField N ↔ f.Level N := Iff.rfl

lemma orbit_finite (f : F) : (Set.range fun γ ↦ slash (GQ.int γ) f).Finite := by
  obtain ⟨N,n,h⟩ := f.level
  have : NeZero N := ⟨n.ne'⟩
  let T (g : GL2 (ZMod N)) := slash (GQ.int (Function.invFun (red N) g)) f
  refine (Set.finite_range T).subset ?_
  rintro _ ⟨γ,rfl⟩
  exact ⟨red N γ,h.same (Function.invFun_eq (by exact ⟨γ,rfl⟩))⟩

@[expose] def Hol (f : F) := f.mer.Hol
lemma Hol.slash (h : f.Hol) (a : GQ) : (slash a f).Hol := by
  rw [Hol,mer_slash]; exact Mer.Hol.slash h a

@[expose] def holRing : Subalgebra ℂ F := Mer.holRing.comap mer
lemma mem_holRing : f ∈ holRing ↔ f.Hol := Iff.rfl


lemma hol_const (c : ℂ) : Hol (algebraMap ℂ F c) := holRing.algebraMap_mem c
lemma Hol.add (h : f.Hol) (k : g.Hol) : (f+g).Hol := holRing.add_mem h k
lemma Hol.mul (h : f.Hol) (k : g.Hol) : (f*g).Hol := holRing.mul_mem h k

@[expose] def eval (z : ℍ) : holRing →ₐ[ℂ] ℂ :=
  (Mer.eval z).comp ((mer.comp holRing.val).codRestrict _ (fun f ↦ f.property))

lemma eval_apply (z : ℍ) (f : holRing) : eval z f = mer f.val z := by rfl

open scoped Classical in
/-- q expansion, or junk at a bad width. -/
def qexp (N : ℕ) (f : F) : ℂ⸨X⸩ :=
  if h : ∃ s, f.mer.HasQ N s then h.choose else 0

lemma qexp_spec (n : 0 < N) (p : f.mer.Period N) : f.mer.HasQ N (qexp N f) := by
  have h := f.modular.growth.exists_q n p
  rw [qexp,_root_.dite_eq_left h]
  exact h.choose_spec

lemma qexp_eq {s} (h : f.mer.HasQ N s) : qexp N f = s :=
  (qexp_spec h.pos h.period).unique h

lemma Level.hasQ (h : f.Level N) (n : 0 < N) : f.mer.HasQ N (qexp N f) :=
  qexp_spec n h.period

variable (N) [NeZero N]

private lemma good (x : levelField N) : (mer x.val).HasQ N (qexp N x.val) :=
  (mem_levelField.mp x.property).hasQ (NeZero.pos N)


def qmap : levelField N →ₐ[ℂ] ℂ⸨X⸩ where
  toFun x := qexp N x.val
  map_zero' := qexp_eq (by
    change (mer 0).HasQ N _
    rw [map_zero]; exact Mer.q_zero (NeZero.pos N))
  map_one' := qexp_eq (by
    change (mer 1).HasQ N _
    rw [map_one]; exact Mer.q_one (NeZero.pos N))
  map_add' x y := qexp_eq (by
    change (mer (x.val+y.val)).HasQ N _
    rw [map_add]; exact (good N x).add (good N y))
  map_mul' x y := qexp_eq (by
    change (mer (x.val*y.val)).HasQ N _
    rw [map_mul]; exact (good N x).mul (good N y))
  commutes' a := qexp_eq (by
    change (mer (algebraMap ℂ F a)).HasQ N _
    rw [AlgHom.commutes]; exact Mer.q_const (NeZero.pos N) a)

lemma qmap_apply (x : levelField N) : qmap N x = qexp N x.val := by rfl

end
end F
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF
