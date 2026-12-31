module

public import OAI.GroupTheory.Langlands.GC.DM
public import OAI.GroupTheory.Langlands.GC.GMod.Low
import OAI.GroupTheory.Langlands.GC.Four
import OAI.GroupTheory.Langlands.GC.Inflation

/-!
# Archimedean Euler count
-/

public section

namespace OAI.GroupTheory.Langlands.GC

theorem Cx.card_one (C : Cx) :
    Nat.card (C.H 1) * Nat.card (C.X 0) =
      Nat.card (C.H 0) * Nat.card (C.cycles 1) := by
  let f := (C.d 0).codRestrict (C.cycles 1) (fun _ ↦ C.d_d ..)
  have e : Function.Exact f (C.π 1) :=
    fun x ↦ ((C.π_eq_zero 1 x).trans (C.mem_boundaries_succ 0 _)).trans
      ⟨fun ⟨y,h⟩ ↦ ⟨y,Subtype.ext h⟩,
        fun ⟨y,h⟩ ↦ ⟨y,congrArg Subtype.val h⟩⟩
  have k : f.ker = C.cycles 0 := AddSubgroup.ext fun _ ↦
    ⟨fun h ↦ congrArg Subtype.val (show f _ = 0 from h),fun h ↦ Subtype.ext h⟩
  have i : Function.Injective (C.π 0) := (injective_iff_map_eq_zero _).mpr fun x h ↦
    Subtype.ext ((C.mem_boundaries_zero x.val).mp ((C.π_eq_zero 0 x).mp h))
  rw [card_exact e,card_fiber f,k,
    Nat.card_eq_of_bijective _ ⟨i,C.π_surjective 0⟩,
    card_range_surj (C.π_surjective 1),mul_comm,mul_assoc]

variable {G : Type} [Group G] [TopologicalSpace G] {p : ℕ} {D : GMod G}

namespace DM

open NumberTheory.Langlands

variable (X : DM p D)

private theorem exists_dual [NeZero p] :
    ∃ u : D →+ QZ, Nondegenerate (post u X.e.mul) := by
  obtain ⟨n,hn⟩ := X.hB.killed
  obtain ⟨z,hz,g⟩ := X.d.good (dvd_refl (p^n))
  obtain ⟨u,hu⟩ := divisible_QZ.exists_apply z (QZ.frac (p^n))
    (by rw [hz,QZ.nsmul_frac])
  have k (x y) (h : u (X.e.mul x y) = 0) : X.e.mul x y = 0 := by
    obtain ⟨i,hi⟩ := g (X.e.mul x y) (by rw [← map_nsmul,hn,map_zero])
    rw [← hi,map_zsmul,hu,← addOrderOf_dvd_iff_zsmul_eq_zero,
      QZ.addOrderOf_frac _ (NeZero.ne _)] at h
    rwa [← hi,← addOrderOf_dvd_iff_zsmul_eq_zero,hz]
  exact ⟨u,fun x h ↦ X.dual.left x (fun y ↦ k _ _ (h y)),
    fun y h ↦ X.dual.right y (fun x ↦ k _ _ (h x))⟩

theorem card_ker [NeZero p] (f : X.A →+ X.A) (g : X.B →+ X.B)
    (a : ∀ x y, X.e.mul (f x) y = X.e.mul x (g y)) :
    Nat.card f.ker = Nat.card g.ker := by
  obtain ⟨u,h⟩ := X.exists_dual
  have h' := AD.card (f := f) (g := g) (fun x y ↦ congrArg u (a x y)) h.left h.right
  have e := X.card
  rw [card_fiber f,card_fiber g,h'] at e
  exact mul_right_cancel₀ Nat.card_pos.ne' e

variable [IsTopologicalGroup G]

theorem euler_complex [Subsingleton G] :
    Nat.card (X.A.H 1) * Nat.card X.A ^ 2 =
      Nat.card (X.A.H 0) * Nat.card (X.B.H 0) := by
  have h (A : GMod G) : Nat.card (A.H 0) = Nat.card A := by
    rw [Nat.card_congr A.h0Equiv.toEquiv]
    exact Nat.card_eq_of_bijective Subtype.val ⟨Subtype.val_injective,
      fun x ↦ ⟨⟨x,fun g ↦ (Subsingleton.elim g 1).symm ▸ A.act_one x⟩,rfl⟩⟩
  have z (x : X.A.H 1) : x = 0 :=
    (X.A.eq_zero_iff_evalH1 (fun g ↦ by rw [Subsingleton.elim g 1]; exact X.A.act_one) x).mpr
      (by rintro g; obtain rfl : g = 1 := Subsingleton.elim ..; exact X.A.evalH1_one _)
  have : Unique (X.A.H 1) := ⟨⟨0⟩,z⟩
  rw [Nat.card_unique,one_mul,sq,h,h,X.card]

variable (c : G) (hc : c ≠ 1) (cc : c*c = 1) (all : ∀ g, g = 1 ∨ g = c)
  [DiscreteTopology G]

include hc cc all

private theorem cycles_card (A : GMod G) :
    Nat.card (A.cx.cycles 1) = Nat.card ((AddMonoidHom.id A) + A.ρ c).ker := by
  classical
  let eval (x : A.cx.cycles 1) : (AddMonoidHom.id A + A.ρ c).ker :=
    ⟨A.eval1 x.val c,show A.eval1 x.val c + A.ρ c (A.eval1 x.val c) = 0 by
      rw [← (A.d1_zero _).mp x.2,cc, GMod.eval1_one x.2]⟩
  refine Nat.card_eq_of_bijective eval ⟨?_,?_⟩
  · intro x y e
    refine Subtype.ext (A.eval1_inj (funext fun g ↦ ?_))
    rcases all g with rfl | rfl
    · rw [GMod.eval1_one x.2, GMod.eval1_one y.2]
    · exact congrArg Subtype.val e
  · rintro ⟨x,hx⟩
    let f (g : G) := if g = 1 then (0 : A) else x
    have h1 : f 1 = 0 := ite_eq_left rfl
    have h2 : f c = x := ite_eq_right hc
    have hf : A.Z1 f := by
      intro g h
      rcases all g with rfl|rfl
      · rw [one_mul,h1,A.act_one,zero_add]
      rcases all h with rfl|rfl
      · rw [mul_one,h1,map_zero,add_zero]
      · rw [cc,h1,h2]
        symm
        exact hx
    exact ⟨⟨A.mk1 f continuous_of_discreteTopology,(A.d_mk1 ..).mpr hf⟩,
      Subtype.ext ((congrFun (A.eval1_mk1 f continuous_of_discreteTopology) _).trans h2)⟩

theorem euler_real [NeZero p] (neg : ∀ z, D.ρ c z = -z) :
    Nat.card (X.A.H 1) * Nat.card X.A =
      Nat.card (X.A.H 0) * Nat.card (X.B.H 0) := by
  have h : (AddMonoidHom.id X.B - X.B.ρ c).ker = X.B.invariants := by
    ext y
    change y - X.B.ρ c y = 0 ↔ _
    rw [sub_eq_zero]
    refine ⟨fun e g ↦ ?_,fun e ↦ (e c).symm⟩
    rcases all g with rfl|rfl
    · exact X.B.act_one y
    · exact e.symm
  have k : Nat.card (X.A.cx.X 0) = Nat.card X.A :=
    Nat.card_eq_of_bijective X.A.eval0 ⟨X.A.eval0_inj,fun x ↦ ⟨_,X.A.eval0_mk0 x⟩⟩
  rw [← k,Cx.card_one,cycles_card c hc cc all,X.card_ker _ (AddMonoidHom.id X.B - X.B.ρ c),
    h,Nat.card_congr X.B.h0Equiv.toEquiv]
  intro x y
  have e := X.e.comm c x (X.B.ρ c y)
  rw [← X.B.act_mul,cc,X.B.act_one,neg] at e
  change X.e.mul (x + X.A.ρ c x) y = X.e.mul x (y - X.B.ρ c y)
  rw [map_add, AddMonoidHom.add_apply, e, map_sub, sub_eq_add_neg]

end DM

end OAI.GroupTheory.Langlands.GC
