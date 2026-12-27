module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Loom.Twist
public import Mathlib.RingTheory.Filtration

/-! A Krull intersection argument for gluing lifts of idempotents. -/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry

namespace BSD.Common.Loom

open IsLocalRing

variable {R : Type} [CommRing R]

/-- In a module with arbitrary submodule of finite covolume,
the multiple by I of that submodule is closed. -/
lemma closed_multiple [IsLocalRing R] [IsNoetherianRing R] (I : Ideal R) (hi : I ≠ ⊤)
    {M : Type*} [AddCommGroup M] [Module R M] (L : Submodule R M)
    (ov : ∃ P : Submodule R M, P.FG ∧ L ⊔ P = ⊤)
    (x : M) (app : ∀ n : ℕ, ∃ y, x - y ∈ I • L ∧ y ∈ I^(n+1) • (⊤ : Submodule R M)) :
    x ∈ I • L := by
  obtain ⟨P,fp,lp⟩ := ov
  let q := (I • L).mkQ
  let N := P.map q
  have : Module.Finite R N := Module.Finite.iff_fg.mpr (fp.map q)
  have raw : (I • (⊤ : Submodule R M)).map q ≤ N := by
    rw [← lp,Submodule.smul_sup,Submodule.map_sup]
    refine sup_le (le_trans ?_ bot_le) (Submodule.map_mono Submodule.smul_le_right)
    rw [Submodule.map_le_iff_le_comap]
    exact (I • L).ker_mkQ.ge
  have each (n : ℕ) : q x ∈ I^n • N := by
    obtain ⟨y,eq,hy⟩ := app n
    have h : q x - q y = 0 := (map_sub q x y).symm.trans ((Submodule.Quotient.mk_eq_zero _).mpr eq)
    rw [sub_eq_zero.mp h]
    apply Submodule.smul_mono le_rfl raw
    rw [← Submodule.map_smul'',← mul_smul,← pow_succ]
    exact ⟨y,hy,rfl⟩
  let z : N := ⟨q x, Submodule.smul_le_right (each 0)⟩
  have : z ∈ (⊥ : Submodule R N) := by
    rw [← I.iInf_pow_smul_eq_bot_of_isLocalRing hi]
    exact (Submodule.mem_iInf _).mpr fun n => (Submodule.mem_smul_top_iff ..).mpr (each n)
  exact (Submodule.Quotient.mk_eq_zero _).mp (congrArg Subtype.val (show z = 0 from this))

open TensorProduct

variable {k : Type} [Field k] [Algebra R k]

variable [IsLocalRing R] [IsLocalHom (algebraMap R k)]

lemma Transfer.local_ker {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module k N]
    {u : M →ₛₗ[algebraMap R k] N} (h : Transfer u) (x : M) :
    u x = 0 ↔ x ∈ maximalIdeal R • (⊤ : Submodule R M) := by
  let F := ResidueField R
  let := (ResidueField.lift (algebraMap R k)).toAlgebra
  have : IsScalarTower R F k := .of_algebraMap_eq fun _ => rfl
  calc u x = 0 ↔ (1:k) ⊗ₜ[R] x = 0 := by rw [← h.1.eq_iff, extend_tmul, one_smul,map_zero]
       _ ↔ (1:k) ⊗ₜ[F] ((1:F) ⊗ₜ[R] x) = 0 := by
          rw [← (AlgebraTensorModule.cancelBaseChange R F k k M).injective.eq_iff,
             AlgebraTensorModule.cancelBaseChange_tmul, one_smul,map_zero]
       _ ↔ (1:F) ⊗ₜ[R] x = 0 := map_eq_zero_iff _ (Module.Flat.tensorProduct_mk_injective F _ k)
       _ ↔ _ := by
          rw [← Submodule.Quotient.mk_eq_zero,
              ← (quotTensorEquivQuotSMul M _).symm.injective.eq_iff,
              quotTensorEquivQuotSMul_symm_mk,map_zero]


section

variable {A B : Type} [CommRing A] [CommRing B]

/-- A Newton step. -/
def tight (x : A) : A := 3*x^2 - 2*x^3

lemma tight_fix {x : A} (h : IsIdempotentElem x) : tight x = x := by
  rw [tight, show 3 = 2 + (1:ℕ) from rfl, pow_succ x 2, pow_two,h,h]
  ring

def wind (x : A) : ℕ → A
  | 0 => x
  | n+1 => tight (wind x n)

lemma wind_map (u : A →+* B) (x : A) (n : ℕ) : u (wind x n) = wind (u x) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [wind,tight,ih,map_ofNat]

lemma wind_keep (u : A →+* B) (x : A) (h : IsIdempotentElem (u x)) (n : ℕ) :
    u (wind x n) = u x := by
  rw [wind_map]
  induction n with
  | zero => rfl
  | succ n ih => rw [wind,ih,tight_fix h]

lemma wind_deep (u : A →+* B) (x y : A) (h : IsIdempotentElem (u x)) (e : u x = u y)
    (n : ℕ) :
    wind x n - wind y n ∈ RingHom.ker u ^ (n+1) := by
  induction n with
  | zero =>
    rw [Nat.zero_add,pow_one]
    exact show u (x-y) = 0 by rw [map_sub,e,sub_self]
  | succ n ih =>
    let a := wind x n
    let b := wind y n
    have : tight a - tight b = (a-b) * (3*(a+b) - 2*(a*a+b*a+b*b)) := by unfold tight; ring
    rw [wind,wind,this,pow_succ]
    refine Ideal.mul_mem_mul ih ?_
    simp only [a,b,RingHom.mem_ker,map_sub,map_mul,map_ofNat,map_add,
      wind_keep u x h,wind_keep u y (e ▸ h), ← e,h.eq]
    ring

end


open Ctx

variable {X Y : Sch R}

omit [IsLocalRing R] in
lemma base_pull {S : Type} [CommRing S] (f : R →+* S) (u : Y ⟶ X) (x : X.Func) :
    Y.funcBc f (u.pullFun x) = (u.bc f).pullFun (X.funcBc f x) :=
  Sch.func_ext fun _ => by simp; rfl

omit [IsLocalRing R] in
lemma arm_link (G : Gate X) (i : Bool) (x : X.Func) :
    (G.link i).pullFun ((G.arm i).ι.pullFun x) = G.heart.ι.pullFun x :=
  Sch.func_ext fun _ => by simp; rfl

lemma affine_ker [X.Aff] :
    RingHom.ker (X.funcBc (algebraMap R k)) = (maximalIdeal R).map (algebraMap R X.Func) := by
  ext x
  have h := (transfer_func (X := X) (S := k)).local_ker x
  rw [Ideal.smul_top_eq_map] at h
  exact h

lemma tape [IsNoetherianRing R] (G : Gate X) (D : Shuttle G)
    (x : (X.bc (algebraMap R k)).Func) (hx : IsIdempotentElem x)
    (a : (i : Bool) → (G.arm i).obj.Func)
    (ha : ∀ i, (G.arm i).obj.funcBc (algebraMap R k) (a i) =
      ((G.arm i).ι.bc (algebraMap R k)).pullFun x) :
    ∃ y, X.funcBc (algebraMap R k) y = x := by
  let f := algebraMap R k
  let l (i : Bool) := (G.link i).pullFun.toLinearMap
  let V i := (G.arm i).obj.funcBc f
  let W := G.heart.obj.funcBc f
  have ei (i) : IsIdempotentElem (V i (a i)) := by unfold V; rw [ha]; exact hx.map _
  have bite (i) : W (l i (a i)) = (G.heart.ι.bc f).pullFun x :=
    (base_pull f (G.link i) _).trans (by rw [ha]; exact arm_link (G.bc f) i x)

  let m := maximalIdeal R
  let M (i) := (m • (⊤ : Submodule R (G.arm i).obj.Func)).map (l i)
  have swap :
      m • (LinearMap.range (l false) ⊔ LinearMap.range (l true)) = M false ⊔ M true := by
    simp only [M,Submodule.map_smul'',Submodule.map_top,Submodule.smul_sup]

  have ker i z : V i z = 0 ↔ z ∈ m • (⊤ : Submodule R (G.arm i).obj.Func) :=
    transfer_func.local_ker (k := k) z

  have fee : l false (a false) - l true (a true) ∈ M false ⊔ M true := by
    rw [← swap]
    apply closed_multiple m Ideal.IsPrime.ne_top' _ D.overflow
    intro n
    have bi (i) : l i (a i) - wind (l i (a i)) n ∈ M i := by
      refine ⟨a i - wind (a i) n, (ker ..).mp ?_, ?_⟩
      · rw [map_sub,wind_keep _ _ (ei i),sub_self]
      · rw [map_sub]
        congr 1
        exact wind_map (G.link i).pullFun.toRingHom (a i) n
    refine ⟨wind (l false (a false)) n - wind (l true (a true)) n, ?_, ?_⟩
    · rw [swap,sub_sub_sub_comm]
      exact Submodule.sub_mem _ (Submodule.mem_sup_left (bi _)) (Submodule.mem_sup_right (bi _))
    · rw [Ideal.smul_top_eq_map,Ideal.map_pow, ← affine_ker (k := k)]
      exact wind_deep W _ _ (by rw [bite]; exact hx.map _) (by rw [bite,bite]) n

  obtain ⟨_,⟨b,hb,rfl⟩,_,⟨c,hc,rfl⟩,d⟩ := Submodule.mem_sup.mp fee
  obtain ⟨y,e,d⟩ := G.glue_func (a false - b) (a true + c) (by
    change l _ _ = l _ _
    rw [map_sub,map_add]; exact sub_eq_iff_eq_add.mp (by rw [sub_sub,d,sub_sub_cancel]))
  refine ⟨y,(G.bc f).joint_func fun i => (base_pull f (G.arm i).ι _).symm.trans ?_⟩
  cases i
  · rw [e,map_sub,(ker ..).mpr hb,sub_zero,ha]; rfl
  · rw [d,map_add,(ker ..).mpr hc,add_zero,ha]; rfl

end BSD.Common.Loom

end OAI.NumberTheory.BirchSwinnertonDyer
