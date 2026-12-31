module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.EtaleAPI
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Bridge.RZProof
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Bridge.TubeBeam
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Generic
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.AtPrime
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann.Acyclic

/-!
# The crystalline proper-stalk calculation
-/

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Bridge

open CategoryTheory
open Period (Inte)

variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [CharZero Ω]
  (x : Inte p →+* Ω) (n d : ℕ)

lemma pure_mod [IsAlgClosed Ω] (m : ℕ) (hm : m ≠ 0) (i : ℕ) :
    Function.Bijective (fun z : Riemann.H x.range i ↦ m • z) := by
  obtain ⟨f,h⟩ := generic_lift p x
  let := f.toAlgebra
  have e : (integers p).toSubring.map f = x.range :=
    SetLike.ext fun _ ↦
      ⟨by rintro ⟨a,k,rfl⟩; exact ⟨⟨a,k⟩,(h _).symm⟩,
       by rintro ⟨a,rfl⟩; exact ⟨a.val,a.property,h a⟩⟩
  have r : Riemann.Round x.range i m := e ▸
    (show Riemann.Round ((integers p).toSubring.map f) i m from Riemann.acyclic _ hm)
  exact ⟨fun _ _ he ↦ sub_eq_zero.mp (r.inj _ (by rw [smul_sub]; exact sub_eq_zero.mpr he)),r.surj⟩

omit [CharZero Ω] in
lemma root_surj : Function.Surjective (coeff x (root _)) :=
  RingHom.rangeRestrict_surjective x

lemma root_iso : IsIso (place x (root _)) := by
  obtain ⟨f,h⟩ := generic_lift p x
  have i : Function.Injective (coeff x (root _)) := fun _ _ e ↦
    Subtype.ext (f.injective ((h _).trans ((congrArg Subtype.val e).trans (h _).symm)))
  let g := RingEquiv.ofBijective _ ⟨i,root_surj x⟩
  exact ⟨sp g.symm.toRingHom,
    congrArg sp (show g.toRingHom.comp g.symm.toRingHom = RingHom.id _ from
      RingHom.ext g.apply_symm_apply),
    congrArg sp (show g.symm.toRingHom.comp g.toRingHom = RingHom.id _ from
      RingHom.ext g.symm_apply_apply)⟩

lemma roots {K : Type} [Field K] [IsAlgClosed K] (V : ValuationSubring K)
    (a : V) : ∃ b : V, b ^ p = a := by
  have hp := (Fact.out : p.Prime).pos
  obtain ⟨b,e⟩ := IsAlgClosed.exists_pow_nat_eq a.val hp
  suffices b ∈ V from ⟨⟨b,this⟩,Subtype.ext e⟩
  rcases V.mem_or_inv_mem b with h|h
  · exact h
  by_cases z : b = 0
  · exact z.symm ▸ zero_mem _
  have : b = a.val * b⁻¹ ^ (p-1) := by
    rw [← e, inv_pow, ← div_eq_mul_inv, eq_div_iff (pow_ne_zero _ z),
      ← pow_succ', Nat.sub_add_cancel hp]
  rw [this]
  exact mul_mem a.property (pow_mem h _)

variable (c : Period.Prism p)

local notation "O" => Period.coeff p
local notation "s" => (p : ℤ_[p]) ^ n

lemma flower_qi (D : Patch x.range)
    (v : ∀ a b : D.val, a ∣ b ∨ b ∣ a)
    (r : ∀ a : D.val, ∃ b, b ^ p = a) :
    (flower O x s d ((c.crystal n).bud d) D).sprout.QI := by
  obtain ⟨W,_,g,t,e,h⟩ := c.atVal (coeff x D) v
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) r n
  have eq : flower O x s d ((c.crystal n).bud d) D = h.bud d :=
    (c.crystal n).bud_push (coeff x D) (fun _ ↦ rfl) d h g
      (fun _ ↦ rfl) (DFunLike.congr_fun e) rfl
  rw [eq]
  exact h.sprout_qi d

variable [IsAlgClosed Ω]
include c

lemma crystal_dk :
    (live O x (Inf.coeff s d)).dk.QI := by
  have hn : p ^ n ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  refine box_dk _ _ _ _ (fun d ↦ gr_dk _ _ _ _ ((c.crystal n).bud d)
    (residue_dk _ _ _ _ hn (Nat.cast_pow ..).symm (pure_mod x _ hn)) ?_
    (fun V m ↦ flower_qi _ _ _ _ _ (fun a b ↦ ValuationRing.dvd_total (R := V) a b) (roots V)))
  refine flower_qi _ _ _ _ _ ?_ ?_
  · intro a b
    obtain ⟨a,rfl⟩ := root_surj x a
    obtain ⟨b,rfl⟩ := root_surj x b
    exact (ValuationRing.dvd_total (R := integers p) a b).imp (map_dvd _) (map_dvd _)
  · intro a
    obtain ⟨a,rfl⟩ := root_surj x a
    obtain ⟨b,rfl⟩ := roots (p := p) (integers p) a
    exact ⟨_,(map_pow (coeff x (root _)) b p).symm⟩

variable [Concrete]

lemma crystal_sprout :
    (sprout x (((Inf.coeff s d).extend.pull (sp O)).derived zariski)).QI := by
  let A := (Inf.coeff s d).extend.pull (sp O)
  have := root_iso x
  have t : (sprout x A).QI :=
    (watch_dk O x _ (crystal_dk x n d c)).comp
      (Cx.Hom.qi_of_bijective _ (A.res_bijective (place x (root _)) (u := 𝟙 _) rfl))
  have := integers_local p
  apply (local_at (A.local_unit zariski)).of_comp'
  rw [arrow_sprout x (A.unit zariski)]
  exact (unit x A).total.comp t

omit c

public theorem crystalLocal (r : Reached) : CrystalLocal p := by
  intro c n d C f h q
  let A := (Inf.coeff ((p : ℤ_[p])^n) d).extend.pull (sp O)
  refine local_bridge r (B := A.derived zariski) f h (A.descent_derived zariski) ?_
  intro Ω _ _ _ x
  exact (crystal_sprout x n d c).comp q

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Bridge
