module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Probe
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.FRepExact
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

/-!
# Characterizing the coinvariant functor

An additive functor of finite Fℓ representations preserving surjections, with
both trivial and regular representations getting value of dimension one,
represents the coinvariant pairing. This will give top-degree duality.
-/

public section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.Probe

open Function FRep

variable {G : Type} [Group G] [Fintype G] {ℓ : ℕ} [Fact ℓ.Prime] (D : Probe G)

private lemma coinv (h : D.Right ℓ)
    (ht : Nat.card (D.obj (triv G ℓ)) = ℓ) (hr : Nat.card (D.obj (reg G ℓ)) = ℓ) :
    ∃ q : ∀ {M : FRep G}, Kill ℓ M → (M →+ D.obj M),
      (∀ {M : FRep G} (hm : Kill ℓ M), Surjective (q hm)) ∧
      (∀ {M N : FRep G} (hm : Kill ℓ M) (hn : Kill ℓ N)
        (f : M.Hom N) (x), D.map f (q hm x) = q hn (f.hom x)) ∧
      (∀ {M : FRep G} (hm : Kill ℓ M) (g : G) (x), q hm (M.act g x) = q hm x) := by
  classical

  obtain ⟨⟨u,hu⟩⟩ := isAddCyclic_of_prime_card hr
  let q {M : FRep G} (hm : Kill ℓ M) := (D.eval u).comp (sends hm)
  have surj {M : FRep G} (hm : Kill ℓ M) : Surjective (q hm) := by
    let := Fintype.ofFinite M
    intro v
    obtain ⟨y,rfl⟩ := D.decompose h hm v
    choose k hk using fun x => hu (y x)
    use ∑ x, k x • x
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_zsmul, ← hk, map_zsmul]
    rfl
  have nat {M N : FRep G} (hm : Kill ℓ M) (hn : Kill ℓ N) (f : M.Hom N) (x) :
      D.map f (q hm x) = q hn (f.hom x) := by
    change D.map f (D.map (send hm x) u) = D.map (send hn _) u
    rw [← AddMonoidHom.comp_apply, ← comp, comp_send _ _ hn]
  refine ⟨@q, surj, nat, ?_⟩
  have kt : Kill ℓ (triv G ℓ) := kill_of_module ℓ (ZMod ℓ)
  have kr : Kill ℓ (reg G ℓ) := reg_zfree.kill
  let d : reg G ℓ := Pi.single 1 1
  let aug := send kt (1 : ZMod ℓ)
  have ha : Surjective aug.hom := by
    intro x
    change ZMod ℓ at x
    use x.val • d
    rw [map_nsmul, show aug.hom d = (1 : ZMod ℓ) from send_unit _ _]
    exact show x.val • (1 : ZMod ℓ) = x by simp

  have := Finite.of_surjective _ (surj kr)
  have inj := ((Nat.bijective_iff_surjective_and_card _).mpr
    ⟨h kr kt aug ha, hr.trans ht.symm⟩).1
  intro M hm g x
  have e : q kr ((reg G ℓ).act g d) = q kr d := by
    apply inj
    rw [nat kr kt, nat kr kt, aug.comm]
    rfl
  rw [show x = (send hm x).hom d from (send_unit _ _).symm, ← Hom.comm,
    ← nat kr hm, ← nat kr hm, e]

theorem duality (h : D.Right ℓ)
    (ht : Nat.card (D.obj (triv G ℓ)) = ℓ) (hr : Nat.card (D.obj (reg G ℓ)) = ℓ)
    {M : FRep G} (hm : Kill ℓ M) :
    Bijective (fun f : M.Hom (triv G ℓ) => D.map f) := by
  obtain ⟨q,surj,nat,inv⟩ := D.coinv h ht hr
  have kt : Kill ℓ (triv G ℓ) := kill_of_module ℓ (ZMod ℓ)
  let e := AddEquiv.ofBijective (q kt)
    ((Nat.bijective_iff_surjective_and_card _).mpr
      ⟨surj kt, (Nat.card_zmod _).trans ht.symm⟩)
  constructor
  · intro f g hfg
    change D.map f = D.map g at hfg
    ext x
    apply e.injective
    change q kt _ = q kt _
    rw [← nat hm, ← nat hm, hfg]
  · intro ψ
    let f : M.Hom (triv G ℓ) := .mk
      (e.symm.toAddMonoidHom.comp (ψ.comp (q hm)))
      fun g x => congrArg (fun y => e.symm (ψ y)) (inv hm g x)

    use f
    ext x
    obtain ⟨x,rfl⟩ := surj hm x
    exact (nat hm kt f x).trans (e.apply_symm_apply _)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.Probe
