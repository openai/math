module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Probe
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Finite level trace expansion

Exact additive functors from modules of a finite group are retracts of sums
of the forgetful functor. Thus traces with an operator are expressible
uniformly in terms of character values.
-/

public section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Elle

section

/-- Over Z/ℓ^k a summand of a finite free module is finite free. -/
private lemma free_split {ℓ k : ℕ} [Fact ℓ.Prime] (hk : 0 < k)
    {B V : Type*} [AddCommGroup B] [AddCommGroup V]
    (hb : ZFree (ℓ^k) B)
    {I : Type} [Fintype I]
    (i : I → V →+ B) (p : I → B →+ V)
    (h : ∀ v, ∑ a, p a (i a v) = v) :
    ZFree (ℓ^k) V := by

  have : Fact (1 < ℓ^k) :=
    ⟨one_lt_pow₀ (Fact.out : ℓ.Prime).one_lt hk.ne'⟩
  have : IsLocalRing (ZMod (ℓ^k)) :=
    .of_surjective' (PadicInt.toZModPow k) (ZMod.ringHom_surjective _)
  have kill : Kill (ℓ^k) V := fun x => by
    rw [← h x, Finset.smul_sum]
    apply Finset.sum_eq_zero
    intro a _
    rw [← map_nsmul, hb.kill, map_zero]
  let := kill.module
  obtain ⟨_,_,_⟩ := hb
  let f := (AddMonoidHom.pi i).toZModLinearMap (ℓ^k)
  let g := AddMonoidHom.toZModLinearMap (ℓ^k)
    ({ toFun := fun b : I → B => ∑ a, p a (b a)
       map_zero' := by simp
       map_add' := by simp [Finset.sum_add_distrib] } : (I → B) →+ V)
  have := Module.Finite.of_surjective g (fun v => ⟨fun a => i a v, h v⟩)
  have := Module.Flat.of_retract f g (LinearMap.ext h)
  exact ⟨kill.module, inferInstance, Module.free_of_flat_of_isLocalRing⟩

end

namespace Probe

open FRep


variable {G : Type} [Group G] [Fintype G] (D : Probe G)
variable {n : ℕ} [NeZero n]

/-- Identity decomposition through forgetful functor. -/
private theorem split_nat (h : D.Good n) :
    ∃ (I : Type) (_ : Fintype I)
      (p : ∀ {A : FRep G}, Kill n A → I → (D.obj A →+ A)) (y : I → D.obj (reg G n)),
      (∀ {A : FRep G} (ha : Kill n A) (v : D.obj A),
        ∑ i, D.map (send ha (p ha i v)) (y i) = v) ∧
      ∀ {A B : FRep G} (ha : Kill n A) (hb : Kill n B)
        (f : A.Hom B) (v : D.obj A) (i), p hb i (D.map f v) = f.hom (p ha i v) := by
  obtain ⟨I,hI,x,hx⟩ := D.represent h
  let lift {A : FRep G} (ha : Kill n A) :=
    (AddEquiv.ofBijective _ (hx A ha)).symm
  let p {A : FRep G} (ha : Kill n A) (i : I) : D.obj A →+ A :=
    (Hom.eval i).comp (lift ha).toAddMonoidHom
  have hl {A : FRep G} (ha : Kill n A) (v) : D.map (lift ha v) x = v :=
    (lift ha).symm_apply_apply v
  let := Fintype.ofFinite I
  obtain ⟨y,hy⟩ := D.decompose h.surj hI x
  refine ⟨I, inferInstance, @p, y, ?_, ?_⟩

  · intro A ha v
    apply Eq.trans _ (hl ha v)
    rw [hy, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← AddMonoidHom.comp_apply, ← comp, comp_send _ _ ha]
    rfl
  · intro A B ha hb f v i
    have e : lift hb (D.map f v) = f.comp (lift ha v) := by
      apply (hx B hb).1
      change D.map _ x = D.map _ x
      rw [hl hb, comp, AddMonoidHom.comp_apply, hl ha]
    exact congrArg (Hom.eval i) e

theorem free_of_good (h : D.Good n) {ℓ k : ℕ} [Fact ℓ.Prime] (hk : 0 < k) (d : ℓ^k ∣ n)
    {A : FRep G} (ha : ZFree (ℓ^k) A) : ZFree (ℓ^k) (D.obj A) := by
  have kill := ha.kill.of_dvd d
  obtain ⟨I,_,p,y,id,-⟩ := D.split_nat h
  exact free_split hk ha (p kill) (fun i => (D.eval (y i)).comp (sends kill)) (id kill)


theorem expansion (h : D.Good n) (ℓ : ℕ) [Fact ℓ.Prime] :
    ∃ c : G → ℤ, ∀ {k : ℕ}, 0 < k → ℓ^k ∣ n → ∀ (A : FRep G), ZFree (ℓ^k) A →
      ∀ (f : A.Hom A),
      ztr (ℓ^k) ((D.map f).comp (D.phi A)) =
        ∑ g, (c g : ZMod (ℓ^k)) * ztr (ℓ^k) (f.hom.comp (A.act g)) := by
  obtain ⟨I,_,p,y,id,nat⟩ := D.split_nat h
  have hr : Kill n (reg G n) := reg_zfree.kill
  let r i := p hr i (D.phi _ (y i))
  use fun g => ∑ i, ((r i g).val : ℤ)
  intro k hk d A ha f
  have hD := D.free_of_good h hk d ha
  have ka := ha.kill.of_dvd d
  let T := (D.map f).comp (D.phi A)
  let q i := T.comp ((D.eval (y i)).comp (sends ka))
  have sum : T = ∑ i, (q i).comp (p ka i) := by
    ext v
    simp only [AddMonoidHom.finsetSum_apply]
    exact (congrArg T (id ka v)).symm.trans (map_sum _ _ _)
  change ztr _ T = _
  rw [sum, map_sum]
  simp only [Int.cast_sum, Int.cast_natCast, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_

  have e : (p ka i).comp (q i) =
      ∑ g, (r i g).val • (f.hom.comp (A.act g)) := by
    ext x
    change p ka i (D.map f (D.phi A (D.map (send ka x) (y i)))) = _
    rw [nat ka ka, D.comm, nat hr ka, send_eq, map_sum]
    simp [r]
  rw [ztr_comp_comm hD ha, e]
  simp

end Probe
end OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
