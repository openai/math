module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.ClockGF
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var.Semilinear
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Real
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.BAPI
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var.Mobile

/-!
# Lefschetz for clock
-/



noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var

open CategoryTheory NumberTheory.Langlands.AG Space Filter

set_option autoImplicit false

attribute [local instance] etaleCohomology

public theorem clockLefschetz [ProperBC] [SemilinearLefschetz] : ClockLefschetz where
  formula {p l} _ _ h {k} _ _ _ {Z} _ f hs hp {Ω} _ _ _ {n} hn {x} hx := by
    let X : Var k := ⟨Over.mk f,hs,hp⟩
    have sq := pb.isPullback f x
    let v : X.Vertex (geoPt x) := ⟨_,_,_,sq⟩
    let Y : Var Ω := ⟨Over.mk (pb.snd f x),(X.base_ok sq).1,(X.base_ok sq).2⟩
    have prime : ¬ p ∣ l := fun d =>
      h ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp d).symm
    have hl : (l : k) ≠ 0 := mt (CharP.cast_eq_zero_iff k p l).mp prime
    have : NeZero (l : Ω) := ⟨mt (CharP.cast_eq_zero_iff Ω p l).mp prime⟩
    have inv : InvertibleOn (spec k) l := .onSpec hl.isUnit
    let σ := (gFrob Ω p n).toRingHom
    let g : Y.obj.left ⟶ Y.obj.left := hx.clock.spin f
    have law := SemilinearLefschetz.formula l p n (Nat.pos_of_ne_zero hn) σ
      (gFrob_apply_pow p n) Y g rfl
    let e : hx.clock.Fixed f ≃ Y.Semifixed σ g := {
      toFun t := ⟨t.pt.x,rfl,t.step.w.symm⟩
      invFun t := ⟨t.1 ≫ pb.fst f x, by
        change _ ≫ f = x
        have h₁ : t.1 ≫ pb.snd f x = 𝟙 _ := t.2.1
        erw [Category.assoc,sq.w,← Category.assoc,h₁]
        rfl, by
        exact congrArg (· ≫ pb.fst f x) t.2.2.symm⟩
      left_inv _ := rfl
      right_inv t := Subtype.ext (sq.hom_ext rfl t.2.1.symm)
    }
    intro A
    have := law.finite
    refine ⟨Finite.of_equiv _ e.symm, ?_⟩
    intro s hsub
    rw [Nat.card_congr e, ← law.trace s (fun i h => by
      have : Subsingleton ((X.system l i).pt (geoPt x)).Q := hsub i h
      exact (v.identification l i inv).symm.injective.subsingleton)]
    refine Finset.sum_congr rfl fun i _ => congrArg (_ * ·) ?_
    exact Matches.trace (e := v.identification l i inv)
      (v.identification_pass l i inv v hx.step g rfl rfl)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var
