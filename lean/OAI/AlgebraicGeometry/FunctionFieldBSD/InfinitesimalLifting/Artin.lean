module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Extract
import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.GraphLift
import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.StepFactor

/-! # Products on Artin lifts. -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Lift

open SFT

lemma exists_plus [AGp.RigidTheory] {k B : Type} [Field k] [CommRing B] [IsLocalRing B]
    [IsArtinianRing B] {G : AGp (Sp k)} (av : G.AbVar)
    {ρ : B →+* k} (hρ : Function.Surjective ρ) {Y : SchFT B} [IsProper Y.π] [Smooth Y.π]
    (c : Cart (Sp.map ρ) G.alg Y) :
    ∃ n, IsPlus G c n := by
  induction hl : Module.length B B using WellFoundedLT.induction generalizing B with
  | ind l ih =>
    by_cases hi : Injective ρ
    · have : IsIso (CommRingCat.ofHom ρ) := (ConcreteCategory.isIso_iff_bijective _).mpr ⟨hi,hρ⟩
      have : IsIso (Sp.map ρ) := inferInstanceAs (IsIso (Spec.map (CommRingCat.ofHom ρ)))
      exact liftAcrossIso (c.prod c) c G.addHom
    obtain ⟨A,_,_,_,s,p,_,ep,hp⟩ := Step.factor ρ hρ hi (RingHom.id k) surjective_id
    have eq : Sp.map s.r ≫ Sp.map s.q = Sp.map ρ := by rw [← Sp.map_comp,hp]; exact congrArg _ ep
    let X := Y.baseChange (Sp.map s.q)
    let b : Cart _ X Y := Y.cart _
    obtain ⟨a,e⟩ := factorCart eq c b
    have : IsProper X.π := MorphismProperty.of_isPullback (P := @IsProper) b.pb inferInstance
    have : Smooth X.π := MorphismProperty.of_isPullback (P := @Smooth) b.pb inferInstance
    obtain ⟨m,hm⟩ := ih _ (s.length_lt.trans_eq hl) s.residue a rfl
    obtain ⟨n,hn⟩ := Cb.lift_m (Jac.of_local s.surj) b m (Prob.graphLift b a m av hm)
    refine ⟨n,?_⟩
    unfold IsPlus Cart.Comm
    rw [← compProd e e, ← e]
    exact (Cart.Comm.trans hm hn).eq

end OAI.AlgebraicGeometry.FunctionFieldBSD.Lift
