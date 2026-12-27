module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Division.Passport
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LatticeComplex
import Mathlib.Topology.Homotopy.Lifting

/-!
A logarithm over the scene.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Division
open BSD.Common CategoryTheory Set Filter Topology BSD.P2


open scoped BSD.Common.Analytic
open Propagation Module

variable {T : Tower} {G : GS ℚ} {ι : Type} [Fintype ι]
  {S U V : DivTable T} {D : Division T G} {b : Module.Basis ι ℤ G.betti}
  {σ : AlgebraicClosure ℚ →ₐ[ℚ] ℂ} {n : ℕ+}


structure Compass (D : Division T G) (C : Scene T) where
  log : C.D → G.LieOver ℂ
  cont : Continuous log
  exp : ∀ x, G.expOver ℂ (log x) = D.aim C.τ (C.π x)

variable {C : Scene T} [G.IsSemiAV]

lemma onto_exp (G : GS ℚ) [G.IsSemiAV] : Function.Surjective (G.expOver ℂ) :=
  G.surjective_expOver_complex

lemma phase_cont (n : ℕ+) : Continuous (phase G n) :=
  G.isLocalHomeomorph_expOver.continuous.comp (continuous_const_smul _)

lemma compass (D : Division T G) (C : Scene T) : Nonempty (Compass D C) := by
  have cov : IsCoveringMap (G.expOver ℂ) := by
    have q := G.isLocalHomeomorph_expOver.isOpenMap.isQuotientMap
      G.isLocalHomeomorph_expOver.continuous (onto_exp G)
    exact (q.isAddQuotientCoveringMap_of_isDiscrete_ker_addMonoidHom
      (isDiscrete_iff_discreteTopology.mpr
        (inferInstanceAs (DiscreteTopology G.betti)))).isCoveringMap
  let f : C(C.D, G.pts ℂ) := ⟨D.aim C.τ ∘ C.π,
    (continuous_target (Y:=G.space) D.f C.τ).comp C.cont⟩
  obtain ⟨v,hv⟩ := onto_exp G (f Classical.ofNonempty)
  obtain ⟨l,⟨-,e⟩,-⟩ := cov.existsUnique_continuousMap_lifts f _ v hv
  exact ⟨⟨l,l.continuous,congrFun e⟩⟩

lemma finite_ball (B : ℝ) : {x : G.betti | ‖x.val‖ ≤ B}.Finite := by
  have : DiscreteTopology G.betti.toAddSubgroup :=
    inferInstanceAs (DiscreteTopology G.betti)
  have hc : IsClosed (G.betti : Set (G.LieOver ℂ)) :=
    _root_.AddSubgroup.isClosed_of_discreteTopology (U:=G.betti.toAddSubgroup)
  simpa [Metric.closedBall] using
    (hc.isClosedEmbedding_subtypeVal.isCompact_preimage
      (isCompact_closedBall (0:G.LieOver ℂ) B)).finite_of_discrete

namespace Compass
variable (c : Compass D C)

lemma exists_step (g : C.moves) :
    ∃ w : G.betti, ∀ y, c.log (g.val y) = w.val + c.log y := by
  let f (y) : G.betti := ⟨c.log (g.val y) - c.log y, by
    rw [G.mem_betti,map_sub,c.exp,c.exp,C.π_move g.val g.prop, sub_self]⟩
  have h : Continuous f :=
    ((c.cont.comp (C.continuous_move _ g.prop)).sub c.cont).subtype_mk _
  have hl : IsLocallyConstant f := fun _ => (isOpen_discrete _).preimage h
  exact ⟨f Classical.ofNonempty,fun y => sub_eq_iff_eq_add.mp
    (congrArg Subtype.val (hl.apply_eq_of_preconnectedSpace y _))⟩

structure Size (c : Compass D C) (b : Module.Basis ι ℤ G.betti)
    (N : C.Mark U) (B : ℝ) (H : ℕ) : Prop where
  shift : ∀ l : C.Word, ∃ w : G.betti, (∀ y, c.log (C.act l y) = w.val + c.log y) ∧
    ∀ i, |b.equivFun w i| ≤ (l.length:ℤ)*H
  diff : ∀ a, ∀ x : G.betti, ‖x.val + c.log (N.d a 0)‖ ≤ B →
    ∀ i, |b.equivFun x i| ≤ H

lemma size (b : Module.Basis ι ℤ G.betti) (N : C.Mark U) (B : ℝ) :
    ∀ᶠ H : ℕ in atTop, c.Size b N B H := by
  choose w hw using c.exists_step
  have uniform (x : G.betti) : ∀ᶠ H : ℕ in atTop, ∀ i, |b.equivFun x i| ≤ (H:ℤ) :=
    eventually_all.mpr fun _ => tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [eventually_all.mpr (fun g => uniform (w g)),
    eventually_all.mpr fun a =>
      (finite_ball (G:=G) (B+‖c.log (N.d a 0)‖)).eventually_all.mpr (fun x _ => uniform x)]
    with H hh he
  constructor
  · intro l
    induction l with
    | nil => exact ⟨0,by simp⟩
    | cons g l ih =>
      obtain ⟨v,hv,h⟩ := ih
      refine ⟨w g + v,fun y => by rw [C.act_cons,hw,hv,← add_assoc]; rfl,fun i => ?_⟩
      rw [map_add, Pi.add_apply, List.length_cons,Nat.cast_succ, add_mul,one_mul,
        add_comm (_ * (H:ℤ))]
      exact (abs_add_le ..).trans (add_le_add (hh g i) (h i))
  · intro a x hx
    apply he a x
    rw [← add_sub_cancel_right x.val (c.log (N.d a 0))]
    exact (norm_sub_le ..).trans (add_le_add_left hx _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Division.Compass
