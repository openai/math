module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Current.CurrentTrack
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Current.CurrentFlag
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Fertile

/-!
# The auxiliary Hodge vector
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo

open Common.TruncPath Plate Plate.Sing Ad.Door VHS Filter _root_.Topology Topology Matrix

open CategoryTheory

noncomputable section

namespace Current

variable {L : Latch} {n : ℕ} {t : Tip L.U} {X : QP L.R} {d : X ⟶ X}
  (J : Current n t d)

open scoped Common.Analytic

abbrev push {Z : Type} [TopologicalSpace Z]
    (K : Type) [Field K] [CharZero K] (x : Betti Z ℚ) :=
  bCoeff Z (Rat.castHom K).toAddMonoidHom x

private def Mark (n : ℕ) (d : X ⟶ X) (w : X.Woven)
    (r : L.R →+* ℂ) (f : L.G → Track r) : Prop :=
  ∃ x : X.B r ℚ, x ≠ 0 ∧ d.B r ℚ x = -x ∧
    (∃ u ∈ ((X.scene r).dRF n).hIm, (X.scene r).per u = push ℂ x) ∧
    ∀ g, cycl₂ g.val ^ n • w.tread L.webBase ℚ_[2] (f g) (push ℚ_[2] x) = push ℚ_[2] x

private theorem bud_of_mark (a : Arc t.base L.one) (S : Seed L t a J.ι)
    (hF : S.F = J.F)
    (hg : S.auxGal = J.R.comp (L.atAux t a))
    (h : Mark n d J.woven L.auxiliary L.auxiliaryGal) :
    Bud S := by
  obtain ⟨x,hx,anti,⟨u,hu,e⟩,ha⟩ := h
  let v := (J.basis ℚ a).coord x
  have he : (J.basis ℚ a).eval v = x := (J.basis ℚ a).of_anti anti
  have he' (K : Type) [Field K] [CharZero K] :
      (J.basis K a).eval (fun i ↦ (v i : K)) = push K x := by
    calc
      _ = push K ((J.basis ℚ a).eval v) :=
        (J.eval_coeff a (Rat.castHom K).toAddMonoidHom v).symm
      _ = _ := by rw [he]
  refine ⟨v,?_,?_, .of_forall (fun g ↦ ?_)⟩
  · intro hv
    exact hx (he.symm.trans (by rw [hv,map_zero]))
  · rw [hF,J.mem_eval,add_zero]
    exact ⟨u,hu,e.trans (he' ℂ).symm⟩
  · apply (J.basis ℚ_[2] a).injective
    rw [hg, MonoidHom.comp_apply, J.atAux, he']
    exact ha g

variable {K : Type} [CommRing K]

/-- The gift in an auxiliary fiber. -/
@[expose] def Gift (n : ℕ) {Y : QP K} (d : Y ⟶ Y) (b : K →+* Qbar) : Prop :=
  ∃ x : Y.B (arch b) ℚ, x ≠ 0 ∧ d.B (arch b) ℚ x = -x ∧
    (∃ u ∈ ((Y.scene (arch b)).dRF n).hIm, (Y.scene (arch b)).per u = push ℂ x) ∧
    ∀ g ∈ fixer b, cycl₂ g ^ n • Y.gact b ℚ_[2] g (push ℚ_[2] x) = push ℚ_[2] x


theorem bud (a : Arc t.base L.one) (S : Seed L t a J.ι)
    (hF : S.F = J.F)
    (hg : S.auxGal = J.R.comp (L.atAux t a))
    (gift : Gift n (d.bc L.aux) L.K.val.toRingHom) :
    Bud S := by
  suffices ∀ (r) (e : Trail.qb.comp L.auxiliaryAlg = r),
      Mark n d J.woven r (Trail.pointHom L.auxiliaryAlg e L.G L.auxiliary_fix)
    from J.bud_of_mark a S hF hg (this _ L.auxiliary_eq)
  rintro _ rfl
  obtain ⟨x,hx,anti,hte,ha⟩ := gift
  refine ⟨x,hx,anti,hte,?_⟩
  intro g
  have hf : ∀ y, g.val (L.K.val.toRingHom y) = L.K.val.toRingHom y := g.property
  exact (congrArg (fun z ↦ cycl₂ g.val ^ n • z) (J.woven.tread_point_bc
    L.webBase ℚ_[2] L.aux L.K.val.toRingHom g.val hf (push ℚ_[2] x))).trans
    (ha g.val ((mem_fixer ..).mpr (RingHom.ext hf)))

end Current
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo
