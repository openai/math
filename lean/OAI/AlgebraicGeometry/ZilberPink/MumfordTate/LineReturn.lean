module

public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.Subcritical
public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.WeightCondition
public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.CostBound

/-!
# Stable line reduction via single-point return
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open scoped Matrix.Norms.Elementwise

open ArithmeticOrbits

variable {i : FI} {X : AffineSystem i} {Z : Hall} {f : Pass Z X.H} {e : TensorExpr}

local notation "up" => GeneralLinearGroup.map (algebraMap ℤ_[2] ℚ_[2])

lemma WakePoint_W (g : X.Good) (r : WeightCondition X) (p : Tune.Spot Z)
    {v} (h : Whole (gammaOn X f e) v) :
    Int.cast ∘ v ∈ ((X.V.fiber (f.lift Z.zero)).eval e).W 0 := by
  rw [←pan_fiber]
  refine r _ Z.E (by infer_instance) (fun a => ?_) _ _ (fun σ => ?_)
  · rw [Pass.loc_lift]
    exact spot_values p _
  · let t := Z.via (x := Z.loc Z.zero) (y := Z.loc Z.zero) σ.toAlgHom.toRingHom
      (fun a => σ.commutes ⟨_,spot_values p a⟩)
    have a := up_action (gammaOn X f e (Z.moor _ _ t)) v
    rw [h, gammaOn_moor g] at a
    simp only [t, Pass.sendLift, pan_tr] at a
    erw [f.send_via] at a
    exact a.trans (funext fun _ => map_intCast ..)

lemma StableLine.pull {v} (h : StableLine X f e v) (g : X.Good) {Y : Hall} (l : Pass Y Z) :
    StableLine X (f.comp l) e v := by
  intro a
  obtain ⟨c,b⟩ := h (Z.moor _ _ (l.sendLift Y.zero Y.zero a))
  rw [gammaOn_moor g] at b
  rw [gammaOn_up g]
  change ∃ c, ((pan X.V e).tr _ _ ((f.comp l).sendLift _ _ a)).val *ᵥ _ = c • _
  rw [Pass.comp_sendLift]
  exact ⟨c,b⟩

-- as GroupDrop.Pebble
lemma cap_qbar {s : Z.Mark} (a : ∀ r, Z.loc s r ∈ algebraicClosure ℚ ℂ) :
    ∃ Y, Tune.Spot Y ∧ ∃ l : Pass Y Z, l.lift Y.zero = s := by
  let p := (Z.loc s).toRingHom.toRatAlgHom
  have al : p.range.IsAlgebraic := by
    rintro _ ⟨x,rfl⟩
    exact mem_algebraicClosure_iff.mp (a x)
  let K := al.toIntermediateField
  have t' : Algebra.FiniteType ℚ Z.A := Algebra.FiniteType.trans (S:=Z.E) (by infer_instance) (by infer_instance)
  have t : Algebra.FiniteType ℚ K :=
    Algebra.FiniteType.of_surjective p.rangeRestrict p.rangeRestrict_surjective
  have n : FiniteDimensional ℚ K := finite_of_finite_type_of_isJacobsonRing ..
  obtain ⟨Y,u,-,l,h⟩ := cap (s := s) n (fun r => ⟨r,rfl⟩)
  exact ⟨Y,u,l,h⟩

variable (X e) in
def LineReturn : Prop :=
  ∀ (Y : Hall) (l : Pass Y X.H), Tune.Spot Y → Complex.I ∈ Y.E → X.Here (l.lift Y.zero) →
    ∀ v, StableLine X l e v → JumpBound ((X.V.fiber (l.lift Y.zero)).eval e).F 0 (Int.cast ∘ v) →
      Whole (gammaOn X l e) v

lemma LineReturn.spark (d : LineReturn X e) (g : X.Good) (r : WeightCondition X)
    (he : Complex.I ∈ Z.E) : RigidLines X f e := by
  intro s here a v cord b
  obtain ⟨Y,u,l,rfl⟩ := cap_qbar a
  exact keeps_iff.mpr ⟨WakePoint_W g r u
    (d Y (f.comp l) u (l.le he) here v (cord.pull g l) b), b.1⟩

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
