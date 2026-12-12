import OAI.Geometry.ExoticSphere.VertexCharge.BandSuspension
import OAI.Geometry.Manifold.TorusGluing

/-!
Coordinates for phase and charge on a thickened torus record the action of its boundary
automorphisms.
-/

/-! Compact-support cohomology coordinates on the torus and torus band. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace VertexCharge
open OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc
open Set Function Filter TopologicalSpace _root_.Topology

open Manifold.Gluing Manifold.TorusGluing

abbrev TorusBand := (Circle × Circle) × Band

def torusBandPhaseClass : Hc TorusBand 1 ≃+ ℤ := bandSuspensionPhaseClass

def torusPhaseClass : Hc (Circle × Circle) 1 ≃+ (ℤ × ℤ) :=
  (angular (by decide)).symm.trans ((atPoint 1).prodCongr winding)

def torusChargeClass : Hc (Circle × Circle) 2 ≃+ ℤ :=
  (angular (by decide)).symm.trans
    ((AddEquiv.ofBijective (AddMonoidHom.fst _ _)
      ⟨(fun _ _ e => Prod.ext e (circle_vanish.allEq _ _)), fun z => ⟨(z, 0), rfl⟩⟩).trans winding)

lemma torusPhaseClass_angular (x : Hc Circle 0) (y : Hc Circle 1) :
    torusPhaseClass (angular (by decide) (x, y)) = (number x 1, winding y) := by
  rw [torusPhaseClass, AddEquiv.trans_apply, AddEquiv.symm_apply_apply]
  rfl

lemma torusPhaseClass_fst (x : Hc Circle 1) :
    torusPhaseClass (pull isProperMap_fst_of_compactSpace 1 x) = (winding x, 0) := by
  set z := pull (Y := Circle) (X := Circle × Circle) isProperMap_fst_of_compactSpace 1 x
  obtain ⟨⟨a, b⟩, e⟩ := (angular (by decide)).surjective z
  rw [← e, torusPhaseClass_angular]
  apply Prod.ext
  · dsimp
    rw [← string_angular a b, e]
    unfold z
    rw [pull_left_inv _ _ rfl]
  · dsimp
    rw [← slice_angular (by decide) a b, e]
    unfold z
    rw [← pull_comp, pull_const_one, map_zero]

lemma torusPhaseClass_snd (x : Hc Circle 1) :
    torusPhaseClass (pull isProperMap_snd_of_compactSpace 1 x) = (0, winding x) := by
  have e := torusPhaseClass_angular 0 x
  rw [angular_apply, map_zero, map_zero, zero_add] at e
  rw [e, map_zero]
  rfl

def torusPhase (a b : ℤ) (x : Circle × Circle) : Circle := x.1 ^ a * x.2 ^ b

lemma torusPhase_class (a b : ℤ) :
    IsPhase (torusPhase a b) (torusPhaseClass.symm (a, b)) := by
  have e : torusPhaseClass.symm (a, b) =
      a • pull isProperMap_fst_of_compactSpace 1 (winding.symm 1) +
      b • pull isProperMap_snd_of_compactSpace 1 (winding.symm 1) := by
    apply torusPhaseClass.injective
    rw [torusPhaseClass.apply_symm_apply, map_add, map_zsmul, map_zsmul,
        torusPhaseClass_fst, torusPhaseClass_snd, winding.apply_symm_apply]
    ext <;> simp
  rw [e]
  exact ((IsPhase.circle_id.pull isProperMap_fst_of_compactSpace).zpow a).mul
    ((IsPhase.circle_id.pull isProperMap_snd_of_compactSpace).zpow b)

def torusHomeomorph (P : TorusMatrix) : Circle × Circle ≃ₜ Circle × Circle :=
  P.diffeomorph.toHomeomorph

lemma torusPhaseClass_turn (P : TorusMatrix) (z : Hc (Circle × Circle) 1) :
    torusPhaseClass (pull (torusHomeomorph P).isProperMap 1 z) =
      (P.a * (torusPhaseClass z).1 + P.c * (torusPhaseClass z).2,
       P.b * (torusPhaseClass z).1 + P.d * (torusPhaseClass z).2) := by
  obtain ⟨⟨a, b⟩, rfl⟩ := torusPhaseClass.symm.surjective z
  rw [torusPhaseClass.apply_symm_apply]
  apply torusPhaseClass.eq_symm_apply.mp
  have e : torusPhase a b ∘ torusHomeomorph P =
      torusPhase (P.a*a + P.c*b) (P.b*a + P.d*b) := by
    rw [mul_comm P.a, mul_comm P.b, mul_comm P.c, mul_comm P.d]
    exact funext fun _ => TorusMatrix.zpow_mul_expand
  have h := (torusPhase_class a b).pull (torusHomeomorph P).isProperMap
  rw [e] at h
  exact h.uniq (torusPhase_class _ _)

private def quarter : (ℤ × ℤ) ≃+ (ℤ × ℤ) where
  toFun z := (z.2, -z.1)
  invFun z := (-z.2, z.1)
  map_add' := by intros; exact Prod.ext rfl (neg_add _ _)
  left_inv z := Prod.ext (neg_neg z.1) rfl
  right_inv z := Prod.ext rfl (neg_neg z.2)

def torusBandChargeClass : Hc TorusBand 2 ≃+ (ℤ × ℤ) :=
  (bandSuspension (by decide)).symm.trans (torusPhaseClass.trans quarter)

lemma torusBandChargeClass_bandSuspension (z : Hc (Circle × Circle) 1) :
    torusBandChargeClass (bandSuspension (by decide) z) = ((torusPhaseClass z).2,
        -(torusPhaseClass z).1) := by
  rw [torusBandChargeClass, AddEquiv.trans_apply, AddEquiv.symm_apply_apply]
  rfl

lemma turn_open (P : TorusMatrix) : IsOpenEmbedding P.act :=
  (torusHomeomorph P).isOpenEmbedding

lemma turn_push_eq (P : TorusMatrix) {n} (z : Hc (Circle × Circle) n) :
    push (turn_open P) n z = pull (torusHomeomorph P⁻¹).isProperMap n z :=
  (tr_eq_pull (torusHomeomorph P) z)

def columns (P : TorusMatrix) (z : ℤ × ℤ) : ℤ × ℤ :=
  (P.a*z.1 + P.b*z.2, P.c*z.1 + P.d*z.2)

variable {p : Band → Band}

lemma torusBandPhaseClass_turn (P : TorusMatrix) (hp : OrientedBandEmbedding p P.det)
    (z : Hc TorusBand 1) :
    torusBandPhaseClass (push ((turn_open P).prodMap hp.emb) 1 z) = P.det * torusBandPhaseClass z :=
  bandSuspensionPhaseClass_push (turn_open P) hp z

lemma torusBandChargeClass_turn (P : TorusMatrix) (hp : OrientedBandEmbedding p P.det)
    (z : Hc TorusBand 2) :
    torusBandChargeClass (push ((turn_open P).prodMap hp.emb) 2 z) =
      columns P (torusBandChargeClass z) := by
  obtain ⟨z, rfl⟩ := (bandSuspension (by decide)).surjective z
  rw [bandSuspension_push_orientedBandEmbedding (by decide) (turn_open P) hp,
      torusBandChargeClass_bandSuspension, torusBandChargeClass_bandSuspension,
      map_zsmul, turn_push_eq, torusPhaseClass_turn, columns]
  simp only [TorusMatrix.inv_a, TorusMatrix.inv_b, TorusMatrix.inv_c, TorusMatrix.inv_d,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have h : P.det * P.det = 1 := P.det_sq
  ext
  · dsimp
    linear_combination (-P.b * (torusPhaseClass z).1 + P.a * (torusPhaseClass z).2) * h
  · dsimp
    linear_combination (-P.d * (torusPhaseClass z).1 + P.c * (torusPhaseClass z).2) * h

lemma det_cases (P : TorusMatrix) : P.det = 1 ∨ P.det = -1 := by
  have e : (P.det-1)*(P.det+1) = 0 := by
    have h : P.det*P.det = 1 := P.det_sq
    linear_combination h
  rcases mul_eq_zero.mp e with h|h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

def normalMap (P : TorusMatrix) (w : Band) : Band :=
  ⟨P.det * w.val, by
    rcases det_cases P with h|h
    · rw [h, Int.cast_one, one_mul]
      exact w.property
    · rw [h, Int.cast_neg, Int.cast_one, neg_one_mul]
      constructor <;> linarith [w.property.1, w.property.2]⟩

lemma normalMap_orientedBandEmbedding (P : TorusMatrix) :
    OrientedBandEmbedding (normalMap P) P.det := by
  have c : Continuous (normalMap P) :=
    (continuous_const.mul continuous_subtype_val).subtype_mk _
  rcases det_cases P with h|h
  · rw [h]
    apply orientedBandEmbedding_pos c
    intro x y e
    change (P.det : ℝ)*x.val < P.det * y.val
    rw [h, Int.cast_one, one_mul, one_mul]
    exact e
  · rw [h]
    apply orientedBandEmbedding_neg c
    intro x y e
    change (P.det : ℝ)*y.val < P.det * x.val
    rw [h, Int.cast_neg, Int.cast_one, neg_one_mul, neg_one_mul]
    exact neg_lt_neg e

lemma torusBandChargeClass_form (P : TorusMatrix) {f : TorusBand → TorusBand}
    {hf : IsOpenEmbedding f}
    (he : ∀ q w, (f (q, w)).1 = P.act q ∧
      (f (q, w)).2.val = P.det * w.val) (z : Hc TorusBand 2) :
    torusBandChargeClass (push hf 2 z) = columns P (torusBandChargeClass z) := by
  have e : f = Prod.map P.act (normalMap P) :=
    funext fun ⟨q, w⟩ => Prod.ext (he q w).1 (Subtype.ext (he q w).2)
  subst f
  exact torusBandChargeClass_turn P (normalMap_orientedBandEmbedding P) z

end VertexCharge

end

end OAI.Geometry.ExoticSphere
