module
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Lift.Model
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Edge
import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Read

public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11.Lift

open AG CategoryTheory C11EC

variable {X : Space KB} {ι : Type} [Fintype ι] [DecidableEq ι]
  (P : Spot X) {x : X ⟶ M} {n : ℕ} (r : Powers n)

theorem turned (edge : P.Edge x)
    (h : edge.spot.LFrame (2 • theta) (edge.spot.y.comap (kum 1)))
    {U : Bundle X ι} (A : Embed U) {e} (he : P.Frame U e) :
    ∃ e', P.Frame (U.twist (-((curveL n).pull x))) e' ∧
    (∃ C : Matrix (r.twist x A).α A.α edge.spot.A,
      P.readMat e' 1 (r.twist x A).j = C.map edge.map.φ * P.readMat e 1 A.j) ∧
    ∃ D : Matrix A.α (r.twist x A).α KB,
      P.readMat e 1 A.j = D.map (algebraMap KB P.A) * P.readMat e' 1 (r.twist x A).j := by
  let t := edge.spot.y.comap (r.s r.i)
  have ht : edge.spot.LFrame (curveL n) t := by
    exact ⟨Line.comap_mem _ _ (r.s r.i).property, by
      rw [show t = edge.spot.y.comap (r.s r.i) from rfl, r.red, map_pow]
      exact h.unit.pow _⟩
  let u := edge.map.comap t
  have hu : P.LFrame ((curveL n).pull x) u := edge.map.lframe ht
  have hi : P.LFrame (-((curveL n).pull x)) (Ring.inverse u) := by
    unfold Spot.LFrame
    rw [Line.pull_neg]
    exact hu.inv
  let f := Ring.inverse u • e
  have hf : P.Frame (U.twist (-((curveL n).pull x))) f := he.twist hi
  let a (i) := edge.spot.readVal 1 t (r.s i)
  have ai : a r.i = 1 := by
    apply edge.spot.readVal_eq_of ht.unit
    rw [map_one, mul_one]
  let b (i) := edge.map.φ (a i)
  have bi : b r.i = 1 := by dsimp [b]; rw [ai, map_one]
  have hb (i) : Spec.coord KB P.A (b i) =
      Ring.inverse u * P.y.comap (r.pulled x i) := by
    have hh : t * Spec.coord KB edge.spot.A (a i) = edge.spot.y.comap (r.s i) :=
      (edge.spot.readVal_spec edge.spot.lframe_one ht
        (by rw [sub_zero]; exact (r.s i).property)).trans (mul_one _)
    apply hu.unit.mul_left_cancel
    rw [← mul_assoc, Ring.mul_inverse_cancel _ hu.unit, one_mul]
    have heq := congrArg edge.map.comap hh
    rw [map_mul, Spot.Map.comap_coord, Spot.Map.comap_y edge.map (r.s i)] at heq
    exact heq
  have heq :
      P.readMat f 1 (pack A.α (r.pulled x) * A.j) =
        pack A.α b * P.readMat e 1 A.j := by
    apply P.readMat_eq_of isUnit_one
    have hA := P.readMat_spec he P.frame_one A.mem
    rw [Matrix.one_mul] at hA
    dsimp only [f]
    rw [Matrix.one_mul, Matrix.map_mul, hA, Matrix.map_mul, Matrix.mul_smul, Matrix.mul_assoc,
      map_pack, map_pack]
    refine Matrix.ext fun i j => ?_
    rw [Matrix.smul_apply, pack_mul_apply, pack_mul_apply, hb, smul_eq_mul, mul_assoc]
  refine ⟨f,hf,⟨pack A.α a,?_⟩,pick KB A.α r.i,?_⟩
  · suffices P.readMat f 1 (pack A.α (r.pulled x) * A.j) =
      (pack A.α a).map edge.map.φ * P.readMat e 1 A.j from this
    rw [map_pack, heq]
  · suffices P.readMat e 1 A.j =
      (pick KB A.α r.i).map (algebraMap KB P.A) *
        P.readMat f 1 (pack A.α (r.pulled x) * A.j) from this
    rw [map_pick, heq, ← Matrix.mul_assoc, pick_mul_pack, bi, one_smul, Matrix.one_mul]

end OAI.NumberTheory.BSD.RADCOM.C11.Lift
