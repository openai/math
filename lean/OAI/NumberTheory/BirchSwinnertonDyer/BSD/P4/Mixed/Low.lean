module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed.Relay
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed.Blank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed.Print.Print
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed.Edge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed.BenchPull
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed.Baste
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Offers
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.High

/-!
# Low letters and sequences

* Low letters: positive (depth-zero prefix);
  hence dual Tate; hence also negative by Cartier and tensor.
* Designated low sequences:
  * weight-zero quotient: positive by restricting the depth-zero seed;
    hence also negative by duality;
  * weight-one kernel: negative by twisting the positive seed of the
    Cartier sequence (tensor); hence also positive by duality.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed
open P2 Filter _root_.CategoryTheory CategoryTheory

variable (R : Realization) [R.World]

public lemma low_pos (A : Primary) (a : A.Low) :
    Bud R (.plus A) := by
  obtain ⟨_,l,h⟩ := low_seeded R A a
  exact fun M m => ⟨_,(h M m).grows (by linarith) le_rfl⟩

public lemma neg_tate : Bud R (.minus Primary.tate) := by
  intro M m
  obtain ⟨N,n,F,f⟩ := m.grow
  obtain ⟨L,k,h⟩ := grand R n
  obtain ⟨G,z⟩ := k.forest F
  obtain ⟨g,_,o⟩ := offers_dual L (h.accepts (low_pos R _ Primary.low_tate)) G
  have b : Grows (G.plan L.toModelPlan).Allows g
      (Solo R (twig (.minus Primary.tate))) :=
    Eventually.of_forall fun _ _ _ _ => Print.solo_germ L _ o (fun _ => G.allows)
  exact b.green.restrict (fun _ => ((f N).trans z).allows)

public lemma low_neg (A : Primary) (a : A.Low) :
    Bud R (.minus A) :=
  (Evergreen.mul (low_pos R _ a.low_cartier) (neg_tate R)).iso _ A.obj.tensorDualTateIso

variable {A B C : Primary} {i : A.obj ⟶ B.obj} {p : B.obj ⟶ C.obj}

private lemma edge_low (d : Coeff.Designated i p)
    (b : B.Low) (u : C.obj.DRWeights 0 0) :
    Evergreen ((Rod.design A B C d).Suite R) := by
  obtain ⟨_,l,h⟩ := low_seeded R B b
  intro M m
  exact ⟨_,((h M m).depth (Rod.design A B C d) u le_rfl).grows_suite (by linarith) le_rfl⟩

open scoped _root_.Matrix Kronecker in
private lemma turn_tate {X Y : Coeff} (f : X ⟶ Y) :
    f.matrixᵀ * Y.tensorDualTateIso.hom.matrix =
      X.tensorDualTateIso.hom.matrix * (f.matrixᵀ ⊗ₖ (1 : Matrix Coeff.tate.ι _ ℤ)) := by
  rw [Coeff.tensorDualTateIso_hom_matrix, Coeff.tensorDualTateIso_hom_matrix,
    MIso.val_perm_mul, MIso.mul_val_eq_iff_eq_mul_inv, MIso.mul_inv_perm]
  exact Matrix.ext fun _ _ => (mul_one _).symm

private lemma high_low (d : Coeff.Designated i p)
    (a : A.Low) (b : B.Low) (c : C.Low) (u : A.obj.DRWeights 1 1) :
    Evergreen ((Rod.design A B C d).back.Suite R) := by
  let s := Rod.design c.cartier b.cartier a.cartier (d.cartier a b c)
  have h : Evergreen (s.Suite R) := edge_low R (d.cartier a b c) b.low_cartier u.cartier
  exact (h.tensor ⟨rfl,rfl⟩ (leafy_twig (neg_tate R))).transport _
    (.ofIso C.obj.tensorDualTateIso)
    (.ofIso B.obj.tensorDualTateIso)
    (.ofIso A.obj.tensorDualTateIso)
    (turn_tate p) (turn_tate i)

public theorem low_seq (d : Coeff.Designated i p)
    (a : A.Low) (b : B.Low) (c : C.Low) :
    Evergreen ((Rod.design A B C d).Suite R) ∧
      Evergreen ((Rod.design A B C d).back.Suite R) := by
  have g : (Rod.design A B C d).Good := Rod.good_design d
  rcases d.weights with u|u
  · have z := edge_low R d b u
    exact ⟨z,z.dual ⟨rfl,rfl⟩ g (low_neg R A a) (low_neg R C c)⟩
  · have z := high_low R d a b c u
    exact ⟨z.dual ⟨rfl,rfl⟩ g.dual (low_pos R C c) (low_pos R A a),z⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed
