module
public import OAI.NumberTheory.BSD.RADCOM.C06.QGram.Defs

/-!
# Linearity and continuity of quaternionic Gram readout

Results not requiring test or tensoriality hypotheses.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Eul

open GramAux Filter Topology
open scoped Quaternion

set_option maxHeartbeats 60000

variable {ι : Type*} {s : Finset ℕ} {P Q : PSys}

lemma GramAux.edge_spec (s c d k) : Disjoint s (edge s c d k).supp ∧
    color (edge s c d k).a = c ∧ color (edge s c d k).b = d ∧ (edge s c d k).q = qb k :=
  (exists_edge s c d (qb.orthonormal.1 k)).choose_spec

lemma GramAux.fresh_edge (s c d k) : Fresh s {edge s c d k} :=
  Fresh.singleton.mpr (edge_spec ..).1

lemma GramAux.raw_apply (P W) {i j} (hi : i ∈ s) (hj : j ∈ s) :
    raw s P W i j = (-(1/2 : ℝ)) • ∑ k : Fin 4,
      let e := edge s (color i) (color j) k
      ((br i e.a * br j e.b) • P {e}) W • star (qb k) := by
  simp [raw, QMat.single_apply, ite_and, hi, hj]

lemma GramAux.raw_on (s P W) : (raw s P W).On s := by
  have h (i j) (hne : raw s P W i j ≠ 0) : i ∈ s ∧ j ∈ s := by
    contrapose! hne
    unfold raw
    rw [QMat.sum_apply]
    refine Finset.sum_eq_zero (fun i' hi' => ?_)
    rw [QMat.sum_apply]
    refine Finset.sum_eq_zero (fun j' hj' => ?_)
    rw [QMat.single_apply, ite_eq_right]
    rintro ⟨rfl, rfl⟩
    exact hne hi' hj'
  exact ⟨fun i j hne => (h i j hne).1, fun i j hne => (h i j hne).2⟩

lemma gram_on (s P W) : (gram s P W).On s := by
  have h := raw_on s P W
  exact (h.add h.adj).smul _

lemma gram_congr (h : ∀ S, Fresh s S → P S = Q S) (W) :
    gram s P W = gram s Q W := by
  simp only [gram, raw, h _ (fresh_edge ..)]

private lemma single_add (i j : ℕ) (x y : ℍ) :
    QMat.single i j (x+y) = QMat.single i j x + QMat.single i j y := by
  ext a b : 1
  simp only [QMat.add_apply, QMat.single_apply]
  split <;> simp

private lemma single_smul (i j : ℕ) (r : ℝ) (x : ℍ) :
    QMat.single i j (r • x) = r • QMat.single i j x := by
  ext a b : 1
  simp only [QMat.smul_apply, QMat.single_apply]
  split <;> simp

private lemma herm_add (x y : QMat ℕ ℕ) : (x+y).herm = x.herm + y.herm := by
  apply HMat.mat_injective
  rw [HMat.mat_add, HMat.mat_herm, HMat.mat_herm, HMat.mat_herm, QMat.adj_add,
    add_add_add_comm x, smul_add]

private lemma herm_smul (r : ℝ) (x : QMat ℕ ℕ) : (r • x).herm = r • x.herm := by
  apply HMat.mat_injective
  rw [HMat.mat_smul, HMat.mat_herm, HMat.mat_herm, QMat.adj_smul,
    ← smul_add, smul_comm _ r]

@[expose]
def gramLinear (s : Finset ℕ) (W : HMat ℕ) : PSys →ₗ[ℝ] HMat ℕ where
  toFun P := gram s P W
  map_add' P Q := by
    simp only [gram, raw, Pi.add_apply, smul_add, Poly.add_apply, add_smul, Finset.sum_add_distrib,
      single_add, herm_add]
  map_smul' r P := by
    have h (A : DiffOp (HMat ℕ)) (p : Poly (HMat ℕ)) :
        (A • (r • p)) W = r * (A • p) W := by rw [smul_comm A, Poly.smul_apply]
    simp only [RingHom.id_apply, gram, raw, Pi.smul_apply, h, mul_smul r,
      ← Finset.smul_sum, smul_comm (-(1/2:ℝ)) r, single_smul, herm_smul]

@[simp]
lemma gramLinear_apply (s P W) : gramLinear s W P = gram s P W := rfl

lemma gram_zero (h : ∀ S, Fresh s S → P S = 0) (W) : gram s P W = 0 :=
  (gram_congr (Q := 0) h W).trans (map_zero (gramLinear s W))

lemma gram_add {R : PSys} (h : ∀ S, Fresh s S → P S = Q S + R S) (W) :
    gram s P W = gram s Q W + gram s R W :=
  (gram_congr (Q := Q+R) h W).trans ((gramLinear s W).map_add Q R)

lemma gram_smul {r : ℝ} (h : ∀ S, Fresh s S → P S = r • Q S) (W) :
    gram s P W = r • gram s Q W :=
  (gram_congr (Q := r • Q) h W).trans ((gramLinear s W).map_smul r Q)

lemma gram_sum {t : Finset ι} {f : ι → PSys}
    (h : ∀ S, Fresh s S → P S = ∑ i ∈ t, f i S) (W) :
    gram s P W = ∑ i ∈ t, gram s (f i) W :=
  (gram_congr (Q := ∑ i ∈ t, f i)
    (fun _ hs => by rw [Finset.sum_apply, h _ hs]) W).trans (map_sum (gramLinear s W) f t)

lemma tendsto_gram {l : Filter ι} {f : ι → PSys} {w : ι → HMat ℕ} {W : HMat ℕ}
    (h : ∀ S, Fresh s S → ∀ A : DiffOp (HMat ℕ),
      Tendsto (fun i => (A • f i S) (w i)) l (𝓝 ((A • P S) W))) :
    Tendsto (fun i => gram s (f i) (w i)) l (𝓝 (gram s P W)) := by
  unfold gram raw
  apply QMat.continuous_herm.continuousAt.tendsto.comp
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  apply (QMat.continuous_single i j).continuousAt.tendsto.comp
  refine tendsto_const_nhds.smul (tendsto_finsetSum _ fun k _ => ?_)
  exact (h _ (fresh_edge ..) _).smul tendsto_const_nhds

lemma continuous_gram (s P) : Continuous (gram s P) :=
  continuous_iff_continuousAt.mpr fun _ => tendsto_gram (fun _ _ _ =>
    Poly.continuous _ |>.continuousAt)

end OAI.NumberTheory.BSD.RADCOM.Eul
