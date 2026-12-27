module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.CY.Part
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Cube

/-!
# Extending vertical operators
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

namespace CY
open Common.Hodge

variable {p : Nat.Primes} {I J K : Band}


open Box IsUltrametricDist

section
variable {R : Type} [NormedCommRing R] [NormedAlgebra ℚ_[p] R] [IsUltrametricDist R]
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Z]
  [NormedSpace ℚ_[p] X] [NormedSpace ℚ_[p] Y] [NormedSpace ℚ_[p] Z]

lemma right_chain {a : X →L[ℚ_[p]] Y} {b : Y →L[ℚ_[p]] Z} {c : X →L[ℚ_[p]] Z}
    (h : ∀ x, b (a x)=c x) :
    ∀ x, right p R b (right p R a x)=right p R c x :=
  ext_cont ((right ..).continuous.comp (right ..).continuous) (right ..).continuous
    (by simp) (by simp) (by simp [h])

lemma right_id : ∀ x : Box R X, right p R (.id _ _) x = x :=
  ext_cont (right ..).continuous continuous_id' (by simp) (by simp) (by simp)

lemma right_sub (a b : X →L[ℚ_[p]] Y) :
    ∀ x, right p R (a-b) x=right p R a x-right p R b x :=
  ext_cont (right ..).continuous ((right ..).continuous.sub (right ..).continuous)
    (by simp) (by simp [add_sub_add_comm]) (by
      intro x y
      simp
      rw [eq_sub_iff_add_eq,← tmul_add,sub_add_cancel])


lemma right_le {b : ℝ} (b0 : 0 ≤ b) {a : X →L[ℚ_[p]] Y} (le : ∀ x, ‖a x‖ ≤ b * ‖x‖) (x) :
    ‖right p R a x‖ ≤ b * ‖x‖ :=
  norm_le (right ..).continuous (map_add _) b0 (fun _ _ => by
    rw [right_tmul,mul_left_comm]
    exact (norm_tmul_le ..).trans (mul_le_mul_of_nonneg_left (le _) (norm_nonneg _))) x

lemma right_contract {a : X →L[ℚ_[p]] Y} (le : ∀ x, ‖a x‖ ≤ ‖x‖) (x) :
    ‖right p R a x‖ ≤ ‖x‖ :=
  (right_le zero_le_one (fun x => (le x).trans_eq (one_mul _).symm) x).trans_eq (one_mul _)

lemma Part.box {a b t : X →L[ℚ_[p]] X} {d : ℝ} (h : Part a b t d) :
    Part (Box.right p R a) (Box.right p R b) (Box.right p R t) d where
  pos := h.pos
  le := right_le h.pos.le h.le
  left := right_chain h.left
  right := right_chain h.right
  supported := right_chain h.supported

end

open Common

variable {V : CRep ℚ_[p] (Gp p)} {c : Coord V}

lemma res_le (e : J ≤ I) (x : c.D I) : ‖c.res e x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg x.val)).mpr
    (fun i => (B.norm_res e (x.val i)).trans (norm_le_pi_norm ..))

lemma ends (x : c.D J) : ‖x‖ = max ‖c.res J.pt_lo x‖ ‖c.res J.pt_hi x‖ := by
  refine le_antisymm ?_ (max_le (res_le ..) (res_le ..))
  change ‖x.val‖ ≤ _
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun i => ?_)
  rw [B.norm_boundary]
  exact max_le_max (norm_le_pi_norm (c.res J.pt_lo x).val i)
    (norm_le_pi_norm (c.res J.pt_hi x).val i)

lemma phi_norm (e : J.shift p ≤ I) (x : c.D I) : ‖c.phi e x‖ = ‖c.res e x‖ := by
  change ‖fun i => B.phi e (x.val i)‖ = ‖fun i => B.res e (x.val i)‖
  rw [Pi.norm_def,Pi.norm_def]
  simp_rw [show ∀ i, ‖B.phi e (x.val i)‖₊=‖B.res e (x.val i)‖₊ from
    fun i => Subtype.ext (B.norm_phi ..)]

variable {R : Type} [NormedCommRing R] [NormedAlgebra ℚ_[p] R] [IsUltrametricDist R]

lemma gal_contract (hc : c.Integral) (g : Gp p) (x : Box R (c.D J)) :
    ‖right p R (c.gal g) x‖ ≤ ‖x‖ :=
  right_contract (fun y => (c.norm_diag hc _ y.val).le) _

lemma Stable.v_part {u : Gauge c J} {s : Step p} {a : ℕ} {η : ℝ}
    (w : Stable u s a η) (z : R) (hz : η^3*‖z‖ < 1) :
    ∃ K, Part (c.v z J) K (right p R w.T) (η^3) := by
  obtain ⟨_,h⟩ := w.gamma_part
  refine h.box.perturb (c.v z J) (norm_nonneg z) hz ?_ (c.right_v c z _ (w.T_gal _))
  intro x
  rw [right_sub,right_id,Coord.v_apply,sub_sub_sub_cancel_right,add_smul,one_smul,
    add_sub_cancel_left]
  exact (norm_smul_le ..).trans
    (mul_le_mul_of_nonneg_left (gal_contract w.integral ..) (norm_nonneg _))

end CY
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
