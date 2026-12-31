module

public import OAI.MathematicalPhysics.NewtonianGravity.Triple
public import OAI.MathematicalPhysics.NewtonianGravity.RegSys.RegNCDefs
public import OAI.MathematicalPhysics.NewtonianGravity.FastCoord
import OAI.MathematicalPhysics.NewtonianGravity.JacobiBasic
import OAI.MathematicalPhysics.NewtonianGravity.NBodyNC
import OAI.MathematicalPhysics.NewtonianGravity.NC.Symplectic
import OAI.MathematicalPhysics.NewtonianGravity.NCBasic
import OAI.MathematicalPhysics.NewtonianGravity.NBodyBasic
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiffSpecial
import OAI.MathematicalPhysics.NewtonianGravity.NC.Elementary

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Triple

open scoped FastNormed FastBox FastBoxCLM FastCoord

open NC
open scoped RealInnerProductSpace

variable {d d' : ℕ}

/-! ### Basic operations -/

lemma ncAt_mapQ (R : V d →L[ℝ] V d') : NCAt mapQ R := by
  unfold mapQ
  nc

lemma ncAt_mapPt (R : V d →L[ℝ] V d') : NCAt mapPt R :=
  (ncAt_mapQ R).clm_prodMap (ncAt_mapQ R)

lemma ncAt_K (p : Q d) : NCAt K p := by
  unfold K
  nc

lemma ncAt_J (z : Pt d) : NCAt J z := by
  unfold J
  nc

lemma ncConst_pairing (d : ℕ) : NCConst (pairing d) := by
  unfold pairing
  nc

lemma ncConst_form (d : ℕ) : NCConst (form d) :=
  fun _ C => (ncConst_pairing d C).ofPairing

lemma ncConst_outer (d : ℕ) : NCConst (outer d) := by
  unfold outer
  nc

lemma ncConst_binary (d : ℕ) : NCConst (binary d) := by
  unfold binary
  nc

lemma ncConst_rev (d : ℕ) : NCConst (rev d) := by
  unfold rev
  nc

lemma ncAt_scale (d : ℕ) (a b : ℝ) :
    NCAt (fun p : ℝ × ℝ => scale (d := d) p.1 p.2) (a, b) := by
  unfold scale
  nc

lemma hasFDerivAt_K (p : Q d) : HasFDerivAt K (pairing d p) p := by
  unfold K
  cd
  intro v
  rw [pairing_apply]
  vector

lemma fderiv_J (z w : Pt d) :
    fderiv ℝ J z w = J (z.1, w.2) + J (w.1, z.2) := by
  unfold J
  fd
  vector

lemma form_spin (w : Biv d) (z v : Pt d) :
    form d (mapPt (spin w) z) v = ⟪w, fderiv ℝ J z v⟫ := by
  simp only [fderiv_J, form_apply, pairing_apply, mapPt_apply, mapQ_apply,
    inner_spin_left, inner_spin_right, J]
  rw [wedge_swap z.2.1, wedge_swap z.2.2]
  vector

lemma ext_of_pairing {q p : Q d} (h : ∀ v, pairing d q v = pairing d p v) : q = p := by
  apply sub_eq_zero.mp
  apply eq_zero_of_pairing_self_eq_zero
  rw [map_sub (pairing d), sub_apply, h, sub_self]

open ContinuousLinearMap

/-! ### Binary injection -/

/-- Inject the binary pair. -/
def binaryInj (d : ℕ) : (V d × V d) →L[ℝ] Pt d :=
  prodMap (inr ℝ _ _) (inr ℝ _ _)

lemma binaryInj_apply (x : V d × V d) :
    binaryInj d x = ((0, x.1), (0, x.2)) := rfl

lemma binary_binaryInj (x : V d × V d) : binary d (binaryInj d x) = x := rfl

lemma form_binaryInj (x : V d × V d) (z : Pt d) :
    form d (binaryInj d x) z = Symp.canon (V d) x (binary d z) := by
  rw [form_outer_binary, binary_binaryInj]
  simp only [outer_apply, binaryInj_apply, Prod.mk_zero_zero, map_zero, zero_apply, zero_add]

lemma ncConst_binaryInj (d : ℕ) : NCConst (binaryInj d) := by
  unfold binaryInj
  nc

lemma K_add_binaryInj (z : Pt d) (v : V d) :
    K (z + binaryInj d (0, v)).2 = K z.2 + ⟪(binary d z).2, v⟫ + ‖v‖ ^ 2 / 2 := by
  simp only [K_eq, pairing_apply, binaryInj_apply, binary_apply, ← real_inner_self_eq_norm_sq]
  vector

/-! ### Regularization data -/

namespace Split

variable (s t : Split)

section
variable (m : M)

lemma reg_proj : (s.reg m d).proj t = (binary d).comp (s.change t m) := rfl

lemma reg_inj : (s.reg m d).inj t = (t.change s m).comp (binaryInj d) := rfl

lemma reg_h0 (z : Pt d) : (s.reg m d).h0 z = K z.2 := rfl

lemma reg_k : (s.reg m d).k t = t.k m := rfl

lemma reg_dom : (s.reg m d).dom = Set.univ := rfl

lemma reg_pois : (s.reg m d).pois = (form d).inverse := rfl

end

lemma reg_ordinary (m : M) (d : ℕ) : (s.reg m d).ordinary = s.dom m := by
  ext z
  exact and_iff_right (Set.mem_univ z)

lemma reg_H (m : M) (d : ℕ) : (s.reg m d).H = s.H m := rfl

lemma compatible (m : M) (d : ℕ) : (s.reg m d).Compatible (form d) := ⟨isSymp_form d, rfl⟩

section
variable {m : M} (hm : m.Pos)
include hm

/-! ### Analyticity and NC -/

lemma ncAt_k : NCAt s.k m := by
  unfold k
  nc [s.yMode.ncAt_red hm, (s.yMode_red_pos hm).ne']

lemma ncAt_kappa : NCAt s.kappa m := by
  unfold kappa
  nc [s.xMode.ncAt_red hm, (s.xMode_red_pos hm).ne']

lemma ncAt_readQ (d : ℕ) : NCAt (s.readQ (d := d)) m :=
  (s.xMode.ncAt_read hm d).clm_prod (s.yMode.ncAt_read hm d)

lemma ncAt_writeQ (d : ℕ) : NCAt (s.writeQ (d := d)) m := by
  unfold writeQ
  nc [s.xMode.ncAt_write hm d, s.yMode.ncAt_write hm d]

lemma ncAt_changeQ (d : ℕ) : NCAt (s.changeQ t (d := d)) m :=
  (t.ncAt_readQ hm d).clm_comp (s.ncAt_writeQ hm d)

lemma ncAt_read (d : ℕ) : NCAt (s.read (d := d)) m :=
  (s.ncAt_readQ hm d).clm_prodMap (s.ncAt_readQ hm d)

lemma ncAt_write (d : ℕ) : NCAt (s.write (d := d)) m :=
  (s.ncAt_writeQ hm d).clm_prodMap (s.ncAt_writeQ hm d)

lemma ncAt_change (d : ℕ) : NCAt (s.change t (d := d)) m :=
  (s.ncAt_changeQ t hm d).clm_prodMap (s.ncAt_changeQ t hm d)

variable {q : Q d} {z : Pt d}

private lemma ncAt_pair (hq : (s.changeQ t m q).2 ≠ 0) :
    NCAt (fun p : M × Q d => t.k p.1 / ‖(s.changeQ t p.1 p.2).2‖) (m, q) := by
  nc [t.ncAt_k hm, s.ncAt_changeQ t hm d, norm_ne_zero_iff.mpr hq]

lemma ncAt_U (hq : q ∈ s.domQ m) :
    NCAt (fun p : M × Q d => s.U p.1 p.2) (m, q) := by
  unfold U
  apply NCAt.sum
  exact fun t _ => s.ncAt_pair t hm (hq t)

lemma ncAt_tide (hx : q.1 ≠ 0) (hq : ∀ t, t ≠ s → (s.changeQ t m q).2 ≠ 0) :
    NCAt (fun p : M × Q d => s.tide p.1 p.2) (m, q) := by
  unfold tide
  apply NCAt.sub
  · nc [s.ncAt_kappa hm, norm_ne_zero_iff.mpr hx]
  · apply NCAt.sum
    exact fun t ht => s.ncAt_pair t hm (hq t (Finset.ne_of_mem_erase ht))

lemma ncAt_H (hz : z ∈ s.dom m) :
    NCAt (fun p : M × Pt d => s.H p.1 p.2) (m, z) := by
  unfold H
  apply NCAt.sub
  · nc [ncAt_K z.2]
  · exact (s.ncAt_U hm hz).fun_comp (x := (m, z)) (f := fun p => (p.1, p.2.1)) (by nc)

lemma ncAt_accel (hq : q ∈ s.domQ m) :
    NCAt (fun p : M × Q d => s.accel p.1 p.2) (m, q) := by
  unfold accel
  apply NCAt.sum; intro t _
  nc [t.ncAt_k hm, s.ncAt_changeQ t hm d, t.ncAt_changeQ s hm d, hq t,
      pow_ne_zero 3 (norm_ne_zero_iff.mpr (hq t))]

lemma ncAt_vec (hz : z ∈ s.dom m) :
    NCAt (fun p : M × Pt d => s.vec p.1 p.2) (m, z) := by
  unfold vec
  have h := (s.ncAt_accel hm hz).fun_comp (x := (m, z)) (f := fun p => (p.1, p.2.1)) (by nc)
  nc

lemma analyticAt_vec (hz : z ∈ s.dom m) : AnalyticAt ℝ (s.vec m) z :=
  (s.ncAt_vec hm hz).analyticAt.comp (analyticAt_const.prod analyticAt_id)

/-! ### Differential formulas -/

lemma pairing_changeQ_left (q p : Q d) :
    pairing d (s.changeQ t m q) p = pairing d q (t.changeQ s m p) := by
  rw [← pairing_changeQ t s hm, changeQ_changeQ _ _ _ hm, s.changeQ_self hm]

lemma pairing_accel_left (q p : Q d) :
    pairing d (s.accel m q) p =
      ∑ t : Split,
        let y := (s.changeQ t m q).2
        (-t.k m / ‖y‖ ^ 3) * ⟪y, (s.changeQ t m p).2⟫ := by
  simp only [accel, map_sum, sum_apply, pairing_changeQ_left _ _ hm]
  simp only [pairing_apply, inner_zero_left, zero_add, real_inner_smul_left]

lemma hasFDerivAt_U (hq : q ∈ s.domQ m) :
    HasFDerivAt (s.U m) (pairing d (s.accel m q)) q := by
  unfold U
  cd
  · exact hq _
  · exact norm_ne_zero_iff.mpr (hq _)
  · intro p
    rw [pairing_accel_left _ hm]
    refine Finset.sum_congr rfl fun t _ => ?_
    vector

lemma hasFDerivAt_H (hz : z ∈ s.dom m) :
    HasFDerivAt (s.H m) (form d (s.vec m z)) z := by
  unfold H
  cd [hasFDerivAt_K z.2, s.hasFDerivAt_U hm hz]
  intro v
  rw [form_apply, vec, pairing_comm (s.accel m _)]

lemma pairing_accel_self (q : Q d) :
    pairing d (s.accel m q) q = -s.U m q := by
  rw [pairing_accel_left _ hm, U, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  dsimp only
  rw [real_inner_self_eq_norm_sq]
  vector

lemma vec_ne_zero (hz : z ∈ s.dom m) : s.vec m z ≠ 0 := by
  intro h
  have h₁ : s.accel m z.1 = 0 := congrArg Prod.snd h
  have h₂ := s.pairing_accel_self hm z.1
  rw [h₁, map_zero, zero_apply, eq_comm, neg_eq_zero] at h₂
  exact (s.U_pos hm hz).ne' h₂

lemma fderiv_H_ne_zero (hz : z ∈ s.dom m) : fderiv ℝ (s.H m) z ≠ 0 := by
  rw [(s.hasFDerivAt_H hm hz).fderiv]
  intro h
  exact s.vec_ne_zero hm hz ((isSymp_form d).eq_zero (fun y => by rw [h, zero_apply]))

lemma fderiv_J_vec (z : Pt d) : fderiv ℝ J z (s.vec m z) = 0 := by
  have h (w : Biv d) : ⟪w, fderiv ℝ J z (s.vec m z)⟫ = 0 := by
    rw [← form_spin, form_apply]
    simp only [mapPt_apply, vec]
    rw [pairing_comm (mapQ (spin w) _), pairing_accel_left _ hm]
    simp only [changeQ_mapQ]
    simp only [pairing_apply, mapQ_apply, inner_self_spin, mul_zero,
      Finset.sum_const_zero, add_zero, sub_zero]
  exact (inner_self_eq_zero (𝕜 := ℝ)).mp (h _)

lemma reg_vec (hz : z ∈ s.dom m) : (s.reg m d).vec z = s.vec m z := by
  rw [RegSys.vec, reg_H, (s.hasFDerivAt_H hm hz).fderiv]
  exact (isSymp_form d).inverse_apply _

/-! ### Physical equations -/

lemma accel_writeQ (hq : q ∈ s.domQ m) :
    m.accel (s.writeQ m q) = s.writeQ m (s.accel m q) := by
  let a := s.readQ m (m.accel (s.writeQ m q))
  have ha : s.writeQ m a = m.accel (s.writeQ m q) := by
    unfold a
    rw [s.writeQ_readQ hm, m.central_of_cm_zero (m.cm_accel _)]
  rw [← ha]
  apply congrArg
  apply ext_of_pairing
  intro v
  have hw := (s.writeQ_mem_regularConfig hm).mpr hq
  have h : fderiv ℝ (fun q => m.U (s.writeQ m q)) q v = fderiv ℝ (s.U m) q v :=
    AutoDiff.diffEq ℝ (Filter.Eventually.of_forall (s.U_writeQ hm)) v
  fd [m.differentiableAt_U hw, s.hasFDerivAt_U hm hq] at h
  rwa [m.fderiv_U_apply hw, ← ha, pairing_writeQ _ hm] at h

lemma vf_vec_write (hz : z ∈ s.dom m) :
    (m.vf d).vec (s.write m z) = s.write m (s.vec m z) := by
  simp only [Mass.vf, write_apply, vec, s.accel_writeQ hm hz]

/-! ### Verification -/

lemma change_inj (x : V d × V d) :
    s.change t m ((s.reg m d).inj t x) = binaryInj d x := by
  rw [reg_inj, comp_apply, t.change_change _ _ hm, t.change_self hm]

private lemma K_snd_change (z : Pt d) :
    K (s.change t m z).2 = K z.2 := s.K_changeQ t hm _

lemma valid (d : ℕ) : (s.reg m d).Valid := by
  constructor
  · exact (isSymp_form d).inverse_skew
  · intro t x
    rw [reg_proj, comp_apply, change_inj _ _ hm, binary_binaryInj]
  · intro t x
    rw [reg_pois, (isSymp_form d).inverse_eq_iff]
    apply ContinuousLinearMap.ext; intro z
    rw [← s.form_change t hm, change_inj _ _ hm, form_binaryInj, reg_proj, comp_apply, comp_apply]
  · intro t u v
    simp only [RegSys.q, reg_proj, reg_inj, comp_apply, change_apply, binary_apply,
      binaryInj_apply, Prod.mk_zero_zero, map_zero, Prod.snd_zero]
  · exact fun t => t.k_pos hm
  · exact isOpen_univ
  · exact fun _ _ _ _ => Set.mem_univ _
  · intro z _
    exact ((ncAt_K z.2).fun_comp NCAt.id.snd).analyticAt
  · intro t z v _
    rw [reg_h0, reg_h0, ← s.K_snd_change t hm, map_add, change_inj _ _ hm,
      K_add_binaryInj, K_snd_change _ _ hm, RegSys.p, reg_proj, comp_apply]

end

lemma isOpen_domQ (m : M) (d : ℕ) : IsOpen (s.domQ m (d := d)) := by
  simp only [domQ, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun _ =>
    isOpen_ne_fun (continuous_snd.comp (changeQ ..).continuous) continuous_const

lemma isOpen_dom (m : M) (d : ℕ) : IsOpen (s.dom m (d := d)) :=
  (s.isOpen_domQ m d).preimage continuous_fst

lemma isOpen_domQ_joint (d : ℕ) :
    IsOpen {p : M × Q d | p.1.Pos ∧ p.2 ∈ s.domQ p.1} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨m, q⟩ ⟨hm, hq⟩
  have h (t : Split) :
      ∀ᶠ p : M × Q d in nhds (m, q), (s.changeQ t p.1 p.2).2 ≠ 0 := by
    have hc : ContinuousAt (fun p : M × Q d => s.changeQ t p.1) (m, q) :=
      (s.ncAt_changeQ t hm d).analyticAt.continuousAt.comp continuousAt_fst
    exact (hc.clm_apply continuousAt_snd).snd.eventually_ne (hq t)
  exact (continuousAt_fst.eventually (Mass.isOpen_pos.eventually_mem hm)).and
    (Filter.eventually_all.mpr h)

lemma isOpen_dom_joint (d : ℕ) :
    IsOpen {p : M × Pt d | p.1.Pos ∧ p.2 ∈ s.dom p.1} :=
  (s.isOpen_domQ_joint d).preimage (continuous_fst.prodMk continuous_snd.fst)

lemma ncFamilyOn (d : ℕ) :
    RegSys.NCFamilyOn (fun m => s.reg m d) {m | m.Pos} := by
  constructor
  · exact Mass.isOpen_pos
  · exact fun _ hm => s.valid hm d
  · exact fun _ hm t =>
      (NCAt.const (ncConst_binary d)).clm_comp (s.ncAt_change t hm d)
  · exact fun _ hm t =>
      (t.ncAt_change s hm d).clm_comp (NCAt.const (ncConst_binaryInj d))
  · exact fun _ hm t => t.ncAt_k hm
  · exact fun _ _ => NCAt.const (ncConst_form d).inverse
  · simp only [reg_dom, Set.mem_univ, and_true]
    exact Mass.isOpen_pos.preimage continuous_fst
  · intro m _ z _
    simp only [reg_h0]
    nc [ncAt_K z.2]

lemma familyOn (d : ℕ) : RegSys.FamilyOn (fun m => s.reg m d) {m | m.Pos} :=
  (s.ncFamilyOn d).familyOn

end Split
end OAI.MathematicalPhysics.NewtonianGravity.Triple
