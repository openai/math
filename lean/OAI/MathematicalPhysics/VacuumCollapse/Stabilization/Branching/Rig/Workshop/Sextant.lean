module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop.Turn
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDECholesky
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop.Sextant

/-!
# Frame selection for optical charts

Given chart Jacobian, preferred observer, and a ray direction to preserve,
we construct orthonormal frames. This will give the matrix fields in
`Prism`. See Mj, Xh.
-/

set_option autoImplicit false

@[expose] public section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Rig
open SmoothBranching.Ultra SmoothBranching.Cyl SmoothBranching.Rig.Pulse Matrix Set Filter
open scoped Matrix.Norms.Elementwise Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

noncomputable section

open SmoothBranching.Extensions SmoothBranching.Ultra.Extensions
open scoped SmoothBranching.Ultra.Grow Vec

/-! ## Upper triangularity -/

variable {k : ℕ}

structure Upper (U : Mat k k) : Prop where
  block : U.BlockTriangular id
  diag (i) : 0 < U i i

lemma upper {A : Mat k k} (h : A.PosDef) : Upper (cholesky A) :=
  ⟨fun {_ _} => cholesky_upper _ _ _,cholesky_diag_pos h⟩

namespace Upper

variable {U W : Mat k k} (h : Upper U)
include h

lemma det : 0 < U.det := by
  rw [det_of_isUpperTriangular h.block]
  exact Finset.prod_pos fun _ _ => h.diag _

lemma shift (t : ℝ) (ht : 0 ≤ t) : U.det ≤ (U + t • 1).det := by
  have g : (U + t • 1).BlockTriangular id := by
    apply h.block.add
    intro i j h
    change j < i at h
    simp [one_apply_ne h.ne']
  rw [det_of_isUpperTriangular h.block,det_of_isUpperTriangular g]
  refine Finset.prod_le_prod₀ (fun _ _ => (h.diag _).le) fun i _ => ?_
  simpa

lemma mul (g : Upper W) : Upper (U * W) where
  block := h.block.mul g.block
  diag i := by
    rw [mul_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · exact mul_pos (h.diag _) (g.diag _)
    intro j _ ne
    rcases ne.lt_or_gt with l|l
    · rw [h.block l,zero_mul]
    · rw [g.block l,mul_zero]

lemma uniq (g : Upper W) (e : Uᵀ * U = Wᵀ * W) : U = W := by
  ext i j
  revert j
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have z (j) : U i i * U i j = W i i * W i j := by
      have t := sub_eq_zero.mpr (congrArg (fun A => A i j) e)
      simp only [mul_apply,transpose_apply, ← Finset.sum_sub_distrib] at t
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)] at t
      · exact sub_eq_zero.mp t
      intro x _ ne
      rcases ne.lt_or_gt with l|l
      · rw [ih _ l,ih _ l,sub_self]
      · rw [h.block l,g.block l,zero_mul,zero_mul,sub_self]
    have d := congrArg Real.sqrt (z i)
    rw [Real.sqrt_mul_self (h.diag i).le, Real.sqrt_mul_self (g.diag i).le] at d
    intro j
    exact mul_left_cancel₀ (h.diag i).ne' ((z j).trans (by rw [d]))

end Upper

lemma normalize {A : Mat k k} (h : A.PosDef) :
    pull A (cholesky A)⁻¹ = 1 := by
  let C := cholesky A
  have e : A = pull 1 C := by simpa only [pull,mul_one] using (cholesky_spec h).symm
  change pull A C⁻¹ = 1
  rw [e, ← pull_mul,mul_nonsing_inv _ (isUnit_det_cholesky h),pull_one]

lemma chol_eq {A C : Mat k k} (h : A.PosDef) (g : Upper C) :
    cholesky A = cholesky (pull A C⁻¹) * C := by
  have u : IsUnit C.det := isUnit_iff_ne_zero.mpr g.det.ne'
  have w : IsUnit C⁻¹ := isUnit_iff_isUnit_det _ |>.mpr (by
    rw [det_nonsing_inv,Ring.inverse_eq_inv]; exact u.inv)
  have p := h.pull (mulVec_injective_of_isUnit w)
  refine (upper h).uniq ((upper p).mul g) ?_
  rw [cholesky_spec h,transpose_mul,← mul_assoc,mul_assoc Cᵀ,cholesky_spec p]
  change _ = pull _ _
  rw [← pull_mul,nonsing_inv_mul _ u,pull_one]

variable {β : Budget} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : Hy E}

lemma chol_sound {A : Hy (Mat k k)} (p : Ev A.PosDef) (h : Sound β A) :
    Sound β (cholesky A) := by
  have eq := p.mono cholesky_spec
  constructor
  · refine matrix_bound fun i j => ?_
    have l : Ev (rad ((cholesky A).col j) ^ 2 ≤ ‖A‖) :=
      eq.mono fun eq => by
        have e := congrArg (fun a => a j j) eq
        rw [rad_sq]
        exact (le_of_eq e).trans ((le_abs_self _).trans (norm_entry_le_entrywise_sup_norm A (i:=j) (j:=j)))
    rigrow [l,h.bound,show Ev (‖cholesky A i j‖ ≤ ‖(cholesky A).col j‖)
      from .of_forall (norm_le_pi_norm ((cholesky A).col j) i)]
  · have d := eq.mono (fun eq => congrArg Matrix.det eq)
    simp only [det_mul,det_transpose] at d
    ugrow [d,h.det]

lemma shift_sound {C : Hy (Mat k k)} (h : Sound β C) (p : Ev (Upper C))
    (t : Hy ℝ) (ht : Ev (0 ≤ t)) (tt : t ≲[β] 1) :
    Sound β (C + t • 1) := by
  have b : ‖C + t • 1‖ ≲[β] 1 := by rigrow [h.bound,tt]
  have d := (p.and ht).mono fun g => g.1.shift _ g.2
  exact ⟨b, by ugrow [det_bound b,d,p.mono Upper.det,h.det]⟩

lemma chol_jet {f : Hy (E → Mat k k)} (j : AllJetAt β 1 f x)
    (s : Ev (∀ y, (f y).IsSymm)) (p : Ev (f x).PosDef) (h : Sound β (f x)) :
    AllJetAt β 1 (fun y => cholesky (f y)) x := by
  have c := chol_sound p h
  have t : AllJetAt β 1 (fun y => pull (f y) (cholesky (f x))⁻¹) x := by
    unfold pull
    rijet [j,c.inv_bound]
  have r := jet_post t (p.mono normalize) (contDiffAt_cholesky PosDef.one)
  have u : AllJetAt β 1 (fun y => cholesky (pull (f y) (cholesky (f x))⁻¹) * cholesky (f x)) x := by
    rijet [r,c.bound]
  refine u.congr ?_
  filter_upwards [p,(j 0).cd,s] with _ p cd s
  filter_upwards [cd.continuousAt.eventually p.eventually_symm] with y hy using
    chol_eq (hy (s y)) (upper p)

/-! ## Spatial columns

Work in flat coordinates, H pulled back (using a normalized
Jacobian), u the observer there. We choose spatial columns by
projecting a horizontal plane onto the observer's orthocomplement.
-/

def horizon (w : V 3) : Mat 4 3 :=
  (prependCol w 1)ᵀ

def projection (H : Mat 4 4) (u : V 4) := 1 + vecMulVec u (Hᵀ *ᵥ u)

def spatial (H : Mat 4 4) (u : V 4) (w : V 3) : Mat 4 3 :=
  projection H u * horizon w

def gram (H : Mat 4 4) (u : V 4) (w : V 3) : Mat 3 3 :=
  let G := pull H (spatial H u w)
  (2:ℝ)⁻¹ • (G + Gᵀ)

def columns (H : Mat 4 4) (u : V 4) (w : V 3) : Mat 4 3 :=
  let C := cholesky (gram H u w)
  spatial H u w * C⁻¹ * Turn.rotation C w

def basis (H : Mat 4 4) (u : V 4) (w : V 3) : Mat 4 4 :=
  prependCol u (columns H u w)

section

variable (H : Mat 4 4) (u : V 4) (w : V 3)

lemma horizon_act (y : V 3) :
    horizon w *ᵥ y = tx (w ⬝ᵥ y) y := by
  ext i
  cases i using Fin.cases <;> simp [horizon,mulVec,prependCol,dotProduct,one_apply]

lemma projection_act (z : V 4) :
    projection H u *ᵥ z = z + bil H u z • u := by
  simp [projection,add_mulVec,vecMulVec_mulVec,transpose_mulVec_dot,bil]

lemma spatial_act (y : V 3) :
    spatial H u w *ᵥ y = tx (w ⬝ᵥ y) y + bil H u (tx (w ⬝ᵥ y) y) • u := by
  rw [spatial, ← mulVec_mulVec,projection_act,horizon_act]

lemma axis : basis H u w *ᵥ e₀ = u := by
  simp [basis,prependCol_mulVec,e₀]

lemma sym : (gram H u w).IsSymm := by
  simp [Matrix.IsSymm,gram,add_comm]

lemma perp (hu : bil H u u = -1) (y : V 3) : bil H u (spatial H u w *ᵥ y) = 0 := by
  rw [spatial_act,bil_add_right,bil_smul_right,hu]
  simp

variable {H u w}

lemma gram_eq (h : H.IsSymm) : gram H u w = pull H (spatial H u w) := by
  simp [gram,(h.pull _).eq, ← two_smul ℝ]

lemma iso (h : H.IsSymm) (hu : bil H u u = -1) (p : (gram H u w).PosDef) :
    pull H (basis H u w) = eta 4 := by
  apply pull_prepend_eta h hu
  · intro y
    simp only [columns, ← mulVec_mulVec]
    exact perp _ _ _ hu _
  · simp only [columns,pull_mul, ← gram_eq h]
    rw [normalize p,pull,mul_one,Turn.orth]

lemma level (w : V 3) :
    gram (eta 4) e₀ w = 1 ∧ basis (eta 4) e₀ w = 1 := by
  have s (y : V 3) : spatial (eta 4) e₀ w *ᵥ y = tx 0 y := by
    rw [spatial_act,e₀,bil_eta_tx]
    ext i
    cases i using Fin.cases <;> simp
  have p : gram (eta 4) e₀ w = 1 :=
    bil_ext fun y z => by rw [gram_eq (isSymm_eta _),bil_pull,s,s,bil_eta_tx,bil_one]; ring
  have e (v : V 4) : basis (eta 4) e₀ w *ᵥ v = 1 *ᵥ v := by
    simp only [basis,prependCol_mulVec,columns,p,cholesky_one,inv_one,Turn.at_one,
      Matrix.mul_one,s,one_mulVec]
    unfold e₀
    ext i
    cases i using Fin.cases <;> simp [sp]
  exact ⟨p,ext_of_mulVec_single fun _ => e _⟩

lemma aim (p : (gram H u w).PosDef) (t : Turn.Good (cholesky (gram H u w)) w)
    (hw : rad w = 1) :
    ∃ d : ℝ, 0 < d ∧ columns H u w *ᵥ (d • w) = spatial H u w *ᵥ w := by
  refine ⟨_,t.scale,?_⟩
  simp only [columns, ← mulVec_mulVec]
  rw [t.map hw, mulVec_mulVec _ (cholesky _ )⁻¹, nonsing_inv_mul _ (isUnit_det_cholesky p),one_mulVec]

lemma align (h : H.IsSymm) (hu : bil H u u = -1) (p : (gram H u w).PosDef)
    (t : Turn.Good (cholesky (gram H u w)) w)
    (hw : rad w = 1) (phi : 0 < tx 1 (-w) ⬝ᵥ u)
    {c : ℝ} (hc : 0 < c) (e : H *ᵥ tx 1 w = -c • tx 1 (-w)) :
    Prism.Aligned (basis H u w)⁻¹ w := by
  obtain ⟨d,dp,a⟩ := aim p t hw
  have l : w ⬝ᵥ w = 1 := by rw [← rad_sq,hw,one_pow]
  let q := -bil H u (tx 1 w)
  have qp : 0 < q := by
    unfold q
    rw [bil,e,dotProduct_smul,dotProduct_comm,smul_eq_mul,neg_mul,neg_neg]
    exact mul_pos hc phi
  have v : basis H u w *ᵥ tx q (d • w) = tx 1 w := by
    rw [basis,prependCol_mulVec]
    simp [a,spatial_act,l,q]
  have n : bil H (tx 1 w) (tx 1 w) = 0 := by
    rw [bil,e,dotProduct_smul,Bichar.dot_tx]
    simp [l]
  have b := iso h hu p
  rw [← v,← bil_pull,b,bil_eta_tx,dotProduct_smul,smul_dotProduct,l,smul_eq_mul,
    smul_eq_mul,mul_one] at n
  have qd : q = d := by
    apply (Real.sqrt_mul_self qp.le).symm.trans
    rw [show q*q = d*d by linarith only [n],Real.sqrt_mul_self dp.le]
  have dv : tx q (d • w) = d • tx 1 w := by
    ext i
    cases i using Fin.cases <;> simp [qd]
  have ne := det_ne_of_pull_eta b
  have iv : (basis H u w)⁻¹ *ᵥ tx 1 w = d • tx 1 w :=
    (congrArg _ v.symm).trans ((inv_mulVec_mulVec₀ ne _).trans dv)
  refine ⟨⟨d,dp,iv⟩, d⁻¹ * c,mul_pos (inv_pos.mpr dp) hc,?_⟩
  have r : eta 4 *ᵥ tx 1 w = -tx 1 (-w) := by
    ext i
    cases i using Fin.cases <;> simp [eta_mulVec_apply]
  have i : pull (eta 4) (basis H u w)⁻¹ = H := by rw [← b,pull_pull_inv _ ne]
  rw [←i] at e
  rw [pull_mulVec,iv,mulVec_smul,r,mulVec_smul,mulVec_neg,smul_neg,neg_smul,
    neg_inj] at e
  rw [mul_smul, ←e, inv_smul_smul₀ dp.ne']

end

lemma prepend_jet {m : ℕ} {f : Hy (E → V k)} {g : Hy (E → Mat k m)}
    (hf : AllJetAt β 1 f x) (hg : AllJetAt β 1 g x) :
    AllJetAt β 1 (fun y => prependCol (f y) (g y)) x := by
  refine matrix_jet fun i j => ?_
  cases j using Fin.cases <;> simp [prependCol]
  · rijet [hf]
  · exact hg.map (entryL _ _)

abbrev Data := Mat 4 4 × V 4 × V 3

lemma spatial_jet {f : Hy (E → Data)} (j : AllJetAt β 1 f x) :
    AllJetAt β 1 (fun y => spatial (f y).1 (f y).2.1 (f y).2.2) x := by
  have t : AllJetAt β 1 (fun y => (f y).1ᵀ *ᵥ (f y).2.1) x := by rijet [j]
  unfold spatial projection horizon
  have i : AllJetAt β 1 (fun _ => (1 : Mat 3 3)) x := by rijet []
  rijet [Turn.dyad_jet j.snd.fst t,prepend_jet j.snd.snd i]

lemma gram_jet {f : Hy (E → Data)} (j : AllJetAt β 1 f x) :
    AllJetAt β 1 (fun y => gram (f y).1 (f y).2.1 (f y).2.2) x := by
  simp only [gram,pull]
  rijet [j,spatial_jet j]

lemma basis_jet {H : Hy (E → Mat 4 4)} {u : Hy (E → V 4)} {w : Hy (E → V 3)}
    (j : AllJetAt β 1 (fun y => (H y, u y, w y)) x) (r : Ev (rad (w x) ≤ 1))
    (p : Ev (gram (H x) (u x) (w x)).PosDef) (s : Sound β (gram (H x) (u x) (w x))) :
    Ev (Turn.Good (cholesky (gram (H x) (u x) (w x))) (w x)) ∧
    AllJetAt β 1 (fun y => basis (H y) (u y) (w y)) x := by
  have b := chol_sound p s
  have l := chol_jet (gram_jet j) (.of_forall fun _ => sym ..) p s
  obtain ⟨g,t⟩ := Turn.rotation_jet l j.snd.snd r b (shift_sound b (p.mono upper))
  refine ⟨g,prepend_jet j.snd.fst ?_⟩
  simp only [columns]
  rijet [spatial_jet j,inverse_jet l b,t]

/-! ## Gram nondegeneracy -/

def stack (H : Mat 4 4) (u : V 4) (w : V 3) :=
  prependCol u (spatial H u w)

lemma stack_eq {H : Mat 4 4} {u : V 4} {w : V 3} (s : H.IsSymm)
    (h : bil H u u = -1) (v : V 3) :
    (pull H (stack H u w)) *ᵥ tx 0 v = tx 0 (gram H u w *ᵥ v) := by
  have e (z : V 4) :
      bil (pull H (stack H u w)) z (tx 0 v) = z ⬝ᵥ tx 0 (gram H u w *ᵥ v) := by
    rw [bil_pull,stack,prependCol_mulVec,prependCol_mulVec,gram_eq s,Bichar.dot_tx]
    simp [bil_add_left,bil_smul_left,perp _ _ _ h, ← bil_pull]
    rfl
  ext i
  simpa [bil] using e (Pi.single i 1)

lemma gram_pos {H : Mat 4 4} {u : V 4} {w : V 3} (l : Lorentz H)
    (h : bil H u u = -1) (d : (stack H u w).det ≠ 0) :
    (gram H u w).PosDef := by
  refine posDef_iff_bil.mpr ⟨sym .., fun v ne => ?_⟩
  rw [gram_eq l.isSymm,bil_pull]
  apply l.perp_pos (by rw [h]; norm_num) (perp _ _ _ h v)
  have nz : tx 0 v ≠ 0 := fun e => ne (by simpa using congrArg sp e)
  simpa [stack,prependCol_mulVec] using mulVec_ne_zero
    (mulVec_injective_iff_det_ne.mpr d) nz

lemma excite {H : Hy (Mat 4 4)} {u : Hy (V 4)} {w : Hy (V 3)}
    (s : Sound β H) (hu : ‖u‖ ≲[β] 1) (hw : ‖w‖ ≲[β] 1)
    (l : Ev (Lorentz H)) (h : Ev (bil H u u = -1))
    (q : tx 1 (-w) ⬝ᵥ u ≐[β] 1) :
    Ev (gram H u w).PosDef ∧ Sound β (gram H u w) := by
  have J : AllJetAt β 1 (fun _ : ℝ => (H,u,w)) 0 := by rijet [s.bound,hu,hw]
  have S : Sound β (stack H u w) := by
    refine .of_lower (prepend_jet J.snd.fst (spatial_jet J)).val fun v => ?_
    let a : Hy ℝ := bil H u (tx (w ⬝ᵥ sp v) (sp v))
    have e : Ev (stack H u w *ᵥ v = tx (w ⬝ᵥ sp v) (sp v) + (v 0 + a) • u) := by
      unfold a
      exact .of_forall (by intro; rw [stack,prependCol_mulVec,spatial_act,add_smul]; abel)
    have t : Ev (tx 1 (-w) ⬝ᵥ (stack H u w *ᵥ v) = (v 0 + a) * (tx 1 (-w) ⬝ᵥ u)) :=
      e.mono fun e => by rw [e,dotProduct_add,dotProduct_smul,Bichar.dot_tx]; simp
    have p : v 0 + a ≲[β] ‖stack H u w *ᵥ v‖ := by rigrow [q,t,hw]
    unfold a at p e
    rigrow! [e,p,s.bound,hu]
  refine ⟨?_, .of_lower (gram_jet J).val fun v => ?_⟩
  · filter_upwards [l,h,S.ne] with _ l h d using gram_pos l h d
  · have b : Sound β (pull H (stack H u w)) := (S.trans.mul s).mul S
    rigrow [b.apply (tx 0 v), (l.and h).mono fun p => stack_eq (w:=w) p.1.isSymm p.2 v]

lemma cd_level {w : V 3} (hw : rad w ≤ 1) :
    ContDiffAt ℝ ∞ (fun p : Data => (basis p.1 p.2.1 p.2.2)⁻¹) (eta 4,e₀,w) := by
  refine ContDiffAt.matrix_inv ?_ (by simp [(level w).2])
  have j := (basis_jet (H := Prod.fst) (u := fun p : Data => p.2.1) (w := fun p => p.2.2)
    (β := Budget.base) (x := (eta 4,e₀,w)) (AllJetAt.id (by ugrow [])) (.of_forall hw)
    (by dsimp; rw [(level w).1]; exact .of_forall PosDef.one)
    (by dsimp; rw [(level w).1]; exact .one)).2
  exact contDiffAt_infty.mpr fun n => ev_const.mp (j n).cd

lemma compare {H : Hy (E → Mat 4 4)} {u : Hy (E → V 4)} {w : Hy (E → V 3)}
    {a : Hy ℝ} (tiny : a ≺[β] 1)
    (h : AllJetAt β a (fun y => H y - eta 4) x)
    (j : AllJetAt β a (fun y => u y - e₀) x)
    (g : AllJetAt β 1 w x) (hw : Ev (rad (w x) ≤ 1)) :
    AllJetAt β a (fun y => (basis (H y) (u y) (w y))⁻¹ - 1) x := by
  obtain ⟨z,hz,n⟩ := (isCompact_rad_le 1).exists_near hw
  have v : AllJetAt β a (fun y => (H y, u y, w y) - (eta 4, e₀, w y)) x :=
    h.prodMk (j.prodMk (by simp only [sub_self]; exact .zero))
  have r : AllJetAt β 1 (fun y => (eta 4, e₀, w y)) x := by rijet [g]
  have l : AllJetAt β 1 (fun y => (H y, u y, w y)) x := by
    simpa only [sub_add_cancel] using (v.mono (by ugrow [tiny] : a ≲[β] 1)).add r
  have m := (Near.const (eta 4)).prodMk ((Near.const e₀).prodMk n)
  have m' : Near (𝓝 (eta 4,e₀,z)) (H x, u x, w x) := by
    apply m.trans_dist
    apply Metric.tendsto_nhds.mpr
    intro ε hp
    change Ev (dist (dist (eta 4,e₀,w x) (H x,u x,w x)) 0 < ε)
    simp only [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg dist_nonneg]
    conv => arg 1; intro; lhs; rw [dist_comm,dist_eq_norm_sub]
    ugrow [v.val,tiny,hp]
  simpa only [show ∀ w, basis (eta 4) e₀ w = 1 from fun w => (level w).2,inv_one] using
    v.comp_sub_of_near l r (cd_level hz) m' m

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop.Sextant
