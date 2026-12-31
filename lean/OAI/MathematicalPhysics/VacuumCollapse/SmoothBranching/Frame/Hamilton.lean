module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Profile

/-!
# Aligned Hamiltonian and adjusted principal coefficients

Pointwise-in-time chart geometry and gauge actions from the
profile law.

* Deducing `HGood` from the sheet law.
* Read off target jets using nullness and raising.
* Transport under shift, dilation.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame

set_option autoImplicit false

@[expose] public section

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter Bichar
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
open scoped FastInstances.Normed
sb_fix_matrix

variable {a : ℕ} {s u : Slot a} {g : Met} {t : ℝ} {r : Rates}

namespace Slot

variable (s u) (x : V 3)

lemma Xjet_time :
    (s.Xjet u x)ᵀ *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
  apply vec_eq
  intro v
  rw [dot_move, Xjet_mulVec, single_one_dotProduct, single_one_dotProduct, tx_zero]

lemma Xjet_space (p : V 3) :
    (s.Xjet u x)ᵀ *ᵥ tx 0 p = tx (p ⬝ᵥ u.X x) ((s.DX x)ᵀ *ᵥ p) := by
  apply vec_eq
  intro v
  rw [dot_move, Xjet_mulVec, dot_tx, sp_tx, tx_zero, zero_mul, zero_add,
    dotProduct_add, dotProduct_smul, dotProduct_comm (tx _ _), dot_tx,
    dotProduct_comm (sp v), dot_move, smul_eq_mul]

variable {s x}

namespace OK

variable (hs : s.OK) (hg : Sliced (g (tx t (s.X x))))
include hs hg

lemma sliced : Sliced (s.metric u g t x) :=
  hg.pull_of_zero (hs.unit_Xjet u x).ne_zero (by simp [Xjet_mulVec])

lemma wav_map (p : V 3) :
    (s.Xjet u x)ᵀ *ᵥ wav (g (tx t (s.X x))) p =
    wav (s.metric u g t x) ((s.DX x)ᵀ *ᵥ p) := by
  rw [wav_eq, ← minCov_pull (hs.unit_Xjet u x).ne_zero, Xjet_time, Xjet_space, wav_eq]
  exact (hs.sliced u hg).minCov_tx _ _

lemma ham_map (p : V 3) :
    ham (s.metric u g t x) ((s.DX x)ᵀ *ᵥ p) =
    ham (g (tx t (s.X x))) p - p ⬝ᵥ u.X x := by
  rw [eq_sub_iff_add_eq, add_comm, ham, ← (hs.sliced u hg).minSpeed_tx]
  simpa only [Xjet_time, Xjet_space] using!
    minSpeed_pull (hs.unit_Xjet u x).ne_zero (g (tx t (s.X x))) (Pi.single 0 1) (tx 0 p)

lemma tang_map {p : V 3} (hp : p ≠ 0) (hpx : (s.DX x)ᵀ *ᵥ p ≠ 0) :
    s.Xjet u x *ᵥ tang (s.metric u g t x) ((s.DX x)ᵀ *ᵥ p) =
    tang (g (tx t (s.X x))) p := by
  rw [tang_eq (hs.sliced u hg) hpx, tang_eq hg hp,
    ← (hs.sliced u hg).minVel_tx (p ⬝ᵥ u.X x)]
  simpa only [Xjet_time, Xjet_space] using!
    minVel_pull (hs.unit_Xjet u x).ne_zero (g (tx t (s.X x))) (Pi.single 0 1) (tx 0 p)

lemma H_zero :
    s.H u g t x 0 =
      (ham (g (tx t (s.X x))) (s.conormal (sp x)) -
       s.q (sp x) ⬝ᵥ u.y (sp x) - (u.P (sp x) + u.c * x 0)) / s.c := by
  rw [H, tx_single_zero, ← hs.mulVec_normal x, hs.ham_map u hg,
    normal, ham_smul _ _ (inv_pos.mpr hs.c_pos).le,
    smul_dotProduct, show u.X x = tx _ _ from rfl, dot_tx, sp_tx, tx_zero, one_mul, smul_eq_mul, conormal]
  ring

lemma tang_normal :
    s.Xjet u x *ᵥ tang (s.metric u g t x) (tx 1 0) =
      tang (g (tx t (s.X x))) (s.conormal (sp x)) := by
  rw [tx_single_zero, ← hs.mulVec_normal x, hs.tang_map u hg (hs.normal_ne _),
    tang, normal, vel_smul _ _ (inv_pos.mpr hs.c_pos)]
  · rfl
  · simp [hs.mulVec_normal]

lemma Hp_eq :
    s.Hp u g t x =
    s.A⁻¹ *ᵥ (sp (Bichar.vel (g (tx t (s.X x))) (s.conormal (sp x))) - u.y (sp x)) := by
  have h := congrArg sp (hs.tang_normal u hg)
  rw [Xjet_mulVec, tang_time, sp_tang, sp_tang, sp_tx, DX_mulVec, one_smul] at h
  rw [← h, sp_add, sp_X, sp_tx, add_sub_cancel_left,
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hs.unit_det, Matrix.one_mulVec]
  rfl

end OK

end Slot

open Slot
variable {k : ℕ∞ω}

lemma radial_ne : (tx 1 0 : V 3) ≠ 0 :=
  fun e => one_ne_zero (congrFun e 0 : (1 : ℝ) = 0)

lemma tendsto_X (s : Slot a) (t : ℝ) :
    Tendsto (fun x => tx t (s.X x)) (𝓝 0) (𝓝 (s.pt t)) :=
  (contDiffAt_const.tx (s.contDiff_X (k := 0)).contDiffAt).continuousAt

lemma cd_section {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V 3 → E} (hf : ContDiffAt ℝ k f 0) :
    ContDiffAt ℝ k (fun θ => f (tx 0 θ)) 0 :=
  (tx_zero_zero (n := 2) ▸ hf : ContDiffAt ℝ k f (tx 0 0)).comp _
    (contDiffAt_const.tx contDiffAt_id)

lemma tendsto_section : Tendsto (tx (n := 2) 0) (𝓝 0) (𝓝 0) := by
  simpa only [ContinuousAt, tx_zero_zero] using
    (cd_section (k := 0) (f := fun x => x) contDiffAt_id).continuousAt

namespace Good
variable (hg : Good g t s)
include hg

lemma sliced_near :
    ∀ᶠ x in 𝓝 0, Sliced (g (tx t (s.X x))) :=
  (tendsto_X ..).eventually hg.reg.sliced_near

variable (u)
lemma sliced_metric : Sliced (s.metric u g t 0) := hg.ok.sliced u hg.reg.sliced

lemma metric_near : ∀ᶠ x in 𝓝 0, Sliced (s.metric u g t x) :=
  hg.sliced_near.mono fun _ h => hg.ok.sliced u h

lemma cd_metric (hk : k ≤ (a + 2 : ℕ)) :
    ContDiffAt ℝ k (s.metric u g t) 0 := by
  have h : ContDiffAt ℝ k (fun x => g (tx t (s.X x))) 0 :=
    ContDiffAt.comp 0 (hg.cd.of_le hk) (contDiffAt_const.tx s.contDiff_X.contDiffAt)
  exact h.pull (cd_Xjet contDiffAt_const contDiffAt_const contDiffAt_id)

lemma cd_pair (hk : k ≤ (a + 2 : ℕ)) :
    ContDiffAt ℝ k (fun x => (s.metric u g t x, (tx 1 0 : V 3))) 0 :=
  (hg.cd_metric u hk).prodMk contDiffAt_const

lemma cd_H (hk : k ≤ (a + 2 : ℕ)) :
    ContDiffAt ℝ k (fun x => s.H u g t x 0) 0 := by
  have h := cd_ham (n := k) (hg.sliced_metric u) radial_ne
  exact h.comp 0 (hg.cd_pair u hk)

lemma cd_Hp (hk : k ≤ (a + 2 : ℕ)) :
    ContDiffAt ℝ k (s.Hp u g t) 0 := by
  have h := cd_vel (n := k) (hg.sliced_metric u) radial_ne
  exact (h.comp 0 (hg.cd_pair u hk)).sp

lemma H_section :
    (fun θ => s.H u g t (tx 0 θ) 0) =ᶠ[𝓝 0] fun θ => s.err u g t θ / s.c := by
  filter_upwards [tendsto_section.eventually hg.sliced_near] with θ h
  rw [hg.ok.H_zero _ h, tx_zero, sp_tx, ← profile_eq, mul_zero, add_zero]
  rfl

lemma Hp_section :
    (fun θ => s.Hp u g t (tx 0 θ)) =ᶠ[𝓝 0] s.drift u g t := by
  filter_upwards [tendsto_section.eventually hg.sliced_near] with θ h
  rw [hg.ok.Hp_eq _ h, sp_tx, ← profile_eq]
  rfl

lemma radial_H :
    pd 0 (fun x => s.H u g t x 0) 0 = (s.hv g t 0 * s.c - u.c) / s.c := by
  let l : ℝ → V 3 := fun x => tx x 0
  let z : ℝ → V 4 := fun x => tx t (s.X (l x))
  have e : l 0 = 0 := tx_zero_zero
  have ez : z 0 = s.site t 0 := by rw [site_zero]; simp [z, e, pt]
  have gz : Regular g (z 0) := by rw [ez, site_zero]; exact hg.reg
  have hl : HasDerivAt l (tx 1 0) 0 := (hasDerivAt_id' _).tx (hasDerivAt_const ..)
  have hz : HasDerivAt z (tx 0 (tx s.c 0)) 0 := by
    have h := along (s.diff_X 0) hl e
    rw [← jacmat_mulVec, ← DX, DX_mulVec] at h
    simp only [sp_tx, tx_zero, dotProduct_zero, mul_one, zero_add, Matrix.mulVec_zero] at h
    exact (hasDerivAt_const ..).tx h
  have h : HasDerivAt (fun x => ham (g (z x)) (s.conormal 0)) (s.hv g t 0 * s.c) 0 := by
    have hh := ham_along gz hz (hasDerivAt_const ..) (s.conormal_ne 0)
    rw [ez, zero_dotProduct, add_zero, dot_tx, dotProduct_zero, add_zero, ← neg_mul] at hh
    exact hh
  have hd : DifferentiableAt ℝ (fun x => s.H u g t x 0) 0 :=
    cdDiff (hg.cd_H u (by rw [← Nat.cast_one, Nat.cast_le]; omega))
  rw [pd, ← tx_single_zero]
  apply (along hd hl e).unique
  have hu : HasDerivAt (fun x => u.P 0 + u.c * x) u.c 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul u.c).const_add (u.P 0)
  apply (((h.sub_const (s.q 0 ⬝ᵥ u.y 0)).sub hu).div_const s.c).congr_of_eventuallyEq
  have ht : Tendsto l (𝓝 0) (𝓝 0) := e ▸ hl.continuousAt
  filter_upwards [ht.eventually hg.sliced_near] with x hx
  rw [hg.ok.H_zero u hx, show sp (l x) = 0 from sp_tx ..]
  rfl

end Good

lemma jet_cut_zero {n m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : V m → F} (h : EqJet n f (fun _ => 0) 0) : Taylor.cut n f = 0 :=
  h.cut_eq.trans Taylor.IsPoly.zero.cut_eq

lemma jet_diag {m : ℕ} {f : V m → V m} {d : V m}
    (h : EqJet 1 f (fun θ => d * θ) 0) (v : V m) :
    fderiv ℝ f 0 v = d * v := by
  rw [h.fderiv_eq le_rfl]
  change (fderiv ℝ (fun θ => d * id θ) 0) v = _
  rw [((hasFDerivAt_id (𝕜 := ℝ) _).const_mul d).fderiv]
  rfl

namespace SheetLaw

variable (h : SheetLaw s u g r t) (hg : Good g t s)
include h hg

lemma H_jet :
    EqJet a (fun θ => s.H u g t (tx 0 θ) 0) (fun _ => 0) 0 := by
  apply EqJet.congr_left _ (hg.H_section u)
  simpa only [div_eq_mul_inv, zero_mul] using h.scalar.mul (.const s.c⁻¹)

lemma Hp_jet :
    EqJet 1 (fun θ => s.Hp u g t (tx 0 θ)) (fun θ => r.b * θ) 0 :=
  h.motion.congr_left (hg.Hp_section u)

lemma hgood : HGood r s u g t where
  zero := by simpa only [tx_zero_zero] using (h.H_jet hg).value
  radial := by
    rw [hg.radial_H, h.scale, div_eq_iff hg.ok.c_pos.ne']
    ring
  pure := jet_cut_zero (h.H_jet hg)
  vel := by simpa only [tx_zero_zero, mul_zero] using (h.Hp_jet hg).value
  jac := by
    ext i j
    rw [jacmat, Matrix.of_apply, pd, jet_diag (h.Hp_jet hg)]
    simp [Matrix.diagonal_apply, Pi.single_apply]

lemma wav_metric :
    wav (s.metric u g t 0) (tx 1 0) = Pi.single 1 1 := by
  rw [wav, ← H, (h.hgood hg).zero, neg_zero, tx_single_zero 1, tx_single_succ]
  rfl

lemma wav_ray :
    wav (g (s.pt t)) s.ray.2 = (s.Xjet u 0)⁻¹ᵀ *ᵥ Pi.single 1 1 := by
  rw [← h.wav_metric hg, tx_single_zero, ← hg.ok.mulVec_normal 0,
    ← hg.ok.wav_map u hg.reg.sliced, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
    Matrix.mul_nonsing_inv _ (hg.ok.unit_Xjet ..), Matrix.transpose_one,
    Matrix.one_mulVec, sp_zero]
  rfl

end SheetLaw

/-! ## Principal targets -/

lemma pd_section {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : V 3 → F} (hf : DifferentiableAt ℝ f 0) (j : Fin 2) :
    pd j.succ f 0 = pd j (fun θ => f (tx 0 θ)) 0 := by
  have htx : DifferentiableAt ℝ (tx (n := 2) 0) 0 :=
    cdDiff (contDiffAt_const.tx contDiffAt_id)
  obtain ⟨c, e, hc⟩ := exists_curve (0 : V 2) (Pi.single j 1)
  have hd := along (DifferentiableAt.comp 0 (by simpa only [tx_zero_zero] using hf) htx
      (g := f)) hc e.symm
  rw [pd, ← tx_single_succ]
  exact (along hf ((hasDerivAt_const _ (0 : ℝ)).tx hc)
    (by rw [← e, tx_zero_zero])).unique hd

private lemma raise_column {G W : Mat 4 4} {c : ℝ} (h : Sliced G)
    (e : W = c • G⁻¹) :
    let H := ham G (tx 1 0)
    let f := W 0 1 - H * W 0 0
    f = c * aff G (tx 1 0) ∧
      W 1 1 = H * (W 0 1 + f) ∧
      ∀ i : Fin 2, W i.succ.succ 1 =
        H * W i.succ.succ 0 + sp (Bichar.vel G (tx 1 0)) i * f := by
  intro H f
  have hw : wav G (tx 1 0) = Pi.single 1 1 - H • Pi.single 0 1 := by
    have he : (Pi.single 1 1 : V 4) = tx 0 (tx 1 0) := by
      rw [tx_single_zero 1, tx_single_succ]
      rfl
    rw [wav, he, sub_eq_add_neg, ← neg_smul, ← tx_single_zero 1 (n := 3), ← tx_smul,
      smul_zero, mul_one, tx_shift, zero_add]
  have hr : W *ᵥ wav G (tx 1 0) = (c * aff G (tx 1 0)) • tang G (tx 1 0) := by
    rw [e, Matrix.smul_mulVec, raise_wav h radial_ne, mul_smul]
  rw [hw, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_single_one,
    Matrix.mulVec_single_one] at hr
  have hi (i : Fin 4) : W i 1 - H * W i 0 = c * aff G (tx 1 0) * tang G (tx 1 0) i :=
    congrFun hr i
  have hf : f = c * aff G (tx 1 0) := (hi 0).trans (mul_one _)
  rw [← hf] at hi
  refine ⟨hf, ?_, fun i => ?_⟩
  · have symm : W.IsSymm := e ▸ h.isSymm.inv.smul c
    have ht : tang G (tx 1 0) 1 = H := by
      have hd := dot_vel h radial_ne
      rw [tx_single_zero, single_one_dotProduct, ← tx_single_zero] at hd
      exact hd
    rw [sub_eq_iff_eq_add.mp (hi 1), ht, symm.apply 0 1]
    ring
  · rw [sub_eq_iff_eq_add.mp (hi i.succ.succ), add_comm, mul_comm f]
    rfl

lemma SheetLaw.targets (h : SheetLaw s u g r t) (ha : 1 ≤ a) (hg : Good g t s)
    {W : V 3 → Mat 4 4} {c : V 3 → ℝ} (hc : ContDiffAt ℝ a c 0)
    (he : ∀ᶠ x in 𝓝 0, W x = (s.Xjet u x)⁻¹ *
      (c x • (g (tx t (s.X x)))⁻¹) * (s.Xjet u x)⁻¹ᵀ) :
    Targets a r W ∧ ∃ d : ℝ, d < 0 ∧ W 0 0 1 = c 0 * d := by
  let H x := s.H u g t x 0
  let V := s.Hp u g t
  let spd (i j : Fin 4) x := W x i j
  let f x := spd 0 1 x - H x * spd 0 0 x
  have ha' : (a : ℕ∞ω) ≠ 0 := by simp; omega
  have hk : (a : ℕ∞ω) ≤ (a + 2 : ℕ) := Nat.cast_le.mpr (by omega)
  have ew : W =ᶠ[𝓝 0] fun x => c x • (s.metric u g t x)⁻¹ := by
    filter_upwards [he] with x hx
    rw [hx, metric, inv_pull, Matrix.mul_smul, Matrix.smul_mul]
  have cw : ContDiffAt ℝ a W 0 :=
    (hc.smul ((hg.cd_metric u hk).matrix_inv (hg.sliced_metric u).det_ne)).congr_of_eventuallyEq ew
  have cp (i j : Fin 4) : ContDiffAt ℝ a (spd i j) 0 :=
    contDiffAt_pi.mp (contDiffAt_pi.mp cw i) j
  have ch : ContDiffAt ℝ a H 0 := hg.cd_H u hk
  have dh := ch.differentiableAt ha'
  have dv : DifferentiableAt ℝ V 0 := (hg.cd_Hp u hk).differentiableAt ha'
  have cf : ContDiffAt ℝ a f 0 := (cp 0 1).sub (ch.mul (cp 0 0))
  have cs : ContDiffAt ℝ a (spd 0 1 + f) 0 := (cp 0 1).add cf
  have hz : H 0 = 0 := (h.hgood hg).zero
  have vz : V 0 = 0 := (h.hgood hg).vel
  have fz : f 0 = spd 0 1 0 := by simp only [f, hz, zero_mul, sub_zero]
  have vv : spd 1 1 =ᶠ[𝓝 0] H * (spd 0 1 + f) :=
    (ew.and (hg.metric_near u)).mono fun x hh => (raise_column hh.2 hh.1).2.1
  have av (i : Fin 2) :
      spd i.succ.succ 1 =ᶠ[𝓝 0] H * spd i.succ.succ 0 + (fun x => V x i) * f :=
    (ew.and (hg.metric_near u)).mono fun x hh => (raise_column hh.2 hh.1).2.2 i
  constructor
  · constructor
    · exact vv.self_of_nhds.trans (by rw [Pi.mul_apply, hz, zero_mul])
    · change pd 0 (spd 1 1) 0 = _ * spd 0 1 0
      have hr : pd 0 H 0 = r.κ := (h.hgood hg).radial
      rw [vv.pd_eq, pd_mul dh (cs.differentiableAt ha'), Pi.add_apply, fz, hz, hr]
      ring
    · apply jet_cut_zero
      exact ((h.H_jet hg).mul (.refl (cd_section cs))).congr
        (tendsto_section.eventually vv) (.of_forall fun _ => (zero_mul _).symm)
    · intro i
      exact (av i).self_of_nhds.trans (by simp [hz, vz])
    · intro i j
      have hz' : pd j.succ H 0 = 0 := by
        rw [pd_section dh, pd]
        change (fderiv ℝ (fun θ => s.H u g t (tx 0 θ) 0) 0) _ = 0
        rw [(h.H_jet hg).fderiv_eq ha]; simp
      have dp := (cp i.succ.succ 0).differentiableAt ha'
      have di := differentiableAt_pi.mp dv i
      have df := cf.differentiableAt ha'
      change pd j.succ (spd i.succ.succ 1) 0 = _ * spd 0 1 0
      rw [(av i).pd_eq, pd_add (dh.mul dp) (di.mul df), pd_mul dh dp, pd_mul di df,
        hz', hz, pd_apply dv, pd_section dv, fz, vz]
      have ej : pd j (fun θ => V (tx 0 θ)) 0 i = if i = j then r.b i else 0 :=
        congrFun (congrFun (congrArg Matrix.of.symm (h.hgood hg).jac) i) j
      simp [ej]
  · exact ⟨_, aff_neg (hg.sliced_metric u) radial_ne,
      fz.symm.trans (raise_column (hg.sliced_metric u) ew.self_of_nhds).1⟩

/-! ## Constant diagonal gauge -/

variable {d : Rates}

namespace Slot

variable (s d)

lemma dilate_A_mul (v : V 2) :
    (s.dilate d).A *ᵥ v = s.A *ᵥ (d.b * v) := by
  have h : Matrix.diagonal d.b *ᵥ v = d.b * v := funext (Matrix.mulVec_diagonal d.b v)
  rw [dilate_A, ← Matrix.mulVec_mulVec, h]

lemma dilate_profile (θ : V 2) :
    (s.dilate d).profile θ = s.profile (d.b * θ) := by
  rw [profile, dilate_y, dilate_P]; rfl

@[simp]
lemma dilate_pt : (s.dilate d).pt t = s.pt t := by
  rw [pt, dilate_X, mul_zero]; rfl

variable {s d}

lemma OK.dilate_q (hs : s.OK) (hd : d.normsOK) (θ : V 2) :
    (s.dilate d).q θ = s.q (d.b * θ) := by
  have ho := hs.dilate hd
  have hdif (w : V 2) : fderiv ℝ (s.dilate d).P θ w =
      fderiv ℝ s.P (d.b * θ) (d.b * w) := by
    obtain ⟨c, e, hc⟩ := exists_curve θ w
    have h := along ((s.dilate d).diff_P _) hc e.symm
    have hr := along (s.diff_P _) (hc.const_mul d.b) (congrArg _ e.symm)
    rw [dilate_P] at h ⊢
    exact h.unique hr
  apply vec_eq
  intro v
  have eq := hdif ((s.dilate d).A⁻¹ *ᵥ v)
  rw [ho.fderiv_P, hs.fderiv_P, ← dilate_A_mul, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ho.unit_det, Matrix.one_mulVec] at eq
  exact neg_inj.mp eq

lemma OK.dilate_slope (hs : s.OK) (hd : d.normsOK) :
    (s.dilate d).slope = s.slope := by
  rw [slope, hs.dilate_q hd, mul_zero]
  rfl

end Slot

lemma Good.dilate (hg : Good g t s) (hd : d.normsOK) : Good g t (s.dilate d) :=
  ⟨hg.ok.dilate hd, by rw [dilate_pt]; exact hg.reg, by rw [dilate_pt]; exact hg.cd⟩

lemma SheetLaw.dilate (h : SheetLaw s u g r t) (hs : s.OK) (hd : d.normsOK) :
    SheetLaw (s.dilate d) (u.dilate d.pure) g r t := by
  have jet (n : ℕ) : EqJet n (fun θ => d.b * θ) (fun θ => d.b * θ) 0 :=
    .refl (contDiffAt_const.mul contDiffAt_id)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine (h.scalar.comp_of_eq (jet _) (mul_zero _)).congr_left (.of_forall fun θ => ?_)
    rw [err, Slot.h, dilate_profile, hs.dilate_q hd, dilate_y, dilate_P]
    rfl
  · have hj := jet_mat s.A (h.motion.comp_of_eq (jet _) (mul_zero _))
    refine (jet_mat (s.dilate d).A⁻¹ hj).congr (.of_forall fun θ => ?_)
      (.of_forall fun θ => ?_)
    · dsimp only
      rw [hs.mul_drift, drift, G, dilate_profile, hs.dilate_q hd, dilate_y]
      rfl
    · dsimp only
      rw [mul_left_comm, ← dilate_A_mul, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ (hs.dilate hd).unit_det, Matrix.one_mulVec]
  · have he : (s.dilate d).hv g t 0 = s.hv g t 0 := by
      rw [hv, dilate_profile, hs.dilate_q hd, mul_zero]
      rfl
    rw [he, dilate_c, dilate_c, h.scale, show d.pure.κ = d.κ from rfl]
    ring

lemma Good.field_dilate (hg : Good g t s) (ha : 1 ≤ a) (hd : d.normsOK) (r : Rates) :
    field g r t (s.dilate d) = (field g r t s).dilate d.pure := by
  have hg' := hg.dilate hd
  apply ext_X
  · exact (hg'.law ha rfl).unique hg'.ok ((hg.law ha rfl).dilate hg.ok hd)
  · rw [field_spin, dilate_spin, field_spin, dilate_pt, hg.ok.dilate_slope hd,
      show d.pure.ω = 0 from rfl, add_zero]

lemma field_addSpin_eq (g : Met) (r : Rates) (t : ℝ) (s : Slot a) (φ : ℝ) :
    field g r t (s.addSpin φ) = field g r t s := by
  have he : (s.addSpin φ).profile = s.profile := by
    funext θ
    simp only [profile_eq, addSpin_X]
  have hg : (s.addSpin φ).G g t = s.G g t := by
    funext θ
    rw [G, he, addSpin_q]
    rfl
  simp only [field, hg, Slot.h, hv, he, addSpin_q, addSpin_pt, addSpin_slope,
    addSpin_c, addSpin_A]

/-! ## Change of Hamiltonian by a shift -/

lemma vel_congr {F G : Mat 4 4} (hf : Sliced F) (hg : Sliced G) (he : ham F = ham G)
    {p : V 3} (hp : p ≠ 0) : Bichar.vel F p = Bichar.vel G p := by
  apply vec_eq
  intro w
  rw [dotProduct_comm, dotProduct_comm (Bichar.vel G p), ← fderiv_ham hf hp,
    ← fderiv_ham hg hp, he]

lemma SheetLaw.ham_congr {f : Met} {v : Slot a}
    (h : SheetLaw s u g r t) (hg : Good g t s) (hf : Good f t s)
    (he : ∀ᶠ x in 𝓝 0, ham (s.metric v f t x) = ham (s.metric u g t x)) :
    SheetLaw s v f r t := by
  have hh : (fun x => s.H v f t x 0) =ᶠ[𝓝 0] fun x => s.H u g t x 0 :=
    he.mono fun _ e => congrFun e _
  have hv : s.Hp v f t =ᶠ[𝓝 0] s.Hp u g t := by
    filter_upwards [he, hf.metric_near v, hg.metric_near u] with x e hf' hg'
    exact congrArg sp (vel_congr hf' hg' e radial_ne)
  have hc := hg.ok.c_pos.ne'
  refine ⟨⟨h.scalar.congr_left ?_, h.motion.congr_left ?_⟩, ?_⟩
  · filter_upwards [tendsto_section.eventually hh, hf.H_section v, hg.H_section u]
      with θ e ef eg
    rw [ef, eg] at e
    exact div_left_inj' hc |>.mp e
  · exact (hf.Hp_section v).symm.trans ((hv.comp_tendsto tendsto_section).trans (hg.Hp_section u))
  · have e := hh.pd_eq.trans (h.hgood hg).radial
    rw [hf.radial_H, div_eq_iff hc] at e
    rw [mul_sub, mul_comm, mul_comm s.c r.κ, ← e]
    exact (sub_sub_cancel ..).symm

lemma Good.field_ham_shift {f : Met} (hg : Good g t s) (hf : Good f t s) (ha : 1 ≤ a)
    {w : Slot a}
    (he : ∀ᶠ x in 𝓝 0, ∀ p : V 3, p ≠ 0 →
      ham (f (tx t (s.X x))) p = ham (g (tx t (s.X x))) p + p ⬝ᵥ w.X x) (r : Rates) :
    (field f r t s).X = Slot.X (field g r t s + w) := by
  let v := field g r t s
  refine (hf.law ha rfl).unique hf.ok ((hg.law ha rfl).ham_congr hg hf ?_)
  filter_upwards [he, hg.sliced_near, hf.sliced_near] with x e hg' hf'
  funext p
  obtain ⟨q, rfl⟩ : ∃ q, (s.DX x)ᵀ *ᵥ q = p := by
    refine ⟨(s.DX x)⁻¹ᵀ *ᵥ p, ?_⟩
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ (hg.ok.unit_DX x),
      Matrix.transpose_one, Matrix.one_mulVec]
  rw [hf.ok.ham_map _ hf', hg.ok.ham_map _ hg']
  by_cases hq : q = 0
  · simp [hq]
  have hv : Slot.X (v + w) x = v.X x + w.X x := (lin_X x).map_add v w
  rw [e q hq, hv, dotProduct_add]
  exact add_sub_add_right_eq_sub ..

lemma Good.field_conformal_X {f : Met} (hg : Good g t s) (hf : Good f t s) (ha : 1 ≤ a)
    (he : ∀ᶠ z in 𝓝 (s.pt t), ∃ c : ℝ, 0 < c ∧ f z = c • g z) (r : Rates) :
    (field f r t s).X = (field g r t s).X := by
  rw [hg.field_ham_shift hf ha (w := 0), add_zero]
  filter_upwards [(tendsto_X ..).eventually he] with x hx p hp
  have hz : Slot.X (a := a) 0 x = 0 := (lin_X x).map_zero
  rcases hx with ⟨c, hc, e⟩
  rw [e, ham_scale hc, hz, dotProduct_zero, add_zero]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame
