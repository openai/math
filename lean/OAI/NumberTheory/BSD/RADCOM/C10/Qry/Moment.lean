module

public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Pressure
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import OAI.NumberTheory.BSD.RADCOM.C10.Kernel.Room
import OAI.NumberTheory.BSD.RADCOM.C10.Kernel.Joint
import OAI.NumberTheory.BSD.RADCOM.C09.Matrix.Saturation
import OAI.NumberTheory.BSD.RADCOM.HMat.Tactic
import OAI.NumberTheory.BSD.RADCOM.HMat.DetBlock
import OAI.NumberTheory.BSD.RADCOM.C10.PP.InstallJoint
import OAI.NumberTheory.BSD.RADCOM.Pressure.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Slope
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Law

/-!
# First moments

After actual query on the core, all shifted slopes tend to zero in
first moment; also after tensoring in bounded neutral exterior width.
The upper estimate is a trial at the variance threshold; the lower estimate
comes from secants. The latter also works when introducing an orthogonal atom.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C10.Room
open Sheet OAI.NumberTheory.HeckeWeil.AR Filter Topology C09

variable [UPTheory] {W : Coh} [W.Core] {G : QGroup} {a : ℕ} (r : Room W G a) [r.Good]

variable {d : Desk}

private lemma small_trial (hd : d.P.base.PosDef) {v : Ind d.I}
    (hb : v.b = r.limit.M d.P.floor v.col) (k) :
    len (r.limit.atom d.shade (d.qatom v k)) = 0 := by
  let B : Solo d.I Unit := ⟨fun _ => v, (v.atom k).ink⟩
  have hw : widths r.limit.a (B.res r.limit.a d.P.floor) () = 0 := by
    rw [widths, Solo.res, HMat.diagonal_sub, HMat.diagonal_diag]
    have ht : (d.P.floor.pull B.asks).tr = (d.P.floor.pull B.asks).diagonal () := by
      rw [HMat.tr_fintype, Fintype.sum_unique]
    rw [← ht]
    change _ * (v.b / _ - d.P.floor.quad v.col) = 0
    have ha : (r.limit.a : ℝ) ≠ 0 := (Nat.cast_pos.mpr r.pos).ne'
    rw [hb, Kit.M, mul_div_cancel_left₀ _ ha, sub_self, mul_zero]
  have j : d.Joint (.refl d.I) B.atom (d.qatom v k) :=
    by simpa only [Ind.map_refl] using! d.qatomJoint (.refl _) v k
  let : IsEmpty B.atom.spr.J := inferInstanceAs (IsEmpty Empty)
  rw [r.limit.len_joint_of_calib j hd, r.limit.vol_no_spread, Desk.seen,
    show d.P.floor.select (Function.Embedding.refl d.I) = _ from HMat.select_id _,
    B.atom_res_lr, Kit.Stamp.indVol_eq (s := r.limit) (S := r.sky) (r.stamp_limit)]
  change _ * r.sky.center 0 (B.res r.limit.a d.P.floor) = 0
  erw [r.sky.center_subsingleton _ (), hw, max_self, mul_zero]

private lemma tendsto_call (hd : d.P.base.PosDef) (σ : d.I → Signal)
    {y : NW → W.N.Ob} (hy : UP.Fits NW.ul y) :
    Tendsto (fun i => (r.testD d i (ask σ i) (y i)).slope.call 0) NW.ul (𝓝 0) := by
  let M := r.limit.M d.P.floor (sigCol σ)
  let v : Ind d.I := ⟨σ, M, M, r.limit.M_nonneg hd.inv.nonneg _, le_rfl⟩
  have hb : v.b = r.limit.M d.P.floor v.col + 0 := by rw [add_zero]; rfl
  have h := r.trial_result hy rfl hb (p := .empty) (Fits.empty (lo := 0))
    (us := fun i => Empty.elim i) (fun i => Empty.elim i) 0
  have hle : r.limit.atom d.shade (d.qatom v 0) ≤
      (d.board r.limit * r.limit.full v 0).full := by
    rw [← Kit.board_qatom]
    exact Kit.atom_le ..
  rw [Kit.len_trial_empty _ _ _ _ _ hle, r.small_trial hd (v := v) rfl, zero_mul] at h
  refine h.congr fun i => ?_
  rw [(r.testD_full ..).call]
  have e : realPens (Pens.empty (L := r.limit.N.Cut)).w
      (fun j => Empty.elim j) i = Pens.empty (L := W.G.Cut) :=
    Pens.ext rfl (funext fun j => Empty.elim j)
  rw [e, Deg.P_empty, neg_zero]

omit [UPTheory] in
private lemma secSlope (v q : ℝ) (n : ℕ) :
    Tendsto (fun t => - ((v * (1 + t*q) ^ n - v) / t))
      (𝓝[>] 0) (𝓝 (-(n*q*v))) := by
  have h : HasDerivAt (fun t => v * (1 + t*q) ^ n) (n*q*v) 0 := by
    rw [mul_comm _ v]
    apply HasDerivAt.const_mul
    simpa using! ((((hasDerivAt_id' (0:ℝ)).mul_const q).const_add 1).pow n)
  simpa [div_eq_inv_mul] using h.tendsto_slope_zero_right.neg

private lemma lower (d : Desk) (A : Atom d.I) (σ : d.I → Signal)
    (volume : ∀ t : ℝ, 0 < t →
      r.limit.vol A.bg (A.raw r.limit.a + .block (.block (t • (sigCol σ).cov) 0 0) 0 0) =
      r.limit.vol A.bg (A.raw r.limit.a) *
        (1 + t * d.P.floor.quad (sigCol σ)) ^ r.limit.a)
    (c : ℝ) (hc : c < 0) :
    ∀ᶠ i in (NW.ul : Filter NW),
      let U := r.query i d.shade A (ask σ i)
      c < W.deg ((r.kit i).board d.shade A).widen U + r.shift d i (ask σ i) * len U := by
  let v := len (r.limit.atom d.shade A)
  let m := r.limit.M d.P.floor (sigCol σ) * v
  obtain ⟨b,hb,hb'⟩ := exists_between (show c - m < -m by linarith)
  obtain ⟨t,ht,he⟩ := ((eventually_mem_nhdsWithin).and
    ((secSlope v (d.P.floor.quad (sigCol σ)) r.limit.a).eventually
      (lt_mem_nhds hb'))).exists
  have h₁ := r.query_secant d.shade A σ (sigCol σ) (fun i => rfl) ht (c := b)
  have hv : v = r.limit.vol A.bg (A.raw r.limit.a) := r.limit.len_atom ..
  erw [volume t ht, ← hv] at h₁
  have h₂ : Tendsto (fun i =>
      (r.kit i).M d.P.floor (pulseCol (ask σ i)) * len (r.query i d.shade A (ask σ i)))
      NW.ul (𝓝 m) :=
    (r.tendsto_variance _ _).mul (r.query_len _ _ _)
  filter_upwards [h₁ he, h₂.eventually (lt_mem_nhds (sub_lt_comm.mp hb))] with i hi gi
  dsimp only
  rw [shift, add_mul, ← add_assoc]
  exact (sub_lt_iff_lt_add'.mp gi).trans (add_lt_add_left hi _)

omit [UPTheory] in
private lemma update {I : Type} [Fintype I] {B : HMat I} (h : B.PosDef)
    (x : QCol I) {t : ℝ} (ht : 0 < t) :
    (B + t • x.cov).PosDef ∧
    (B + t • x.cov).det = B.det * (1 + t * B⁻¹.quad x) := by
  constructor
  · exact h.of_le (le_add_of_nonneg_right (smul_nonneg ht.le (QMat.cov_nonneg x)))
  · rw [HMat.det_update h.isUnit, abs_of_nonneg]
    exact add_nonneg zero_le_one (mul_nonneg ht.le (HMat.quad_nonneg h.inv.nonneg _))

private lemma dev_base (hd : d.P.base.PosDef) (σ : d.I → Signal)
    {y : NW → W.N.Ob} (hy : UP.Fits NW.ul y) :
    Tendsto (fun i => (r.testD d i (ask σ i) (y i)).slope.dev 0) NW.ul (𝓝 0) := by
  refine tendsto_order.2 ⟨fun b hb => .of_forall (fun _ => hb.trans_le (SLaw.dev_nonneg ..)), ?_⟩
  intro b hb
  obtain ⟨c,hc,hc'⟩ := ((eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Iio 0)).and
    (((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const (UP.ob NW.ul y).rk).eventually
      (lt_mem_nhds (show -b < 0 * _ by rw [zero_mul]; exact neg_lt_zero.mpr hb)))).exists
  have hs : ∀ᶠ i in (NW.ul : Filter NW),
      2 * (r.testD d i (ask σ i) (y i)).slope.call 0 - c * (y i).rk < b :=
    (((r.tendsto_call hd σ hy).const_mul 2).sub (hy.rep.rk.const_mul c)).eventually
      (gt_mem_nhds (by rw [mul_zero, zero_sub]; exact neg_lt.mp hc'))
  have hl : ∀ᶠ i in (NW.ul : Filter NW),
      c < W.deg (d.board (r.kit i)).widen (r.zone d i (ask σ i)) +
        r.shift d i (ask σ i) * len (r.zone d i (ask σ i)) := by
    refine r.lower d d.atom σ ?_ c hc
    intro t ht
    obtain ⟨hp,hdet⟩ := update hd (sigCol σ) ht
    rw [Desk.atom, r.limit.vol_pert_pins _ _ hp, r.limit.vol_pins _ _ hd, hdet, mul_pow]
    rfl
  filter_upwards [hs,hl] with i hi h
  apply lt_of_le_of_lt _ hi
  rw [← SLaw.call_add_put, SLaw.put_eq, (r.testD_full ..).moment,
    mul_zero, sub_zero, r.deg_domain, ← add_sub_assoc, two_mul]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right h.le (y i).rk_nonneg) _

public theorem moments : r.Moments where
  testD_dev _ hd σ _ hy := r.dev_base hd σ hy
  orth {d} hd _ _ {f} B {σ} hz := by
    apply r.lower
    intro t ht
    let x := sigCol σ
    obtain ⟨hp,hdet⟩ := update hd x ht
    let A := d.P.base
    let C := A + t • x.cov
    let F := QMat.select f
    have hz' : F * (A⁻¹.mat * x) = 0 := hz
    have hs : C⁻¹.select f = A⁻¹.select f := by
      have h : C.mat * (A⁻¹.mat * F.adj) = F.adj := by
        unfold C
        hmat [hz', (show A.PosDef from hd).mul_inv]
      unfold F at h
      hmat [h, (show C.PosDef from hp).inv_mul]
    have hr : (B.map f).res r.limit.a C⁻¹ = (B.map f).res r.limit.a d.P.floor := by
      rw [B.res_map, B.res_map, hs]
      rfl
    rw [Desk.combine]
    erw [r.limit.vol_pert_withPins (B.map f) d.P (pinTint d.paint) hp,
      r.limit.vol_withPins (B.map f) d.P (pinTint d.paint) hd,
      hr, hdet, mul_pow, mul_right_comm]
    rfl

end OAI.NumberTheory.BSD.RADCOM.C10.Room

namespace OAI.NumberTheory.BSD.RADCOM.C10.Room

public theorem signalStep [TensorPressureTheory] : SignalStep where
  signal := by
    intro _ W _ _ G _ a r _ _ _ _ _ _
    have hm := r.moments
    exact ⟨hm, r.rawPress⟩

end OAI.NumberTheory.BSD.RADCOM.C10.Room
