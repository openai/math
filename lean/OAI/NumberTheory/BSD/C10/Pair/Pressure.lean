module
public import OAI.NumberTheory.BSD.C10.Pair.Volumes
public import OAI.NumberTheory.BSD.C10.Query.API
public import OAI.NumberTheory.BSD.C10.DSL.Covariance
public import OAI.NumberTheory.BSD.C10.Project.CapFinite
import OAI.NumberTheory.BSD.C09.Quaternion.Basic

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10.Pair
open QHerm HeckeWeil.AR ShaFiniteness Stage Filter Topology
open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace

variable {I : Idx} {e : Engine} {E : e.External}

abbrev Shape (e : Engine) (I : Idx) (E : e.External) :=
  Formula e (site.pow I).cfg E

abbrev rank (S : QHerm I) : Shape e I E → ℝ :=
  (site.pow I).rank (cov S)

abbrev w (S : QHerm I) (x : QCol I) : ℝ → Penalty (Shape e I E) → ℝ :=
  (site.pow I).W (cov S) (motion I * x)

abbrev f (t : Shape e I E) (S : QHerm I) (x : QCol I) :=
  capCost (rank S) (w S x) t

def m (t : Static e I E) (η : ℝ) (S : QHerm I) : ℝ :=
  rank S (top t) - rank S (bot t η)

/-- Unsampled first-variation matrix. -/
structure Tangent (t : Static e I E) (η : ℝ) (S q : QHerm I) : Prop where
  deriv (D : QHerm I) (hD : 0 ≤ D) :
    HasDerivWithinAt (fun z : ℝ => m t η (S + z • D)) ⟪q,D⟫ (Set.Ici 0) 0
  tends (x : QCol I) : Tendsto (fun r => f (bot t η) S x r r) atTop (𝓝 (q.eval x))

class Balance (e : Engine) : Prop where
  zero {I : Idx} {E : e.External} (t : Static e I E) {S : QHerm I} (h : Room S)
    (x : QCol I) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    f (top t) S x r s = 0
  tan {I : Idx} {E : e.External} (t : Static e I E) (η : ℝ) {S : QHerm I}
    (h : Room S) : ∃ q, Tangent t η S q

variable {S : QHerm I} {x : QCol I} {r : ℝ}

/-- Reading pressure on a probe. -/
def Probe.Reads (p : Probe e S x r) : Prop :=
  ∀ {E : e.External} (u : Shape e I E) (l : NNReal),
    len (e.pull p.ask (p.ticket l) (u.eval p.j.hom).lim) =
      (e.sec p.q.cfg).lim.vol * w S x r (Penalty.one l u)


private theorem mask [e.Queryable] (m : PConfig) (q : Shot.At m.A)
    {E : e.L.Obj} (u : ((e.sec m.cfg).lim ⊗ₒ E).Cut) (l : NNReal)
    {d : ℝ} (hd : 0 < d) :
    len (e.pull (q.face m.cfg d) (q.s.exit d (.front l)) u) =
      e.rawW m q (e.a * (d - m.floor.eval q.col)) (Penalty.one l u) := by
  simpa [Engine.rawMask] using e.rawW_mask m q hd
    (show Tags.Apart [(.front l, u)] by simp [Tags.Apart])

theorem reader [CovarianceLaws] [QueryAPI] [e.Good] [e.N.Master] [e.Queryable]
    (h : Room S) (x : QCol I) (hr : 0 < r) :
    ∃ p : Probe e S x r, p.Reads := by
  let b := motion I * x
  let p := site.pow I
  obtain ⟨D,hD⟩ := exists_gt (max 0 (((cov S - (show QHerm (I × Bool) from p.floor))⁻¹).eval b + 1))
  let Y : QHerm (p.grow .unit).A := (cov S).aug b D
  have ok : (p.grow .unit).OK Y :=
    (PConfig.ok_grow_aug_iff ..).mpr
      ⟨h.ok, lt_sub_iff_add_lt.mpr ((le_max_right ..).trans_lt hD)⟩
  let ep := p.toGrow .unit
  obtain ⟨⟨m,v,hv⟩⟩ := ok.model
  let pin := Function.Embedding.inr.trans v.anc
  let j := ep.view.trans v
  let d := r / e.a + D
  have hd : 0 < d := add_pos (div_pos hr (apos e)) ((le_max_left ..).trans_lt hD)
  have hv' : j.cov = cov S := by rw [PConfig.View.trans_cov, hv]; rfl
  have link : m.floor.off j.anc pin = b := by
    change v.cov.off Sum.inl Sum.inr = _
    rw [hv]; rfl
  have diag : m.floor.submatrix pin = scalar D := by
    change v.cov.submatrix Sum.inr = _
    rw [hv]; rfl
  have eq : scalar d - m.floor.submatrix pin = scalar (r / e.a) := by
    rw [diag]
    ext _ _ : 2; simp [d]
  refine ⟨⟨⟨m,j⟩,h,hv',hr,d,hd,pin,coupled_motion j.anc pin x link,eq⟩, ?_⟩
  intro E u l
  let shot : Shot.At (p.grow .unit).A := Shot.unit.place .inr
  have key := e.rawW_realize ep shot (p.fresh_toGrow .unit) v ok hv r (Penalty.one l u)
  rw [Penalty.one_push, show ((Y.m * shot.col).submatrix ep.anc id) = b from
    Shot.link_unit (cov S) b D] at key
  rw [mul_comm]
  refine (mask m (shot.push v.anc) (u.eval j.hom).lim l hd).trans (Eq.trans ?_ key)
  have hval : m.floor.eval (shot.push v.anc).col = D := by
    rw [Shot.At.eval_push]
    change v.cov.eval shot.col = _
    rw [hv]
    exact Shot.eval_unit _ _ _
  rw [hval, show d - D = _ from add_sub_cancel_right .., mul_div_cancel₀ _ (apos e).ne']
  rfl

namespace Probe
variable (p : Probe e S x r) {s s' : ℝ}

theorem sq : p.perm.Square (p.perm.addOrd _ _) p.askOld p.ask :=
  p.perm.square_addOrd (Attach.list p.g) (fun _ => p.pin)

def band (s : ℝ) := p.ticket (r+s).toNNReal

theorem band_mono : Monotone p.band := by
  intro s s' hs
  refine ⟨fun _ => ?_, fun i => Empty.elim i⟩
  change Portion.Inside (.front (r+s).toNNReal) (.front (r+s').toNNReal)
  refine ⟨le_rfl, ?_⟩
  rw [Portion.finish_front, Portion.finish_front]
  gcongr

variable (hp : p.Reads)
include hp

theorem len_diff (t : Static e I E) (η : ℝ) (hs : 0 ≤ s) (hs' : s ≤ s') :
    (e.sec p.q.cfg).lim.vol * (f (bot t η) S x r s' - f (bot t η) S x r s) =
      len (e.pull p.ask (p.band s) (p.K t η)) -
        len (e.pull p.ask (p.band s') (p.K t η)) := by
  simp only [Show.K, band, hp (bot t η), f, capCost,
    Real.coe_toNNReal _ (add_nonneg p.hr.le hs),
    Real.coe_toNNReal _ (add_nonneg p.hr.le (hs.trans hs'))]
  ring

theorem len_T [DSL] [e.Good] [e.N.Master] [Balance e]
    (t : Static e I E) (hs : 0 ≤ s) :
    len (e.pull p.ask (p.band s) (p.T t)) = r * len (p.T t) := by
  rw [band, Show.T, hp, Real.coe_toNNReal _ (add_nonneg p.hr.le hs),
    ← sub_eq_zero.mp (Balance.zero t p.room x p.hr.le hs),
    PConfig.len_eval _ p.j, p.hv, mul_left_comm]

end Probe

variable [e.Good] [e.N.Master] [e.Queryable] [QueryAPI]

theorem Room.w_ok (h : Room S) (x : QCol I) :
    PressureOK (rank S) (w S x (e := e) (E := E)) :=
  QueryAPI.W_ok h.ok _

variable [Balance e] {s s' : ℝ}

theorem f_le (t : Static e I E) (η : ℝ) (h : Room S) (x : QCol I)
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    f (bot t η) S x r s ≤ s * m t η S := by
  have H := (h.w_ok x).capCost_move (bot t η) (top t) (add_nonneg hr hs)
  have hz := Balance.zero t h x hr hs
  unfold f at hz
  rwa [hz,
    inf_eq_left.mpr (bot_le_top t η), sub_self, mul_zero, zero_add, sub_zero] at H

variable [DSL]

theorem coarse (t : Static e I E) (η : ℝ) (h : Room S) (hr : 0 < r)
    (hs : e.a * ‖x‖^2 ≤ s) (hs' : s ≤ s') :
    f (bot t η) S x r s = f (bot t η) S x r s' := by
  have hs₀ : 0 ≤ s := (by positivity : 0 ≤ (e.a : ℝ) * ‖x‖^2).trans hs
  refine le_antisymm ((h.w_ok x).capCost_mono_right _ (add_nonneg hr.le hs₀) hs') ?_
  obtain ⟨p,hp⟩ := reader (e := e) h x hr
  rw [← sub_nonpos, ← mul_le_mul_iff_right₀ (e.sec_pos p.q),
    p.len_diff hp _ _ hs₀ hs', mul_zero, sub_nonpos]
  exact p.pressure_coarse _ _ p.sq (p.band_mono hs')
    ((p.len_T hp t hs₀).trans (p.len_T hp t (hs₀.trans hs')).symm)
    (p.coarse_zero _ (by rw [Real.coe_toNNReal _ (add_nonneg hr.le hs₀)]; gcongr))

section Two

variable (e) (n : ℕ) {η : ℝ} {S : QHerm Bool}

theorem fine (hη : η ∈ Set.Ioc 0 2) (h : Room S) (x : QCol Bool)
    (hr : 0 < r) (hs : s = (targetForm e.a S).eval x) (hs' : s ≤ s') :
    f (bot (lump e n) η) S x r s' - f (bot (lump e n) η) S x r s ≤
      (η ^ e.a)^2 * S.det ^ e.a * shortVol e.N n S x := by
  have hs₀ : 0 ≤ s := by
    rw [hs, ← eval_zero x]
    exact (targetForm_pd h.pd e.N.pos).nonneg x
  obtain ⟨p,hp⟩ := reader (I := two) (e := e) h x hr
  rw [← mul_le_mul_iff_right₀ (e.sec_pos p.q), p.len_diff hp _ _ hs₀ hs']
  refine (p.pressure_fine _ _ p.sq (p.band_mono hs')
    ((p.len_T hp _ hs₀).trans (p.len_T hp _ (hs₀.trans hs')).symm)
    ((p.len_T hp _ hs₀).trans (p.len_probe n).symm)).trans ?_
  rw [Probe.band, p.short_probe n _ (by rw [Real.coe_toNNReal _ (add_nonneg hr.le hs₀), hs]),
    cost_vol hη, p.vol_old _ p.hv h.pd, show Fintype.card two = 2 from rfl]
  exact (by ring : _ = _).le

omit [e.Queryable] [QueryAPI] [Balance e] in
section

theorem m_upper (hη : η ∈ Set.Ioc 0 2) (h : Room S) :
    m (lump e n) η S ≤ (η ^ e.a)^2 * S.det ^ e.a * freeVol e.N n S := by
  obtain ⟨z⟩ := CovarianceLaws.model (Room.ok (I := two) h)
  let b : Show two := ⟨_,z.view⟩
  rw [← mul_le_mul_iff_right₀ (e.sec_pos z.q), m, mul_sub, rank,
    ← z.len_eval, ← z.len_eval]
  refine (b.mass_barrier (lump e n) η).trans ?_
  have hv : b.j.cov = cov S := z.cov
  rw [b.oldT_lump _ n hv h.pd, cost_vol hη, b.vol_old _ hv h.pd,
    show Fintype.card two = 2 from rfl, show z.q = b.q from rfl]
  exact (by ring : _ = _).le

theorem m_corner (hη : η ∈ Set.Ioc 0 2) (h : Room (cornerS η)) :
    m (lump e n) η (cornerS η) = fixedVol e.N n := by
  obtain ⟨z⟩ := CovarianceLaws.model (Room.ok (I := two) h)
  let b : Show two := ⟨_,z.view⟩
  apply mul_left_cancel₀ (e.sec_pos z.q).ne'
  rw [m, mul_sub, rank, ← z.len_eval, ← z.len_eval]
  exact ((congrArg (_ - ·) (b.corner_lump _ n hη z.cov)).trans (sub_zero _)).trans
    (b.T_lump _ n z.cov)

end
end Two

omit [e.Queryable] [QueryAPI] [Balance e] in
section

theorem rank_static (t : Static e I E) (h : Room S) :
    rank S (top t) = (base.pow I).rank (static I) t := by
  rw [rank, top, PConfig.Emb.rank_tr _ h.ok, cov_base]
  rfl

theorem cont_m (t : Static e I E) (η : ℝ) (h : Room S) :
    ContinuousAt (m t η) S :=
  ((PConfig.rank_continuousAt _ _ h.ok).sub
    (PConfig.rank_continuousAt _ _ h.ok)).comp cov_continuous.continuousAt

end

omit [e.Good] [e.N.Master] [e.Queryable] [QueryAPI] [Balance e] [DSL] in
theorem m_nonneg (t : Static e I E) (η : ℝ) (S : QHerm I) :
    0 ≤ m t η S :=
  sub_nonneg.mpr (PConfig.rank_mono _ _ (bot_le_top t η))

omit [QueryAPI] [DSL] in
theorem cov_mono : Monotone (cov (I := I.carrier)) := by
  intro S S' h
  have H := cov_add S (S'-S)
  rw [add_sub_cancel] at H
  rw [H]
  exact le_add_of_nonneg_right (cong_nonneg (sub_nonneg.mpr h) _)

omit [Balance e] in
theorem f_compare (t : Static e I E) (η : ℝ) (x : QCol I) {S' : QHerm I}
    (h : Room S) (h' : Room S') (hle : S ≤ S') (hrs : 0 ≤ r+s) :
    f (bot t η) S' x r s - f (bot t η) S x r s ≤ s * (m t η S' - m t η S) := by
  have hp := QueryAPI.W_sub_le h.ok (cov_mono hle) (motion I * x) r
    (Penalty.one (r+s) (bot t η))
  rw [Penalty.one_sum, max_eq_left hrs] at hp
  rw [m, m, rank_static t h', rank_static t h]
  unfold f capCost rank w
  linear_combination hp

end OAI.NumberTheory.BSD.C10.Pair
