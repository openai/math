module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Boot.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Static.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Host.Max
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Geometry
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Time on the band

The simple ratio of face defining functions has all the properties we need
on the faces. Moreover, on the static tail it's exactly the intended
coordinate. We establish strict conditions and then interpolate
to interior time with no loss at these boundaries. See `Dial`, `Good.dial`
for the resulting clock, from 0 at the bottom to 1 at the gate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Boot.Band

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise

variable {D : Band} {k : ℕ} {p : V 4}

@[expose] public section
open SmoothBranching.Extensions

lemma below_infty : (k : ℕ∞ω) < ∞ := by
  rw [← WithTop.coe_natCast]
  exact WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top _)

/-- The band hypotheses together with positive regularity order. -/
structure Good (D : Band) (k : ℕ) : Prop extends D.Ok k where
  order : (k : ℕ∞ω) ≠ 0

def radius (p : V 4) := rad (sp p)

lemma d_coord (p v : V 4) : fderiv ℝ (fun q => q 0) p v = v 0 :=
  congrArg (fun l : V 4 →L[ℝ] ℝ => l v) (ContinuousLinearMap.proj (0 : Fin 4) |>.fderiv)

lemma continuous_radius : Continuous radius :=
  continuous_rad.comp continuous_sp

lemma sp_mark (D : Band) (z) : sp (D.mark z) = D.x z := sp_tx ..

lemma β_mark (D : Band) (z) : D.β (D.mark z) = 0 := by simp [β, mark]

lemma mark_of_base (hp : D.β p = 0) : D.mark (D.x.symm (sp p)) = p := by
  rw [mark, D.x.apply_symm_apply, ← sub_eq_zero.mp hp, tx_sp]

namespace Good
variable (ok : Good D k)
include ok

lemma last_cut : D.last < D.cut := left_lt_add_div_two.mpr ok.gap

lemma cut_hi : D.cut < D.hi := add_div_two_lt_right.mpr ok.gap

lemma isClosed : IsClosed D.K := by
  refine isClosed_iff_frequently.mpr fun p hp ↦ ?_
  obtain ⟨r, hr⟩ := exists_gt (radius p)
  exact (isClosed_iff_frequently.mp (ok.compact r).isClosed p
    (hp.and_eventually (continuous_radius.continuousAt.eventually (ge_mem_nhds hr)))).1

lemma sliced (hp : p ∈ D.K) : Sliced (D.g p) :=
  (ok.vac hp).self_of_nhds.sliced

lemma good (hp : p ∈ D.K) : (D.cone p).Good := (ok.sliced hp).good

lemma cont_cone (hp : p ∈ D.K) : ContinuousAt D.cone p :=
  (ok.vac hp).self_of_nhds.cd.continuousAt.tendsto.cone_ofSlice (ok.sliced hp)
    ((ok.vac hp).mono fun _ h ↦ h.sliced.isSymm)

lemma bounds (hp : p ∈ D.K) : 0 ≤ D.β p ∧ D.G ≤ D.Y p ∧ D.l p ≤ D.hi :=
  (ok.local_iff hp).self_of_nhds.mp hp

lemma cont_l (hp : p ∈ D.K) : ContinuousAt D.l p :=
  (ok.cont hp).self_of_nhds

lemma cd_β : ContDiff ℝ k D.β :=
  (contDiff_apply ℝ ℝ _).sub (ok.cd_b.comp contDiff_sp)

lemma cd_mark : ContDiff ℝ k D.mark :=
  (ok.cd_b.comp (ok.cd_x.of_le below_infty.le)).tx (ok.cd_x.of_le below_infty.le)

/-- A bottom point away from the side has a margin. -/
lemma nhds_mark {z} (hz : D.mark z ∈ D.K) (h : D.l (D.mark z) < D.hi) :
    ∀ᶠ w in 𝓝 z, D.mark w ∈ D.K := by
  have gy : D.G < D.Y (D.mark z) := by
    refine (ok.bounds hz).2.1.lt_of_ne (fun e => ?_)
    exact (ok.apart ⟨hz, e.symm⟩).ne' (D.β_mark z)
  have hy := (ok.cd_y hz).continuousAt.eventually (le_mem_nhds gy)
  have hl := (ok.cont_l hz).eventually (ge_mem_nhds h)
  filter_upwards [ok.cd_mark.continuous.continuousAt.eventually
    ((ok.local_iff hz).and (hy.and hl))] with w hw
  exact hw.1.mpr ⟨(D.β_mark w).ge, hw.2⟩

end Good

/-! ### Strict conditions on a time variable -/

/-- Temporal tested directly on the derivative. -/
def Rising (D : Band) (t : V 4 → ℝ) (p : V 4) :=
  ∀ v, (D.cone p).causal v → v ≠ 0 → 0 < fderiv ℝ t p v

lemma rising_iff {t} : D.Rising t p ↔ (D.cone p).temporal (grad t p) := by
  simp only [Rising, Cone.temporal, grad_dot]

/-- Adjustment of a vector to lie in the kernel of a given covector. -/
def adj (v w : V 4) (l : V 4 →L[ℝ] ℝ) : V 4 :=
  l w • v - l v • w

lemma adj_kernel (v w l) : (l : V 4 →L[ℝ] ℝ) (adj v w l) = 0 := by
  simp only [adj, map_sub, map_smul, smul_eq_mul]
  exact sub_eq_zero.mpr (mul_comm ..)

/-- A transversality condition: time can increase while holding the side
label fixed. We also require increase of host time on the same vector.
Using an adjusted vector expresses this together with label regularity
(nonzero differential), as an open condition. -/
def Cross (l t : V 4 →L[ℝ] ℝ) :=
  ∃ v w, 0 < adj v w l 0 ∧ 0 < t (adj v w l)

/-- Strict conditions for a time variable: temporal for the whole band;
transverse to the side label in the collar. -/
structure Leads (D : Band) (t : V 4 → ℝ) (p : V 4) : Prop where
  rising : D.Rising t p
  cross : D.lo ≤ D.l p → Cross (fderiv ℝ D.l p) (fderiv ℝ t p)

section
open Cone.Extensions
variable {X : Type*} [TopologicalSpace X] {x : X}

lemma eventually_rising {t : X → V 4 → ℝ} {P : X → V 4}
    (hc : ContinuousAt (fun y => D.cone (P y)) x)
    (ht : ContinuousAt (fun y => fderiv ℝ (t y) (P y)) x)
    (h : D.Rising (t x) (P x)) :
    ∀ᶠ y in 𝓝 x, D.Rising (t y) (P y) := by
  have hg : ContinuousAt (fun y => grad (t y) (P y)) x :=
    continuousAt_pi.mpr fun _ => ht.clm_apply continuousAt_const
  simp only [rising_iff] at h ⊢
  exact hc.tendsto.eventually_temporal hg h

lemma Cross.eventually {l t : X → V 4 →L[ℝ] ℝ} (h : Cross (l x) (t x))
    (hl : ContinuousAt l x) (ht : ContinuousAt t x) :
    ∀ᶠ y in 𝓝 x, Cross (l y) (t y) := by
  obtain ⟨v, w, h₁, h₂⟩ := h
  have ha : ContinuousAt (fun y => adj v w (l y)) x :=
    ((hl.clm_apply continuousAt_const).smul continuousAt_const).sub
      ((hl.clm_apply continuousAt_const).smul continuousAt_const)
  filter_upwards [(continuousAt_pi.mp ha 0).eventually (lt_mem_nhds h₁),
    (ht.clm_apply ha).eventually (lt_mem_nhds h₂)] with y hy hy'
  exact ⟨v, w, hy, hy'⟩

end

variable {t : V 4 → ℝ}

lemma Good.near_rising (ok : D.Good k) (hp : p ∈ D.K)
    (ht : ContDiffAt ℝ k t p) (h : D.Rising t p) : ∀ᶠ q in 𝓝 p, D.Rising t q :=
  eventually_rising (P := id) (ok.cont_cone hp) (ht.continuousAt_fderiv ok.order) h

lemma Good.near_leads (ok : D.Good k) (hp : p ∈ D.K)
    (ht : ContDiffAt ℝ k t p) (h : D.Leads t p) : ∀ᶠ q in 𝓝 p, D.Leads t q := by
  have hr := ok.near_rising hp ht h.rising
  rcases lt_or_ge (D.l p) D.lo with hl | hl
  · filter_upwards [hr, (ok.cont_l hp).eventually (gt_mem_nhds hl)] with q hq hlt
    exact ⟨hq, fun hge => (not_lt.mpr hge hlt).elim⟩
  · have h' := (h.cross hl).eventually
      ((ok.collar hp hl).cd.continuousAt_fderiv ok.order)
      (ht.continuousAt_fderiv ok.order)
    exact (hr.and h').mono fun _ h => ⟨h.1, fun _ => h.2⟩

lemma CollarAt.space (c : D.CollarAt k p) : ∃ w, w 0 = 0 ∧ 0 < fderiv ℝ D.l p w := by
  obtain ⟨i, hi⟩ : ∃ i, grad D.l p (Fin.succ i) ≠ 0 := by
    by_contra! h
    exact c.cross (funext h)
  let w : V 4 := Pi.single i.succ 1
  have hz : w 0 = 0 := Pi.single_eq_of_ne (Fin.succ_ne_zero i).symm _
  rcases (show fderiv ℝ D.l p w ≠ 0 from hi).lt_or_gt with h | h
  · exact ⟨-w, show -(w 0) = 0 by rw [hz, neg_zero], by rw [map_neg]; exact neg_pos.mpr h⟩
  · exact ⟨w, hz, h⟩

lemma CollarAt.adj_pos (c : D.CollarAt k p) :
    ∃ v w, 0 < adj v w (fderiv ℝ D.l p) 0 := by
  obtain ⟨w, hw, h⟩ := c.space
  exact ⟨tx 1 0, w, by simpa only
    [adj, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, tx_zero, hw, mul_zero, mul_one, sub_zero]⟩

lemma Good.cross_null (ok : D.Good k) (hp : p ∈ D.K)
    (c : D.CollarAt k p) (ho : Bichar.Optical D.g D.l p) (h : D.Rising t p) :
    Cross (fderiv ℝ D.l p) (fderiv ℝ t p) := by
  -- Negative metric dual: causal and tangent to label.
  let v := -((D.g p)⁻¹ *ᵥ grad D.l p)
  have hv : (D.cone p).causal v := (ok.good hp).mono_iff.mp c.mono
  have hv0 : 0 < v 0 := neg_pos.mpr ho.2
  have hv' : v ≠ 0 := fun e => hv0.ne' (congrFun e 0)
  have hvK : fderiv ℝ D.l p v = 0 := by
    rw [← grad_dot, dotProduct_neg]
    exact neg_eq_zero.mpr ho.1
  obtain ⟨w, -, hw⟩ := c.space
  refine ⟨v, w, ?_⟩
  rw [adj, hvK, zero_smul, sub_zero, map_smul]
  exact ⟨mul_pos hw hv0, mul_pos hw (h _ hv hv')⟩

/-! ### Face ratio -/

def width (D : Band) (p : V 4) := D.β p + (D.Y p - D.G)

def ratio (D : Band) (p : V 4) := D.β p / D.width p

namespace Good
variable (ok : D.Good k)
include ok

lemma width_pos (hp : p ∈ D.K) : 0 < D.width p := by
  obtain ⟨h, h', -⟩ := ok.bounds hp
  rcases h'.eq_or_lt with e | lt
  · exact add_pos_of_pos_of_nonneg (ok.apart ⟨hp, e.symm⟩) (sub_nonneg.mpr h')
  · exact add_pos_of_nonneg_of_pos h (sub_pos.mpr lt)

lemma cd_width (hp : p ∈ D.K) : ContDiffAt ℝ k D.width p :=
  ok.cd_β.contDiffAt.add ((ok.cd_y hp).sub contDiffAt_const)

lemma cd_ratio (hp : p ∈ D.K) : ContDiffAt ℝ k D.ratio p :=
  ok.cd_β.contDiffAt.div (ok.cd_width hp) (ok.width_pos hp).ne'

lemma near_width (hp : p ∈ D.K) : ∀ᶠ q in 𝓝 p, 0 < D.width q :=
  (ok.cd_width hp).continuousAt.eventually (lt_mem_nhds (ok.width_pos hp))

end Good

lemma ratio_mem (h : 0 < D.width p) :
    D.ratio p ∈ Icc 0 1 ↔ 0 ≤ D.β p ∧ D.G ≤ D.Y p := by
  rw [mem_Icc, ratio, le_div_iff₀ h, zero_mul, div_le_iff₀ h, one_mul, width,
    le_add_iff_nonneg_right, sub_nonneg]

lemma ratio_zero (h : 0 < D.width p) : D.ratio p = 0 ↔ D.β p = 0 := by
  rw [ratio, div_eq_iff h.ne', zero_mul]

lemma ratio_one (h : 0 < D.width p) : D.ratio p = 1 ↔ D.Y p = D.G := by
  rw [ratio, div_eq_iff h.ne', one_mul, width, eq_comm, add_eq_left, sub_eq_zero]

namespace Good
variable (ok : D.Good k)
include ok

lemma ratio_bounds (hp : p ∈ D.K) : D.ratio p ∈ Icc 0 1 :=
  (ratio_mem (ok.width_pos hp)).mpr ⟨(ok.bounds hp).1, (ok.bounds hp).2.1⟩

lemma d_ratio (hp : p ∈ D.K) (v : V 4) :
    D.width p * fderiv ℝ D.ratio p v =
      fderiv ℝ D.β p v - D.ratio p * (fderiv ℝ D.β p v + fderiv ℝ D.Y p v) := by
  have h : D.β =ᶠ[𝓝 p] fun q => D.ratio q * D.width q :=
    (ok.near_width hp).mono fun _ h => (div_mul_cancel₀ _ h.ne').symm
  have dh := h.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_fun_mul ((ok.cd_ratio hp).differentiableAt ok.order)
    ((ok.cd_width hp).differentiableAt ok.order)] at dh
  have d' : fderiv ℝ D.width p = fderiv ℝ D.β p + fderiv ℝ D.Y p := by
    have db := ok.cd_β.contDiffAt (x := p) |>.differentiableAt ok.order
    have dy := (ok.cd_y hp).differentiableAt ok.order
    unfold width
    rw [fderiv_fun_add db (dy.sub_const _), fderiv_sub_const]
  rw [eq_sub_iff_add_eq', ← add_apply, ← d']
  conv_rhs => rw [dh]
  rfl

lemma d_base (hp : p ∈ D.K) (hb : D.β p = 0) (v : V 4) :
    D.width p * fderiv ℝ D.ratio p v = fderiv ℝ D.β p v := by
  rw [ok.d_ratio hp, (ratio_zero (ok.width_pos hp)).mpr hb, zero_mul, sub_zero]

lemma d_top (hp : p ∈ D.gate) (v : V 4) :
    D.width p * fderiv ℝ D.ratio p v = -fderiv ℝ D.Y p v := by
  rw [ok.d_ratio hp.1, (ratio_one (ok.width_pos hp.1)).mpr hp.2, one_mul,
    ← sub_sub, sub_self, zero_sub]

lemma base_leads (hp : p ∈ D.K) (hb : D.β p = 0) : D.Leads D.ratio p := by
  have h₁ : D.Rising D.ratio p := by
    intro v hv hv'
    rw [← mul_pos_iff_of_pos_left (ok.width_pos hp), ok.d_base hp hb, ← grad_dot]
    exact ok.base hp hb v hv hv'
  refine ⟨h₁, fun hl => ?_⟩
  have c := ok.collar hp hl
  cases h : D.closed
  · -- Here time agrees with host time to positive factor.
    have flat : D.β =ᶠ[𝓝 p] fun q => q 0 - D.b (sp p) :=
      (continuous_sp.continuousAt.eventually (c.flat h hb)).mono
        fun q hq => congrArg (q 0 - ·) hq
    obtain ⟨v, w, hpos⟩ := c.adj_pos
    refine ⟨v, w, hpos, ?_⟩
    rw [← mul_pos_iff_of_pos_left (ok.width_pos hp), ok.d_base hp hb,
      flat.fderiv_eq, fderiv_sub_const, d_coord]
    exact hpos
  · exact ok.cross_null hp c ((c.optical (.inl h)).self_of_nhds) h₁

lemma top_leads (hp : p ∈ D.gate) : D.Leads D.ratio p := by
  have h : D.Rising D.ratio p := by
    intro v hv hv'
    rw [← mul_pos_iff_of_pos_left (ok.width_pos hp.1), ok.d_top hp, ← grad_dot, ← neg_dotProduct]
    exact ok.top hp v hv hv'
  refine ⟨h, fun hl => ?_⟩
  have c := ok.collar hp.1 hl
  exact ok.cross_null hp.1 c ((c.optical (.inr hp)).self_of_nhds) h

end Good

/-! ### The static tail -/

open Static

def vertical : V 4 := Pi.single 0 1

lemma vertical_zero : vertical 0 = 1 := Pi.single_eq_same _ _
lemma vertical_ne : vertical ≠ 0 := fun h => one_ne_zero (vertical_zero.symm.trans (congrFun h 0))

structure FarAt (D : Band) (p : V 4) : Prop extends D.TailAt p where
  outer : Outer D.m (sp p)
  up : (D.cone p).causal vertical
  radial : ∀ v, (D.cone p).causal v → fderiv ℝ radius p v ≤ 0
  ratio : D.Leads D.ratio p
  ramp : ∀ᶠ q in 𝓝 p, bend D.m D.R q = Middle.ramp D.m D.G (tx (D.ratio q) (sp q))

/-- A radius beyond which we have the full tail description. -/
structure Shore (D : Band) (r : ℝ) : Prop where
  pos : 0 < r
  mark {z} : r < rad z → D.x z = z ∧ D.mark z ∈ D.K
  far {p : V 4} : p ∈ D.K → r < radius p → D.FarAt p

lemma Shore.mono {r r' : ℝ} (h : D.Shore r) (hr : r ≤ r') : D.Shore r' where
  pos := h.pos.trans_le hr
  mark h' := h.mark (hr.trans_lt h')
  far hp h' := h.far hp (hr.trans_lt h')

/-- Composition derivative at vertical vector. -/
lemma vertical_map {f : V 4 → V 4} {w} (hf : DifferentiableAt ℝ f p)
    (hw : HasDerivAt (fun u => f (tx u (sp p))) w (p 0)) :
    jacmat f p *ᵥ vertical = w := by
  rw [jacmat_mulVec]
  change pd 0 f p = _
  rw [← tx_sp p]
  exact (hasDerivAt_tx_left (by rwa [tx_sp])).unique hw

private lemma bend_vertical {m R} (h : DifferentiableAt ℝ (bend m R) p) :
    jacmat (bend m R) p *ᵥ vertical = -vertical := by
  apply vertical_map h
  simp only [bend, sp_tx, tx_zero]
  have e : -vertical = tx (-1) 0 := by rw [vertical, ← tx_single_zero, ← tx_neg, neg_zero]
  rw [e]
  exact ((hasDerivAt_id _).const_sub _).tx (hasDerivAt_const _ _)

/-- Orienting a pulled cone by checking one shared causal vector. -/
lemma orient {g : Mat 4 4} (hg : Sliced g) {c : Cone 4} (hc : c.Good)
    {a : ℝ} (ha : 0 < a) {M : Mat 4 4} (hm : M.det ≠ 0)
    (he : g = pull (a • c.g) M)
    (hv : c.causal (M *ᵥ vertical)) :
    ∀ v, (Cone.ofSlice g).causal v ↔ c.causal (M *ᵥ v) := by
  let c' := (c.scale a).pull M
  have eq (v) : c'.causal v ↔ c.causal (M *ᵥ v) :=
    ((c.scale a).pull_causal hm).trans (c.scale_causal ha)
  have hv' := (eq _).mpr hv
  have ng : bil g vertical vertical ≤ 0 := by
    rw [he]
    exact hv'.1
  have e : Cone.ofSlice g = c' := hg.good.eq_of_causal ((hc.scale ha).pull hm) he
    (hg.causal_iff.mpr ⟨ng, by rw [vertical_zero]; exact zero_le_one⟩) hv' vertical_ne
  exact fun v => by rw [e]; exact eq v

lemma d_comp {m n : ℕ} {x : V m} {f : V m → V n} {u : V n → ℝ}
    (hu : DifferentiableAt ℝ u (f x)) (hf : DifferentiableAt ℝ f x) (v) :
    fderiv ℝ (u ∘ f) x v = fderiv ℝ u (f x) (jacmat f x *ᵥ v) := by
  rw [fderiv_comp _ hu hf, jacmat_mulVec]; rfl

lemma mv_ne {n : ℕ} {M : Mat n n} (h : M.det ≠ 0) {v : V n} (hv : v ≠ 0) : M *ᵥ v ≠ 0 :=
  fun e => hv (Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))
    (e.trans (Matrix.mulVec_zero M).symm))

lemma cd_radius (hne : sp p ≠ 0) {k : ℕ∞ω} : ContDiffAt ℝ k radius p :=
  (contDiffAt_rad hne).comp p contDiff_sp.contDiffAt

private lemma radial_nonpos (hne : sp p ≠ 0) {v} (hv : 0 ≤ fderiv ℝ Far.t p v) :
    fderiv ℝ radius p v ≤ 0 := by
  have hp : 0 < radius p := rad_pos_iff.mpr hne
  have d := (cd_radius hne).differentiableAt one_ne_zero
  have h := (d.hasFDerivAt.log hp.ne').neg.fderiv
  change fderiv ℝ Far.t p = _ at h
  rw [h] at hv
  change 0 ≤ -((radius p)⁻¹ * _) at hv
  exact le_of_not_gt fun hh => (mul_pos (inv_pos.mpr hp) hh).not_ge (neg_nonneg.mp hv)

private lemma TailAt.edges (tail : D.TailAt p) :
    ∀ᶠ q in 𝓝 p,
      D.Y q = bend D.m D.R q 0 ∧
      D.β q = F D.m (sp q) - bend D.m D.R q 0 ∧
      D.width q = F D.m (sp q) - D.G := by
  filter_upwards [tail.Y, continuous_sp.continuousAt.eventually tail.bottom] with q hy hb
  change _ = B _ _ _ - F _ _ at hb
  change _ = B _ _ _ - _ at hy
  refine ⟨hy, ?_, ?_⟩
  · rw [β, hb, bend_zero]
    abel
  · rw [width, β, hb, hy]
    abel

private lemma TailAt.norm (tail : D.TailAt p) :
    D.ratio =ᶠ[𝓝 p] Middle.unramp D.m D.G ∘ bend D.m D.R := by
  filter_upwards [tail.edges] with q hq
  rw [ratio, Function.comp_apply, Middle.unramp, hq.2.1, hq.2.2, sp_bend]

private lemma TailAt.ramp (tail : D.TailAt p) (ok : D.Good k) (hp : p ∈ D.K) :
    ∀ᶠ q in 𝓝 p, bend D.m D.R q = Middle.ramp D.m D.G (tx (D.ratio q) (sp q)) := by
  filter_upwards [tail.edges, ok.near_width hp] with q h hw
  rw [Middle.ramp, tx_zero, sp_tx]
  have e : D.ratio q * D.width q = D.β q := div_mul_cancel₀ _ hw.ne'
  rw [h.2.1, bend_zero, h.2.2] at e
  rw [bend]
  congr 1
  linarith only [e]

private lemma TailAt.region [Static.API] (tail : D.TailAt p) (ok : D.Good k)
    (hp : p ∈ D.K) (ho : Outer D.m (sp p)) :
    let q := bend D.m D.R p
    Zone D.m q ∧ D.G ≤ q 0 ∧ q 0 ≤ F D.m (sp q) := by
  let q := bend D.m D.R p
  have hq : sp q = sp p := sp_bend ..
  have e := tail.edges.self_of_nhds
  have hb := ok.bounds hp
  have hl : D.G ≤ q 0 := hb.2.1.trans_eq e.1
  have hu : q 0 ≤ F D.m (sp p) := sub_nonneg.mp (hb.1.trans_eq e.2.1)
  refine ⟨⟨by rwa [hq], ?_, ?_⟩, hl, by rwa [hq]⟩
  · exact (lt_trans (by norm_num) ok.pos).trans_le hl
  · exact hu.trans_lt (ho.outerFacts.F_upper.trans (by norm_num))

private lemma diff_unramp [Static.API] {m G : ℝ}
    (hg : G ≤ 1) (ho : Outer m (sp p)) :
    DifferentiableAt ℝ (Middle.unramp m G) p := by
  have h := ho.outerFacts
  have hf := h.F_smooth.cd.comp p contDiff_sp.contDiffAt
  refine ((hf.sub (contDiff_apply ℝ ℝ 0).contDiffAt).div
    (hf.sub (contDiffAt_const (c := G))) ?_).differentiableAt (by decide)
  exact (sub_pos.mpr (lt_trans (hg.trans_lt (by norm_num)) h.F_lower)).ne'

private lemma TailAt.farAt [Static.API] [Middle.ReferenceAPI]
    (tail : D.TailAt p) (ok : D.Good k) (hp : p ∈ D.K) (ho : Outer D.m (sp p)) :
    D.FarAt p := by
  let f := bend D.m D.R
  let q := f p
  let c := Far.cone (Static.h D.m q) q
  let M := jacmat f p
  obtain ⟨hz, hl, hu⟩ := tail.region ok hp ho
  have dn := hz.zoneFacts.dn
  have df : DifferentiableAt ℝ f p :=
    (Static.API.bend_cd _ ho).differentiableAt (by decide)
  have det : M.det ≠ 0 := Static.API.bend_det _ ho
  have vy : 0 < Far.y q := mul_pos (Real.exp_pos _) (ok.pos.trans_le hl)
  have uv : c.causal (M *ᵥ vertical) := (bend_vertical df).symm ▸ dn.causal_neg_Y
  have map (v) : (D.cone p).causal v ↔ c.causal (M *ᵥ v) :=
    orient (ok.sliced hp) dn.good (pow_pos (inv_pos.mpr vy) 2) det tail.metric.self_of_nhds uv v
  refine ⟨tail, ho, (map _).mpr uv, ?_, ⟨?_, ?_⟩, tail.ramp ok hp⟩

  · intro v hv
    apply radial_nonpos ho.ne_zero
    have e : Far.t ∘ f = Far.t := by funext; simp only [Function.comp_apply, Far.t, f, sp_bend]
    rw [← e, d_comp (Far.differentiableAt_t hz.sp_ne) df, Far.fderiv_t]
    exact dn.mono_dt _ ((map _).mp hv)
  · intro v hv hv'
    rw [tail.norm.fderiv_eq, d_comp (diff_unramp ok.bound hz.outer) df, ← grad_dot]
    exact Middle.ReferenceAPI.tilt ok.pos ok.bound hz.outer hl hu _
      ((map _).mp hv) (mv_ne det hv')
  · exact fun hl => (ok.low_lo.not_ge (hl.trans tail.low)).elim

lemma Good.shore [Static.API] [Middle.ReferenceAPI] (ok : D.Good k) : ∃ r, D.Shore r := by
  obtain ⟨r₁, h₁⟩ := ok.reaches
  obtain ⟨r₂, h₂⟩ := ok.tail
  obtain ⟨r, hr⟩ := exists_gt (max (20000 * D.m) (max r₁ r₂))
  obtain ⟨ha, hb⟩ := max_lt_iff.mp hr
  obtain ⟨hc, hd⟩ := max_lt_iff.mp hb
  refine ⟨r, (mul_nonneg (by norm_num) ok.mass).trans_lt ha, fun hz => h₁ _ (hc.trans hz), ?_⟩
  exact fun hp hr => (h₂ _ hp (hd.trans hr)).farAt ok hp ⟨ok.mass, ha.trans hr⟩

end

/-! ### Specification for the clock -/

@[expose] public section

structure Dial (D : Band) (k : ℕ) where
  ok : D.Good k
  t : V 4 → ℝ
  r : ℝ
  shore : D.Shore r
  cd_t {p : V 4} : p ∈ D.K → ContDiffAt ℝ k t p
  lead {p : V 4} : p ∈ D.K → D.Leads t p
  form (p : V 4) : t p = D.ratio p ∨ (t p ∈ Ioo 0 1 ∧ D.ratio p ∈ Ioo 0 1)
  exact_at {p : V 4} : p ∈ D.K →
    D.β p = 0 ∨ D.Y p = D.G ∨ r < radius p →
    t =ᶠ[𝓝 p] D.ratio

namespace Dial
variable (d : D.Dial k)

lemma t_mem (h : 0 < D.width p) :
    d.t p ∈ Icc 0 1 ↔ 0 ≤ D.β p ∧ D.G ≤ D.Y p := by
  rw [← ratio_mem h]
  rcases d.form p with e | ⟨ht, hr⟩
  · rw [e]
  · exact iff_of_true (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hr)

lemma t_zero (h : 0 < D.width p) : d.t p = 0 ↔ D.β p = 0 := by
  rw [← ratio_zero h]
  rcases d.form p with e | ⟨ht, hr⟩
  · rw [e]
  · exact iff_of_false ht.1.ne' hr.1.ne'

lemma t_one (h : 0 < D.width p) : d.t p = 1 ↔ D.Y p = D.G := by
  rw [← ratio_one h]
  rcases d.form p with e | ⟨ht, hr⟩
  · rw [e]
  · exact iff_of_false ht.2.ne hr.2.ne

lemma at_base (hp : p ∈ D.K) : d.t p = 0 ↔ D.β p = 0 :=
  d.t_zero (d.ok.width_pos hp)

lemma at_top (hp : p ∈ D.K) : d.t p = 1 ↔ p ∈ D.gate :=
  (d.t_one (d.ok.width_pos hp)).trans ⟨fun h => ⟨hp, h⟩, And.right⟩

lemma shape (hp : p ∈ D.K) :
    ∀ᶠ q in 𝓝 p, q ∈ D.K ↔ d.t q ∈ Icc 0 1 ∧ D.l q ≤ D.hi := by
  filter_upwards [d.ok.local_iff hp, d.ok.near_width hp] with q h hw
  rw [h, d.t_mem hw, and_assoc]

lemma range (hp : p ∈ D.K) : d.t p ∈ Icc 0 1 :=
  ((d.shape hp).self_of_nhds.mp hp).1

end Dial
end

/-! ### Uniform margins -/

lemma Good.margin (ok : D.Good k) (r : ℝ) :
    ∃ δ ∈ Ioo (0 : ℝ) (1/10), ∀ p ∈ D.K, radius p ≤ r →
      D.Leads D.ratio p ∨ D.ratio p ∈ Ioo (6 * δ) (1 - 6 * δ) := by
  have h : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ p ∈ {p | p ∈ D.K ∧ radius p ≤ r},
      D.Leads D.ratio p ∨ D.ratio p ∈ Ioo (6 * δ) (1 - 6 * δ) := by

    apply (ok.compact r).eventually_forall_of_forall_eventually
    rintro p ⟨hp, -⟩
    by_cases hl : D.Leads D.ratio p
    · exact (continuousAt_snd.eventually
        (ok.near_leads hp (ok.cd_ratio hp) hl)).mono fun _ => Or.inl
    obtain ⟨a, b⟩ := ok.ratio_bounds hp
    have a := a.lt_of_ne (fun e => hl (ok.base_leads hp
      ((ratio_zero (ok.width_pos hp)).mp e.symm)))
    have b := b.lt_of_ne (fun e => hl (ok.top_leads ⟨hp,
      (ratio_one (ok.width_pos hp)).mp e⟩))
    have c : ContinuousAt (fun z : ℝ × V 4 => D.ratio z.2) (0, p) :=
      (ok.cd_ratio hp).continuousAt.tendsto.comp continuousAt_snd
    have u : ContinuousAt (fun z : ℝ × V 4 => 6 * z.1) (0, p) :=
      continuousAt_const.mul continuousAt_fst
    have x := u.eventually_lt c (by simpa only [mul_zero])
    have y := c.eventually_lt (continuousAt_const (y := 1) |>.sub u)
      (by simpa only [Pi.sub_apply, mul_zero, sub_zero])
    exact (x.and y).mono fun _ => Or.inr
  obtain ⟨δ, hd, h'⟩ := ((eventually_mem_set.mpr
    (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1/10))).and
    (h.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨δ, hd, fun p hp h => h' p ⟨hp, h⟩⟩

/-! ### Auxiliary time -/

namespace Time

lemma d_chain {f : V 4 → ℝ} {g : ℝ → ℝ} (hg : DifferentiableAt ℝ g (f p))
    (hf : DifferentiableAt ℝ f p) (v) :
    fderiv ℝ (fun x => g (f x)) p v = deriv g (f p) * fderiv ℝ f p v := by
  rw [← grad_dot, grad_comp_deriv hg hf, smul_dotProduct, grad_dot, smul_eq_mul]

open Real (sigmoid smoothTransition)

def brake (r : ℝ) (p : V 4) := smoothTransition (radius p - (r + 1))

variable {r δ : ℝ}

lemma brake_rest (h : radius p ≤ r) :
    brake r =ᶠ[𝓝 p] fun _ => 0 := by
  have h' := continuous_radius.continuousAt.eventually (ge_mem_nhds (h.trans_lt (lt_add_one _)))
  exact h'.mono fun _ h => Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h)

lemma cd_brake (hr : 0 < r) : ContDiffAt ℝ ∞ (brake r) p := by
  rcases le_or_gt (radius p) r with h | h
  · exact contDiffAt_const.congr_of_eventuallyEq (brake_rest h)
  exact Real.smoothTransition.contDiff.contDiffAt.comp p
    ((cd_radius (rad_pos_iff.mp (hr.trans h))).sub contDiffAt_const)

def high (δ : ℝ) (p : V 4) := (1 - 3 * δ) + δ * sigmoid (p 0)

def shelf (r δ : ℝ) (p : V 4) := high δ p - brake r p

lemma cd_high : ContDiffAt ℝ ∞ (high δ) p :=
  contDiffAt_const.add (contDiffAt_const.mul
    ((contDiff_sigmoid.of_le le_top).comp (contDiff_apply ℝ ℝ _)).contDiffAt)

lemma cd_shelf (hr : 0 < r) : ContDiffAt ℝ ∞ (shelf r δ) p :=
  cd_high.sub (cd_brake hr)

lemma high_bounds (hd : 0 < δ) : high δ p ∈ Ioo (1 - 3 * δ) (1 - 2 * δ) :=
  ⟨lt_add_of_pos_right _ (mul_pos hd (Real.sigmoid_pos _)), by
    unfold high
    linarith only [mul_lt_mul_of_pos_left (Real.sigmoid_lt_one (p 0)) hd]⟩

lemma shelf_upper (hd : 0 < δ) : shelf r δ p < 1 - 2 * δ :=
  (sub_le_self _ (Real.smoothTransition.nonneg _)).trans_lt (high_bounds hd).2

lemma shelf_lower (hd : 0 < δ) (h : radius p ≤ r) : 1 - 3 * δ < shelf r δ p := by
  rw [shelf, (brake_rest h).self_of_nhds, sub_zero]
  exact (high_bounds hd).1

lemma shelf_tail (hd : 0 < δ) (h : r + 2 < radius p) : shelf r δ p < -(2 * δ) := by
  rw [shelf, brake, Real.smoothTransition.one_of_one_le (by linarith), sub_lt_iff_lt_add']
  exact (high_bounds hd).2

lemma d_high (hd : 0 < δ) {v : V 4} (v0 : 0 < v 0) : 0 < fderiv ℝ (high δ) p v := by
  have h := differentiableAt_apply (𝕜 := ℝ) 0 p
  unfold high
  have d : DifferentiableAt ℝ (fun p => sigmoid (p 0)) p :=
    differentiableAt_sigmoid.comp p h
  rw [fderiv_const_add, fderiv_const_mul d,
    smul_apply, smul_eq_mul, d_chain differentiableAt_sigmoid h, Real.deriv_sigmoid, d_coord]
  exact mul_pos hd (mul_pos (mul_pos (Real.sigmoid_pos _)
    (sub_pos.mpr (Real.sigmoid_lt_one _))) v0)

lemma d_shelf (sh : D.Shore r) (hd : 0 < δ) (hp : p ∈ D.K) {v : V 4}
    (v0 : 0 < v 0) (hv : r < radius p → (D.cone p).causal v) :
    0 < fderiv ℝ (shelf r δ) p v := by
  unfold shelf
  rw [fderiv_fun_sub (cd_high.differentiableAt (by decide))
    ((cd_brake sh.pos).differentiableAt (by decide)), sub_apply]
  refine sub_pos.mpr (lt_of_le_of_lt ?_ (d_high hd v0))
  rcases le_or_gt (radius p) r with h | h
  · rw [(brake_rest h).fderiv_eq, fderiv_const_apply]
    exact le_rfl
  have far := sh.far hp h
  have dr := (cd_radius far.outer.ne_zero).differentiableAt one_ne_zero
  unfold brake
  have d : Differentiable ℝ smoothTransition :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
  rw [d_chain (d _) (dr.sub_const _), fderiv_sub_const]
  exact mul_nonpos_of_nonneg_of_nonpos Real.smoothTransition.monotone.deriv_nonneg
    (far.radial v (hv h))

end Time

open Host

public lemma d_mx_pos {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x v : X} {f g : X → ℝ} {ε : ℝ} (he : 0 < ε)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (ha : 0 < fderiv ℝ f x v) (hb : 0 < fderiv ℝ g x v) :
    0 < fderiv ℝ (fun y => mx ε (f y) (g y)) x v := by
  rw [fderiv_mx he hf hg, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  obtain ⟨h, h'⟩ := wx_mem ε (f x) (g x)
  rcases h.eq_or_lt with h | h
  · rwa [← h, zero_mul, zero_add, sub_zero, one_mul]
  · exact add_pos_of_pos_of_nonneg (mul_pos h ha) (mul_nonneg (sub_nonneg.mpr h') hb.le)

public lemma d_mx_neg {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x v : X} {f g : X → ℝ} {ε : ℝ} (he : 0 < ε)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (ha : fderiv ℝ f x v < 0) (hb : fderiv ℝ g x v < 0) :
    fderiv ℝ (fun y => mx ε (f y) (g y)) x v < 0 := by
  rw [← neg_pos, ← map_neg]
  exact d_mx_pos he hf hg (by rwa [map_neg, neg_pos]) (by rwa [map_neg, neg_pos])

/-! ### Interpolation

Take approximately
`max(ratio, min(shelf, ratio/δ - 1))`.
This leaves both faces, and the entire sufficiently far tail, unchanged.
Derivative signs there need no checking. In the transition itself we have
strong strict inequalities: one branch uses host time (slowed down and with
offset tapering in the tail), another rises as steeply as necessary from
the base face, using the same ratio, which already works there. Thus all
active branches are temporal, and at side markings, a tangent to the
label can be chosen on which all active branches increase.
-/

namespace Time

def block (D : Band) (δ : ℝ) (p : V 4) :=
  1 - δ⁻¹ * D.ratio p

def rise (D : Band) (r δ : ℝ) (p : V 4) :=
  -mx δ (-shelf r δ p) (block D δ p)

def clock (D : Band) (r δ : ℝ) (p : V 4) :=
  mx δ (D.ratio p) (rise D r δ p)

variable {r δ : ℝ}

lemma rise_shelf (hd : 0 < δ) : rise D r δ p ≤ shelf r δ p :=
  neg_le.mp (left_le_mx hd _ _)

lemma rise_upper (hd : 0 < δ) : rise D r δ p < 1 - 2 * δ :=
  (rise_shelf hd).trans_lt (shelf_upper hd)

lemma rise_early (hd : 0 < δ) : rise D r δ p ≤ -(1 - δ⁻¹ * D.ratio p) :=
  neg_le_neg (right_le_mx hd _ _)

lemma tick (hd : δ ∈ Ioo (0 : ℝ) (1/10)) :
    clock D r δ p = D.ratio p ∨
      (clock D r δ p ∈ Ioo 0 1 ∧ D.ratio p ∈ Ioo 0 1) := by
  by_cases h : rise D r δ p + δ ≤ clock D r δ p

  · exact .inl (mx_reaches_left hd.1 h)
  replace h := lt_of_not_ge h
  have h₁ : D.ratio p ≤ clock D r δ p := left_le_mx hd.1 _ _
  have hi : clock D r δ p < 1 := h.trans
    (by linarith only [hd.1, rise_upper (D := D) (p := p) (r := r) hd.1])
  have lo : 0 < D.ratio p := by
    by_contra! hz
    have hinv : 1 ≤ δ⁻¹ := (le_inv_comm₀ zero_lt_one hd.1).mpr (by rw [inv_one]; linarith [hd.2])
    have hmul := mul_le_mul_of_nonpos_right hinv hz
    linarith only [hmul, rise_early (D := D) (p := p) (r := r) hd.1, h, h₁, hd.2]
  exact .inr ⟨⟨lo.trans_le h₁, hi⟩, lo, h₁.trans_lt hi⟩

lemma keep (hd : δ ∈ Ioo (0 : ℝ) (1/10)) (low : 0 ≤ D.ratio p)
    (h : D.ratio p = 0 ∨ D.ratio p = 1 ∨ r + 2 < radius p) :
    rise D r δ p + δ ≤ D.ratio p := by
  rcases h with h | h | h
  · have h' := rise_early (D := D) (p := p) (r := r) hd.1
    rw [h, mul_zero] at h'
    linarith only [hd.2, h', h]
  · linarith only [hd.1, h, rise_upper (D := D) (p := p) (r := r) hd.1]
  · linarith only [hd.1, low, (rise_shelf (D := D) hd.1).trans_lt (shelf_tail hd.1 h)]

lemma cd_block (ok : D.Good k) (hp : p ∈ D.K) : ContDiffAt ℝ k (block D δ) p :=
  contDiffAt_const.sub (contDiffAt_const.mul (ok.cd_ratio hp))

lemma cd_rise (ok : D.Good k) (hp : p ∈ D.K) (hr : 0 < r) :
    ContDiffAt ℝ k (rise D r δ) p :=
  (cd_mx below_infty.le δ ((cd_shelf hr).of_le below_infty.le).neg (cd_block ok hp)).neg

lemma central (ok : D.Good k) (hp : p ∈ D.K) (hr : 0 < r)
    (hd : δ ∈ Ioo (0 : ℝ) (1/10))
    (h : D.ratio p ∈ Ioo (6 * δ) (1 - 6 * δ)) (rb : radius p ≤ r) :
    clock D r δ =ᶠ[𝓝 p] shelf r δ := by
  have e : rise D r δ =ᶠ[𝓝 p] shelf r δ := by
    have hneg : block D δ p + δ ≤ -shelf r δ p := by
      have ha : 6 < δ⁻¹ * D.ratio p := (lt_inv_mul_iff₀ hd.1).mpr (by rw [mul_comm]; exact h.1)
      unfold block
      linarith only [shelf_upper (p := p) (r := r) hd.1, ha, hd.1]
    have g := mx_left_germ hd.1 ((cd_shelf hr).neg.continuousAt)
      (cd_block ok hp).continuousAt hneg
    exact g.mono fun q hq => (congrArg Neg.neg hq).trans (neg_neg _)
  have ha : D.ratio p + δ ≤ rise D r δ p := by
    rw [e.self_of_nhds]
    linarith only [shelf_lower hd.1 rb, hd.1, h.2]
  exact (mx_right_germ hd.1 (ok.cd_ratio hp).continuousAt
    (cd_rise ok hp hr).continuousAt ha).trans e

lemma d_pos (ok : D.Good k) (hp : p ∈ D.K) (hr : 0 < r)
    (hd : 0 < δ) {v}
    (hs : 0 < fderiv ℝ (shelf r δ) p v)
    (hratio : 0 < fderiv ℝ D.ratio p v) :
    0 < fderiv ℝ (clock D r δ) p v := by
  have dr := (ok.cd_ratio hp).differentiableAt ok.order
  apply d_mx_pos hd dr ((cd_rise ok hp hr).differentiableAt ok.order) hratio
  unfold rise
  rw [fderiv_fun_neg, neg_apply, neg_pos]
  apply d_mx_neg hd ((cd_shelf hr).differentiableAt (by decide)).neg
    ((cd_block ok hp).differentiableAt ok.order)
  · rwa [fderiv_neg, neg_apply, neg_lt_zero]
  · unfold block
    rw [fderiv_const_sub, neg_apply, neg_lt_zero, fderiv_const_mul dr]
    exact mul_pos (inv_pos.mpr hd) hratio

lemma leads (ok : D.Good k) (sh : D.Shore r)
    (hd : δ ∈ Ioo (0 : ℝ) (1/10)) (hp : p ∈ D.K)
    (ha : radius p ≤ r →
      D.Leads D.ratio p ∨ D.ratio p ∈ Ioo (6 * δ) (1 - 6 * δ)) :
    D.Leads (clock D r δ) p := by
  have causal {v} (hv : (D.cone p).causal v) (hv' : v ≠ 0) :=
    d_shelf sh hd.1 hp ((ok.sliced hp).causal_pos hv hv') (fun _ => hv)
  have collar (hl : D.lo ≤ D.l p) {v : V 4} (hv : 0 < v 0) :=
    d_shelf sh hd.1 hp hv (fun h => (ok.low_lo.not_ge (hl.trans (sh.far hp h).low)).elim)
  by_cases h : D.Leads D.ratio p
  · refine ⟨fun v hv hv' =>
      d_pos ok hp sh.pos hd.1 (causal hv hv') (h.rising v hv hv'), fun hl => ?_⟩
    obtain ⟨v, w, hv, hr⟩ := h.cross hl
    exact ⟨v, w, hv, d_pos ok hp sh.pos hd.1 (collar hl hv) hr⟩
  have rb := le_of_not_gt fun hout => h (sh.far hp hout).ratio
  have eq := central ok hp sh.pos hd ((ha rb).resolve_left h) rb
  constructor
  · intro v hv hv'
    rw [eq.fderiv_eq]
    exact causal hv hv'
  · intro hl
    rw [eq.fderiv_eq]
    obtain ⟨v, w, hv⟩ := (ok.collar hp hl).adj_pos
    exact ⟨v, w, hv, collar hl hv⟩

end Time

open Time

public theorem Good.dial [Static.API] [Middle.ReferenceAPI]
    (ok : D.Good k) : Nonempty (D.Dial k) := by
  obtain ⟨r, sh⟩ := ok.shore
  obtain ⟨δ, hd, ha⟩ := ok.margin r
  exact ⟨{
    ok := ok
    t := clock D r δ
    r := r + 2
    shore := sh.mono (le_add_of_nonneg_right (by norm_num))
    cd_t hp := cd_mx below_infty.le δ (ok.cd_ratio hp) (cd_rise ok hp sh.pos)
    lead hp := leads ok sh hd hp (ha _ hp)
    form _ := tick hd
    exact_at := by
      intro p hp edge
      rw [← ratio_zero (ok.width_pos hp), ← ratio_one (ok.width_pos hp)] at edge
      exact mx_left_germ hd.1 (ok.cd_ratio hp).continuousAt (cd_rise ok hp sh.pos).continuousAt
        (keep hd (ok.ratio_bounds hp).1 edge)
  }⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Boot.Band
