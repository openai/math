module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Deck.PilotHelm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.APIRig
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealLinear

/-!
# Pitching the model

The pattern on the slab gives a candidate Exit model in **recut**
coordinates (ADS exit and seed). Criteria for validity. We use
the scalar and Hessian identities from the conformal equations.
The slab supplies the early sleeve, even through the rim.
The model criterion is then verified at nonzero infinitesimal parameters.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Deck

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith RealLinear
section

open _root_.Filter _root_.Set _root_.Matrix Exit CEFE
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-! ## Soundness and slicing -/

/-- Good slicing *and* timelike threading. -/
structure Sound (g : Mat 4 4) : Prop extends Sliced g where
  neg : g 0 0 < 0

variable {D : Deck} {p : V 4}

variable {g : Mat 4 4}

lemma Sound.nhd (h : Sound g) : ∀ᶠ g' in 𝓝 g, g'.IsSymm → Sound g' := by
  have c : ContinuousAt (fun m : Mat 4 4 => m 0 0) g :=
    continuousAt_id.matrix_elem ..
  filter_upwards [h.eventually_symm, c.eventually (gt_mem_nhds h.neg)] with _ s n
  exact fun k => ⟨s k, n⟩

lemma Sound.split (h : Sound g) {v} (hv : bil g v v ≤ 0) :
    let b := bil g (Pi.single 0 1) v
    (b = 0 ∧ v = 0) ∨ (b < 0 ∧ 0 < v 0) ∨ (0 < b ∧ v 0 < 0) := by
  dsimp
  rcases eq_or_ne v 0 with rfl | hn
  · exact .inl ⟨bil_zero_right .., rfl⟩
  right
  have ht : (Cone.ofSlice g).time (Pi.single 0 1) :=
    ⟨(bil_single ..).trans_lt h.neg, by simp⟩
  rcases h.good.causal_or_neg hv with c | c
  · exact .inl ⟨h.good.bil_time_causal ht c hn, h.causal_pos c hn⟩
  · have n := neg_ne_zero.mpr hn
    have b := h.good.bil_time_causal ht c n
    rw [bil_neg_right] at b
    exact .inr ⟨neg_neg_iff_pos.mp b, neg_pos.mp (h.causal_pos c n)⟩

/- General flat-or-Vaidya form. -/

def wind (D : Deck) (p : V 4) (a : ℝ) : Mat 4 4 :=
  let x := D.uncut p
  let n := tx 1 (-dir (sp x))
  D.factor x ^ 2 • pull (eta 4 + a • vecMulVec n n) (jacmat D.base x)

namespace SetUp
variable (d : D.SetUp)

lemma wind_test {a c w r : ℝ} (ha : -(1 / 1000) ≤ a) (hc : c ∈ Icc (-0.99) 0.99)
    (hr : 0 < r) (hw : |w| ≤ r) :
    0 < (-(c * w) ^ 2 + r ^ 2) + a * (c * w - w) ^ 2 := by
  have h : |c * w| ≤ (99 / 100) * r :=
    (abs_mul ..).trans_le (mul_le_mul (by rlinear [hc]) hw (abs_nonneg _) (by rlinear))
  have b : |c * w-w| ≤ 2 * r := by rlinear [h, hw, hr]
  have sq {x y : ℝ} (l : |x| ≤ y) : x ^ 2 ≤ y ^ 2 :=
    sq_le_sq' (neg_le.mpr (by rlinear [l])) (by rlinear [l])
  rarith [sq h, sq b, hr * hr, ha * (sq_nonneg (c * w-w))]

lemma dot_tx (t u : ℝ) (x y : V 3) :
    tx t x ⬝ᵥ tx u y = t * u + x ⬝ᵥ y := by
  rw [dotProduct, Fin.sum_univ_succ]; rfl

include d

lemma jac_shift (p) :
    jacmat D.base (D.uncut p) * jacmat D.uncut p = jacmat D.shift p := by
  rw [← jacmat_comp ((d.base _).cd.differentiableAt (by simp))
    (d.cd_uncut.differentiable (by simp) p), show _ ∘ _= _ from funext d.base_uncut]

lemma wind_bil (p v : V 4) (a : ℝ) :
    bil (pull (D.wind p a) (jacmat D.uncut p)) v v =
      let w := dir (sp p) ⬝ᵥ sp v
      let t := v 0 + deriv D.cut (R p) * w
      D.factor (D.uncut p) ^ 2 * ( (-(t ^ 2) + rad (sp v) ^ 2) + a * (t - w) ^ 2) := by
  unfold wind
  dsimp
  rw [smul_pull, ← pull_mul, d.jac_shift, smul_bil, bil_pull, d.shift', add_bil, smul_bil,
    bil_eta_tx, bil_vecMulVec, dot_tx, neg_dotProduct, sp_uncut, one_mul, rad_sq]
  simp only [sub_eq_add_neg, sq]

lemma wind_sound {a} (ha : a ∈ Ico (-(1 / 1000)) 1) (hr : R p ≤ 0.29)
    (hs : (D.wind p a).IsSymm) :
    Sound (pull (D.wind p a) (jacmat D.uncut p)) := by
  have f := pow_pos (d.factor_pos (D.uncut p)) 2
  have ht : bil (pull (D.wind p a) (jacmat D.uncut p)) (tx 1 0) (tx 1 0) < 0 := by
    rw [d.wind_bil, sp_tx, dotProduct_zero, rad_zero, tx_zero]
    apply mul_neg_of_pos_of_neg f
    simp; rlinear [ha]
  have e : (tx 1 0 : V 4) = Pi.single 0 1 := by
    ext i; cases i using Fin.cases <;> simp
  refine ⟨sliced_of_pos (hs.pull _) ht ?_, by rwa [e, bil_single] at ht⟩
  intro v hv hn
  rw [d.wind_bil, hv]
  apply mul_pos f
  rw [zero_add]
  refine wind_test ha.1 (d.cut'_bound ⟨R_nonneg _, hr⟩) (rad_pos_iff.mpr ?_) ?_
  · intro z
    apply hn
    rw [← tx_sp v, hv, z]
    exact tx_sp 0
  · apply (abs_dotProduct_le ..).trans
    apply mul_le_of_le_one_left (rad_nonneg _)
    rcases ne_or_eq (sp p) 0 with h | h
    · exact (rad_dir h).le
    · rw [h, dir_zero, rad_zero]; exact zero_le_one

lemma sound_flat (hp : D.uncut p ∈ slab) :
    Sound (pull (D.flat (D.uncut p)) (jacmat D.uncut p)) := by
  have e : D.wind p 0 = D.flat (D.uncut p) := by simp [wind, flat]
  rw [← e]
  exact d.wind_sound (by rlinear) (D.R_uncut p ▸ hp.2) (e.symm ▸ (d.model.positive hp).1.isSymm)

lemma sound_vaidya {b} (hp : D.uncut p ∈ D.early) (hb : b ∈ Icc (0 : ℝ) 1) :
    Sound (pull (D.vaidya b (D.uncut p)) (jacmat D.uncut p)) := by
  refine d.wind_sound (a := D.coeff b (D.uncut p)) ?_ (D.R_uncut p ▸ hp.1.2)
    (d.model.vaidya hp hb).1.isSymm
  have a := (d.early hp).coeff hb
  have b := pow_le_pow_left₀ d.eps.1.le d.eps.2 3
  simp only [show 3 = 1 + 1 + 1 from rfl, pow_add, pow_one] at b a
  rlinear [a, b]

end SetUp

/-! ## Pitching a Rig -/

/-- Field in recut coordinates. Use the same argument twice for the
ordinary (unsplit) case. -/
def pitch (D : Deck) (u v : V 4 → Raw) : Rig where
  raw := pullRaw u D.uncut
  B := rawConn (pullRaw v D.uncut)

lemma pitch_g (D : Deck) (u v) (p) :
    (D.pitch u v).g p = pull (u (D.uncut p)).metric (jacmat D.uncut p) :=
  pullRaw_metric ..

lemma pitch_Ω (D : Deck) (u v) (p) :
    (D.pitch u v).Ω p = (u (D.uncut p)).I.Ω := rfl

structure Solid (f : Rig) (p : V 4) : Prop extends f.Exact ∞ p where
  neg : f.g p 0 0 < 0

variable {u v : V 4 → Raw}

namespace SetUp
variable (d : D.SetUp)
include d

lemma cd_pull (hu : ContDiffAt ℝ ∞ u (D.uncut p)) :
    ContDiffAt ℝ ∞ (pullRaw u D.uncut) p :=
  cd_pullRaw hu ((d.cd_uncut.of_le (by simp)).contDiffAt)

lemma pitch_solid [TransformAPI] (ht : TrueAt 0 u (D.uncut p))
    (hg : Sound ((D.pitch u u).g p)) : Solid (D.pitch u u) p where
  cd_raw := d.cd_pull ht.cd
  cd_B := cd_rawconn (d.cd_pull ht.cd)
  sliced := hg.toSliced
  skew := Raw.skew_conn _
  same_e _ := rfl
  same_I _ := rfl
  exact_ := ht.exact.coordinate_vac (ht.cd.differentiableAt (by simp))
    ((d.cd_uncut.of_le (by decide)).contDiffAt) (d.det_uncut p)
  neg := hg.neg

lemma pitch_through [TransformAPI] (ht : ∀ᶠ x in 𝓝 (D.uncut p), TrueAt 0 u x)
    (hg : Sound ((D.pitch u u).g p)) : ∀ᶠ q in 𝓝 p, Solid (D.pitch u u) q := by
  have c : ContinuousAt (D.pitch u u).g p :=
    (cd_rawmetric (d.cd_pull ht.self_of_nhds.cd)).continuousAt
  filter_upwards [d.cd_uncut.continuous.continuousAt.eventually ht, c.eventually hg.nhd]
    with q tq gq
  exact d.pitch_solid tq (gq ((isSymm_eta _).pull _))

end SetUp

/-! ## The defining function on an exact region -/

open Cartan in
def rho (a : Raw) : ℝ := pair a.I.vec (Y a.conn)

open Cartan in
lemma cd_rho {a : Raw} (hd : a.cof.det ≠ 0) : ContDiffAt ℝ ∞ rho a :=
  cd_pair (Tcr.cd_vec (cd_rawI contDiffAt_id))
    (cd_Y (cd_rawconn contDiffAt_id) (Raw.good_conn hd).det)

namespace Solid
variable {f : Rig} (h : Solid f p)
include h

lemma sound : Sound (f.g p) := ⟨h.sliced, h.neg⟩

lemma cd_Ω : ContDiffAt ℝ ∞ f.Ω p := cd_rawIΩ h.cd_raw

lemma lowered : f.g p *ᵥ f.grad p = fun i => pd i f.Ω p :=
  mulVec_inv_mulVec₀ h.sliced.det_ne (fun i => pd i f.Ω p)

lemma bil_time : bil (f.g p) (Pi.single 0 1) (f.grad p) = pd 0 f.Ω p := by
  rw [bil, h.lowered, single_one_dotProduct]

lemma parallel : Cartan.D (rawConn f.raw) (rawTr f.raw) p = 0 :=
  h.exact_.parallel (h.cd_raw.differentiableAt (by simp))

open Cartan in
lemma bil_grad : bil (f.g p) (f.grad p) (f.grad p) =
    -(2 * rho (f.raw p) * f.Ω p) := by
  have e := bil_inverse_pd_omegaOf (Raw.good_conn h.exact_.det)
    ((cd_rawTr h.cd_raw).differentiableAt (by simp)) h.parallel
  rw [h.exact_.pair_self, zero_sub] at e
  rw [bil, h.lowered, dotProduct_comm]
  change bil (f.g p)⁻¹ _ (fun i => pd i f.Ω p) = _
  have m : f.g p = metric (rawConn f.raw p) := (Raw.metric_conn _).symm
  rw [m]; exact e

omit h in
open Cartan in
lemma hess [GeometryAPI] (ht : ∀ᶠ q in 𝓝 p, Solid f q) (ho : f.Ω p = 0) :
    Coord.hessian f.g f.Ω p = (-rho (f.raw p)) • f.g p := by
  have h := ht.self_of_nhds
  have e := hessian_omegaOf
    (regular_rawConn (h.cd_raw.of_le (by decide)) h.exact_.det)
    ((cd_rawTr h.cd_raw).of_le (by decide))
    (ht.mono fun _ => parallel)
    (K_of_F (Y := 0) (h.cd_raw.differentiableAt (by simp)) (by rw [h.exact_.eqn]; rfl))
  change omegaOf (rawTr f.raw) p = 0 at ho
  rw [ho, zero_smul, add_zero] at e
  have m : f.g = toMetric (rawConn f.raw) := (rawConn_metric _).symm
  rw [m, neg_smul]; exact e

omit h in lemma crit_pd (hc : fderiv ℝ f.Ω p = 0) (i) : pd i f.Ω p = 0 := by
  rw [pd, hc]; rfl

lemma scri_of_crit (hr : 0 < rho (f.raw p)) (hc : fderiv ℝ f.Ω p = 0) : f.Ω p = 0 := by
  have a : f.grad p = 0 := by
    rw [Rig.grad, Coord.gradUp, show (fun i => pd i f.Ω p) = 0 from funext (crit_pd hc),
      mulVec_zero]
  have b := h.bil_grad.symm
  rw [a, bil_zero_right, neg_eq_zero, mul_eq_zero] at b
  exact b.resolve_left (mul_pos (by rlinear) hr).ne'

lemma sign (ha : bil (f.g p) (f.grad p) (f.grad p) ≤ 0) :
    (pd 0 f.Ω p ≤ 0 ↔ 0 ≤ f.grad p 0) ∧
    (pd 0 f.Ω p < 0 ↔ 0 < f.grad p 0) ∧
    (pd 0 f.Ω p = 0 → f.grad p = 0) := by
  have b := h.sound.split ha
  rw [h.bil_time] at b
  rcases b with ⟨e, h⟩|p | p
  · simp [e, h]
  · simp [p.1, p.2, p.1.le, p.2.le, p.1.ne]
  · simp [p.1.not_ge, p.2.not_ge, p.1.asymm, p.2.asymm, p.1.ne']

lemma causal (hr : 0 < rho (f.raw p)) (ho : 0 ≤ f.Ω p) :
    bil (f.g p) (f.grad p) (f.grad p) ≤ 0 := by
  rw [h.bil_grad, neg_nonpos]
  exact mul_nonneg (mul_pos (by rlinear) hr).le ho

lemma crit (hr : 0 < rho (f.raw p)) (ho : 0 ≤ f.Ω p) (hz : pd 0 f.Ω p = 0) :
    fderiv ℝ f.Ω p = 0 := by
  have b := h.lowered.symm
  rw [(h.sign (h.causal hr ho)).2.2 hz, mulVec_zero] at b
  have e i : pd i f.Ω p = 0 := congrFun b i
  apply ContinuousLinearMap.ext; intro v
  simp [fderiv_apply_eq_sum_pd, e]

lemma scri (ho : f.Ω p = 0) (hn : pd 0 f.Ω p < 0) :
    0 < f.grad p 0 ∧ bil (f.g p) (f.grad p) (f.grad p) = 0 := by
  have e := h.bil_grad
  rw [ho, mul_zero, neg_zero] at e
  exact ⟨(h.sign e.le).2.1.mp hn, e⟩

lemma rho_cont : ContinuousAt (rho ∘ f.raw) p :=
  (cd_rho h.exact_.det).continuousAt.comp h.cd_raw.continuousAt

end Solid

/-! ## Sleeve metric and gauge -/

namespace SetUp
variable (d : D.SetUp) {q : V 4}
include d

lemma sleeve_scale (h : q ∈ harbor 2) (ho : (u (D.dock q)).I.Ω = D.defining (D.dock q)) (v) :
    D.sleeve.scale (D.pitch u v) q = zed q := by
  rw [Sleeve.scale, pitch_Ω, d.uncut_map, ho, defining, d.omg_dock h]
  rw [mul_comm (zed q), ← mul_assoc (D.factor _)]
  exact inv_mul_cancel_left₀ (mul_pos (d.factor_pos _) (d.dock h).1.1).ne' _

lemma jac_dock (h : q ∈ harbor 2) :
    jacmat D.uncut (D.sleeve.map q) * jacmat D.sleeve.map q = jacmat D.dock q := by
  rw [← jacmat_comp (d.cd_uncut.differentiable (by simp) _)
    ((d.cd_map h).differentiableAt (by simp)), show D.uncut ∘ D.sleeve.map = _ from funext d.uncut_map]

variable {G : V 4 → Mat 4 4}

lemma sleeve_metric (h : q ∈ harbor 2)
    (hg : (u (D.dock q)).metric = D.fromEnd G (D.dock q)) (v) :
    D.sleeve.metric (D.pitch u v) q = G q := by
  obtain ⟨m, e⟩ := d.dock h
  have j := jac_left (d.cd_dock h) (d.port m).cd (e ▸ (d.port m).right)
  rw [Sleeve.metric, Coord.pullback, pitch_g, ← pull_mul, d.jac_dock h, d.uncut_map, hg,
    fromEnd, Coord.pullback, e, smul_pull, ← pull_mul, j, pull_one, smul_smul, ← mul_pow]
  have s : D.sleeve.factor q * (D.factor (D.dock q) * R (D.dock q)) = 1 :=
    inv_mul_cancel₀ (mul_pos (d.factor_pos _) m.1).ne'
  rw [s, one_pow, one_smul]

lemma normalization (h : q ∈ harbor 2)
    (ho : (u (D.dock q)).I.Ω = D.defining (D.dock q))
    (hg : ∀ᶠ q' in 𝓝 q, (u (D.dock q')).metric = D.fromEnd G (D.dock q'))
    (hn : zed q = 0 → Align.EndNormalized G q) (v) :
    D.sleeve.Gauge (D.pitch u v) ∞ q ∧ D.sleeve.Still (D.pitch u v) q := by
  have e : D.sleeve.metric (D.pitch u v) =ᶠ[𝓝 q] G := by
    filter_upwards [(harbor_open _).mem_nhds h, hg] with q' h' hg'
      using d.sleeve_metric h' hg' v
  refine ⟨⟨d.regular h, d.sleeve_scale h ho v, ?_⟩, ?_⟩
  · intro hz a b
    rw [e.eq_of_nhds]
    exact (hn hz).value _ _
  · intro hz x y hx hy
    rw [Sleeve.radial, e.fderiv_eq]
    exact (hn hz).radial _ _ hx hy

lemma safe_time (h : Safe D q) : q 0 < 0 := by
  apply (label_mono.lt_iff_lt (by rlinear [h.harbor.1]) (by rlinear)).mp
  rw [← d.phase_dock h.harbor, label_zero]
  rlinear [h.phase]

lemma safe_norm [Align.EndAPI] (h : Safe D q)
    (ho : (u (D.dock q)).I.Ω = D.defining (D.dock q))
    (hg : ∀ q', Safe D q' → (u (D.dock q')).metric = D.fromEnd Align.schwEnd (D.dock q'))
    (v) :
    D.sleeve.Gauge (D.pitch u v) ∞ q ∧ D.sleeve.Still (D.pitch u v) q :=
  d.normalization h.harbor ho ((d.safe_nhd h).mono hg) Align.EndAPI.normalized_schwEnd v

end SetUp

/-! ## Model and criteria

We use the unperturbed `omg` only to select the past branch, using
it in tandem with a time partial of the actual defining function.
The membership test doesn't require first finding a tip time.
-/

section
variable (D) (b : Pattern)

def pilot : Rig := D.pitch b.W b.W

def core : Set (V 4) :=
  {p | D.uncut p ∈ slab ∧ 0 ≤ p 0 ∧ 0 ≤ (D.pilot b).Ω p ∧
    (0.005 ≤ D.omg (D.uncut p) ∨ pd 0 (D.pilot b).Ω p ≤ 0)}

/-- Candidate reference model. -/
def fleetModel (v : V 4) : Model where
  f := D.pilot b
  sl := D.sleeve
  quiet := true
  K := D.core b
  v := v
  R := rim
  w := fun _ => 1

structure Prepared : Prop where
  setup : D.SetUp
  basic : Pattern.Basic D b
  wake : Wake b.U b.rect
  solid {p : V 4} : D.uncut p ∈ slab → ∀ᶠ q in 𝓝 p, Solid (D.pilot b) q
  short_pos {x} : x ∈ slab → x 0 ≤ 0.05 → 0 < (b.W x).I.Ω

/-- Strict radii; room on the core with one-sided time at the bottom. -/
def Clear (p : V 4) := D.uncut p 0 < 0.25 ∧ R p < 0.27

structure Apex (v : V 4) : Prop where
  slab : D.uncut v ∈ slab
  time : 0 < v 0
  crit : fderiv ℝ (D.pilot b).Ω v = 0
  small : D.omg (D.uncut v) < 0.005
  pos : 0 < rho ((D.pilot b).raw v)

/-- Criteria for validity. `branch` says that the auxiliary test
in core membership is inactive off the tip; in fact, at defining
function zero we ask specifically for a strict sign of the partial.
-/
structure Shape (v : V 4) : Prop extends D.Prepared b where
  apex : D.Apex b v
  clear {p : V 4} : p ∈ D.core b → D.Clear p
  branch {p : V 4} : p ∈ D.core b → p ≠ v →
    pd 0 (D.pilot b).Ω p < 0 ∨
      (0.005 < D.omg (D.uncut p) ∧ 0 < (D.pilot b).Ω p)

end

variable {b : Pattern} {o : V 4}

namespace SetUp
variable (d : D.SetUp)
include d

lemma compact_uncut [SlabAPI] : IsCompact (D.uncut ⁻¹' slab) := by
  have e : D.uncut ⁻¹' slab = D.recut '' slab := by
    ext p
    exact ⟨fun h => ⟨_, h, d.recut_uncut p⟩,
      by rintro ⟨x, h, rfl⟩; simpa only [mem_preimage, d.uncut_recut]⟩
  rw [e]
  exact SlabAPI.compact_slab.image d.cd_recut.continuous

lemma clear_nhd (h : D.Clear p) : ∀ᶠ q in 𝓝 p, D.Clear q :=
  (((continuous_apply 0).comp d.cd_uncut.continuous).continuousAt.eventually (eventually_lt_nhds h.1)).and
    (R_cont.continuousAt.eventually (eventually_lt_nhds h.2))

lemma clear_slab (h : D.Clear p) (ht : 0 ≤ p 0) : D.uncut p ∈ slab :=
  ⟨⟨(d.low_uncut p).1 ht, h.1.le⟩, by rlinear [D.R_uncut p, h.2]⟩

lemma omg_cont : Continuous (D.omg ∘ D.uncut) :=
  d.cd_omg.continuous.comp d.cd_uncut.continuous

lemma defining_pd (h : D.omg (D.uncut p) < 0.01) :
    pd 0 (D.defining ∘ D.uncut) p = D.T (D.uncut p) := by
  have e : D.defining ∘ D.uncut =ᶠ[𝓝 p] D.omg ∘ D.uncut := by
    filter_upwards [d.omg_cont.continuousAt.eventually (eventually_le_nhds h)] with q hq
    exact (congrArg (· * _) (d.factor_small hq)).trans (one_mul _)
  rw [e.pd_eq, ← tx_sp p]
  have a := hasDerivAt_tx_left ((d.cd_omg.comp d.cd_uncut).differentiable (by simp)
    (tx (p 0) (sp p)))
  apply a.unique
  simp only [Function.comp_apply, omg, d.T_uncut, tx_zero, R_uncut, R_tx]
  convert! (((((hasDerivAt_id' (p 0)).add_const (D.cut (rad (sp p)))).pow 2).sub_const
    (rad (sp p) ^ 2)).div_const 2) using 1
  simp

omit d in lemma label_pos {u} (hu : 0 < u) : 0 < label u :=
  label_zero ▸ label_mono (by rlinear) (by rlinear [hu]) hu

end SetUp

open SetUp

lemma mem_core : p ∈ D.core b ↔
    D.uncut p ∈ slab ∧ 0 ≤ p 0 ∧ 0 ≤ (D.pilot b).Ω p ∧
      (0.005 ≤ D.omg (D.uncut p) ∨ pd 0 (D.pilot b).Ω p ≤ 0) := .rfl

namespace Prepared
variable (h : D.Prepared b)
include h

lemma here (hp : D.uncut p ∈ slab) : Solid (D.pilot b) p :=
  (h.solid hp).self_of_nhds

lemma pd_cont (hp : D.uncut p ∈ slab) : ContinuousAt (pd 0 (D.pilot b).Ω) p :=
  ((h.here hp).cd_Ω.pd _ (m := ∞) (by simp)).continuousAt

lemma compact [SlabAPI] : IsCompact (D.core b) := by
  let f (p : V 4) := (p 0, (D.pilot b).Ω p, D.omg (D.uncut p), pd 0 (D.pilot b).Ω p)
  have c : ContinuousOn f (D.uncut ⁻¹' slab) := fun p hp =>
    ((continuous_apply 0).continuousAt.prodMk ((h.here hp).cd_Ω.continuousAt.prodMk
      (h.setup.omg_cont.continuousAt.prodMk (h.pd_cont hp)))).continuousWithinAt
  let s : Set (ℝ × ℝ × ℝ × ℝ) :=
    Ici 0 ×ˢ Ici 0 ×ˢ ((Prod.fst ⁻¹' Ici 0.005) ∪ Prod.snd ⁻¹' Iic 0)
  have cs : IsClosed s := isClosed_Ici.prod (isClosed_Ici.prod
    ((isClosed_Ici.preimage continuous_fst).union (isClosed_Iic.preimage continuous_snd)))
  have t := h.setup.compact_uncut
  exact t.of_isClosed_subset (c.preimage_isClosed_of_isClosed t.isClosed cs) inter_subset_left

lemma label6 : 0 < label (6 * b.U) := label_pos (by rlinear [h.basic.span.1])

lemma sector_Ω (hp : D.uncut p ∈ D.sector (6 * b.U)) :
    (D.pilot b).Ω =ᶠ[𝓝 p] D.defining ∘ D.uncut :=
  h.setup.cd_uncut.continuous.continuousAt.eventually
    (((eventually_nhdsSet_iff_forall.mp h.basic.made) _ hp).mono fun _ hx => hx.omega)

lemma bottom_sign (ht : p 0 = 0) (hp : D.uncut p ∈ slab) :
    (0 ≤ (D.pilot b).Ω p ↔ R p ≤ rim) ∧
    (0 < (D.pilot b).Ω p ↔ R p < rim) ∧
    (0.005 ≤ D.omg (D.uncut p) ∨ pd 0 (D.pilot b).Ω p ≤ 0) := by
  have d := h.setup
  have r : R p ≤ 0.29 := D.R_uncut p ▸ hp.2
  have s := d.weight_sign ⟨R_nonneg p, r⟩
  rw [← d.omg_bottom ht] at s
  rcases d.bottom_cases ht with t | g
  · have a : 0.05 < D.omg (D.uncut p) := by
      rw [← tx_sp (D.uncut p), t]
      exact d.ground.omg _
    have b : 0 < (D.pilot b).Ω p := h.short_pos hp (by rlinear [t])
    rlinear [a, b, s]
  have m : D.uncut p ∈ D.sector (6 * b.U) :=
    ⟨hp, by rlinear (expand := [gate]) [g, R_nonneg (D.uncut p), h.label6]⟩
  have e := h.sector_Ω m
  rw [e.eq_of_nhds, Function.comp_apply, defining,
    mul_nonneg_iff_of_pos_left (d.factor_pos _), mul_pos_iff_of_pos_left (d.factor_pos _)]
  refine ⟨s.1, s.2, ?_⟩
  refine or_iff_not_imp_left.mpr fun n => ?_
  rw [e.pd_eq, d.defining_pd (by rlinear [n]), d.T_uncut]
  rlinear [ht, d.cut_neg r]

lemma bottom (ht : p 0 = 0) : p ∈ D.core b ↔ R p ≤ rim := by
  rw [mem_core]
  constructor
  · exact fun hp => (h.bottom_sign ht hp.1).1.mp hp.2.2.1
  · intro hr
    have a := h.setup.bottom_slab ht hr
    have s := h.bottom_sign ht a
    exact ⟨a, ht.ge, s.1.mpr hr, s.2.2⟩

lemma rim_iff (ht : p 0 = 0) :
    p ∈ D.core b ∧ (D.pilot b).Ω p = 0 ↔ R p = rim := by
  rw [h.bottom ht]
  rcases le_or_gt (R p) rim with l | l
  · rlinear [l, h.bottom_sign ht (h.setup.bottom_slab ht l)]
  · rlinear [l]

lemma bend_ok (o : V 4) : D.bend.Ok (D.fleetModel b o) := by
  apply h.setup.bend_ok _ rfl rfl
  intro y hy
  exact ⟨(h.bottom rfl).mpr (by rwa [R_tx]), one_pos⟩

lemma apex_Ω (hv : D.Apex b o) : (D.pilot b).Ω o = 0 :=
  (h.here hv.slab).scri_of_crit hv.pos hv.crit

lemma apex_mem (hv : D.Apex b o) : o ∈ D.core b :=
  ⟨hv.slab, hv.time.le, (h.apex_Ω hv).ge, .inr (Solid.crit_pd hv.crit _).le⟩

/-! ### Sleeve on the model -/

variable {q : V 4}

lemma safe_sector (hq : Safe D q) : D.dock q ∈ D.sector (6 * b.U) :=
  ⟨sheltered_subset hq.sheltered, by rlinear [hq.phase, h.label6]⟩

lemma safe_value (hq : Safe D q) :
    (b.W (D.dock q)).I.Ω = D.defining (D.dock q) ∧
    (b.W (D.dock q)).metric = D.fromEnd Align.schwEnd (D.dock q) := by
  have t := h.setup.safe_time hq
  have m : q ∈ harbor (10 * b.U) :=
    ⟨⟨hq.harbor.1.1, by rlinear [t, h.basic.span.1]⟩, hq.harbor.2⟩
  have a := h.basic.made.self_of_nhdsSet _ (h.safe_sector hq)
  refine ⟨a.omega, a.metric.trans ?_⟩
  change D.fromEnd b.rect _ = _
  simp only [fromEnd, Coord.pullback, (h.setup.dock hq.harbor).2, h.wake.before m t]

lemma safe_gauge [Align.EndAPI] (hq : Safe D q) :
    D.sleeve.Gauge (D.pilot b) ∞ q ∧ D.sleeve.Still (D.pilot b) q :=
  h.setup.safe_norm hq (h.safe_value hq).1 (fun _ hq => (h.safe_value hq).2) _

end Prepared

/-! ## Validity -/

namespace Shape
variable (h : D.Shape b o)
include h

lemma local_iff (hp : p ∈ D.core b) (hn : p ≠ o) :
    ∀ᶠ q in 𝓝 p, q ∈ D.core b ↔ 0 ≤ q 0 ∧ 0 ≤ (D.pilot b).Ω q ∧ (0 : ℝ) ≤ 1 := by
  have b : ∀ᶠ q in 𝓝 p, 0.005 ≤ D.omg (D.uncut q) ∨ pd 0 (D.pilot b).Ω q ≤ 0 := by
    rcases h.branch hp hn with a | a
    · exact ((h.pd_cont hp.1).eventually (eventually_le_nhds a)).mono fun _ => Or.inr
    · exact (h.setup.omg_cont.continuousAt.eventually (eventually_ge_nhds a.1)).mono
        fun _ => Or.inl
  filter_upwards [b, h.setup.clear_nhd (h.clear hp)] with q bq cq
  exact ⟨fun m => ⟨m.2.1, m.2.2.1, zero_le_one⟩,
    fun m => ⟨h.setup.clear_slab cq m.1, m.1, m.2.1, bq⟩⟩

lemma cone_iff : ∀ᶠ q in 𝓝 o,
    q ∈ D.core b ↔ 0 ≤ (D.pilot b).Ω q ∧ 0 ≤ (D.pilot b).grad q 0 := by
  have v := h.apex
  filter_upwards [h.setup.clear_nhd (h.clear (h.apex_mem v)),
    (continuous_apply 0).continuousAt.eventually (eventually_ge_nhds v.time),
    h.setup.omg_cont.continuousAt.eventually (eventually_lt_nhds v.small),
    (h.here v.slab).rho_cont.eventually (eventually_gt_nhds v.pos)] with q cq tq sq rq
  have a := h.setup.clear_slab cq tq
  have e := h.here a
  rw [Function.comp_apply] at sq
  rw [mem_core, and_iff_right a, and_iff_right tq, or_iff_right sq.not_ge]
  exact and_congr_right fun ho => (e.sign (e.causal rq ho)).1

lemma cone [Cartan.GeometryAPI] : (D.fleetModel b o).Cone where
  vertex := h.apex_mem h.apex
  time_pos := h.apex.time
  Ω_zero := h.apex_Ω h.apex
  crit := h.apex.crit
  hess := ⟨_, neg_neg_of_pos h.apex.pos,
    Solid.hess (h.solid h.apex.slab) (h.apex_Ω h.apex)⟩
  cone_iff := h.cone_iff

theorem valid [Cartan.GeometryAPI] [Align.EndAPI] [SlabAPI] :
    (D.fleetModel b o).Valid ∞ where
  low := by decide
  high := le_rfl
  compact := h.compact
  exact_ hp := (h.solid hp.1).mono fun _ e => e.toExact
  local_iff hp hn := h.local_iff hp fun e => hn ⟨rfl, e⟩
  scri hp hn ho := by
    apply (h.here hp.1).scri ho
    rcases h.branch hp (fun e => hn ⟨rfl, e⟩) with g | g
    · exact g
    · exact (g.2.ne' ho).elim
  gap _ _ := ⟨1 / 2, by rlinear, Eventually.of_forall fun _ => (show (1 : ℝ) / 2 < 1 by rlinear)⟩
  cd_w _ he := (one_ne_zero he).elim
  top _ he := (one_ne_zero he).elim
  transverse _ he := (one_ne_zero he).elim
  cone _ := h.cone
  no_top _ _ := rfl
  radius := rim_pos
  bottom hp := by
    have r := (h.bottom rfl).mp hp
    rw [R_tx] at r
    exact r
  rim x := by
    have r := h.rim_iff (p := tx 0 x) rfl
    rw [R_tx] at r
    exact r
  plot_rim := h.setup.plot_rim
  sleeve hx :=
    (h.setup.safe_nhd (h.setup.safe_rim (plot_z hx _) rfl)).mono fun _ => h.safe_gauge

/-! ## Room -/

lemma scri_shelter (hs : D.uncut p ∈ slab) (hc : D.Clear p)
    (he : (D.pilot b).Ω p = 0) :
    D.uncut p ∈ sheltered ∧ 0.05 < D.uncut p 0 := by
  have t : 0.05 < D.uncut p 0 :=
    lt_of_not_ge fun l => (h.short_pos hs l).ne' he
  exact ⟨⟨⟨by rlinear [t], hc.1⟩, by rw [R_uncut]; exact hc.2⟩, t⟩

lemma core_scri (hp : p ∈ D.core b) (he : (D.pilot b).Ω p = 0) :
    D.uncut p ∈ sheltered ∧ 0.05 < D.uncut p 0 :=
  h.scri_shelter hp.1 (h.clear hp) he

lemma compact_rim [SlabAPI] : IsCompact (D.fleetModel b o).Rim :=
  h.compact.of_isClosed_subset
    ((isClosed_eq (continuous_apply 0) continuous_const).inter
      (isClosed_eq R_cont continuous_const))
    (fun _ r => ((h.rim_iff r.1).mpr r.2).1)

omit h in
lemma thicken {s : Set (V 4)} {P : V 4 → Prop} (c : IsCompact s)
    (hp : ∀ p ∈ s, ∀ᶠ q in 𝓝 p, P q) :
    ∀ᶠ ρ in 𝓝 (0 : ℝ), ∀ p ∈ Metric.thickening ρ s, P p := by
  have a : s ⊆ interior {p| P p} := fun p m => mem_interior_iff_mem_nhds.mpr (hp p m)
  obtain ⟨r, pos, sub⟩ := c.exists_thickening_subset_open isOpen_interior a
  exact (eventually_le_nhds pos).mono fun _ l _ m =>
    interior_subset (sub (Metric.thickening_mono l s m))

lemma room [SlabAPI] : ∀ᶠ ρ in 𝓝 (0 : ℝ), ∀ p ∈ (D.fleetModel b o).Room ρ,
    D.uncut p ∈ slab ∧ D.Clear p := by
  have r : ∀ p ∈ (D.fleetModel b o).Rim, ∀ᶠ q in 𝓝 p, D.uncut q ∈ sheltered := by
    intro p m
    obtain ⟨hp, he⟩ := (h.rim_iff m.1).mpr m.2
    exact h.setup.cd_uncut.continuous.continuousAt
      (sheltered_open.mem_nhds (h.core_scri hp he).1)
  filter_upwards [thicken h.compact_rim r,
    thicken h.compact (fun _ m => h.setup.clear_nhd (h.clear m))] with ρ a b
  intro p m
  have c := b p m.1
  exact ⟨m.2.elim (h.setup.clear_slab c) (fun k => sheltered_subset (a p k)), c⟩

end Shape

/-! ## Continued sleeve through the probe band

In particular there is a band with vanishing shear and news in the
reference solution -- where we will send the test packet.
-/

namespace SetUp

variable {s u : ℝ} {D : Deck}

lemma denom_pos (hu : D.sleeve.early ≤ u) : 0 < u - D.sleeve.early + 1 := by
  rlinear [hu]

lemma tick_pos (hu : D.sleeve.early ≤ u) : 0 < D.sleeve.tick u :=
  inv_pos.mpr (denom_pos hu)

lemma tick_anti (D : Deck) : StrictAntiOn D.sleeve.tick (Ici D.sleeve.early) :=
  fun _ hs _ _ l => inv_strictAnti₀ (denom_pos hs) (by rlinear [l])

lemma tick_early (D : Deck) : D.sleeve.tick D.sleeve.early = 1 := by
  simp [Sleeve.tick]

lemma tick_le (hu : D.sleeve.early ≤ u) : D.sleeve.tick u ≤ 1 :=
  (tick_early D) ▸ (tick_anti D).antitoneOn self_mem_Ici hu hu

lemma ret_tick (D : Deck) (u) : D.sleeve.ret (D.sleeve.tick u) = u := by
  rw [Sleeve.ret, Sleeve.tick, inv_inv]; rlinear

lemma tick_ret (D : Deck) (s) : D.sleeve.tick (D.sleeve.ret s) = s := by
  rw [Sleeve.tick, Sleeve.ret, show _ - D.sleeve.early + 1 = s⁻¹ by rlinear, inv_inv]

lemma ret_one (D : Deck) : D.sleeve.ret 1 = D.sleeve.early :=
  tick_early D ▸ ret_tick ..

lemma ret_anti (D : Deck) : StrictAntiOn D.sleeve.ret (Ioi 0) :=
  fun _ hs _ _ l => add_lt_add_right (inv_strictAnti₀ hs l) _

end SetUp

/-- The continued sleeve lies in the rectangle. -/
structure Inlet (D : Deck) (b : Pattern) (q : V 4) : Prop where
  harbor : q ∈ harbor (6 * b.U)
  sheltered : D.dock q ∈ sheltered

namespace Prepared
variable (h : D.Prepared b) {q : V 4}
include h

lemma U_bound : b.U ∈ Ioo 0 0.001 := by
  rlinear [h.basic.span.1, h.basic.span.2, h.setup.delta]

omit h in lemma narrow_harbor {u} (hq : Inlet D b q) (l : 6 * b.U ≤ u) : q ∈ harbor u :=
  ⟨⟨hq.harbor.1.1, hq.harbor.1.2.trans_le l⟩, hq.harbor.2⟩

lemma wide_harbor (hq : Inlet D b q) : q ∈ harbor 2 :=
  narrow_harbor hq (by rlinear [h.U_bound])

lemma packet_harbor (hq : Inlet D b q) : q ∈ harbor (10 * b.U) :=
  narrow_harbor hq (by rlinear [h.U_bound])

lemma inlet_nhd (hq : Inlet D b q) : ∀ᶠ q' in 𝓝 q, Inlet D b q' := by
  filter_upwards [(harbor_open _).mem_nhds hq.harbor,
    (h.setup.cd_dock (h.wide_harbor hq)).continuousAt
      (sheltered_open.mem_nhds hq.sheltered)] with _ a b
  exact ⟨a, b⟩

lemma inlet_sector (hq : Inlet D b q) : D.dock q ∈ D.sector (6 * b.U) := by
  refine ⟨sheltered_subset hq.sheltered, ?_⟩
  rw [h.setup.phase_dock (h.wide_harbor hq)]
  exact (label_mono (by rlinear [hq.harbor.1]) (by rlinear [h.U_bound]) hq.harbor.1.2).le

lemma inlet_made (hq : Inlet D b q) : Made b.W (D.rectCap b.rect) (D.dock q) :=
  h.basic.made.self_of_nhdsSet _ (h.inlet_sector hq)

lemma inlet_metric (hq : Inlet D b q) :
    D.sleeve.metric (D.pilot b) q = b.rect q :=
  h.setup.sleeve_metric (h.wide_harbor hq) (h.inlet_made hq).metric _

lemma inlet_gauge [Align.EndAPI] (hq : Inlet D b q) :
    D.sleeve.Gauge (D.pilot b) ∞ q where
  toRegular := h.setup.regular (h.wide_harbor hq)
  scale := h.setup.sleeve_scale (h.wide_harbor hq) (h.inlet_made hq).omega _
  value hz _ _ := by
    rw [h.inlet_metric hq, h.wake.scri (h.packet_harbor hq) hz]
    exact (Align.EndAPI.normalized_schwEnd hz).value _ _

lemma inlet_solid (hq : Inlet D b q) : Solid (D.pilot b) (D.sleeve.map q) :=
  h.here (by rw [h.setup.uncut_map]; exact (h.inlet_sector hq).1)

lemma inlet_still (hq : Inlet D b q) (ha : 4.8 * b.U < q 0) :
    D.sleeve.Still (D.pilot b) q := by
  intro hz x y hx hy
  have e : D.sleeve.metric (D.pilot b) =ᶠ[𝓝 q] b.rect :=
    (h.inlet_nhd hq).mono fun _ => h.inlet_metric
  rw [Sleeve.radial, e.fderiv_eq]
  exact (h.wake.after (h.packet_harbor hq) hz ha).radial _ _ hx hy

lemma inlet_scri (hz : zed q = 0) (hq : q 0 ∈ Ioo (-0.25) (6 * b.U)) :
    Inlet D b q where
  harbor := by
    change q 0 ∈ _ ∧ zed q ∈ _
    rlinear [hq, hz]
  sheltered := h.setup.sheltered_scri hz hq.1.le

lemma inlet_plot {θ : V 3} (hn : θ ≠ 0) {u} (hu : u ∈ Ioo (-0.25) (6 * b.U)) :
    Inlet D b (plot u 0 θ) :=
  h.inlet_scri (plot_z hn _) hu

lemma active [Align.EndAPI] {c : V 4} (hn : sp c ≠ 0) (hp : 0 < c 0)
    (hc : D.sleeve.ret (c 0) ∈ Ioo (-0.25) (6 * b.U)) :
    D.sleeve.Active (D.pilot b) ∞ c := by
  refine ⟨hn, hp, fun t ht => ?_⟩
  have e : D.sleeve.ret 1 ∈ Ioo (-0.25) (6 * b.U) := by
    rw [ret_one]; rlinear [h.U_bound, sleeve_bound D]
  have a : D.sleeve.ret t ∈ Ioo (-0.25) (6 * b.U) :=
    ordConnected_Ioo.uIcc_subset hc e
      (((ret_anti D).antitoneOn.mono
        (ordConnected_Ioi.uIcc_subset (show c 0 ∈ Ioi 0 from hp)
          (show (0 : ℝ) < 1 from one_pos))).mapsTo_uIcc ht)
  exact (h.inlet_nhd (h.inlet_plot hn a)).mono fun _ m =>
    ⟨h.inlet_gauge m, (h.inlet_solid m).toExact⟩

lemma still_plot {θ : V 3} (hn : θ ≠ 0) {u} (hu : u ∈ Ioo (4.8 * b.U) (6 * b.U)) :
    ∀ᶠ q in 𝓝 (plot u 0 θ), D.sleeve.Still (D.pilot b) q := by
  have l := h.inlet_plot hn (u := u) (by rlinear [hu, h.U_bound])
  have t : 4.8 * b.U < plot u 0 θ 0 := hu.1
  filter_upwards [h.inlet_nhd l,
    (continuous_apply 0).continuousAt.eventually (eventually_gt_nhds t)] with q a b
      using h.inlet_still a b

end Prepared

structure Ready (D : Deck) (b : Pattern) (o : V 4) : Prop extends D.Shape b o where
  valid : (D.fleetModel b o).Valid ∞
  coast : (D.fleetModel b o).Coast ∞

lemma Shape.ready [Cartan.GeometryAPI] [Align.EndAPI] [SlabAPI] [CoastAPI]
    (h : D.Shape b o) : D.Ready b o :=
  ⟨h, h.valid, CoastAPI.coast h.valid⟩

abbrev line (D : Deck) (b : Pattern) := (D.pilot b).cal D.sleeve

namespace Ready
variable (h : D.Ready b o) {c : V 4}
include h

lemma face (hn : sp c ≠ 0) (hc : c 0 ∈ Icc (0 : ℝ) 1) :
    c ∈ (D.fleetModel b o).Face := by
  refine ⟨hn, ?_⟩
  rwa [(h.coast.edge_zero hn).mpr rfl]

lemma face_tx {θ : V 3} (hn : θ ≠ 0) {s} (hs : s ∈ Icc (0 : ℝ) 1) :
    tx s θ ∈ (D.fleetModel b o).Face :=
  h.face (by rwa [sp_tx]) hs

lemma face_shelter (hc : c ∈ (D.fleetModel b o).Face) :
    D.uncut ((D.line b).pos c) ∈ sheltered ∧ 0.05 < D.uncut ((D.line b).pos c) 0 :=
  h.core_scri (h.coast.mem hc) (h.coast.margin hc).self_of_nhds.scri

lemma face_cd (hc : c ∈ (D.fleetModel b o).Face) :
    ContDiffAt ℝ ∞ (D.line b).pos c :=
  (h.coast.margin hc).self_of_nhds.cd.fst

lemma silent [FrameAPI] [Align.EndAPI] (hc : c ∈ (D.fleetModel b o).Face)
    (hp : 0 < c 0) (hu : D.sleeve.ret (c 0) ∈ Ioo (4.8 * b.U) (6 * b.U)) :
    (D.line b).P (D.pilot b) c = 0 :=
  (FrameAPI.still h.valid (by decide) c hc
    (h.active hc.1 hp (by rlinear [hu, h.U_bound])) (h.still_plot hc.1 hu)).self_of_nhds.2

end Ready

/-! ## Through arc margins

Along the slightly extended calibration lines, through endpoints, we
stay strictly inside slab times and in fact late, with a relation between
the scale gradient and the calibration tangent also in slab coordinates.
This will give the crossings needed for exit with hard wave tubes.
-/

lemma Ready.grad_push (h : D.Ready b o) (hp : D.uncut p ∈ slab) :
    Coord.gradUp (CEFE.cap b.W).g (CEFE.cap b.W).Ω (D.uncut p) =
      jacmat D.uncut p *ᵥ (D.pilot b).grad p := by
  let f := (CEFE.cap b.W).Ω
  have cf : ContDiffAt ℝ ∞ f (D.uncut p) :=
    cd_rawIΩ (h.basic.solves.self_of_nhdsSet _ hp).cd
  let J := jacmat D.uncut p
  have l : (fun i => pd i (D.pilot b).Ω p) =
      Jᵀ *ᵥ fun i => pd i f (D.uncut p) := by
    ext i
    change pd i (f ∘ D.uncut) p = _
    rw [pd_comp (cf.differentiableAt (by simp))
      (h.setup.cd_uncut.differentiable (by simp) _), fderiv_apply_eq_sum_pd]
    rfl
  have j : J * J⁻¹ = 1 := mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (h.setup.det_uncut p))
  rw [Rig.grad, Coord.gradUp, Coord.gradUp, l, pilot, pitch_g, inv_pull]
  change _ = J *ᵥ (J⁻¹ * _ * J⁻¹ᵀ) *ᵥ Jᵀ *ᵥ _
  rw [mulVec_mulVec _ (_ * J⁻¹ᵀ), mul_assoc, ← transpose_mul, j, transpose_one, mul_one,
    mulVec_mulVec, ← mul_assoc, j, one_mul]
  rfl

structure Pass (D : Deck) (b : Pattern) (o : V 4) (r : ℝ) : Prop where
  pos : 0 < r
  room : ∀ p ∈ (D.fleetModel b o).Room r, D.uncut p ∈ slab ∧ D.Clear p
  collar : ∀ q ∈ D.sleeve.Collar r, Safe D q
  margin : ∀ c ∈ (D.fleetModel b o).Arcs r, (D.fleetModel b o).Margin ∞ c
  stays : ∀ c ∈ (D.fleetModel b o).Arcs r,
    D.uncut ((D.line b).pos c) ∈ sheltered ∧ 0.05 < D.uncut ((D.line b).pos c) 0

lemma Ready.pass [PadAPI] [SlabAPI] (h : D.Ready b o) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), D.Pass b o r := by
  have pos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  have a := pos.and
    (h.room.filter_mono nhdsWithin_le_nhds)
  obtain ⟨R, wR, mR⟩ := a.exists
  filter_upwards [a, PadAPI.pad h.valid wR,
    h.setup.collar_safe.filter_mono nhdsWithin_le_nhds] with r ar g c
  refine ⟨ar.1, ar.2, c, fun _ => g.margin, fun z hz => ?_⟩
  obtain ⟨m, u⟩ := mR _ (interior_subset (g.mem hz))
  exact h.scri_shelter m u (g.margin hz).scri

variable {r : ℝ} {c : V 4}

lemma Ready.arc_tx (h : D.Ready b o) (g : D.Pass b o r)
    (hc : c ∈ (D.fleetModel b o).Arcs r) {t : ℝ} (ht : t ∈ uIcc (c 0) 1) :
    tx t (sp c) ∈ (D.fleetModel b o).Arcs r := by
  unfold Model.Arcs
  rw [mem_ofPred_eq, sp_tx, tx_zero]
  refine ⟨hc.1, ordConnected_Ioo.uIcc_subset hc.2 ?_ ht⟩
  rlinear [h.coast.edge_lt hc.1, g.pos]

lemma Ready.grad_margin (h : D.Ready b o) (g : D.Pass b o r)
    (hc : c ∈ (D.fleetModel b o).Arcs r) :
    let p := (D.line b).pos c
    (CEFE.cap b.W).Ω (D.uncut p) = 0 ∧
    Coord.gradUp (CEFE.cap b.W).g (CEFE.cap b.W).Ω (D.uncut p) =
      (-(c 0) * (D.line b).lam c) • (jacmat D.uncut p *ᵥ pd 0 (D.line b).pos c) := by
  have a := g.margin c hc
  refine ⟨a.scri, ?_⟩
  rw [h.grad_push (sheltered_subset (g.stays c hc).1), ← mulVec_smul]
  exact congrArg (_ *ᵥ ·) a.grad

end

/-!
# Oar: the model criterion holds

For filled patterns produced from the rectangle (ADS seed), taking
the filling small parameter infinitesimal. We verify the model
criterion in the limit and at nonzero parameter. The compactification
is quiet, with vertex found by solving the critical point equation.

Throughout, a single level of NSA suffices; the validity conclusion
is internal. In the seed pipeline this argument will recover ordinary
validity on an ordinary (real) pattern.
-/

open _root_.Filter _root_.Set _root_.Matrix Exit CEFE Ultra SetUp
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-! ## The flat model peak -/

variable {D : Deck} {p : V 4}

/-- Origin of base coordinates, located in recut coordinates. -/
def peak (D : Deck) : V 4 := tx (-D.cut 0) 0

def flag (D : Deck) := D.defining ∘ D.uncut

def low (f : V 4 → ℝ) (p : V 4) : V 4 := fun i => pd i f p

lemma low_zero (f : V 4 → ℝ) (p) : low f p = 0 ↔ fderiv ℝ f p = 0 := by
  constructor
  · intro h
    have e i : pd i f p = 0 := congrFun h i
    apply ContinuousLinearMap.ext; intro v
    simp [fderiv_apply_eq_sum_pd, e]
  · intro h; ext i; rw [low, pd, h]; rfl

lemma low_jac {f : V 4 → ℝ} (hc : ContDiffAt ℝ ∞ f p)
    (h : low f p = 0) (g : V 4 → Mat 4 4) :
    jacmat (low f) p = (Coord.hessian g f p)ᵀ := by
  have e i : pd i f p = 0 := congrFun h i
  ext i j
  have a i : DifferentiableAt ℝ (pd i f) p :=
    (hc.pd i (m := ∞) (by simp)).differentiableAt (by simp)
  simp only [jacmat_apply, transpose_apply, Coord.hessian, of_apply, e, mul_zero,
    Finset.sum_const_zero, sub_zero]
  exact congrFun (pd_pi a) i

namespace SetUp
variable (d : D.SetUp)
include d

lemma cd_flag : ContDiff ℝ ∞ D.flag :=
  d.cd_defining.comp d.cd_uncut

lemma peak_pos : 0 < D.peak 0 :=
  neg_pos.mpr (by rlinear [d.cut_neg (r := 0) (by rlinear)])

omit d in lemma peak_R (D : Deck) : R D.peak = 0 := by
  rw [peak, R_tx, rad_zero]

lemma peak_T : D.T (D.uncut D.peak) = 0 := by
  rw [d.T_uncut, peak_R, peak, tx_zero, neg_add_cancel]

lemma peak_only (hT : D.T (D.uncut p) = 0) (hR : R p = 0) : p = D.peak := by
  rw [d.T_uncut, hR] at hT
  have z : sp p = 0 := by
    by_contra n
    exact (rad_pos_iff.mpr n).ne' hR
  rw [← tx_sp p, z, eq_neg_of_add_eq_zero_left hT, peak]

lemma peak_omg : D.omg (D.uncut D.peak) = 0 := by
  rw [omg, d.peak_T, R_uncut, peak_R, sub_self, zero_div]

lemma peak_shelter : D.uncut D.peak ∈ sheltered := by
  have t := (d.upper_strict d.peak_pos.le (by rw [d.peak_T, peak_R, add_zero])).2.2
  exact ⟨⟨(d.low_uncut _).2 d.peak_pos, t⟩, by rw [R_uncut, peak_R]; rlinear⟩

lemma peak_flag : D.flag D.peak = 0 := by
  rw [flag, Function.comp_apply, defining, d.peak_omg, mul_zero]

lemma flag_pd (h : D.omg (D.uncut p) < 0.01) : pd 0 D.flag p = D.T (D.uncut p) :=
  d.defining_pd h

lemma peak_second : pd 0 (pd 0 D.flag) D.peak = 1 := by
  have l : (D.omg ∘ D.uncut) D.peak < 0.01 := by
    rw [Function.comp_apply, d.peak_omg]; rlinear
  have e : pd 0 D.flag =ᶠ[𝓝 D.peak] D.T ∘ D.uncut :=
    (d.omg_cont.continuousAt.eventually (eventually_lt_nhds l)).mono fun _ => d.flag_pd
  rw [e.pd_eq, peak]
  have a := hasDerivAt_tx_left ((d.cd_T.comp d.cd_uncut).differentiable (by simp)
    (tx (-D.cut 0) 0))
  apply a.unique
  simp only [Function.comp_apply, d.T_uncut, R_tx, tx_zero]
  exact (hasDerivAt_id' _).add_const _

end SetUp

abbrev ghost (D : Deck) := D.pitch D.mink D.mink

structure Still (D : Deck) : Prop where
  setup : D.SetUp
  flat : Hung slab D.minkCap
  solid {p : V 4} : D.uncut p ∈ slab → ∀ᶠ q in 𝓝 p, Solid D.ghost q

lemma SetUp.still [TransformAPI] (d : D.SetUp) (flat : Hung slab D.minkCap) : D.Still where
  setup := d
  flat := flat
  solid hp := by
    apply d.pitch_through (eventually_nhdsSet_iff_forall.mp flat.solves _ hp)
    rw [pitch_g, (flat.made.self_of_nhdsSet _ hp).metric]
    exact d.sound_flat hp

namespace Still
variable (s : D.Still)
include s

lemma flag_eq (h : D.uncut p ∈ slab) : D.ghost.Ω =ᶠ[𝓝 p] D.flag :=
  (s.setup.cd_uncut.continuous.continuousAt.eventually
    (eventually_nhdsSet_iff_forall.mp s.flat.made _ h)).mono fun _ m => m.omega

lemma slab_peak : D.uncut D.peak ∈ slab :=
  sheltered_subset s.setup.peak_shelter

lemma here : Solid D.ghost D.peak := (s.solid s.slab_peak).self_of_nhds

lemma peak_Ω : D.ghost.Ω D.peak = 0 :=
  (s.flag_eq s.slab_peak).eq_of_nhds.trans s.setup.peak_flag

lemma peak_low : low D.ghost.Ω D.peak = 0 := by
  have c := s.here.bil_grad
  rw [s.peak_Ω, mul_zero, neg_zero] at c
  have z : pd 0 D.ghost.Ω D.peak = 0 := by
    rw [(s.flag_eq s.slab_peak).pd_eq, s.setup.flag_pd, s.setup.peak_T]
    rlinear [s.setup.peak_omg]
  unfold low;rw [← s.here.lowered, (s.here.sign c.le).2.2 z, mulVec_zero]

variable [Cartan.GeometryAPI]

lemma peak_hess :
    Coord.hessian D.ghost.g D.ghost.Ω D.peak =
      -rho (D.ghost.raw D.peak) • D.ghost.g D.peak :=
  Solid.hess (s.solid s.slab_peak) s.peak_Ω

lemma rho_peak : 0 < rho (D.ghost.raw D.peak) := by
  have l i : pd i D.ghost.Ω D.peak = 0 := congrFun s.peak_low i
  have e := congrArg (fun m : Mat 4 4 => m 0 0) s.peak_hess
  simp only [Coord.hessian, of_apply, l, mul_zero, Finset.sum_const_zero, sub_zero] at e
  rw [((s.flag_eq s.slab_peak).pd 0).pd_eq, s.setup.peak_second] at e
  change 1 = -_ * _ at e
  by_contra! n
  rarith [e, n * s.here.neg]

lemma low_invertible :
    (fderiv ℝ (low D.ghost.Ω) D.peak).IsInvertible := by
  have i : Function.Injective (fderiv ℝ (low D.ghost.Ω) D.peak) := by
    rw [← matCL_jacmat]
    apply mulVec_injective_iff_det_ne.mpr
    rw [low_jac s.here.cd_Ω s.peak_low D.ghost.g, s.peak_hess, det_transpose, det_smul]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr s.rho_peak.ne')) s.here.sliced.det_ne
  exact ⟨(LinearEquiv.ofInjectiveEndo
    (fderiv ℝ (low D.ghost.Ω) D.peak).toLinearMap i).toContinuousLinearEquiv, rfl⟩

end Still

/-! ## Stable core test on the flat model -/

namespace SetUp
variable (d : D.SetUp)
include d

lemma T_bound (h : D.uncut p ∈ slab) : D.T (D.uncut p) < 0.01 := by
  have a := ((d.base_slab _).mp h).1
  rlinear [a, d.top_bound (R_nonneg (D.uncut p)), R_nonneg (D.uncut p), d.eps]

lemma flag_sign :
    (0 ≤ D.flag p ↔ 0 ≤ D.omg (D.uncut p)) ∧
    (0 < D.flag p ↔ 0 < D.omg (D.uncut p)) :=
  ⟨mul_nonneg_iff_of_pos_left (d.factor_pos _), mul_pos_iff_of_pos_left (d.factor_pos _)⟩

lemma T_solid (hp : D.uncut p ∈ slab) (h : 0.005 ≤ D.omg (D.uncut p)) :
    D.T (D.uncut p) < 0 := by
  by_contra! n
  have u : D.T (D.uncut p) ^ 2 ≤ 1 / 10000 := by
    have a : D.T (D.uncut p) < 1 / 100 := by rlinear [d.T_bound hp]
    rarith [a * n, a]
  unfold omg at h; rlinear [h, u, sq_nonneg (R (D.uncut p))]

lemma stable (hp : D.uncut p ∈ slab) (ht : 0 ≤ p 0) (hf : 0 ≤ D.flag p)
    (hb : 0.005 ≤ D.omg (D.uncut p) ∨ pd 0 D.flag p ≤ 0) :
    D.Clear p ∧
    (p = D.peak ∨ pd 0 D.flag p < 0 ∨
      (0.005 < D.omg (D.uncut p) ∧ 0 < D.flag p)) := by
  have t : D.T (D.uncut p) ≤ 0 := by
    rcases le_or_gt 0.005 (D.omg (D.uncut p)) with a | a
    · exact (d.T_solid hp a).le
    · rw [← d.flag_pd (by rlinear [a])]
      exact hb.resolve_left a.not_ge
  have e := d.flag_sign.1.mp hf
  have u : R p ≤ -D.T (D.uncut p) := by
    rw [omg, R_uncut] at e
    apply le_of_sq_le_sq _ (neg_nonneg.mpr t)
    rarith [e]
  have z := d.upper_strict ht (by rlinear [u])
  refine ⟨⟨z.2.2, z.2.1.trans_lt rim_bound.2⟩, ?_⟩
  rcases t.eq_or_lt with eq | l
  · exact .inl (d.peak_only eq (by rlinear [eq, u, R_nonneg p]))
  right
  rcases le_or_gt (D.omg (D.uncut p)) 0.005 with a | a
  · exact .inl (by rwa [d.flag_pd (by rlinear [a])])
  · exact .inr ⟨a, d.flag_sign.2.mpr (by rlinear [a])⟩

lemma flag_short (h : D.uncut p ∈ slab) (l : D.uncut p 0 ≤ 0.05) :
    0 < D.flag p :=
  d.flag_sign.2.mpr (d.peel.positive h l).1.2

lemma peak_phase : D.phase (D.uncut D.peak) = 0.5 := by
  rw [phase, d.peak_T, R_uncut, peak_R, sub_self, zero_add]

end SetUp

/-! ## Limit arguments -/

section Near

lemma tiny_iff {x : Hy ℝ} : x ≺ 1 ↔ Near (𝓝 0) x := by
  constructor
  · intro h
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    simpa only [Real.dist_eq, sub_zero, abs_one, mul_one] using! h.lt_mul hε
  · intro h
    refine little_one_iff.mp fun ε hε => ?_
    filter_upwards [Metric.tendsto_nhds.mp h.tendsto ε hε] with i hi
    simpa only [Real.dist_eq, sub_zero, abs_one, mul_one] using hi.le

lemma near_more {E : Type*} [SeminormedAddCommGroup E] {x y : Hy E} {a : E}
    (hx : Near (𝓝 a) x) (h : ‖y-x‖ ≺ 1) : Near (𝓝 a) y :=
  hx.trans_dist ((tiny_iff.mp h).congr (.of_forall (by intro; rw [dist_comm, dist_eq_norm])))

lemma near_more_of {E : Type*} [SeminormedAddCommGroup E] {x y : Hy E} {a : E} {r : Hy ℝ}
    (hx : Near (𝓝 a) x) (h : ‖y-x‖ ≲[Budget.base] r) (hr : r ≺ 1) : Near (𝓝 a) y :=
  near_more hx ((Budget.bound_base.mp h).trans_strict hr)

end Near

lemma tends_more {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {g : Hy (E → F)} {a : E} {r : Hy ℝ}
    (hr : r ≺ 1) (hf : ContDiffAt ℝ ∞ f a)
    (h : ∀ x : Hy E, Near (𝓝 a) x →
      Ev (ContDiffAt ℝ ∞ f x ∧ ContDiffAt ℝ ∞ g x) ∧ AllJetAt .base r (g-f) x) :
    TendsCAt ∞ uf @g f a := by
  apply TendsCAt.of_near_jet hf
  intro x hx
  obtain ⟨c, j⟩ := h x hx
  refine ⟨c.right, fun k hk => ?_⟩
  refine near_more_of (hx.map_nhds (hf.continuousAt_iteratedFDeriv hk)) ?_ hr
  refine .trans (.of_ev_eq ?_) ((j k).iter (.of_forall (le_refl k)))
  filter_upwards [c] with i ci
  rw [iteratedFDeriv_sub_apply (ci.2.of_le hk) (ci.1.of_le hk)]

lemma tends_low {f : V 4 → ℝ} {g : Hy (V 4 → ℝ)}
    (h : TendsCAt ∞ uf @g f p) :
    TendsCAt ∞ uf (fun _ => low g) (low f) p := by
  let τ (L : V 4 →L[ℝ] ℝ) : V 4 := fun i => L (Pi.single i 1)
  have c : ContDiff ℝ ∞ τ :=
    contDiff_pi.mpr fun i => contDiff_id.clm_apply contDiff_const
  exact (h.fderiv_right (by simp)).andThen c.contDiffAt.tendsCAt

lemma near_root {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {g : Hy (E → F)} {a : E}
    (h : TendsCAt ∞ uf @g f a) (hf : f a = 0) (hi : (fderiv ℝ f a).IsInvertible) :
    ∃ x : Hy E, Near (𝓝 a) x ∧ Ev (g x = 0) ∧
      ∀ y : Hy E, Near (𝓝 a) y → Ev (g y = 0) → Ev (y = x) := by
  obtain ⟨v, v₀, c, l, l₀, r, _⟩ := h.exists_inverse (by decide) hi
  let w : Hy (F → E) := fun [i : UIdx] => v i
  refine ⟨w (f a), ?_, ?_, ?_⟩
  · have z := TendsCAt.near (f := w) c (Near.const (f a))
    rwa [l₀.self_of_nhds] at z
  · exact ((Near.const (f a)).index_pair.ev r).mono fun z => z.trans hf
  · intro y hy hz
    filter_upwards [hy.index_pair.ev l, hz] with i yi zi
    change w (g y) = y at yi
    rwa [hf, ← zi, eq_comm]

/-! ## Inputs for producing a ready model -/

structure StockTest (D : Deck) (U : ℝ) (b : Hy Pattern) : Prop where
  still : D.Still
  span : D.Span U
  size : Ev (b.U = U)
  shroud : Shroud D b
  tiny : b.eps ≺ 1
  wake : Ev (Wake U b.rect)
  models {z : Hy (V 4)} : Ev (z ∈ harbor (10 * U)) →
    ∃ a ∈ Icc (0 : ℝ) 1, ‖b.rect z - vaidyaEnd a z‖ ≺ 1

namespace StockTest
open Ultra.Extensions

variable {U : ℝ} {b : Hy Pattern} (s : D.StockTest U b) {P : Hy (V 4)}
include s

lemma setup : D.SetUp := s.still.setup

lemma tiny_rpow : b.eps ^ (2.08 : ℝ) ≺ 1 := by
  refine Bound.trans_strict (.of_abs_le ?_) s.tiny
  filter_upwards [s.shroud.basic] with i h
  rw [abs_of_pos h.eps.1, abs_of_pos (Real.rpow_pos_of_pos h.eps.1 _)]
  exact Real.rpow_le_self_of_le_one h.eps.1.le h.eps.2.le (by rlinear)

lemma early {x : V 4} (h : x ∈ D.sector (6 * U)) : x ∈ D.early :=
  ⟨h.1, h.2.trans (label_mono.monotoneOn (by rlinear [s.span.1])
    (by rlinear [s.setup.delta]) (by rlinear [s.span.1, s.span.2]))⟩

lemma port6 {x : V 4} (h : x ∈ D.sector (6 * U)) :
    D.port x ∈ harbor (10 * U) := by
  have a := s.setup.early (s.early h)
  obtain ⟨l, e⟩ := s.setup.label_ret a.domain.2.1
  apply a.harbor
  apply ((label_mono.le_iff_le l (by rlinear [s.span.1])).mp (e.le.trans h.2)).trans_lt
  rlinear [s.span.1]

lemma divide {x : Hy (V 4)} (h : Ev (x ∈ slab)) :
    Ev (x ∈ D.sector (6 * U)) ∨ Ev (x ∈ D.late (5.5 * U)) := by
  have a : label (5.5 * U) ≤ label (6 * U) :=
    label_mono.monotoneOn (by rlinear [s.span.1]) (by rlinear [s.span.1]) (by rlinear [s.span.1])
  refine ev_or.mp ?_
  filter_upwards [h] with i m
  rcases le_total (D.phase x) (label (6 * U)) with l | l
  · exact .inl ⟨m, l⟩
  · exact .inr ⟨m, a.trans l⟩

lemma made {x : Hy (V 4)} (h : Ev (x ∈ D.sector (6 * U))) :
    Ev (∀ᶠ y in 𝓝 x, Made b.W (D.rectCap b.rect) y) := by
  filter_upwards [h, s.size, s.shroud.basic] with i m e a
  rw [← e] at m
  exact eventually_nhdsSet_iff_forall.mp a.made _ m

lemma late {x : Hy (V 4)} (h : Ev (x ∈ D.late (5.5 * U))) :
    AllJetAt .base (b.eps ^ (2.08 : ℝ)) (b.W-D.mink) x := by
  apply s.shroud.late
  filter_upwards [h, s.size] with i m e
  rwa [e]

lemma solved {x : Hy (V 4)} (h : Ev (x ∈ slab)) :
    Ev (∀ᶠ y in 𝓝 x, TrueAt 0 b.W y) := by
  filter_upwards [h, s.shroud.basic] with i m a
  exact eventually_nhdsSet_iff_forall.mp a.solves _ m

/-! ## Metric and scale limits -/

lemma raw_late {x : V 4} {X : Hy (V 4)} (m : x ∈ slab) (n : Near (𝓝 x) X)
    (h : Ev (X ∈ D.late (5.5 * U))) :
    Near (𝓝 (D.mink x)) (b.W X) :=
  near_more_of (n.map_nhds (s.still.flat.solves.self_of_nhdsSet _ m).cd.continuousAt)
    (s.late h).val s.tiny_rpow

lemma metric_late {x : V 4} {X : Hy (V 4)} (m : x ∈ slab) (n : Near (𝓝 x) X)
    (h : Ev (X ∈ D.late (5.5 * U))) :
    Near (𝓝 (D.flat x)) (b.W X).metric := by
  have c : ContDiffAt ℝ ∞ Raw.metric (D.mink x) := cd_rawmetric contDiffAt_id
  have e : (D.mink x).metric = D.flat x :=
    (s.still.flat.made.self_of_nhdsSet _ m).metric
  exact e ▸ (s.raw_late m n h).map_nhds c.continuousAt

omit s in
lemma end_cont [Align.EndAPI] (a : ℝ) {z} (h : 0 < rad (sp z)) :
    ContinuousAt (vaidyaEnd a) z := by
  apply (Align.EndAPI.smooth_schwEnd h).continuousAt.add
  have e : tailEnd (tx (2 * a-2) 0) = fun q =>
      Align.v q ^ 3 • ((2 * a-2) • vecMulVec (tx 1 0) (tx 1 (0 : V 3))) := by
    funext q
    simp [tailEnd, show tx 0 (0 : V 3) = 0 from tx_sp 0]
  rw [e]
  exact (Align.continuous_v.continuousAt.pow _).smul continuousAt_const

omit s in lemma pull_limit {g A : Mat 4 4} {G B : Hy (Mat 4 4)}
    (n : Near (𝓝 g) G) (m : Near (𝓝 A) B) : Near (𝓝 (pull g A)) (pull G B) :=
  (n.prodMk m).map_nhds (continuousAt_fst.pull continuousAt_snd)

lemma metric_early [Align.EndAPI] {x : V 4} {X : Hy (V 4)} (m : x ∈ slab)
    (n : Near (𝓝 x) X) (h : Ev (X ∈ D.sector (6 * U))) :
    x ∈ D.early ∧ ∃ a ∈ Icc (0 : ℝ) 1, Near (𝓝 (D.vaidya a x)) (b.W X).metric := by
  have d := s.setup
  have m' : x ∈ D.sector (6 * U) :=
    ⟨m, (n.map_nhds d.continuous_phase.continuousAt).le (.const _) (h.mono fun j => j.2)⟩
  have j := (d.early (s.early m')).domain
  obtain ⟨a, ha, e⟩ := s.models (h.mono s.port6)
  refine ⟨s.early m', a, ha, ?_⟩
  have r : 0 < rad (sp (D.port x)) := by
    have q := (s.port6 m').2
    unfold Align.v at q
    rlinear [q]
  have c := (d.port j).cd
  have l := near_more ((n.map_nhds c.continuousAt).map_nhds (end_cont a r)) e
  have A := pull_limit l (n.map_nhds (c.jacmat (r := ∞) (by simp)).continuousAt)
  have B := (((n.map_nhds d.cd_factor.continuous.continuousAt).mul
    (n.map_nhds R_cont.continuousAt)).pow 2).smul A

  rw [← d.model.end_vaidya a j]
  apply B.congr
  exact (s.made h).mono fun k => k.self_of_nhds.metric.symm

lemma near_uncut (n : Near (𝓝 p) P) : Near (𝓝 (D.uncut p)) (D.uncut P) :=
  n.map_nhds s.setup.cd_uncut.continuous.continuousAt

lemma near_jac (n : Near (𝓝 p) P) : Near (𝓝 (jacmat D.uncut p)) (jacmat D.uncut P) :=
  n.map_nhds (s.setup.cd_uncut.contDiffAt.jacmat (r := ∞) (by simp)).continuousAt

lemma sound [Align.EndAPI] [SlabAPI] (h : Ev (D.uncut P ∈ slab)) :
    Ev (Sound ((D.pilot b).g P)) := by
  obtain ⟨p, m, n⟩ := s.setup.compact_uncut.exists_near h
  have u := s.near_uncut n
  have go (g : Mat 4 4) (sg : Sound (pull g (jacmat D.uncut p)))
      (ng : Near (𝓝 g) (b.W (D.uncut P)).metric) :
      Ev (Sound ((D.pilot b).g P)) := by
    filter_upwards [(pull_limit ng (s.near_jac n)).ev sg.nhd] with i hh
    rw [pilot, pitch_g]
    exact hh (((isSymm_eta _).pull _).pull _)
  rcases s.divide h with a | a
  · obtain ⟨m', c, hc, k⟩ := s.metric_early m u a
    exact go _ (s.setup.sound_vaidya m' hc) k
  · exact go _ (s.setup.sound_flat m) (s.metric_late m u a)

lemma jet_Ω (n : Near (𝓝 p) P) (h : Ev (D.uncut P ∈ slab)) :
    AllJetAt .base (b.eps ^ (2.08 : ℝ)) ((D.pilot b).Ω - D.ghost.Ω) P := by
  rcases s.divide h with a | a
  · refine AllJetAt.zero.congr ?_
    filter_upwards [s.made a, h] with i m l
    filter_upwards [s.setup.cd_uncut.continuous.continuousAt.eventually m,
      s.still.flag_eq l] with q u v
    exact sub_eq_zero.mpr (u.omega.trans v.symm)
  · have z := (AllJetAt.of_near s.setup.cd_uncut.contDiffAt n).comp_left (s.late a)
    exact z.fst.fst

lemma c_Ω (h : Ev (D.uncut P ∈ slab)) :
    Ev (ContDiffAt ℝ ∞ D.ghost.Ω P ∧ ContDiffAt ℝ ∞ (D.pilot b).Ω P) := by
  filter_upwards [h, s.solved h] with i m a
  exact ⟨(s.still.solid m).self_of_nhds.cd_Ω,
    (cd_rawIΩ a.self_of_nhds.cd).comp _ s.setup.cd_uncut.contDiffAt⟩

lemma near_Ω (n : Near (𝓝 p) P) (h : Ev (D.uncut P ∈ slab)) (m : D.uncut p ∈ slab) :
    Near (𝓝 (D.flag p)) ((D.pilot b).Ω P) := by
  rw [← (s.still.flag_eq m).eq_of_nhds]
  exact near_more_of (n.map_nhds (s.still.solid m).self_of_nhds.cd_Ω.continuousAt)
    (s.jet_Ω n h).val s.tiny_rpow

lemma near_pd (n : Near (𝓝 p) P) (h : Ev (D.uncut P ∈ slab)) (m : D.uncut p ∈ slab) :
    Near (𝓝 (pd 0 D.flag p)) (pd 0 (D.pilot b).Ω P) := by
  rw [← (s.still.flag_eq m).pd_eq]
  have c := (s.still.solid m).self_of_nhds.cd_Ω.pd 0 (m := ∞) (by simp)
  refine near_more_of (n.map_nhds c.continuousAt) ?_ s.tiny_rpow
  refine .trans (.of_ev_eq ?_) (((s.jet_Ω n h).pd 0).val)
  filter_upwards [s.c_Ω h] with i a
  rw [pd_sub (a.2.differentiableAt (by simp)) (a.1.differentiableAt (by simp))]

/-! ## Preparedness -/

lemma short_Ω [SlabAPI] (h : Ev (D.uncut P ∈ slab)) (ht : Ev (D.uncut P 0 ≤ 0.05)) :
    Ev (0 < (D.pilot b).Ω P) := by
  obtain ⟨p, m, n⟩ := s.setup.compact_uncut.exists_near h
  exact (s.near_Ω n h m).ev_pos (s.setup.flag_short m
    (((s.near_uncut n).apply 0).le (.const _) ht))

lemma short [SlabAPI] :
    Ev (∀ x ∈ slab, x 0 ≤ 0.05 → 0 < (b.W x).I.Ω) := by
  have e : Ev (∀ p, D.uncut p ∈ slab → D.uncut p 0 ≤ 0.05 → 0 < (D.pilot b).Ω p) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun h => ev_imp.mpr (s.short_Ω h)
  filter_upwards [e] with i hi
  intro x
  rw [← s.setup.uncut_recut x]
  exact hi _

lemma prepared [SlabAPI] [TransformAPI] [Align.EndAPI] :
    Ev (D.Prepared b) := by
  have e : Ev (∀ p, D.uncut p ∈ slab → ∀ᶠ q in 𝓝 p, Solid (D.pilot b) q) := by
    refine ev_forall.mpr fun p => ev_imp.mpr fun h => ?_
    filter_upwards [s.sound h, s.solved h] with i m a
    exact s.setup.pitch_through a m
  filter_upwards [s.shroud.basic, s.wake, s.size, e, s.short] with i a w z sol sh
  exact ⟨s.setup, a, z.symm ▸ w, fun hp => sol _ hp, fun hx => sh _ hx⟩

/-! ## Apex -/

lemma apex_slab (n : Near (𝓝 D.peak) P) :
    Ev (D.uncut P ∈ slab) :=
  ((s.near_uncut n).open sheltered_open s.setup.peak_shelter).mono (fun h => sheltered_subset h)

lemma tends_Ω : TendsCAt ∞ uf (fun _ => (D.pilot b).Ω) D.ghost.Ω D.peak :=
  tends_more s.tiny_rpow s.still.here.cd_Ω fun _ n =>
    ⟨s.c_Ω (s.apex_slab n), s.jet_Ω n (s.apex_slab n)⟩

lemma apex_late (n : Near (𝓝 D.peak) P) :
    Ev (D.uncut P ∈ D.late (5.5 * U)) := by
  have l : label (5.5 * U) < D.phase (D.uncut D.peak) := by
    rw [s.setup.peak_phase, label]
    exact sub_lt_self _ (div_pos (by rlinear) (by rlinear [s.span.1]))
  exact Ev.and (s.apex_slab n)
    (((s.near_uncut n).map_nhds s.setup.continuous_phase.continuousAt).ev
      (eventually_ge_nhds l))

lemma apex_raw (n : Near (𝓝 D.peak) P) :
    Near (𝓝 (D.ghost.raw D.peak)) ((D.pilot b).raw P) := by
  have r := s.raw_late s.still.slab_peak (s.near_uncut n) (s.apex_late n)
  exact ((s.near_jac n).prodMk r).map_nhds
    (cd_pullRawAt (k := ∞) contDiffAt_fst contDiffAt_snd).continuousAt

lemma apex_pos [Cartan.GeometryAPI] (n : Near (𝓝 D.peak) P) :
    Ev (0 < rho ((D.pilot b).raw P)) :=
  ((s.apex_raw n).map_nhds
    (cd_rho s.still.here.exact_.det).continuousAt).ev_pos s.still.rho_peak

lemma apex [Cartan.GeometryAPI] :
    ∃ O : Hy (V 4), Ev (D.Apex b O) ∧
      ∀ P : Hy (V 4), Near (𝓝 D.peak) P → Ev (low (D.pilot b).Ω P = 0) → Ev (P = O) := by
  obtain ⟨O, n, z, u⟩ := near_root (tends_low s.tends_Ω)
    s.still.peak_low s.still.low_invertible
  have a : Ev (D.omg (D.uncut O) < 0.005) :=
    (n.map_nhds s.setup.omg_cont.continuousAt).ev_lt (.const _)
      (by rw [Function.comp_apply, s.setup.peak_omg]; rlinear)
  refine ⟨O, ?_, u⟩
  filter_upwards [z, s.apex_slab n, (n.apply 0).ev_pos s.setup.peak_pos, a, s.apex_pos n]
    with i hz hm ht ha hr
  exact ⟨hm, ht, (low_zero ..).mp hz, ha, hr⟩

/-! ## Shape via compactness -/

lemma approximate [SlabAPI] (h : Ev (P ∈ D.core b)) :
    Ev (D.Clear P) ∧
      (Near (𝓝 D.peak) P ∨ Ev (pd 0 (D.pilot b).Ω P < 0) ∨
       Ev (0.005 < D.omg (D.uncut P) ∧ 0 < (D.pilot b).Ω P)) := by
  have hs : Ev (D.uncut P ∈ slab) := h.mono fun h => h.1
  obtain ⟨p, m, n⟩ := s.setup.compact_uncut.exists_near hs
  have t := (Near.const _).le (n.apply 0) (h.mono fun h => h.2.1)
  have o := s.near_Ω n hs m
  have d := s.near_pd n hs m
  have u := n.map_nhds s.setup.omg_cont.continuousAt
  have f := (Near.const _).le o (h.mono fun h => h.2.2.1)
  have l : 0.005 ≤ D.omg (D.uncut p) ∨ pd 0 D.flag p ≤ 0 :=
    (ev_or.mp (h.mono fun h => h.2.2.2)).imp
      ((Near.const _).le u) (d.le (.const _))
  obtain ⟨c, r⟩ := s.setup.stable m t f l
  refine ⟨n.ev (s.setup.clear_nhd c), ?_⟩
  rcases r with e | e|⟨e, e'⟩
  · exact .inl (e ▸ n)
  · exact .inr (.inl (d.ev_lt (.const _) e))
  · exact .inr (.inr (Ev.and ((Near.const _).ev_lt u e) (o.ev_pos e')))

variable [Cartan.GeometryAPI] [Align.EndAPI] [SlabAPI] [TransformAPI]

lemma apex_strict (n : Near (𝓝 D.peak) P) (h : Ev (P ∈ D.core b)) :
    Ev (pd 0 (D.pilot b).Ω P < 0) ∨ Ev (low (D.pilot b).Ω P = 0) := by
  have a : Ev (D.omg (D.uncut P) < 0.005) :=
    (n.map_nhds s.setup.omg_cont.continuousAt).ev_lt (.const _)
      (by rw [Function.comp_apply, s.setup.peak_omg]; rlinear)
  apply ev_or.mp
  filter_upwards [h, a, s.prepared, s.apex_pos n] with i hi ha m hr
  exact (hi.2.2.2.resolve_left ha.not_ge).lt_or_eq.imp_right fun eq =>
    (low_zero ..).mpr ((m.here hi.1).crit hr hi.2.2.1 eq)

theorem shape : Ev (∃ o : V 4, D.Shape b o) := by
  obtain ⟨O, e, u⟩ := s.apex
  have g : Ev (∀ p ∈ D.core b, D.Clear p ∧ (p = O ∨ pd 0 (D.pilot b).Ω p < 0 ∨
      (0.005 < D.omg (D.uncut p) ∧ 0 < (D.pilot b).Ω p))) := by
    refine ev_forall.mpr fun p => ev_imp.mpr fun h => ?_
    obtain ⟨c, r⟩ := s.approximate h
    rw [ev_and, ev_or, ev_or]
    refine ⟨c, ?_⟩
    rcases r with n | r
    · exact (s.apex_strict n h).elim (fun l => .inr (.inl l)) (fun z => .inl (u _ n z))
    · exact .inr r
  filter_upwards [s.prepared, e, g] with i m a j
  exact ⟨O, m, a, fun h => (j _ h).1, fun h => (j _ h).2.resolve_left⟩

theorem ready [CoastAPI] : Ev (∃ o : V 4, D.Ready b o) := by
  filter_upwards [s.shape]
  rintro i ⟨o, h⟩
  exact ⟨o, h.ready⟩

end StockTest

/-- A shroud based on any of the taps passes the test. -/
lemma stockTest [TransformAPI] [SlabAPI] [RigAPI]
    {b : Hy Pattern} {U : ℝ} {eps : Hy ℝ} {g}
    (d : D.Good) (span : D.Span U) (drum : Drum U eps g)
    (s : Shroud D b) (e : Ev (b.U = U ∧ b.eps = eps ∧ ∃ p : Tap, b.rect = g p)) :
    D.StockTest U b := by
  obtain ⟨p, hp⟩ := ev_exists.mp e.right.right
  refine ⟨d.setUp.still (RigAPI.mink d), span, e.left, s,
    (Bound.of_ev_eq e.right.left).trans_strict drum.tiny, ?_, ?_⟩
  · filter_upwards [hp, drum.wake] with i h w
    rw [h]; exact w p
  · intro z hz
    obtain ⟨a, r, m⟩ := drum.models p hz
    refine ⟨a, r, (Bound.of_ev_eq ?_).trans_strict m⟩
    filter_upwards [hp] with i h
    rw [h]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Deck
