module

public import OAI.NumberTheory.BSD.RADCOM.C10.Wing.Tune
public import OAI.NumberTheory.BSD.RADCOM.C10.Wing.Tray
public import OAI.NumberTheory.BSD.RADCOM.C10.Geo.Append
import OAI.NumberTheory.BSD.RADCOM.C10.Wing.Tests
import OAI.NumberTheory.BSD.RADCOM.HMat.Diag
import OAI.NumberTheory.BSD.RADCOM.HMat.BlockBasic
import OAI.NumberTheory.BSD.RADCOM.HMat.Tactic
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Legal
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Cost

/-!
# Endpoint cloud geometry

Fresh anchors indexed by leaves; individual probes at those anchors,
height d * a. Here we take cloud without dock. For reuse in decoupling
allow a general anchor embedding `spot`, and general individual
shelf covariance.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Wing
open scoped Classical
open Sheet Filter

variable {I D : Type} [Fintype I] [Fintype D]

/-- Shelf covariance for residual expanded from rI. -/
def shelf (s : Kit) (D : Type) [Fintype D] (n : ℕ) (d r : ℝ) : HMat (Leaves D n) :=
  (d - (s.a : ℝ)⁻¹) • 1 - (r - 1) • (repMat D n).cov

def probes (s : Kit) {n} (d : ℝ) (spot : Leaves D n ↪ I) : Solo I (Leaves D n) where
  ind k := {
    ask := fun i => if spot k = i then Signal.std 1 else 0
    b := max 0 (d * s.a)
    h := max 0 (d * s.a)
    nonneg := le_max_left ..
    fits := le_rfl }
  ink := ⟨_,(Countable.exists_injective_nat _).choose_spec⟩

namespace Tune
variable {s : Kit} {p : Params D} (a : Tune s p)

/-- Cross covariance between old and fresh probes. -/
def link (n : ℕ) (B : QMat I D) : QMat I (Leaves D n) :=
  Real.sqrt a.step • (B * (repMat D n).adj)

/-- Covariance with cloud (unit residual). -/
def sky (n : ℕ) (d : ℝ) (B : QMat I D) (X : HMat I) : HMat (I ⊕ Leaves D n) :=
  X.block (a.link n B) (shelf s D n d 1)

variable {P : Pins I} {Y : s.N.Ob}

/-- Loss on testing the cloud. -/
def cloud (n : ℕ) (d : ℝ) (B : QMat I D) (X : HMat I) (U : Term s P Y) : ℝ :=
  Term.loss (a.sky n d B X) (U.lift (P.mapEmb .inl))
    ((probes s d .inr).view s (P.enlarge (Leaves D n)) (a.long n))

end Tune

variable {s : Kit} {p : Params D} {n : ℕ} {d : ℝ} {spot : Leaves D n ↪ I}

theorem shelf_one :
    shelf s D n d 1 = (d - (s.a : ℝ)⁻¹) • 1 := by
  simp [shelf]

theorem place_probes {J : Type} (f : I ↪ J) :
    (probes s d spot).place f = probes s d (spot.trans f) := by
  unfold probes Solo.place
  congr 1
  funext k
  refine Ind.ext ?_ rfl rfl
  funext j
  change Function.extend f (fun i => if spot k = i then Signal.std 1 else 0) 0 j =
    if f (spot k) = j then _ else _
  by_cases h : ∃ i, f i = j
  · obtain ⟨i,rfl⟩ := h
    rw [f.injective.extend_apply, f.injective.eq_iff]
  · rw [Function.extend_apply' _ _ _ h, ite_eq_right (fun e => h ⟨_,e⟩)]
    rfl

theorem probes_asks :
    (probes s d spot).asks = (QMat.select spot).adj := by
  refine QMat.ext fun i k => ?_
  change Signal.q (if spot k = i then Signal.std 1 else 0) = _
  rw [QMat.adj_apply,QMat.select_apply]
  split <;> simp

theorem probe_col (k : Leaves D n) :
    ((probes s d spot).ind k).col = (QMat.select spot).adj * QMat.unitCol k := by
  rw [← probes_asks (s := s) (d := d)]
  refine QMat.ext fun i _ => ?_
  rw [QMat.mul_unitCol_apply]
  rfl

namespace Tune
variable {a : Tune s p}

omit [Fintype I] in
theorem Tall.width (h : a.Tall n d) (k) :
    ((probes s d spot).ind k).b = d * s.a :=
  max_eq_right (zero_le_one.trans h.one)

omit [Fintype I] in
theorem Tall.fits (h : a.Tall n d) (k) :
    a.long n k ≤ ((probes s d spot).ind k).b := by
  rw [h.width]
  exact h.long k

theorem probes_res (h : a.Tall n d)
    {r : ℝ} {X : HMat I} (hx : X.select spot = shelf s D n d r) :
    (probes s d spot).res s.a X = repDiag s.a n (r • 1) := by
  have ha : (0 : ℝ) < s.a := by exact_mod_cast s.pos
  rw [Solo.res, probes_asks, HMat.pull_adj, ← HMat.select, hx]
  simp_rw [h.width, mul_div_cancel_right₀ d ha.ne']
  rw [HMat.diag_const]
  unfold shelf repDiag
  hmat

theorem probes_unit_res (h : a.Tall n d)
    {X : HMat I} (hx : X.select spot = shelf s D n d 1) :
    (probes s d spot).res s.a X = (s.a : ℝ)⁻¹ • 1 := by
  rw [probes_res h hx]
  simp [repDiag]

theorem probe_M (h : a.Tall n d)
    {X : HMat I} (hx : X.select spot = shelf s D n d 1) (k) :
    ((probes s d spot).ind k).b = s.M X ((probes s d spot).ind k).col + 1 := by
  rw [h.width, probe_col, Kit.M, ← HMat.push_quad, ← HMat.select, hx, shelf_one,
    HMat.quad_unitCol, HMat.diagonal_smul, HMat.diagonal_one]
  have ha : (0 : ℝ) < s.a := by exact_mod_cast s.pos
  field_simp
  ring

variable {B : QMat I D} {X : HMat I} {P : Pins I}

theorem sky_inl : (a.sky n d B X).select Sum.inl = X := by
  unfold sky; hmat

omit [Fintype I] in
theorem sky_inr : (a.sky n d B X).select Sum.inr = shelf s D n d 1 := by
  unfold sky; hmat

theorem sky_fresh (k : Leaves D n) :
    (P.mapEmb .inl).Fresh ((probes s d .inr).ind k).ask := by
  refine ⟨Function.surjective_id, ?_⟩
  intro i
  exact ite_eq_right (by change Sum.inr _ ≠ Sum.inl _; simp)

theorem sky_link (k : Leaves D n) :
    QMat.select (Sum.inl : I → I ⊕ Leaves D n) *
      ((a.sky n d B X).mat * ((probes (I := I ⊕ Leaves D n) s d .inr).ind k).col) =
      Real.sqrt (a.τ n) • (B * QMat.unitCol k.1) := by
  have pick : (QMat.select (Prod.fst : Leaves D n → D)).adj * QMat.unitCol k = QMat.unitCol k.1 := by
    refine QMat.ext fun i _ => ?_
    simp [QMat.adj_apply, QMat.select_apply, QMat.unitCol_apply, eq_comm]
    split <;> simp
  rw [probe_col]
  calc
    _ = a.link n B * QMat.unitCol k := by
      change QMat.select Sum.inl * (_ * ((QMat.select Sum.inr).adj * _)) = _
      unfold sky
      hmat
    _ = _ := by
      rw [link, repMat, QMat.smul_mul, QMat.mul_assoc, QMat.adj_smul, QMat.smul_mul,
        pick, QMat.mul_smul, smul_smul, τ, Real.sqrt_div a.step_pos.le, div_eq_mul_inv]

theorem eventually_sky (hx : P.Legal X) :
    ∀ᶠ d in atTop, (P.enlarge (Leaves D n)).Legal (a.sky n d B X) := by
  filter_upwards [hx.eventually_enlarge (a.link n B) (-((s.a : ℝ)⁻¹ • 1))] with d hd
  rw [sky, shelf_one, sub_smul, sub_eq_neg_add]
  exact hd

theorem sky_legal_mono {X' : HMat I}
    (hx : (P.enlarge (Leaves D n)).Legal (a.sky n d B X)) (h : X ≤ X') :
    (P.enlarge (Leaves D n)).Legal (a.sky n d B X') := by
  apply hx.mono
  exact (HMat.block_le_block _).mpr ⟨h,le_rfl⟩

variable [s.Law] {Y : s.N.Ob}

theorem Tall.area_long (h : a.Tall n d) (hn : 0 < n) :
    ((probes s d spot).area s (a.long n)).rk = factor s D a.r₀ :=
  ((probes s d spot).rk_area s (zero_le_one.trans (a.long_one n)) h.fits).trans
    (prod_lengths hn a.r₀_pos)

theorem Tall.area_short (h : a.Tall n d) (hn : 0 < n) :
    ((probes s d spot).area s (a.short n)).rk = factor s D a.θ :=
  ((probes s d spot).rk_area s (fun k => (lengths_pos s n a.θ k).le)
    (fun k => (h.short a k).trans_eq (h.width k).symm)).trans
      (prod_lengths hn a.θ_pos)

open Term

theorem cloud_nonneg (h : a.Tall n d) (hs : (P.enlarge (Leaves D n)).Legal (a.sky n d B X))
    (U : Term s P Y) :
    0 ≤ a.cloud n d B X U :=
  loss_nonneg hs _
    ((probes s d .inr).view_unit s hs (probes_unit_res h sky_inr) (a.long_one n) h.fits).2.2

theorem cloud_le (hs : (P.enlarge (Leaves D n)).Legal (a.sky n d B X)) (U : Term s P Y) :
    a.cloud n d B X U ≤ U.rk X := by
  rw [cloud, loss, rk_lift hs (P.free_mapEmb _)]
  rw [show (a.sky n d B X).select (P.mapEmb .inl).anc = X from sky_inl]
  exact sub_le_self _ (rk_nonneg hs _)

theorem cloud_lip (hn : 0 < n) (h : a.Tall n d)
    (hs : (P.enlarge (Leaves D n)).Legal (a.sky n d B X)) (U V : Term s P Y) :
    a.cloud n d B X U - a.cloud n d B X V ≤
      (1 + p.bound s) * rdist X U V := by
  refine (loss_sub_le hs ..).trans ?_
  have hs' := hs.select (P.mapEmb .inl)
  have e : (a.sky n d B X).select (P.mapEmb .inl).anc = X := sky_inl
  rw [e] at hs'
  rw [rdist_lift hs (P.free_mapEmb _), e, h.area_long hn]
  exact mul_le_mul_of_nonneg_right (add_le_add le_rfl a.factor_r₀) (rdist_nonneg hs' _ _)

private theorem sum_frame (a : Tune s p) (hn : 0 < n) (f : Frame D)
    {X} (hx : f.P.Legal X) (U : Term s f.P Y) {t} (ht : 0 ≤ t) :
    ∑ k : Leaves D n, U.F X (Real.sqrt (a.τ n) • (f.B * QMat.unitCol k.1))
      (a.τ n * t) (a.τ n * t) =
      a.u * (p.δ * f.cost X t U) := by
  have nτ : n * a.τ n = a.u * p.δ :=
    mul_div_cancel₀ _ (by positivity)
  have sq := Real.sq_sqrt (a.τ_pos hn).le
  rw [Fintype.sum_prod_type, Frame.cost, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e := F_scale hx (f.B * QMat.unitCol i) U ht ht (Real.sqrt_pos.mpr (a.τ_pos hn))
  rw [sq] at e
  simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, nτ]

/-- Accumulated cloud bounds. -/
theorem cloud_bounds (hn : 0 < n) (h : a.Tall n d)
    {T} (high : a.High n T) (f : Frame D)
    {X} (hx : f.P.Legal X) (hs : (f.P.enlarge (Leaves D n)).Legal (a.sky n d f.B X))
    (U : Term s f.P Y) :
    p.δ * (1 - p.c) * f.cost X p.t U ≤ a.cloud n d f.B X U ∧
    a.cloud n d f.B X U ≤ p.δ * (1 + p.c) *
      (p.bound s * f.cost X T U - (p.bound s - 1) * f.cost X p.t U) := by
  obtain ⟨low,low',slack⟩ := a.slack_t hn
  have acc := Solo.accumulate_view hx hs (f.P.free_mapEmb .inl) sky_inl U
    (probes s d .inr) (probes_unit_res h sky_inr) (probe_M h sky_inr)
    sky_fresh sky_link h.fits ((prod_lengths hn a.r₀_pos).trans_le a.factor_r₀)
    (mul_nonneg (a.τ_pos hn).le p.t_nonneg) low low' high.large high.length
  obtain ⟨lo,hi⟩ := acc.decode (cloud_nonneg h hs U)
    (a.sum_frame hn f hx U p.t_nonneg)
    (a.sum_frame hn f hx U (p.t_nonneg.trans high.gt.le))
    p.c_pos.le p.c_le (sub_le_sub_left a.θ_le 1) a.u_le (by rwa [Finset.card_univ])
  constructor
  · exact le_trans (le_of_eq (by ring)) lo
  · exact hi.trans (le_of_eq (by ring))

end Tune
end OAI.NumberTheory.BSD.RADCOM.C10.Wing
