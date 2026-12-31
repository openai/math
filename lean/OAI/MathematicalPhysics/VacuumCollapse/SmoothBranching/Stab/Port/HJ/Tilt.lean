module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.HJ.Crossing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.HJ.Sheet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabPlayWedgeSector
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Transversality at the tip

We choose short passages, controlling matching on their two sheets,
and transversality estimates through the wedge crossing.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.HJ

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix

open _root_.Filter _root_.Set Topology Ultra Wedge Laser.Cross
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
open scoped FastInstances.Normed

sb_fix_matrix

namespace Tip

def d (S : Sector) (x : V 4) := S.ρ (sp x)
def foot (S : Sector) (x : V 4) := x 1 - d S x * S.lo
def head (S : Sector) (x : V 4) := x 1 - d S x * (S.hi - d S x ^ S.δ)

@[simp] lemma d_tip (S : Sector) (τ : ℝ) : d S (tx τ 0) = 0 := by simp [d, Sector.ρ]

structure Zone (S : Sector) (x : V 4) : Prop where
  time : x 0 ∈ S.time
  side : d S x < S.R
  bot : S.bot < x 1

variable {γ C : ℝ}

section Sector
variable {S : Sector} {x : V 4}

lemma Zone.domain (h : Zone S x) : x ∈ S.domain ↔ head S x < 0 :=
  ⟨fun hx => sub_neg.mpr hx.2.2.2, fun hx => ⟨h.time, h.side, h.bot, sub_neg.mp hx⟩⟩

lemma Zone.lower (h : Zone S x) : x ∈ S.lower ↔ foot S x < 0 :=
  ⟨fun hx => sub_neg.mpr hx.2.2.2, fun hx => ⟨h.time, h.side, h.bot, sub_neg.mp hx⟩⟩

lemma exterior (hv : S.Valid) (hx : d S x * S.hi < x 1) : x ∉ closure S.domain := by
  have hc : Continuous (d S) := hv.continuous_ρ.comp continuous_sp
  have hi : closure S.domain ⊆ {y | y 1 ≤ d S y * S.hi} :=
    closure_minimal (fun _ hy => (hv.v_lt hy.2).le)
      (isClosed_le (continuous_apply _) (hc.mul continuous_const))
  exact fun he => hx.not_ge (hi he)

def dd (S : Sector) (x v : V 4) :=
  fderiv ℝ S.r.rho (sp (sp x)) (sp (sp v))

lemma dd_tip (hv : S.Valid) (τ : ℝ) (v : V 4) : dd S (tx τ 0) v = 0 := by
  simp [dd, hv.weights.hasFDerivAt_rho_zero.fderiv]

def df (S : Sector) (x v : V 4) := v 1 - dd S x v * S.lo
def dh (S : Sector) (x v : V 4) :=
  v 1 - dd S x v * S.hi + dd S x v * (1 + S.δ) * d S x ^ S.δ

structure Tilt (S : Sector) (γ C : ℝ) (x v : V 4) : Prop where
  valid : S.Valid
  pos : 0 < γ
  width : 0 < C
  margin : S.hi - S.lo < γ * C
  zone : Zone S x
  foot : γ ≤ df S x v
  head : γ ≤ dh S x v
  slow : |dd S x v| * C ≤ 1/2

variable {X : ℝ → V 4} {v : V 4} {t : ℝ}

lemma dd_deriv (hv : S.Valid) (h : HasDerivAt X v t) :
    HasDerivAt (d S ∘ X) (dd S (X t) v) t :=
  (hv.weights.differentiable_rho _).hasFDerivAt.comp_hasDerivAt _ h.sp.sp

lemma df_deriv (hv : S.Valid) (h : HasDerivAt X v t) :
    HasDerivAt (foot S ∘ X) (df S (X t) v) t :=
  (hasDerivAt_pi.mp h _).sub ((dd_deriv hv h).mul_const _)

lemma dh_deriv (hv : S.Valid) (h : HasDerivAt X v t) :
    HasDerivAt (head S ∘ X) (dh S (X t) v) t := by
  have e : head S ∘ X =
      fun s => X s 1 - d S (X s) * S.hi + d S (X s) ^ (1 + S.δ) := by
    funext s
    have hn : 0 ≤ d S (X s) := hv.ρ_nonneg _
    rw [Function.comp_apply, head, Real.rpow_add_of_nonneg hn zero_le_one hv.δ.1.le, Real.rpow_one]
    ring
  rw [e]
  refine (((hasDerivAt_pi.mp h 1).sub ((dd_deriv hv h).mul_const _)).add
    ((dd_deriv hv h).rpow_const (.inr (le_add_of_nonneg_right hv.δ.1.le)))).congr_deriv ?_
  rw [show 1 + S.δ - 1 = S.δ by ring]
  rfl

variable {a b : ℝ}

lemma mvt (f f' : ℝ → ℝ) (le : a ≤ b) (h : ∀ u ∈ Icc a b, HasDerivAt f (f' u) u) :
    ∃ u ∈ Icc a b, f b - f a = f' u * (b - a) := by
  rcases le.eq_or_lt with rfl|hab
  · exact ⟨a, left_mem_Icc.mpr le_rfl, by simp⟩
  obtain ⟨u, hu, he⟩ := exists_hasDerivAt_eq_slope f f' hab
    (fun _ hx => (h _ hx).continuousAt.continuousWithinAt)
    (fun _ hx => h _ (Ioo_subset_Icc_self hx))
  exact ⟨u, Ioo_subset_Icc_self hu, ((eq_div_iff (sub_ne_zero.mpr hab.ne')).mp he).symm⟩

structure Sweep (S : Sector) (γ C : ℝ) (X : ℝ → V 4) (a b : ℝ) : Prop where
  le : a ≤ b
  tilt (t : ℝ) : t ∈ Icc a b → Tilt S γ C (X t) (deriv X t)
  diff (t : ℝ) : t ∈ Icc a b → DifferentiableAt ℝ X t

namespace Sweep

variable (h : Sweep S γ C X a b)
include h

lemma left : Tilt S γ C (X a) (deriv X a) :=
  h.tilt _ (left_mem_Icc.mpr h.le)

lemma right : Tilt S γ C (X b) (deriv X b) :=
  h.tilt _ (right_mem_Icc.mpr h.le)

lemma depth (short : b - a ≤ C * d S (X b)) :
    d S (X a) ∈ Icc (d S (X b)/2) (2 * d S (X b)) := by
  obtain ⟨t, ht, he⟩ := mvt (d S ∘ X) (fun t => dd S (X t) (deriv X t)) h.le
    (fun _ ht => dd_deriv h.left.valid (h.diff _ ht).hasDerivAt)
  have hn : 0 ≤ d S (X b) := h.left.valid.ρ_nonneg _
  have hi : |d S (X b) - d S (X a)| ≤ 1/2 * d S (X b) := by
    simp only [Function.comp_apply] at he
    rw [he, abs_mul, abs_of_nonneg (sub_nonneg.mpr h.le)]
    apply (mul_le_mul_of_nonneg_left short (abs_nonneg _)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h.tilt _ ht).slow hn
  rw [abs_le] at hi
  constructor <;> linarith

lemma strict : γ * (b - a) ≤ foot S (X b) - foot S (X a) := by
  obtain ⟨t, ht, he⟩ := mvt (foot S ∘ X) (fun t => df S (X t) (deriv X t)) h.le
    (fun _ ht => df_deriv h.left.valid (h.diff _ ht).hasDerivAt)
  exact (mul_le_mul_of_nonneg_right (h.tilt _ ht).foot (sub_nonneg.mpr h.le)).trans_eq he.symm

lemma lower (hx : X b ∈ S.lower) : X a ∈ S.lower :=
  h.left.zone.lower.mpr ((sub_nonneg.mp
    ((mul_nonneg h.left.pos.le (sub_nonneg.mpr h.le)).trans h.strict)).trans_lt
      (h.right.zone.lower.mp hx))

lemma domain (hx : X b ∈ S.domain) : X a ∈ S.domain := by
  obtain ⟨t, ht, he⟩ := mvt (head S ∘ X) (fun t => dh S (X t) (deriv X t)) h.le
    (fun _ ht => dh_deriv h.left.valid (h.diff _ ht).hasDerivAt)
  have hi := mul_nonneg (h.left.pos.le.trans (h.tilt _ ht).head) (sub_nonneg.mpr h.le)
  exact h.left.zone.domain.mpr ((sub_nonneg.mp (hi.trans_eq he.symm)).trans_lt
    (h.right.zone.domain.mp hx))

lemma enter (hx : X b ∈ S.band) (long : C * d S (X b) ≤ b - a) : X a ∈ S.lower := by
  have hd : 0 < d S (X b) := h.left.valid.ρ_pos hx
  have hhi : X b 1 < d S (X b) * S.hi := h.left.valid.v_lt hx.1.2
  have hfoot : foot S (X b) < γ * (C * d S (X b)) := by
    unfold foot
    linarith [mul_lt_mul_of_pos_right h.left.margin hd]
  apply h.left.zone.lower.mpr
  linarith [h.strict, mul_le_mul_of_nonneg_left long h.left.pos.le]

end Sweep

end Sector

variable {S : Hy Sector} {T : Sector} {τ : ℝ}
  {x v : Hy (V 4)} {x₀ v₀ : V 4}

lemma sp2_near (hx : Near (𝓝 x₀) x) : Near (𝓝 (sp (sp x₀))) (sp (sp x)) :=
  hx.map_nhds (continuous_sp.comp continuous_sp).continuousAt

lemma d_near (h : WValid.Ref S T) (hx : Near (𝓝 x₀) x) :
    Near (𝓝 (d T x₀)) (d S x) := by
  unfold d Sector.ρ
  exact (h.r.prodMk (sp2_near hx)).map_nhds
    (f := fun p => p.1.rho p.2) (h.valid.weights.continuousAt_rho _)

lemma dd_near (h : WValid.Ref S T) (hx : Near (𝓝 x₀) x) (hv : Near (𝓝 v₀) v) :
    Near (𝓝 (dd T x₀ v₀)) (dd S x v) :=
  (((h.r.prodMk (sp2_near hx)).map_nhds
    (h.valid.weights.continuousAt_fderiv_rho _)).prodMk (sp2_near hv)).map_nhds
    (continuous_fst.clm_apply continuous_snd).continuousAt

lemma coord (hx : Near (𝓝 x₀) x) (i : Fin 4) : Near (𝓝 (x₀ i)) (x i) :=
  hx.map_nhds (continuous_apply _).continuousAt

lemma foot_near (h : WValid.Ref S T) (hx : Near (𝓝 x₀) x) :
    Near (𝓝 (foot T x₀)) (foot S x) :=
  (coord hx 1).tendsto.sub ((d_near h hx).tendsto.mul h.lo.tendsto)

lemma tilt_near (h : WValid.Ref S T)
    (hx : Near (𝓝 (tx τ 0)) x) (hv : Near (𝓝 v₀) v) (hs : Ev S.Valid) (hz : Ev (Zone S x))
    (hg : 0 < γ) (ht : γ < v₀ 1) (hc : 0 < C) (hm : T.hi - T.lo < γ * C) :
    Ev (Tilt S γ C x v) := by
  have d₀ := dd_near h hx hv
  rw [dd_tip h.valid] at d₀
  have hf : Near (𝓝 (v₀ 1)) (df S x v) := by
    simpa only [Near, df, zero_mul, sub_zero] using
      (coord hv 1).tendsto.sub (d₀.tendsto.mul h.lo.tendsto)
  have hh : Near (𝓝 (v₀ 1)) (dh S x v) := by
    simpa only [Near, dh, zero_mul, sub_zero, add_zero] using
      ((coord hv 1).tendsto.sub (d₀.tendsto.mul h.hi.tendsto)).add
        ((d₀.tendsto.mul (h.δ.tendsto.const_add 1)).mul
          ((d_near h hx).tendsto.rpow h.δ.tendsto (.inr h.valid.δ.1)))
  filter_upwards [hs, hz, (h.hi.tendsto.sub h.lo.tendsto).eventually (gt_mem_nhds hm),
    hf.ev (le_mem_nhds ht), hh.ev (le_mem_nhds ht),
    (d₀.tendsto.abs.mul_const C).eventually (ge_mem_nhds (show _ < 1/2 by simp))]
    with _ ha hb hm hf hh hd using ⟨ha, hg, hc, hm, hb, hf, hh, hd⟩

lemma enlarge {α : Type} [MetricSpace α] {x : α} (p : Hy (α → Prop))
    (h : ∀ y : Hy α, Near (𝓝 x) y → Ev (p y)) :
    ∀ᶠ z in 𝓝 x, ∀ y : Hy α, Near (𝓝 z) y → Ev (∀ᶠ v in 𝓝 y, p v) := by
  obtain ⟨s, hs, he⟩ := exists_set_of_near p h
  filter_upwards [eventually_mem_nhds_iff.mpr hs] with z hz
  intro y hy
  filter_upwards [he, hy.ev (eventually_mem_nhds_iff.mpr hz)] with _ he hy
  exact mem_of_superset hy (fun v hv => he v hv)

variable {A : Hy (Bool → Principal)} {A₀ : Bool → Principal}
    {σ : ℝ} {p : V 4}

lemma zone_tip (hd : CrossingData S τ A A₀) (hx : Near (𝓝 (tx τ 0)) x) :
    Ev (Zone S x) := by
  obtain ⟨T, h⟩ := hd.sector.exists_ref
  have h₀ : Near (𝓝 τ) (x 0) := coord hx _
  filter_upwards [hd.time (x 0) (near_zero_iff.mp
      (by simpa only [Near, sub_self] using h₀.tendsto.sub_const τ)),
    (d_near h hx).ev_lt h.R (by rw [d_tip]; exact h.valid.R_pos),
    h.bot.ev_lt (coord hx 1) h.valid.bot_neg] with _ ht hR hb using ⟨ht, hR, hb⟩

structure Regular (S : Hy Sector) (A : Hy (Bool → Principal)) (A₀ : Bool → Principal)
    (x : V 4) : Prop where
  valid : Ev S.Valid
  good (i : Bool) : Matches (A i) (A₀ i) x
  zone (y : Hy (V 4)) : Near (𝓝 x) y → Ev (Zone S y)
  agree (y : Hy (V 4)) : Near (𝓝 x) y → Ev (y ∈ S.lower) →
    Ev (A true =ᶠ[𝓝 y] A false)

lemma regular (hd : CrossingData S τ A A₀) : ∀ᶠ x in 𝓝 (tx τ 0), Regular S A A₀ x := by
  have h (y : Hy (V 4)) (hy : Near (𝓝 (tx τ 0)) y) :
      Ev (y ∈ S.lower → A true y = A false y) :=
    ev_imp.mpr (hd.agree _ (by simpa only [dist_eq_norm] using near_nhds_iff.mp hy))
  filter_upwards [eventually_all.mpr (fun i => (hd.matchesNear i).near),
    enlarge (Zone S) (fun _ => zone_tip hd),
    enlarge (fun y => y ∈ S.lower → A true y = A false y) h] with x hg hz he
  refine ⟨hd.sector.valid, hg, fun y hy => (hz y hy).mono (fun hi => hi.self_of_nhds), ?_⟩
  intro y hy hl
  filter_upwards [he y hy, hl, hd.sector.valid] with _ he hl hv
  exact (hv.isOpen_lower.eventually_mem hl).mp he

variable {z : Hy State} {z₀ : State}

lemma near_rhs {B : Hy Principal} {B₀ : Principal} (h : Matches B B₀ z₀.1)
    (hz : Near (𝓝 z₀) z) (σ : ℝ) :
    Near (𝓝 (rhs B₀ σ z₀)) (rhs B σ z) := by
  change Near (𝓝 (field B₀ σ (0, z₀))) (field B σ (0, z))
  exact (Matches.field_tends (p := (0, z₀)) h σ).near (u := (0,z)) ((Near.const 0).prodMk hz)

lemma Regular.eq (h : Regular S A A₀ z₀.1) (hz : Near (𝓝 z₀) z)
    (hl : Ev (z.1 ∈ S.lower)) :
    rhs (A₀ true) σ z₀ = rhs (A₀ false) σ z₀ := by
  refine (near_rhs (h.good true) hz σ).eq_of_eq (near_rhs (h.good false) hz σ) ?_
  filter_upwards [h.agree _ hz.fst hl] with _ he
  unfold rhs pd
  rw [he.self_of_nhds, he.fderiv_eq]

lemma tip_eq (hd : CrossingData S τ A A₀) (p : V 4) :
    rhs (A₀ true) σ (tx τ 0, p) = rhs (A₀ false) σ (tx τ 0, p) := by
  obtain ⟨u, hu⟩ := exists_near (𝓝[<] (0 : ℝ))
  have hx : Near (𝓝 (tx τ (0 : V 3))) (tx τ (tx u 0)) := by
    simpa using hu.of_within.map_nhds (f := fun u => tx τ (tx u (0 : V 2)))
      (continuousAt_const.tx (continuousAt_id.tx continuousAt_const))
  apply (regular hd).self_of_nhds.eq (hx.prodMk (.const p))
  filter_upwards [hu.mem_of_within, zone_tip hd hx] with _ hn hz
  apply hz.lower.mpr
  simp only [foot, d, Sector.ρ, sp_tx, Frame.Rates.rho_zero, zero_mul, sub_zero]
  exact hn

def Steep (S : Hy Sector) (A : Hy (Bool → Principal)) (σ γ C : ℝ) (z₀ : State) : Prop :=
  ∀ z : Hy State, Near (𝓝 z₀) z → Ev (Tilt S γ C z.1 (rhs (A true) σ z).1)

lemma exists_steep (hd : CrossingData S τ A A₀) (ht : 0 < (rhs (A₀ true) σ (tx τ 0, p)).1 1) :
    ∃ γ C, 0 < C ∧ ∀ᶠ z in 𝓝 (tx τ 0, p), Steep S A σ γ C z := by
  obtain ⟨γ, hg, hg'⟩ := exists_between ht
  obtain ⟨T, h⟩ := hd.sector.exists_ref
  obtain ⟨C, hc⟩ := exists_gt (max 0 ((T.hi - T.lo) / γ))
  rw [max_lt_iff, div_lt_iff₀' hg] at hc
  refine ⟨γ, C, hc.1, (enlarge (fun z => Tilt S γ C z.1 (rhs (A true) σ z).1) ?_).mono
    (fun _ hx z hz => (hx z hz).mono fun hi => hi.self_of_nhds)⟩
  exact fun z hz => tilt_near h hz.fst (near_rhs (hd.matchesNear true) hz σ).fst
    hd.sector.valid (zone_tip hd hz.fst) hg hg' hc.1 hc.2

structure Split (S : Hy Sector) (t : ℝ) (x : V 4) : Prop where
  lower (y : Hy (V 4)) : Near (𝓝 x) y → t < 0 → Ev (y ∈ S.lower)
  out (y : Hy (V 4)) : Near (𝓝 x) y → 0 < t → Ev (y ∉ closure S.domain)

lemma split (hd : CrossingData S τ A A₀) {X : ℝ → V 4} {v : V 4}
    (hx : X 0 = tx τ 0) (hv : HasDerivAt X v 0) (ht : 0 < v 1) :
    ∀ᶠ t in 𝓝 (0 : ℝ), Split S t (X t) := by
  obtain ⟨T, h⟩ := hd.sector.exists_ref
  have hd' : HasDerivAt (d T ∘ X) 0 0 := by
    have dr := dd_deriv h.valid hv
    rwa [hx, dd_tip h.valid] at dr
  have aux (c : ℝ) :
      ∀ᶠ t in 𝓝 (0 : ℝ), t ≠ 0 → 0 < ((X t) 1 - d T (X t) * c) / t := by
    have hs := ((hasDerivAt_pi.mp hv 1).sub (hd'.mul_const c))
    rw [zero_mul, sub_zero, hasDerivAt_iff_tendsto_slope] at hs
    apply eventually_nhdsWithin_iff.mp
    filter_upwards [hs.eventually (lt_mem_nhds ht)] with t h'
    simpa [slope_def_field, hx, show tx τ (0 : V 3) 1 = 0 from rfl] using h'
  filter_upwards [hv.continuousAt.eventually (hx ▸ regular hd), aux T.lo, aux T.hi]
    with t hr hlo hhi
  constructor
  · intro y hy ht
    have hf : foot T (X t) < 0 := by
      simpa [foot] using (lt_div_iff_of_neg ht).mp (hlo ht.ne)
    filter_upwards [hr.zone y hy, (foot_near h hy).ev (gt_mem_nhds hf)]
      with _ hz hf using hz.lower.mpr hf
  · intro y hy ht
    have hi := sub_pos.mp (show 0 < (X t) 1 - d T (X t) * T.hi by
      simpa using (lt_div_iff₀ ht).mp (hhi ht.ne'))
    filter_upwards [hr.valid, Near.ev_lt ((d_near h hy).tendsto.mul h.hi.tendsto)
      (coord hy 1) hi] with _ hv hi using exterior hv hi

end Tip

/-! ## Choosing short passages -/

def root (P : Passage) : State := (P.x 0, P.p 0)
def center (A₀ : Bool → Principal) (P : Passage) (i : Bool) : ℝ → State :=
  move (A₀ i) P.σ 0 (root P)

structure Rails (A : Hy (Bool → Principal)) (A₀ : Bool → Principal)
    (K : ℝ) (P : Passage) : Prop where
  good : P.Good
  under : Trajectory (A₀ false) P.σ P.x P.p (Icc 0 P.H)
  clear (i : Bool) {t : ℝ} : t ∈ Icc 0 P.H → Clear (A₀ i) P.σ K (root P) t
  matchAt (i : Bool) {t : ℝ} : t ∈ Icc 0 P.H → Matches (A i) (A₀ i) (center A₀ P i t).1

variable {A : Hy (Bool → Principal)} {A₀ : Bool → Principal}
  {x₀ p : V 4} {K τ σ δ t : ℝ} {P : Passage}

lemma Rails.base (r : Rails A A₀ K P) (ht : t ∈ Icc 0 P.H) :
    center A₀ P false t = (P.x t, P.p t) := by
  apply (r.clear false ht).run.unique _ rfl
  rw [uIcc_of_le ht.1]
  exact fun _ hu => r.under _ ⟨hu.1, hu.2.trans ht.2⟩

lemma Rails.p_cont (r : Rails A A₀ K P) (ht : t ∈ Icc 0 P.H) : ContinuousAt P.p t :=
  (r.under _ ht).2.continuousAt

lemma short (hm : ∀ i : Bool, Matches (A i) (A₀ i) x₀) (p : V 4) (K : ℝ) :
    ∃ δ > 0, ∀ P : Passage, P.Good →
      Trajectory (A₀ false) P.σ P.x P.p (Icc 0 P.H) →
      dist (P.x 0) x₀ < δ → dist (P.p 0) p < δ → P.H ≤ δ → Rails A A₀ K P := by
  let z : State := (x₀, p)
  let B (q : State × ℝ) (σ : ℝ) := ∀ i : Bool, Clear (A₀ i) σ K q.1 q.2 ∧
    Matches (A i) (A₀ i) (move (A₀ i) σ 0 q.1 q.2).1
  have hb (σ : ℝ) : ∀ᶠ q in 𝓝 (z, (0 : ℝ)), B q σ := by
    refine eventually_all.mpr fun i => ((hm i).good.clear_near (z := z) σ K).and ?_
    have t : Tendsto (fun q : State × ℝ => move (A₀ i) σ 0 q.1 q.2) (𝓝 (z, 0)) (𝓝 z) := by
      nth_rw 2 [← move_self (A₀ i) σ 0 z]
      change Tendsto ((system (A₀ i) σ).flowMap ∘ fun q => (0,q)) _
        (𝓝 ((system (A₀ i) σ).flowMap (0,z,0)))
      exact (((hm i).good.run (z := z) σ 0).cd.continuousAt.tendsto.comp
        (tendsto_const_nhds.prodMk_nhds tendsto_id))
    exact t.fst_nhds.eventually (hm i).near
  obtain ⟨δ, hδ, hall⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp ((hb 1).and (hb (-1)))
  refine ⟨δ, hδ, ?_⟩
  intro P hg tr hx hp ht
  have each s (hs : s ∈ Icc 0 P.H) : B (root P, s) P.σ := by
    have hd : (root P, s) ∈ Metric.closedBall (z, (0 : ℝ)) δ := by
      rw [Metric.mem_closedBall, Prod.dist_eq]
      exact max_le (max_le hx.le hp.le) (by simpa [abs_of_nonneg hs.1] using hs.2.trans ht)
    rcases hg.sign with he|he <;> rw [he]
    · exact (hall hd).1
    · exact (hall hd).2
  exact ⟨hg, tr, fun i _ hs => (each _ hs i).1, fun i _ hs => (each _ hs i).2⟩

lemma little_sub {E : Type} [NormedAddCommGroup E] {x y : Hy E} {a : E}
    (hx : Near (𝓝 a) x) (hy : Near (𝓝 a) y) : ‖x - y‖ ≺ 1 :=
  near_zero_iff.mp (by simpa only [Near, sub_self, norm_zero] using (hx.tendsto.sub hy.tendsto).norm)

variable {z : Hy (V 5)}

lemma halo (g : P.Good) (hz : P.Here z) (ht : Near (𝓝 t) (z 0))
    (hx : Near (𝓝 (P.x t)) (sp z)) : P.Halo z :=
  ⟨hz, little_sub hx (ht.map_nhds (g.cont _ (ht.closed isClosed_Icc hz)))⟩

lemma spatial (g : P.Good) (hz : P.Halo z) (ht : Near (𝓝 t) (z 0)) :
    Near (𝓝 (P.x t)) (sp z) := by
  have hx : Near (𝓝 0) (sp z - P.x (z 0)) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (near_zero_iff.mpr hz.2)
  simpa only [Near, sub_add_cancel, zero_add] using hx.tendsto.add
    (ht.map_nhds (g.cont _ (ht.closed isClosed_Icc hz.1))).tendsto

lemma tx_near {x : V 4} (ht : Near (𝓝 t) (z 0)) (hx : Near (𝓝 x) (sp z)) :
    Near (𝓝 (tx t x)) z := by
  simpa using (ht.prodMk hx).map_nhds (continuousAt_fst.tx continuousAt_snd)

namespace Tip

structure Sharp (S : Hy Sector) (τ h γ C : ℝ) (A : Hy (Bool → Principal))
    (A₀ : Bool → Principal) (K : ℝ) (P : Passage) : Prop extends Rails A A₀ K P where
  sector : WValid S
  horizon : P.H = 2 * h
  target : P.x h = tx τ 0
  width : 0 < C
  splitPt (i : Bool) {t : ℝ} : t ∈ Icc 0 P.H → Split S (t - h) (center A₀ P i t).1
  steep {t : ℝ} : t ∈ Icc 0 P.H → Steep S A P.σ γ C (center A₀ P true t)
  regular {t : ℝ} : t ∈ Icc 0 P.H → Regular S A A₀ (center A₀ P true t).1
  actual : Trajectory (A₀ true) P.σ P.x P.p (Icc 0 h)

variable {S : Hy Sector} {γ C h : ℝ}

namespace Sharp
open Ultra.Extensions
variable (s : Sharp S τ h γ C A A₀ K P)
include s

lemma edges : 0 < h ∧ h < P.H := by
  constructor <;> linarith [s.horizon, s.good.pos]

lemma shared (i : Bool) (ht : t ∈ Icc 0 h) :
    center A₀ P i t = (P.x t, P.p t) := by
  have ht' : t ∈ Icc 0 P.H := ⟨ht.1, ht.2.trans s.edges.2.le⟩
  cases i
  · exact s.base ht'
  apply (s.clear true ht').run.unique _ rfl
  rw [uIcc_of_le ht.1]
  exact fun _ hu => s.actual _ ⟨hu.1, hu.2.trans ht.2⟩

lemma split (ht : t ∈ Icc 0 P.H) : Split S (t - h) (P.x t) := by
  simpa only [s.base ht] using s.splitPt false ht

lemma before (i : Bool) (ht : t ∈ Icc 0 P.H) {x : Hy (V 4)}
    (hx : Near (𝓝 (center A₀ P i t).1) x) (hx' : Ev (x ∈ S.domain)) :
    t ≤ h := by
  by_contra! h
  exact ev_not.mp ((s.splitPt i ht).out x hx (sub_pos.mpr h)) (hx'.mono fun hi => subset_closure hi)

lemma band (hz : P.Halo z) (hb : Ev (sp z ∈ S.band)) :
    Near (𝓝 h) (z 0) ∧ Near (𝓝 (tx τ 0)) (sp z) := by
  obtain ⟨t, ht, hn⟩ := isCompact_Icc.exists_near hz.1
  have hx := spatial s.good hz hn
  have ht' := s.before (x := sp z) false ht (by rw [s.base ht]; exact hx) (hb.mono fun hi => hi.1)
  rcases ht'.eq_or_lt with rfl|hlt
  · exact ⟨hn, s.target ▸ hx⟩
  exact (ev_not.mp (hb.mono fun hi => hi.2) ((s.split ht).lower _ hx (sub_neg.mpr hlt))).elim

lemma pass : TipPass S τ (P.p h) P.σ h A₀ P where
  good := s.good
  sign := rfl
  horizon := s.horizon
  target := s.target
  covector := rfl
  under := s.under
  actual := s.actual
  launch z hz ht := (s.split (left_mem_Icc.mpr s.good.pos.le)).lower _
    (spatial s.good hz (near_zero_iff.mpr ht)) (sub_neg.mpr s.edges.1)
  terminal z hz ht := (s.split (right_mem_Icc.mpr s.good.pos.le)).out _
    (spatial s.good hz (by simpa only [Near, sub_add_cancel, zero_add]
      using (near_zero_iff.mpr ht).tendsto.add_const P.H))
    (sub_pos.mpr s.edges.2)
  band z hz hb :=
    little_sub (tx_near (s.band hz hb).1 (s.band hz hb).2) (.const _)

end Sharp

variable {z₀ : State}

structure Shot (S : Hy Sector) (γ C : ℝ) (A : Hy (Bool → Principal)) (A₀ : Bool → Principal)
    (σ : ℝ) (z : State) (δ : ℝ) (t : ℝ) (i : Bool) : Prop where
  run : Run (A₀ i) σ 0 z t
  close : dist (move (A₀ i) σ 0 z t) z < δ
  split : Split S t (move (A₀ i) σ 0 z t).1
  steep : Steep S A σ γ C (move (A₀ i) σ 0 z t)
  reg : Regular S A A₀ (move (A₀ i) σ 0 z t).1

lemma shoot (hd : CrossingData S τ A A₀) (ht : 0 < (rhs (A₀ true) σ (tx τ 0, p)).1 1)
    (hδ : 0 < δ) :
    ∃ γ C, 0 < C ∧ ∀ᶠ t in 𝓝 (0 : ℝ),
      ∀ i, Shot S γ C A A₀ σ (tx τ 0, p) δ t i := by
  obtain ⟨γ, C, hc, hs⟩ := exists_steep hd ht
  refine ⟨γ, C, hc, eventually_all.mpr fun i => ?_⟩
  let z : State := (tx τ 0, p)
  have run := (hd.matchesNear i).good.run (z := z) σ 0
  have hd' := run.deriv
  rw [move_self] at hd'
  have ct : Tendsto (move (A₀ i) σ 0 z) (𝓝 0) (𝓝 z) := by
    simpa only [move_self] using hd'.continuousAt.tendsto
  have hti : 0 < (rhs (A₀ i) σ z).1 1 := by
    cases i
    · rwa [← tip_eq hd]
    · exact ht
  filter_upwards [
    (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)).eventually run.near,
    ct.eventually (Metric.ball_mem_nhds _ hδ),
    split hd (by rw [move_self]) (dpos hd') hti, ct.eventually hs,
    ct.fst_nhds.eventually (regular hd)]
    with t hr hc sp st rg using ⟨hr, hc, sp, st, rg⟩

lemma swap (hd : CrossingData S τ A A₀) (ht : t ≤ 0)
    (hs : Shot S γ C A A₀ σ (tx τ 0, p) δ t false) :
    rhs (A₀ true) σ (move (A₀ false) σ 0 (tx τ 0, p) t) =
      rhs (A₀ false) σ (move (A₀ false) σ 0 (tx τ 0, p) t) := by
  rcases ht.eq_or_lt with rfl|ht
  · rw [move_self, tip_eq hd]
  exact hs.reg.eq (.const _) (hs.split.lower _ (.const _) ht)

lemma shifted {h : ℝ} {I : Set ℝ} {i : Bool}
    (shot : ∀ t ∈ I, Shot S γ C A A₀ σ z₀ δ (t - h) i) :
    Trajectory (A₀ i) σ
      (fun t => (move (A₀ i) σ 0 z₀ (t - h)).1)
      (fun t => (move (A₀ i) σ 0 z₀ (t - h)).2) I := by
  intro t ht
  obtain ⟨hx, hp⟩ := (shot t ht).run.traj _ right_mem_uIcc
  exact ⟨hx.comp_sub_const _ _, hp.comp_sub_const _ _⟩

lemma shifted_true (hd : CrossingData S τ A A₀)
    (shot : ∀ t ∈ Icc 0 h, Shot S γ C A A₀ σ (tx τ 0, p) δ (t - h) false) :
    Trajectory (A₀ true) σ
      (fun t => (move (A₀ false) σ 0 (tx τ 0, p) (t - h)).1)
      (fun t => (move (A₀ false) σ 0 (tx τ 0, p) (t - h)).2) (Icc 0 h) := by
  intro t ht
  have d := (shot t ht).run.deriv.comp_sub_const t h
  rw [← swap hd (sub_nonpos.mpr ht.2) (shot t ht)] at d
  rw [← ((shot t ht).reg.good true).good.force]
  exact ⟨dpos d, dmom d⟩

lemma passages (hd : CrossingData S τ A A₀) (hs : σ = 1 ∨ σ = -1)
    (ht : 0 < σ * (A₀ true (tx τ 0) *ᵥ p) 1) (K : ℝ) (hδ : 0 < δ) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∃ P : Passage, TipPass S τ p σ h A₀ P ∧
      (∀ t ∈ Icc 0 P.H, dist (P.x t) (tx τ 0) < δ ∧ dist (P.p t) p < δ) ∧
      ∃ γ C, Sharp S τ h γ C A A₀ K P := by
  let z : State := (tx τ 0, p)
  have hpos : 0 < (rhs (A₀ true) σ z).1 1 := by
    change 0 < (2 * σ) * _
    rw [mul_assoc]
    exact mul_pos (by norm_num) ht
  obtain ⟨r, hr, tiny⟩ := short hd.matchesNear p K
  obtain ⟨γ, C, hc, sh⟩ := shoot hd hpos (lt_min hδ hr)
  obtain ⟨ε, hε, shot⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp sh
  filter_upwards [Ioo_mem_nhdsGT hε, Ioo_mem_nhdsGT (half_pos hr)] with h hh hh'
  let Y i t := move (A₀ i) σ 0 z (t - h)
  let P : Passage := ⟨2*h, σ, fun t => (Y false t).1, fun t => (Y false t).2⟩
  have hhP : h ≤ P.H := by change _ ≤ 2 * h; linarith [hh.1]
  have hit i t (ht : t ∈ Icc 0 P.H) : Shot S γ C A A₀ σ z (min δ r) (t - h) i := by
    apply shot
    rw [Real.closedBall_eq_Icc]
    change t ∈ Icc 0 (2 * h) at ht
    constructor <;> linarith [ht.1, ht.2, hh.2]
  have under := shifted (hit false)
  have g : P.Good := ⟨hh.1.trans_le hhP, hs, fun _ ht => (under _ ht).1.continuousAt⟩
  have hclose {t} (ht : t ∈ Icc 0 P.H) :
      max (dist (P.x t) (tx τ 0)) (dist (P.p t) p) < δ ∧
      max (dist (P.x t) (tx τ 0)) (dist (P.p t) p) < r :=
    lt_min_iff.mp (hit false t ht).close
  have rails : Rails A A₀ K P := by
    obtain ⟨hx, hp⟩ := max_lt_iff.mp (hclose (left_mem_Icc.mpr g.pos.le)).2
    exact tiny P g under hx hp (by change 2 * h ≤ r; linarith [hh'.2])
  have cut i := fun t (ht : t ∈ Icc 0 h) => hit i t ⟨ht.1, ht.2.trans hhP⟩
  have actual := shifted_true hd (cut false)
  have endY i : Y i h = z := by simp [Y]
  have endP : (P.x h, P.p h) = (tx τ 0, p) := endY false
  have initial : root P = Y true 0 :=
    actual.unique (shifted (cut true)) isPreconnected_Icc
      (fun _ ht => ((cut false _ ht).reg.good true).good)
      (right_mem_Icc.mpr hh.1.le) (endP.trans (endY true).symm)
      0 (left_mem_Icc.mpr hh.1.le)
  have tracks i t (ht : t ∈ Icc 0 P.H) : center A₀ P i t = Y i t := by
    cases i
    · exact rails.base ht
    apply (rails.clear true ht).run.unique (X := fun u => (Y true u).1)
      (P := fun u => (Y true u).2) _ initial
    rw [uIcc_of_le ht.1]
    exact shifted fun u hu => hit true u ⟨hu.1, hu.2.trans ht.2⟩
  have sharp : Sharp S τ h γ C A A₀ K P :=
    ⟨rails, hd.sector, rfl, (Prod.mk.inj endP).1, hc,
      fun i _ ht => tracks i _ ht ▸ (hit i _ ht).split,
      fun ht => tracks true _ ht ▸ (hit true _ ht).steep,
      fun ht => tracks true _ ht ▸ (hit true _ ht).reg, actual⟩
  have tip := sharp.pass
  rw [(Prod.mk.inj endP).2] at tip
  exact ⟨P, tip, fun _ ht => max_lt_iff.mp (hclose ht).1, γ, C, sharp⟩

end Tip

/-! ## Gaining a depth on the band -/

structure Compare (W : Window) (z y : Hy (V 5)) : Prop where
  depth : W.d z ≐ W.d y
  width : W.w z ≐ W.w y
  length (i) : W.L z i ≐ W.L y i

structure Stop (W : Window) (Z : Hy (ℝ → V 5)) (a b : Hy ℝ) : Prop where
  range : Ev (a ∈ Icc 0 b)
  low : W.Low (Z a)
  span : b - a ≲ W.d (Z b)
  compare (u : Hy ℝ) : Ev (u ∈ Icc a b) → W.Band (Z u) → Compare W (Z b) (Z u)

namespace Tip

variable {S : Hy Sector} {γ C h : ℝ} {m : Hy ℝ}
local notation "R" => redWindow P S m

lemma rp_bound {a b : Hy ℝ} (hab : a ≲ b) (ha : Ev (0 < a)) (hb : Ev (0 < b))
    (hm : m ≲ 1) (hn : Ev (0 ≤ m)) : a ^ m ≲ b ^ m := by
  obtain ⟨k, hk, h⟩ := hab
  obtain ⟨M, _, hm⟩ := hm
  have hk' : 1 ≤ max 1 k := le_max_left _ _
  refine ⟨max 1 k ^ M, Real.rpow_pos_of_pos (zero_lt_one.trans_le hk') _, ?_⟩
  filter_upwards [ha, hb, hn, h, hm] with _ ha hb hn h hm
  rw [abs_of_pos ha, abs_of_pos hb] at h
  rw [abs_of_nonneg hn, abs_one, mul_one] at hm
  rw [abs_of_pos (Real.rpow_pos_of_pos ha _), abs_of_pos (Real.rpow_pos_of_pos hb _)]
  apply (Real.rpow_le_rpow ha.le h hn).trans
  rw [Real.mul_rpow hk.le hb.le]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hb.le _)
  exact (Real.rpow_le_rpow hk.le (le_max_right _ _) hn).trans
    (Real.rpow_le_rpow_of_exponent_le hk' hm)

def exponent (S : Sector) : V 5 := tx 0 (S.r.weight4)

lemma exp_mem {T : Sector} (h : T.Valid) (i : Fin 5) : exponent T i ∈ Icc 0 1 := by
  cases i using Fin.cases with
  | zero => exact ⟨le_rfl, zero_le_one⟩
  | succ i => exact h.weights.weight4 i

lemma L_eq [UIdx] (z : V 5) (i : Fin 5) :
    (R).L z i = (R).d z ^ exponent S i := by
  cases i using Fin.cases with
  | zero => exact (Real.rpow_zero _).symm
  | succ i => exact S.r.scale4_apply _ i

lemma normal (h : WValid S) (hm : Ev (3 ≤ m)) : (R).Normal := by
  intro z hz
  have hp : Ev (0 < (R).d z) :=
    (h.valid.and hz.2).mono fun h => h.1.ρ_pos h.2
  have hu : Ev ((R).d z ≤ 1) :=
    (h.valid.and hz.2).mono fun h => (h.1.ρ_lt_one_band h.2).le
  have hw : Ev (0 < (R).w z) := hp.mono fun h => Real.rpow_pos_of_pos h _
  have hl i : Ev (0 < (R).L z i) := hp.mono fun h => by
    rw [L_eq]; exact Real.rpow_pos_of_pos h _
  refine ⟨hp, .of_le (hp.mono le_of_lt) hu, hw, .of_le (hw.mono le_of_lt) ?_, hl,
    fun i => .of_le (hp.mono le_of_lt) ?_, fun i => .of_le ((hl i).mono le_of_lt) ?_⟩
  · filter_upwards [hp, hu, hm] with _ hp hu hm
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hp hu (show _ ≤ m by norm_num; exact hm)
  · filter_upwards [hp, hu, h.valid] with _ hp hu hv
    rw [L_eq]
    exact Real.self_le_rpow_of_le_one hp.le hu (exp_mem hv i).2
  · filter_upwards [hp, hu, h.valid] with _ hp hu hv
    rw [L_eq]
    exact Real.rpow_le_one hp.le hu (exp_mem hv i).1

lemma compare {y : Hy (V 5)} (hs : WValid S) (hn : Ev (3 ≤ m)) (hm : m ≲ 1)
    (hz : (R).Band z) (hy : (R).Band y)
    (hd : (R).d z ≐ (R).d y) : Compare R z y := by
  have hp := (normal hs hn z hz).d_pos
  have hq := (normal hs hn y hy).d_pos
  have aux (f : Hy ℝ) (hf : f ≲ 1) (hn : Ev (0 ≤ f)) : (R).d z ^ f ≐ (R).d y ^ f :=
    ⟨rp_bound hd.1 hp hq hf hn, rp_bound hd.2 hq hp hf hn⟩
  refine ⟨hd, aux m hm (hn.mono fun hi => le_trans (by norm_num) hi), fun i => ?_⟩
  have hg := hs.valid.mono (fun h => exp_mem h i)
  have hp' := hg.mono fun h => h.1
  simp only [L_eq]
  exact aux _ (.of_le hp' (hg.mono fun h => h.2)) hp'

lemma here (hs : WValid S) :
    (R).Here true z ↔ P.Halo z ∧ Ev (sp z ∈ S.domain) := by
  constructor
  · rintro (hl | hb)
    · exact ⟨hl.1, (hs.valid.and hl.2).mono fun hi => hi.1.lower_subset hi.2⟩
    · exact ⟨hb.1, hb.2.mono fun hi => hi.1⟩
  · rintro ⟨hz, hd⟩
    by_cases h : Ev (sp z ∈ S.lower)
    · exact Or.inl ⟨hz, h⟩
    · exact Or.inr ⟨hz, hd.and (ev_not.mpr h)⟩

lemma Sharp.tiny (s : Sharp S τ h γ C A A₀ K P) (hz : (R).Band z) :
    Near (𝓝 0) ((R).d z) := by
  obtain ⟨T, ht⟩ := s.sector.exists_ref
  have hb := d_near ht (s.band hz.1 hz.2).2
  rw [d_tip] at hb
  exact hb

lemma Sharp.stop (s : Sharp S τ h γ C A A₀ K P) (hn : Ev (3 ≤ m)) (hm : m ≲ 1)
    (Z : Hy (ℝ → V 5)) (b : Hy ℝ)
    (ha : ∀ a : Hy ℝ, Ev (a ∈ Icc 0 b) → P.Halo (Z a))
    (hs : ∀ a : Hy ℝ, Ev (a ∈ Icc 0 b) → Ev (Sweep S γ C (sp ∘ Z) a b))
    (ht : Ev ((Z b) 0 = b)) (hb : (R).Band (Z b)) :
    ∃ a, Stop R Z a b := by
  let a : Hy ℝ := b - C * (R).d (Z b)
  have hpos := (normal s.sector hn _ hb).d_pos
  have nb : Near (𝓝 h) b := (s.band hb.1 hb.2).1.congr ht
  have na : Near (𝓝 h) a := by
    simpa only [Near, a, mul_zero, sub_zero] using nb.tendsto.sub ((s.tiny hb).tendsto.const_mul C)
  have hr : Ev (a ∈ Icc 0 b) :=
    (na.ev (le_mem_nhds s.edges.1)).and (hpos.mono fun hp => sub_le_self _ (mul_pos s.width hp).le)
  have he : Ev (C * (R).d (Z b) = b - a) := .of_forall (sub_sub_cancel _ _).symm
  refine ⟨a, hr, ⟨ha a hr, ?_⟩, ?_, fun u hu hbu => ?_⟩
  · filter_upwards [hs a hr, hb.2, he] with _ sw sb se using sw.enter sb se.le
  · simpa only [a, sub_sub_cancel, one_mul] using (Bound.const C).mul (Bound.refl ((R).d (Z b)))
  · refine compare s.sector hn hm hb hbu ?_
    have hr' : Ev (u ∈ Icc 0 b) := (hr.and hu).mono fun hi => ⟨hi.1.1.trans hi.2.1, hi.2.2⟩
    have depth : Ev ((R).d (Z u) ∈ Icc ((R).d (Z b)/2) (2 * (R).d (Z b))) := by
      filter_upwards [hu, hs u hr', he] with _ hu sw se
      exact sw.depth ((sub_le_sub_left hu.1 _).trans_eq se.symm)
    have hpos' := (normal s.sector hn _ hbu).d_pos
    constructor <;> refine ⟨2, by norm_num, ?_⟩
    · filter_upwards [depth, hpos, hpos'] with _ hd hp hq
      rw [abs_of_pos hp, abs_of_pos hq]
      linarith [hd.1]
    · filter_upwards [depth, hpos, hpos'] with _ hd hp hq
      rw [abs_of_pos hp, abs_of_pos hq]
      exact hd.2

end Tip

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.HJ
