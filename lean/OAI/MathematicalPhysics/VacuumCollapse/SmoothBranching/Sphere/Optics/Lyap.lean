module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import Mathlib.Analysis.Calculus.MeanValue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact

/-!
# Long neck stability lemma

The log-radial evolution on the neck has state `(x,z)`
(angle and rescaled angular momentum), with damping `z' = -z + perturbation`.
Parameter `u` runs like exp(t/4) up to 1.
At `u = 0`, zero angular momentum is an exact equilibrium. In the scaling
limit it's an equilibrium at *every* u, with the momentum perturbation
vanishing even to first order. This implies tracking of the equilibrium
throughout the passage, no matter how long, even in secant (C¹).

All closeness here by absolute hyperreals.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Optics.Lyap

set_option autoImplicit false

open Extensions Ultra.Extensions
open Ultra Topology _root_.Filter Set
open scoped ContDiff

@[expose] public section

abbrev Field (E : Type) := (ℝ × E × E) → E × E

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Ramp (u : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, u t ∈ Ioc 0 1 ∧ HasDerivWithinAt u (u t / 4) s t

def Runs (F : ℝ → Field E) (u : ℝ → ℝ) (x z : ℝ → E) (s : Set ℝ) : Prop :=
  ∀ t ∈ s,
    let w := F t (u t, x t, z t)
    HasDerivWithinAt x w.1 s t ∧ HasDerivWithinAt z (w.2 - z t) s t

/-- Structure of the forcing near `z = 0`. -/
structure Shape (k : ℕ∞ω) (F : Hy (ℝ → Field E)) (G : Field E)
    (s : Hy (Set ℝ)) (zone : Set E) : Prop where
  isOpen : IsOpen zone
  tends {x : E} {u : ℝ} (hx : x ∈ zone) (hu : u ∈ Ioo (-2 : ℝ) 2)
    {t : Hy ℝ} (ht : Ev (t ∈ s)) : TendsCAt k uf (fun _ => F t) G (u, x, 0)
  vanishes {x : E} {u : ℝ} (hx : x ∈ zone) (hu : u ∈ Ioo (-2 : ℝ) 2) :
    G (u, x, 0) = 0 ∧ fderiv ℝ (fun p => (G p).2) (u, x, 0) = 0
  exactZero {x : E} (hx : x ∈ zone) {t : Hy ℝ} (ht : Ev (t ∈ s)) {y : Hy E}
    (hy : Near (𝓝 x) y) : Ev (F t (0, y, 0) = 0)

lemma Ramp.mono {u : ℝ → ℝ} {s t : Set ℝ} (h : Ramp u s) (ht : t ⊆ s) : Ramp u t :=
  fun _ hi => ⟨(h _ (ht hi)).1, (h _ (ht hi)).2.mono ht⟩

lemma Runs.mono {F : ℝ → Field E} {x z : ℝ → E} {u : ℝ → ℝ} {s t : Set ℝ}
    (h : Runs F u x z s) (ht : t ⊆ s) : Runs F u x z t :=
  fun _ hi => ⟨(h _ (ht hi)).1.mono ht, (h _ (ht hi)).2.mono ht⟩

variable {F : Hy (ℝ → Field E)} {G : Field E} {s : Hy (Set ℝ)} {zone : Set E}

lemma Shape.mono {k : ℕ∞ω} {r : Hy (Set ℝ)} (h : Shape k F G s zone)
    (hr : Ev (r ⊆ s)) : Shape k F G r zone where
  isOpen := h.isOpen
  vanishes := h.vanishes
  tends hx hu _ ht := h.tends hx hu (by filter_upwards [hr, ht] with _ hi hi' using hi hi')
  exactZero hx _ ht _ hy := h.exactZero hx (by filter_upwards [hr, ht] with _ hi hi' using hi hi') hy

lemma Shape.of_le {k m : ℕ∞ω} (h : Shape k F G s zone) (hm : m ≤ k) : Shape m F G s zone :=
 { h with tends := fun hx hu _ ht => (h.tends hx hu ht).of_le hm }

end

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Fencing -/

section Fence

variable {a b t M : ℝ} {x z : ℝ → E} {v w : E}

lemma rightSet (ht : t ∈ Ico a b) : Icc a b ∈ 𝓝[≥] t :=
  mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)

lemma rightSlope (hx : HasDerivWithinAt x v (Icc a b) t) (ht : t ∈ Ico a b) :
    Tendsto (slope x t) (𝓝[>] t) (𝓝 v) :=
  (hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp <|
    hasDerivWithinAt_Ioi_iff_Ici.mpr (hx.mono_of_mem_nhdsWithin (rightSet ht))

def rate (M : ℝ) (v : E × E) (z : E) : ℝ :=
  ‖v.1‖ + M * (‖v.2‖ - ‖z‖)

lemma slope_le {r : ℝ} (hl : t < r) (hu : r < t + 1) (hm : 0 ≤ M) :
    slope (fun s => ‖x s‖ + M * ‖z s‖) t r ≤ rate M (slope x t r, slope z t r + z t) (z t) := by
  have hr := (sub_pos.mpr hl).le
  have hz := norm_add_le ((1 - (r - t)) • z t) ((r - t) • (slope z t r + z t))
  have e : (1 - (r - t)) • z t + (r - t) • (slope z t r + z t) = z r := by
    rw [smul_add, sub_smul, one_smul, sub_smul_slope, vsub_eq_sub]
    abel
  rw [e, norm_smul, norm_smul, Real.norm_of_nonneg hr, Real.norm_of_nonneg (by linarith : 0 ≤ 1 - (r - t))] at hz
  have hx := norm_add_le ((r - t) • slope x t r) (x t)
  have e : (r - t) • slope x t r + x t = x r := by rw [sub_smul_slope]; simp
  rw [e, norm_smul, Real.norm_of_nonneg hr] at hx
  rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hl)]
  simp only [rate]
  linear_combination hx + mul_le_mul_of_nonneg_left hz hm

lemma freq (hm : 0 ≤ M) (hx : HasDerivWithinAt x v (Icc a b) t)
    (hz : HasDerivWithinAt z (w - z t) (Icc a b) t) (ht : t ∈ Ico a b)
    (r : ℝ) (hr : rate M (v, w) (z t) < r) :
    ∃ᶠ s in 𝓝[>] t, slope (fun y => ‖x y‖ + M * ‖z y‖) t s < r := by
  apply Eventually.frequently
  have hz' := (rightSlope hz ht).add_const (z t)
  rw [sub_add_cancel] at hz'
  have h : Tendsto (fun s => rate M (slope x t s, slope z t s + z t) (z t))
      (𝓝[>] t) (𝓝 (rate M (v, w) (z t))) :=
    (rightSlope hx ht).norm.add ((hz'.norm.sub_const _).const_mul M)
  filter_upwards [Ioo_mem_nhdsGT (lt_add_one t), h.eventually (gt_mem_nhds hr)] with s hs h
  exact (slope_le hs.1 hs.2 hm).trans_lt h

def energy (M : ℝ) (x₀ x z : E) : ℝ := ‖x - x₀‖ + M * ‖z‖

def fence (M d u : ℝ) : ℝ := d + 8 * (1 + M) * d * u

lemma bound {F : ℝ → Field E} {u : ℝ → ℝ} {d : ℝ} {x₀ : E}
    (hm : 0 ≤ M) (hu : Ramp u (Icc a b)) (hr : Runs F u x z (Icc a b))
    (hi : energy M x₀ (x a) (z a) ≤ fence M d (u a))
    (hb : ∀ s ∈ Icc a b, energy M x₀ (x s) (z s) = fence M d (u s) →
      rate M (F s (u s, x s, z s)) (z s) < 8 * (1 + M) * d * (u s / 4))
    (ht : t ∈ Icc a b) :
    energy M x₀ (x t) (z t) ≤ fence M d (u t) := by
  have hd (s : ℝ) (hs : s ∈ Icc a b) :
      HasDerivWithinAt (fun s => fence M d (u s)) (8 * (1 + M) * d * (u s / 4)) (Icc a b) s :=
    ((hu s hs).2.const_mul _).const_add _
  refine image_le_of_liminf_slope_right_lt_deriv_boundary'
    (f := fun s => energy M x₀ (x s) (z s)) (B := fun s => fence M d (u s)) ?_ ?_ hi
    (fun s hs => (hd s hs).continuousWithinAt)
    (fun s hs => (hd s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (rightSet hs))
    (fun s hs => hb s (Ico_subset_Icc_self hs)) ht
  · intro s hs
    exact ((hr s hs).1.continuousWithinAt.sub continuousWithinAt_const).norm.add
      (continuousWithinAt_const.mul (hr s hs).2.continuousWithinAt.norm)
  · intro s hs
    have h := hr s (Ico_subset_Icc_self hs)
    exact freq hm (h.1.sub_const x₀) h.2 hs

end Fence

variable {F : Hy (ℝ → Field E)} {G : Field E} {s : Hy (Set ℝ)} {zone : Set E}
  {t a b : Hy ℝ} {x₀ : E}

/-! ### Size estimates -/

lemma shadow {u : Hy ℝ} (hu : Ev (u ∈ Ioc 0 1)) :
    ∃ v ∈ Icc (0 : ℝ) 1, Near (𝓝 v) u :=
  isCompact_Icc.exists_near (hu.mono (fun hi => Ioc_subset_Icc_self hi))

lemma inside {u : ℝ} (hu : u ∈ Icc 0 1) : u ∈ Ioo (-2) 2 :=
  ⟨(show (-2 : ℝ) < 0 by norm_num).trans_le hu.1, hu.2.trans_lt (by norm_num)⟩

/-- Forcing is infinitesimal times u (crucial for summing). -/
lemma Shape.mild (h : Shape 1 F G s zone) (hx₀ : x₀ ∈ zone) (ht : Ev (t ∈ s))
    {u : Hy ℝ} (hu : Ev (u ∈ Ioc 0 1)) {x : Hy E} (hx : Near (𝓝 x₀) x) {d : ℝ} (hd : 0 < d) :
    Ev (‖F t (u, x, 0)‖ ≤ d * u) := by
  obtain ⟨v, hv, hv'⟩ := shadow hu
  have T : TendsCAt 1 uf (fun _ w => F t (w, x, 0)) (fun _ => 0) v := by
    refine ((tendsCAt_id.prodMk (tendsCAt_const (hx.prodMk (Near.const 0)).tendsto)).andThen
      (h.tends hx₀ (inside hv) ht)).congr (Eventually.of_forall (fun _ => rfl)) ?_
    filter_upwards [isOpen_Ioo.mem_nhds (inside hv)] with w hw using (h.vanishes hx₀ hw).1
  rcases hv.1.eq_or_lt with e|e
  · subst v
    filter_upwards [(T.isLittleO tendsto_const_nhds hv'.tendsto).bound hd, h.exactZero hx₀ ht hx, hu]
      with i hi he hu
    simpa [he, abs_of_pos hu.1] using hi
  · have hlt := (T.near hv').norm.ev_lt ((Near.const d).mul hv') (by simpa using mul_pos hd e)
    filter_upwards [hlt] with i hi using hi.le

lemma tiny (p : Hy (ℝ → Prop)) (h : ∀ d : ℝ, 0 < d → Ev (p d)) :
    ∃ d : Hy ℝ, Near (𝓝 0) d ∧ Ev (0 < d) ∧ Ev (p d) := by
  obtain ⟨n, hn, hp⟩ := overspill (fun n => p (1 / (n + 1 : ℝ))) fun _ => h _ (by positivity)
  exact ⟨1 / (n + 1 : ℝ), tendsto_one_div_add_atTop_nhds_zero_nat.comp hn.tendsto, .of_forall (by intro; positivity), hp⟩

lemma Shape.amplitude [ProperSpace E] (h : Shape 1 F G s zone) (hx₀ : x₀ ∈ zone)
    {e : Hy ℝ} (he : Near (𝓝 0) e) :
    ∃ d : Hy ℝ, Near (𝓝 0) d ∧ Ev (0 < d) ∧ Ev (e < d) ∧
      ∀ {t : Hy ℝ}, Ev (t ∈ s) → ∀ {u : Hy ℝ}, Ev (u ∈ Ioc 0 1) →
      ∀ {x : Hy E}, Near (𝓝 x₀) x → Ev (‖F t (u, x, 0)‖ ≤ d * u) := by
  obtain ⟨K, hK, hx, hsub⟩ := exists_compact_subset h.isOpen hx₀
  obtain ⟨d, nd, pd, ed⟩ := tiny (fun d => e < d ∧ ∀ t ∈ s, ∀ u ∈ Ioc 0 1,
    ∀ x ∈ K, ‖F t (u, x, 0)‖ ≤ d * u) fun d hd => by
      refine ev_and.mpr ⟨he.ev_lt (Near.const d) hd,
        ev_forall.mpr fun t => ev_imp.mpr fun ht => ev_forall.mpr fun u =>
        ev_imp.mpr fun hu => ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_⟩
      obtain ⟨y, hy, ny⟩ := hK.exists_near hx
      exact h.mild (hsub hy) ht hu ny hd
  refine ⟨d, nd, pd, (ev_and.mp ed).1, fun ht _ hu _ ny => ?_⟩
  filter_upwards [ed, ht, hu, ny.mem (mem_interior_iff_mem_nhds.mp hx)] with i hi h₁ h₂ h₃
  exact hi.2 _ h₁ _ h₂ _ h₃

lemma Shape.choose (h : Shape 1 F G s zone) (hx₀ : x₀ ∈ zone) (ht : Ev (t ∈ s)) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ v ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ (fun p => (G p).1) (v, x₀, 0)‖+1 / 2 ≤ M/2 := by
  have hc : ContinuousOn (fun v => fderiv ℝ (fun p => (G p).1) (v, x₀, 0)) (Icc 0 1) := fun v hv =>
    (((h.tends hx₀ (inside hv) ht).fst.contDiffAt.continuousAt_fderiv one_ne_zero).comp
      (f := fun v => (v, x₀, 0))
      (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have h0 : 0 ≤ C := le_trans (norm_nonneg _) (hC _ (left_mem_Icc.mpr zero_le_one))
  exact ⟨2 * C + 1, by linarith, fun v hv => by linarith [hC v hv]⟩

lemma estimate {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {g : Hy (D → E)} {g₀ : D → E}
    {x : D} (h : TendsCAt 1 uf @g g₀ x) {y z : Hy D} (hy : Near (𝓝 x) y) (hz : Near (𝓝 x) z)
    {c : ℝ} (hc : ‖fderiv ℝ g₀ x‖ + 1 / 2 ≤ c) :
    Ev (‖g z‖ ≤ ‖g y‖ + c * ‖z - y‖) := by
  filter_upwards [(h.isLittleO hy.tendsto hz.tendsto).bound (show 0 < 1 / 2 by norm_num)] with i hi
  linear_combination hi + (fderiv ℝ g₀ x).le_opNorm (z - y)
    + norm_sub_norm_le (g z) (g y) + norm_sub_norm_le (g z - g y) (fderiv ℝ g₀ x (z - y))
    + mul_le_mul_of_nonneg_right hc (norm_nonneg (z - y))

lemma Shape.lowerRate (h : Shape 1 F G s zone) (hx₀ : x₀ ∈ zone) {M : ℝ} (hm : 0 ≤ M)
    (hc : ∀ v ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ (fun p => (G p).1) (v, x₀, 0)‖+1 / 2 ≤ M/2)
    (ht : Ev (t ∈ s)) {u : Hy ℝ} (hu : Ev (u ∈ Ioc 0 1))
    {x z : Hy E} (hx : Near (𝓝 x₀) x) (hz : Near (𝓝 0) z) :
    Ev (rate M (F t (u, x, z)) z ≤ (1 + M) * ‖F t (u, x, 0)‖) := by
  obtain ⟨v, hv, nv⟩ := shadow hu
  have T := h.tends hx₀ (inside hv) ht
  have c : ‖fderiv ℝ (fun p => (G p).2) (v, x₀, 0)‖+1 / 2 ≤ 1 / 2 := by
    simp [(h.vanishes hx₀ (inside hv)).2]
  have y := nv.prodMk (hx.prodMk (Near.const (0 : E)))
  have w := nv.prodMk (hx.prodMk hz)
  filter_upwards [estimate T.fst y w (hc v hv), estimate T.snd y w c] with i h₁ h₂
  have e : ‖(u, x, z) - (u, x, (0 : E))‖ = ‖z‖ := by simp [Prod.norm_def]
  rw [e] at h₁ h₂
  unfold rate
  let p := F t (u, x, 0)
  have fst : ‖p.1‖ ≤ ‖p‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have snd : ‖p.2‖ ≤ ‖p‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  linear_combination h₁ + M * h₂ + fst + M * snd

omit [NormedSpace ℝ E] in
lemma fenced {M : ℝ} (hm : 1 ≤ M) {d u : Hy ℝ} (nd : Near (𝓝 0) d) (hu : Ev (u ∈ Ioc 0 1))
    {x z : Hy E} (h : Ev (energy M x₀ x z ≤ fence M d u)) :
    Near (𝓝 x₀) x ∧ Near (𝓝 0) z := by
  obtain ⟨v, -, nv⟩ := shadow hu
  have hf : Near (𝓝 0) (fence M d u) := by
    simpa [fence] using nd.add (((Near.const (8 * (1 + M))).mul nd).mul nv)
  have mp := zero_le_one.trans hm
  constructor
  · refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
      (.of_forall fun _ => norm_nonneg _) ?_ hf.tendsto)
    filter_upwards [h] with i hi
    exact le_trans (le_add_of_nonneg_right (by positivity : 0 ≤ M * ‖z‖)) hi
  · refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
      (.of_forall fun _ => norm_nonneg _) ?_ hf.tendsto)
    filter_upwards [h] with i hi
    rw [sub_zero]
    exact le_trans (le_mul_of_one_le_left (norm_nonneg _) hm)
      (le_trans (le_add_of_nonneg_left (norm_nonneg _)) hi)

variable {u : Hy (ℝ → ℝ)} {x z : Hy (ℝ → E)}

/-- A solution starting near equilibrium stays near it throughout. -/
public theorem Shape.stable [ProperSpace E] (h : Shape 1 F G (Icc a b) zone)
    (hx₀ : x₀ ∈ zone) (hu : Ev (Ramp u (Icc a b))) (hr : Ev (Runs F u x z (Icc a b)))
    (hx : Near (𝓝 x₀) (x a)) (hz : Near (𝓝 0) (z a)) (ht : Ev (t ∈ Icc a b)) :
    Near (𝓝 x₀) (x t) ∧ Near (𝓝 0) (z t) := by
  have eu {v : Hy ℝ} (hv : Ev (v ∈ Icc a b)) : Ev (u v ∈ Ioc 0 1) := by
    filter_upwards [hu, hv] with _ hi hi' using (hi _ hi').1
  obtain ⟨M, hm, hc⟩ := h.choose hx₀ ht
  have mp := zero_le_one.trans hm
  have he : Near (𝓝 0) (energy M x₀ (x a) (z a)) := by
    simpa [energy] using (hx.sub (Near.const x₀)).norm.add ((Near.const M).mul hz.norm)
  obtain ⟨d, nd, pd, ed, bd⟩ := h.amplitude hx₀ he
  have hb : Ev (∀ v ∈ Icc a b, energy M x₀ (x v) (z v) = fence M d (u v) →
      rate M (F v (u v, x v, z v)) (z v) < 8 * (1 + M) * d * (u v / 4)) := by
    refine ev_forall.mpr fun v => ev_imp.mpr fun hv => ev_imp.mpr fun eq => ?_
    have uv := eu hv
    obtain ⟨nx, nz⟩ := fenced hm nd uv (eq.mono fun hi => hi.le)
    filter_upwards [bd hv uv nx, h.lowerRate hx₀ mp hc hv uv nx nz, pd, uv]
      with i hb hr hd hu
    refine hr.trans_lt ((mul_le_mul_of_nonneg_left hb (by positivity)).trans_lt ?_)
    have up := hu.1
    have hp : 0 < (1 + M) * d * u v := by positivity
    linear_combination hp
  apply fenced hm nd (eu ht)
  filter_upwards [hu, hr, hb, ht, pd, ed] with i hu hr hb ht hd he
  refine bound mp hu hr (he.le.trans ?_) hb ht
  have up := (hu a (left_mem_Icc.mpr (ht.1.trans ht.2))).1.1
  unfold fence
  exact le_add_of_nonneg_right (by positivity)

/-! ### Secants by doubling -/

abbrev Stage (E : Type) := ℝ × E × E

def base (p : Stage (E × E)) : Stage E := (p.1, p.2.1.1, p.2.2.1)
def offset (p : Stage (E × E)) : Stage E := (0, p.2.1.2, p.2.2.2)
def move (d : ℝ) (p : Stage (E × E)) : Stage E := base p + d • offset p

def pair (d : ℝ) (f : Stage E → E) (p : Stage (E × E)) : E × E :=
  (f (base p), d⁻¹ • (f (move d p) - f (base p)))

def jet (f : Stage E → E) (p : Stage (E × E)) : E × E :=
  (f (base p), fderiv ℝ f (base p) (offset p))

def pairField (d : ℝ) (f : Field E) : Field (E × E) :=
  fun p => (pair d (fun y => (f y).1) p, pair d (fun y => (f y).2) p)

def jetField (f : Field E) : Field (E × E) :=
  fun p => (jet (fun y => (f y).1) p, jet (fun y => (f y).2) p)

lemma baseCd : ContDiff ℝ 1 (base (E := E)) := by unfold base; fun_prop
lemma offsetCd : ContDiff ℝ 1 (offset (E := E)) := by unfold offset; fun_prop

variable {d : Hy ℝ}

lemma tendsPair [ProperSpace E] (hd : Near (𝓝 0) d) (pd : Ev (d ≠ 0))
    {f : Hy (Stage E → E)} {g : Stage E → E} {p : Stage (E × E)}
    (hf : TendsCAt 2 uf @f g (base p)) :
    TendsCAt 1 uf (fun _ => pair d f) (jet g) p := by
  have hb : TendsCAt 1 uf (fun _ => base) base p := baseCd.contDiffAt.tendsCAt
  have ho : TendsCAt 1 uf (fun _ => offset) offset p := offsetCd.contDiffAt.tendsCAt
  have hm : TendsCAt 1 uf (fun _ => move d) base p := by
    unfold move
    simpa using hb.add ((tendsCAt_const hd.tendsto).smul ho)
  have hs : TendsCAt 1 uf (fun _ q => d⁻¹ • (move d q - base q)) offset p := by
    refine ho.congr ?_ (EventuallyEq.refl _ _)
    filter_upwards [tendsto_fst.eventually pd] with ⟨i, q⟩ hi
    simp [move, inv_smul_smul₀ hi]
  exact (hb.andThen (hf.of_le (by decide))).prodMk
    (hb.smul_sub_post (c := fun _ : UIdx => d⁻¹) hm hs hf (by decide) (by decide))

lemma tendsPairField [ProperSpace E] (hd : Near (𝓝 0) d) (pd : Ev (d ≠ 0))
    {f : Hy (Field E)} {p : Stage (E × E)} (hf : TendsCAt 2 uf @f G (base p)) :
    TendsCAt 1 uf (fun _ => pairField d f) (jetField G) p :=
  (tendsPair hd pd hf.fst).prodMk (tendsPair hd pd hf.snd)

lemma pairZero {d : ℝ} {p : Stage (E × E)} (hb : G (base p) = 0) (hm : G (move d p) = 0) :
    pairField d G p = 0 := by simp [pairField, pair, hb, hm]

lemma pairDeriv {d : ℝ} {f : Stage E → E} {p : Stage (E × E)}
    (hb : HasFDerivAt f (0 : _ →L[ℝ] _) (base p)) (hm : HasFDerivAt f (0 : _ →L[ℝ] _) (move d p)) :
    fderiv ℝ (pair d f) p = 0 := by
  have md : DifferentiableAt ℝ (move d) p :=
    ((baseCd.add (offsetCd.const_smul d)).differentiable one_ne_zero p)
  have g := hb.comp p (baseCd.differentiable one_ne_zero p).hasFDerivAt
  have k := (hm.comp p md.hasFDerivAt).sub g
  apply (g.prodMk (k.const_smul d⁻¹)).fderiv.trans
  ext; all_goals simp

lemma move_zero (d u : ℝ) (x : E × E) :
    move d (u, x, 0) = (u, x.1 + d • x.2, 0) := by simp [move, base, offset]

/-- Vanishing of the doubled ideal field follows by approximation with small
    secants of the ideal field itself. -/
lemma Shape.jetVanishing [ProperSpace E] (h : Shape 2 F G s zone) (ht : Ev (t ∈ s))
    (hd : Near (𝓝 0) d) (pd : Ev (d ≠ 0))
    {x : E × E} {v : ℝ} (hx : x.1 ∈ zone) (hv : v ∈ Ioo (-2 : ℝ) 2) :
    jetField G (v, x, 0) = 0 ∧ fderiv ℝ (fun p => (jetField G p).2) (v, x, 0) = 0 := by
  have hz : Ev (x.1 + d • x.2 ∈ zone) := by
    have nx := (Near.const x.1).add (hd.smul (Near.const x.2))
    exact nx.open h.isOpen (by simpa using hx)
  have T : TendsCAt 1 uf (fun _ => pairField d G) (jetField G) (v, x, 0) :=
    tendsPairField hd pd (h.tends hx hv ht).contDiffAt.tendsCAt
  constructor
  · apply (T.near (Near.const _)).eq_of_const
    filter_upwards [hz] with _ hz
    refine pairZero (h.vanishes hx hv).1 ?_
    rw [move_zero]
    exact (h.vanishes hz hv).1
  · have hdg (y : E) (hy : y ∈ zone) :
        HasFDerivAt (fun p => (G p).2) (0 : _ →L[ℝ] _) (v, y, 0) := by
      rw [←(h.vanishes hy hv).2]
      exact ((h.tends hy hv ht).snd.contDiffAt.differentiableAt (by decide)).hasFDerivAt
    apply ((T.snd.fderiv_right (m := 0) (by decide)).near (Near.const _)).eq_of_const
    filter_upwards [hz] with _ hz
    refine pairDeriv (p := (v, x, 0)) (hdg _ hx) ?_
    rw [move_zero]
    exact hdg _ hz

lemma Shape.doubled [ProperSpace E] (h : Shape 2 F G s zone) (ht : Ev (t ∈ s))
    (hd : Near (𝓝 0) d) (pd : Ev (d ≠ 0)) :
    Shape 1 (fun v => pairField d (F v)) (jetField G) s (Prod.fst ⁻¹' zone) where
  isOpen := h.isOpen.preimage continuous_fst
  tends hx hv _ hi := tendsPairField hd pd (h.tends hx hv hi)
  vanishes hx hv := h.jetVanishing ht hd pd hx hv
  exactZero {x} hx _ hi y hy := by
    have n : Near (𝓝 x.1) (y.1 + d • y.2) := by simpa using hy.fst.add (hd.smul hy.snd)
    filter_upwards [h.exactZero hx hi hy.fst, h.exactZero hx hi n] with _ hb hm
    refine pairZero hb ?_
    rw [move_zero]; exact hm

def doubled (d : ℝ) (x y : ℝ → E) (t : ℝ) : E × E :=
  (x t, d⁻¹ • (y t - x t))

lemma Runs.pair {F : ℝ → Field E} {u : ℝ → ℝ} {x z y w : ℝ → E} {s : Set ℝ}
    (hx : Runs F u x z s) (hy : Runs F u y w s) {d : ℝ} (hd : d ≠ 0) :
    Runs (fun t => pairField d (F t)) u (doubled d x y) (doubled d z w) s := by
  intro t ht
  have e : move d (u t, doubled d x y t, doubled d z w t) = (u t, y t, w t) := by
    simp [move, base, offset, doubled, smul_inv_smul₀ hd]
  obtain ⟨a, b⟩ := hx _ ht
  obtain ⟨c, f⟩ := hy _ ht
  simp only [pairField, Lyap.pair, e]
  refine ⟨a.prodMk ((c.sub a).const_smul _), ?_⟩
  simp only [doubled, base, Prod.mk_sub_mk]
  refine b.prodMk (((f.sub b).const_smul d⁻¹).congr_deriv ?_)
  simp only [smul_sub]; abel

variable {y w : Hy (ℝ → E)} {v : E}

/-- Scaled differences from a second solution track their initial values,
    if initially near equilibrium in the same sense (z difference infinitesimal
    even after scaling). -/
public theorem Shape.stable_pair [ProperSpace E] (h : Shape 2 F G (Icc a b) zone)
    (hx₀ : x₀ ∈ zone) (hu : Ev (Ramp u (Icc a b)))
    (hr : Ev (Runs F u x z (Icc a b))) (hr' : Ev (Runs F u y w (Icc a b)))
    (hx : Near (𝓝 x₀) (x a)) (hz : Near (𝓝 0) (z a))
    (hd : Near (𝓝 0) d) (pd : Ev (d ≠ 0))
    (hy : Near (𝓝 v) (d⁻¹ • (y a - x a))) (hw : Near (𝓝 0) (d⁻¹ • (w a - z a)))
    (ht : Ev (t ∈ Icc a b)) :
    Near (𝓝 v) (d⁻¹ • (y t - x t)) ∧ Near (𝓝 0) (d⁻¹ • (w t - z t)) := by
  have hs : Ev (Runs (fun r => pairField d (F r)) u (Lyap.doubled d x y) (Lyap.doubled d z w) (Icc a b)) := by
    filter_upwards [hr, hr', pd] with _ i j k using i.pair j k
  obtain ⟨i, j⟩ := (h.doubled ht hd pd).stable (x₀ := (x₀, v)) hx₀ hu hs (hx.prodMk hy) (hz.prodMk hw) ht
  exact ⟨i.snd, j.snd⟩

/-! ### Unmatched endpoints -/

public structure Trail (F : Hy (ℝ → Field E)) (G : Field E) (zone : Set E)
    (u : Hy (ℝ → ℝ)) (x₀ : E) (x z : Hy (ℝ → E)) (a b : Hy ℝ) : Prop where
  le : Ev (a ≤ b)
  shape : Shape 2 F G (Icc a b) zone
  center : x₀ ∈ zone
  ramp : Ev (Ramp u (Icc a b))
  runs : Ev (Runs F u x z (Icc a b))
  init : Near (𝓝 x₀) (x a)
  rest : Near (𝓝 0) (z a)

namespace Trail

variable (h : Trail F G zone u x₀ x z a b)
include h

lemma left : Ev (a ∈ Icc a b) := h.le.mono left_mem_Icc.mpr
lemma right : Ev (b ∈ Icc a b) := h.le.mono right_mem_Icc.mpr

variable [ProperSpace E]

public lemma near (ht : Ev (t ∈ Icc a b)) : Near (𝓝 x₀) (x t) ∧ Near (𝓝 0) (z t) :=
  (h.shape.of_le (show 1 ≤ (2 : ℕ∞ω) by decide)).stable h.center h.ramp h.runs h.init h.rest ht

lemma lip : Ev (∀ p ∈ Icc a b, ∀ q ∈ Icc a b,
    ‖x q - x p‖ ≤ |q - p| ∧ ‖z q - z p‖ ≤ |q - p|) := by
  have hb : Ev (∀ r ∈ Icc a b, ‖(F r (u r, x r, z r)).1‖ ≤ 1 ∧
      ‖(F r (u r, x r, z r)).2 - z r‖ ≤ 1) := by
    refine ev_forall.mpr fun r => ev_imp.mpr fun hr => ?_
    obtain ⟨nx, nz⟩ := h.near hr
    have hu : Ev (u r ∈ Ioc 0 1) := by
      filter_upwards [h.ramp, hr] with _ i j using (i _ j).1
    obtain ⟨v, hv, nv⟩ := shadow hu
    have n := (h.shape.tends h.center (inside hv) hr).near (nv.prodMk (nx.prodMk nz))
    rw [(h.shape.vanishes h.center (inside hv)).1] at n
    filter_upwards [n.fst.norm.ev_lt (Near.const 1) (by simp),
      (n.snd.sub nz).norm.ev_lt (Near.const 1) (by simp)] with _ i j using ⟨i.le, j.le⟩
  filter_upwards [h.runs, hb] with _ hr hb p hp q hq
  rw [← Real.norm_eq_abs, ← one_mul ‖q - p‖]
  constructor
  · exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (hr t ht).1) (fun t ht => (hb t ht).1) (convex_Icc _ _) hp hq
  · exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (hr t ht).2) (fun t ht => (hb t ht).2) (convex_Icc _ _) hp hq

end Trail

/-- Clip two segments to their overlap (or to trivial segments if disjoint).
    The two clipping costs are bounded by the respective endpoint mismatch. -/
lemma clip {a b a' b' : ℝ} (h : a ≤ b) (h' : a' ≤ b') :
    ∃ p q p' q' : ℝ,
      p ∈ Icc a b ∧ q ∈ Icc a b ∧ p' ∈ Icc a' b' ∧ q' ∈ Icc a' b' ∧
      |p - a| ≤ |a' - a| ∧ |p' - a'| ≤ |a' - a| ∧
      |b - q| ≤ |b' - b| ∧ |b' - q'| ≤ |b' - b| ∧
      ((p = p' ∧ q = q' ∧ p ≤ q) ∨ (p = q ∧ p' = q')) := by
  rcases le_total b a' with i|i
  · refine ⟨b, b, a', a', ?_⟩
    simp [h, h', abs_nonneg]
    constructor
    · exact abs_le.mpr ⟨by linarith [abs_nonneg (a' - a)], by linarith [le_abs_self (a' - a)]⟩
    · exact abs_le.mpr ⟨by linarith [abs_nonneg (b' - b)], by linarith [le_abs_self (b' - b)]⟩
  rcases le_total b' a with j|j
  · refine ⟨a, a, b', b', ?_⟩
    simp [h, h', abs_nonneg]
    constructor
    · exact abs_le.mpr ⟨by linarith [abs_nonneg (a' - a)], by linarith [neg_le_abs (a' - a)]⟩
    · exact abs_le.mpr ⟨by linarith [abs_nonneg (b' - b)], by linarith [neg_le_abs (b' - b)]⟩
  have k := max_le (le_min h j) (le_min i h')
  let p := max a a'
  let q := min b b'
  refine ⟨p, q, p, q, ⟨le_max_left .., k.trans (min_le_left ..)⟩,
    ⟨(le_max_left ..).trans k, min_le_left ..⟩,
    ⟨le_max_right .., k.trans (min_le_right ..)⟩, ⟨(le_max_right ..).trans k, min_le_right ..⟩,
    ?_, ?_, ?_, ?_, Or.inl ⟨rfl, rfl, k⟩⟩
  all_goals simp only [p, q, min_def, max_def]; split <;> simp [abs_nonneg, abs_sub_comm]

def Diff (d : Hy ℝ) (v : E) (x z y w : Hy (ℝ → E)) (p q : Hy ℝ) : Prop :=
  Near (𝓝 v) (d⁻¹ • (y q - x p)) ∧ Near (𝓝 0) (d⁻¹ • (w q - z p))

variable {p q p' q' : Hy ℝ}

lemma Diff.congr (hp : Diff d v x z y w p p') (i : Ev (p = q)) (j : Ev (p' = q')) :
    Diff d v x z y w q q' := by
  refine ⟨hp.1.congr ?_, hp.2.congr ?_⟩ <;>
    filter_upwards [i, j] with _ i j <;> rw [i, j]

lemma tinyVec {e : Hy ℝ} {g : Hy E} (ne : Near (𝓝 0) (d⁻¹ * e)) (h : Ev (‖g‖ ≤ |e|)) :
    Near (𝓝 0) (d⁻¹ • g) := by
  have n : Near (𝓝 0) ‖d⁻¹ * e‖ := by simpa using ne.norm
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
    (.of_forall fun _ => norm_nonneg _) ?_ n.tendsto)
  filter_upwards [h] with _ i
  rw [sub_zero, norm_smul, norm_mul]
  exact mul_le_mul_of_nonneg_left i (norm_nonneg _)

namespace Trail

variable [ProperSpace E] {a' b' : Hy ℝ}
  (h : Trail F G zone u x₀ x z a b)
  (h' : Trail F G zone u x₀ y w a' b')

include h

lemma nudged {e : Hy ℝ} (ne : Near (𝓝 0) (d⁻¹ * e))
    (hp : Ev (p ∈ Icc a b)) (hq : Ev (q ∈ Icc a b)) (i : Ev (|q - p| ≤ |e|)) :
    Diff d 0 x z x z p q := by
  refine ⟨tinyVec ne ?_, tinyVec ne ?_⟩ <;>
    filter_upwards [h.lip, hp, hq, i] with _ g hp hq i
  · exact (g _ hp _ hq).1.trans i
  · exact (g _ hp _ hq).2.trans i

include h'

lemma nudge {e : Hy ℝ} (ne : Near (𝓝 0) (d⁻¹ * e))
    (hp : Ev (p ∈ Icc a b)) (hp' : Ev (p' ∈ Icc a' b'))
    (hq : Ev (q ∈ Icc a b)) (hq' : Ev (q' ∈ Icc a' b'))
    (i : Ev (|q - p| ≤ |e|)) (j : Ev (|q' - p'| ≤ |e|))
    (n : Diff d v x z y w p p') : Diff d v x z y w q q' := by
  have nx := h.nudged ne hp hq i
  have ny := h'.nudged ne hp' hq' j
  have f := (n.1.add ny.1).sub nx.1
  have g := (n.2.add ny.2).sub nx.2
  rw [add_zero, sub_zero] at f g
  refine ⟨f.congr ?_, g.congr ?_⟩ <;>
    apply Ev.of_forall <;> intro <;> simp only [smul_sub] <;> abel

/-- Secants with slightly mismatched time intervals. -/
public lemma secant (hd : Near (𝓝 0) d) (pd : Ev (d ≠ 0))
    (na : Near (𝓝 0) (d⁻¹ * (a' - a))) (nb : Near (𝓝 0) (d⁻¹ * (b' - b)))
    (ny : Near (𝓝 v) (d⁻¹ • (y a' - x a))) (nw : Near (𝓝 0) (d⁻¹ • (w a' - z a))) :
    Near (𝓝 v) (d⁻¹ • (y b' - x b)) ∧ Near (𝓝 0) (d⁻¹ • (w b' - z b)) := by
  have c := (h.le.and h'.le).mono fun i => clip i.1 i.2
  simp only [ev_exists, ev_and, ev_or] at c
  obtain ⟨p, q, p', q', hp, hq, hp', hq', i, j, k, l, e⟩ := c
  have n := h.nudge h' na h.left h'.left hp hp' i j ⟨ny, nw⟩
  apply h.nudge h' nb hq hq' h.right h'.right k l
  rcases e with ⟨ep, eq, le⟩|e
  · have sub : Ev (Icc p q ⊆ Icc a b) := by
      filter_upwards [hp, hq] with _ i j using Icc_subset_Icc i.1 j.2
    have sub' : Ev (Icc p q ⊆ Icc a' b') := by
      filter_upwards [hp', hq', ep, eq] with _ i j ep eq
      rw [ep, eq]
      exact Icc_subset_Icc i.1 j.2
    have np : Diff d v x z y w p p := n.congr (.of_forall (by intro; rfl)) (ep.mono fun i => i.symm)
    have nq : Diff d v x z y w q q := by
      obtain ⟨hx, hz⟩ := h.near hp
      refine (h.shape.mono sub).stable_pair (u := u) h.center ?_ ?_ ?_ hx hz hd pd np.1 np.2
        (le.mono right_mem_Icc.mpr)
      · filter_upwards [h.ramp, sub] with _ i j using i.mono j
      · filter_upwards [h.runs, sub] with _ i j using i.mono j
      · filter_upwards [h'.runs, sub'] with _ i j using i.mono j
    exact nq.congr (.of_forall (by intro; rfl)) eq
  · exact n.congr e.1 e.2

end Trail

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Optics.Lyap
