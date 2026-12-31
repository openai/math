module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Spaces.Local
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierLP
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierSobolev
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.Price
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced

/-!
# Space regularity and final cylinder estimates

Mf1–2 spaces. Completes the analytic-space estimates used to set up
the cylinder inversion:

* relates the Besov-type gauge H to true Sobolev norms,
  including an operator interpolation argument for sharp weights;
* proves upper semicontinuity of X, Y balls on high-regularity inputs;
* deduces the critical derivative and Strichartz consequences of the
  wave estimates (`WaveAPI`), even on the closed annulus.

Also instantiates the kernel API of the local estimates, via the
Littlewood–Paley kernel theorem in the torus Fourier library.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Spaces

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix Ultra.Auction Ultra.Grow

open MeasureTheory Set Micro Cyl Gauge Ultra Zoom
open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
local notation "Fld(" E ")" => Hy (V 4 → E)

/-- Smooth-annulus kernel estimates, including low-pass convergence in C⁰. -/
theorem kernels : KernelAPI where
  low_approx hu ε hε := by
    obtain ⟨n, h⟩ := ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually
      (Metric.tendstoUniformly_iff.mp (tendsto_lpLow hu.p hu.d.continuous) ε hε)).exists
    exact ⟨n, fun x => (dist_eq_norm ..).symm.trans_le (h x).le⟩
  growth := by
    intro k s B E _ _ _ u d A h hu g x
    obtain ⟨p, hp, he⟩ := h.profile
    let cost : Hy ℝ := (1+k*‖x‖)^d * A
    have bound (y : Hy (V 4)) : ‖u (x-y)‖ ≲[B] brk (k • y)^d * cost := by
      have hy : Ev (k * ‖y‖ ≤ brk (k • y)) := by
        filter_upwards [h.one] with _ hk
        rw [← norm_smul_of_nonneg (by positivity : 0 ≤ k)]
        exact norm_le_brk _
      unfold cost
      have b : 1+k*‖x-y‖ ≲[B] brk (k • y) * (1+k*‖x‖) := by
        ugrow [h.one, hy, Ev.of_forall (one_le_brk (k • y)), Ev.of_forall (norm_sub_le x y)]
      simp only [← mul_assoc, ← mul_pow]
      ugrow [g (x-y), b.pow d]
    obtain ⟨C, q, _, t⟩ := GRel.uniform (R := B.Bound) (fun _ => True)
      (fun y => ‖u (x-y)‖) (fun y => brk (k • y)^d * cost) (fun y _ => bound y)
    have endgame : Ev (‖mult s u x‖ ≤ profileMass p d * (C * |cost|)) := by
      filter_upwards [he, h.one, hu, t] with _ e hk r b
      rw [e]
      refine IsProfile.norm_lift ⟨hp.cd, hp.compact⟩ r.p r.d.continuous (by positivity) ?_
      intro y
      specialize b y trivial
      rw [abs_norm, abs_mul, abs_of_pos (pow_pos ((one_le_brk _).trans_lt' zero_lt_one) _)] at b
      rwa [mul_left_comm]
    change _ ≲[B] cost
    ugrow [endgame, q]

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Rig.Spaces.kernels

/-! ## Sobolev and interpolation

Compare with `Cyl.loc` Sobolev norms via dyad characterization of H.
The weak direction H to Sobolev costs a summability margin.
Here we keep track of near-center summability, for interpolation.
-/

lemma dyad_tor [FiniteDimensional ℝ E] {w : Wt (Λ 4)} {u : V 4 → E}
    {k A : ℝ} (h : TorBall w u A) (hk : 1 ≤ k) :
    TorBall w (dyad k u) A := by
  have d := dyad_band hk u
  apply TorBall.of_test d.per d.smooth.continuous
  intro L hL
  apply (h.test hL).of_le
  intro j
  rw [← mult_dyad, (dyad_fin hk).ray, norm_mul, dyadSym, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (lpBandSym_nonneg ..)]
  exact mul_le_of_le_one_left (norm_nonneg _) (lpBandSym_le_one ..)

section
variable {w z : Hy (Wt (Λ 4))} {u : Fld(E)} {k A D : Hy ℝ} {B : Budget}

lemma band_tor (hu : Ev (Band 3 k u)) (h : u ≲g[B, torGauge w] A)
    (b : ∀ j : Hy (Λ 4), Ev (j ∈ freqSet 3 k) → z j ≲[B] D * w j) :
    u ≲g[B, torGauge z] D * A := by
  obtain ⟨c, q, p, g⟩ := GRel.uniform (R := B.Bound) _ z.val (fun j => D * w j) b
  obtain ⟨a, h, h₀⟩ := h
  refine ⟨c * |D| * a, ?_, by ugrow [q, h₀]⟩
  filter_upwards [hu, h, p, g] with _ f t p g
  change TorBall _ _ _ at t ⊢
  apply TorBall.of_test t.per t.continuous
  intro L hL
  refine (t.test hL).dom_mul (by positivity) ?_
  intro j
  by_cases e : rayAnalyze L u j = 0
  · simp [e]
  specialize g j (f.band L e)
  rw [abs_of_pos (z.pos _), abs_mul, abs_of_pos (w.pos _), ← mul_assoc] at g
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right g (norm_nonneg _)

lemma tor_ok : EvValid (torGauge (E := E) w) := .of_forall (torGauge_valid _)

variable [FiniteDimensional ℝ E] {s : ℝ}

lemma tor_one_iff (hu : TR 0 u) :
    u ≲g[B, torGauge 1] A ↔ u ≲g[B, L2 tvol] A := by
  constructor
  · rintro ⟨a, h, p⟩
    refine ⟨frameCost E * a, ?_, by ugrow [p]⟩
    filter_upwards [h] with _ t
    change TorBall _ _ _ at t
    exact ⟨mul_nonneg (frameCost_nonneg _) t.nonneg, _, tor_int (t.continuous.norm.pow 2),
      .of_forall (fun _ => le_rfl), t.l2⟩
  · rintro ⟨a, h, p⟩
    refine ⟨a, ?_, p⟩
    filter_upwards [hu, h] with _ f g
    exact torBall_of_integral f.p f.c g.1 g.lintegral_sq

lemma tor_band_sob (hk : Ev (1 ≤ k)) (hu : Ev (Band 3 k u)) :
    u ≲g[B, torGauge (sob s)] A ↔ u ≲g[B, L2 tvol] A / k^s := by
  rw [← tor_one_iff (hu.mono fun h => h.reg.base)]
  constructor
  · intro h
    refine (band_tor (z := 1) (D := 1/k^s) hu h ?_).trans (by ugrow [])
    intro j hj
    change Ev (_ ≤ _ ∧ _ ≤ _) at hj
    change 1 ≲[B] _ * brk (freq j)^s
    aprice [hk, hj.left, hj.right]
  · intro h
    refine (band_tor (z := sob s) (D := k^s) hu h ?_).trans (by ugrow [])
    intro j hj
    change Ev (_ ≤ _ ∧ _ ≤ _) at hj
    change brk (freq j)^s ≲[B] _ * 1
    aprice [hk, hj.left, hj.right]

lemma sob_piece (h : u ≲g[B, torGauge (sob s)] A) (hk : Ev (1 ≤ k)) :
    dyad k u ≲g[B, L2 tvol] A / k^s :=
  (tor_band_sob hk (hk.mono fun g => dyad_band g u)).mp
    (h.map (hk.mono fun g _ t => dyad_tor t g))

lemma tor_sum (hu : TR 0 u) (hk : Ev (1 ≤ k)) {ε : ℝ} (he : 0 < ε)
    (b : Hy (ℝ → ℝ))
    (h : ∀ l : Hy ℝ, Ev (Dyadic l) → dyad l u ≲g[B, torGauge w] b l)
    (pay : ∀ l : Hy ℝ, Ev (1 ≤ l) →
      logFee l ^ 2 * b l ≲[B] A ∨ (l/k+k/l)^ε * b l ≲[B] A) :
    u ≲g[B, torGauge w] A := by
  have pieces (n : Hy ℕ) : low (2^n) u ≲g[B, torGauge w] A := by
    obtain ⟨c, q, _, g⟩ := tor_ok.uniform Dyadic (fun k => dyad k u) b h
    let d : Hy (ℝ → ℝ) := fun l => c * |b l|
    let s : Hy ℝ := ∑ i ∈ Finset.range (n+1), d (2^i)
    have p : Ev (torGauge w (low (2^n) u) s) := by
      filter_upwards [g] with _ t
      rw [← dyad_partial]
      exact (torGauge_valid w).sum fun i _ => t _ ⟨i, rfl⟩
    refine ⟨s, p, ?_⟩
    have s0 := p.mono TorBall.nonneg
    obtain ⟨l, dl, f, f'⟩ := Fee.select (b := d) hk he s0 (by
      filter_upwards [s0] with _ hs
      exact ⟨n+1, n.succ_pos, by rw [← Finset.mul_sum]; exact le_mul_of_one_le_left hs one_le_two⟩)
    rcases pay l (dy_one dl) with x|x
    · unfold d at f
      ugrow [f, x, q]
    · unfold d at f'
      ugrow [f', x, q]
  obtain ⟨c, q, _, g⟩ := tor_ok.uniform (fun _ : ℕ => True)
    (fun n => low (2^n) u) (fun _ => A) (fun n _ => pieces n)
  refine ⟨c*|A|, ?_, by ugrow [q]⟩
  filter_upwards [hu, g] with _ f t
  apply TorBall.of_uniform (l := Filter.atTop) _ (.of_forall fun n => t n trivial)
  exact fun s hs => (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually
    (tendsto_lpLow f.p f.c s hs)

end

lemma loc_eq (w : Wt (Λ 4)) :
    loc (E := E) w = cyl (fun _ => torGauge w) := by
  ext u a
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

lemma loc_valid (w : Wt (Λ 4)) : (loc (E := E) w).Valid := by
  rw [loc_eq]; exact cyl_valid (fun _ => torGauge_valid _)

attribute [local instance] kernels

variable {B : Budget} {u : Fld(E)} {a : Hy Coeff}
  {w v : Hy (ℝ → ℝ)} {s t : ℝ} {k A D : Hy ℝ}

lemma loc_iff {q : Hy (Wt (Λ 4))} :
    u ≲g[B, loc q] A ↔ Ev (u 0 = 0) ∧ ∀ j : Hy ℤ, spot j u ≲g[B, torGauge q] A := by
  simp only [loc_eq]; exact cyl_iff (.of_forall fun _ => torGauge_valid _)

lemma tor_tr {q : Hy (Wt (Λ 4))} (h : u ≲g[B, torGauge q] A) : TR 0 u :=
  let ⟨_, g, _⟩ := h
  TR.mk0 (g.mono TorBall.per) (g.mono TorBall.continuous)

variable [FiniteDimensional ℝ E]

section
variable [Zoom] (hb : subp ≤ B)
include hb

lemma loc_h (h : u ≲g[B, loc (sob s)] A) : u ≲g[B, H s 1] A := by
  obtain ⟨z, f⟩ := loc_iff.mp h
  exact h_iff.mpr ⟨z, fun j => (HCost.ht_iff hb Moderate.one).mpr
    ⟨(tor_tr (f j)).p, (tor_tr (f j)).c, fun k dk => by
      simpa only [Pi.one_apply, mul_one] using sob_piece (f j) (dy_one dk)⟩⟩

lemma h_sob (hw : Moderate w) (h : u ≲g[B, H s w] A)
    (hk : Ev (1 ≤ k)) {ε : ℝ} (he : 0 < ε)
    (pay : ∀ l : Hy ℝ, Ev (1 ≤ l) →
      logFee l ^ 2 * l^(t-s)/w l * A ≲[B] D ∨
      (l/k+k/l)^ε * l^(t-s)/w l * A ≲[B] D) :
    u ≲g[B, loc (sob t)] D := by
  obtain ⟨z, f⟩ := h_iff.mp h
  refine loc_iff.mpr ⟨z, fun j => ?_⟩
  obtain ⟨p, c, g⟩ := (HCost.ht_iff hb hw).mp (f j)
  apply tor_sum (TR.mk0 p c) hk he (fun l => l^(t-s)/w l * A)
  · intro l dl
    have hl := dy_one dl
    exact (tor_band_sob hl (hl.mono fun g => dyad_band g (spot j u))).mpr
      ((g l dl).trans (by aprice [hl]))
  · simpa only [div_eq_mul_inv, mul_assoc] using pay

lemma h_loc (h : u ≲g[B, H s 1] A) (hst : t < s) :
    u ≲g[B, loc (sob t)] A := by
  refine h_sob hb Moderate.one h (.of_forall le_rfl) (sub_pos.mpr hst) (fun l hl => .inr ?_)
  simp only [Pi.one_apply]
  rw [show t-s = -(s-t) by ring]
  generalize (s-t) = d
  aprice [hl]

lemma h_loc_endpoint [Depth] [Early] [Slow] (h : u ≲g[B, H s (tw r 1)] A) :
    u ≲g[B, loc (sob s)] A := by
  refine h_sob hb (Moderate.tw (r_pos.mono le_of_lt) _) h (.of_forall le_rfl) zero_lt_one (fun l hl => .inl ?_)
  have ht : Ev (0 < tau r l) := by
    filter_upwards [r_pos, hl] with _ hp h
    unfold tau; positivity
  unfold tw
  aprice [hl, ht, (logFee_tau hl (show (0:ℝ) < 1/2 by norm_num)).mono hb]

end

variable {n : ℕ}

omit [FiniteDimensional ℝ E] in
lemma jets_sob (hp : Ev (TPer u))
    (h : ∀ x : Hy (V 4), JetAt B n A u x) : u ≲g[B, torGauge (sob n)] A := by
  have f : Ev (∀ x, ContDiffAt ℝ n u x) := ev_forall.mpr fun x => (h x).cd
  obtain ⟨c, p, _, g⟩ := GRel.uniform (R := B.Bound) (fun _ => True)
    (jnorm n u) (fun _ => A) (fun x _ => (h x).bound)
  refine ⟨(((4 : ℕ) : ℝ)+1)^n * (c*|A|), ?_, ?_⟩
  · filter_upwards [hp, f, g] with _ p f g
    exact torBall_of_jnorm p (contDiff_iff_contDiffAt.mpr f)
      (fun x => (le_abs_self _).trans (g x trivial))
  · ugrow [p]

section
variable [Zoom] (hb : subp ≤ B)
include hb

lemma cd_h (h : u ≲g[B, cdGauge n] A) : u ≲g[B, H n 1] A :=
  let ⟨z, f⟩ := cd_iff_spot.mp h
  loc_h hb (loc_iff.mpr ⟨z, fun j => jets_sob (.of_forall (tPer_spot j u)) (f j)⟩)

lemma h_cd (h : u ≲g[B, H s 1] A) (hs : n + 2 < s) : u ≲g[B, cdGauge n] A := by
  obtain ⟨t, g, e⟩ := exists_between hs
  obtain ⟨z, f⟩ := loc_iff.mp (h_loc hb h e)
  refine cd_iff_spot.mpr ⟨z, fun j x => ?_⟩
  obtain ⟨c, q, p⟩ := f j
  have t₀ : n + ((4 : ℕ) : ℝ)/2 < t := by norm_num; exact g
  exact ⟨q.mono fun h => (TorBall.contDiff h t₀).contDiffAt, by
    ugrow [p, Ev.of_forall (jnorm_nonneg n (spot j u) x), q.mono fun h => TorBall.jnorm_le h t₀ x]⟩

end

/-! Real interpolation. For scale k, decompose into low and high there;
bound in the two Sobolev spaces beyond the weight slope. -/

def TwoSides (B : Budget) (s : ℝ) (k : Hy ℝ) (u : Fld(E)) (A : Hy ℝ) : Prop :=
  ∃ (v z : Fld(E)) (d e : ℝ), Ev (v + z = u) ∧
    v ≲g[B, loc (sob (s+d))] k^d*A ∧ z ≲g[B, loc (sob (s+e))] k^e*A

lemma TwoSides.read (h : TwoSides B s k u A) (hk : Ev (1 ≤ k)) (j : Hy ℤ) :
    Ev (u 0 = 0) ∧ TR 0 (spot j u) ∧ dyad k (spot j u) ≲g[B, L2 tvol] A / k^s := by
  obtain ⟨v, z, d, e, g, hv, hz⟩ := h
  obtain ⟨zv, f⟩ := loc_iff.mp hv
  obtain ⟨zz, t⟩ := loc_iff.mp hz
  have eq : Ev (spot j v + spot j z = spot j u) :=
    g.mono fun h => (map_add ..).symm.trans (congrArg (spot j) h)
  refine ⟨?_, ((tor_tr (f j)).add (tor_tr (t j))).congr eq, ?_⟩
  · filter_upwards [g, zv, zz] with _ e v0 z0
    rw [← e, Pi.add_apply, v0, z0, zero_add]
  · apply GBound.congr _ (eq.mono fun h => (map_add ..).symm.trans (congrArg (dyad k) h))
    apply L_ev.add
    · exact (sob_piece (f j) hk).trans (by aprice [hk])
    · exact (sob_piece (t j) hk).trans (by aprice [hk])

omit [FiniteDimensional ℝ E] in
lemma TwoSides.transfer {P : Hy ℝ} (hu : TwoSides B s k u A)
    (L : Hy ((V 4 → E) →ₗ[ℝ] (V 4 → F)))
    (h : ∀ d : ℝ, ⇑L ≲g[B, (loc (sob (s+d))).op (loc (sob (t+d)))] D)
    (hp : D*A ≲[B] P) :
    TwoSides B t k (L u) P :=
  let ⟨v, z, d, e, g, vh, zh⟩ := hu
  ⟨L v, L z, d, e, g.mono (fun x => (map_add ..).symm.trans (congrArg L x)),
    ((h d).apply vh).trans (by ugrow [hp]),
    ((h e).apply zh).trans (by ugrow [hp])⟩

section
variable [Zoom] [Depth] [Early] [DilationAPI] (hb : subp ≤ B)
include hb

lemma h_interpolation (hw : Moderate w) :
    u ≲g[B, H s w] A ↔
    ∀ k : Hy ℝ, Ev (1 ≤ k) → TwoSides B s k u (A / w k) := by
  constructor
  · intro h k hk
    obtain ⟨r, hr, g⟩ := hw.order
    let gap : Hy (ℝ → ℝ) := fun l => l/k + k/l
    have gm : Moderate gap := by
      unfold gap
      refine ⟨fun hl => by ugrow [hk, hl], 1, zero_le_one, ?_⟩
      intro x y hx hy
      ugrow [hk, hx, hy]
    have pass (d : ℝ) {z : Fld(E)}
        (hz : z ≲g[B, H s (ramp d gap)] k^d/w k * A) :
        z ≲g[B, loc (sob (s+d))] k^d*(A/w k) := by
      refine h_sob hb (gm.ramp _) hz hk zero_lt_one (fun l hl => .inr ?_)
      rw [add_sub_cancel_left]
      unfold ramp gap
      aprice [hk, hl]
    refine ⟨cylLow k u, u - cylLow k u, r+1, -(r+1), .of_forall (add_sub_cancel ..),
      pass _ (((localKit hb).h_smooth hw (gm.ramp _)).low h hk ?_),
      pass _ (((localKit hb).h_smooth hw (gm.ramp _)).high h hk ?_)⟩
    · intro l hl lo
      unfold ramp gap
      have z := (g hk hl).mono hb
      simp only [add_comm] at z ⊢
      aprice [hk, hl, lo, hw.pos hk, z]
    · intro l hi
      have hl : Ev (1 ≤ l) := by ugrow [hk, hi]
      unfold ramp gap
      aprice [hk, hl, hi, hw.pos hk, (g hk hl).mono hb]
  · intro f
    have h := (f 1 (.of_forall le_rfl)).read (.of_forall le_rfl)
    exact h_iff.mpr ⟨(h 0).1, fun j => (HCost.ht_iff hb hw).mpr
      ⟨(h j).2.1.p, (h j).2.1.c, fun k dk =>
        have hk := dy_one dk
        ((f k hk).read hk j).2.2.trans (by ugrow [])⟩⟩

lemma interpolate [FiniteDimensional ℝ F] (hw : Moderate w)
    (L : Hy ((V 4 → E) →ₗ[ℝ] (V 4 → F)))
    (h : ∀ d : ℝ, ⇑L ≲g[B, (loc (sob (s+d))).op (loc (sob (t+d)))] D) :
    ⇑L ≲g[B, (H s w).op (H t w)] D := by
  apply (h_ok.op_iff h_ok).mpr
  intro u A hu
  exact (h_interpolation hb hw).mpr fun k hk =>
    ((h_interpolation hb hw).mp hu k hk).transfer L h (by ugrow [])

end

/-! ## Upper semicontinuity

Fix a high-Cd bounded base field and any allowance. Choosing the
input variation sufficiently small, we show the tests still pass.

A new-metric atom, at frequency k, is an old-metric atom at cost
`1 + O(k δ)`, δ the metric variation. If p is the resulting
new test quantity, and R the old bound, we use

    p ≤ (1+e) R  →  p ≤ R + e p

for e nonnegative. Since p decays in k (Cd regularity), this
keeps the variation harmless without needing a frequency cut.
-/

variable [Zoom] {u' : Fld(E)} {a' : Hy Coeff} {m R U δ ε : Hy ℝ}

/-- Torus jets. -/
structure TJ (n : ℕ) (u : Fld(E)) (A : Hy ℝ) : Prop where
  p : Ev (TPer u)
  jet (x : Hy (V 4)) : JetAt subp n A u x

namespace TJ

omit [FiniteDimensional ℝ E]

lemma cd (h : TJ n u A) : Ev (ContDiff ℝ n u) := by
  simp only [contDiff_iff_contDiffAt]; exact ev_forall.mpr fun x => (h.jet x).cd

lemma lower (h : TJ n u A) {m : ℕ} (hm : m ≤ n) : TJ m u A :=
  ⟨h.p, fun x => (h.jet x).of_le (.of_forall hm)⟩

lemma mono (h : TJ n u A) (b : A ≲[subp] D) : TJ n u D :=
  ⟨h.p, fun x => (h.jet x).mono b⟩

lemma add (h : TJ n u A) (g : TJ n u' A) : TJ n (u+u') A :=
  ⟨(h.p.and g.p).mono fun e => e.1.add e.2, fun x => (h.jet x).add (g.jet x)⟩

lemma congr (h : TJ n u A) (e : Ev (u = u')) : TJ n u' A :=
  ⟨(h.p.and e).mono fun ⟨p, e⟩ => e ▸ p, fun x => (h.jet x).congr
    (e.mono fun g => .of_forall (congrFun g.symm))⟩

lemma coef_jet (h : TJ (n+1) a D) (t : WTerm) (x : Hy (V 4)) :
    JetAt subp n D (t.coef a) x :=
  ((JetAt.pds t.subdirs ((h.jet x).of_le (.of_forall (Nat.add_le_add_left t.len' n)))).clm_comp
    (L:= -entry t.1 t.2.1) (.const _)).mono (by ugrow [])

lemma wave (ha : TJ (n+1) a D) (hu : TJ (n+2) u A) : TJ n (wave a u) (D*A) := by
  refine ⟨(ha.p.and hu.p).mono (fun e => wave_per e.1 e.2), fun x => ?_⟩
  exact (JetAt.sum (s := Finset.univ) fun t _ => (ha.coef_jet t x).smul
    (JetAt.pds t.dirs ((hu.jet x).of_le (.of_forall (Nat.add_le_add_left t.len n)))) (.const _)).congr
      (.of_forall (.of_forall fun y => by rw [wave_terms, Finset.sum_apply]; rfl))

end TJ

/-- An extra power of frequency in the test precludes upper
semicontinuity losses from the symbol variation. -/
lemma TJ.test_decay (hu : TJ (n+1) u U) (hb : subp ≤ B)
    (hw : ∀ k : Hy ℝ, Ev (1 ≤ k) → w k ≲[B] A * k^n)
    {z : Fld(ℝ)} (hz : Ev (Atom a 4 k m z)) :
    k * |w k| * ‖test z u‖ ≲[B] A * U := by
  have f := jets_sob hu.p hu.jet
  have g : u ≲g[B, Ht (n+1 : ℕ) 1] U :=
    (HCost.ht_iff hb Moderate.one).mpr ⟨hu.p, (tor_tr f).c, fun l dl => by
      simpa only [Pi.one_apply, mul_one] using (sob_piece f (dy_one dl)).mono hb⟩
  have hz' : Ev (Atom 0 4 k m z) := hz.mono fun t =>
    ⟨t.m1, t.mle, t.band, t.size, by rw [zero_wave]; exact L_valid.mono L_valid.zero (Real.sqrt_nonneg _)⟩
  have p := (yt_iff.mp g).2.2 hz'
  simp only [Pi.one_apply, mul_one, Nat.cast_add, Nat.cast_one] at p
  aprice [p, hw k (hz.mono Atom.k1), hz.mono Atom.k1]

lemma wave_fee (ha : TJ 1 a U)
    {z : Fld(ℝ)} (hz : Ev (Atom a' 4 k m z)) :
    wave a z ≲g[subp, L2 tvol] (k * U) * √(k*m) := by
  have f := AtomBd.ofAtom hz
  have o := (f.onb (by norm_num)).osc f.size
  simp only [wave_terms]
  apply L_ev.sum; intro t _
  apply ((o.dirs t).lscale (s := U) ?_).trans
  · ugrow [f.m1, f.k1]
  · intro x; simp only [Pi.smul_apply', norm_smul]
    exact (ha.coef_jet (n := 0) t x).val.mul (.refl _)

omit [FiniteDimensional ℝ E] [Zoom] in
lemma test_shift {a a' : Coeff} {z : V 4 → ℝ} {u : V 4 → E}
    {k m R P : ℝ} {w : ℝ → ℝ}
    (ha : ContDiff ℝ 1 a) (ha' : ContDiff ℝ 1 a')
    (h : YBall a w u R) (hz : Atom a' 4 k m z)
    (b : L2 tvol (wave (a'-a) z) P) :
    |w k| * ‖test z u‖ ≤ R + P/√(k*m) * (|w k| * ‖test z u‖) := by
  let f := P/√(k*m)
  have hk := hz.k1
  have hm := hz.m1
  have q : 0 < √(k*m) := by positivity
  have f₀ : 0 ≤ f := div_nonneg b.1 q.le
  have s : 0 < 1 + f := by positivity
  have bz : Atom a 4 k m ((1+f)⁻¹ • z) := by
    refine ⟨hm, hz.mle, hz.band.smul _, L_valid.mono (L_valid.smul _ hz.size) ?_, ?_⟩
    · rw [abs_of_pos (inv_pos.mpr s)]
      exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ (le_add_of_nonneg_right f₀))
    · rw [wave_smul, ← sub_sub_self (wave a' z) (wave a z), ← sub_wave ha' ha]
      apply L_valid.mono (L_valid.smul _ (L_valid.sub hz.waveSize b))
      rw [abs_of_pos (inv_pos.mpr s), inv_mul_le_iff₀ s, add_mul, one_mul]
      exact add_le_add le_rfl (div_mul_cancel₀ _ q.ne').ge
  have p := h.bound bz
  rw [smul_test, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr s),
    mul_left_comm, inv_mul_le_iff₀ s, add_mul, one_mul] at p
  rcases le_total (|w k| * ‖test z u‖) R with e|e
  · exact e.trans (le_add_of_nonneg_right (mul_nonneg f₀ (by positivity)))
  · exact p.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left e f₀))

lemma yt_perturb (hb : subp ≤ B) (hw : ∀ k : Hy ℝ, Ev (1 ≤ k) → w k ≲[B] A * k^n)
    (hε : Ev (0 < ε)) (small : δ*A*U ≺₀[B] ε)
    (ha : TJ 1 a 1) (da : TJ 1 (a'-a) δ)
    (hu : TJ (n+1) u U) (du : TJ (n+1) (u'-u) (δ*U))
    (h : Ev (Yt a w u R)) :
    Ev (Yt a' w u' (R+ε)) := by
  have ad : Ev (ContDiff ℝ 1 a') := by
    filter_upwards [ha.cd, da.cd] with _ h g
    simpa using g.add h
  have t : Ev (Yt a' w u (R+ε/2)) := by
    have p : Ev (∀ k m z, Atom a' 4 k m z →
        |w k| * ‖test z u‖ ≤ R + ε/2) := by
      simp only [ev_forall, ev_imp]
      intro k m z hz
      obtain ⟨P, b, cost⟩ := (wave_fee da hz).mono hb
      have gap : Ev (P/√(k*m) * (|w k| * ‖test z u‖) ≤ ε / 2) := by
        ugrow [hu.test_decay hb hw hz, hz.mono Atom.k1, hε, cost, small]
      filter_upwards [ha.cd, ad, h, hz, b, gap] with _ f g y z b gap
      exact (test_shift f g y z b).trans (add_le_add le_rfl gap)
    filter_upwards [h, hε, p] with _ y e p
    exact ⟨add_nonneg y.nonneg (by positivity), y.per, y.continuous, p _ _ _⟩
  have d : u'-u ≲g[B, Yt a' w] δ*A*U :=
    yt_iff.mpr ⟨du.p, du.cd.mono ContDiff.continuous, fun {k m z} hz => by
      ugrow [du.test_decay hb hw hz, hz.mono Atom.k1]⟩
  obtain ⟨P, b, cost⟩ := d
  have gap : Ev (P ≤ ε/2) := by ugrow [hε, cost, small]
  filter_upwards [t, b, gap] with _ y b g
  have p := yt_valid.add y b
  rw [add_sub_cancel] at p
  exact yt_valid.mono p (by linarith only [g])

/-- Limited, with indicated shadow, at the macro level. -/
structure Casts {α : Type} [PseudoMetricSpace α] (x a : Hy α) : Prop where
  std : Std 2 a
  small : dist x a ≺[Budget.level 2] 1

open scoped Topology

namespace Casts
open SmoothBranching.Extensions
section
omit [Zoom]
variable {α : Type} [PseudoMetricSpace α] {x y c : Hy α}

lemma near (h : Casts x c) : NearAt 2 (𝓝 c) x := (nearAt_nhds_iff h.std).mpr h.small

lemma exists_of {K : Hy (Set α)} (hs : Std 2 K) (h : Ev (IsCompact K)) (hx : Ev (x ∈ K)) :
    ∃ c : Hy α, Casts x c ∧ Ev (c ∈ K) :=
  let ⟨_, s, e, n⟩ := nearAt_of_isCompact hs h hx
  ⟨_, ⟨s, (nearAt_nhds_iff s).mp n⟩, e⟩

lemma close (h : Casts x c) (g : dist y x ≺[Budget.level 2] 1) : Casts y c :=
  ⟨h.std, by ugrow [Ev.of_forall (dist_nonneg (x := y) (y := c)), g, h.small, Ev.of_forall (dist_triangle y x c)]⟩

end

omit [FiniteDimensional ℝ E]

omit [Zoom] [NormedSpace ℝ E] in
lemma close_norm {x y c : Hy E} (h : Casts x c)
    (g : ‖y - x‖ ≺[Budget.level 2] 1) : Casts y c :=
  h.close (by simp only [dist_eq_norm]; exact g)

variable {x y z c : Hy E}

omit [Zoom] in
lemma segment (hx : Casts x c) (hy : Casts y c) (g : Ev (z ∈ segment ℝ x y)) :
    Casts z c := by
  have f : Ev (dist z c ≤ max (dist x c) (dist y c)) := by
    filter_upwards [g] with _ e
    exact (convex_closedBall c _).segment_subset (Metric.mem_closedBall.mpr (le_max_left _ _))
      (Metric.mem_closedBall.mpr (le_max_right _ _)) e
  have g : Ev (dist z c ≤ dist x c + dist y c) :=
    f.mono fun t => t.trans (max_le (le_add_of_nonneg_right dist_nonneg)
      (le_add_of_nonneg_left dist_nonneg))
  exact ⟨hx.std, by ugrow [Ev.of_forall (dist_nonneg (x := z) (y := c)), g, hx.small, hy.small]⟩

lemma jet [Early] {f : E → F} (hx : Casts x c)
    (hf : Ev (ContDiffAt ℝ ∞ f c)) : AllJetAt subp 1 f x := by
  intro n
  have b := (hx.std.map fun y => jnorm n f y + 1).level_bound.mono mac_subp
  refine JetAt.of_bound b (hx.near.ev (hx.std.map fun c x =>
    ContDiffAt ℝ n f x ∧ jnorm n f x ≤ jnorm n f c + 1) ?_)
  filter_upwards [hf] with _ h
  have hn := h.of_le (show (n : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
  exact (hn.eventually (by simp)).and ((hn.continuousAt_jnorm.eventually
    (gt_mem_nhds (lt_add_one _))).mono fun _ h => h.le)

end Casts

variable [Early]

omit [FiniteDimensional ℝ E] in
lemma jet_pass [CompleteSpace F] {p q : Fld(E)} {x : Hy (V 4)}
    (hp : JetAt subp n 1 p x)
    (hd : JetAt subp n δ (q-p) x) (tiny : δ ≺[subp] 1)
    {c : Hy E} (hx : Casts (p x) c)
    {f : E → F} (hf : Ev (ContDiffAt ℝ ∞ f c)) :
    JetAt subp n δ (f ∘ q - f ∘ p) x := by
  have hq : JetAt subp n 1 q x := by
    simpa only [Pi.sub_apply, sub_add_cancel] using (hd.mono (show δ ≲[subp] 1 by ugrow [tiny])).add hp
  have near : Casts (q x) c := hx.close_norm (by
    have p : ‖q x - p x‖ ≲[subp] δ := hd.val
    change _ ≺[mac] 1
    ugrow [p, tiny, mac_subp])
  exact (hd.comp_sub hq hp (fun z hz => (near.segment hx hz).jet hf _) (.const _)).mono
    (by ugrow [])

variable {g g' : Hy Coeff}

omit [Early] in
lemma GoodMetric.casts (hg : GoodMetric g) {θ : V 4 → ℝ} (b : Mask θ)
    (j : Hy ℤ) (x : Hy (V 4)) :
    ∃ a : Hy (ℝ × Mat 4 4), Casts (wrapFun torMask x, look j θ g x) a := by
  obtain ⟨L, s, r⟩ := hg.range
  let Q := Metric.closedBall (0 : V 4) (1/2)
  have s' := s.map fun L => Icc (0:ℝ) 1 ×ˢ
    ((fun p => θ p.1 • p.2) '' (Q ×ˢ insert 0 L))
  refine (Casts.exists_of s' ?_ ?_).imp fun _ => And.left
  · exact r.mono fun t => isCompact_Icc.prod (((isCompact_closedBall ..).prod (t.1.insert _)).image
      ((b.smooth.continuous.comp continuous_fst).smul continuous_snd))
  filter_upwards [r, hg.mac.isCd 0] with _ t gc
  refine ⟨torMask_range _, ⟨wrap x, g (dy j (wrap x))⟩,
    ⟨mem_closedBall_zero_iff.mpr (norm_wrap _), ?_⟩, (look_apply ..).symm⟩
  by_cases hz : dy j (wrap x) = 0
  · exact Or.inl ((congrArg g hz).trans gc.at_zero)
  · exact Or.inr (t.2.2 _ hz)

lemma GoodMetric.inv_shift (hg : GoodMetric g)
    (h : g' - g ≲g[subp, cdGauge n] δ) (tiny : δ ≺[subp] 1) (j : Hy ℤ) :
    TJ n (torInv g' j - torInv g j) δ := by
  refine ⟨.of_forall (((torMet_per g' j).map Inv.inv).sub ((torMet_per g j).map Inv.inv)), fun x => ?_⟩
  have t := hg.torMet_good j
  obtain ⟨K, s, k⟩ := t.range
  obtain ⟨c, hx, r⟩ := Casts.exists_of s (k.mono And.left) (k.mono fun h => h.2.2 x)
  refine jet_pass (q := torMet g' j) (f := Inv.inv) (t.jet x n) ?_ tiny hx
    ((k.and r).mono fun ⟨h, g⟩ => contDiffAt_matrix_inv (h.2.1 _ g).det_ne)
  obtain ⟨θ, b, e⟩ := torMet_via
  let p : Hy (Coeff → V 4 → ℝ × Mat 4 4) :=
    fun g y => (wrapFun torMask y, look j θ g y)
  have m := MacField.wrapped mask_torMask.short torMask_smooth
  have hp : JetAt subp n 1 (p g) x :=
    (m.jet x n).prodMk (look_jet (hg.bound n) b j x)
  have hd : JetAt subp n δ (p g' - p g) x := by
    refine ((show JetAt subp n δ (fun _ => (0:ℝ)) x from .zero).prodMk
      (look_jet h b j x)).congr (.of_forall (.of_forall fun y => ?_))
    simp [p]
  obtain ⟨_, hz⟩ := hg.casts b j x
  exact (jet_pass hp hd tiny hz (.of_forall blend_smooth.contDiffAt)).congr
    (.of_forall (.of_forall fun y => by rw [Pi.sub_apply, e, e]; rfl))

omit [FiniteDimensional ℝ E] [Early] in
lemma tj_spot (h : u ≲g[subp, cdGauge n] U) (j : Hy ℤ) :
    TJ n (spot j u) U :=
  ⟨.of_forall (tPer_spot j u), (cd_iff_spot.mp h).2 j⟩

omit [FiniteDimensional ℝ E] [Early] in
lemma tj_change (ha : TJ (n+1) a 1) (da : TJ (n+1) (a'-a) δ)
    (hu : TJ (n+2) u U) (du : TJ (n+2) (u'-u) (δ*U))
    (tiny : δ ≺[subp] 1) :
    TJ n (wave a' u' - wave a u) (δ*U) := by
  have hu' := ((du.mono (show δ*U ≲[subp] U by ugrow [tiny])).add hu).congr
    (.of_forall (sub_add_cancel ..))
  have ha' : Ev (ContDiff ℝ 1 a') := by
    filter_upwards [(ha.lower (show 1 ≤ n+1 by omega)).cd,
      (da.lower (show 1 ≤ n+1 by omega)).cd] with _ h g
    simpa using g.add h
  refine ((da.wave hu').add ((ha.wave du).mono (by ugrow []))).congr ?_
  filter_upwards [ha', (ha.lower (show 1 ≤ n+1 by omega)).cd,
    (hu.lower (show 2 ≤ n+2 by omega)).cd, (hu'.lower (show 2 ≤ n+2 by omega)).cd] with _ s t x y
  norm_num at t x y
  rw [sub_wave s t, wave_sub y x, sub_add_sub_cancel]

omit [Early] in
lemma tg_shift (M : Mode)
    (hb : subp ≤ B) (hw : ∀ k : Hy ℝ, Ev (1 ≤ k) → w k ≲[B] A * k^n)
    (tiny : δ ≺[subp] 1) (hε : Ev (0 < ε)) (small : δ*A*U ≺₀[B] ε)
    (ha : TJ (n+10) a 1) (da : TJ (n+10) (a'-a) δ)
    (hu : TJ (n+10) u U) (du : TJ (n+10) (u'-u) (δ*U))
    (h : Ev (TG M a w u R)) :
    Ev (TG M a' w u' (R+ε)) := by
  have a₁ := ha.lower (show 1 ≤ n+10 by omega)
  have d₁ := da.lower (show 1 ≤ n+10 by omega)
  cases M with
  | src => exact yt_perturb hb hw hε small a₁ d₁ (hu.lower (by omega)) (du.lower (by omega)) h
  | sol =>
    exact ev_and.mpr ⟨by
      unfold Ht
      refine yt_perturb (n := n+1) hb ?_ hε small ⟨Macro.zero.per, (Macro.zero.jet · 1)⟩
        ?_ (hu.lower (by omega)) (du.lower (by omega)) h.left
      · intro k hk
        aprice [hk, hw k hk]
      · simp only [sub_zero]
        exact ⟨Macro.zero.per, fun _ => JetAt.zero⟩,
    ev_and.mpr ⟨by
      filter_upwards [(hu.lower (show 2 ≤ n+10 by omega)).cd,
        (du.lower (show 2 ≤ n+10 by omega)).cd] with _ f g
      simpa using g.add f,
    yt_perturb hb hw hε small a₁ d₁
      (((ha.lower (by omega)).wave (hu.lower (by omega))).mono (by ugrow []))
      (tj_change (ha.lower (by omega)) (da.lower (by omega))
        (hu.lower (by omega)) (du.lower (by omega)) tiny) h.right.right⟩⟩

lemma spaces_upper (M : Mode)
    (hb : subp ≤ B) (hg : GoodMetric g)
    (hw : ∀ k : Hy ℝ, Ev (1 ≤ k) → w k ≲[B] A * k^n) :
    Ev (Upper (E := E) (fun g => cyl fun j => TG M (torInv g j) w) g (n+10)) := by
  simp only [Upper, ev_forall, ev_imp]
  intro u uc R h ε hε
  obtain ⟨a, f⟩ := ev_exists.mp uc
  let U : Hy ℝ := 1 + |a|
  have hu : u ≲g[subp, cdGauge (n+10)] U := ⟨a, f, by unfold U; ugrow []⟩
  obtain ⟨b, p, q⟩ := B.exists_eps
  let δ : Hy ℝ := b*ε/((1+ε)*(1+|A*U|))
  have tiny : δ ≺[subp] 1 := by unfold δ; ugrow [p, hε, hb]
  have small : δ*A*U ≺₀[B] ε := by unfold δ; ugrow [p, hε]
  refine ev_exists.mpr ⟨δ, ev_and.mpr ⟨by unfold δ; ugrow [q, hε], ?_⟩⟩
  simp only [ev_forall, ev_imp]
  intro g' u' dg du
  refine ev_and.mpr ⟨?_, ev_forall.mpr fun j => ?_⟩
  · filter_upwards [du, h.left] with _ d z
    simpa only [Pi.sub_apply, z, sub_zero] using d.isCd.at_zero
  · exact tg_shift M hb hw tiny hε small ⟨(hg.macroInv j).per, ((hg.macroInv j).jet · _)⟩
      (hg.inv_shift (.of_ball dg) tiny j)
      (tj_spot hu j)
      ((tj_spot (u := u'-u) ⟨δ, du, by unfold U; ugrow []⟩ j).congr (.of_forall (map_sub ..)))
      (h.right.mono fun e => e j)

lemma regularKit [DilationAPI] [Depth] (hb : subp ≤ B) : RegularKit B E where
  loc_h := loc_h hb
  h_loc := h_loc hb
  cd_h := cd_h hb
  h_cd := h_cd hb
  interpolate hw _ _ _ _ := interpolate hb hw
  x_upper hg _ _ _ ha := spaces_upper .sol hb hg ha
  y_upper hg _ _ _ ha := spaces_upper .src hb hg ha

/-! ## Jets of pulse-scale fields

Take derivatives through the dyadic resolutions (also for the Sobolev
case where full X membership isn't needed). Use Strichartz and slice
estimates *after* selecting from the differentiated resolution.
-/

/-- Packet budget, no global smoothness beyond continuity. -/
structure Train (a : Hy Coeff) (u : Fld(E)) (v : Hy (ℝ → ℝ)) : Prop where
  base : TR 0 u
  piece {k : Hy ℝ} : Ev (1 ≤ k) → XCost a 1 (dyad k u) (v k)

namespace Train
section
omit [Early]

lemma of_x (ha : Macro a) (hw : Moderate w) (h : XCost a w u A) :
    Train a u (fun k => A / w k) :=
  ⟨h.tr.base, fun hk => (h.piece ha hw hk).one ha⟩

lemma of_h (ha : Macro a) (hw : Moderate w) (h : HCost s w u A) :
    Train a u (fun k => k * (A / (k^s * w k))) :=
  ⟨h.tr, fun hk => (XB.crude ha (dyad_onb hk u) (h.piece hw hk)).one ha⟩

lemma pay (h : Train a u v) (p : ∀ k : Hy ℝ, Ev (1 ≤ k) → v k ≲[subp] w k) :
    Train a u w :=
  ⟨h.base, fun hk => (h.piece hk).trans (p _ hk)⟩

lemma diff (ha : Macro a) (h : Train a u v) (r : TR 1 u) (i : Fin 4) :
    Train a (pd i u) (fun k => k * v k) := by
  refine ⟨r.pd i (by decide), fun {k} hk => ?_⟩
  have b := dyad_onb hk u
  have p := (h.piece hk).pd ha Moderate.one (hk.mono fun e => (dyad_band e u).reg.mono (by decide)) i
  have q := (p.xb Moderate.one.drop (b.pd i)).one ha
  simp only [dropW, Pi.one_apply] at q
  exact (q.trans (by ugrow [])).congr
    ((hk.and r).mono fun g => ((dyad_fin g.1).mult_pd g.2 i).symm)

lemma diffs (ha : Macro a) (h : Train a u v) (l : List (Fin 4))
    (reg : TR l.length u) :
    Train a (pds l u) (fun k => k^l.length * v k) := by
  induction l with
  | nil => simpa
  | cons i l ih =>
    have r : TR 1 (pds l u) := reg.mono fun g => g.pds l (by simp [add_comm])
    simpa only [pds_cons, List.length_cons, pow_succ', mul_assoc] using
      (ih (reg.mono fun g => g.mono (by simp))).diff ha r i

lemma extract (ha : Macro a) (h : Train a u v)
    {N : Hy ((V 4 → E) → ℝ)} (hn : Ev (Admits N)) :
    ∃ (k m : Hy ℝ) (z : Fld(E)), Ev (Atom a 6 k m z) ∧
      N u ≲[subp] v k * logFee k^3 * N z := by
  obtain ⟨k, dk, p, _⟩ := h.base.select_near hn (.of_forall le_rfl) zero_lt_one
  have hk := dy_one dk
  obtain ⟨m, z, d, e⟩ := (h.piece hk).select ha hk (by norm_num : (1:ℝ) ≤ 3)
    (hk.mono fun g => dyad_band g u) (hn.mono Admits.weak)
  exact ⟨k, m, z, by norm_num at d; exact d, by ugrow [p, e]⟩

end

variable [Depth] [Slow] [WaveAPI]

abbrev profile (n : ℕ) (A : Hy ℝ) : Hy (ℝ → ℝ) :=
  fun k => A / (√k * tw r (n+1) k)

lemma sup (hg : GoodTor g) (h : Train g⁻¹ u (profile 0 A)) (x : Hy (V 4)) :
    ‖u x‖ ≲[subp] A / √r := by
  obtain ⟨k, m, z, hz, p⟩ := h.extract hg.inv (.of_forall (Admits.eval x))
  have s := (WaveAPI.est hg (by norm_num) (.ofAtom hz)).sup x
  have hk := hz.mono Atom.k1
  have f := logFee_tau hk (show (0:ℝ) < 1/8 by norm_num)
  unfold profile tw tau at p
  unfold tau at f
  norm_num at p
  ugrow [hk, p, s, f, r_pos]

lemma str (hg : GoodTor g) (h : Train g⁻¹ u (profile 0 A)) :
    sliceMax u ≲g[subp, L2 qvol] A := by
  obtain ⟨k, m, z, hz, p⟩ := h.extract hg.inv (.of_forall admits_str)
  have s := L_ev.norm (WaveAPI.est hg (by norm_num) (.ofAtom hz)).str
  have hk := hz.mono Atom.k1
  have f := logFee_tau hk (show (0:ℝ) < 1/8 by norm_num)
  unfold profile tw tau at p
  unfold tau at f
  norm_num at p
  exact L_ev.iff.mpr ⟨h.base.c.mono sliceMax_mem, by ugrow [hk, p, s, f, r_pos]⟩

omit [WaveAPI] [Slow] in
lemma paid_diffs (ha : Macro a) (h : Train a u (profile n A)) (reg : TR n u)
    (l : List (Fin 4)) (hl : l.length ≤ n) :
    Train a (pds l u) (profile 0 (A/r^l.length)) := by
  apply (h.diffs ha l (reg.mono fun g => g.mono (by exact_mod_cast hl))).pay
  intro k hk
  unfold profile tw tau
  aprice [hl, hk, r_pos]

omit [Zoom] [Early] [Depth] [WaveAPI] [Slow] [FiniteDimensional ℝ E] in
lemma slice_admits (q : ℝ) :
    Admits (fun u : V 4 → E => (L2 tvol).norm (fun x => u (tx q x))) where
  nonneg _ := L_valid.norm_nonneg _
  add hf hg := L_valid.norm_add_le (slice_mem hf.2 q) (slice_mem hg.2 q)
  smul c hf := L_valid.norm_smul c (slice_mem hf.2 q)
  bound := ⟨_, Real.sqrt_nonneg _, fun _ _ _ _ h => L_valid.norm_le
    (.lbound ((norm_nonneg _).trans (h 0)) (.of_forall fun _ => h _))⟩

lemma critical_piece (hg : GoodTor g) (h : Train g⁻¹ u (profile 1 A))
    (reg : TR 1 u) (i : Fin 4) :
    (fun x => ‖pd i u x‖^2) ≲g[subp, L2 tvol] A^2/r := by
  have b := h.diff hg.inv reg i
  have slice (q : Hy ℝ) : (fun x => pd i u (tx q x)) ≲g[subp, L2 tvol] A := by
    obtain ⟨k, m, z, hz, p⟩ := b.extract hg.inv (.of_forall (slice_admits q))
    have s := L_ev.norm ((WaveAPI.est hg (by norm_num) (.ofAtom hz)).slice q)
    have hk := hz.mono Atom.k1
    have f := logFee_tau hk (show (0:ℝ) < 1/8 by norm_num)
    unfold profile tw tau at p
    unfold tau at f
    norm_num at p
    exact L_ev.iff.mpr ⟨b.base.c.mono (slice_mem · q), by ugrow [hk, p, s, f, r_pos]⟩
  have loud : sliceMax (pd i u) ≲g[subp, L2 qvol] A/r := by
    simpa [pds_cons] using (h.paid_diffs hg.inv reg [i] le_rfl).str hg
  refine (sliced_product slice loud (b.base.c.mono fun e => e.norm.pow 2)
    ?_).trans (by ugrow [])
  intro x
  change ‖‖pd i u x‖ ^ 2‖ ≲[subp] sliceMax (pd i u) (x 0) * ‖pd i u x‖
  ugrow [b.base.mono fun g => le_sliceMax g.c g.p x]

end Train

/-! Localizing the boost estimates to the whole annulus requires
one *larger* working mask. Extend a compatible metric once more. -/

def halo (x : V 4) := Real.smoothTransition (4 * torMask x - 2)

section
omit [Zoom] [Early]

lemma mask_halo : Mask halo :=
  mask_torMask.of_subset (fun x hx => subset_tsupport _ (show torMask x ≠ 0 from
    fun e => hx (by rw [halo, e]; exact Real.smoothTransition.zero_of_nonpos (by norm_num))))
    (fun x _ => by
      unfold halo; have := torMask_smooth.contDiffAt (x := x); fun_prop)

def haloMet (g : Coeff) (j : ℤ) : Coeff :=
  wrapFun fun y => blend (Real.smoothTransition (2 * torMask y)) (recenter j g y)

lemma halo_met {x : V 4} (hx : halo x ≠ 0) (g : Coeff) (j : ℤ) :
    haloMet g j x = recenter j g x := by
  obtain ⟨_, _, p, t⟩ := mask_halo.compact
  have h := (p (t hx)).2
  have e : 1 ≤ 2 * torMask x := le_of_not_gt fun r =>
    hx (Real.smoothTransition.zero_of_nonpos (by linarith only [r]))
  rw [haloMet, wrapFun, wrap_eq (h.trans (by norm_num)), Real.smoothTransition.one_of_one_le e,
      blend_one]

omit [FiniteDimensional ℝ E] in
lemma halo_near (u : V 4 → E) (j : ℤ) {x : V 4} (hx : x ∈ ringSet) :
    recenter j u =ᶠ[𝓝 x] look j halo u := by
  have c := torMask_smooth.continuous.continuousAt (x := x)
  filter_upwards [c.eventually (lt_mem_nhds (show 3/4 < torMask x by rw [torMask_one hx]; norm_num)),
    continuous_norm.continuousAt.eventually (gt_mem_nhds
      ((ring_norm hx).trans_lt (show _ < 1/2 by norm_num)))] with y h g
  rw [look_apply, wrap_eq g, halo, Real.smoothTransition.one_of_one_le (by linarith only [h]), one_smul]
  rfl

end

lemma GoodMetric.halo_good (hg : GoodMetric g) (j : Hy ℤ) :
    GoodTor (haloMet g j) := by
  obtain ⟨L, hL, r⟩ := hg.range
  refine ⟨⟨.of_forall (tPer_wrapFun _), ?_⟩, _, hL.map extRange, ?_⟩
  · intro x
    obtain ⟨θ, b, e⟩ := mask_torMask.enlarge
    obtain ⟨_, hz⟩ := hg.casts b j x
    let f (p : ℝ × Mat 4 4) := blend (Real.smoothTransition (2*p.1)) p.2
    have sf : ContDiff ℝ ∞ f :=
      blend_smooth.comp ((show ContDiff ℝ ∞ (fun p : ℝ × Mat 4 4 =>
        Real.smoothTransition (2*p.1)) by fun_prop).prodMk contDiff_snd)
    have m := MacField.wrapped mask_torMask.short torMask_smooth
    refine (((m.jet x).prodMk ((hg.mac.lookField b j).jet x)).comp_left
      (hz.jet (.of_forall sf.contDiffAt))).congr (.of_forall (.of_forall fun y => ?_))
    simp only [haloMet, f, wrapFun, look_apply]
    by_cases h : torMask (wrap y) = 0
    · rw [h, mul_zero, Real.smoothTransition.zero_of_nonpos le_rfl, blend_zero, blend_zero]
    rw [e.self_of_nhdsSet _ (subset_tsupport _ h), one_smul]
    rfl
  · filter_upwards [r] with _ g
    refine ⟨extRange_compact g.1, extRange_sliced g.2.1, fun x => ?_⟩
    by_cases hz : wrap x = 0
    · simp [haloMet, wrapFun, hz, mask_torMask.at_zero, blend_zero, extRange]
    exact Or.inr ⟨(_, _), ⟨⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
      g.2.2 _ ((dy_eq_zero j).not.mpr hz)⟩, rfl⟩

omit [Early] in
lemma halo_cut [DilationAPI] {M : Mode} {τ : Hy (ℤ → Coeff)}
    (h : Charge subp M τ w u A) (i : Hy ℤ)
    (hτ : ∀ l : Hy ℤ, Macro (τ l)) (ha : Macro a) (hw : Moderate w)
    (agree : Ev (∀ (j : ℤ) (x : V 4), halo x ≠ 0 → dy (-j) x ∈ ringSet →
      τ (j+i) (dy (-j) x) = a x)) :
    TC subp M a w (look i halo u) A := by
  obtain ⟨z, f⟩ := charge_iff.mp h
  refine GBound.congr ?_ (z.mono fun p => congrArg (look i halo) (putSpots_spot p))
  obtain ⟨t, e⟩ := lookPatch_overlap (E := E) mask_halo.annular mask_spotOut.annular
  simp only [putSpots, e, look_patch, zero_sub]
  apply tg_ok.sum
  intro j _
  refine (f _).cut le_rfl (hτ _) ha hw
    (portal_mul (by positivity) mask_halo mask_spotOut) ⟨-j, rfl⟩ ?_
  exact agree.mono fun p x hx => p j x (left_ne_zero_of_mul hx)
    (TestMask.spot_out.ring (right_ne_zero_of_mul hx))

variable [Depth] [Slow] [WaveAPI] {i : Hy ℤ}

structure Torch (n : ℕ) (i : Hy ℤ) (u : Fld(E)) (A : Hy ℝ) : Prop where
  reg : TR n (look i halo u)
  train : ∃ g : Hy Coeff, GoodTor g ∧ Train g⁻¹ (look i halo u) (Train.profile n A)

omit [Depth] [Slow] [WaveAPI] [Zoom] [Early] [FiniteDimensional ℝ E] in
lemma halo_reg (h : Ev (IsCd n u)) (i : Hy ℤ) : TR n (look i halo u) :=
  h.mono fun g => ⟨tPer_look _ _ _, contDiff_look mask_halo (WithTop.coe_le_coe.mpr le_top) i g⟩

omit [Slow] [WaveAPI] in
lemma x_torch [DilationAPI] (hg : GoodMetric g) (reg : Ev (IsCd n u))
    (h : u ≲g[subp, X g (tw r (n+2))] A) (i : Hy ℤ) :
    Torch n i u (A / √r) := by
  have t := hg.halo_good i
  have hw := Moderate.tw (r_pos.mono le_of_lt) (n+2)
  have p := halo_cut (M := .sol) h i hg.macroInv t.inv hw (.of_forall (by
    intro _ j x hx hy
    rw [torInv_eq _ _ hy, Pi.inv_apply, halo_met hx, recenter_apply, recenter_apply,
      ← dy_add, show j+i+-j=i by omega]))
  refine ⟨halo_reg reg i, _, t, (Train.of_x t.inv hw p).pay ?_⟩
  intro k hk
  unfold Train.profile tw tau
  aprice [hk, r_pos]

omit [Depth] [Slow] [WaveAPI] [Early] in
lemma good_flat : GoodTor (fun _ => eta 4) :=
  ⟨MacField.const _, {eta 4}, .const _, .of_forall
    ⟨isCompact_singleton, fun _ hc => (mem_singleton_iff.mp hc).symm ▸ sliced_eta 4,
      fun _ => rfl⟩⟩

omit [Slow] [WaveAPI] in
lemma h_torch [DilationAPI] (reg : Ev (IsCd n u))
    (h : u ≲g[subp, H (3/2) (tw r (n+2))] A) (i : Hy ℤ) :
    Torch n i u A := by
  have hw := Moderate.tw (r_pos.mono le_of_lt) (n+2)
  have p : HCost (3/2) _ (look i halo u) A :=
    halo_cut (M := .src) (τ := 0) h i (fun _ => Macro.zero) Macro.zero
      (hw.ramp _) (.of_forall (fun _ _ _ _ => rfl))
  refine ⟨halo_reg reg i, _, good_flat, (Train.of_h good_flat.inv hw p).pay ?_⟩
  intro k hk
  unfold Train.profile tw tau
  aprice [hk, r_pos]

namespace Fog

section
omit [FiniteDimensional ℝ E] [Zoom] [Early] [Depth] [Slow] [WaveAPI]

abbrev Words (n : ℕ) := (k : Fin (n+1)) × (Fin k.val → Fin 4)

def word (l : Words n) := List.ofFn l.2

lemma len (l : Words n) : (word l).length ≤ n := by
  rw [word, List.length_ofFn]
  exact Nat.lt_succ_iff.mp l.1.isLt

lemma words (l : List (Fin 4)) (hl : l.length ≤ n) :
    ∃ w : Words n, word w = l :=
  ⟨⟨⟨l.length, by omega⟩, fun i => l[i]⟩, List.ofFn_getElem⟩

def trace (l : List (Fin 4)) (δ : ℝ) (u : V 4 → E) : ℝ → ℝ :=
  δ^l.length • sliceMax (pds l u)

def roof (n : ℕ) (δ : ℝ) (u : V 4 → E) : ℝ → ℝ :=
  (max 1 (Fintype.card (Fin 4) : ℝ) ^ n) • ∑ w : Words n, trace (word w) δ u

lemma roof_bound {u : V 4 → E} (h : Reg n u) {δ : ℝ} (hδ : 0 < δ) (x : V 4) :
    zoomJet δ n u x ≤ roof n δ u (x 0) := by
  simp only [roof, Pi.smul_apply, Finset.sum_apply, trace, smul_eq_mul]
  refine jnorm_le_of_pds (scope_cd h.d.contDiffAt) ?_
  · intro l hl
    change ‖pds l (scope δ x u) 0‖ ≤ _
    rw [pds_scope, Pi.smul_apply, scope_center, norm_smul, Real.norm_of_nonneg (pow_nonneg hδ.le _)]
    obtain ⟨w, rfl⟩ := words l hl
    have r (j : Words n) := h.pds (m := 0) (word j) (by simpa using len j)
    exact (mul_le_mul_of_nonneg_left (le_sliceMax (r w).c (r w).p x) (by positivity)).trans
      (Finset.single_le_sum (f := fun w => δ^(word w).length * sliceMax (pds (word w) u) (x 0))
        (fun j _ => mul_nonneg (by positivity) (sliceMax_nonneg (r j).c _)) (Finset.mem_univ w))

lemma roof_clean {u : V 4 → E} (h : Reg n u) (δ : ℝ) :
    Continuous (roof n δ u) ∧ Function.Periodic (roof n δ u) 1 := by
  have r (w : Words n) := h.pds (m := 0) (word w) (by simpa using len w)
  constructor
  · change Continuous (fun x => roof n δ u x)
    simp only [roof, Pi.smul_apply, Finset.sum_apply, trace]
    simp only [smul_eq_mul]
    refine continuous_const.mul ?_
    apply continuous_finsetSum
    exact fun w _ => continuous_const.mul (continuous_sliceMax (r w).c)
  · intro x
    simp only [roof, Pi.smul_apply, Finset.sum_apply, trace, sliceMax_periodic (r _).p x]

lemma lower_roof {u : V 4 → E} {i : ℤ}
    (h : Reg n (look i halo u)) {δ : ℝ} (hδ : 0 < δ) (x : V 4) (hx : x ∈ ringSet) :
    zoomJet δ n (recenter i u) x ≤ roof n δ (look i halo u) (x 0) := by
  refine le_trans ?_ (roof_bound h hδ x)
  unfold zoomJet
  have c : Continuous (fun y => x + δ • y) := by fun_prop
  have d := (c.continuousAt (x := 0)).tendsto
  simp only [smul_zero, add_zero] at d
  exact (jnorm_congr ((halo_near u i hx).comp_tendsto d)).le

def tent (x : ℝ) := Real.smoothTransition (2 - 2 * |x|)

lemma cut_roof {f : ℝ → ℝ} (p : Function.Periodic f 1) {a : ℝ}
    (h : L2 qvol f a) : L2 volume (tent * f) (a+a) := by
  have b := h.lindicator measurableSet_Icc
  have m := measurePreserving_add_right volume (1:ℝ)
  apply b.lpair (b.lmap m.measurable.aemeasurable m.map_eq.le)
  intro x
  rw [Pi.mul_apply, norm_mul]
  rcases le_or_gt 1 |x| with t|t
  · rw [tent, Real.smoothTransition.zero_of_nonpos (by linarith only [t]),
      norm_zero, zero_mul]
    positivity
  refine le_trans (mul_le_of_le_one_left (norm_nonneg _) (by
    rw [tent, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _)) ?_
  rcases le_total 0 x with e|e
  · rw [indicator_of_mem (show x ∈ Icc (0:ℝ) 1 from
      ⟨e, (le_abs_self x).trans t.le⟩)]
    exact le_add_of_nonneg_right (norm_nonneg _)
  · rw [indicator_of_mem (show x+1 ∈ Icc (0:ℝ) 1 from
      ⟨by linarith only [(abs_lt.mp t).1], by linarith only [e]⟩), p x]
    exact le_add_of_nonneg_left (norm_nonneg _)

lemma tent_ring {x : V 4} (hx : x ∈ ringSet) : tent (x 0) = 1 := by
  have h : |x 0| ≤ (1:ℝ)/2 :=
    (norm_le_pi_norm x 0).trans ((ring_norm hx).trans (by norm_num))
  exact Real.smoothTransition.one_of_one_le (by linarith only [h])

end

lemma roof_str (hg : GoodTor g) (h : Train g⁻¹ u (Train.profile n A)) (reg : TR n u) :
    roof n r u ≲g[subp, L2 qvol] A := by
  unfold roof
  refine (L_ev.smul (Budget.Bound.refl _) (L_ev.sum (r := A) ?_)).trans (by ugrow [])
  intro w _
  exact (L_ev.smul (Budget.Bound.refl _)
    ((h.paid_diffs hg.inv reg _ (len w)).str hg)).trans (by ugrow [])

lemma roof_sup (hg : GoodTor g) (h : Train g⁻¹ u (Train.profile n A)) (reg : TR n u)
    (x : Hy ℝ) : roof n r u x ≲[subp] A/√r := by
  have t (w : Words n) : trace (word w) r u x ≲[subp] A/√r := by
    have q := h.paid_diffs hg.inv reg _ (len w)
    obtain ⟨y, e⟩ := ev_exists.mp (q.base.c.mono (sliceMax_attains · x))
    simp only [trace, Pi.smul_apply, smul_eq_mul]
    ugrow [q.sup hg (tx x y), e.right, r_pos]
  have s (F : Finset (Words n)) : ∑ w ∈ F, trace (word w) r u x ≲[subp] A/√r := by
    classical
    induction F using Finset.induction with
    | empty => simp only [Finset.sum_empty]; ugrow []
    | @insert w F hw ih => simp only [Finset.sum_insert hw]; ugrow [t w, ih]
  simp only [roof, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  ugrow [s Finset.univ]

end Fog

open Fog in
lemma Torch.boost (t : Torch n i u A) (hb : subp ≤ B) (p : A/√r ≲[B] D) :
    Boost B n (recenter i u) D := by
  obtain ⟨reg, g, hg, h⟩ := t
  have clean := reg.mono (roof_clean · r)
  let f : Hy (ℝ → ℝ) := roof n r (look i halo u)
  constructor
  · intro x hx
    have q : Ev (|zoomJet r n (recenter i u) x| ≤ f (x 0)) := by
      filter_upwards [reg, hx, r_pos] with _ h hx hr
      rw [abs_of_nonneg (zoomJet_nn ..)]
      exact lower_roof h hr x hx
    ugrow [q, show f (x 0) ≲[B] D from ((roof_sup hg h reg (x 0)).mono hb).trans p]
  · refine ⟨tent * f, clean.left.mono fun h => (show Continuous tent by unfold tent; fun_prop).mul h,
      ?_, ?_⟩
    · obtain ⟨a, s, b⟩ := (roof_str hg h reg).mono hb
      exact ⟨a+a, (clean.right.and s).mono (fun e => cut_roof e.1 e.2), by ugrow [b, p, r_pos]⟩
    · filter_upwards [reg, r_pos] with _ h hr x hx
      rw [Pi.mul_apply, tent_ring hx, one_mul]
      exact lower_roof h hr x hx

omit [FiniteDimensional ℝ E] [Zoom] [Early] [Depth] [Slow] [WaveAPI] [NormedSpace ℝ E] in
lemma tor_ring_l2 {f : V 4 → E} (hf : Continuous f) (p : TPer f) {a : ℝ}
    (h : L2 tvol f a) : L2 ringVol f a := by
  have b : L2 (volume.restrict (Metric.closedBall 0 (1/2))) f a :=
    ⟨h.1, _, (hf.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall ..),
      .of_forall (fun _ => le_rfl), ((p.map (fun x => ‖x‖^2)).integral_closedBall 0).le.trans
        h.lintegral_sq⟩
  exact b.lsubset (fun _ hx => mem_closedBall_zero_iff.mpr (ring_small hx))

lemma Torch.critical (t : Torch 1 i u A) :
    (∫ x in ringSet, ‖fderiv ℝ (recenter i u) x‖ ^ 4) ≲[subp] (A^2 / r)^2 := by
  obtain ⟨reg, g, hg, h⟩ := t
  let v : Hy (Fin 4 → V 4 → ℝ) := fun j x => ‖pd j (look i halo u) x‖ ^ 2
  have d : (∑ j, v j) ≲g[subp, L2 ringVol] A^2 / r :=
    L_ev.sum fun j _ => (h.critical_piece hg reg j).map
      ((reg.pd j (m := 0) (by decide)).mono fun p _ => tor_ring_l2 (p.c.norm.pow 2) (p.p.map (fun x => ‖x‖^2)))
  have f : (fun x => ‖fderiv ℝ (recenter i u) x‖ ^ 2) ≲g[subp, L2 ringVol] A^2/r := by
    refine (d.lscale_ae (Budget.Bound.refl 4) (ae_ring.mono (fun g => g.mono fun x hx => ?_))).trans
      (by ugrow [])
    rw [(halo_near u i hx).fderiv_eq, Real.norm_of_nonneg (sq_nonneg _), Finset.sum_apply]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_sum_pd ..) 2).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg _))
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => 1)
      (fun j => ‖pd j (look i halo u) x‖)
  simpa [← pow_mul] using f.lintegral_sq

lemma sharpKit [DilationAPI] (hb : subp ≤ B) : SharpKit B E where
  y_criterion := y_criterion hb
  h_criterion := h_criterion hb
  x_criterion := x_criterion hb
  x_focus := x_focus hb
  x_boost hg n _ hc _ h i := by
    obtain ⟨_, p, h⟩ := h.spend subp
    exact (x_torch hg (hc.mono fun g => g.of_le (by simp)) h i).boost hb (by ugrow [p, r_pos])
  h_boost n _ hc _ h i := by
    obtain ⟨_, p, h⟩ := h.spend subp
    exact (h_torch hc h i).boost hb (by ugrow [p])
  x_critical {g} hg {u} hc {P} h i := by
    obtain ⟨c, p, h⟩ := h.spend subp
    have t : Torch 1 i u (c*P / √r) := x_torch hg
      (hc.mono fun g => g.of_le (by decide)) (by norm_num; exact h) _
    exact (t.critical.mono hb).trans (by ugrow [p, r_pos])

omit [Zoom] [Depth] [Early] [Slow] in
theorem providesCyl [DilationAPI] : CylAPI where
  spaces hb := ⟨localKit hb, regularKit hb, pairKit hb, sharpKit hb⟩
  cylLow_smooth hl _ _ := low_smooth hl _

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Rig.Spaces.providesCyl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Spaces
