module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Polar.Beam
import OAI.Analysis.AsymptoticField.Trapezoid


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Hyperfinite
open OAI.Analysis.AsymptoticField.SpatialIntegral
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LaunchDepth.Shade

open Analysis.AsymptoticField

lemma Core.vector [Scale] {I : Type} {I₀ : ℕ → Type} [Model I I₀]
    {S : Shade I} {x} (hx : S.Core x) {F : I → 𝓡 → AsymptoticVector3} {w A}
    (disc : ∀ i, BDisc (F i) A) (spec : ∀ t, S.vfit (fun i => F i t) w) :
    S.vfit (fun i => F i (x i)) w :=
  fun k => hx.apply (fun i => (disc i).apply k) (fun t _ => spec t k)

end VorticityPreparation.LaunchDepth.Shade

namespace VorticityPreparation.LaunchDepth.Polar

open Analysis.AsymptoticField Asymptotic.Wind Set Memory
open scoped FastCol Matrix Matrix.Norms.Elementwise Asymptotic.Hyper

variable [Scale] {I : Type} {I₀ : ℕ → Type} [Model I I₀] [Nonempty I]

variable {g : GapEvent I} {s : Signal g} {P : Port s}
variable {b : Hyper ℕ} {r d : 𝓡}

namespace Port

/-- Single cycle setting; `b` is lens depth before gap insertion. -/
structure Across (P : Port s) (b : Hyper ℕ) (r d : 𝓡) : Prop where
  le : b ≤ g.a
  ready (i) : P.Ready i (lens g.o b r d i)

namespace Across

variable (H : P.Across b r d)

/-- Strict through-gap len jump. -/
lemma jump (g : GapEvent I) (i) : g.C < ‖g.D i‖ := by
  obtain ⟨q, hq, h⟩ := g.valid.large
  unfold GapEvent.D Hole.stretch Hole.stop
  rw [g.s.len_add g.fitStart (g.valid.fits_gap i), norm_mul]
  exact lt_mul_of_one_lt_right (norm_pos_iff.mpr (g.s.len_pos g.fitStart).ne') (hq.trans_le (h i))

def contraction (g : GapEvent I) (b : Hyper ℕ) (i) :=
  if g.o.s ≤ g.a ∧ b < g.o.s then g.s.wid (g.o.gap i) else 1

def loss (g : GapEvent I) (b : Hyper ℕ) (i) :=
  contraction g b i * (g.s.len (g.o.gap i))⁻¹

lemma core_loss (g : GapEvent I) (b) : g.S.Core (loss g b) := by
  unfold loss contraction
  by_cases h : g.o.s ≤ g.a ∧ b < g.o.s
  · simp only [ite_eq_left h]; exact (g.spectral.widCore g.valid).mul (g.spectral.lenCore g.valid)
  · simp only [ite_eq_right h, one_mul]; exact g.spectral.lenCore g.valid

lemma contract_substitute {F : I → 𝓡 → AsymptoticVector3} {w A}
    (disc : ∀ i, BDisc (F i) A) (spec : ∀ t, g.S.vfit (fun i => F i t) w) :
    g.S.vfit (fun i => F i (contraction g b i)) w := by
  by_cases h : g.o.s ≤ g.a ∧ b < g.o.s
  · simpa only [contraction, ite_eq_left h] using (g.spectral.widCore g.valid).vector disc spec
  · simpa only [contraction, ite_eq_right h] using spec 1

def delta₀ (_H : P.Across b r d) :=
  r * d⁻¹ * g.s.wid (g.a - b) * (g.s.len g.a)⁻¹ * P.τ

lemma delta_split (deep : g.o.s ≤ g.a) (i) :
    P.delta i (lens g.o b r d i) = loss g b i * H.delta₀ := by
  unfold delta Lens.subcell Lens.rho delta₀ loss contraction
  change r * d⁻¹ * g.s.wid (g.o.ins i g.a - g.o.ins i b) * (g.s.len (g.o.ins i g.a))⁻¹ * _ = _
  rw [g.o.wid_sub, g.o.ins_high i deep, g.s.len_add g.fitA (g.valid.fits_gap i), mul_inv]
  ac_rfl

lemma D_delta (deep : g.o.s ≤ g.a) (i) :
    g.D i * P.delta i (lens g.o b r d i) =
      contraction g b i * (g.s.len g.o.s * H.delta₀) := by
  rw [H.delta_split deep]
  unfold GapEvent.D Hole.stretch Hole.stop loss
  rw [g.s.len_add g.fitStart (g.valid.fits_gap i)]
  have h := (g.s.len_pos (g.valid.fits_gap i)).ne'
  rw [mul_assoc (contraction ..), mul_assoc, mul_left_comm (g.s.len (g.o.gap i)),
    mul_inv_cancel_left₀ h, mul_left_comm]

lemma norm_base :
    ‖H.delta₀‖ * ‖g.s.len g.a‖ ≤ ‖r‖ := by
  have l := (norm_ne_zero_iff.mpr (g.s.len_pos g.fitA).ne')
  have nd : ‖d‖ = 1 := (H.ready (Classical.arbitrary I)).fits.d_norm g.good.profile
  simp only [delta₀, norm_mul, norm_inv, nd, inv_one, mul_one]
  rw [mul_right_comm _ ‖P.τ‖, inv_mul_cancel_right₀ l]
  exact (mul_le_of_le_one_right (by positivity) P.norm_tau).trans
    (mul_le_of_le_one_right (norm_nonneg _) (g.s.norm_wid_le _))

include H
lemma spread_spec (p ζ u) :
    g.S.vfit (fun i => P.spread i (lens g.o b r d i) ζ u p) s.w := by
  have fixed := fun x y z => P.beam_spec H.ready ζ u x y z p
  rcases lt_or_ge g.a g.o.s with sh | deep
  · -- fixed delta, independent of deep source twist
    refine g.S.vcongr (fixed (ζ + H.delta₀) u (ζ + H.delta₀)) fun i => ?_
    have e : P.delta i (lens g.o b r d i) = H.delta₀ := by
      unfold delta lens
      rw [g.o.ins_low i sh, g.o.ins_low i (H.le.trans_lt sh)]
      rfl
    rw [spread, e]
    unfold beam pixel
    refine congrArg spaceIntegral (funext fun h => ?_)
    rw [s.phi_eq _ _ _ (p + _) (φ := P.φ + u) (ψ := P.φ + (u + g.D i * H.delta₀)) (.inr sh)]
  -- deep case: check disc sizes
  have dz : ‖H.delta₀‖ ≤ ‖r‖ :=
    (le_mul_of_one_le_right (norm_nonneg _) (g.s.norm_len_ge g.fitA)).trans H.norm_base
  have one := H.norm_base.trans (H.ready (Classical.arbitrary I)).fits.r_le
  have dx : ‖H.delta₀‖ * g.C ≤ 1 :=
    (mul_le_mul_of_nonneg_left (g.s.norm_len_mono g.fitA deep) (norm_nonneg _)).trans one
  have dy : ‖g.s.len g.o.s * H.delta₀‖ * g.Freq ≤ 1 := by
    have f : g.Freq = ‖g.s.len (g.a - g.o.s)‖ := by
      simp [GapEvent.Freq, Hole.phiFreq, Hole.deep, deep]
    rw [f, norm_mul, mul_comm _ ‖H.delta₀‖, mul_assoc, ← norm_mul,
      mul_comm (g.s.len g.o.s), ← g.s.len_split g.fitA deep]
    exact one
  -- Make the three substitutions.
  simp only [spread, H.D_delta deep]
  simp only [H.delta_split deep]
  refine (core_loss g b).vector
    (fun i => (H.ready i).disc_x ζ u ζ _ _ p dx) (fun _ => ?_)
  refine contract_substitute
    (fun i => (H.ready i).disc_y ζ u _ u _ p dy) (fun _ => ?_)
  exact (core_loss g b).vector
    (fun i => (H.ready i).disc_z ζ u _ _ ζ dz p) (fun _ => fixed _ _ _)

end Across

end Port

/-!
## Splitting grids

Split a grid into the two sides of a gap. On one side we'll have
exact quadrature, thanks to the through-gap jump and the shallow
frequency bound provided by untwisting.
-/

namespace Grid

variable {n m : Hyper ℕ}

lemma via_isum {f : 𝓡 → AsymptoticVector3} (hn : n.Poly) (hf : NearlyInternal f) :
    Lens.grid n f = n.colNat⁻¹ • isum 0 (n.colNat - 1) (fun j => f (j * n.colNat⁻¹)) := by
  simp only [Lens.grid, div_eq_mul_inv]
  exact congrArg _ (Hyper.sum_range_eq_isum hn (hf.after (NearlyInternalOn.id.mul (.const _))))

/-- Split a grid average into columns. -/
lemma split {f : 𝓡 → AsymptoticVector3} (hf : NearlyInternal f)
    (hn : n.Poly) (hm : m.Poly) (h : m.colNat ≠ 0) :
    Lens.grid (n * m) f =
      Lens.grid m (fun u => Lens.grid n (fun z => f (z + u / n.colNat))) := by
  simp only [via_isum hn (hf.after (NearlyInternalOn.id.add (.const _))), div_eq_mul_inv]
  rw [via_isum hm (by fun_prop), via_isum (hn.mul hm) hf, hn.colNat_mul hm, mul_inv_rev,
    mul_smul, isum_blocks hn.colNat_mem hm.colNat_mem hn.colNat_nonneg hm.colNat_nonneg
      (by fun_prop),
    isum_comm (by unfold Function.uncurry; fun_prop), ← isum_smul (by fun_prop)]
  refine congrArg _ (isum_congr fun i _ => congrArg _ (isum_congr fun j _ => ?_))
  rw [← mul_assoc, add_mul, mul_inv_cancel_right₀ h, add_mul]

/-- Exact periodic quadrature, allowing arbitrary shifts. The strict
through-gap jump gives the frequency separation needed here. -/
lemma quadrature {f : 𝓡 → AsymptoticVector3} {c : 𝓡}
    (hf : NearlyInternal f) (hn : n.Poly) (hc : c ≠ 0) (sep : ‖c‖ < ‖n.colNat‖)
    (per : Function.Periodic f 1)
    (disc : ∀ ζ, Disc (fun t => f (ζ + t * c⁻¹))) (x) :
    Lens.grid n (fun z => f (z + x)) = intervalIntegral 0 1 f := by
  have ne := norm_pos_iff.mp ((norm_nonneg _).trans_lt sep)
  have gap : ‖n.colNat⁻¹‖ < ‖c⁻¹‖ := by
    rw [norm_inv, norm_inv]
    exact inv_strictAnti₀ (norm_pos_iff.mpr hc) sep
  rw [via_isum hn (hf.after (NearlyInternalOn.id.add (.const _)))]
  exact Trapezoid.periodic hn.colNat_mem hn.colNat_nonneg (mul_inv_cancel₀ ne)
    (inv_ne_zero ne) gap hf per disc x

end Grid

lemma grid_congr {n : Hyper ℕ} (hn : n.Poly) {f g : 𝓡 → AsymptoticVector3}
    (e : ∀ k ∈ n.range, f (k.colNat / n.colNat) = g (k.colNat / n.colNat)) :
    Lens.grid n f = Lens.grid n g := by
  unfold Lens.grid
  exact congrArg _ (Hyper.sum_congr hn.card_range e)

lemma grid_int {n k : Hyper ℕ} (hn : n.Poly) (hk : k ∈ n.range) :
    k.colNat ∈ cInt :=
  (hn.mono (Hyper.mem_range.mp hk).le).colNat_mem

namespace Port.Across

variable (H : P.Across b r d)

/-- Cycle integrand for actual phases. -/
def ray (_H : P.Across b r d) (p : AsymptoticVector3) (i : I) :=
  g.M.ray (g.μ i) (g.visit (g.undo i P.θ P.φ p)) P.bro P.obs P.src P.sub0 (lens g.o b r d i)
    (s.f (g.undo i P.θ P.φ p) P.src) p P.τ

def cycle (H : P.Across b r d) (p : AsymptoticVector3) (i : I) :=
  Lens.grid (g.s.m.ipow (g.o.ins i b)) (H.ray p i)

/-- Integrand with two grid shifts. -/
def integrand (_H : P.Across b r d) (p : AsymptoticVector3) (i : I) (u ζ : 𝓡) :=
  P.spread i (lens g.o b r d i) ζ u p

variable (p : AsymptoticVector3)

include H in
lemma fit : g.s.fits b := g.fitA.mono H.le

include H in
lemma wide (deep : g.o.s ≤ b) : r = 1 :=
  let i := Classical.arbitrary I
  (H.ready i).fits.far (g.o.pos.trans_le (deep.trans (g.o.le_ins i)))

lemma ni {J : Type} {J₀} [Model J J₀]
    {i : J → I} (hi : NearlyInternal i) {u ζ} (hu : NearlyInternal u) (hv : NearlyInternal ζ) :
    NearlyInternal (fun j => H.integrand p (i j) (u j) (ζ j)) :=
  P.ni_spread hi ((ni_lens g.valid.ni _ _ _).after hi) (fun _ => H.ready _) hv hu (.const p)

lemma bound (i u ζ) : ‖H.integrand p i u ζ‖ ≤ s.A :=
  (H.ready i).bound ..

lemma ray_eq (i ζ u) (h : g.D i * ζ - u ∈ cInt) :
    H.ray p i ζ = H.integrand p i u ζ :=
  (H.ready i).ray _ _ _ h

lemma ni_ray (i) : NearlyInternal (H.ray p i) :=
  (H.ni p (.const i)
    ((NearlyInternalOn.const (g.D i)).mul NearlyInternalOn.id) NearlyInternalOn.id).congr
    (fun _ _ => H.ray_eq _ _ _ _ (by rw [sub_self]; exact cInt.zero_mem))

/-- If the lens depth is shallow, the grid and its deep phases (zero)
are fixed. -/
lemma shallow_cycle (sh : b < g.o.s) (i) :
    H.cycle p i = Lens.grid (g.s.m.ipow b) (H.integrand p i 0) := by
  rw [cycle, g.o.ins_low i sh]
  refine grid_congr H.fit.poly (fun k hk => H.ray_eq _ _ _ _ ?_)
  have hb := sh.le.trans (g.o.le_stop i)
  have eq : g.D i = g.s.len (g.o.stop i - b) * g.s.len b := g.s.len_split (g.valid.fits_stop i) hb
  change g.D i * (k.colNat / g.s.len b) - 0 ∈ cInt
  rw [eq, sub_zero, mul_assoc, mul_div_cancel₀ _ (g.s.len_pos H.fit).ne']
  exact cInt.mul_mem (g.s.len_int ((g.valid.fits_stop i).sub _)) (grid_int H.fit.poly hk)

/-- If the lens depth is deep, average over a column: the deep phases
are coherent and the column spacing is more than sufficiently fine
for exact quadrature. This gives the average with a continuous shallow
grid shift. -/
lemma column (deep : g.o.s ≤ b) (i) (u) :
    Lens.grid (g.s.m.ipow (g.o.stop i)) (fun z => H.ray p i (z + u / g.D i)) =
      intervalIntegral 0 1 (H.integrand p i u) := by
  have hc := (g.s.len_pos g.fitStart).ne'
  have cut : ‖(g.s.len g.o.s)⁻¹‖ * g.C ≤ 1 := by
    rw [norm_inv]
    exact (inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc)).le
  have f := (g.valid.fits_stop i).poly
  have ne : g.D i ≠ 0 := (g.s.len_pos (g.valid.fits_stop i)).ne'
  refine Eq.trans ?_ (Grid.quadrature
    (H.ni p (.const i) (.const u) .id) f hc (jump g i)
    ((H.ready i).period p u)
    (fun hv => ((H.ready i).spread_disc (H.wide deep) p hv u cut).disc) (u / g.D i))
  refine grid_congr f (fun k hk => H.ray_eq _ _ _ _ ?_)
  change g.D i * (k.colNat / g.D i + u / g.D i) - u ∈ cInt
  rw [← add_div, mul_div_cancel₀ _ ne, add_sub_cancel_right]
  exact grid_int f hk

lemma deep_cycle (deep : g.o.s ≤ b) (i) :
    H.cycle p i = Lens.grid (g.s.m.ipow (b - g.o.s))
      (fun u => intervalIntegral 0 1 (H.integrand p i u)) := by
  have size : g.s.m.ipow (g.o.ins i b) = g.s.m.ipow (g.o.stop i) * g.s.m.ipow (b - g.o.s) := by
    rw [g.ins_split i deep, Asymptotic.Hyper.ipow_add]
  have h := H.fit.sub g.o.s
  rw [cycle, size, Grid.split (H.ni_ray ..) (g.valid.fits_stop i).poly h.poly
    (g.s.len_pos h).ne']
  exact congrArg _ (funext (H.column p deep i))

/-- Having thereby obtained fixed integration parameters in either
case, deduce spectral behavior. -/
lemma cycle_spec : g.S.vfit (H.cycle p) s.w := by
  rcases lt_or_ge b g.o.s with sh | deep
  · refine g.S.vcongr ?_ (fun i => (H.shallow_cycle p sh i).symm)
    exact g.S.vgrid H.fit.poly (fun _ _ => H.spread_spec p _ 0)
      (H.ni p NearlyInternalOn.id.fst (.const 0) NearlyInternalOn.id.snd) (fun _ _ => H.bound ..)
  · refine g.S.vcongr ?_ (fun i => (H.deep_cycle p deep i).symm)
    refine g.S.vgrid (H.fit.sub _).poly (A := ‖(1 : 𝓡) - 0‖ * s.A) (fun k _ => ?_) ?_
      (fun i u => norm_intervalIntegral_le ((H.ni p (.const i) (.const u) .id).mono (subset_univ _))
        (fun _ _ => H.bound ..))
    · exact g.S.vci (fun _ _ => H.spread_spec p _ _)
        ((H.ni p NearlyInternalOn.id.fst (.const _) NearlyInternalOn.id.snd).mono (subset_univ _))
        (fun _ _ _ => H.bound ..)
    · exact NearlyInternalOn.intervalIntegral_const
        ((H.ni p NearlyInternalOn.id.fst.fst NearlyInternalOn.id.fst.snd
          NearlyInternalOn.id.snd).mono (subset_univ _))

end Port.Across

lemma Signal.project_spec (s : Signal g) {stride} (hs : g.M.Steps stride)
    (θ φ p obs) :
    g.S.vfit (fun i => g.M.project stride (g.μ i) (g.visit (g.undo i θ φ p))
      (s.f (g.undo i θ φ p)) obs p) s.w := by
  refine Survey.project (o := g.o) (a := g.a)
    ⟨s.scan_spec θ φ p obs, fun i => g.undo_depth i θ φ p, g.fitA, g.valid.ni, g.masked.gap,
      g.mask, (fun le => g.spectral.size_inv_ins g.valid (g.fitA.mono le)), ?_⟩ hs
  intro bro src sub0 b le r d access τ ht
  let P : Port s := ⟨θ, φ, obs, bro, src, sub0, τ, ht⟩
  simp only [g.undo_depth] at access
  have H : P.Across b r d := ⟨le, access⟩
  exact H.cycle_spec p

lemma GapEvent.survey (g : GapEvent I) {stride base} (hs : g.M.Steps stride) (hb : base ≠ 0)
    (e : EvalParams) :
    Scene.Flats e (g.o.deep g.a) g.C g.Freq g.R
      (fun q => g.M.scene stride base (g.μ q.1) (g.visit q)) :=
  g.flats hb (fun s obs k =>
    ⟨fun θ φ p => s.project_spec hs θ φ p obs k,
      fun i θ φ => s.project_thread hs i θ φ obs k⟩) e

end VorticityPreparation.LaunchDepth.Polar

namespace VorticityPreparation.LaunchDepth

open Analysis.AsymptoticField Polar

/-- Tinting theorem. The memory scene admits all three semantics:
mask, ripple, gap. -/
theorem Memory.Good.tint [Scale] {M : Memory} (good : M.Good)
    {sh : Shade 𝓡} (sparse : M.Sparse sh) {stride cap : Hyper ℕ} {base : 𝓡}
    (hs : M.Steps stride) (fit : M.s.fits cap) (hb : base ≠ 0) (e : EvalParams) :
    (Screen.mk (M.scene stride base)).Tint e M.s cap sh := by
  constructor
  · intro _ _ _ _ _ _ rule v hv
    exact plain_mask good hs hb rule (fit.mono hv.depth.le) hv.angle
  · intro μ v hv l r hr
    exact plain_ripple good hs hb sparse μ (fit.mono hv.depth.le) hv.angle l (fit.mono hr)
  · intro I _ _ _ o valid start S spectral μ maskNI v a masked aligned ni T
    let g : GapEvent I :=
      ⟨M, o, μ, v, a, cap, S, T, good, fit, start, valid, spectral, maskNI, masked, aligned, ni⟩
    exact g.survey hs hb e

end VorticityPreparation.LaunchDepth

end

end OAI.MathematicalPhysics.NavierStokes
