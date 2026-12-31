module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RankOneShear.Delta
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RankOneShear.Tangent

import OAI.Analysis.AsymptoticField.SpatialIntegral.Change


open OAI.Analysis.AsymptoticField.SpatialIntegral OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.RankOneShear

open Analysis.AsymptoticField Set Function
open scoped FastCol Matrix Matrix.Norms.Elementwise FastMatrix FastRow

variable [Scale]

open MovingDomain
open scoped CostScope MatRules VectorCost

variable {w : Window} {z b : Stage} {μ : 𝓡} {p : Cap}
variable {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀]
  [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]

/-! ## The bootstrap packet for a cap -/

section

/-- Delta budget, nominal vs straight. -/
abbrev Window.base (w : Window) : ℝ := (w.R ^ 40)⁻¹

/-- Delta budget, actual vs nominal. -/
abbrev Window.comparison (w : Window) : ℝ := w.P ^ 10 * w.E

/-- Threshold radius for exterior probes. -/
abbrev Window.reach (w : Window) : ℝ := w.R ^ 20

variable (w z b μ) in
/-- The price bounds at a single step. One `R` of slack for growing the cap.

We include velocity, which fixes the Galilean degree of freedom. To recover
it from gradient we will spend distance to exterior (reach); thus its
bounds are looser by that factor. -/
structure Working (p : Cap) : Prop extends Trial w z b μ where
  reference : Delta p (lab w b) (ref w b) (w.R * w.base)
  gap : Delta p (lab w z) (lab w b) (w.R * w.comparison)
  U : Twins p .weak (lab w z).U (lab w b).U
    (w.R * (w.reach * w.base)) (w.R * (w.reach * w.comparison))

lemma Paid.run [ModelVectorSpace Z Z₀] {f : Sheet3 Z} {d M} (h : Paid p d f M) (w : Window) :
    Paid p d (w.j • f) M :=
  (h.scale _).mono (mul_le_of_le_one_left h.nonneg w.j_le)

namespace Working

variable (h : Working w z b μ p)
include h

lemma reference_loose : Delta p (lab w b) (ref w b) w.R⁻¹ :=
  h.reference.mono (by trop [])

variable [NearlyInternal.ColKernelTheory]

lemma paced₀ : Paced p (lab w b) := h.reference.paced (h.nom.paced p) (by trop [])

lemma F : Twins p .strong (lab w z).F (lab w b).F 1 (w.R * w.comparison) :=
  ⟨h.paced₀.F, h.gap.F⟩

lemma B : Twins p .strong (lab w z).B (lab w b).B 1 (w.R * w.comparison) :=
  ⟨h.paced₀.B, h.gap.B h.paced₀ (by trop [])⟩

lemma W : Twins p .strong (lab w z).W (lab w b).W 1 (w.R * w.comparison) :=
  ⟨h.paced₀.W, h.gap.W⟩

lemma A : Twins p .weak (lab w z).A (lab w b).A 1 (w.R * w.comparison) :=
  ⟨h.paced₀.A, h.gap.A h.paced₀ (by trop [])⟩

lemma X : Twins p .strong (lab w z).X (lab w b).X
    (w.R * (w.reach * w.base)) (w.R * (w.reach * w.comparison)) :=
  have k := h.nom.trial.moves
  ⟨.of_dt k.X (k.displacement.mono (by trop []))
      ((h.U.nom.run w).congr (fun _ hs => funext (k.dX hs))),
   .of_dt (h.moves.X.sub k.X) (h.X_error.mono (by trop []))
      ((h.U.diff.run w).congr (dt_diff h.moves.X k.X h.moves.dX k.dX))⟩

end Working

/-- Field evaluated at the slit time `w.run` (linear rescaling). -/
def onSlit {Z : Type} (w : Window) (f : Sheet3 Z) : Sheet3 Z := f ∘ w.run

variable [ModelVectorSpace Z Z₀] [FiniteDimensional 𝓡 Z]

variable {f g : Sheet3 Z} {M N : ℝ}

lemma Priced.paid (h : Priced w.short f M) (hf : Smooth w.short.I f)
    (p : Cap) : Paid p .strong (onSlit w f) M := by
  refine ⟨hf.retime w.run_regular w.short_mem, fun x => Price.of_fare ?_ p _⟩
  simpa only [w.short_tick] using! h x

/-- Transport prices into labels by translating through the small priced displacement. -/
lemma Working.ride_price [NearlyInternal.ColKernelTheory] (h : Working w z b μ p)
    (hf : Band w.short.I w.R f) (hg : Band w.short.I w.R g)
    (k : Twins p .strong (onSlit w f) (onSlit w g) M N) :
    Twins p .strong (followAt w z f) (followAt w b g) M
      (max N (w.R * (w.reach * w.comparison) * (w.R * M))) := by
  have e {r : Stage} {u : Sheet3 Z} :
      followAt w r u = fun s x => onSlit w u s (id x + (lab w r).X s x) :=
    funext fun s => funext fun x => congrArg _ ((lab w r).position s x)
  rw [e, e]
  exact k.translate h.X (hf.retime w.short_mem) (hg.retime w.short_mem) w.R_pos
    (by trop []) .id

namespace Working

variable [NearlyInternal.ColKernelTheory] (h : Working w z b μ p)
include h

lemma ambient : Twins p .strong
    (followAt w z (rot z.H)) (followAt w b (rot b.H)) w.shearFee w.comparison := by
  have hz := h.H_band.shrink w.short_sub
  have hb := h.nom.H_band.shrink w.short_sub
  have t : Twins p .strong (onSlit w z.H) (onSlit w b.H) w.tiny w.E :=
    ⟨h.nom.H_price.paid (h.nom.H.mono w.short_sub) p,
     h.H_price_error.paid ((h.H.sub h.nom.H).mono w.short_sub) p⟩
  exact (h.ride_price (hz.rot w.R_pos) (hb.rot w.R_pos)
    (Lin.ax.twins (t.jac (hz.retime w.short_mem) (hb.retime w.short_mem)
      w.R_pos le_rfl))).mono (by trop []) (by trop [])

lemma ambient_tangent :
    Twins p .strong (followAt w z z.h) (followAt w b b.h) w.P (w.P ^ 15 * w.E) :=
  (h.ride_price (h.h_band.shrink w.short_sub) (h.nom.h_band.shrink w.short_sub)
    ⟨h.nom.h_price.paid (h.nom.h.mono w.short_sub) p,
     h.h_price_error.paid ((h.h.sub h.nom.h).mono w.short_sub) p⟩).mono le_rfl (by trop [])

end Working

end

/-! ## Volume pricing in labels -/

section

/-- Paired weak price in time. -/
structure CostPair (p : Cap) (f g : 𝓡 → Z) (M D : ℝ) : Prop where
  nom : Price p .weak g M
  diff : Price p .weak (fun s => f s - g s) D

variable {M D : ℝ}

lemma CostPair.mono {f g : 𝓡 → Z} (h : CostPair p f g M D)
    {M' D'} (hm : M ≤ M') (hd : D ≤ D') :
    CostPair p f g M' D' :=
  ⟨h.nom.mono hm, h.diff.mono hd⟩

variable [ModelVectorSpace Z Z₀]

lemma CostPair.congr {f g u v : 𝓡 → Z} (h : CostPair p f g M D)
    (hu : EqOn u f slit) (hv : EqOn v g slit) :
    CostPair p u v M D :=
  ⟨h.nom.congr hv, h.diff.congr fun _ hs => congrArg₂ _ (hu hs) (hv hs)⟩

variable [NearlyInternal.ColKernelTheory]

lemma Trial.volume (h : Trial w z b μ) {s} (hs : s ∈ slit) {f : AsymptoticVector3 → Z}
    (hf : Spaceable (f ∘ (lab w z).Y s)) :
    spaceIntegral f = spaceIntegral (f ∘ (lab w z).Y s) := by
  have det x : (jacobianWithin univ (backwards w z s) x).det = 1 := by
    rw [← jac, h.backward_jac hs, ← h.inverse_eq hs, Matrix.det_nonsing_inv, h.det hs]
    simp
  have c : IsChange univ (backwards w z s) :=
    ⟨.univ, h.backward.slice hs, (LeftInverse.injective (h.reverse hs)).injOn,
      fun x _ => (det x).trans_ne one_ne_zero⟩
  simpa only [det, abs_one, one_smul, Function.comp_apply, h.reverse hs] using
    (c.pull_global (RightInverse.surjective (h.forward hs)) hf).2

/-- Price of integral via volume cost and prices of pulled integrands. -/
lemma Trial.pull_cost (h : Trial w z b μ) {f g : Sheet3 Z} {d : Grade}
    (k : Twins p d (fun s => f s ∘ (lab w z).Y s) (fun s => g s ∘ (lab w b).Y s) M D)
    {R} (hf : Home slit R (fun s => f s ∘ (lab w z).Y s))
    (hg : Home slit R (fun s => g s ∘ (lab w b).Y s)) (hr : 0 ≤ R) :
    CostPair p (fun s => spaceIntegral (f s)) (fun s => spaceIntegral (g s))
      (R ^ 3 * M) (R ^ 3 * D) := by
  have i {s} (hs : s ∈ slit) : Spaceable (f s ∘ (lab w z).Y s) :=
    ⟨(k.left.smooth.slice hs).ni, hf.compact hs⟩
  have j {s} (hs : s ∈ slit) : Spaceable (g s ∘ (lab w b).Y s) :=
    ⟨(k.nom.smooth.slice hs).ni, hg.compact hs⟩
  refine CostPair.congr (f := fun s => spaceIntegral (f s ∘ (lab w z).Y s))
    (g := fun s => spaceIntegral (g s ∘ (lab w b).Y s)) ?_ (fun _ hs => h.volume hs (i hs))
    (fun _ hs => h.nom.trial.volume hs (j hs))
  exact ⟨k.nom.weak.integral hg hr,
    (k.diff.weak.integral (hf.sub hg) hr).congr
      fun _ hs => (spaceIntegral_sub (i hs) (j hs)).symm⟩

end

/-! ## Pricing diffusion on differences -/

namespace Working

variable [NearlyInternal.ColKernelTheory] (h : Working w z b μ p)
include h

section

variable {d : Grade} {f g : Field3} {M D : ℝ}
variable (hf : Smooth w.short.I f) (hg : Smooth w.short.I g)
  (bf : Band w.short.I w.L f) (bg : Band w.short.I w.P g)
  (t : Twins p d (followAt w z f) (followAt w b g) M D)
  (hd : w.R * w.comparison * M ≤ D)
include hf hg bf bg t hd

-- Differentiation: `P` for nominal, `L` for differences. Pay the `B`
-- factors from the chain rule out of the difference budget (`hd`).
lemma spin_price :
    Twins p d (followAt w z (rot f)) (followAt w b (rot g)) (w.P * M) (w.L * D) :=
  ((Lin.ax.twins (Bi.mat.twins' (t.jac (h.rates.ride bf) (h.nom.rates.ride bg)
      w.P_pos (by trop [])) h.B)).mono (one_mul _).le
    (by trop [t.nom.nonneg, hd])).congr
      (fun _ hs => h.ride_rot hf hs) (fun _ hs => h.nom.trial.ride_rot hg hs)

/-- Pay diffusion terms even on differences, saving factor `R⁻¹`.
Viscosity times even two powers of `P` is tiny on the nominal field;
on the difference we need viscosity times `L^2` small. -/
lemma diffusion_price :
    Paid p d (μ • followAt w z (rot f)) (w.R⁻¹ * D) ∧
    Paid p d (μ • followAt w z (rot (rot f))) (w.R⁻¹ * D) := by
  have t₁ := h.spin_price hf hg bf bg t hd
  have t₂ := h.spin_price hf.rot hg.rot (bf.rot w.L_pos) (bg.rot w.P_pos) t₁
    (by trop [t.nom.nonneg, hd])
  refine ⟨(t₁.left.scale μ).mono ?_, (t₂.left.scale μ).mono ?_⟩ <;>
    trop [t.nom.nonneg, hd, h.heat_size]

end

lemma diffusion_ω :
    Paid p .strong (μ • followAt w z (rot z.ω)) w.comparison ∧
    Paid p .strong (μ • followAt w z (rot (rot z.ω))) w.comparison := by
  simpa only [inv_mul_cancel_left₀ w.R_pos.ne'] using h.diffusion_price
    (h.ω.mono w.short_sub) (h.nom.ω.mono w.short_sub) h.rates.ω h.nom.rates.ω h.W (mul_one _).le

end Working

/-! ## Both comparisons improve -/

section

lemma Near.mono {i j : Pose} {A B : ℝ} (h : Near i j A) (ha : A ≤ B) : Near i j B :=
  ⟨h.F.mono ha, h.G.mono ha, h.W.mono ha, h.dW.mono ha⟩

variable [NearlyInternal.ColKernelTheory]

lemma Trial.source_eq (h : Trial w z b μ) :
    EqOn (lab w z).source (fun s x => imag (followAt w z (rot z.H) s x)) slit := by
  intro s hs
  funext x
  rw [Pose.source, dc_eq, h.trace hs, h.axial_A hs, neg_zero]
  change imag (_ + _) - _ = _
  rw [Lin.imag.add, add_sub_cancel_right]
  rfl

lemma Trial.force_eq (h : Trial w z b μ) :
    EqOn ((lab w z).force w) (-(w.j • μ • followAt w z (rot (rot z.ω)))) slit := by
  intro s hs
  funext x
  simp only [Pose.force, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, h.dW hs, smul_sub]
  abel

lemma Nominal.unforced (h : Nominal w b) : EqOn ((lab w b).force w) 0 slit := by
  simpa using h.trial.force_eq

namespace Working

variable (h : Working w z b μ p)
include h

lemma sources :
    Twins p .weak (lab w z).source (lab w b).source w.shearFee w.comparison :=
  ((Lin.imag.twins h.ambient).congr h.source_eq h.nom.trial.source_eq).weak

lemma forces : Twins p .weak ((lab w z).force w) ((lab w b).force w) 0 w.comparison :=
  (h.diffusion_ω.2.run w).neg.weak.single.congr h.force_eq h.nom.unforced

lemma tighten_reference : Delta p (lab w b) (ref w b) w.base :=
  Promote.improve (w := w) (b := b)
    ⟨h.nom, h.nom.trial.moves, h.nom.straight_moves,
     h.nom.near_straight.mono (by trop []), by trop [],
     Delta.refl _ _ (by trop []), h.reference,
     (h.sources.nom.sub (h.nom.source p).weak).mono (by trop []),
     (h.forces.nom.sub (h.nom.force p).weak).mono (by trop [])⟩

lemma tighten_gap : Delta p (lab w z) (lab w b) w.comparison :=
  Promote.improve (w := w) (b := b)
    ⟨h.nom, h.moves, h.nom.trial.moves,
     h.near.mono (by trop []), by trop [],
     h.reference_loose, h.gap, h.sources.diff, h.forces.diff⟩

end Working

end

/-! ## Fixing velocity via exterior probes -/

section

variable {D : ℝ}

lemma price_pi {f : 𝓡 → AsymptoticVector3} (hf : RegularOn f slit)
    (h : ∀ i, Price p .weak (fun s => f s i) D) :
    Price p .weak f D := by
  refine .of_cost hf (fun k hk => (pi_norm_le_iff_of_nonneg (h 0).nonneg).mpr (fun i => ?_))
  rw [← (Lin.index i).mode p k hf]
  exact (h i).cost hk

/-- Recover from gradient throughout a region, paying for its size. -/
lemma restore_velocity {u : Field3} (hf : Smooth slit u) (h : Paid p .weak (jac u) D)
    (ext : ∀ x, w.reach ≤ ‖x‖ → Price p .weak (u · x) (w.reach * D)) :
    Paid p .weak u (w.reach * D) := by
  refine ⟨hf, fun x => ?_⟩
  rcases le_total w.reach ‖x‖ with hx | hx
  · exact ext x hx
  let y := w.r ^ 20 • asymptoticUnitVec (0 : Fin 3)
  have hy : ‖y‖ = w.reach := by unfold y; trop []
  have k : Price p .weak (fun s => u s x - u s y) (w.reach * D) := by
    refine Price.chord hf.joint fun t _ => ?_
    exact ((Bi.mulVec.swap.price (Price.const _ .strong (x - y)) (h.price _)).mono
      (by trop [hx, hy, h.nonneg])).congr fun _ _ => (jac_apply ..).symm
  exact ((k.add (ext y hy.ge)).mono (max_le le_rfl le_rfl)).congr
    fun _ _ => (sub_add_cancel ..).symm

/-- For a fixed label `x`, pair a kernel based at its position with vorticity. -/
private def probe (w : Window) (z : Stage) (x : AsymptoticVector3)
    (ψ : AsymptoticVector3 → AsymptoticVector3) : Sheet3 𝓡 :=
  fun s y => ψ ((lab w z).Y s x - y) ⬝ᵥ z.ω (w.run s) y

lemma Paid.freeze {d} {f : Sheet3 Z} (h : Paid p d f D) (x) :
    Paid p d (fun s _ => f s x) D :=
  ⟨h.smooth.pull (.const _), fun _ => h.price x⟩

lemma Twins.freeze {d} {f g : Sheet3 Z} {M : ℝ} (h : Twins p d f g M D) (x) :
    Twins p d (fun s _ => f s x) (fun s _ => g s x) M D :=
  ⟨h.nom.freeze x, h.diff.freeze x⟩

private lemma arg_sub (i : Pose) (s x y) :
    i.Y s x - i.Y s y = x - y + (i.X s x - i.X s y) := by
  rw [i.position s x, i.position s y]
  abel

variable [NearlyInternal.ColKernelTheory]

private lemma probe_home (h : Trial w z b μ) (x ψ) :
    Home slit w.R (fun s => probe w z x ψ s ∘ (lab w z).Y s) := by
  intro s hs y hy
  change _ ⬝ᵥ (lab w z).W s y = _
  rw [h.W_home hs hy, dotProduct_zero]

namespace Working

variable (h : Working w z b μ p)
include h

private lemma probe_price {ψ : AsymptoticVector3 → AsymptoticVector3} (x)
    (hj : CSymbol (w.R ^ 19) ψ ((w.R ^ 19)⁻¹ ^ 2)) :
    Twins p .strong
      (fun s => probe w z x ψ s ∘ (lab w z).Y s)
      (fun s => probe w b x ψ s ∘ (lab w b).Y s)
      (w.R ^ 38)⁻¹ w.comparison := by
  have bnd : Band slit (w.R ^ 19)⁻¹ (fun _ => ψ) :=
    fun _ _ => ⟨(w.R ^ 19)⁻¹ ^ 2, by simpa only [inv_inv] using hj.jetNorm⟩
  have k := Paid.static p .strong hj.reg hj.norm
  have d := k.self.translate ((h.X.freeze x).sub h.X) bnd bnd
    (by trop []) (by trop []) ((RegularOn.const x).sub RegularOn.id)
  simp only [probe, Function.comp_def, arg_sub]
  exact (Bi.dot.twins d h.W).mono (by trop []) (by trop [])

private lemma component {x : AsymptoticVector3} (hx : w.reach ≤ ‖x‖) (i) :
    CostPair p (fun s => (lab w z).U s x i) (fun s => (lab w b).U s x i)
      (w.reach * w.base) (w.reach * w.comparison) := by
  obtain ⟨ψ, j, k⟩ := bs_test i (show 0 < w.R ^ 19 by trop [])
  have exterior {t ν} (ht : Trial w t b ν) ⦃s⦄ (hs : s ∈ slit) :
      (lab w t).U s x i = spaceIntegral (probe w t x ψ s) := by
    have hl := w.long_mem hs
    have far : w.R ^ 19 < ‖(lab w t).Y s x‖ := by
      rw [Pose.position]
      trop [hx, ht.moves.displacement hs x]
    change (t.H (w.run s) ((lab w t).Y s x) + selfVel t.ω _ _) i = _
    rw [ht.H_home hl ((show w.R ≤ w.R ^ 19 by trop []).trans_lt far), zero_add]
    exact k (ht.ω.slice hl) (ht.ω_home.compact hl) ((lab w t).Y s x)
      (fun y hy => ht.ω_home hl (by trop [far, hy]))
  exact ((h.pull_cost (f := probe w z x ψ) (g := probe w b x ψ)
    (h.probe_price x j) (probe_home h.toTrial ..) (probe_home h.nom.trial ..)
    w.R_pos.le).congr (exterior h.toTrial) (exterior h.nom.trial)).mono (by trop []) (by trop [])

/-- At exterior points, recover velocity prices by Biot–Savart probing. -/
lemma exterior {x : AsymptoticVector3} (hx : w.reach ≤ ‖x‖) :
    CostPair p ((lab w z).U · x) ((lab w b).U · x) (w.reach * w.base) (w.reach * w.comparison) :=
  ⟨price_pi (h.U.nom.smooth.timeReg x) (fun i => (h.component hx i).nom),
   price_pi (h.U.diff.smooth.timeReg x) (fun i => (h.component hx i).diff)⟩

end Working

end

/-! ## Closing the base bootstrap -/

section

variable {M : ℝ} [ModelVectorSpace Z Z₀]

lemma Paid.initial {f : Sheet3 Z} (hp : p.limit = 1) (hf : Smooth slit f)
    (h : Small slit f M) : Paid p .weak f M := by
  simpa only [hp, one_mul] using of_size hf h p

lemma Delta.grow {i j} (k : Delta p i j M) {c e} (hc : 1 ≤ c) (he : 1 ≤ e)
    (h : c ≤ e * p.limit) :
    Delta (p.reset hc) i j (e * M) :=
  ⟨k.F.grow hc he h, k.G.grow hc he h, k.W.grow hc he h⟩

/-- At the initial cap level, real slit estimates give even the strong prices
for those fields (F,W) whose time derivatives are controlled too. -/
lemma Near.initial {i j} (h : Near i j M) (hp : p.limit = 1)
    (hi : Moves w i) (hj : Moves w j) :
    Delta p i j M := by
  have g := Paid.initial hp (hi.G.sub hj.G) h.G
  refine ⟨Paid.of_dt (d := .weak) (hi.F.sub hj.F) h.F ?_, g,
    Paid.of_dt (d := .weak) (hi.W.sub hj.W) h.W ?_⟩
  · exact (g.run w).congr (dt_diff hi.F hj.F hi.dF hj.dF)
  · exact (Paid.initial hp (hi.W.dt.sub hj.W.dt) h.dW).congr (fun _ hs => dt_sub hi.W hj.W hs)

variable [NearlyInternal.ColKernelTheory]

private lemma Trial.start (h : Trial w z b μ) (hp : p.limit = 1) : Working w z b μ p :=
  have i := h.nom.trial.moves
  have d := h.ride_error (h.nom.velocity.smooth.mono w.short_sub)
    (h.nom.u_band.shrink w.short_sub) (h.nom.u_size.shrink w.short_sub)
    (h.u_error.shrink w.short_sub)
  ⟨h, (h.nom.near_straight.initial hp i h.nom.straight_moves).mono (by trop []),
    (h.near.initial hp h.moves i).mono (by trop []),
    (Paid.initial hp i.U i.tiny).mono (by trop []),
    (Paid.initial hp (h.moves.U.sub i.U) d).mono (by trop [])⟩

namespace Working

variable (h : Working w z b μ p)
include h

private lemma tighten_U :
    Twins p .weak (lab w z).U (lab w b).U (w.reach * w.base) (w.reach * w.comparison) := by
  have i := h.nom.trial.moves
  have j := h.nom.straight_moves
  have k : Paid p .weak (ref w b).U (w.reach * w.base) :=
    (h.nom.straight_U p).weak.mono (by trop [])
  have d := restore_velocity (w := w) (i.U.sub j.U)
    (h.tighten_reference.G.congr (fun _ hs => jac_sub i.U j.U hs))
    (fun x hx => ((h.exterior hx).nom.sub (k.price x)).mono (max_le le_rfl le_rfl))
  exact ⟨d.of_diff k le_rfl, restore_velocity (h.moves.U.sub i.U)
    (h.tighten_gap.G.congr (fun _ hs => jac_sub h.moves.U i.U hs))
    (fun _ hx => (h.exterior hx).diff)⟩

/-- Tighten the price estimates by a factor `R`, thus can grow cap by that factor. -/
private lemma advance {c} (hc : 1 ≤ c) (hg : c ≤ w.R * p.limit) :
    Working w z b μ (p.reset hc) :=
  have e := w.one_lt_R.le
  ⟨h.toTrial, h.tighten_reference.grow hc e hg, h.tighten_gap.grow hc e hg,
    h.tighten_U.nom.grow hc e hg, h.tighten_U.diff.grow hc e hg⟩

end Working

/-- Base bootstrap conclusions through all caps. -/
lemma Trial.working (h : Trial w z b μ) (p : Cap) : Working w z b μ p := by
  have climb (n : ℕ) : Working w z b μ (p.reset (one_le_pow₀ w.one_lt_R.le (n := n))) := by
    induction n with
    | zero => exact h.start (pow_zero _)
    | succ n ih => exact ih.advance _ (pow_succ' _ _).le
  obtain ⟨n, _, hn⟩ := exists_nat_pow_near p.limit_ge w.one_lt_R
  exact (climb n).advance p.limit_ge (hn.le.trans (pow_succ' _ _).le)

end

/-! ## Tangent response in labels -/

/-- Quaternionic potential in labels. -/
def Pulse.potential (x : Pulse) : Sheet3 Quat :=
  fun s y => (x.α s y, x.β s y)

/-- Tangent diffusion term. -/
def sink (w : Window) (z : Stage) (μ : 𝓡) : Field3 :=
  μ • followAt w z (rot (rot z.r))

local notation "φ" => Pulse.potential (pulse w z μ)

namespace Trial

variable [NearlyInternal.ColKernelTheory] (h : Trial w z b μ)
include h

lemma potential : Smooth slit φ := h.smooth_α.prod h.smooth_β

lemma potential_gradient {s} (hs : s ∈ slit) (x) :
    grad φ s x = stack (grad (pulse w z μ).α s x) (jac (pulse w z μ).β s x) :=
  grad_pair h.smooth_α h.smooth_β hs x

lemma potential_recoil :
    EqOn (followAt w z z.r) (recoil (lab w z).B φ) slit := by
  intro s hs
  funext x
  rw [recoil, h.potential_gradient hs, mm_stack, vmat_stack, h.axial_β hs]

-- Expose the small factors (departures from straight geometry, diffusion
-- viscosity) in both the Dirac mismatch and the forcing. These will allow
-- the price improvements for tangent fields below.
lemma potential_mismatch :
    EqOn (mismatch w b φ (pulse w z μ).q) (fun s x =>
      let D := ((lab w z).B - (ref w b).B) s x
      imag (Dᵀ *ᵥ (pulse w z μ).q s x) - symbol (mm (grad φ s x) D)) slit := by
  intro s hs
  funext x
  have eqn : symbol (mm (grad φ s x) ((lab w z).B s x)) =
      imag (((lab w z).B s x)ᵀ *ᵥ (pulse w z μ).q s x) := by
    rw [h.potential_gradient hs, mm_stack, symbol_stack, h.trace_β hs, h.dc hs, neg_zero]
    rfl
  simp only [Pi.sub_apply, Matrix.transpose_sub, Matrix.sub_mulVec, Lin.imag.sub,
    Bi.mm.sub_right, Lin.symbol.sub, eqn, sub_sub_sub_cancel_left]
  rfl

lemma response_offset :
    EqOn (followAt w z z.v - recoil (ref w b).B φ)
      (followAt w z z.h + recoil ((lab w z).B - (ref w b).B) φ) slit := by
  intro s hs
  change ((followAt w z z.h s + followAt w z z.r s) - _) = _
  rw [h.potential_recoil hs]
  funext x
  simp only [Pi.add_apply, Pi.sub_apply, recoil, Bi.mm.sub_right,
    ALin.vmat.sub, Lin.ax.sub, add_sub_assoc]

lemma potential_forcing :
    EqOn (forcing w b φ (pulse w z μ).q) (w.j • (fun s x =>
      let F := (lab w z).F s x
      let F' := (ref w b).F s x
      let W := (lab w z).W s x
      let W' := (ref w b).W s x
      let r := recoil (ref w b).B φ s x
      let e := followAt w z z.v s x - r
      Fᵀ *ᵥ ((e ⨯₃ W) - sink w z μ s x + (r ⨯₃ (W - W'))) +
        (F - F')ᵀ *ᵥ (r ⨯₃ W'))) slit := by
  intro s hs
  funext x
  simp only [forcing, Pi.smul_apply, Pi.sub_apply, h.dq hs, sink, ← smul_sub]
  congr 1
  simp only [Matrix.transpose_sub, Matrix.sub_mulVec, Bi.cross.sub_left, Bi.cross.sub_right,
    Matrix.mulVec_add, Matrix.mulVec_sub]
  abel

lemma potential_size : Small slit φ (w.L ^ 3) :=
  fun _ hs x => max_le (h.α_size hs x) (h.β_size hs x)

lemma gradient_size : Small slit (grad φ) (w.L ^ 3) := by
  intro s hs x
  rw [h.potential_gradient hs]
  refine (pi_norm_le_iff_of_nonneg (by trop [])).mpr fun i => max_le ?_ ?_
  · exact ((Lin.index i).small h.grad_α_size hs x).trans (by trop [])
  · exact (Lin.col i).small h.jac_β_size hs x

end Trial

/-! ## Pricing the linear response defects -/

local notation "φ₀" => Pulse.potential (pulse w b 0)

/-- Nominal tangent budget with slack `M`. -/
abbrev Window.credit (w : Window) (M : ℝ) := w.P ^ 10 * M

/-- Difference budget with same slack. -/
abbrev Window.limit (w : Window) (M : ℝ) := (w.P ^ 40 * w.E) * M

variable (w z b μ p) in
/-- Prices of the potential gradient and state in the tangent bootstrap. -/
structure Funded (M : ℝ) : Prop where
  potential : Twins p .weak (grad φ) (grad φ₀) (w.credit M) (w.limit M)
  charge : Twins p .weak (pulse w z μ).q (pulse w b 0).q (w.credit M) (w.limit M)

section

variable {d : Grade} {A C D N : ℝ}

lemma twins_recoil {B B₀ v v₀} (hb : Twins p .strong B B₀ C D)
    (h : Twins p d (grad v) (grad v₀) A N) :
    Twins p d (recoil B v) (recoil B₀ v₀) (C * A) (max (D * max A N) (C * N)) :=
  (Lin.ax.comp ALin.vmat.toLin).twins (Bi.mm.twins' h hb)

variable {f g : Sheet3 Z}

lemma Twins.offset {k} (h : Twins p d f g A D) (e : Paid p d (g - k) C) :
    Twins p d (f - k) (g - k) C D :=
  ⟨e, by rw [sub_sub_sub_cancel_right]; exact h.diff⟩

lemma Twins.run [ModelVectorSpace Z Z₀] (h : Twins p d f g A D) (w : Window) :
    Twins p d (w.j • f) (w.j • g) A D :=
  ⟨h.nom.run _, by rw [← smul_sub]; exact h.diff.run _⟩

end

namespace Working

variable [NearlyInternal.ColKernelTheory] (h : Working w z b μ p)
include h

lemma offset_B :
    Twins p .strong ((lab w z).B - (ref w b).B) ((lab w b).B - (ref w b).B)
      w.R⁻¹ (w.R * w.comparison) :=
  h.B.offset (h.reference_loose.B (h.nom.paced p) (by trop []))

lemma recoil_price {M} (hm : 1 ≤ M) (k : Funded w z b μ p M) :
    Twins p .weak (followAt w z z.r) (followAt w b b.r) (w.credit M) (w.limit M) :=
  ((twins_recoil h.B k.potential).mono (one_mul _).le (by trop [hm])).congr
    h.potential_recoil h.nom.trial.potential_recoil

lemma sink_price
    {A D d} (twin : Twins p d (followAt w z z.r) (followAt w b b.r) A D)
    (hd : w.R * w.comparison * A ≤ D) :
    Twins p d (sink w z μ) (sink w b 0) 0 (w.R⁻¹ * D) := by
  unfold sink
  rw [zero_smul]
  exact (h.diffusion_price h.r_smooth_short h.nom.trial.r_smooth_short
    h.rates.r h.nom.rates.r twin hd).2.single

-- Assume slack `R * M`; improve to `M`. First price residuals
-- against the system at the straight reference.
variable {M : ℝ} (hm : 1 ≤ M) (k : Funded w z b μ p (w.R * M))
include hm k

private lemma mismatch_price :
    Twins p .weak (mismatch w b φ (pulse w z μ).q) (mismatch w b φ₀ (pulse w b 0).q)
      (w.credit M) (w.limit M) :=
  (((Lin.imag.twins (Bi.mulVec.twins (Lin.tr.twins h.offset_B) k.charge)).sub
    (Lin.symbol.twins (Bi.mm.twins' k.potential h.offset_B))).mono
      (by trop [hm]) (by trop [hm])).congr h.potential_mismatch h.nom.trial.potential_mismatch

private lemma offset_price :
    Twins p .weak (followAt w z z.v - recoil (ref w b).B φ)
      (followAt w b b.v - recoil (ref w b).B φ₀) (w.credit M) (w.limit M) :=
  ((h.ambient_tangent.weak.add (twins_recoil h.offset_B k.potential)).mono
    (by trop [hm]) (by trop [hm])).congr h.response_offset h.nom.trial.response_offset

private lemma forcing_price :
    Twins p .weak (forcing w b φ (pulse w z μ).q) (forcing w b φ₀ (pulse w b 0).q)
      (w.credit M) (w.limit M) := by
  -- Price each term of `potential_forcing`.
  have f₁ := Bi.cross.twins' (h.offset_price hm k) h.W
  have f₂ := h.sink_price (h.recoil_price (by trop [hm]) k) (by trop [hm])
  have c := h.nom.paced p
  have r := twins_recoil c.B.self k.potential
  have f₃ := Bi.cross.twins' r (h.W.offset h.reference_loose.W)
  have first := Bi.mulVec.twins (Lin.tr.twins h.F) ((f₁.sub f₂).add f₃)
  have second := Bi.mulVec.twins (Lin.tr.twins (h.F.offset h.reference_loose.F))
    (Bi.cross.twins' r c.W.self)
  exact (((first.add second).run w).mono (by trop [hm]) (by trop [hm])).congr
    h.potential_forcing h.nom.trial.potential_forcing

/-- Both residuals affordable. Hence estimate with improved slack. -/
private lemma improve : Funded w z b μ p M := by
  have i := h.nom.trial
  obtain ⟨g, e⟩ := h.nom.response_pair h.potential i.potential h.smooth_q i.smooth_q
    h.potential_size i.potential_size (i.q_size.mono (by trop [hm]))
    (h.q_error.mono (by trop [hm])) (h.mismatch_price hm k) (h.forcing_price hm k)
  exact ⟨g, e⟩

end Working

lemma Paid.twin [ModelVectorSpace Z Z₀] {f g : Sheet3 Z} {d A} (h : Paid p d f A) (k : Paid p d g A) :
    Twins p d f g A A :=
  ⟨k, (h.sub k).mono (max_le le_rfl le_rfl)⟩

variable [NearlyInternal.ColKernelTheory]

/-- At this cap, reduce to slack one from a large but finite initial slack. -/
lemma Working.funded (h : Working w z b μ p) :
    Funded w z b μ p 1 := by
  have climb (n : ℕ) (k : Funded w z b μ p (w.R ^ n)) : Funded w z b μ p 1 := by
    induction n with
    | zero => rwa [pow_zero] at k
    | succ n ih =>
      rw [pow_succ'] at k
      exact ih (h.improve (one_le_pow₀ w.one_lt_R.le) k)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (p.limit * w.L ^ 3 * w.E⁻¹) w.one_lt_R
  have i := h.nom.trial
  have bp := p.limit_ge
  apply climb n
  exact ⟨((Paid.of_size h.potential.grad h.gradient_size p).twin
      (.of_size i.potential.grad i.gradient_size p)).mono (by trop [hn, bp]) (by trop [hn, bp]),
    ((Paid.of_size h.smooth_q h.q_size p).twin (.of_size i.smooth_q i.q_size p)).mono
      (by trop [hn, bp]) (by trop [hn, bp])⟩

end PressureFeedback.RankOneShear

end

end OAI.MathematicalPhysics.NavierStokes
