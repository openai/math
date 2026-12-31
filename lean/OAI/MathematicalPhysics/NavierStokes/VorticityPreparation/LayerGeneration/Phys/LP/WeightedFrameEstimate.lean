module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.LP.Energy
public import OAI.Analysis.IncompressibleFlow.Vorticity.Algebra


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LayerGeneration.Phys.LP

open Filter Set
open scoped Topology ContDiff FastVector

open scoped RealInnerProductSpace FastVorticity

variable {K : Type} [RCLike K]

abbrev Kind.Op (k : Kind) (K : Type) [RCLike K] := k.E K →L[K] k.E K

-- Cache instance paths in abstract lens arguments (`k` a variable). See Base.FastNormed.
namespace FastLens
variable (k : Kind)
fast_space K (k.E K)
cached_action high - 1 ℝ (k.E K)
fast_space K (k.Op K)
cached_action high - 1 ℝ (k.Op K)
end FastLens
open scoped FastLens

namespace Kind

variable (k : Kind)

/-- Infinitesimal stretching in transport of forms by a solenoidal field. -/
def stretch : Mat 3 3 K →L[K] k.Op K :=
  match k with
  | impulse => -transpCLM K
  | vorts => ContinuousLinearMap.id K (Mat 3 3 K)
  | scalar => 0

lemma lie_eq (v : R3 → V 3 K) (hv : coordDivergence v = 0) (f : R3 → k.E K) (x) :
    k.lie v f x = advect v f x - k.stretch (jacobian v x) (f x) := by
  cases k
  · change advect v f x + transp (jacobian v x) (f x) = _ - -(transp (jacobian v x) (f x))
    rw [sub_neg_eq_add]
  · change lieTwo v f x = advect v f x - jacobian v x (f x)
    rw [lieTwo, lieBracket, hv, Pi.zero_apply, zero_smul, add_zero, advect_eq_jacobian f]
  · change _ = advect v f x - 0; rw [sub_zero]; rfl

lemma norm_stretch (P : Mat 3 3 K) : ‖k.stretch P‖ ≤ ‖P‖ := by
  cases k
  · change ‖ - (transp P)‖ ≤ _
    simp
  · exact le_refl _
  · change ‖(0 : K →L[K] K)‖ ≤ _; simp

end Kind

section

/-! ## Regularity -/

variable {p : TierBudgets} {r : Arena} {s : Segment} {L : ℝ}

variable {a : Air K} {k : Kind} {u : Load K k} {χ : Field ℝ}

lemma Kind.bil_lie (k : Kind) : ∃ n ≤ 1, BUCBil K n 1 (k.lie (K := K)) := by
  cases k
  · exact ⟨1, le_rfl, BUCBil.lieOne⟩
  · exact ⟨1, le_rfl, BUCBil.lieTwo⟩
  · exact ⟨0, Nat.zero_le _, BUCBil.advect (E := K)⟩

private lemma rhs_reg (hL : 0 < L) {ν : ℝ → K} (hν : BRCOn ν s.I)
    {v : Field (V 3 K)} (hv : CxRPer 1 L v s.I)
    {f : Field (k.E K)} (hf : CxPer 2 L f s.I) :
    CxRPer 0 L (fun t x => ν t • coordLaplacian (f t) x - k.lie (v t) (f t) x) s.I := by
  have h := hf.cxRPer hL isCompact_Icc
  obtain ⟨n, hn, hn'⟩ := k.bil_lie (K := K)
  have hl := h.lin (l := 0) hL (.coordLaplacian K) (by decide)
  refine (hl.smul_time hν hL).sub ?_ hL
  exact hv.bil h hL hn' (by rw [zero_add]; exact_mod_cast hn) (by decide)

lemma Air.Good.brc (ha : a.Good p r s) : BRCOn a.ν s.I :=
  ⟨ha.regν, 1, fun t h => by
    payfund [ha.diff.1, ha.diff.2, ha.diffν t h,
      norm_le_norm_sub_add (a.ν t) ((a.σ ^ 2 : ℝ) : K), RCLike.norm_ofReal (K := K) (a.σ ^ 2)]⟩

lemma Air.Good.brc' (ha : a.Good p r s) : BRCOn a.ν' s.I :=
  ⟨ha.regν', _, ha.diffν'⟩

/-- Time derivative bounded apart from the indicated source. -/
structure LoadedRow (p : TierBudgets) (s : Segment) (L σ : ℝ)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f F : Field E) : Prop where
  reg : CxPer 2 L f s.I
  crude : σ ≠ 0 → Small p s f
  runs : ∃ g, Limited s g ∧ HasDtR f (g + F) s.I

variable {O I : Zone}

lemma Carries.rows (h : Carries p r s a O I χ u) :
    LoadedRow p s r.L a.σ u.f u.F ∧ LoadedRow p s r.L a.σ u.g u.G := by
  have hL := zero_lt_one.trans_le h.arena.lo
  have hf := rhs_reg hL h.air.brc h.air.regv h.cargo.regf
  have hg := rhs_reg hL h.air.brc h.air.regv h.cargo.regg
  have hc := rhs_reg hL h.air.brc' h.air.regv' h.cargo.regf
  refine ⟨⟨h.cargo.regf, h.cargo.smallf, _, limited hL hf, h.cargo.eqf⟩,
    ⟨h.cargo.regg, h.cargo.smallg, _, limited hL (hg.add hc hL), ?_⟩⟩
  have e := h.cargo.eqg
  unfold TransportEquation at e
  convert e using 1
  ext; dsimp; abel

/-! ## Taking the real drift -/

def drift (v : R3 → V 3 K) (x : R3) := reVec K (v x)

def mist (v : R3 → V 3 K) (x : R3) := v x - ofRealVec K (drift v x)

lemma drift_ok {v : R3 → V 3 K} (hv : SpatiallyPeriodic 1 L v) (h : coordDivergence v = 0) :
    SpatiallyPeriodic 1 L (drift v) ∧ coordDivergence (drift v) = 0 := by
  refine ⟨⟨(reVec K).contDiff.comp hv.smooth, fun i x => by unfold drift; rw [hv.per]⟩, ?_⟩
  funext x
  exact (coordDivergence_mapVec RCLike.reCLM (hv.smooth.differentiable one_ne_zero x)).trans
    (by rw [h]; simp)

lemma drift_err (a : Air K) (r : Arena) (t x) :
    ‖drift (a.v t) x - r.H t x‖ ≤ ‖a.err r t x‖ := by
  simpa [drift, Air.err] using norm_reVec_le (a.err r t x)

lemma mist_le (v : R3 → V 3 K) (x) : ‖mist v x‖ ≤ ‖imVec K (v x)‖ := by
  have hi := reVec_add_imVec (v x)
  unfold mist drift
  rw [sub_eq_of_eq_add' hi.symm, norm_smul, norm_ofRealVec]
  exact mul_le_of_le_one_left (norm_nonneg _) (by rw [RCLike.norm_I]; split <;> simp)

lemma Air.Good.jac_eq (ha : a.Good p r s) (hr : r.Good p s) {t} (ht : t ∈ s.I) (x) :
    jacobian (a.v t) x = jacobian (a.err r t) x + ofRealMat K (jacobian (r.H t) x) := by
  unfold Air.err
  rw [jacobian_op.sub ((ha.regv.slice t ht).smooth.differentiable one_ne_zero x)
    (show DifferentiableAt ℝ (fun y => ofRealVec K (r.H t y)) x from
      (ofRealVec K).differentiableAt.comp _
        ((hr.reg.slice t ht).smooth.differentiable (by decide) x)), jacobian_ofRealVec]
  abel

/-- Contribution after taking real drift as the advection.
For main terms use residual imaginary wind `b`; in couplings take `b=v`. -/
def Kind.column (k : Kind) (ν : K) (v b : R3 → V 3 K) (f : R3 → k.E K) (x : R3) :=
  ν • coordLaplacian f x - advect b f x + k.stretch (jacobian v x) (f x)

lemma column_drift {f F : Field (k.E K)} (ha : a.Good p r s)
    (h : TransportEquation k.lie a.ν a.v F f s.I) {t} (ht : t ∈ Ico s.a s.b) (x) :
    sweep f t x 1 (drift (a.v t) x) =
      k.column (a.ν t) (a.v t) (mist (a.v t)) (f t) x + F t x := by
  unfold TransportEquation at h
  rw [swept h ht]
  unfold Kind.column mist
  rw [advect_sub_left, advect_ofRealVec, k.lie_eq _ (ha.divv _ (Ico_subset_Icc_self ht))]
  abel

lemma Carries.column_g (h : Carries p r s a O I χ u) {t} (ht : t ∈ Ico s.a s.b) (x) :
    sweep u.g t x 1 (drift (a.v t) x) =
      k.column (a.ν t) (a.v t) (mist (a.v t)) (u.g t) x +
      k.column (a.ν' t) (a.v' t) (a.v' t) (u.f t) x + u.G t x := by
  rw [column_drift h.air h.cargo.eqg ht,
    k.lie_eq _ (h.air.divv' _ (Ico_subset_Icc_self ht))]
  unfold Kind.column
  abel

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure First (f : R3 → E) (x : R3) (a : ℝ) : Prop where
  norm : ‖f x‖ ≤ a
  grad (i) : ‖partialDeriv i f x‖ ≤ a

lemma first {f : R3 → E} (hf : SpatiallyPeriodic 1 L f) (hL : 0 < L) {a} (h : bcNorm 1 f ≤ a) (x) :
    First f x a := by
  have hf' : SpatiallyPeriodic (1 : ℕ) L f := hf
  refine ⟨(hf'.norm_le hL _).trans h, fun i => (norm_partialDeriv_le i).trans (le_trans ?_ h)⟩
  simpa using (hf'.jetOn hL x (mem_univ _)).fderiv_le one_pos le_rfl

lemma Small.first {f : Field E} (hf : Small p s f) (hr : CxPer 1 L f s.I) (hL : 0 < L)
    {t} (ht : t ∈ s.I) (x) : First (f t) x (p.bond 155000) :=
  LP.first (hr.slice _ ht) hL (hf t ht) x

end

/-! ## The lens estimate -/

open Energy

variable {p : TierBudgets} {r : Arena} {s : Segment} {a : Air K}
  {χ : Field ℝ} {k : Kind} {u : Load K k} {M : Field (k.Op K)}

namespace Lens

variable (p a χ)

/-- Favourable pointwise lens. It damps the entire stretching strain;
its derivative is small relative to the lens (plus an ultra-small
additive error), in diffusive units, with a cash gain. -/
structure Clears (M : Field (k.Op K)) (t : ℝ) (x : R3) : Prop where
  shut : ¬0 < χ t x → M t x = 0
  grad (i) (y) :
    ‖partialDeriv i (M t) x y‖ * (a.σ * p.tierBudget 158500) ≤
      1e-20 * ‖M t x y‖ + (p.bond 156900)⁻¹ * ‖y‖
  damp (y) :
    ⟪M t x y,
      sweep M t x 1 (drift (a.v t) x) y + M t x (k.stretch (jacobian (a.v t) x) y)⟫ ≤
        1e-20 * ‖M t x y‖ ^ 2
  strain' (y) :
    ‖M t x (k.stretch (jacobian (a.v' t) x) y)‖ ≤ 1e-20 * ‖M t x y‖
  crude : a.σ ≠ 0 → First (M t) x (p.bond 157050)

variable {p a χ}

def image (M : Field (k.Op K)) (f : Field (k.E K)) : Field (k.E K) :=
  fun t x => M t x (f t x)

private def act : k.Op K →L[ℝ] k.E K →L[ℝ] k.E K :=
  ContinuousLinearMap.restrictScalarsL K _ _ ℝ ℝ

lemma sweep_image {f : Field (k.E K)} {t x} (hM : Reads M t x) (hf : Reads f t x) (c v) :
    sweep (image M f) t x c v = (sweep M t x c v) (f t x) + M t x (sweep f t x c v) :=
  sweep_bilin hM hf act c v

/-- Factor viscosity ν = σ² d with d cash-close to target c. -/
lemma diff_factor {σ : ℝ} {c ν : K}
    (h : ‖ν - (σ ^ 2) • c‖ ≤ σ ^ 2 / p.tierBudget 159000) :
    ∃ d : K, ν = σ • σ • d ∧ ‖d - c‖ ≤ (p.tierBudget 159000)⁻¹ := by
  by_cases hz : σ = 0
  · subst σ
    simp at h
    exact ⟨c, by simp [h], by rw [sub_self]; payfund []⟩
  let z := (σ ^ 2)⁻¹ • (ν - (σ ^ 2) • c)
  refine ⟨z + c, ?_, ?_⟩
  · unfold z
    rw [smul_smul, ← sq, smul_add, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hz),
      one_smul, sub_add_cancel]
  · rw [add_sub_cancel_right]
    unfold z
    payfund [sq_pos_of_ne_zero hz, h]

/-- Heat current. Puts lens *outside* the gradient. -/
private def flux (σ : ℝ) (d : K) (m : R3 → k.Op K) (f : R3 → k.E K)
    (i : Fin 3) (x : R3) :=
  σ • d • (m x) (partialDeriv i f x)

private lemma per_flux {L} {m : R3 → k.Op K} {f : R3 → k.E K}
    (hL : 0 < L) (hm : SpatiallyPeriodic 1 L m) (hf : SpatiallyPeriodic 2 L f) (σ d i) :
    SpatiallyPeriodic 1 L (flux σ d m f i) :=
  ((hm.bil0 (hf.lin hL (.partialDeriv ℝ i) (by decide)) hL (.bilin act)).smul d).smul σ

private def source (m : k.Op K) (v : R3 → V 3 K) (x : R3) (y : k.E K) :=
  m (k.stretch (jacobian v x) y)

private def outflow (σ : ℝ) (J : Fin 3 → R3 → k.E K) (x : R3) :=
  ∑ i, σ • partialDeriv i (J i) x

/-- Lens of the column contribution, minus current divergence
and stretching: only first derivatives and residual wind remain. -/
private lemma transfer {m : R3 → k.Op K} {f : R3 → k.E K} {x σ} {ν d : K}
    (hm : DifferentiableAt ℝ m x) (hf : ∀ i, DifferentiableAt ℝ (partialDeriv i f) x)
    (he : ν = σ • σ • d) (v b) :
    m x (k.column ν v b f x) - outflow σ (flux σ d m f) x -
      source (m x) v x (f x) =
      -(∑ i, ν • partialDeriv i m x (partialDeriv i f x)) -
        ∑ i, (b x i) • m x (partialDeriv i f x) := by
  have hj (i) :
      σ • partialDeriv i (flux σ d m f i) x =
        ν • partialDeriv i m x (partialDeriv i f x) +
          ν • m x (partialDeriv i (partialDeriv i f) x) := by
    unfold flux
    rw [← smul_add, he, smul_assoc, smul_assoc, partialDeriv_const_smul, partialDeriv_const_smul,
      partialDeriv_clm_eval i hm (hf i)]
  unfold Kind.column source coordLaplacian advect outflow
  simp_rw [hj, map_add, map_sub, map_smul, map_sum, map_smul, Finset.sum_add_distrib,
    ← Finset.smul_sum]
  abel

variable {f : Field (k.E K)} {t : ℝ} {x : R3} {A : ℝ}

/-- Snapshot of one row with amplitude bound (in particular,
both M f and σ ∂(M f) bounded by A). -/
structure Reading (p : TierBudgets) (a : Air K) (χ : Field ℝ)
    (M : Field (k.Op K)) (f : Field (k.E K)) (t : ℝ) (x : R3) (A : ℝ) : Prop where
  hσ : a.σ ∈ Icc 0 p.V⁻¹
  wide : 1 ≤ A
  clear : Clears p a χ M t x
  amp : Amplitude a.σ (image M f) t x A
  hM : Reads M t x
  hf : Reads f t x
  higher (i) : DifferentiableAt ℝ (partialDeriv i (f t)) x
  small : a.σ ≠ 0 → First (f t) x (p.bond 155000)

namespace Reading

variable (h : Reading p a χ M f t x A)
include h

private lemma value : ‖M t x (f t x)‖ ≤ A := h.amp.field

private lemma edge (i) :
    ‖partialDeriv i (M t) x (f t x)‖ * (a.σ * p.tierBudget 158500) ≤
      1e-19 * A := by
  by_cases wet : a.σ ≠ 0
  · payfund [h.clear.grad i (f t x), h.value, (h.small wet).norm, h.wide]
  · push Not at wet; payfund [wet, h.wide]

private lemma bridge (i) :
    a.σ * ‖M t x (partialDeriv i (f t) x)‖ ≤ 4 * A := by
  have he : a.σ • M t x (partialDeriv i (f t) x) =
      a.σ • partialDeriv i (image M f t) x - a.σ • partialDeriv i (M t) x (f t x) := by
    unfold image
    rw [partialDeriv_clm_eval i h.hM.space h.hf.space, smul_add, add_sub_cancel_left]
  rw [← Real.norm_of_nonneg h.hσ.1, ← norm_smul, he]
  payfund [h.amp.grad i, h.edge i, h.hσ.1, h.wide]

private lemma flux_error {d c : K} (hc : ‖c‖ ≤ 1)
    (hd : ‖d - c‖ ≤ (p.tierBudget 159000)⁻¹) (i) :
    ‖flux a.σ d (M t) (f t) i x - c • (a.σ • partialDeriv i (image M f t) x)‖ ≤
      (p.tierBudget 158100)⁻¹ * A := by
  unfold flux image
  rw [smul_comm _ d, partialDeriv_clm_eval i h.hM.space h.hf.space, smul_add, smul_add,
    sub_add_eq_sub_sub_swap, ← sub_smul]
  payfund [hc, hd, h.hσ.1, h.edge i, h.bridge i, h.wide]

/-- Estimate the transfer remainder. Even in Euler this works:
no crude bounds, but σ and winds in the zone are zero. -/
private lemma heat_error {d c ν : K} (hc : ‖c‖ ≤ 1)
    (hd : ‖d - c‖ ≤ (p.tierBudget 159000)⁻¹)
    (he : ν = a.σ • a.σ • d) (v b)
    (hb : 0 < χ t x → ‖b x‖ ≤ a.σ / p.tierBudget 0) :
    ‖M t x (k.column ν v b (f t) x) - outflow a.σ (flux a.σ d (M t) (f t)) x -
      source (M t x) v x (f t x)‖ ≤ 1e-20 * A := by
  rw [transfer h.hM.space h.higher he]
  have hs := h.hσ.1
  have hu := h.hσ.2
  have hv : ‖ν‖ ≤ 4 * a.σ ^ 2 := by
    rw [he]
    payfund [hs, hc, hd, norm_le_norm_sub_add d c]
  have herr (i) : ‖ν • partialDeriv i (M t) x
    (partialDeriv i (f t) x)‖ ≤ (p.tierBudget 100)⁻¹ * A := by
    by_cases wet : a.σ ≠ 0
    · payfund [h.clear.grad i (partialDeriv i (f t) x),
        h.bridge i, (h.small wet).grad i, hs, hu, hv, h.wide]
    · push Not at wet; payfund [wet, h.wide, hv]
  have herr' (i) : ‖(b x i) • M t x (partialDeriv i (f t) x)‖ ≤ (p.tierBudget 0)⁻¹ * 8 * A := by
    by_cases hx : 0 < χ t x
    · payfund [hb hx, h.bridge i, PiLp.norm_apply_le (b x) i, hs, h.wide]
    · rw [h.clear.shut hx, zero_apply, smul_zero, norm_zero]
      payfund [h.wide]
  have h₁ := norm_sum_le_of_le Finset.univ (fun i _ => herr i)
  have h₂ := norm_sum_le_of_le Finset.univ (fun i _ => herr' i)
  simp [Finset.sum_const] at h₁ h₂
  payfund [h₁, h₂, h.wide]

omit h in
private lemma collect {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u H X J Y S : E}
    (ha : 1 ≤ A) (hu : ‖u‖ ≤ A)
    (hd : ⟪u, H + S⟫ ≤ 1e-20 * ‖u‖ ^ 2)
    (hX : ‖X - J - Y‖ ≤ 1e-15 * A)
    (hY : ‖Y - S‖ ≤ 1e-20 * A) :
    ⟪u, H + X - J⟫ ≤ 1e-12 * A ^ 2 := by
  rw [show H + X - J = H + S + ((X - J - Y) + (Y - S)) by abel, inner_add_right]
  refine (add_le_add hd (real_inner_le_norm _ _)).trans ?_
  pay [ha, hu, hX, hY]

/-- One row, with possible coupling via extra flux and net source. -/
private lemma budget {d : K} (hd : ‖d - 1‖ ≤ (p.tierBudget 159000)⁻¹)
    (he : a.ν t = a.σ • a.σ • d)
    (hb : 0 < χ t x → ‖mist (a.v t) x‖ ≤ a.σ / p.tierBudget 0)
    {J : Fin 3 → R3 → k.E K}
    (hJ : ∀ i, ‖J i x - flux a.σ d (M t) (f t) i x‖ ≤ (p.tierBudget 158100)⁻¹ * A)
    (hextra : ‖M t x (sweep f t x 1 (drift (a.v t) x)) - outflow a.σ J x -
      (M t x (k.column (a.ν t) (a.v t) (mist (a.v t)) (f t) x) -
        outflow a.σ (flux a.σ d (M t) (f t)) x)‖ ≤ 1e-15 * A) :
    Budget (bankRoom p 157200) a.σ (image M f) J t x (drift (a.v t) x) A := by
  have h₁ : ‖(1 : K)‖ ≤ 1 := by simp
  constructor
  · intro i
    have hf := h.flux_error h₁ hd i
    rw [one_smul] at hf
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add (hJ i) hf).trans ?_)
    change _ ≤ (8e6 * p.tierBudget 157200)⁻¹ ^ 5 * A
    payfund [h.wide]
  · rw [sweep_image h.hM h.hf]
    exact collect h.wide h.value (h.clear.damp _) hextra
      (h.heat_error h₁ hd he _ _ hb)

/-- The off-diagonal column, viewed in the lens: current
divergence plus tiny source (stretching itself now perturbative). -/
private lemma secondary {d : K} (hd : ‖d - 0‖ ≤ (p.tierBudget 159000)⁻¹)
    (he : a.ν' t = a.σ • a.σ • d)
    (hb : 0 < χ t x → ‖a.v' t x‖ ≤ a.σ / p.tierBudget 0) :
    ‖M t x (k.column (a.ν' t) (a.v' t) (a.v' t) (f t) x) -
      outflow a.σ (flux a.σ d (M t) (f t)) x‖ ≤ 1e-18 * A := by
  have h₁ := h.heat_error (by simp) hd he (a.v' t) _ hb
  have h₂ : ‖source (M t x) (a.v' t) x (f t x)‖ ≤ 1e-20 * A :=
    (h.clear.strain' _).trans (by pay [h.value, h.wide])
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add h₁ h₂).trans ?_)
  pay [h.wide]

end Reading

/-! ## Assembly -/

structure Valid (p : TierBudgets) (r : Arena) (s : Segment) (a : Air K) (χ : Field ℝ)
    (M : Field (k.Op K)) : Prop where
  track : Track s r.L M
  clears : ∀ t ∈ Ico s.a s.b, ∀ x, Clears p a χ M t x

variable {O I : Zone} {F : Field (k.E K)}
variable (h : Carries p r s a O I χ u) (hm : Valid p r s a χ M)

private lemma read (hf : LoadedRow p s r.L a.σ f F) (ht : t ∈ Ico s.a s.b) (x : R3) : Reads f t x :=
  have ⟨_, _, hd⟩ := hf.runs
  ⟨(hf.reg.slice _ (Ico_subset_Icc_self ht)).smooth.differentiable (by decide) x,
    ((hd x).right ht).differentiableWithinAt⟩

/-- We don't require the actual source to be bounded; boundedness
in the lens is enough for track regularity. -/
private lemma via {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {L σ : ℝ}
    {f F : Field E} {m : Field (E →L[ℝ] E)}
    (hL : 0 < L) (hm : Track s L m) (hf : LoadedRow p s L σ f F)
    (hF : Limited s (fun t x => m t x (F t x))) :
    Track s L (fun t x => m t x (f t x)) := by
  obtain ⟨g, bg, hd⟩ := hf.runs
  obtain ⟨_, bm', hm'⟩ := hm.evolves
  have bf := limited hL ((hf.reg.of_le (by decide)).cxRPer hL isCompact_Icc)
  have bm := limited hL ((hm.reg.of_le zero_le_one).cxRPer hL isCompact_Icc)
  have im := hm.reg.bil0 (hf.reg.of_le (by decide)) hL (.bilin (.id ℝ (E →L[ℝ] E)))
  refine ⟨im, _, (bm'.app bf).add ((bm.app bg).add hF),
    fun x => ⟨im.continuousOn_apply x, fun t ht => ?_⟩⟩
  dsimp only [Pi.add_apply]
  rw [← map_add]
  exact ((hm' x).deriv _ ht).clm_apply ((hd x).deriv _ ht)

include h hm

private lemma admitted (hf : LoadedRow p s r.L a.σ f F)
    (hF : ∀ t ∈ s.I, ∀ x, ‖image M F t x‖ ≤ 1e-20)
    (hi : ∀ x, ‖image M f s.a x‖ ≤ 1 / 8) :
    Admitted (bankRoom p 157200) s r.L a.σ (image M f) := by
  have hL := zero_lt_one.trans_le h.arena.lo
  have ff := hf.reg.of_le (show 1 ≤ _ by decide)
  refine ⟨via hL (hm.track.map hL act) hf ⟨_, fun _ ht => hF _ (Ico_subset_Icc_self ht)⟩,
    hi, fun wet t ht x i => ?_⟩
  unfold image
  rw [partialDeriv_clm_eval i (hm.track.read ht x).space (read hf ht x).space]
  have hf' := (hf.crude wet).first ff hL (Ico_subset_Icc_self ht) x
  have hc := (hm.clears t ht x).crude wet
  change _ ≤ p.bond 157200
  payfund [hf'.norm, hf'.grad i, hc.norm, hc.grad i]

private lemma reading (hf : LoadedRow p s r.L a.σ f F)
    (ht : t ∈ Ico s.a s.b) (ha : 1 ≤ A) (hu : Amplitude a.σ (image M f) t x A) :
    Reading p a χ M f t x A := by
  have hL := zero_lt_one.trans_le h.arena.lo
  have ht' := Ico_subset_Icc_self ht
  refine ⟨h.air.diff, ha, hm.clears _ ht x, hu, hm.track.read ht x, read hf ht x, fun i => ?_,
    fun wet => (hf.crude wet).first (hf.reg.of_le (by decide)) hL ht' x⟩
  have hp := (hf.reg.slice t ht').lin (l := 1) hL (.partialDeriv ℝ i) (by decide)
  exact hp.smooth.differentiable one_ne_zero _

omit h hm in
private lemma outflow_add {L} {J K' : Fin 3 → R3 → k.E K}
    (hJ : ∀ i, SpatiallyPeriodic 1 L (J i)) (hK : ∀ i, SpatiallyPeriodic 1 L (K' i)) (σ) (x) :
    outflow σ (fun i y => J i y + K' i y) x = outflow σ J x + outflow σ K' x := by
  unfold outflow
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [partialDeriv_add i ((hJ i).smooth.differentiable one_ne_zero x)
    ((hK i).smooth.differentiable one_ne_zero x), smul_add]

/-- Pointwise energy and flux estimates for the lensed pair. -/
private lemma snapshot (ht : t ∈ Ico s.a s.b)
    (hh : ∀ x, ‖image M u.F t x‖ ≤ 1e-20 ∧ ‖image M u.G t x‖ ≤ 1e-20) :
    BudgetPair (bankRoom p 157200) r.L a.σ (image M u.f) (image M u.g) t := by
  have hL := zero_lt_one.trans_le h.arena.lo
  have ht' := Ico_subset_Icc_self ht
  obtain ⟨d, he, hd⟩ := diff_factor (p := p) (σ := a.σ) (ν := a.ν t) (c := 1)
    (by rw [RCLike.real_smul_eq_coe_mul, mul_one]; exact h.air.diffν t ht')
  obtain ⟨d', he', hd'⟩ := diff_factor (p := p) (σ := a.σ) (ν := a.ν' t) (c := 0)
    (by rw [smul_zero, sub_zero]; exact h.air.diffν' t ht')
  obtain ⟨hv, hz⟩ := drift_ok (h.air.regv.slice t ht') (h.air.divv t ht')
  have hmt := hm.track.reg.slice t ht'
  have hJ := per_flux hL hmt (h.cargo.regf.slice t ht') a.σ d
  have hJ' := per_flux hL hmt (h.cargo.regf.slice t ht') a.σ d'
  have hK := per_flux hL hmt (h.cargo.regg.slice t ht') a.σ d
  refine ⟨_, _, _, hv, hz, hJ, (fun i => (hK i).add (hJ' i)), ?_⟩
  intro x A ha hf hg
  have hb : 0 < χ t x → ‖mist (a.v t) x‖ ≤ a.σ / p.tierBudget 0 :=
    fun hx => (mist_le ..).trans (h.shelter.quiet t ht' x hx).1
  have hf' := reading h hm h.rows.1 ht ha hf
  have hg' := reading h hm h.rows.2 ht ha hg
  constructor
  · refine hf'.budget hd he hb (fun i => ?_) ?_
    · rw [sub_self]; payfund [ha]
    · rw [column_drift h.air h.cargo.eqf ht, map_add, sub_sub_sub_cancel_right,
        add_sub_cancel_left]
      exact (hh x).1.trans (by pay [ha])
  · refine hg'.budget hd he hb (fun i => ?_) ?_
    · have hj := hf'.flux_error (by simp) hd' i
      simpa using hj
    · rw [h.column_g ht, map_add, map_add, outflow_add hK hJ']
      have hb' := hf'.secondary hd' he' (fun hx => (h.shelter.quiet t ht' x hx).2)
      rw [show ∀ A B C D E : k.E K, A + B + C - (D + E) - (A - D) = B - E + C from by intros; abel]
      exact (norm_add_le _ _).trans ((add_le_add hb' (hh x).2).trans (by pay [ha]))

/-- Propagation with any valid weighted frame. -/
lemma law (hi : ∀ x, ‖image M u.f s.a x‖ ≤ 1 / 8 ∧ ‖image M u.g s.a x‖ ≤ 1 / 8)
    (hh : ∀ t ∈ s.I, ∀ x, ‖image M u.F t x‖ ≤ 1e-20 ∧ ‖image M u.G t x‖ ≤ 1e-20) :
    ∀ t ∈ s.I, ∀ x, ‖image M u.f t x‖ ≤ 1 ∧ ‖image M u.g t x‖ ≤ 1 := by
  refine pair_bound h.segment ?_
    (admitted h hm h.rows.1 (fun t ht x => (hh _ ht x).1) fun x => (hi x).1)
    (admitted h hm h.rows.2 (fun t ht x => (hh _ ht x).2) fun x => (hi x).2)
    (fun t ht => snapshot h hm ht (hh _ (Ico_subset_Icc_self ht)))
  change r.L ∈ Icc (p.bond 157200)⁻¹ (p.bond 157200)
  constructor <;> payfund [h.arena.lo, h.arena.hi]

end Lens
end VorticityPreparation.LayerGeneration.Phys.LP

end

end OAI.MathematicalPhysics.NavierStokes
