module

public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.ExternalRay
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.MeshCosts
import all OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.MeanCost

/-!
Square frame adapted to diagonal integral on the Places circle.
Using and adapting Tail (Corner, Study, JointSamples, SplitBill,...),
*Arithmetic estimates* and Zilber–Pink,  One-sided radial assumption.
The length of the external edge controls the shifted seed profile;
no need to assume the lengths actually match.
-/

@[expose] public noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Exterior
open OAI.Analysis.Harmonic

open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds DiagramBounds VolumeComparison
open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit CAT MeasureTheory Filter
open scoped Alphabet unitInterval

private lemma corner {X : Type*} [MetricSpace X] [Space X]
    (o e p u : X) (t : I) (b : X) {δ : ℝ} (h : 0 ≤ δ)
    (he : e = chord o b t)
    (hb : dist p b ^ 2 = dist p e ^ 2 + dist e b ^ 2)
    (a : dist p u ^ 2 ≤ dist o e ^ 2 + δ)
    (c : dist o u ^ 2 ≤ dist o e ^ 2 + δ)
    (g : dist p e ^ 2 ≤ dist o e ^ 2 + δ) :
    dist p (chord u b t) ^ 2 ≤
      (t : ℝ) ^ 2 * dist o e ^ 2 +
      (1 - (t : ℝ)) * (2 * dist o e ^ 2 - dist e u ^ 2) + 2 * δ := by
  -- adapting Corner.recover
  have i := cn u b t p
  have j := cn o b t u
  rw [hb] at i
  rw [← he, dist_comm u e, dist_comm u o] at j
  subst e
  rw [dist_comm o (chord ..), dist_chord_left] at c g a ⊢
  rw [dist_chord_right] at i
  have t' := unitInterval.one_minus_nonneg t
  have t2 : 0 ≤ 2 - (t : ℝ) := by linarith only [t']
  have t0 := t.2.1
  linear_combination i + (1 - (t : ℝ)) * (j + a) + (1 - (t : ℝ))^2 * c + (t : ℝ) * g
    + (t : ℝ) * δ * t2

variable [Digit] [OriginalSpaceLaws] {F : ThermalInput} [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]
    {r : F.SynchronizedShift F.A} (s : Study r)

structure RadialNormalization (δ : ℝ) (b : Study.Cast r) (θ : Torus) : Prop where
  radial : s.radial b θ ≤ s.amp b.n + δ
  shift : ∃ g : s.lab b.n ⇝ s.lab b.n,
    s.moved b.n θ = run g (s.edge b.n) ∧
    dist (s.peak b θ) (run g (s.peak b θ)) ≤ δ * uMac F.k b.n ∧
    dist (s.o b.n) (run g (s.o b.n)) ≤ δ * uMac F.k b.n

def blur (A δ : ℝ) := (4*A + 4*δ)*δ

lemma RadialNormalization.score {δ A} (hk : 1 < F.k) (j : 0 ≤ s.J) (j' : 0 ≤ s.J')
    (d : 0 ≤ δ) {b θ} (p : RadialNormalization s δ b θ) (amp : s.amp b.n ≤ A)
    {t : I} (ht : 0 < (t : ℝ)) :
    s.fee b θ t ^ 2 ≤ ((t : ℝ)*s.amp b.n)^2 +
      (1 - (t : ℝ)) * gap (s.amp b.n) (s.diag b.n) θ + 2*blur A δ := by
  let m := uMac F.k b.n
  have mp : 0 < m := uMac_pos hk _
  obtain ⟨g,rw_move,dp,d0⟩ := p.shift
  have a0 := s.amp_nonneg hk b.n
  have sm : dist (s.o b.n) (s.edge b.n) = s.amp b.n * m :=
    (div_eq_iff mp.ne').mp (s.amp_eq _).symm
  have sq {x y : AuxiliaryCompletion F.C F.Bin (s.lab b.n)}
      (h : dist x y ≤ (s.amp b.n + 2 * δ) * m) :
      dist x y ^ 2 ≤ dist (s.o b.n) (s.edge b.n)^2 + blur A δ * m^2 := by
    apply (pow_le_pow_left₀ dist_nonneg h 2).trans
    rw [sm, mul_pow, mul_pow, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    unfold blur
    linarith only [mul_le_mul_of_nonneg_right amp d]
  have rad := p.radial
  rw [s.radial_eq, div_le_iff₀ mp] at rad

  have dm := mul_nonneg d mp.le
  have score := corner (s.o b.n) (s.edge b.n) (s.peak b θ) (s.moved b.n θ)
    t _ (δ := blur A δ * m^2)
    (by have := a0.trans amp; unfold blur; positivity)
    (s.shorten b.n j j' t ht) (s.throw_sq ..)
    (sq (by
      rw [rw_move]
      apply (dist_triangle _ (run g (s.peak b θ)) _).trans
      rw [(isometry_run g).dist_eq]
      linarith only [dp,rad]))
    (sq (by
      rw [rw_move]
      apply (dist_triangle _ (run g (s.o b.n)) _).trans
      rw [(isometry_run g).dist_eq, sm]
      linarith only [d0,dm]))
    (sq (by linarith only [rad,dm]))
  rw [Study.fee,gap,s.recoup_eq,s.diag_eq,s.amp_eq]
  unfold m at score mp
  field_simp
  linarith only [score]

structure PositiveSlice (A δ : ℝ) : Prop where
  j : 0 ≤ s.J
  j' : 0 ≤ s.J'
  amp (n) : s.amp n ≤ A
  pose (θ) : ∀ᶠ b in r.season.L, RadialNormalization s δ b θ
  low (n x) : 2 * s.amp n ^ 2 ≤
    (∫ w, s.diag n (pair x w) ^ 2 ∂OAI.Analysis.Harmonic.circleMeasure) + δ
  cont (n) : Continuous (s.diag n)
  even (ε : ℝ) (pos : 0 < ε) :
    ∃ d > 0, ∀ n θ θ', dist θ θ' ≤ d → |s.diag n θ ^ 2 - s.diag n θ' ^ 2| ≤ ε

variable {A δ : ℝ} {s}

lemma PositiveSlice.mean (h : PositiveSlice s A δ) (n) :
    ∫ θ, gap (s.amp n) (s.diag n) θ ∂hue Bool ≤ δ := by
  apply slices (continuous_gap (h.cont n))
  intro x
  have c : Continuous (pair x) :=
    continuous_pair.comp (continuous_const.prodMk continuous_id')
  simp_rw [gap]
  have f : Continuous (fun w => s.diag n (pair x w) ^ 2) := ((h.cont n).comp c).pow _
  rw [integral_sub (integrable_const _) (ci f),
    integral_const, probReal_univ, one_smul]
  exact sub_le_iff_le_add'.mpr (h.low n x)

lemma PositiveSlice.tip (h : PositiveSlice s A δ) (hk : 1 < F.k)
    (d : 0 < δ) {t : I} (ht : 0 < (t : ℝ)) {τ : ℝ} (t0 : 0 ≤ τ)
    (room : ((t : ℝ)*A)^2 + 2*δ + 2*blur A δ ≤ τ^2) :
    Tip r.season.L (fun b θ => s.fee b θ t) 0 τ := by
  obtain ⟨u,up,fine⟩ := h.even δ d
  refine ⟨u, up, fun m net q near => ?_⟩
  filter_upwards [(eventually_all_finset m).mpr (fun z _ => h.pose z)] with b p
  let g := gap (s.amp b.n) (s.diag b.n)
  let c := ((t : ℝ)*s.amp b.n)^2 + 2*blur A δ
  let f θ := c + (1 - (t : ℝ)) * (g θ + δ)
  have ig : Integrable g (hue Bool) := ci (continuous_gap (h.cont _))
  have t' := unitInterval.one_minus_nonneg t
  have score θ : s.fee b (q θ) t ^ 2 ≤ f θ := by
    have a := (p (q θ) (near θ).1).score s hk h.j h.j' d.le (h.amp _) ht
    have j := (abs_le.mp (fine b.n _ _ (net.dist_nearest near θ))).1
    dsimp only [f,c,g,gap] at a ⊢
    linarith only [a, mul_le_mul_of_nonneg_left j t']

  have i : Integrable (fun θ => (1 - (t:ℝ)) * (g θ + δ)) (hue Bool) :=
    (ig.add (integrable_const δ)).const_mul _
  refine Excess.of_sqrt (g := f) ((integrable_const _).add i)
    (fun θ => (sq_nonneg _).trans (score θ)) t0 ?_ ?_
  · unfold f c
    rw [integral_add (integrable_const _) i, integral_const_mul, integral_add ig (integrable_const _)]
    simp only [integral_const, probReal_univ, one_smul]
    refine le_trans ?_ room
    have a := pow_le_pow_left₀ (mul_nonneg ht.le (s.amp_nonneg hk _))
      (mul_le_mul_of_nonneg_left (h.amp b.n) ht.le) 2
    have e : (∫ θ, g θ ∂hue Bool) ≤ δ := h.mean _
    linarith only [a, mul_le_mul_of_nonneg_left e t', mul_nonneg ht.le d.le]
  · intro θ
    rw [zero_add]
    exact Real.le_sqrt_of_sq_le (score θ)

end OAI.AlgebraicGeometry.ZilberPink.Transport.Exterior
