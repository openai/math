module

public import OAI.Analysis.IncompressibleFlow.Vorticity.Chamber.ParabolicSmoothing
public import OAI.Analysis.AsymptoticField.SmoothRepresentative.Descent
import OAI.Analysis.AsymptoticField.Saturation
import OAI.Analysis.Calculus.JointSpatial.TimeDependence

/-!
# Spacetime smoothing under feedback

Here we gain moderate joint jets on periodic physical chamber
runs, for both vorticity and variation.

## Moderate parabolic smoothing

For a periodic movie through an internal segment. To charge one extra
spatial derivative, it suffices that the heat-equation forcing stay
moderate at the preceding order *relative to* the unknown movie budget
at the high order itself (at every time). Then apply ordinary parabolic
gain, staying strictly after the beginning of the segment at sharp scale.

This and the algebra of costs are recorded in a form applicable to a
vorticity **and** its first variation (in turn).
-/

open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Calculus.JointSpatial OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.Activation.Spacetime

open Filter Set Topology
open Analysis.AsymptoticField Chamber
open scoped FastVector ContDiff

variable [Scale]

abbrev VF := R3 → R3
abbrev Film := ℝ → VF

structure Venue where
  L : RepresentativeSequence ℝ
  pos : Ev i, 0 < L i
  poly : PolyGrowth L

/-- Through order `k`, at moderate cost. Can also charge relative to a
different scale `Y` (for the one-order bootstrap). -/
structure Stock (p : Venue) (k : ℕ) (f : RepresentativeSequence VF)
    (Y : RepresentativeSequence ℝ := 1) : Prop where
  per : Ev i, SpatiallyPeriodic ∞ (p.L i) (f i)
  price : ∃ C : RepresentativeSequence ℝ, PolyGrowth C ∧ (Ev i, bcNorm k (f i) ≤ C i * Y i)

omit [Scale] in
lemma bc_nn (k) (f : VF) : 0 ≤ bcNorm k f :=
  jetSupNorm_nonneg ..

namespace Stock
variable {p : Venue} {k : ℕ} {f g : RepresentativeSequence VF} {Y : RepresentativeSequence ℝ}

lemma slice (h : Stock p k f Y) (j : ℕ) : Ev i, SpatiallyPeriodic j (p.L i) (f i) :=
  h.per.mono fun _ z => z.of_le (nat_le_infty j)

lemma poly (h : Stock p k f) : PolyGrowth fun i => bcNorm k (f i) := by
  obtain ⟨C, c, b⟩ := h.price
  refine c.mono (b.mono fun i e => ?_)
  rw [Real.norm_of_nonneg (bc_nn ..)]
  exact (e.trans_eq (mul_one _)).trans (le_abs_self _)

lemma make (h : Ev i, SpatiallyPeriodic ∞ (p.L i) (f i))
    (a : PolyGrowth fun i => bcNorm k (f i)) : Stock p k f :=
  ⟨h, _, a, holds_of_all fun _ => (mul_one _).ge⟩

lemma using_scale (h : Stock p k f) (m : Ev i, 1 ≤ Y i) :
    Stock p k f Y :=
  ⟨h.per, _, h.poly, m.mono fun _ hi => le_mul_of_one_le_right (bc_nn ..) hi⟩

lemma weaken (h : Stock p k f Y) {j} (hj : j ≤ k) : Stock p j f Y := by
  obtain ⟨C, c, b⟩ := h.price
  refine ⟨h.per, C, c, ?_⟩
  filter_upwards [p.pos, h.slice k, b] with i l s t
  exact (s.bcNorm_mono l hj).trans t

lemma neg (h : Stock p k f Y) : Stock p k (fun i => - f i) Y := by
  obtain ⟨C, c, b⟩ := h.price
  refine ⟨h.per.mono fun _ s => s.neg, C, c, ?_⟩
  filter_upwards [p.pos, h.slice k, b] with i l s t
  exact (s.bcNorm_neg l).trans_le t

lemma add (h : Stock p k f Y) (h' : Stock p k g Y) : Stock p k (fun i => f i + g i) Y := by
  obtain ⟨C, c, a⟩ := h.price
  obtain ⟨D, d, b⟩ := h'.price
  refine ⟨(h.per.and h'.per).mono fun _ s => s.1.add s.2, _, c.add d, ?_⟩
  filter_upwards [p.pos, h.slice k, h'.slice k, a, b] with i l s t v w
  exact (s.bcNorm_add_le t l).trans ((add_le_add v w).trans_eq (add_mul ..).symm)

lemma bs [KernelTheory] (h : Stock p k f Y) :
    Stock p k (fun i => biotSavart (p.L i) (f i)) Y := by
  obtain ⟨C, c, a⟩ := h.price
  refine ⟨(h.per.and p.pos).mono fun _ s => s.1.biotSavart s.2, _,
    ((PolyGrowth.const chamberBSC).mul p.poly).mul c, ?_⟩
  filter_upwards [p.pos, h.slice k, a] with i l s t
  exact (s.bcNorm_biotSavart_le l).trans ((mul_le_mul_of_nonneg_left t
    (mul_nonneg chamberBSC_pos.le l.le)).trans_eq (mul_assoc ..).symm)

lemma transport (lf : Stock p k f) (lg : Stock p k g)
    (hf : Stock p (k + 1) f Y) (hg : Stock p (k + 1) g Y) :
    Stock p k (fun i => lieTwo (f i) (g i)) Y := by
  obtain ⟨C, c, bound⟩ := transport_bound (𝕜 := ℝ) (d := 3) .lieTwo k
  obtain ⟨F, f₀, a⟩ := hf.price
  obtain ⟨G, g₀, b⟩ := hg.price
  have t := PolyGrowth.const C
  refine ⟨?_, _, ((t.mul lf.poly).mul g₀).add ((t.mul f₀).mul lg.poly), ?_⟩
  · filter_upwards [p.pos, hf.per, hg.per] with i l u v
    exact u.bil v l .lieTwo (by simp) (by simp)
  filter_upwards [p.pos, hf.slice (k + 1), hg.slice (k + 1), a, b] with i l u v x y
  have c0 := zero_le_one.trans c
  exact (bound l u v).trans ((add_le_add
    (mul_le_mul_of_nonneg_left y (mul_nonneg c0 (bc_nn ..)))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left x c0) (bc_nn ..))).trans_eq
    (by simp only [Pi.add_apply, Pi.mul_apply]; ring))

lemma lin {D : VF → VF} {n} (l : BUCLin ℝ n D) (h : Stock p (k + n) f) :
    Stock p k (fun i => D (f i)) := by
  refine ⟨?_, _, (PolyGrowth.const ‖l.lift k‖).mul h.poly, ?_⟩
  · filter_upwards [p.pos, h.per] with i q u
    exact u.lin q l (by per_order)
  · filter_upwards [p.pos, h.slice (k + n)] with i q u
    exact (l.bound q u).trans_eq (mul_one _).symm

lemma bil {D : VF → VF → VF} (b : BUCBil ℝ 0 0 D)
    (h : Stock p k f) (h' : Stock p k g) :
    Stock p k (fun i => D (f i) (g i)) := by
  refine ⟨?_, _, ((PolyGrowth.const ‖b.lift k‖).mul h.poly).mul h'.poly, ?_⟩
  · filter_upwards [p.pos, h.per, h'.per] with i q u v
    exact u.bil0 v q b
  · filter_upwards [p.pos, h.slice k, h'.slice k] with i q u v
    exact (b.bound (k := k) q u v).trans_eq (mul_one _).symm

lemma smul {c : RepresentativeSequence ℝ} (hc : PolyGrowth c) (h : Stock p k f) :
    Stock p k (fun i => c i • f i) := by
  refine ⟨h.per.mono fun i s => s.smul (c i), _, hc.mag.mul h.poly, ?_⟩
  filter_upwards [p.pos, h.slice k] with i q u
  exact (u.bcNorm_smul q _).le.trans_eq (mul_one _).symm

end Stock

/-- A monotone cost test. If a moderate price is available at each
internal point, one such price covers the set. -/
lemma uniform_on {X : Type} [Nonempty X] {s : RepresentativeSequence (Set X)}
    (P : ℕ → X → ℝ → Prop) (m : ∀ i x, Monotone (P i x))
    (h : ∀ x : RepresentativeSequence X, (Ev i, x i ∈ s i) →
      ∃ C : RepresentativeSequence ℝ, PolyGrowth C ∧ (Ev i, P i (x i) (C i))) :
    ∃ C : RepresentativeSequence ℝ, PolyGrowth C ∧
      (∀ i, 1 ≤ C i) ∧ (Ev i, ∀ x ∈ s i, P i x (C i)) := by
  suffices ∃ n : ℕ, (Ev i, ∀ x ∈ s i, P i x (scalePower n i)) from
    this.elim fun n hn => ⟨_, polyGrowth_scalePower n, one_le_scalePower (by positivity), hn⟩
  by_contra! bad
  obtain ⟨x, hx⟩ := saturation_antitone
    (fun n : ℕ => NClosed.ev fun i x => x ∈ s i ∧ ¬ P i x (scalePower n i))
    (fun _ _ e x hy => hy.mono fun i ne => ⟨ne.1, fun pos =>
      ne.2 (m i _ (scalePower_mono (by exact_mod_cast e) i) pos)⟩) (fun n => holds_exists.mp (bad n))
  obtain ⟨C, b, c⟩ := h x ((hx 0).mono fun _ z => z.1)
  obtain ⟨a, g⟩ := polyGrowth_iff_le_scalePower.mp b
  obtain ⟨n, e⟩ := exists_nat_ge a
  obtain ⟨i, ⟨-, ne⟩, gi, ci⟩ := ((hx n).and (g.and c)).exists
  exact ne (m i _ (((le_abs_self _).trans gi).trans (scalePower_mono e i)) ci)

/-- Pay through order k+1 relative to the high norm itself. -/
abbrev tab (f : RepresentativeSequence VF) (k : ℕ) (i) := 1 + bcNorm (k + 1) (f i)
omit [Scale] in
lemma tab_one (f : RepresentativeSequence VF) (k : ℕ) : Ev i, 1 ≤ tab f k i :=
  holds_of_all fun _ => le_add_of_nonneg_right (bc_nn ..)

lemma Stock.auto {p : Venue} {k} {f} (h : Stock p k f) :
    Stock p (k + 1) f (tab f k) :=
  ⟨h.per, _, (PolyGrowth.const 1), holds_of_all fun _ =>
    (le_add_of_nonneg_left zero_le_one).trans_eq (one_mul _).symm⟩

abbrev slice (f : RepresentativeSequence Film) (t : RepresentativeSequence ℝ) :
    RepresentativeSequence VF := fun i => f i (t i)

lemma gain {p : Venue} {k : ℕ} {f : RepresentativeSequence Film} (S : RepresentativeSequence Film)
    {v : RepresentativeSequence ℝ} (pv : Ev i, 0 < v i) (rate : PolyGrowth (fun i => (v i)⁻¹))
    {a b : RepresentativeSequence ℝ} (ab : Ev i, a i < b i)
      (margin : PolyGrowth fun i => (b i - a i)⁻¹)
    (eqn : Ev i, CxPer ∞ (p.L i) (f i) (Icc (a i) (b i)) ∧
      CxPer ∞ (p.L i) (S i) (Icc (a i) (b i)) ∧
      HasDtR (f i) (fun t => v i • coordLaplacian (f i t) + S i t) (Icc (a i) (b i)))
    (lo : ∀ t, (Ev i, t i ∈ Icc (a i) (b i)) → Stock p k (slice f t))
    (rhs : ∀ t, (Ev i, t i ∈ Icc (a i) (b i)) →
      Stock p k (slice S t) (tab (slice f t) k)) :
    Stock p (k + 1) (slice f b) := by
  let I i := Icc (a i) (b i)
  -- Uniformize the low order and relative forcing bounds.
  obtain ⟨A, hA, a₁, cheap⟩ := uniform_on (s := I)
    (fun i t c => bcNorm k (f i t) ≤ c)
    (fun _ _ _ _ h g => g.trans h)
    (fun t ht => ⟨_, (lo t ht).poly, holds_of_all fun _ => le_rfl⟩)
  obtain ⟨D, hD, d₁, budget⟩ := uniform_on (s := I)
    (fun i t c => bcNorm k (S i t) ≤ c * (1 + bcNorm (k + 1) (f i t)))
    (fun _ _ _ _ h g => g.trans (mul_le_mul_of_nonneg_right h
      (add_nonneg zero_le_one (bc_nn ..))))
    (fun t ht => (rhs t ht).price)
  -- The parabolic estimate will cost only moderate factors,
  -- including the time loss at the final slice.
  obtain ⟨C, gain⟩ := exists_gainEstimate ℝ 3 R3 k
  let K := fun i => 1 + (v i)⁻¹
  have hK : PolyGrowth K := (PolyGrowth.const 1).add rate
  have weight : PolyGrowth (fun i => (timeWeight false (a i) (b i))⁻¹) := by
    refine (PolyGrowth.max (PolyGrowth.const 1) margin).mono ?_
    filter_upwards [ab] with i e
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (timeWeight_pos e).le)]
    refine le_trans ?_ (le_abs_self _)
    change (Real.sqrt (min 1 (b i - a i)))⁻¹ ≤ max 1 (b i - a i)⁻¹
    rcases le_total 1 (b i - a i) with h | h
    · simp [h]
    · rw [min_eq_right h]
      exact (inv_anti₀ (sub_pos.mpr e) (Real.le_sqrt_self_iff.mpr h)).trans (le_max_right ..)
  refine ⟨(lo b (ab.mono fun _ h => ⟨h.le, le_rfl⟩)).per,
    _, ((((PolyGrowth.const C).mul hK).mul hD).mul hA).mul weight, ?_⟩
  filter_upwards [ab, p.pos, pv, cheap, budget, eqn] with i e l r f0 S0 ⟨fc, Sc, dt⟩
  have ki : 1 ≤ K i := le_add_of_nonneg_right (inv_nonneg.mpr r.le)
  have hl : Lower (fun _ => v i) (I i) (K i) :=
    ⟨ki, fun _ _ => inv_le_of_inv_le₀ r ((le_add_of_nonneg_left zero_le_one).trans
      (le_mul_of_one_le_left (zero_le_one.trans ki) (by norm_num)))⟩
  have an := zero_le_one.trans (a₁ i)
  have dn := zero_le_one.trans (d₁ i)
  have Sr := Sc.cxRPer l isCompact_Icc
  have vis := visc_real (I := I i) r
  have mild := (vis.classical_iff l (Sr.of_le (by simp)) (fc.of_le (by per_order))).mp dt
  -- Relax the forcing bound to the form used there.
  have fee (t) (ht : t ∈ Ioo (a i) (b i)) :
      bcNorm k (S i t) ≤ D i * bcNorm (k + 1) (f i t) +
        K i * D i ^ 2 * A i / timeWeight false (a i) t := by
    apply (S0 t (Ioo_subset_Icc_self ht)).trans
    rw [mul_add, mul_one, add_comm]
    refine add_le_add le_rfl ((le_div_iff₀ (timeWeight_pos ht.1)).mpr ?_)
    refine (mul_le_of_le_one_right dn timeWeight_le).trans ?_
    simpa using mul_le_mul (mul_le_mul ki (le_self_pow₀ (d₁ i) (by decide : (2 : ℕ) ≠ 0))
      dn (zero_le_one.trans ki)) (a₁ i) zero_le_one
      (mul_nonneg (zero_le_one.trans ki) (sq_nonneg _))
  have high := (gain.estimate false l e.le vis.diffusive hl (d₁ i) an
    (fc.of_le (nat_le_infty _)) mild
    (by
      obtain ⟨F, bF, hF⟩ := (Sr.of_le (nat_le_infty k)).exists_buc l
      exact ⟨F, bF.histOn measurableSet_Icc, hF⟩) f0 (by simp) fee).1
    _ ⟨e.le, le_rfl⟩ (timeWeight_pos e)
  simp only [Pi.one_apply, mul_one]
  rwa [div_eq_mul_inv] at high


/-- Internal observation window. -/
structure Window extends Venue where
  a : RepresentativeSequence ℝ
  b : RepresentativeSequence ℝ

abbrev Window.I (p : Window) (i) := Icc (p.a i) (p.b i)
abbrev Window.inside (p : Window) (i) := Ioo (p.a i) (p.b i)

structure Spatial (p : Window) (f : RepresentativeSequence Film) : Prop where
  cx : Ev i, CxPer ∞ (p.L i) (f i) (p.I i)
  stock (k : ℕ) (t : RepresentativeSequence ℝ) : (Ev i, t i ∈ p.I i) → Stock p.toVenue k (slice f t)

/-- Cx through given number of time derivatives, moderate. -/
def Bands (p : Window) : ℕ → RepresentativeSequence Film → Prop
  | 0, f => Spatial p f
  | n + 1, f => Spatial p f ∧ ∃ g, (Ev i, HasDtR (f i) (g i) (p.I i)) ∧ Bands p n g

namespace Bands
variable {p : Window} {f g : RepresentativeSequence Film} {n : ℕ}

lemma spatial (h : Bands p n f) : Spatial p f := by
  cases n
  · exact h
  · exact h.1

lemma pred (h : Bands p (n + 1) f) : Bands p n f := by
  induction n generalizing f with
  | zero => exact h.1
  | succ n ih =>
    obtain ⟨c, f', d, s⟩ := h
    exact ⟨c, f', d, ih s⟩

lemma add (hf : Bands p n f) (hg : Bands p n g) :
    Bands p n (fun i t => f i t + g i t) := by
  have sp {f g} (hf : Spatial p f) (hg : Spatial p g) :
      Spatial p (fun i t => f i t + g i t) :=
    ⟨(hf.cx.and hg.cx).mono fun _ s => s.1.add s.2,
      fun k t ht => (hf.stock k t ht).add (hg.stock k t ht)⟩
  induction n generalizing f g with
  | zero => exact sp hf hg
  | succ n ih =>
    obtain ⟨c, f', d, s⟩ := hf
    obtain ⟨c', g', d', s'⟩ := hg
    exact ⟨sp c c', _, (d.and d').mono (fun _ z => z.1.add z.2), ih s s'⟩

lemma lin' {D : RepresentativeSequence (VF → VF)} {m}
    (l : Ev i, BUCLin ℝ m (D i))
    (price : ∀ k z, Stock p.toVenue (k + m) z →
      Stock p.toVenue k (fun i => D i (z i)))
    (hf : Bands p n f) : Bands p n (fun i t => D i (f i t)) := by
  have sp {f} (h : Spatial p f) : Spatial p (fun i t => D i (f i t)) := by
    refine ⟨?_, fun k t ht => price k _ (h.stock _ _ ht)⟩
    filter_upwards [h.cx, p.pos, l] with i c q b
    exact c.lin q b (by per_order)
  induction n generalizing f with
  | zero => exact sp hf
  | succ n ih =>
    obtain ⟨c, f', d, s⟩ := hf
    refine ⟨sp c, _, ?_, ih s⟩
    filter_upwards [c.cx, d, s.spatial.cx, p.pos, l] with i a h b q v
    exact HasDtR.lin h q v (a.of_le (nat_le_infty _))
      ((b.of_le (nat_le_infty _)).cxRPer q isCompact_Icc)

lemma lin {D : VF → VF} {m} (hf : Bands p n f) (l : BUCLin ℝ m D) :
    Bands p n (fun i t => D (f i t)) :=
  hf.lin' (holds_of_all fun _ => l) (fun _ _ => Stock.lin l)

lemma biot [KernelTheory] (hf : Bands p n f) :
    Bands p n (fun i t => biotSavart (p.L i) (f i t)) :=
  hf.lin' (p.pos.mono fun _ => BUCLin.biotSavart) (fun _ _ => Stock.bs)

lemma smul (hf : Bands p n f) {c : RepresentativeSequence ℝ} (h : PolyGrowth c) :
    Bands p n (fun i t => c i • f i t) :=
  lin' (D := fun i g => c i • g) (m := 0)
    (holds_of_all fun i => BUCLin.map (c i • ContinuousLinearMap.id ℝ R3))
    (fun _ _ => Stock.smul h) hf

lemma wedge (hf : Bands p n f) (hg : Bands p n g) :
    Bands p n (fun i t x => cross (f i t x) (g i t x)) := by
  have sp {f g} (a : Spatial p f) (b : Spatial p g) :
      Spatial p (fun i t x => cross (f i t x) (g i t x)) := by
    refine ⟨?_, fun _ _ h => Stock.bil .cross (a.stock _ _ h) (b.stock _ _ h)⟩
    filter_upwards [a.cx, b.cx, p.pos] with i u v q
    exact u.bil v q .cross (by simp) (by simp)
  induction n generalizing f g with
  | zero => exact sp hf hg
  | succ n ih =>
    have x := hf.pred
    have y := hg.pred
    obtain ⟨a, f', d, s⟩ := hf
    obtain ⟨b, g', d', s'⟩ := hg
    refine ⟨sp a b, _, ?_, (ih s y).add (ih x s')⟩
    filter_upwards [d, d'] with i u v
    intro z
    have h := (u z).map (crossCLM ℝ)
    exact ⟨h.cont.clm_apply (v z).cont,
      fun _ ht => (h.deriv _ ht).clm_apply ((v z).deriv _ ht)⟩

open Function

/-- Taking any directional derivative (in the interior) consumes one band. -/
lemma direction (hf : Bands p (n + 1) f) (u : ℝ × R3) :
    ∃ g, Bands p n g ∧ (Ev i, ∀ z : ℝ × R3, z.1 ∈ p.inside i →
      DifferentiableAt ℝ (uncurry (f i)) z ∧
      fderiv ℝ (uncurry (f i)) z u = uncurry (g i) z) := by
  have dx : Bands p n (fun i t x => fderiv ℝ (f i t) x u.2) :=
    hf.pred.lin ((BUCLin.map (ContinuousLinearMap.apply ℝ R3 u.2)).comp (BUCLin.fderiv ℝ))
  obtain ⟨s, g, h, b⟩ := hf
  refine ⟨_, (b.smul (PolyGrowth.const u.1)).add dx, ?_⟩
  filter_upwards [s.cx, h, b.spatial.cx] with i c h' d
  rintro ⟨t, x⟩ ht
  have ht' : t ∈ p.I i := Ioo_subset_Icc_self ht
  have htime := HasDerivR.deriv_of_continuous (h' x) ordConnected_Icc
    (d.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
      (fun _ e => ⟨e, trivial⟩)) ht'
  have hder := ((c.toSpatialContDiffOn.of_le (by simp)).hasFDeriv_uncurry ht' univ_mem
    htime.hasFDerivWithinAt).hasFDerivAt (prod_mem_nhds (Icc_mem_nhds ht.1 ht.2) univ_mem)
  exact ⟨hder.differentiableAt, DFunLike.congr_fun hder.fderiv u⟩

private lemma jet_succ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : RepresentativeSequence (E → F)} {z : RepresentativeSequence E}
    (val : PolyGrowth fun i => f i (z i))
    (diff : Ev i, ∀ᶠ x in 𝓝 (z i), DifferentiableAt ℝ (f i) x)
    (dir : ∀ u, ∃ A, PolyGrowth A ∧
      (Ev i, JetBoundAt n 1 1 (fun x => fderiv ℝ (f i) x u) (z i) (A i))) :
    ∃ A, PolyGrowth A ∧ (Ev i, JetBoundAt (n + 1) 1 1 (f i) (z i) (A i)) := by
  let b := Module.finBasis ℝ E
  let L j := ContinuousLinearMap.smulRightL ℝ E F (b.coord j).toContinuousLinearMap
  let v i x := fderiv ℝ (f i) x
  have terms (s : Finset _) :
      ∃ A, PolyGrowth A ∧ (Ev i, JetBoundAt n 1 1
        (fun x => ∑ j ∈ s, L j (v i x (b j))) (z i) (A i)) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨0, .zero, holds_of_all fun _ => JetBoundAt.zero⟩
    | @insert j s hj ih =>
      obtain ⟨A, a, h⟩ := ih
      obtain ⟨B, c, h'⟩ := dir (b j)
      refine ⟨_, ((PolyGrowth.const ‖L j‖).mul c).add a, ?_⟩
      simp only [Finset.sum_insert hj]
      exact (h.and h').mono fun _ z => (z.2.map (L j)).add z.1
  obtain ⟨A, a, h⟩ := terms Finset.univ
  refine ⟨_, val.mag.add ((PolyGrowth.const (max 0 1 : ℝ)).mul a), ?_⟩
  filter_upwards [h, diff] with i hi d
  have e : (fun x => ∑ j, L j (v i x (b j))) = fderiv ℝ (f i) := by
    funext x
    apply ContinuousLinearMap.ext; intro u
    rw [sum_apply]
    have he := congrArg (v i x) (b.sum_repr u)
    simp only [map_sum, map_smul] at he
    exact he
  rw [e] at hi
  apply hi.of_fderiv
  rw [Nat.cast_succ, contDiffAt_succ_iff_hasFDerivAt]
  exact ⟨_, ⟨_, d, fun _ g => g.hasFDerivAt⟩, hi.smooth⟩

variable {z : RepresentativeSequence (ℝ × R3)}

lemma jet (hf : Bands p n f) (hz : Ev i, (z i).1 ∈ p.inside i) :
    ∃ A, PolyGrowth A ∧ (Ev i, JetBoundAt n 1 1 (uncurry (f i)) (z i) (A i)) := by
  have hn : Ev i, ∀ᶠ y in 𝓝 (z i), y.1 ∈ p.inside i :=
    hz.mono fun _ h => continuous_fst.continuousAt.eventually (isOpen_Ioo.mem_nhds h)
  have val {f} (h : Spatial p f) : PolyGrowth (fun i => uncurry (f i) (z i)) := by
    have s := h.stock 0 (fun i => (z i).1) (hz.mono fun _ h => Ioo_subset_Icc_self h)
    refine s.poly.mono ?_
    filter_upwards [p.pos, s.slice 0] with i q u
    exact (u.norm_le q (z i).2).trans (le_abs_self _)
  induction n generalizing f with
  | zero =>
    refine ⟨_, (val hf).mag, ?_⟩
    filter_upwards [hf.spatial.cx, hz] with i c h
    refine ⟨?_, jetNorm_zero_order.le⟩
    rw [Nat.cast_zero, contDiffAt_zero]
    exact ⟨_, prod_mem_nhds (Icc_mem_nhds h.1 h.2) univ_mem, c.continuousOn⟩
  | succ n ih =>
    apply jet_succ (val hf.spatial)
    · obtain ⟨_, _, d⟩ := hf.direction 0
      exact (hn.and d).mono fun _ h => h.1.mono fun _ j => (h.2 _ j).1
    · intro u
      obtain ⟨_, b, d⟩ := hf.direction u
      obtain ⟨A, a, h⟩ := ih b
      refine ⟨A, a, ?_⟩
      filter_upwards [h, d, hn] with i v w y
      exact v.congr (y.mono fun _ j => (w _ j).2)

lemma tame (hf : ∀ n, Bands p n f) (hz : Ev i, (z i).1 ∈ p.inside i) :
    TameAt (fun i => uncurry (f i)) z :=
  tameAt_iff_jetAt.mpr fun n => (hf n).jet hz

end Bands

section
open Function ContinuousLinearMap

structure Baked (p : Window) (f : RepresentativeSequence Film) : Prop where
  reg : Ev i, ContDiff ℝ ∞ (uncurry (f i))
  per : Ev i, ∀ t, IsPer (p.L i) (f i t)
  price (k : ℕ) : ∃ C, PolyGrowth C ∧
    (Ev i, ∀ t ∈ p.I i, ∀ x, JetBoundAt k 1 1 (uncurry (f i)) (t, x) (C i))

namespace Baked

variable {p : Window} {f : RepresentativeSequence Film}

lemma cx (hf : Baked p f) : Ev i, CxPer ∞ (p.L i) (f i) (p.I i) :=
  (hf.reg.and hf.per).mono fun _ h => ⟨cxOn_of_contDiffAt fun _ _ => h.1.contDiffAt,
    fun t _ => h.2 t⟩

lemma spatial (hf : Baked p f) : Spatial p f := by
  refine ⟨hf.cx, fun k t ht => ?_⟩
  obtain ⟨C, c, h⟩ := hf.price k
  refine ⟨(hf.cx.and ht).mono (fun _ u => u.1.slice _ u.2), C, c, ?_⟩
  filter_upwards [h, ht] with i b s
  rw [Pi.one_apply, mul_one]
  apply JetBoundOn.sup_le _ univ_nonempty
  intro x _
  have pull := JetBoundAt.pull (k := k) (σ := 1) (r := 1) (s := 1) (inr ℝ ℝ R3)
    (a := (t i, 0)) (f := uncurry (f i)) (z := x)
    (by simpa using b _ s x)
    (by rw [mul_one]; exact norm_inr_le_one ..)
  simpa using pull

lemma bands (hf : Baked p f) (n : ℕ) : Bands p n f := by
  induction n generalizing f with
  | zero => exact hf.spatial
  | succ n ih =>
    let L := apply ℝ R3 ((1, 0) : ℝ × R3)
    let g i t x := L (fderiv ℝ (uncurry (f i)) (t, x))
    have dt : Ev i, ∀ t x, HasDerivAt (f i · x) (g i t x) t := by
      filter_upwards [hf.reg] with i h
      exact fun t x => ((h.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t
        ((hasDerivAt_id' t).prodMk (hasDerivAt_const _ x))
    refine ⟨hf.spatial, g, dt.mono (fun i h x => ⟨fun t _ => (h t x).continuousAt.continuousWithinAt,
      fun t _ => (h t x).hasDerivWithinAt⟩), ih ⟨?_, ?_, ?_⟩⟩
    · exact hf.reg.mono fun _ h => L.contDiff.comp (h.fderiv_right (by simp))
    · filter_upwards [hf.per, dt] with i h d
      exact fun t j x => (d t _).unique
        ((funext fun u => h u j x) ▸ (d t x))
    · intro k
      obtain ⟨C, c, h⟩ := hf.price (k + 1)
      exact ⟨_, (PolyGrowth.const ‖L‖).mul ((PolyGrowth.const _).mul c),
        h.mono fun i b _ t x => ((b _ t x).fderiv zero_lt_one).map L⟩

end Baked

end

/-!
## Regularity ramp on chamber solutions

* `Rush` with `Ready`: a common internal closed interval with ambient
  and vorticity movies on a physical period box, including variations;
  exact equations and low spatial prices.
* `heat`, `response`: interior spatial gain in turn. The heat feedback
  estimate lets us iterate away from the left end.
* `mixed`: full moderation on the open interval (strictly away on
  the left). Use interior spatial moderation and iterate the equations
  in time bands, switching from transport to curl form.
-/

/-- Ambient, vorticity; variations; constant viscosity. -/
structure Rush extends Window where
  H : RepresentativeSequence Film
  w : RepresentativeSequence Film
  h : RepresentativeSequence Film
  u : RepresentativeSequence Film
  ν : RepresentativeSequence ℝ

namespace Rush
variable (p : Rush)

abbrev v : RepresentativeSequence Film := fun i t => p.H i t + biotSavart (p.L i) (p.w i t)
abbrev dv : RepresentativeSequence Film := fun i t => p.h i t + biotSavart (p.L i) (p.u i t)

abbrev S : RepresentativeSequence Film := fun i t => - lieTwo (p.v i t) (p.w i t)
abbrev dS : RepresentativeSequence Film := fun i t =>
  - lieTwo (p.v i t) (p.u i t) + - lieTwo (p.dv i t) (p.w i t)

abbrev rhs (w S : RepresentativeSequence Film) : RepresentativeSequence Film :=
  fun i t => p.ν i • coordLaplacian (w i t) + S i t

abbrev rhs₀ := p.rhs p.w p.S
abbrev rhs₁ := p.rhs p.u p.dS

structure Input (w F : RepresentativeSequence Film) : Prop where
  cx : Ev i, CxPer ∞ (p.L i) (w i) (p.I i)
  sol : Ev i, ∀ t ∈ p.I i, coordDivergence (w i t) = 0
  dt : Ev i, HasDtR (w i) (F i) (p.I i)
  cheap (t) : (Ev i, t i ∈ p.I i) → Stock p.toVenue 2 (slice w t)

structure Ready : Prop where
  ν_pos : Ev i, 0 < p.ν i
  pos_rate : PolyGrowth p.ν
  inv_rate : PolyGrowth (fun i => (p.ν i)⁻¹)
  A : Baked p.toWindow p.H
  B : Baked p.toWindow p.h
  w : p.Input p.w p.rhs₀
  u : p.Input p.u p.rhs₁

/-- Away from the left end at the scale of representatives. -/
structure Seasoned (t : RepresentativeSequence ℝ) : Prop where
  time : Ev i, t i ∈ p.I i
  past : Ev i, p.a i < t i
  rate : PolyGrowth fun i => (t i - p.a i)⁻¹

variable {p} {t : RepresentativeSequence ℝ}

lemma Seasoned.later (ht : p.Seasoned t) {s}
    (hs : Ev i, s i ∈ Icc (t i) (p.b i)) :
    p.Seasoned s := by
  have past := (ht.past.and hs).mono fun _ j => j.1.trans_le j.2.1
  refine ⟨(past.and hs).mono (fun _ j => ⟨j.1.le, j.2.2⟩), past, ht.rate.mono ?_⟩
  filter_upwards [past, ht.past, hs] with i a b c
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (sub_nonneg.mpr a.le))]
  exact (inv_anti₀ (sub_pos.mpr b) (by gcongr; exact c.1)).trans (le_abs_self _)

lemma Seasoned.earlier (ht : p.Seasoned t) :
    ∃ s, p.Seasoned s ∧ (Ev i, s i < t i) ∧ PolyGrowth fun i => (t i - s i)⁻¹ := by
  let s i := (p.a i + t i) / 2
  have a : Ev i, p.a i < s i := ht.past.mono fun _ j => by unfold s; linarith only [j]
  have b : Ev i, s i < t i := ht.past.mono fun _ j => by unfold s; linarith only [j]
  have r := (PolyGrowth.const (2 : ℝ)).mul ht.rate
  refine ⟨s, ⟨?_, a, r.congr ?_⟩, b, r.congr ?_⟩
  · filter_upwards [a, b, ht.time] with i h j k using ⟨h.le, j.le.trans k.2⟩
  · refine holds_of_all fun i => ?_
    rw [Pi.mul_apply, show s i - p.a i = (t i - p.a i) / 2 by unfold s; ring,
      inv_div, div_eq_mul_inv]
  · refine holds_of_all fun i => ?_
    rw [Pi.mul_apply, show t i - s i = (t i - p.a i) / 2 by unfold s; ring,
      inv_div, div_eq_mul_inv]

namespace Ready
variable [KernelTheory] (h : p.Ready)
include h

abbrev Runs (p : Rush) (f : RepresentativeSequence Film) :=
  (Ev i, CxPer ∞ (p.L i) (f i) (p.I i))

lemma velocity : Runs p p.v := by
  filter_upwards [p.pos, h.A.cx, h.w.cx] with i l b c using b.add (c.biotSavart l)

lemma variation : Runs p p.dv := by
  filter_upwards [p.pos, h.B.cx, h.u.cx] with i l b c using b.add (c.biotSavart l)

lemma source : Runs p p.S := by
  filter_upwards [p.pos, h.velocity, h.w.cx] with i l b c
  exact (b.bil c l .lieTwo (by per_order) (by per_order)).neg

lemma forcing : Runs p p.dS := by
  filter_upwards [p.pos, h.velocity, h.w.cx, h.variation, h.u.cx] with i l b c d e
  exact (b.bil e l .lieTwo (by per_order) (by per_order)).neg.add
    (d.bil c l .lieTwo (by per_order) (by per_order)).neg

variable {k : ℕ} {Y : RepresentativeSequence ℝ}
local notation "onTime" t:arg => (Ev i, t i ∈ p.I i)

lemma base_air (ht : onTime t) (hw : Stock p.toVenue k (slice p.w t)) :
    Stock p.toVenue k (slice p.v t) :=
  (h.A.spatial.stock _ _ ht).add hw.bs

lemma high_air (ht : onTime t) (m : Ev i, 1 ≤ Y i) (hw : Stock p.toVenue k (slice p.w t) Y) :
    Stock p.toVenue k (slice p.v t) Y :=
  ((h.A.spatial.stock _ _ ht).using_scale m).add hw.bs

lemma source_price (ht : onTime t) (m : Ev i, 1 ≤ Y i)
    (hw : Stock p.toVenue k (slice p.w t)) (cw : Stock p.toVenue (k + 1) (slice p.w t) Y) :
    Stock p.toVenue k (slice p.S t) Y :=
  ((h.base_air ht hw).transport hw (h.high_air ht m cw) cw).neg

lemma drag (ht : onTime t) (m : Ev i, 1 ≤ Y i)
    (hw : Stock p.toVenue (k + 1) (slice p.w t))
    (hu : Stock p.toVenue k (slice p.u t)) (cu : Stock p.toVenue (k + 1) (slice p.u t) Y) :
    Stock p.toVenue k (slice p.dS t) Y := by
  have v := h.base_air ht hw
  have dv : Stock p.toVenue k (slice p.dv t) := (h.B.spatial.stock _ _ ht).add hu.bs
  have cdv : Stock p.toVenue (k + 1) (slice p.dv t) Y :=
    ((h.B.spatial.stock _ _ ht).using_scale m).add cu.bs
  exact (Stock.transport (v.weaken (Nat.le_succ _)) hu (v.using_scale m) cu).neg.add
    (dv.transport (hw.weaken (Nat.le_succ _)) cdv (hw.using_scale m)).neg

omit [KernelTheory] in
private lemma bootstrap {f S} (a : p.Input f (p.rhs f S)) (reg : Runs p S)
    (feed : ∀ k t, p.Seasoned t → Stock p.toVenue k (slice f t) →
      Stock p.toVenue k (slice S t) (tab (slice f t) k)) :
    ∀ k t, p.Seasoned t → Stock p.toVenue k (slice f t) := by
  intro k
  induction k with
  | zero => exact fun _ ht => (a.cheap _ ht.time).weaken (by decide)
  | succ k ih =>
    intro t ht
    obtain ⟨s, g, e, r⟩ := ht.earlier
    have fresh u (hu : Ev i, u i ∈ Icc (s i) (t i)) : p.Seasoned u :=
      g.later ((hu.and ht.time).mono fun _ j => ⟨j.1.1, j.1.2.trans j.2.2⟩)
    refine gain S h.ν_pos h.inv_rate e r ?_ (fun u hu => ih u (fresh u hu))
      (fun u hu => feed k u (fresh u hu) (ih u (fresh u hu)))
    filter_upwards [a.cx, reg, a.dt, g.time, ht.time] with i c b d gs et
    have sub := Icc_subset_Icc gs.1 et.2
    exact ⟨c.mono sub, b.mono sub, d.mono sub⟩

lemma heat : ∀ k t, p.Seasoned t → Stock p.toVenue k (slice p.w t) :=
  h.bootstrap h.w h.source (fun _ _ ht lo => h.source_price ht.time (tab_one ..) lo lo.auto)

lemma response : ∀ k t, p.Seasoned t → Stock p.toVenue k (slice p.u t) :=
  h.bootstrap h.u h.forcing (fun _ _ ht lo =>
    h.drag ht.time (tab_one ..) (h.heat _ _ ht) lo lo.auto)

end Ready

variable (p)

abbrev flux : RepresentativeSequence Film := fun i t x => cross (p.v i t x) (p.w i t x)
abbrev tangent : RepresentativeSequence Film := fun i t x =>
  cross (p.v i t x) (p.u i t x) + cross (p.dv i t x) (p.w i t x)
abbrev flow (f F : RepresentativeSequence Film) : RepresentativeSequence Film := fun i t =>
  curl (F i t) + p.ν i • coordLaplacian (f i t)

namespace Ready

variable {p} [KernelTheory] (h : p.Ready)
include h

lemma flow₀ : Ev i, HasDtR (p.w i) (p.flow p.w p.flux i) (p.I i) := by
  filter_upwards [h.w.cx, h.velocity, h.w.sol, h.w.dt] with i w v z d
  refine d.congr (fun _ _ => rfl) (fun t ht => ?_)
  have e : p.S i t = curl (p.flux i t) := funext fun x =>
    neg_lieTwo_of_coordDivergence_zero
      ((v.slice t ht).smooth.differentiable (by simp) x)
      ((w.slice t ht).smooth.differentiable (by simp) x)
      (congrFun (z t ht) x)
  unfold rhs₀ rhs flow
  rw [e, add_comm]

lemma flow₁ : Ev i, HasDtR (p.u i) (p.flow p.u p.tangent i) (p.I i) := by
  filter_upwards [h.w.cx, h.u.cx, h.velocity, h.variation, h.w.sol, h.u.sol, h.u.dt]
    with i w u v g z z' d
  refine d.congr (fun _ _ => rfl) (fun t ht => ?_)
  have e : p.dS i t = curl (p.tangent i t) := by
    funext x
    have dw := (w.slice t ht).smooth.differentiable (by simp) x
    have du := (u.slice t ht).smooth.differentiable (by simp) x
    have dv := (v.slice t ht).smooth.differentiable (by simp) x
    have dg := (g.slice t ht).smooth.differentiable (by simp) x
    exact (congrArg₂ (· + ·)
      (neg_lieTwo_of_coordDivergence_zero dv du (congrFun (z' t ht) x))
      (neg_lieTwo_of_coordDivergence_zero dg dw (congrFun (z t ht) x))).trans
      (curl_op.add (differentiableAt_cross dv du) (differentiableAt_cross dg dw)).symm
  unfold rhs₁ rhs flow
  rw [e, add_comm]

lemma rate₁ {t} (ht : Ev i, t i ∈ p.I i) :
    Stock p.toVenue 0 (slice p.rhs₁ t) := by
  have w := h.w.cheap _ ht
  have u := h.u.cheap _ ht
  have lap := u.lin (k := 0) (.coordLaplacian ℝ)
  exact (lap.smul h.pos_rate).add
    (h.drag ht (holds_of_all fun _ => le_rfl) (w.weaken (by decide))
      (u.weaken (by decide)) (u.weaken (by decide)))

end Ready

/-- Shorten through some of the smoothing time. -/
abbrev late (s : RepresentativeSequence ℝ) : Window := {p.toWindow with a := s}

namespace Ready
variable {p} {s : RepresentativeSequence ℝ}

private lemma recent (hs : p.Seasoned s) :
    Ev i, (p.late s).I i ⊆ p.I i :=
  hs.time.mono fun _ t => Icc_subset_Icc t.1 le_rfl

private lemma air (hs : p.Seasoned s) {f} (hf : Baked p.toWindow f) (n : ℕ) :
    Bands (p.late s) n f := by
  refine Baked.bands (p := p.late s) ⟨hf.reg, hf.per, fun k => ?_⟩ n
  obtain ⟨C, c, e⟩ := hf.price k
  exact ⟨C, c, (e.and (recent hs)).mono fun _ j _ t => j.1 _ (j.2 t)⟩

private lemma mono_cx (hs : p.Seasoned s) {f}
    (c : Runs p f) :
    Ev i, CxPer ∞ (p.L i) (f i) ((p.late s).I i) :=
  (c.and (recent hs)).mono fun _ j => j.1.mono j.2

private lemma next {n f F} (hs : p.Seasoned s)
    (b : Bands (p.late s) n f)
    (g : Bands (p.late s) n F)
    (v : PolyGrowth p.ν)
    (d : Ev i, HasDtR (f i) (p.flow f F i) (p.I i)) :
    Bands (p.late s) (n + 1) f :=
  ⟨b.spatial, p.flow f F, (d.and (recent hs)).mono (fun _ j => j.1.mono j.2),
    (g.lin .curl).add ((b.lin (.coordLaplacian ℝ)).smul v)⟩

variable [KernelTheory] (h : p.Ready)
include h

private lemma full (hs : p.Seasoned s) (n : ℕ) :
    Bands (p.late s) n p.w ∧ Bands (p.late s) n p.u := by
  induction n with
  | zero =>
    exact ⟨⟨mono_cx hs h.w.cx, fun k t ht => h.heat k t (hs.later ht)⟩,
      ⟨mono_cx hs h.u.cx, fun k t ht => h.response k t (hs.later ht)⟩⟩
  | succ n ih =>
    have v : Bands (p.late s) n p.v := (air hs h.A n).add ih.1.biot
    have dv : Bands (p.late s) n p.dv := (air hs h.B n).add ih.2.biot
    exact ⟨next hs ih.1 (v.wedge ih.1) h.pos_rate h.flow₀,
      next hs ih.2 ((v.wedge ih.2).add (dv.wedge ih.1)) h.pos_rate h.flow₁⟩

open Function

lemma mixed {z : RepresentativeSequence (ℝ × R3)}
    (hz : p.Seasoned fun i => (z i).1) (ht : Ev i, (z i).1 < p.b i) :
    TameAt (fun i => uncurry (p.w i)) z ∧ TameAt (fun i => uncurry (p.u i)) z ∧
    TameAt (fun i => uncurry (p.flux i)) z ∧ TameAt (fun i => uncurry (p.tangent i)) z := by
  obtain ⟨s, hs, se, _⟩ := hz.earlier
  have t : Ev i, (z i).1 ∈ (p.late s).inside i := se.and ht
  have w n := (h.full hs n).1
  have u n := (h.full hs n).2
  have v n : Bands (p.late s) n p.v := (air hs h.A n).add (w n).biot
  have dv n : Bands (p.late s) n p.dv := (air hs h.B n).add (u n).biot
  exact ⟨Bands.tame w t, Bands.tame u t,
    Bands.tame (fun n => (v n).wedge (w n)) t,
    Bands.tame (fun n => ((v n).wedge (u n)).add ((dv n).wedge (w n))) t⟩

end Ready
end Rush

end StableCascade.Activation.Spacetime

end

end OAI.MathematicalPhysics.NavierStokes
