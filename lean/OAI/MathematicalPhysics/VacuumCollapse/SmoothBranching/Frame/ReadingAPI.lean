module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.InstantAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Plot

/-!
# Red phases and alignments: API

This covers in particular the periodic Frame Lemma (V.F1). We
characterize the periodic frames in terms of low-order data on
the recurrent phase, with the four rates fixed by that data and
the gauges fixed by the seam normalization; and characterize the rate
variation for periodic frame response.

The convergence results here are *classical*, for plotting tests
(metric families converging smoothly, i.e., to a specified order,
possibly jointly with other parameters). Two basic uses:

* Continue a red phase chosen locally (near the old phase).
* Continue the **same reading**, using a seed with a safety criterion
  (for deterministic measurements).

For both cases see `Follow`: once a phase choice is known recurrent
and close, this gives the rest of the package, including smooth
convergence for seam, rates, slow vectors and frames.

Access: assuming `[ReadingAPI]`,
* `h.facts` for `Red`, `Aligned` or `Follow`;
* `continue_seed` and `frame_variation`.

For instantaneous results see `InstantAPI`; for the linearized ODE
see `FloquetAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Bichar
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
open scoped FastInstances.Normed
sb_fix_matrix

abbrev Present (a : ℕ) (P : ℝ) (g : Met) (e : Phase) : Prop :=
  Red a P g e (read a P g e)

/-- Located phase is both red and safe. -/
structure Hit (a : ℕ) (P : ℝ) (g : Met) (seed : Phase) (U : Set (V 4)) : Prop where
  present : Present a P g (locate P g seed)
  safe : Safe P g seed (locate P g seed) U

variable {a : ℕ}

section

variable {P : ℝ} {g : Met} {seed e : Phase} {U W : Set (V 4)}

lemma Safe.through (h : Safe P g seed e U) : Through g U 0 e P :=
  (h _ le_rfl).1

lemma safe_self (h : Through g U 0 e P) : Safe P g e e U := by
  intro f hf
  rw [dist_self] at hf
  obtain rfl := dist_eq_zero.mp (le_antisymm hf dist_nonneg)
  exact ⟨h, fun _ => rfl⟩

lemma Safe.mono (h : Safe P g seed e U) (huw : U ⊆ W) : Safe P g seed e W := by
  intro f hf
  obtain ⟨ht, hu⟩ := h f hf
  exact ⟨⟨ht.lives, fun t ht' => huw (ht.mem t ht')⟩, hu⟩

lemma Safe.locate_eq (h : Safe P g seed e U) (he : Fixed P g e) :
    locate P g seed = e := by
  let R (x : Phase) := Fixed P g x ∧ ∀ y, Fixed P g y → dist x seed ≤ dist y seed
  have hre : R e := by
    refine ⟨he, fun y hy => ?_⟩
    rcases le_total (dist e seed) (dist y seed) with h' | h'
    · exact h'
    · rw [(h y h').2 hy]
  have hrl : R (locate P g seed) := Classical.epsilon_spec ⟨e, hre⟩
  exact (h _ (hrl.2 _ he)).2 hrl.1

lemma Fixed.locate_self (h : Fixed P g e) : locate P g e = e :=
  (safe_self (U := univ) ⟨h.lives, fun _ _ => trivial⟩).locate_eq h

lemma Safe.hit (h : Safe P g seed e U) (he : Present a P g e) :
    Hit a P g seed U :=
  ⟨by rw [h.locate_eq he.toFixed]; exact he, by rw [h.locate_eq he.toFixed]; exact h⟩

end

/-! ## Red facts -/

/-- Facts when `Red a P g e r`. -/
structure RedFacts (a : ℕ) (P : ℝ) (g : Met) (e : Phase) (r : Rates) : Prop where
  unique {r' : Rates} (h : Red a P g e r') : r' = r
  read_eq : read a P g e = r
  present : Present a P g e
  lives (t : ℝ) : Lives g 0 e t
  outward (t : ℝ) : 0 < (ray g 0 e t).2 0
  echo (t : ℝ) : ray g 0 e (t + P) = rescale (Real.exp (-P * r.κ)) (ray g 0 e t)
  echo_turn (t : ℝ) : turn g e (t + P) = turn g e t + P * r.ω
  reg {k : ℕ∞ω} (hr : RayReg P g e k) (t : ℝ) : ContDiffAt ℝ k g (point g e t)

  /-- The normalized slow frame. -/
  slow_ok : Slow P g e r (slow P g e r)
  slow_diag : (angular (slow P g e r)).diag = 1
  slow_unique {J : Fin 2 → Phase} (hJ : Slow P g e r J) (hd : (angular J).diag = 1) :
    J = slow P g e r
  slow_positive (t : ℝ) :
    Positive (angular fun i => phaseD (pRay g) 0 e t (slow P g e r i))
  slow_taut (i : Fin 2) : taut e (slow P g e r i) = 0
  slow_ortho (i : Fin 2) : e.2 ⬝ᵥ (slow P g e r i).2 = 0
  slow_isotropic (i j : Fin 2) : dtaut (slow P g e r i) (slow P g e r j) = 0
  slow_dual :
    ∃ D : Phase →L[ℝ] V 2,
      (∀ i, D (slow P g e r i) = Pi.single i 1) ∧
      (∀ v i, D (phaseD (pRay g) 0 e P v) i = Real.exp (P * r.b i) * D v i) ∧
      D (0, e.2) = 0
  contact_eigen (i : Fin 2) {b : ℝ} (hb : b = r.b i ∨ b = r.κ - r.b i) :
    ∃ v : Phase, v ≠ 0 ∧ phaseD (pRay g) 0 e P v = Real.exp (P * b) • v ∧
      taut e v = 0 ∧ e.2 ⬝ᵥ v.2 = 0
  hyperbolic {v : Phase} (he : phaseD (pRay g) 0 e P v = v) : v = 0
  isolated : ∀ᶠ f in 𝓝 e, Fixed P g f → f = e

  nsmul {n : ℕ} (hn : 0 < n) : Red a (n • P) g e r
  slow_nsmul {n : ℕ} (hn : 0 < n) : slow (n • P) g e r = slow P g e r

  slots (hr : RayReg P g e (a + 2 : ℕ)) {d : Rates} (hd : d.normsOK) :
    Aligned P g r (readSlots a P g e d) ∧ seam (readSlots a P g e d) = e ∧
      (readSlots a P g e d 0).norms = d

/-! ## Alignment facts -/

/-- The angular phase column normalized to the bundle of directions. -/
def Slot.pCol (s : Slot a) (i : Fin 2) : Phase :=
  fderiv ℝ normed s.ray (s.col i)

/-- Facts when `Aligned P g r s`. -/
structure AlignedFacts (P : ℝ) (g : Met) (r : Rates) (s : ℝ → Slot a) : Prop where
  red : Red a P g (seam s) r
  rayReg : RayReg P g (seam s) (a + 2 : ℕ)
  pt (t : ℝ) : (s t).pt t = point g (seam s) t
  ray_eq (t : ℝ) :
    (s t).ray = rescale (rad (s 0).ray.2 * Real.exp (t * r.κ)) (ray g 0 (seam s) t)
  pRay_eq (t : ℝ) : normed (s t).ray = pRay g 0 (seam s) t
  pCol (i : Fin 2) (t : ℝ) :
    Real.exp (t * r.b i) • (s t).pCol i =
      (s 0).A i i • phaseD (pRay g) 0 (seam s) t (slow P g (seam s) r i)
  spin (t : ℝ) : (s t).spin = (s 0).spin + turn g (seam s) t - t * r.ω

  cd : ContDiff ℝ 3 s
  cd_of_reg {k : ℕ} (hr : RayReg P g (seam s) (a + k : ℕ)) :
    ContDiff ℝ (k + 1 : ℕ) s
  readSlots_eq : readSlots a P g (seam s) (s 0).norms = s
  unique {r' : Rates} {s' : ℝ → Slot a} (hs' : Aligned P g r' s')
      (he : seam s' = seam s) (hn : (s' 0).norms = (s 0).norms) :
      s' = s
  dilate {d : Rates} (hd : d.normsOK) : Aligned P g r (fun t => (s t).dilate d)
  readSlots_dilate {d : Rates} (hd : d.normsOK) :
      readSlots a P g (seam s) d = fun t => (s t).dilate (d.ratio (s 0).norms)
  nsmul {n : ℕ} (hn : 0 < n) : Aligned (n • P) g r s

/-! ## Smooth convergence and persistence

We use a parameter `x : E` (real Banach), an external index filter `l`,
and `i` suffixes for indexed families (as opposed to their limit).
Period, metric, chosen recurrent phase may depend on both parameter and
index.

`PlotAt` is joint convergence in the parameter and spacetime
variables, with regularity. Here we only ask for pointwise `PlotAt`
along the traced ray segment (or footprint for seed continuation), not
convergence on an open region.
-/

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Periodicity and convergence of periods. -/
structure Periods (m : ℕ) (l : Filter ι)
    (Pi : ι → E → ℝ) (gi : ι → E → Met)
    (P : E → ℝ) (g : E → Met) (x : E) : Prop where
  periodic : ∀ᶠ y in 𝓝 x, Function.Periodic (g y) (tx (P y) 0)
  eventually_periodic : ∀ᶠ y in l ×ˢ 𝓝 x, Function.Periodic (gi y.1 y.2) (tx (Pi y.1 y.2) 0)
  tends_period : TendsCAt m l Pi P x

/-- Smooth plotting with a converging choice of fixed phase, red at the base. -/
structure Follow (a m : ℕ) (l : Filter ι)
    (Pi : ι → E → ℝ) (gi : ι → E → Met) (ei : ι → E → Phase)
    (P : E → ℝ) (g : E → Met) (e : E → Phase) (x : E) : Prop
    extends Periods m l Pi gi P g x where
  present : Present a (P x) (g x) (e x)
  plot : ∀ t ∈ Icc 0 (P x), PlotAt m l gi g (x, point (g x) (e x) t)
  fixed : ∀ᶠ y in 𝓝 x, Fixed (P y) (g y) (e y)
  eventually_fixed : ∀ᶠ y in l ×ˢ 𝓝 x, Fixed (Pi y.1 y.2) (gi y.1 y.2) (ei y.1 y.2)
  continuous : ContinuousAt e x
  tendsto : Tendsto (fun y => ei y.1 y.2) (l ×ˢ 𝓝 x) (𝓝 (e x))

/-- Conclusions when `Follow` with `2 ≤ m`. -/
structure FollowFacts (a m : ℕ) (l : Filter ι)
    (Pi : ι → E → ℝ) (gi : ι → E → Met) (ei : ι → E → Phase)
    (P : E → ℝ) (g : E → Met) (e : E → Phase) (x : E) : Prop where
  present_near : ∀ᶠ y in 𝓝 x, Present a (P y) (g y) (e y)
  eventually_present : ∀ᶠ y in l ×ˢ 𝓝 x, Present a (Pi y.1 y.2) (gi y.1 y.2) (ei y.1 y.2)
  rayReg : ∀ᶠ y in 𝓝 x, RayReg (P y) (g y) (e y) m
  eventually_rayReg : ∀ᶠ y in l ×ˢ 𝓝 x, RayReg (Pi y.1 y.2) (gi y.1 y.2) (ei y.1 y.2) m
  plot_all (t : ℝ) : PlotAt m l gi g (x, point (g x) (e x) t)

  tends_e {k : ℕ} (hk : k + 1 ≤ m) : TendsCAt k l ei e x
  tends_read {k : ℕ} (hk : k + 2 ≤ m) :
      TendsCAt k l (fun i y => read a (Pi i y) (gi i y) (ei i y))
        (fun y => read a (P y) (g y) (e y)) x
  tends_slow {k : ℕ} (hk : k + 2 ≤ m) :
      TendsCAt k l (fun i y => slow (Pi i y) (gi i y) (ei i y)
        (read a (Pi i y) (gi i y) (ei i y)))
        (fun y => slow (P y) (g y) (e y) (read a (P y) (g y) (e y))) x
  tends_slots {k : ℕ} (hk : a + max k 2 ≤ m)
      {di : ι → E → Rates} {d : E → Rates} (hd : TendsCAt k l di d x)
      (ho : (d x).normsOK) (t : ℝ) :
      TendsCAt k l (fun i y =>
          readSlots a (Pi i y.1) (gi i y.1) (ei i y.1) (di i y.1) y.2)
        (fun y => readSlots a (P y.1) (g y.1) (e y.1) (d y.1) y.2) (x, t)

  residual : ∃ C : ℝ, ∀ᶠ y in l ×ˢ 𝓝 (x, e x),
      Lives (gi y.1 y.2.1) 0 y.2.2 (Pi y.1 y.2.1) ∧
      dist y.2.2 (ei y.1 y.2.1) ≤ C *
        dist y.2.2 (pRay (gi y.1 y.2.1) 0 y.2.2 (Pi y.1 y.2.1))

/-- Continuation using a safe seed (itself allowed to vary with no
regularity besides convergence). Gives access to `Follow`, for
smooth convergence. -/
structure SeedFollow (a m : ℕ) (l : Filter ι)
    (Pi : ι → E → ℝ) (gi : ι → E → Met) (bi : ι → E → Phase)
    (P : E → ℝ) (g : E → Met) (b : E → Phase) (x : E)
    (U : Set (V 4)) : Prop where
  hit : ∀ᶠ y in 𝓝 x, Hit a (P y) (g y) (b y) U
  eventually_hit : ∀ᶠ y in l ×ˢ 𝓝 x, Hit a (Pi y.1 y.2) (gi y.1 y.2) (bi y.1 y.2) U
  follow : Follow a m l Pi gi (fun i y => locate (Pi i y) (gi i y) (bi i y))
    P g (fun y => locate (P y) (g y) (b y)) x

/-! ## Variations -/

/-- Compatibility conclusion for derivatives `d` of rates and `w`
of slots in a family of alignments with fixed period. -/
structure Response (P : ℝ) (g : Met) (r : Rates) (s : ℝ → Slot a)
    (k : Met) (d : Rates) (w : ℝ → Slot a) : Prop where
  periodic : Function.Periodic w P
  lin_eq (t : ℝ) : HasDerivAt w (lin g r t (s t) k d (w t)) t
  rate_unique {v : ℝ → Slot a} {d' : Rates} (he : v P = v 0)
      (hv : ∀ t, HasDerivAt v (lin g r t (s t) k d' (v t)) t) : d' = d
  unique {v : ℝ → Slot a} {d' : Rates} (he : v P = v 0)
      (hv : ∀ t, HasDerivAt v (lin g r t (s t) k d' (v t)) t)
      (hn : (v 0).norms = (w 0).norms) : v = w

/-! ## Contract -/

class ReadingAPI : Prop where
  red {a : ℕ} {P : ℝ} {g : Met} {e : Phase} {r : Rates} :
      Red a P g e r → RedFacts a P g e r
  aligned {a : ℕ} {P : ℝ} {g : Met} {r : Rates} {s : ℝ → Slot a} :
      Aligned P g r s → AlignedFacts P g r s
  follow {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {a m : ℕ} {l : Filter ι}
      {Pi : ι → E → ℝ} {gi : ι → E → Met} {ei : ι → E → Phase}
      {P : E → ℝ} {g : E → Met} {e : E → Phase} {x : E} :
      Follow a m l Pi gi ei P g e x → 2 ≤ m →
      FollowFacts a m l Pi gi ei P g e x
  continue_seed {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {a m : ℕ} {l : Filter ι}
      {Pi : ι → E → ℝ} {gi : ι → E → Met} {bi : ι → E → Phase}
      {P : E → ℝ} {g : E → Met} {b : E → Phase} {x : E} {U : Set (V 4)}
      (hm : 2 ≤ m) (hp : Periods m l Pi gi P g x) (ho : IsOpen U)
      (hh : Hit a (P x) (g x) (b x) U)
      (hplot : ∀ f : Phase,
        dist f (b x) ≤ dist (locate (P x) (g x) (b x)) (b x) →
        ∀ t ∈ Icc 0 (P x), PlotAt m l gi g (x, point (g x) f t))
      (hc : ContinuousAt b x)
      (ht : Tendsto (fun y => bi y.1 y.2) (l ×ˢ 𝓝 x) (𝓝 (b x))) :
      SeedFollow a m l Pi gi bi P g b x U
  frame_variation {a : ℕ} {P : ℝ} {g : ℝ → Met} {r : ℝ → Rates}
      {s : ℝ → ℝ → Slot a} {y : ℝ} {k : Met} {d : Rates}
      (ha : ∀ᶠ z in 𝓝 y, Aligned P (g z) (r z) (s z))
      (hs : ∀ t, ContDiffAt ℝ 2 (fun p => s p.1 p.2) (y, t))
      (hg : ∀ t, ContDiffAt ℝ (a + 1 : ℕ) (fun p => g p.1 p.2) (y, (s y t).pt t))
      (hk : ∀ t, ∀ᶠ p in 𝓝 ((s y t).pt t), HasDerivAt (fun z => g z p) (k p) y)
      (hd : HasDerivAt r d y) :
      Response P (g y) (r y) (s y) k d (fun t => deriv (fun z => s z t) y)

export ReadingAPI (continue_seed frame_variation)

section
variable [ReadingAPI] {P : ℝ} {g : Met} {r : Rates}

lemma Red.facts {e : Phase} (h : Red a P g e r) : RedFacts a P g e r :=
  ReadingAPI.red h

lemma Aligned.facts {s : ℝ → Slot a} (h : Aligned P g r s) : AlignedFacts P g r s :=
  ReadingAPI.aligned h

end

lemma Follow.facts [ReadingAPI] [CompleteSpace E]
    {a m : ℕ} {l : Filter ι}
    {Pi : ι → E → ℝ} {gi : ι → E → Met} {ei : ι → E → Phase}
    {P : E → ℝ} {g : E → Met} {e : E → Phase} {x : E}
    (h : Follow a m l Pi gi ei P g e x) (hm : 2 ≤ m) :
    FollowFacts a m l Pi gi ei P g e x :=
  ReadingAPI.follow h hm

variable {m n : ℕ} {l : Filter ι}
  {Pi : ι → E → ℝ} {gi : ι → E → Met} {ei : ι → E → Phase}
  {P : E → ℝ} {g : E → Met} {e : E → Phase} {x : E}

lemma Periods.of_le (h : Periods m l Pi gi P g x) (hn : n ≤ m) :
    Periods n l Pi gi P g x :=
  { h with tends_period := h.tends_period.of_le (Nat.cast_le.mpr hn) }

lemma Follow.of_le (h : Follow a m l Pi gi ei P g e x) (hn : n ≤ m) :
    Follow a n l Pi gi ei P g e x :=
  { h with
      tends_period := (h.toPeriods.of_le hn).tends_period
      plot := fun t ht => (h.plot t ht).of_le (Nat.cast_le.mpr hn) }

lemma continue_center [ReadingAPI] [CompleteSpace E]
    {U : Set (V 4)} {r : Rates}
    (hm : 2 ≤ m) (hp : Periods m l Pi gi P g x) (ho : IsOpen U)
    (hr : Red a (P x) (g x) (e x) r) (hu : ∀ t ∈ Icc 0 (P x), point (g x) (e x) t ∈ U)
    (hplot : ∀ t ∈ Icc 0 (P x), PlotAt m l gi g (x, point (g x) (e x) t))
    (hc : ContinuousAt e x)
    (ht : Tendsto (fun y => ei y.1 y.2) (l ×ˢ 𝓝 x) (𝓝 (e x))) :
    SeedFollow a m l Pi gi ei P g e x U := by
  apply continue_seed hm hp ho ?_ ?_ hc ht
  · apply Safe.hit (safe_self ⟨hr.lives, ?_⟩) hr.facts.present
    rw [uIcc_of_le hr.pos.le]
    exact hu
  · intro f hf
    rw [hr.toFixed.locate_self, dist_self] at hf
    rw [dist_eq_zero.mp (le_antisymm hf dist_nonneg)]
    exact hplot

/-- Standard continuation, taking the base red phase itself as a constant seed. -/
lemma follow_locate [ReadingAPI] [CompleteSpace E] {b : Phase} {r : Rates}
    (hm : 2 ≤ m) (hp : Periods m l Pi gi P g x) (hr : Red a (P x) (g x) b r)
    (hplot : ∀ t ∈ Icc 0 (P x), PlotAt m l gi g (x, point (g x) b t)) :
    Follow a m l Pi gi (fun i y => locate (Pi i y) (gi i y) b)
      P g (fun y => locate (P y) (g y) b) x :=
  (continue_center (e := fun _ => b) (ei := fun _ _ => b) hm hp isOpen_univ hr
    (fun _ _ => trivial) hplot continuousAt_const tendsto_const_nhds).follow

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame
