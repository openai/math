module

public import OAI.MathematicalPhysics.NavierStokes.ViscosityControl.Events.Disjoint
public import OAI.MathematicalPhysics.NavierStokes.ViscosityControl.Holder
public import OAI.MathematicalPhysics.NavierStokes.ViscosityControl.Cost
import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.TubeLemmas
import OAI.MathematicalPhysics.NavierStokes.ViscosityControl.ControlProof
import OAI.MathematicalPhysics.NavierStokes.ViscosityControl.Pulse.Local

/-!
# From the stable singularity to the common initial velocity
-/

open OAI.Analysis.Fourier.WeightedSobolev OAI.Analysis.HeatKernel OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

/-! ## Transporting the stable hypothesis -/

open Set Filter
open scoped Real Topology

namespace ViscosityControl

open scoped FastVector FastLp FastSob

local notation "H" => Sobolev 3 R3

namespace Events

variable {X : Type*} [PseudoMetricSpace X]

section Placing

def pull (r s : ℝ) (b : R3) :=
  SobolevSolution.rescale (k := 3) (r / s)⁻¹ s⁻¹ (-(s⁻¹ • b))

variable {r s : ℝ}

theorem pull_push (hr : 0 < r) (hs : 0 < s) (b : R3) (f : H) :
    pull r s b (push r s b f) = f :=
  SobolevSolution.rescale_inv three (div_pos hr hs).ne' hs b f

theorem push_pull (hr : 0 < r) (hs : 0 < s) (b : R3) (f : H) :
    push r s b (pull r s b f) = f := by
  rw [push, pull, SobolevSolution.rescale_comp three _ _ (inv_pos.mpr hs) hs,
    mul_inv_cancel₀ (div_pos hr hs).ne', inv_mul_cancel₀ hs.ne', add_neg_cancel,
    SobolevSolution.rescale_one three, one_smul]

theorem cont_rescale {a s : X → ℝ} {b : X → R3} {f : X → H}
    (ca : Continuous a) (cs : Continuous s) (cb : Continuous b)
    (ps : ∀ x, 0 < s x) (cf : Continuous f) :
    Continuous (fun x => SobolevSolution.rescale (a x) (s x) (b x) (f x)) :=
  SobolevSolution.continuousOn_rescale.comp_continuous
    (ca.prodMk (cs.prodMk (cb.prodMk cf))) ps

theorem choose_scales {ν : X → ℝ} {target : X → Event}
    (cn : Continuous ν) (pn : ∀ x, 0 < ν x)
    (ct : Continuous target) (pt : ∀ x, 0 < (target x).1)
    (e : Event) (pe : 0 < e.1) :
    ∃ (r s : X → ℝ) (b : X → R3), Continuous r ∧ Continuous s ∧ Continuous b ∧
      (∀ x, 0 < r x) ∧ (∀ x, 0 < s x) ∧ (∀ x, ν x * s x ^ 2 = r x * 1) ∧
      ∀ x, move (r x) (s x) (b x) e = target x := by
  let r x := e.1 / (target x).1
  let s x := √(r x / ν x)
  have pr x := div_pos pe (pt x)
  have ps x := Real.sqrt_pos.mpr (div_pos (pr x) (pn x))
  have cr : Continuous r := continuous_const.div ct.fst (fun x => (pt x).ne')
  have cs : Continuous s := (cr.div cn (fun x => (pn x).ne')).sqrt
  refine ⟨r, s, fun x => e.2 - s x • (target x).2, cr, cs, by fun_prop, pr, ps, ?_, ?_⟩
  · intro x
    rw [mul_one]
    dsimp only [s]
    rw [Real.sq_sqrt (div_pos (pr x) (pn x)).le, mul_div_cancel₀ _ (pn x).ne']
  · intro x
    rw [move, sub_sub_cancel, inv_smul_smul₀ (ps x).ne']
    have time : e.1 / r x = (target x).1 := by
      rw [div_eq_iff (pr x).ne']
      exact (mul_div_cancel₀ _ (pt x).ne').symm
    rw [time]

variable [CompactSpace X]

theorem place_center (stable : StableSingularity)
    {ν : X → ℝ} {target : X → Event}
    (cn : Continuous ν) (pn : ∀ x, 0 < ν x)
    (ct : Continuous target) (pt : ∀ x, 0 < (target x).1) :
    ∃ (w : C(X, H)), (∀ x, Solenoidal (w x)) ∧
      ∃ D > 0, (∀ x, Hits D (ν x) (w x) (target x)) ∧
      ∃ ρ > 0, ∀ x, ∀ f ∈ sigmaBall (w x) ρ, ∃ d, Hits D (ν x) f d := by
  obtain ⟨p, hp, R, hR, C, hit⟩ := stable
  obtain ⟨e, he⟩ := hit p ⟨hp.solenoidal, by simpa⟩
  obtain ⟨r, s, b, cr, cs, cb, pr, ps, vis, event⟩ :=
    choose_scales cn pn ct pt e he.time_pos
  obtain ⟨D, hd, fee⟩ := uniform_fee C cr cs cb pr ps
  have ca := cr.div cs (fun x => (ps x).ne')
  let w (x : X) := push (r x) (s x) (b x) p
  have cw : Continuous w := cont_rescale ca cs cb ps continuous_const
  refine ⟨⟨w, cw⟩, fun x => SobolevSolution.solenoidal_rescale _ (ps x) _ hp.solenoidal,
    D, hd, ?_, ?_⟩
  · intro x
    rw [← event x]
    exact hits_push zero_lt_one (pr x) (ps x) (vis x) _ (fee x) he
  -- Nearby data pull back into the original ball uniformly.
  let back (x : X) (f : H) := pull (r x) (s x) (b x) f
  have ci := cs.inv₀ (fun x => (ps x).ne')
  have cback : Continuous (fun y : X × H => back y.1 y.2) :=
    cont_rescale
      ((ca.inv₀ (fun x => (div_pos (pr x) (ps x)).ne')).comp continuous_fst)
      (ci.comp continuous_fst)
      ((ci.smul cb).neg.comp continuous_fst)
      (fun y => inv_pos.mpr (ps y.1)) continuous_snd
  have eq x : back x (w x) = p := pull_push (pr x) (ps x) _ _
  obtain ⟨ρ, hρ, near⟩ := ReturningProfiles.tube cw (p := fun x f => dist (back x f) p < R)
    (fun x => ((cback.dist (continuous_const (y := p))).tendsto (x, w x)).eventually
      (gt_mem_nhds (by simpa only [eq, dist_self])))
  refine ⟨ρ, hρ, fun x f hf => ?_⟩
  have sol : Solenoidal (back x f) :=
    SobolevSolution.solenoidal_rescale _ (inv_pos.mpr (ps x)) _ hf.1
  obtain ⟨d, h⟩ := hit (back x f) ⟨sol, near x f hf.2⟩
  rw [← push_pull (pr x) (ps x) (b x) f]
  exact ⟨_, hits_push zero_lt_one (pr x) (ps x) (vis x) _ (fee x) h⟩

variable [StableCascade.EventTheory]

/-- "Transporting the stable neighborhood". For each target and viscosity
choose a rescaling to hit it exactly (using `choose_scales`, with `s=1/ℓ`),
pull back to the original ball to get the common envelope uniformly on
balls around the rescaled centers (using joint continuity instead of
estimating operator norms of the inverse transformations), then apply
the Hölder estimate. -/
theorem place (stable : StableSingularity)
    {ν : X → ℝ} {target : X → Event}
    (cn : Continuous ν) (pn : ∀ x, 0 < ν x)
    (ct : Continuous target) (pt : ∀ x, 0 < (target x).1)
    {ε : ℝ} (he : 0 < ε) :
    ∃ w : C(X, H), (∀ x, Solenoidal (w x)) ∧
      ∃ D > 0, ∃ ρ > 0, ∀ x, ∀ f ∈ sigmaBall (w x) ρ,
        ∃ d, Hits D (ν x) f d ∧ dist d (target x) < ε := by
  obtain ⟨w, sol, D, hd, center, r, hr, hit⟩ := place_center stable cn pn ct pt
  have : CompactSpace (range ν) := isCompact_iff_compactSpace.mp (isCompact_range cn)
  have pos : range ν ⊆ Ioi 0 := by rintro _ ⟨x, rfl⟩; exact pn x
  obtain ⟨M, γ, h⟩ := comparison pos hd
  obtain ⟨s, hs, cmp⟩ := h.threshold he
  refine ⟨w, sol, D, hd, min r s, lt_min hr hs, fun x f hf => ?_⟩
  obtain ⟨hr', hs'⟩ := lt_min_iff.mp hf.2
  obtain ⟨d, hit⟩ := hit x f ⟨hf.1, hr'⟩
  exact ⟨d, hit, cmp ⟨ν x, mem_range_self x⟩ hit (center x) hs'⟩

end Placing

end Events

/-!
## Robust realization of compact families of events

Following Paper V, "The common initial velocity",
up to the use of Brouwer. We do the stability-on-a-ball
argument uniformly over the compact family.
-/

open scoped ENNReal Pointwise

namespace Events

variable {K G : Set ℝ} {Q : Type} [MetricSpace Q]

/-! ### Applying preparation on the reciprocal compact set -/

def tailSet (S : Set ℝ) := insert 0 S⁻¹

theorem recip_pos {S : Set ℝ} (h : S ⊆ Ioi 0) : S⁻¹ ⊆ Ioi 0 :=
  fun x hx => show 0 < x from inv_pos.mp (h hx)

theorem Valid.good (ok : Valid K G) : G ⊆ Ioi 0 := by
  obtain ⟨_, hg, sub⟩ := ok.floor
  exact fun _ hx => hg.trans_le (sub hx)

theorem Valid.tail (ok : Valid K G) :
    IsCompact (tailSet G) ∧ tailSet G ⊆ Ici 0 ∧ Disjoint (tailSet G) K⁻¹ := by
  obtain ⟨g, hg, sub⟩ := ok.floor
  have closed : IsClosed (tailSet G) := by
    rw [tailSet, ← isOpen_compl_iff, ← singleton_union, compl_union]
    exact continuousOn_inv₀.isOpen_inter_preimage isOpen_compl_singleton ok.closed.isOpen_compl
  have bd : tailSet G ⊆ Icc 0 g⁻¹ := by
    rw [tailSet, ← image_inv_eq_inv]
    rintro x (rfl | ⟨y, hy, rfl⟩)
    · exact ⟨le_rfl, (inv_pos.mpr hg).le⟩
    · exact ⟨(inv_pos.mpr (show 0 < y from ok.good hy)).le, inv_anti₀ hg (sub hy)⟩
  refine ⟨isCompact_Icc.of_isClosed_subset closed bd, bd.trans Icc_subset_Ici_self,
    disjoint_left.mpr ?_⟩
  rintro x (rfl | h) hx
  · exact lt_irrefl (0 : ℝ) (recip_pos ok.positive hx)
  · exact disjoint_left.mp ok.disj h hx

variable (w : C(K × Q, H)) [CompactSpace Q]

/-- Apply preparation with the placed data on K and zero on G.
This uses preparation in `H³` directly on our compact set of reciprocal
viscosities (no interpolation across gaps). -/
theorem prepare [CompactSpace K]
    (ok : Valid K G) (sol : ∀ x, Solenoidal (w x))
    {ρ σ : ℝ} (hr : 0 < ρ) (hs : 0 < σ) :
    ∀ᶠ (δ : ℝ) in 𝓝[>] (0 : ℝ), ∀ P : Budget, ∃ a : C(Q, H), SmoothFamily a ∧
      (∀ q, Launch P.N P.χ P.h P.β (a q)) ∧
      (∀ (ν : K) q, δ < SobolevSolution.lifespan ν 1 (a q) ∧
        dist (SobolevSolution.solution ν 1 (a q) δ) (w (ν, q)) < ρ) ∧
      (∀ (ν : G) q, δ < SobolevSolution.lifespan ν 1 (a q) ∧
        dist (SobolevSolution.solution ν 1 (a q) δ) 0 < σ) := by
  obtain ⟨compact, pos, disj⟩ := ok.tail
  have : CompactSpace (tailSet G) := isCompact_iff_compactSpace.mp compact
  let X := K ⊕ (tailSet G)
  have pn (x : K) : 0 < x.val := ok.positive x.property
  have pp (x : K) := inv_pos.mpr (pn x)
  let c : C(X, ℝ) := ⟨Sum.elim (fun x => x.val⁻¹) Subtype.val,
    (continuous_subtype_val.inv₀ (fun x => (pn x).ne')).sumElim continuous_subtype_val⟩
  have apart (x : K) (y : tailSet G) : x.val⁻¹ ≠ y.val :=
    disj.symm.ne_of_mem (Set.inv_mem_inv.mpr x.property) y.property
  have hi : Function.Injective c := by
    rintro (x | x) (y | y) h
    · exact congrArg _ (Subtype.ext (inv_injective h))
    · exact (apart x y h).elim
    · exact (apart y x h.symm).elim
    · exact congrArg _ (Subtype.ext h)
  have pc : ∀ x, 0 ≤ c x := Sum.rec (fun x => (pp x).le) (fun x => pos x.property)
  let W : C(X × Q, H) := ContinuousMap.uncurry
    ⟨_, w.curry.continuous.sumElim (continuous_const (y := 0))⟩
  have z : Solenoidal (0 : H) := (HartleySpace.solenoidal_iff _).mpr (map_zero _)
  have sw : ∀ p, Solenoidal (W p) := by
    rintro ⟨x | x, q⟩
    · exact sol (x, q)
    · exact z
  have zero : ∀ p : X × Q, c p.1 = 0 → W p = 0 := by
    rintro ⟨x | x, q⟩ h
    · exact ((pp x).ne' h).elim
    · rfl
  have prep := relative_preparation 3 le_rfl X c pc hi Q ∅ 0 W (fun _ => z) sw
    (fun p h => zero p (h.resolve_right (notMem_empty _))) zero _ (lt_min hr hs)
  refine prep.mono fun δ spec P => ?_
  obtain ⟨a, y, _, _, smooth, launch, _, outcome, close⟩ :=
    spec P.N P.χ P.h P.high P.β P.pos
  have reached (ν : ℝ) (hν : 0 < ν) (x : X) (hx : c x = ν⁻¹) (q : Q) :
      δ < SobolevSolution.lifespan ν 1 (a q) ∧
      dist (SobolevSolution.solution ν 1 (a q) δ) (W (x, q)) < min ρ σ := by
    obtain ⟨life, eq⟩ := (outcome (x, q)).1 (by simpa only [hx] using inv_pos.mpr hν)
    dsimp only at life eq
    rw [hx, inv_inv] at life eq
    rw [eq]
    exact ⟨life, (ContinuousMap.dist_apply_le_dist (f := y) (g := W) _).trans_lt close⟩
  refine ⟨a, by simpa using smooth, by simpa using launch, fun ν q => ?_, fun ν q => ?_⟩
  · have h := reached ν (pn ν) (.inl ν) rfl q
    exact ⟨h.1, h.2.trans_le (min_le_left ..)⟩
  · have h := reached ν (ok.good ν.property)
      (.inr ⟨_, Or.inr (Set.inv_mem_inv.mpr ν.property)⟩) rfl q
    exact ⟨h.1, h.2.trans_le (min_le_right ..)⟩

/-! ### Stable global existence at all the viscosities in G -/

/-- Stability of regular reachability, plus an early-time bound (over a compact set). -/
theorem entry [CompactSpace K]
    (pos : K ⊆ Ioi 0) (a : C(Q, H)) {w : K × Q → H} {δ ρ : ℝ}
    (hd : 0 ≤ δ) (hr : 0 < ρ)
    (ok : ∀ (ν : K) q, δ < SobolevSolution.lifespan ν 1 (a q) ∧
      dist (SobolevSolution.solution ν 1 (a q) δ) (w (ν, q)) < ρ / 2) :
    ∃ r > 0, ∃ B, ∀ q f, dist f (a q) < r → ∀ ν : K, Entry δ ρ B ν f (w (ν, q)) := by
  obtain ⟨r, rpos, B, near⟩ := Pulse.uniform_compact (X := K × Q) three
    (continuous_subtype_val.comp continuous_fst) continuous_const
    (a.continuous.comp continuous_snd) (fun x => pos x.1.property)
    (fun x => (ok x.1 x.2).1) (half_pos hr)
  refine ⟨r, rpos, B, fun q f hf ν => ?_⟩
  have h t (ht : t ∈ Icc 0 δ) := near (ν, q) t ht (v := ν) (d := 1) (g := f) ht.1
    (by simpa [Prod.dist_eq, rpos])
  obtain ⟨hl, _, d⟩ := h δ ⟨hd, le_rfl⟩
  exact ⟨hl, (dist_triangle ..).trans_lt
    ((add_lt_add d (ok ν q).2).trans_eq (add_halves _)), fun t ht => (h t ht).2.1⟩

/-- How close to zero to prepare on G. Large viscosities will give
global existence by default; on the bounded part we use robustness
of entry to the small-data neighborhood. -/
theorem global_tol (ok : Valid K G) :
    ∃ σ > 0, ∀ (a : C(Q, H)) (δ : ℝ), 0 ≤ δ →
      (∀ (ν : G) q, δ < SobolevSolution.lifespan ν 1 (a q) ∧
        dist (SobolevSolution.solution ν 1 (a q) δ) 0 < σ) →
      ∃ r > 0, ∀ q, ∀ f, dist f (a q) < r → ∀ ν ∈ G, SobolevSolution.lifespan ν 1 f = ⊤ := by
  obtain ⟨η, he, small⟩ := small_data
  obtain ⟨g, hg, floor⟩ := ok.floor
  refine ⟨η * g / 2, half_pos (mul_pos he hg), fun a δ hd h => ?_⟩
  let cutoff := (1 + ‖a‖) / η
  let S := G ∩ Icc g cutoff
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_Icc.inter_left ok.closed)
  obtain ⟨r, hr, _, near⟩ := entry (K := S) (w := fun _ => 0)
    (fun _ hx => ok.good hx.1) a hd (mul_pos he hg)
    (fun ν => h ⟨ν.val, ν.property.1⟩)
  refine ⟨min r 1, lt_min hr zero_lt_one, ?_⟩
  intro q f hf ν hν
  obtain ⟨hr', h1⟩ := lt_min_iff.mp hf
  have lower : g ≤ ν := floor hν
  have pos := hg.trans_le lower
  rcases le_total cutoff ν with large | low
  · apply small ν pos f
    calc
      ‖f‖ ≤ dist f (a q) + ‖a q‖ := by
        rw [dist_eq_norm]
        exact norm_le_norm_sub_add ..
      _ < 1 + ‖a‖ := add_lt_add_of_lt_of_le h1 (a.norm_coe_le_norm q)
      _ ≤ η * ν := (div_le_iff₀' he).mp large
  · obtain ⟨life, enter, _⟩ := near q f hr' ⟨ν, hν, lower, low⟩
    apply restart_global pos hd life
    apply small ν pos
    rw [dist_zero_right] at enter
    exact enter.trans_le (mul_le_mul_of_nonneg_left lower he.le)

variable {a : C(Q, H)} {P : Budget}

/-- Use continuity of the stronger cost majorizing the Besov size
(no need for quasi-triangle estimates). -/
theorem stable_size (cheap : ∀ q, Launch P.N P.χ P.h P.β (a q)) :
    ∃ r > 0, ∀ q f, dist f (a q) < r → P.χ.besovLorentzQuasinorm P.h f < P.β := by
  apply ReturningProfiles.tube a.continuous
  intro q
  have c := P.χ.continuous_cost (polynomial_order three) P.high.le
  filter_upwards [((c.comp continuous_snd).tendsto (q, a q)).eventually
    (gt_mem_nhds ((cheap q).cost.trans (half_lt_self P.pos)))] with y h
  exact (P.χ.besovLorentzQuasinorm_le_cost (polynomial_order three) P.high.le y.2).trans_lt h

theorem preserveGlobal : PreserveGlobal := by
  intro K G _ ok Q _ _ w sol ρ hρ
  obtain ⟨σ, hσ, tolerate⟩ := global_tol (Q := Q) ok
  filter_upwards [prepare w ok sol (half_pos hρ) hσ, self_mem_nhdsWithin] with δ spec hd P
  change 0 < δ at hd
  obtain ⟨a, smooth, cheap, reach, good⟩ := spec P
  obtain ⟨g, hg, life⟩ := tolerate a δ hd.le good
  obtain ⟨s, hs, size⟩ := stable_size (P := P) cheap
  obtain ⟨r, hr, B, enter⟩ := entry ok.positive a hd.le hρ reach
  refine ⟨a, smooth, _, lt_min (lt_min hs hg) hr, fun q => ?_, B,
    fun q f hf => enter q f (lt_min_iff.mp hf.2).2⟩
  obtain ⟨_, hc, sub⟩ := smooth.support
  exact ⟨⟨(cheap q).solenoidal, smooth.smooth q,
    HasCompactSupport.of_support_subset_isCompact hc (sub q)⟩, (cheap q).moments,
    fun f hf => size q f (lt_min_iff.mp (lt_min_iff.mp hf.2).1).1,
    fun f hf => life q f (lt_min_iff.mp (lt_min_iff.mp hf.2).1).2⟩

/-! ### Return from the placed events to actual events -/

omit [CompactSpace Q] in
/-- The target approximation, also uniformly on a ball,
adding the elapsed regular time (`restart_hits`). -/
theorem stable_hits (pos : K ⊆ Ioi 0)
    {ε D ρ δ : ℝ} (hd : δ ∈ Ioo 0 (ε / 2)) (hD : 0 < D) (target : K × Q → Event)
    (placed : ∀ x, ∀ v ∈ sigmaBall (w x) ρ,
      ∃ e, Hits D x.1 v e ∧ dist e (target x) < ε / 2)
    {r B : ℝ} (reach : ∀ q, ∀ f ∈ sigmaBall (a q) r, ∀ ν : K, Entry δ ρ B ν f (w (ν, q))) :
    ∃ C > 0, ∀ q, ∀ f ∈ sigmaBall (a q) r, ∀ ν : K,
      ∃ e, Hits C ν f e ∧ dist e (target (ν, q)) < ε := by
  let L := HartleySpace.toBoundedContinuous (w := .polynomial 3) (E := R3)
  refine ⟨max (δ + D) (‖L‖ * B), lt_max_of_lt_left (add_pos hd.1 hD), ?_⟩
  intro q f hf ν
  have p : 0 < ν.val := pos ν.property
  obtain ⟨life, near_w, bound⟩ := reach q f hf ν
  have sol := (SobolevSolution.lwp ℝ order3 p 1).solenoidal hf.1 hd.1.le life
  obtain ⟨e, hit, near⟩ := placed (ν, q) _ ⟨sol, near_w⟩
  refine ⟨_, restart_hits p hd.1.le life (le_max_left ..) ?_ hit, ?_⟩
  · intro t ht x
    exact le_max_of_le_right ((HartleySpace.norm_apply_le order3 ..).trans
      ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (bound t ht) (norm_nonneg L))))
  · refine lt_of_le_of_lt (dist_triangle _ e _) ?_
    have eq : dist (δ + e.1, e.2) e = δ := by
      simp [Prod.dist_eq, abs_of_pos hd.1, hd.1.le]
    rw [eq]
    exact (add_lt_add hd.2 near).trans_eq (add_halves _)

/-! ### Realization -/

variable [CompactSpace K]

structure Robust (P : Budget) (G : Set ℝ) (a : H) (r : ℝ) (curve : H → C(K, Event)) :
    Prop extends Guard P G a r where
  events : EventField (sigmaBall a r) curve

variable [StableCascade.EventTheory]

/-- Continuous family of prepared centers `a` for an entire family `W`
of target event curves on K. Desired accuracy, moment/size budget and
global-existence constraints. `curve` gives the actual events from each
launch datum. -/
theorem realize (stable : StableSingularity) (ok : Valid K G) (P : Budget)
    (W : Q → C(K, Event)) (cw : Continuous W) (pw : ∀ q ν, 0 < (W q ν).1)
    {ε : ℝ} (he : 0 < ε) :
    ∃ a : C(Q, H), ∃ r > 0, ∃ curve : H → C(K, Event),
      Continuous (fun q => curve (a q)) ∧
      (∀ q, Robust P G (a q) r curve) ∧
      ∀ q, ∀ f ∈ sigmaBall (a q) r, dist (curve f) (W q) < ε := by
  let target (x : K × Q) := W x.2 x.1
  have ct : Continuous target := by unfold target; fun_prop
  obtain ⟨w, sol, D, hD, ρ, hρ, placed⟩ := place stable
    (continuous_subtype_val.comp continuous_fst) (fun x => ok.positive x.1.property)
    ct (fun x => pw x.2 x.1) (half_pos he)
  obtain ⟨δ, hd, prep⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT (half_pos he))).and
    (preserveGlobal K G ok Q w sol ρ hρ)).exists
  obtain ⟨a, _, r, hr, safe, _, reach⟩ := prep P
  obtain ⟨C, hc, hit⟩ := stable_hits w ok.positive hd hD target placed reach
  -- Choose the event curves on the union of launch neighborhoods.
  let U := {f | ∃ q, f ∈ sigmaBall (a q) r}
  have hits (f : H) (hf : f ∈ U) (ν : K) : ∃ e, Hits C ν f e := by
    obtain ⟨q, hf⟩ := hf
    obtain ⟨e, hit, _⟩ := hit q f hf ν
    exact ⟨e, hit⟩
  obtain ⟨curve, events⟩ := eventField ok.positive hc hits
  refine ⟨a, r, hr, curve, events.continuous_curves.comp_continuous a.continuous
    (fun q => ⟨q, (safe q).solenoidal, by simpa⟩),
    fun q => ⟨safe q, events.mono (fun _ h => ⟨q, h⟩)⟩,
    fun q f hf => (ContinuousMap.dist_lt_iff he).mpr fun ν => ?_⟩
  obtain ⟨e, hit, near⟩ := hit q f hf ν
  rw [events.unique ⟨q, hf⟩ ν hit]
  exact near

end Events

/-!
## Prescribing first singularities

* Apply the compact family result and make the readings exact.
* Deduce ray alternation from first events.
* Apply IV to discharge the stable singularity hypothesis.
-/

namespace Events

variable {K G : Set ℝ}

section
variable [CompactSpace K]

theorem accuracy (target : C(K, Event)) (pos : ∀ ν, 0 < (target ν).1)
    {ε : ℝ} (he : 0 < ε) :
    ∃ r > 0, ∀ ν, ∀ v : C(K, Event), dist v target < r →
      0 < (v ν).1 ∧ discrepancy (v ν) (target ν) < ε := by
  apply ReturningProfiles.tube continuous_const
  intro ν
  let test (p : K × C(K, Event)) := ((p.2 p.1).1, discrepancy (p.2 p.1) (target p.1))
  have ct : Continuous test := by unfold test discrepancy; fun_prop
  have zero : (test (ν, target)).2 < ε := by simpa [test, discrepancy]
  exact (ct.tendsto (ν, target)) (prod_mem_nhds (lt_mem_nhds (pos ν)) (gt_mem_nhds zero))

variable [StableCascade.EventTheory]

/-- Apply `realize` to the family of perturbations of a single target
designed by `exact_reading`. The linear observations are exact at some
parameter (and we take L incorporating the desired point evaluations). -/
theorem prescribe (stable : StableSingularity) (ok : Valid K G) (P : Budget)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : C(K, Event) →L[ℝ] E)
    (target : C(K, Event)) (pos : ∀ ν, 0 < (target ν).1)
    {ε : ℝ} (he : 0 < ε) :
    ∃ a : H, ∃ r > 0, ∃ curve : H → C(K, Event), Robust P G a r curve ∧
      (∀ f ∈ sigmaBall a r, ∀ ν, discrepancy (curve f ν) (target ν) < ε) ∧
      L (curve a) = L target := by
  obtain ⟨d, hd, acc⟩ := accuracy target pos he
  obtain ⟨R, _, δ, hδ, W, cw, near, correct⟩ := exact_reading L target (d / 2) (half_pos hd)
  have := FiniteDimensional.proper_real E
  have pt q ν := (acc ν _ ((near q).trans (half_lt_self hd))).1
  obtain ⟨a, r, hr, curve, cont, robust, close⟩ :=
    realize stable ok P W cw pt (lt_min hδ (half_pos hd))
  obtain ⟨q, eq⟩ := correct _ cont (fun q =>
    (close q _ ⟨(robust q).solenoidal, by simpa⟩).trans_le (min_le_left ..))
  refine ⟨a q, r, hr, curve, robust q, fun f hf ν => (acc ν _ ?_).2, eq⟩
  apply (dist_triangle _ (W q) _).trans_lt
  simpa using add_lt_add ((close q f hf).trans_le (min_le_right ..)) (near q)

theorem conditionalEvents : ConditionalEvents := by
  intro stable K _ _ positive F target pos G closed floor disj ε he N χ h hh β hb m L
  have ok : Valid K G := ⟨positive, closed, floor, disj⟩
  let P : Budget := ⟨N, χ, h, β, hh, hb⟩
  let evals : C(K, Event) →L[ℝ] (F → Event) :=
    ContinuousLinearMap.pi (fun ν => ContinuousMap.evalCLM ℝ ν.1)
  obtain ⟨a, r, hr, curve, h, approx, exactVals⟩ :=
    prescribe stable ok P (L.prod evals) target pos he
  refine ⟨a, h.toTestCenter, h.moments, r, hr, curve, h.size, h.events, approx,
    fun ν hν => ?_, congrArg Prod.fst exactVals, h.life⟩
  exact congrFun (congrArg Prod.snd exactVals) ⟨ν, hν⟩

end

/-! ### Finite viscosities and ray alternation -/

theorem finite_floor (gf : G.Finite) (gp : G ⊆ Ioi 0) : ∃ g > 0, G ⊆ Ici g := by
  rcases G.eq_empty_or_nonempty with rfl | ne
  · exact ⟨1, zero_lt_one, empty_subset _⟩
  · obtain ⟨g, mem, least⟩ := gf.isCompact.exists_isLeast ne
    exact ⟨g, gp mem, fun _ h => least h⟩

theorem nonzero {a : H} {C ν : ℝ} (hν : 0 < ν) {e : Event} (h : Hits C ν a e) : a ≠ 0 := by
  obtain ⟨η, he, small⟩ := small_data
  intro eq
  have life := small ν hν a (by rw [eq, norm_zero]; exact mul_pos he hν)
  rw [h.life] at life
  exact (EReal.coe_lt_top _).ne life

theorem valid_inverse {B : Set ℝ} (gf : G.Finite) (bp : B ⊆ Ioi 0) (gp : G ⊆ Ioi 0)
    (disj : Disjoint G B) : Valid B⁻¹ G⁻¹ :=
  ⟨recip_pos bp, gf.inv.isClosed, finite_floor gf.inv (recip_pos gp),
    disjoint_left.mpr fun _ hg hb => disjoint_left.mp disj hg hb⟩

/-- From reciprocal viscosity to amplitude. -/
def amplitude (B : Set ℝ) : ↥(B⁻¹) ≃ B := (Equiv.inv ℝ).subtypeEquiv fun _ => Iff.rfl

theorem nonempty_budget : Nonempty Budget := by
  obtain ⟨χ⟩ := Dyadic.inhabited
  exact ⟨0, χ, ⊤, 1, by simp, zero_lt_one⟩

/-- To cover the case of no desired breakdown, take small but nonzero data. -/
theorem all_global (p : Budget) (ok : Valid K G) {v : H} (sol : Solenoidal v) (ne : v ≠ 0) :
    ∃ a, a ≠ 0 ∧ ∃ r > 0, Guard p G a r := by
  obtain ⟨η, hη, small⟩ := small_data
  obtain ⟨g, hg, floor⟩ := ok.floor
  let C := 2 * p.χ.bound
  let U := {f : H | ‖f‖ < η * g ∧ C * ‖f‖ < p.β}
  have ho : IsOpen U :=
    (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt (continuous_const.mul continuous_norm) continuous_const)
  have lim : Tendsto (fun c : ℝ => c • v) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (continuousWithinAt_id (x := (0 : ℝ)) (s := {0}ᶜ)).tendsto.smul_const v
  have h0 : 0 ∈ U := by simpa [U, p.pos] using mul_pos hη hg
  obtain ⟨c, hc, ne'⟩ := ((lim.eventually (eventually_mem_set.mpr (ho.mem_nhds h0))).and
    self_mem_nhdsWithin).exists
  have hs : Solenoidal (c • v) := by
    rw [HartleySpace.solenoidal_iff, map_smul, (HartleySpace.solenoidal_iff _).mp sol]
  obtain ⟨a, ⟨ha, hn⟩, s, dif, comp, mom⟩ :=
    mem_closure_iff.mp (HartleySpace.mem_closure_solenoidal p.N hs) (U \ {0})
      (ho.sdiff isClosed_singleton) ⟨hc, smul_ne_zero ne' ne⟩
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds ha)
  refine ⟨a, hn, r, hr, ⟨s, dif, comp⟩, mom, fun f hf =>
    (p.χ.besovLorentzQuasinorm_bound order3 p.high.le f).trans_lt (sub hf.2).2, fun f hf ν hν => ?_⟩
  exact small ν (hg.trans_le (floor hν)) _ ((sub hf.2).1.trans_le
    (mul_le_mul_of_nonneg_left (floor hν) hη.le))

theorem global_amp {α : ℝ} (p : 0 < α) {f : H}
    (h : SobolevSolution.lifespan α⁻¹ 1 f = ⊤) : SobolevSolution.lifespan 1 1 (α • f) = ⊤ := by
  rw [EReal.eq_top_iff_forall_lt]
  intro t
  have vis : 1 * 1 ^ 2 = α * α⁻¹ := by simp [p.ne']
  rw [← push_amp, push, (resize (inv_pos.mpr p) p zero_lt_one vis).lifespan_iff three, h]
  exact EReal.coe_lt_top _

variable [StableCascade.EventTheory]

theorem finite_viscosities (stable : StableSingularity)
    [Fintype K] (ok : Valid K G) (p : Budget)
    (target : K → Event) (pos : ∀ ν, 0 < (target ν).1) :
    ∃ a : H, a ≠ 0 ∧ ∃ r > 0, Guard p G a r ∧ ∃ C > 0,
      (∀ ν : K, Hits C ν a (target ν)) ∧
      (∀ f ∈ sigmaBall a r, ∀ ν : K, ∃ e, Hits C ν f e) := by
  cases isEmpty_or_nonempty K
  · obtain ⟨v, hv, _, hr, _, hit⟩ := stable
    obtain ⟨_, h⟩ := hit v ⟨hv.solenoidal, by simpa⟩
    obtain ⟨a, ne, r, h, safe⟩ := all_global p ok hv.solenoidal (nonzero zero_lt_one h)
    exact ⟨a, ne, r, h, safe, 1, zero_lt_one, isEmptyElim, fun _ _ => isEmptyElim⟩
  case inr hk =>
    obtain ⟨a, ha, mom, r, hr, curve, size, events, _, eq, _, good⟩ :=
      conditionalEvents stable K (nonempty_coe_sort.mp hk) ok.positive Finset.univ
        ⟨target, continuous_of_discreteTopology⟩ pos G ok.closed ok.floor ok.disj 1 zero_lt_one
        p.N p.χ p.h p.high p.β p.pos 0 0
    obtain ⟨C, hc, first⟩ := events.first
    have hit (ν : K) : Hits C ν a (target ν) :=
      (show curve a ν = target ν from eq ν (Finset.mem_univ _)) ▸
        (first a ⟨ha.solenoidal, by simpa⟩ ν).toHits
    obtain ⟨ν⟩ := hk
    exact ⟨a, nonzero (ok.positive ν.property) (hit ν), r, hr, ⟨ha, mom, size, good⟩, C, hc, hit,
      fun f hf ν => ⟨_, (first f hf ν).toHits⟩⟩

/-- Ray alternation: change units as in the comparison estimate, from
viscosity `1/α` and data `f` to viscosity `1` and data `α • f`.
Rescale target times accordingly before applying `finite_viscosities`. -/
theorem conditionalRays : ConditionalRays := by
  intro stable B G bf gf bp gp disj target pos
  let := bf.inv.fintype
  let W (ν : ↥(B⁻¹)) := normalized ν.val⁻¹ (target (amplitude B ν))
  have ok := valid_inverse gf bp gp disj
  obtain ⟨p⟩ := nonempty_budget
  obtain ⟨a, ne, r, hr, safe, C, _, hit, bad⟩ := finite_viscosities stable ok p W
    (fun ν => mul_pos (bp ν.property) (pos _))
  obtain ⟨D, hd, scale⟩ := normalize ok.positive C
  refine ⟨a, ne, safe.toTestCenter, r, hr, D, hd, ?_, ?_, ?_⟩
  · intro α
    obtain ⟨ν, rfl⟩ := (amplitude B).surjective α
    have eq : normalized ν (W ν) = target (amplitude B ν) :=
      Prod.ext (mul_inv_cancel_left₀ (show 0 < ν.val from ok.positive ν.property).ne' _) rfl
    rw [← eq]
    exact (scale ν (hit ν)).first zero_lt_one
  · intro f hf α hα
    obtain ⟨ν, eq⟩ := (amplitude B).surjective ⟨α, hα⟩
    obtain ⟨e, hit⟩ := bad f hf ν
    rw [← show ν.val⁻¹ = α from congrArg Subtype.val eq]
    exact ⟨_, (scale ν hit).first zero_lt_one⟩
  · intro f hf α hα
    exact global_amp (gp hα) (safe.life f hf _ (Set.inv_mem_inv.mpr hα))

theorem firstEvents [StableCascade.StableSingularityTheorem] : PrescribedFirstSingularities :=
  conditionalEvents (stable_of_IV StableSingularityTheorem.result)

theorem firstRays [StableCascade.StableSingularityTheorem] : AlternationOnRay :=
  conditionalRays (stable_of_IV StableCascade.StableSingularityTheorem.result)

end Events
end ViscosityControl

end

end OAI.MathematicalPhysics.NavierStokes
