module

public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Wall.KeyComponentsOfSolution
import OAI.Analysis.AsymptoticField.AnalyticDisc.Solve
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PropagatingRegionalPairEstimates
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.OpVert


open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.AsymptoticField OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField Packet Set
open scoped FastPack Pointwise

namespace Wall

/-! ## Iteration -/

section

variable [Scale]
variable (s : Scene) (m : ElasticDrive.Rows) (c : Mom)

/-- Place active moment changes on the blocks. -/
def rows : Block → Mom
  | .core => m .core
  | .spin => m .spin
  | .cap => c
  | .inner | .reserve | .outer => 0

/-- Pressure correction through the given bank level. -/
def shimP : Bank → Ypk
  | .core => priY ((m .core).g - (s.engine.rows .core).g)
  | .spin => liftY (intY .core ((m .core).g - (s.engine.rows .core).g)) +
      (priY ((m .spin).g - (s.engine.rows .spin).g) - s.engine.elastic)

/-- Corrections to add to Engine rows, to match actual moment changes
(only upon averaging for the flux). -/
def shim (b : Bank) : Mom :=
  ((m b).n - (s.engine.rows b).n, mean ((m b).j - (s.engine.rows b).j), shimP s m b)

/-- Pressure gap from Engine plus shims *as fed in*, with actual cap. -/
def gap [AxisymmetricTransport] [Vacuum] : Skt :=
  inner s + intY .cap c.g

/-- Update all trials from scene and moment responses. -/
def update [AxisymmetricTransport] [Vacuum] [ElasticDrive.Base] (f : Skt) : Trial :=
  (f - normalize area (gap s c), (c.n, mean c.j, c.g), shim s m)

end

section

variable [Scale] [Challenge] [Capacity] [AxisymmetricTransport] [Spool]

/-- Moment responses at the banks. -/
def response (p : Source) (s : Duo Scene) (w : World) : ElasticDrive.Rows
  | .core => p.rows s w .core
  | .spin => p.rows s w .spin

variable [Vacuum] [ElasticDrive.Base]

/-- After casting a scene for the given source and trial, apply this to update the trial. -/
def advance (p : Source) (t : Duo Trial) (s : Duo Scene) : Duo Trial :=
  fun w => update (s w) (response p s w) (p.rows s w .cap) (t w).force

end

/-!
## Algebra of three-threshold profiles
-/

namespace Profile

variable [Scale] [Challenge]

variable {X Y : Type} {X₀ Y₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X]
  [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [Frame Y]
  {a : Tile X} {b : Tile Y} {f f' : Duo (Packet a)} {g m v g' m' v' : ℝ}

theorem mono (hf : Profile f g m v) (hg : g ≤ g') (hm : m ≤ m') (hv : v ≤ v') :
    Profile f g' m' v' :=
  ⟨hf.fits.mono hg, hf.mid.le hm, hf.far.le hv⟩

theorem add (hf : Profile f g m v) (hf' : Profile f' g' m' v') :
    Profile (f + f') (max g g') (max m m') (max v v') :=
  ⟨hf.fits.add hf'.fits, hf.mid.cadd hf'.mid, hf.far.cadd hf'.far⟩

theorem sub (hf : Profile f g m v) (hf' : Profile f' g' m' v') :
    Profile (f - f') (max g g') (max m m') (max v v') :=
  ⟨hf.fits.sub hf'.fits, hf.mid.csub hf'.mid, hf.far.csub hf'.far⟩

theorem smul (hf : Profile f g m v) (r : 𝓡) :
    Profile (r • f) (‖r‖ * g) (‖r‖ * m) (‖r‖ * v) :=
  ⟨hf.fits.smul r, hf.mid.smul r, hf.far.smul r⟩

theorem vert [Panel a] [Panel b] {L : Packet a → Packet b} (hf : Profile f g m v) (hL : Vert L) :
    Profile (fun w => L (f w)) g m v :=
  ⟨hL.fits hf.fits, hL.dWOver_local hf.mid (by simp +contextual [Mid]),
    hL.dWOver_local hf.far (by simp +contextual [Far])⟩

theorem flat (hf : Fits f g) : Profile f g g g :=
  ⟨hf, hf.bound.restrict (subset_univ _), hf.bound.restrict (subset_univ _)⟩

end Profile

/-! ## Stability of the wall normalization -/

section

variable [Scale] [Challenge]

section

variable {X : Type} {X₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {b : Tile X} {f : Duo (Packet b)} {s : Set X} {v : X → Wt} {A : Cost}

theorem over_am (hf : DWOver f v s A) : DWOver (fun w => am (f w)) v s A := by
  refine hf.map Packet.am (fun p hp x hx hs i => ?_)
  rw [am_apply, TrigonometricField.smul_apply, norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (Label.norm_am_le i)).trans (hp x hx hs i)

theorem fits_am [Frame X] {k} (hf : Fits f k) : Fits (fun w => am (f w)) k :=
  ⟨over_am hf.bound, fun w => (hf.good w).scale _ (by simp)⟩

end

variable {a : Skt} {f : Duo Skt} {k : ℝ}

theorem do_normalize (ha : Clear (fun _ => a) 1) {s} (hf : DO f s k) :
    DO (fun w => normalize a (f w)) s k := by
  have hm : DO (fun w => mean (f w)) s k := hf.part _
  exact (((ha.bound.restrict (subset_univ _)).cmul hm).csub
    ((over_am hf).smul (1 / 2 : 𝓡))).le (by rw [col_half_norm, one_mul, max_self])

theorem fits_normalize (ha : Clear (fun _ => a) 1) (hf : Fits f k) :
    Fits (fun w => normalize a (f w)) k :=
  ((ha.mul_fits hf.mean).sub ((fits_am hf).smul (1 / 2))).mono
    (by rw [col_half_norm, one_mul, max_self])

end

/-! ## Strict mapping estimates -/

/-! ### Column forcing

Decompose the new forcing into

1. the residual of the column inversion
2. the Engine inertia error
3. the normalization of the cap response error
4. the correction from actual (tapered) vs central area on the bending term.

This organization avoids having to save a power on the column solution
or its bending term individually.
-/

section

variable [Scale]

theorem normalize_add (a f g : Skt) :
    normalize a (f + g) = normalize a f + normalize a g := by
  unfold normalize
  rw [map_add, map_add, mul_add, smul_add, add_sub_add_comm]

variable [KPop] [DPop]

theorem decomposition [AxisymmetricTransport] [Vacuum]
    [ElasticDrive.Base] (s : Scene) (c : Mom) (x f : Skt) :
    f - normalize area (gap s c) =
      f - column x -
      (normalize area (inner s) - dt (dt x)) -
      normalize area (intY .cap (c.g + liftY (bend x))) +
      (area - MW • 1) * mean (bend x) := by
  rw [gap, column, map_add, intY_lift_one .cap rfl, normalize_add, normalize_add, sub_mul]
  unfold normalize
  abel

end

section

variable [Scale] [Challenge]

theorem combine {f : Duo Skt} {s k} (h : DO f s k) (h' : DO f sᶜ k) :
    DO f univ k where
  all w x hx _ := by
    by_cases hs : x ∈ s
    · exact h.all w x hx hs
    exact h'.all w x hx hs
  diff x hx _ := by
    by_cases hs : x ∈ s
    · exact h.diff x hx hs
    exact h'.diff x hx hs

variable [KPop] [DPop] [ElasticDrive.Base] [AreaLaw]

theorem taper [BankPopBounds] {x} (hx : Predicted x) :
    Fits (fun w => (area - MW • 1) * mean (bend (x w))) (prad (-0.05)) := by
  have a : Clear (fun _ => area - MW • 1) 1 :=
    ((Clear.const AreaLaw.pale).sub (Clear.one.smul MW)).mono
      (by rw [BankPopBounds.norm_MW, one_mul, max_self])
  have b : DO (fun w => mean (bend (x w))) Far (prad (-0.05)) := hx.bend_far.part _
  refine ⟨combine (((a.bound.restrict (subset_univ _)).cmul b).le (by tfast)) ?_,
    (a.mul_fits hx.bend.mean).good⟩
  exact ((DWOver.const AreaLaw.center).cmul
    (hx.bend.mean.bound.restrict (subset_univ _))).le (by tfast)

theorem capError {s c x} (hc : CapReturn s c) (hx : Pattern s x) :
    Profile (fun w => normalize area (intY .cap ((c w).g + liftY (bend (x w)))))
      (hrad 0.015) (hrad (-0.055)) (prad (-0.025)) := by
  have h := (hc.g hx).vert (vert_intY .cap)
  have a := Clear.const AreaLaw.pale
  exact ⟨fits_normalize a h.fits, do_normalize a h.mid, do_normalize a h.far⟩

variable [AxisymmetricTransport] [Vacuum]

theorem drift {s x} (hs : Scene.Bounds s) (hi : Inertia s) (hx : Pattern s x) :
    Profile (fun w => normalize area (inner (s w)) - dt (dt (x w)))
      1 (hrad (-0.06)) (prad (-0.012)) := by
  refine ⟨?_, hi.mid hx, hi.far hx⟩
  have p := ((vert_dipY 1).fits (hs.dp .spin)).sub hs.dop
  rw [Scene.pCost] at p
  exact ((fits_normalize (.const AreaLaw.pale) p).sub hx.size.dt.dt).mono (by tfast)

theorem forcing [BankPopBounds] {s f x c}
    (hs : Scene.Bounds s) (hi : Inertia s) (hx : Pattern s x)
    (hf : Solution f x) (hc : CapReturn s c) :
    ForceOK (emissionTimescale • (fun w => f w - normalize area (gap (s w) (c w)))) := by
  simp only [fun w => decomposition (s w) (c w) (x w) (f w)]
  exact ((((hf.residual.sub (drift hs hi hx)).sub (capError hc hx)).add
    (.flat (taper hf.toPredicted))).smul emissionTimescale).mono (by tfast) (by tfast) (by tfast)

end

/-! ### Shims

For re-fitting cap trials, bending itself fits. For spin bank pressure
shim we count compact errors in both banks plus spin padding error at the
level of **accumulated** pressure. In fact there we need the shim through
the spin bank *including* subtraction of the elasticity.
-/

section

variable [Scale] [Challenge]

theorem capOK [KPop] [DPop] {s x c}
    (hx : Pattern s x) (hc : CapReturn s c) :
    CapOK (emissionTimescale • (fun w => ((c w).n, mean (c w).j, (c w).g) : Duo Mom)) := by
  have h := hc.g hx
  have e : (fun w => (c w).g) =
      (fun w => (c w).g + liftY (bend (x w))) - (fun w => liftY (bend (x w))) :=
    funext fun _ => (add_sub_cancel_right _ _).symm
  refine ⟨(hc.n.smul emissionTimescale).mono
    (by tfast), (hc.j.smul emissionTimescale).mono (by tfast), ?_, ?_⟩
  · change Fits (emissionTimescale • (fun w => (c w).g)) _
    rw [e]
    exact ((h.fits.sub (vert_liftY.fits hx.bend)).smul emissionTimescale).mono (by tfast)
  · change DO (emissionTimescale • (fun w => (c w).g)) _ _
    rw [e]
    exact ((h.far.csub (vert_liftY.dWOver_local hx.bend_far
      (by simp +contextual [Far]))).smul emissionTimescale).le (by tfast)

theorem shimOK {s : Duo Scene} {m : Duo ElasticDrive.Rows} {r p : Duo Mom}
    (hc : AgreeMom (fun w => m w .core) (fun w => (s w).engine.rows .core))
    (hr : AgreeMom r (fun w => (s w).engine.rows .spin))
    (hp : SpinReturn s p) (e : ∀ w, m w .spin = r w + p w) (b) :
    ShimOK (emissionTimescale • (fun w => shim (s w) (m w) b)) := by
  cases b with
  | core =>
    exact ⟨(hc.n.smul emissionTimescale).mono
      (by tfast), (hc.j.smul emissionTimescale).mono (by tfast),
      ((Profile.flat (vert_priY.fits hc.g)).smul emissionTimescale).mono
        (by tfast) (by tfast) (by tfast)⟩
  | spin =>
    let u w := (s w).engine.rows .spin
    let v w := liftY (intY .core ((m w .core).g - ((s w).engine.rows .core).g))
    have g : (fun w => shimP (s w) (m w) .spin) =
        v + (fun w => priY ((r w).g - (u w).g)) +
          (fun w => priY (p w).g - (s w).engine.elastic) := by
      funext w
      rw [shimP, e]
      change v w + (priY ((r w).g + (p w).g - (u w).g) - _) = _ + _ + _
      rw [add_sub_right_comm (r w).g, map_add, add_sub_assoc, add_assoc]
    constructor
    · have d (w) : (m w .spin).n - (u w).n = (r w).n - (u w).n + (p w).n := by
        rw [e]; exact add_sub_right_comm _ _ _
      change Fits (emissionTimescale • (fun w => (m w .spin).n - (u w).n)) _
      simp only [d]
      exact ((hr.n.add hp.n).smul emissionTimescale).mono (by tfast)
    · have d (w) : (m w .spin).j - (u w).j = (r w).j - (u w).j + (p w).j := by
        rw [e]; exact add_sub_right_comm _ _ _
      change Fits (emissionTimescale • (fun w => mean ((m w .spin).j - (u w).j))) _
      simp only [d, map_add]
      exact ((hr.j.add hp.j).smul emissionTimescale).mono (by tfast)
    · change Profile (emissionTimescale • (fun w => shimP (s w) (m w) .spin)) _ _ _
      rw [g]
      have hv := vert_liftY.fits ((vert_intY .core).fits hc.g)
      exact (((Profile.flat (hv.add (vert_priY.fits hr.g))).add hp.g).smul emissionTimescale).mono
        (by tfast) (by tfast) (by tfast)

end

/-! ### Collecting the strict estimates -/

theorem filter_core : (Finset.univ.filter fun i => awake .core i) = {.rc} := by decide

theorem filter_cap : (Finset.univ.filter fun i => awake .cap i) = {.pad} := by decide

theorem filter_spin : (Finset.univ.filter fun i => awake .spin i) = {.rc, .pad} := by decide

theorem strict [Scale] [Challenge] [Capacity]
    [AxisymmetricTransport] [Vacuum] [ElasticDrive.Base] [Spool]
    [KPop] [DPop] [SceneRule] [ElasticDrive.Playbook] [SceneLaw] [AreaLaw]
    [InertiaLaw] [BankPopBounds] [CompactReturns] [SpinLaw] [CapLaw]
    {p t s} (ht : (p, t) ∈ stage) (ha : Casting p t s) :
    TrialOK (emissionTimescale • advance p t s) := by
  obtain ⟨x, hx, hf⟩ := ha.prediction
  have post b i : p.post s b i ∈ Post.box b i :=
    ⟨ha.test, fun w => ht.1.marks w b i⟩
  have hc : CapReturn s (fun w => p.rows s w .cap) := by
    simp only [Source.rows, ← Finset.sum_filter, filter_cap, Finset.sum_singleton]
    exact CapLaw.cap _ (post _ _)
  refine ⟨forcing (SceneLaw.bounds ha.test) (InertiaLaw.estimate ha.test) hx hf hc,
    capOK hx hc, shimOK (m := response p s) ?_
      (CompactReturns.spin _ (post _ _)) (SpinLaw.spin _ (post _ _)) ?_⟩
  · simp only [response, Source.rows, ← Finset.sum_filter, filter_core, Finset.sum_singleton]
    exact CompactReturns.core _ (post _ _)
  · intro w
    rw [response, Source.rows, ← Finset.sum_filter, filter_spin, Finset.sum_pair (by simp)]

/-!
## Consistency

Verify that solving in release trial variables (with moment responses
even taken as given) solves the release equations. This is mostly algebra
of the vertical integrals. In particular the axial flux part of the trial
only uses the angular mean.
-/

variable [Scale]

section

variable {m : ElasticDrive.Rows} {c : Mom}

-- Only three occupied blocks. `intY` on spin is defeq the one on core.
theorem sum_rows (L : Block → Mom → Skt) (h : ∀ b, L b 0 = 0) :
    ∑ b, L b (rows m c b) = L .core (m .core) + L .spin (m .spin) + L .cap c := by
  have e : (Finset.univ : Finset Block) = {.inner, .core, .spin, .cap, .reserve, .outer} := rfl
  rw [e]
  simp +decide [rows, h, add_assoc]

theorem total_rows (p : Mom → Ypk) (hp : p 0 = 0) :
    totalY (fun b => p (rows m c b)) =
      intY .core (p (m .core)) + intY .core (p (m .spin)) + intY .cap (p c) := by
  rw [totalY_apply]
  exact sum_rows (fun b x => intY b (p x)) (fun _ => by rw [hp, map_zero])

theorem part_rows (p : Mom → Ypk) (hp : p 0 = 0) (q : Block → Prop) [DecidablePred q] :
    ∑ b with q b, intY b (p (rows m c b)) =
      (if q .core then intY .core (p (m .core)) else 0) +
      (if q .spin then intY .core (p (m .spin)) else 0) +
      (if q .cap then intY .cap (p c) else 0) := by
  rw [Finset.sum_filter]
  exact sum_rows (fun b x => if q b then intY b (p x) else 0)
    (fun _ => by rw [hp, map_zero, ite_self])

end

/-- Consistency for a cast scene: fixed point relations except the pressure gap. -/
structure Link (s : Scene) (t : Trial) (m : ElasticDrive.Rows) (c : Mom) : Prop where
  feed : s.engine.feed = t.feed s.Xw s.ipCorr
  cap : s.cap = t.cap
  n (b : Bank) : (t.shim b).n = (m b).n - (s.engine.rows b).n
  j (b : Bank) : (t.shim b).j = mean ((m b).j - (s.engine.rows b).j)
  g (b : Bank) : (t.shim b).g = shimP s m b
  cap_n : t.cap.n = c.n
  cap_j : t.cap.j = mean c.j
  cap_g : t.cap.g = c.g

namespace Link

variable {s : Scene} {t : Trial} {m : ElasticDrive.Rows} {c : Mom}
variable (h : Link s t m c)
include h

/-! ### Density and flux consistency

By adding shims to Engine rows we first recover the totals (for flux,
only mean). Thus we can verify inner displacement and flux. The
remaining layer displacements use partial integrals.
-/

theorem n_total :
    totalY (fun b => (rows m c b).n) = t.N + s.engine.N := by
  simp only [total_rows Mom.n rfl, Trial.N, ElasticDrive.State.N, h.n, h.cap_n, map_sub]
  abel

theorem j_total :
    t.flux = mean (totalY (fun b => (rows m c b).j) - s.engine.flux) := by
  have comm (b) (f : Ypk) : intY b (mean f) = mean (intY b f) := (vert_intY b).mean _
  simp only [Trial.flux, h.j, h.cap_j, comm]
  rw [← map_add, ← map_add]
  congr 1
  simp only [total_rows Mom.j rfl, ElasticDrive.State.flux, map_sub]
  abel

theorem diY : s.diY = s.doY - totalY (fun b => (rows m c b).n) := by
  rw [h.n_total, Scene.diY, ElasticDrive.State.diY, h.feed, ← sub_sub]; rfl

theorem iF :
    s.iF = s.doF + ContinuationToEmission.current (totalY (fun b => (rows m c b).n))
        (totalY (fun b => (rows m c b).j)) := by
  rw [h.n_total, Scene.iF, ElasticDrive.State.iF, add_sub_assoc, h.feed]
  change (s.doF + ContinuationToEmission.current t.N t.flux) +
    ContinuationToEmission.current s.engine.N s.engine.flux = _
  rw [h.j_total, cur_mean, add_assoc, ← ContinuationToEmission.current_add, sub_add_cancel]
where
  cur_mean (N J : Skt) : ContinuationToEmission.current N
    (mean J) = ContinuationToEmission.current N J := by
    simp only [ContinuationToEmission.current, map_sub, mean_mean]

theorem feed_dY (b : Bank) : s.engine.feed.dY b = liftY s.doY - t.tail b := by
  rw [h.feed]; rfl

theorem dY (b : Block) : s.dY b = liftY s.doY - tailY b (fun b => (rows m c b).n) := by
  rw [tailY_apply, part_rows Mom.n rfl]
  cases b <;>
    simp +decide only [Scene.dY, rows, ↓reduceIte, add_zero, zero_add, map_zero,
      show (0 : Mom).n = 0 from rfl, sub_zero]
  case inner => rw [h.diY, total_rows Mom.n rfl, map_sub]
  case core =>
    simp only [ElasticDrive.State.dY, h.feed_dY, Trial.tail, h.n, h.cap_n, map_sub, map_add]
    abel
  case spin =>
    simp only [ElasticDrive.State.dY, h.feed_dY, Trial.tail, h.n, h.cap_n, map_sub,
      show uppY .spin = uppY .core from rfl]
    abel
  case cap => rw [h.cap, h.cap_n]

/-! ### Pressure consistency

The Engine pressure (including the shim)
is correct in both banks. For the rest, impose pressure gap zero.
-/

theorem feed_dp (b : Bank) : s.engine.feed.dp b = shimP s m b := by
  rw [h.feed, ← h.g]; rfl

variable [Vacuum]

theorem p_core :
    s.engine.p .core = liftY s.bore + priY (m .core).g := by
  simp only [ElasticDrive.State.p, h.feed_dp, shimP, map_sub, Scene.bore]
  abel

theorem p_spin :
    s.engine.p .spin = liftY s.bore + (liftY (intY .core (m .core).g) + priY (m .spin).g) := by
  simp only [ElasticDrive.State.p, h.feed_dp, shimP, map_sub, Scene.bore]
  abel

variable [AxisymmetricTransport]

theorem top (hg : gap s c = 0) :
    s.dop = s.bore + (intY .core (m .core).g + intY .core (m .spin).g + intY .cap c.g) := by
  simp only [gap, inner, Scene.dp, h.p_spin, map_add, dipY_liftY] at hg
  rw [show (1 : 𝓡) = Block.core.len from rfl, dipY_len_priY] at hg
  symm
  rw [← sub_eq_zero, ← hg]
  abel

theorem dp (hg : gap s c = 0) (b : Block) :
    s.dp b = liftY s.bore + startY b (fun b => (rows m c b).g) := by
  rw [startY_apply, part_rows Mom.g rfl]
  cases b <;>
    simp +decide only [Scene.dp, rows, ↓reduceIte, add_zero, zero_add, map_zero,
      show (0 : Mom).g = 0 from rfl]
  case core => exact h.p_core
  case spin => exact h.p_spin
  case cap =>
    rw [h.top hg, h.cap, h.cap_g, uppY_apply]
    simp only [map_add]
    abel
  all_goals rw [h.top hg, map_add]

theorem release (hg : gap s c = 0) : s.Released (rows m c) := by
  refine ⟨h.dY, h.dp hg, h.diY, ?_, h.iF⟩
  rw [total_rows Mom.g rfl]
  exact h.top hg

end Link

/-! ### From fixed point to released scene -/

-- Perturb the constant-area normalization (an isometry).
theorem normalize_kernel {a f : Skt} (ha : ‖a - (1 / 2 : 𝓡) • 1‖ < 1)
    (h : normalize a f = 0) : f = 0 := by
  have hdiag : ‖f‖ ≤ ‖am f - mean f‖ := by
    refine Pack.norm_le fun i => ?_
    apply le_trans _ ((am f - mean f).norm_apply_le i)
    rw [Pack.sub_apply, am_apply, mean_apply]
    split
    · rename_i hi
      rw [Label.am_eq_zero.mpr hi, zero_smul, zero_sub, norm_neg]
    · rename_i hi
      rw [sub_zero, norm_smul, Label.norm_am_eq hi, one_mul]
  have e : (a - (1 / 2 : 𝓡) • 1) * mean f = (1 / 2 : 𝓡) • (am f - mean f) := by
    rw [normalize, sub_eq_zero] at h
    rw [sub_mul, smul_mul_assoc, one_mul, h, smul_sub]
  by_contra hne
  have hlt := ((norm_mul_le (a - (1 / 2 : 𝓡) • 1) (mean f)).trans
      (mul_le_mul_of_nonneg_left (mean_bound f) (norm_nonneg _))).trans_lt
    (mul_lt_of_lt_one_left (norm_pos_iff.mpr hne) ha)
  rw [e, norm_smul, col_half_norm, one_mul] at hlt
  exact hlt.not_ge hdiag

section

variable [AxisymmetricTransport] [Vacuum] [ElasticDrive.Base]

theorem released_of_fixed
    {s : Scene} {t : Trial} {m : ElasticDrive.Rows} {c : Mom} {ip : Skt}
    (ha : ‖area - (1 / 2 : 𝓡) • 1‖ < 1)
    (hf : s.engine.feed = t.feed s.Xw ip) (hc : s.cap = t.cap)
    (he : update s m c t.force = t) : s.Released (rows m c) := by
  have hi : s.ipCorr = ip := by rw [Scene.ipCorr, hf]; rfl
  have hl : Link s t m c := by
    refine ⟨by rw [hi]; exact hf, hc, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals rw [← he]
    all_goals first | rfl | exact fun _ => rfl
  apply hl.release
  apply normalize_kernel ha
  have he' : t.force - normalize area (gap s c) = t.force := congrArg Trial.force he
  exact sub_eq_self.mp he'

end

/-! ### Applying to actual moment responses -/

section

variable [Challenge] [Capacity] [AxisymmetricTransport] [Spool]

theorem rows_eq (p : Source) (s : Duo Scene) (w) :
    p.rows s w = rows (response p s w) (p.rows s w .cap) := by
  funext b
  cases b
  all_goals first
    | rfl
    | rw [rows, Source.rows]
      refine Finset.sum_eq_zero fun i _ => ?_
      cases i <;> rfl

variable [Vacuum] [ElasticDrive.Base] [ElasticDrive.Playbook] [KPop] [DPop]
  [SceneRule] [AreaLaw]

theorem fixedResult {p : Source} {t : Duo Trial} {s : Duo Scene}
    (cast : Casting p t s) (fix : advance p t s = t) : p.Result s := by
  refine ⟨cast.test, ?_, cast.op, ?_, cast.request⟩
  · intro w
    rw [Scene.ipCorr, cast.feed]
    rfl
  · intro w
    rw [rows_eq]
    exact released_of_fixed
      (AreaLaw.close.trans_lt (Real.exp_lt_one_iff.mpr (by norm_num)))
      (cast.feed w) (cast.cap w) (congrFun fix w)

end

end Wall

/-! ## Box helper lemmas -/

namespace Asymptotic.IsBox

variable [Scale]
  {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

theorem pullback {s : Set Y} (hs : IsBox s) (e : X ≃L[𝓡] Y) : IsBox (e ⁻¹' s) where
  toIsDisk := hs.toIsDisk.preimage e.toContinuousLinearMap
  isClosed := hs.isClosed.preimage e.continuous
  isBounded := (e.symm.toContinuousLinearMap.lipschitzWith.isBounded_image hs.isBounded).subset
    (fun x hx => ⟨e x, hx, e.symm_apply_apply _⟩)

variable {W : Type*} [Fintype W]

theorem duo_prod {s : Set (W → X)} {t : Set (W → Y)}
    (hs : IsBox s) (ht : IsBox t) :
    IsBox {z : W → X × Y | (fun w => (z w).1) ∈ s ∧ (fun w => (z w).2) ∈ t} := by
  let e : (W → X × Y) ≃L[𝓡] (W → X) × (W → Y) := {
    toFun := fun z => (fun w => (z w).1, fun w => (z w).2)
    invFun := fun z w => (z.1 w, z.2 w)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  exact pullback (hs.prod ht) e

theorem duo_pi {ι : Type*} [Fintype ι] {Z : ι → Type*}
    [∀ i, NormedAddCommGroup (Z i)] [∀ i, NormedSpace 𝓡 (Z i)]
    {s : ∀ i, Set (W → Z i)} (hs : ∀ i, IsBox (s i)) :
    IsBox {z : W → ∀ i, Z i | ∀ i, (fun w => z w i) ∈ s i} := by
  let e : (W → ∀ i, Z i) ≃L[𝓡] (∀ i, W → Z i) := {
    toFun := fun z i w => z w i
    invFun := fun z w i => z i w
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  exact pullback (IsBox.pi' hs) e

end Asymptotic.IsBox

namespace Wall

/-! ## Trial box -/

section

variable [Scale] [Challenge]

section
variable {X : Type} {X₀ : ℕ → Type}
    [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X] {b : Tile X}

theorem addDO {s : Set (Duo (Packet b))} (hs : IsBox s)
    (r : Set X) {k : ℝ} (hk : 0 ≤ k) :
    IsBox {f | f ∈ s ∧ DO f r k} :=
  hs.inter_closed (isDisk_dWOver _ _ (Cost.const_nonneg hk)) (isClosed_dWOver ..)

theorem profile_box [Panel b] {g m v : ℝ} (hg : 0 ≤ g) (hm : 0 ≤ m) (hv : 0 ≤ v) :
    IsBox {f : Duo (Packet b) | Profile f g m v} := by
  simp only [profile_iff, ← and_assoc]
  exact addDO (addDO (isBox_fits hg) Mid hm) Far hv

end

theorem forceBox : IsBox {f | ForceOK f} :=
  profile_box (Real.exp_pos _).le (Real.exp_pos _).le (Real.exp_pos _).le

theorem thinBox : IsBox {f : Duo Ypk | Fits f (prad (-0.1))} :=
  isBox_fits (Real.exp_pos _).le

theorem shimBox : IsBox {c | ShimOK c} := by
  simp only [shimOK_iff]
  exact Asymptotic.IsBox.duo_prod thinBox (Asymptotic.IsBox.duo_prod thinBox
    (profile_box (Real.exp_pos _).le (Real.exp_pos _).le (Real.exp_pos _).le))

theorem capBox : IsBox {c | CapOK c} := by
  simp only [capOK_iff]
  exact Asymptotic.IsBox.duo_prod thinBox (Asymptotic.IsBox.duo_prod thinBox
    (addDO (isBox_fits (Real.exp_pos _).le) Far (Real.exp_pos _).le))

theorem trialBox : IsBox {t | TrialOK t} := by
  simp only [trialOK_iff]
  exact Asymptotic.IsBox.duo_prod forceBox
    (Asymptotic.IsBox.duo_prod capBox (Asymptotic.IsBox.duo_pi fun _ => shimBox))

end

section

/-! ## Disc property of iteration -/

variable [Scale]

theorem disc_shim {s : 𝓡 → Scene} {m : 𝓡 → ElasticDrive.Rows}
    (hs : Disc s) (hm : Disc m) : Disc (fun z => shim (s z) (m z)) := by
  have row : Disc (fun z => (s z).engine.rows) := hs.fst.snd.fst
  refine Disc.pi fun b =>
    ((hm.apply b).fst.sub (row.apply b).fst).prodMk
      ((((hm.apply b).snd.fst.sub (row.apply b).snd.fst).cmap mean).prodMk ?_)
  have dc := (hm.apply .core).snd.snd.sub (row.apply .core).snd.snd
  cases b with
  | core =>
    exact dc.cmap priY
  | spin =>
    exact ((dc.cmap (intY .core)).cmap liftY).add
      ((((hm.apply .spin).snd.snd.sub (row.apply .spin).snd.snd).cmap priY).sub hs.fst.snd.snd)

theorem disc_normalize (a : Skt) {f : 𝓡 → Skt} (hf : Disc f) :
    Disc (fun z => normalize a (f z)) :=
  ((Disc.const a).mul (hf.cmap mean)).sub ((Disc.const (1 / 2 : 𝓡)).smul (hf.cmap am))

variable [Challenge] [Capacity] [SceneRule] [AxisymmetricTransport] [Spool] [Spool.ReturnGood]
variable {p : 𝓡 → Source} {s : 𝓡 → Duo Scene}

theorem disc_rows (hp : Disc p) (hs : Disc s)
    (ok : ∀ z, ‖z‖ < 1 → (p z).Good)
    (test : ∀ z, ‖z‖ < 1 → SceneRule.test (s z)) (w b) :
    Disc (fun z => (p z).rows (s z) w b) := by
  unfold Source.rows
  refine Disc.sum _ fun i _ => ?_
  split_ifs
  · have post : Disc (fun z => (p z).post (s z) b i) :=
      hs.prodMk (Disc.pi fun u => ((hp.fst.apply u).apply b).apply i)
    exact (Spool.ReturnGood.rig b i post
      (fun z hz => ⟨test z hz, fun u => (ok z hz).marks u b i⟩)).apply w
  · exact Disc.const _

variable [Vacuum] [ElasticDrive.Base] [SceneRigLaw]

theorem disc_advance {t : 𝓡 → Duo Trial}
    (hp : Disc p) (ht : Disc t) (hs : Disc s)
    (ok : ∀ z, ‖z‖ < 1 → (p z).Good)
    (test : ∀ z, ‖z‖ < 1 → SceneRule.test (s z)) :
    Disc (fun z => advance (p z) (t z) (s z)) := by
  refine Disc.pi fun w => ?_
  have hm : Disc (fun z => response (p z) (s z) w) := by
    refine Disc.pi fun b => ?_
    cases b with
    | core => exact disc_rows hp hs ok test w .core
    | spin => exact disc_rows hp hs ok test w .spin
  have hc := disc_rows hp hs ok test w .cap
  have hg : Disc (fun z => inner (s z w)) :=
    (((SceneRigLaw.dp .spin hs test).apply w).cmap (dipY 1)).sub
      ((SceneRigLaw.dop hs test).apply w)
  have hgap := hg.add (hc.snd.snd.cmap (intY .cap))
  exact ((ht.apply w).fst.sub (disc_normalize area hgap)).prodMk
    ((hc.fst.prodMk ((hc.snd.fst.cmap mean).prodMk hc.snd.snd)).prodMk
      (disc_shim (hs.apply w) hm))

end

/-! ## Final solve -/

public theorem release :
    WStep (CastingLaw Spool.ReturnGood SceneRigLaw SceneLaw AreaLaw InertiaLaw BankPopBounds
      CompactReturns SpinLaw CapLaw)
      (Release : Release.Law) := by
  filter_upwards
  intros
  obtain ⟨cast, rig, built⟩ := CastingLaw.play
  let next (p : Source) (t : Duo Trial) := advance p t (cast (p, t))
  have hrig : RigOn (Function.uncurry next) stage :=
    fun _ d ok => disc_advance d.fst d.snd (rig d ok)
      (fun z hz => (ok z hz).1) (fun z hz => (built _ _ (ok z hz)).test)
  have hT : ‖emissionTimescale⁻¹‖ < 1 := by tfast
  have hstrict : ∀ p : Source, p.Good → ∀ t, TrialOK t →
      next p t ∈ emissionTimescale⁻¹ • {t | TrialOK t} :=
    fun p hp t ht => ⟨emissionTimescale • next p t,
      strict ⟨hp, ht⟩ (built p t ⟨hp, ht⟩),
      inv_smul_smul₀ (cpowN_pos _).ne' _⟩
  obtain ⟨trial, trRig, trMap, fix⟩ :=
    trialBox.solve (s := {p : Source | p.Good}) next hrig hT hstrict
  have mem : ∀ p : Source, p.Good → (p, trial p) ∈ stage :=
    fun _ hp => ⟨hp, trMap hp⟩
  let result : Release := ⟨fun p => cast (p, trial p)⟩
  exact ⟨result, ⟨rig.comp (RigOn.id.prodMk trRig) (fun p hp => mem p hp),
    fun {p} hp => fixedResult (built _ _ (mem p hp)) (fix p hp)⟩⟩

end HarmonicTransfer.Wall

end

end OAI.MathematicalPhysics.NavierStokes
