module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BranchDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Glass.GlassAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotCap -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcInterpolate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotPd -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Local patch and geometry lemmas

For the positive branch calculus.

* Patch algebra, notably `Fits.atBox` (free to change center — the
  regular limiting data stay the same) and `Arc.atBox`.
* Principally: given glass fitting on a patch, see how geometric
  quantities have symbol estimates stemming from their homogeneity.
  Work with frequency normalized by a constant throughout the patch.
  `sym_ofPoint` for functions of the resulting view; `sym_ofJet`
  allows linear dependence also on first derivatives and auxiliary
  data (costs a derivative). `plot_ofPoint`, `plot_ofJet` for behavior
  along arcs in the glass.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet

set_option autoImplicit false

public section
noncomputable section

open Filter Topology
open scoped Dominance EvRW

open scoped EstAuto -- internal

open ER PS
open scoped Accelerate FastAdditive
open scoped Matrix.Norms.Elementwise

/-! ## Regular limiting geometry -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem mag_rpow {K : Scale} {a : ℋ ℝ} {r : ℝ}
    (h : K.Mag r a) (hp : Ev (0 ≤ a)) (w : ℝ) :
    K.Mag (w * r) (a ^ w) := /-impl-/ by
  dominance

namespace Glass.Valid

variable {G : ℋ Glass} {z : ℋ Z4}

theorem dil (h : Valid G z) {t : ℋ ℝ} (ht : Ev (0 < t)) :
    Valid G (z.1, t • z.2) := /-impl-/ by
  obtain ⟨s, hc, hg⟩ := h
  refine ⟨s, hc.congr_ev ?_, hg⟩
  evt [ht]
  dsimp only
  rw [norm_smul, Real.norm_of_nonneg ht.le, mul_inv_rev,
    mul_smul, inv_smul_smul₀ ht.ne']

theorem good_ev (h : Valid G z) (ht : Ev (G.j z.1 0 = dtCov)) :
    Ev (G.Good z) := /-impl-/ by
  obtain ⟨s, hc, hg⟩ := h
  evt [hc.ev (good_near hg), ht] with hn ht
  have hk := good_view.mp (hn ht)
  have hn : z.2 ≠ 0 := by
    have := hk.cone
    intro hh
    simp [hh, n] at this
  have := hk.dil (norm_pos_iff.mpr hn)
  dsimp only at this
  rwa [smul_inv_smul₀ (norm_ne_zero_iff.mpr hn)] at this

variable {K : Scale} {ℓ : ℝ}

theorem factor {w : ℝ} {f : Glass → Z4 → E}
    (h : Valid G z) (ht : Ev (G.j z.1 0 = dtCov)) (hz : K.Mag ℓ z.2)
    (hf : OfPoint w f) :
    ∃ s, good s ∧ ∃ u : ℋ E, Cv u (pointFn f s) ∧
      ∃ a : ℋ ℝ, K.Mag (w * ℓ) a ∧ Ev (f G z = a • u) := /-impl-/ by
  have hg := h.good_ev ht
  obtain ⟨s, hc, hs⟩ := h
  refine ⟨s, hs, _, hc.post (hf.reg hs).continuousAt, _,
    mag_rpow hz.norm (Ev.all (norm_nonneg _)) w, ?_⟩
  evt [hg, hz.norm.2.ne_zero] with hg hz
  rw [← hf.raw]
  have hp := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
  rw [← hf.dil (hg.dil (inv_pos.mpr hp)) hp]
  dsimp only
  rw [smul_inv_smul₀ hz]

theorem bd {w : ℝ} {f : Glass → Z4 → E}
    (h : Valid G z) (ht : Ev (G.j z.1 0 = dtCov)) (hz : K.Mag ℓ z.2)
    (hf : OfPoint w f) : K.Bd (w * ℓ) (f G z) := /-impl-/ by
  obtain ⟨s, _, u, hc, a, ha, he⟩ := h.factor ht hz hf
  evrw [he]
  simpa only [add_zero] using ha.1.smul (.of_tendsto hc)

theorem flux_mag (h : Valid G z) (ht : Ev (G.j z.1 0 = dtCov)) (hz : K.Mag ℓ z.2) :
    K.Mag ((1 / 2) * ℓ) (G.flux z) := /-impl-/ by
  obtain ⟨s, hs, u, hc, a, ha, he⟩ := h.factor ht hz flux_ofPoint
  evrw [he]
  simpa only [add_zero] using! ha.mul (.of_tendsto hc (Good.flux_pos hs).ne')

end Glass.Valid

/-! ## Patch geometry -/

namespace Patch
open scoped Price

variable {S : Scope} {P : Patch S} {y : ℋ Z4}

theorem near_self (P : Patch S) : P.near P.z.1 := /-impl-/ by
  unfold near
  simp only [sub_self]; dominance

theorem box_self (P : Patch S) : P.box P.z := /-impl-/ by
  exact ⟨P.near_self, by simp only [sub_self]; dominance⟩

lemma freq_pos (P : Patch S) : Ev (0 < ‖P.z.2‖) := /-impl-/ by
  evt [P.freq.2.ne_zero] with h
  exact norm_pos_iff.mpr h

theorem box.freq (h : P.box y) : S.K.Mag P.ℓ y.2 := /-impl-/ by
  have hh := h.2
  simpa only [add_sub_cancel] using P.freq.add (y := y.2 - P.z.2) (by dominance [P.pos, P.lower])

/-- Same box, new center. -/
@[expose] def atBox (P : Patch S) {y : ℋ Z4} (hy : P.box y) : Patch S :=
  { P with z := y, freq := hy.freq }

theorem freq_dil (P : Patch S) {t : ℋ ℝ} (ht : S.K.Mag 0 t) :
    S.K.Mag P.ℓ (t • P.z.2) := /-impl-/ by
  dominance [P.freq]

lemma recenter {F : Type} [NormedAddCommGroup F] {K : Scale} {m : ℝ} {x y z : ℋ F}
    (h : K.Bd m (y - z)) : K.Bd m (x - y) ↔ K.Bd m (x - z) := /-impl-/ by
  constructor
  · intro g
    simpa only [sub_add_sub_cancel] using g.add h
  · intro g
    simpa only [sub_sub_sub_cancel_right] using g.sub h

/-- Scale frequency (for `Fits`, will want positive scaling). -/
@[expose] def dil (P : Patch S) {t : ℋ ℝ} (ht : S.K.Mag 0 t) : Patch S :=
  { P with z := (P.z.1, t • P.z.2), freq := P.freq_dil ht }

@[simp] theorem atBox_near (hy : P.box y) {x : ℋ (X 4)} :
    (P.atBox hy).near x ↔ P.near x := /-impl-/
  recenter hy.1

@[simp] theorem atBox_box (hy : P.box y) {x : ℋ Z4} :
    (P.atBox hy).box x ↔ P.box x := /-impl-/
  and_congr (atBox_near hy) (recenter hy.2)

variable {m : ℝ}

theorem Field.atBox {f : ℋ (X 4 → E)} (h : P.Field m f) (hy : P.box y) :
    (P.atBox hy).Field m f := /-impl-/
  fun x hx => h x ((atBox_near hy).mp hx)

theorem Sym.atBox {f : ℋ (Z4 → E)} (h : P.Sym m f) (hy : P.box y) :
    (P.atBox hy).Sym m f := /-impl-/
  fun x hx => h x ((atBox_box hy).mp hx)

theorem Field.bd {f : ℋ (X 4 → E)} (h : P.Field m f) :
    S.K.Bd m (f P.z.1) := /-impl-/
  .of_dom (h _ P.near_self).val

theorem Sym.bd {f : ℋ (Z4 → E)} (h : P.Sym m f) :
    S.K.Bd m (f P.z) := /-impl-/
  .of_dom (h _ P.box_self).val

theorem Sym.weaken {f : ℋ (Z4 → E)} (h : P.Sym m f) {m' : ℝ} (hle : m ≤ m') :
    P.Sym m' f := /-impl-/ by
  intro x hx
  exact (h x hx).mono (by dominance)

/-! ### Smaller boxes for stencil calculus -/

theorem stencil_box {d c : ℝ} (hd : 0.02 * S.r ≤ d) (hc : d + c ≤ 0.93 * S.r)
    (h : (Plan.mk S.K d).inBox c P.z y) : P.box y := /-impl-/ by
  obtain ⟨⟨v, hv, he⟩, hf⟩ := h
  dsimp only at hv hf
  refine ⟨?_, by dominance⟩
  unfold near
  evrw [he]
  simp only [add_sub_cancel_left]
  exact Scale.Bd.cons (by dominance) (by dominance)

/-- Match slopes of the stencil. -/
theorem slope_eq (P : Patch S) :
    (fun [Cur] i => S.K.val ^ P.cap i) =
    (fun [Cur] => Sum.elim (fun _ => S.K.val ^ P.d) (fun _ => S.K.val ^ (-P.ℓ))) := /-impl-/ by
  funext _ i; cases i <;> rfl

theorem Sym.on_plan {f : ℋ (Z4 → E)} (h : P.Sym m f) {d c : ℝ}
    (hd : 0.02 * S.r ≤ d) (hc : d + c ≤ 0.93 * S.r) :
    (Plan.mk S.K d).S c f P.z P.d (-P.ℓ) m := /-impl-/ by
  intro y hy
  have hh := h y (stencil_box hd hc hy)
  unfold Scale.ASym at hh
  rw [P.slope_eq] at hh
  exact hh

/-- Pass to stencil estimates on the smaller stencil box. -/
theorem Sym.stencil {f : ℋ (Z4 → E)} (h : P.Sym m f) {c : ℝ} (hc : c ≤ 0.23 * S.r) :
    S.plan.S c f P.z P.d (-P.ℓ) m := /-impl-/
  h.on_plan (d := 0.7 * S.r) (by price [P.pos]) (by price)

/-! ### Propagating regularity throughout a patch -/

lemma sym_spread {F ι : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Axes F ι] [Fintype ι] {K : Scale} {f : ℋ (F → E)} {x y : ℋ F} {b d : ℝ}
    (h : ∀ z : ℋ F, K.Bd b (z - x) → K.Sym d m f z)
    (hy : K.Bd b (y - x)) :
    K.Bd (m + d + b) (f y - f x) := /-impl-/
  hy.wander_lip (fun z hz => (h z hz).drift)

variable {G : ℋ Glass}

open Glass in
lemma valid_of_cv {s : View} (hc : Cv (G.view y) s) (hg : good s) :
    Valid G y := /-impl-/ by
  have hp : 0 < ‖s.2‖ := by
    have h : 0 < -s.2 0 := hg.cone
    by_contra! e
    have : s.2 = 0 := norm_le_zero_iff.mp e
    simp [this] at h
  refine ⟨(s.1, ‖s.2‖⁻¹ • s.2), ?_, Good.dil hg (inv_pos.mpr hp)⟩
  exact hc.post (f := fun z => (z.1, ‖z.2‖⁻¹ • z.2)) (by fun_prop (disch := exact hp.ne'))

theorem Fits.optic (h : P.Fits G) : P.Field 0 G.optic := /-impl-/
  fun x hx => (h.field x hx).fst

theorem Fits.spread (h : P.Fits G) {x : ℋ (X 4)} (hx : P.near x) :
    S.K.Bd (-0.01 * S.r) (G.optic x - G.optic P.z.1) := /-impl-/
  (sym_spread h.optic hx).mono (by price [P.small, P.pos])

theorem Fits.atBox (h : P.Fits G) (hy : P.box y) :
    (P.atBox hy).Fits G := /-impl-/ by
  refine ⟨?_, h.field.atBox hy, fun x hx => h.time x ((atBox_near hy).mp hx)⟩
  obtain ⟨s, hc, hg⟩ := h.valid
  let a : ℋ ℝ := ‖P.z.2‖
  have ha : S.K.Mag P.ℓ a := P.freq.norm
  have hv : Glass.Valid G (y.1, a⁻¹ • y.2) := by
    refine valid_of_cv (hc.perturb_bd (K := S.K) ?_ (show -0.01 * S.r < 0 by price [P.pos])) hg
    change S.K.Bd _ (G.optic y.1 - G.optic P.z.1, a⁻¹ • y.2 - a⁻¹ • P.z.2)
    simp only [← smul_sub]
    dominance [P.lower, P.pos, h.spread hy.1, hy.2]
  have hp : Ev (0 < a) := P.freq_pos
  obtain ⟨s, hc, hg⟩ := hv.dil hp
  refine ⟨s, hc.congr_ev ?_, hg⟩
  evt [hp]
  dsimp only
  rw [smul_inv_smul₀ hp.ne']
  rfl

theorem Fits.dil (h : P.Fits G) {t : ℋ ℝ} (hp : Ev (0 < t)) (ht : S.K.Mag 0 t) :
    (P.dil ht).Fits G := /-impl-/
  ⟨h.valid.dil hp, h.field, h.time⟩

theorem Clean.atBox (h : P.Clean m G) (hy : P.box y) :
    (P.atBox hy).Clean m G := /-impl-/
  ⟨fun x hx => h.closed x ((atBox_near hy).mp hx),
    fun x hx => h.lam x ((atBox_near hy).mp hx),
    fun x hx => h.constraint x ((atBox_near hy).mp hx),
    fun x hx => h.residual x ((atBox_near hy).mp hx),
    fun x hx => h.stress x ((atBox_near hy).mp hx)⟩

theorem Arc.atBox {G : ℋ (ℝ → Glass)} (h : P.Arc G) (hy : P.box y) :
    (P.atBox hy).Arc G := /-impl-/ by
  refine ⟨fun t ht => (h.fits t ht).atBox hy,
    fun x hx => h.plot x ((atBox_near hy).mp hx), ?_⟩
  obtain ⟨δ, hδ, hc⟩ := h.close
  let b := min δ (0.01 * S.r)
  have hd : -δ ≤ -b := neg_le_neg (min_le_left ..)
  have hr : -0.01 * S.r ≤ -b := by unfold b; price
  refine ⟨b, lt_min hδ (by price [P.pos]), fun t ht => ?_⟩
  change S.K.Bd _ ((G t).optic y.1 - (G 0).optic y.1)
  have hz := (((h.fits 0 (by dominance)).spread hy.1).mono hr)
  have ht' := ((h.fits t ht).spread hy.1).mono hr
  simpa only [sub_add_sub_cancel, sub_sub_sub_cancel_right] using
    (ht'.add ((hc t ht).mono hd)).sub hz

theorem Arc.dil {G : ℋ (ℝ → Glass)} (h : P.Arc G)
    {t : ℋ ℝ} (hp : Ev (0 < t)) (ht : S.K.Mag 0 t) :
    (P.dil ht).Arc G := /-impl-/
  ⟨fun r hr => (h.fits r hr).dil hp ht, h.plot, h.close⟩

/-! ### Consequences of `Fits` -/

lemma ev_nhds {F : Type} [NormedAddCommGroup F] {x : ℋ F}
    {K : Scale} {b : ℝ} {p : ℋ (F → Prop)}
    (h : ∀ y : ℋ F, K.Bd b (y - x) → Ev (p y)) :
    Ev (∀ᶠ y in 𝓝 x, p y) := /-impl-/ by
  have hall : Ev (∀ y ∈ Metric.ball x (K.val ^ b), p y) := by
    apply Ev.forall_iff.mpr
    intro y
    apply Ev.imp_iff.mpr
    intro hy
    simp only [Metric.mem_ball, dist_eq_norm] at hy
    exact h y (by dominance)
  evt [hall]
  exact Filter.eventually_of_mem (Metric.ball_mem_nhds _ (Real.rpow_pos_of_pos K.pos b)) hall

theorem near_ev {p : ℋ (X 4 → Prop)}
    (h : ∀ x : ℋ (X 4), P.near x → Ev (p x)) :
    Ev (∀ᶠ x in 𝓝 P.z.1, p x) := /-impl-/
  ev_nhds h

theorem box_ev {p : ℋ (Z4 → Prop)}
    (h : ∀ y : ℋ Z4, P.box y → Ev (p y)) :
    Ev (∀ᶠ y in 𝓝 P.z, p y) := /-impl-/ by
  apply ev_nhds (K := S.K) (b := -0.02 * S.r)
  intro y hy
  apply h
  change S.K.Bd _ (y.1 - P.z.1, y.2 - P.z.2) at hy
  exact ⟨hy.fst, hy.snd.mono (by price [P.pos])⟩

namespace Fits

variable (h : P.Fits G)
include h

theorem arc : P.Arc (fun _ => G) := /-impl-/ by
  refine ⟨fun _ _ => h, ?_, 1, one_pos, ?_⟩
  · intro x hx
    exact .const ⟨0, .of_dom (h.field x hx).val⟩
  · intro _ _
    simp only [sub_self]
    dominance

theorem reg : Ev (G.Reg P.z) := /-impl-/ by
  evt [h.valid.good_ev (h.time _ P.near_self),
    (h.optic _ P.near_self).uc 1 le_top,
    near_ev (p := fun x => G.j x 0 = dtCov) h.time] with hg hr ht
  exact ⟨hg, hr, ht⟩

theorem flux_mag : S.K.Mag ((1 / 2) * P.ℓ) (G.flux P.z) := /-impl-/
  h.valid.flux_mag (h.time _ P.near_self) P.freq

end Fits

/-! ## Homogeneous estimates -/

theorem Field.to_sym {f : ℋ (X 4 → E)} (h : P.Field m f) :
    P.Sym m (fun z => f z.1) := /-impl-/ by
  intro z hz
  unfold Scale.ASym
  rw [P.slope_eq]
  exact (h _ hz.1).liftLeft

theorem sym_freq (P : Patch S) : P.Sym P.ℓ (fun z => z.2) := /-impl-/ by
  intro z hz
  refine (Gauge.Drift.of_linear (ContinuousLinearMap.snd ℝ (X 4) (X 3)) ?_).sym hz.freq.1.dom
  rintro (i | i)
  · change S.K.g.Dom (fun [Cur] => (0 : X 3)) _
    dominance
  · change S.K.g.Dom _ (S.K.val ^ P.ℓ * S.K.val ^ (-P.ℓ))
    dominance

section Smooth

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {x : ℋ F} {a : F} {f : F → E} {K : Scale}

theorem sym_cv {ι : Type} [Axes F ι] (hc : Cv x a)
    (hf : CAt ⊤ f a) :
    K.Sym 0 0 f x := /-impl-/ by
  unfold Scale.Sym
  simp only [Real.rpow_zero]
  have h := (CvJet.fixed hf hc).sym
  exact ⟨h.uc, fun w hw hm => (h.bound w hw hm).of_ordinary⟩

variable [FiniteDimensional ℝ F]

theorem asym_cv {D ι : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [Axes D ι]
    {g : ℋ (D → F)} {d : ι → ℝ} {z : ℋ D}
    (hg : K.ASym d 0 g z) (hc : Cv (g z) a) (hf : CAt ⊤ f a) :
    K.ASym d 0 (fun w => f (g w)) z := /-impl-/ by
  let := Axes.ofBasis (Module.finBasis ℝ F)
  exact (sym_cv hc hf).comp (hg.drift.fits (by intro; dominance))

theorem plot_cv {k : PlotKind} {g : ℋ (ℝ → F)}
    (hg : K.Plot k g) (hc : Cv x a)
    (hx : ∀ t : ℋ ℝ, K.PlotDom k t → K.Fine 0 (g t - x)) (hf : CAt ⊤ f a) :
    K.Plot k (fun t => f (g t)) := /-impl-/ by
  let := Axes.ofBasis (Module.finBasis ℝ F)
  have hs : ∀ y : ℋ F, K.Fine 0 (y - x) → K.Sym 0 0 f y := by
    intro y hy
    obtain ⟨e, he, hb⟩ := hy.exists_bd
    exact sym_cv (hc.perturb_bd hb (neg_lt_zero.mpr he)) hf
  exact Scale.plot_eval (fs := fun _ => f) (fun _ _ => hs)
    (fun y hy => .const ⟨0, .of_dom (hs y hy).val⟩)
    (hg.sub (.const ⟨0, .of_tendsto hc⟩)) hx

end Smooth

/-! ### Normalizing frequency -/

open Glass

/-- Smooth functions of the normalized view at a point have order zero. -/
theorem Fits.asym_normalized (h : P.Fits G)
    {f : View → E} (hf : ∀ s, good s → CAt ⊤ f s) :
    S.K.ASym P.cap 0
      (fun z => f (G.view (z.1, ‖P.z.2‖⁻¹ • z.2))) P.z := /-impl-/ by
  obtain ⟨s, hc, hg⟩ := h.valid
  refine asym_cv (g := fun z : Z4 => G.view (z.1, ‖P.z.2‖⁻¹ • z.2)) ?_ hc (hf s hg)
  refine (h.optic.to_sym _ P.box_self).prodMk ?_
  exact ((Gauge.Sym.const (P.freq.norm.inv.1.dom)).smul
    (P.sym_freq _ P.box_self)).mono (by dominance)

theorem Arc.plot_normalized {G : ℋ (ℝ → Glass)} (h : P.Arc G)
    {f : View → E} (hf : ∀ s, good s → CAt ⊤ f s) :
    S.K.Plot .arc
      (fun t => f ((G t).view (P.z.1, ‖P.z.2‖⁻¹ • P.z.2))) := /-impl-/ by
  obtain ⟨s, hc, hg⟩ := (h.fits 0 (by dominance)).valid
  refine plot_cv (g := fun t => (G t).view (P.z.1, ‖P.z.2‖⁻¹ • P.z.2)) ?_ hc ?_ (hf s hg)
  · have he : S.K.Bd 0 (‖P.z.2‖⁻¹ • P.z.2) := by dominance [P.freq]
    exact (h.plot _ P.near_self).fst.prodMk (.const ⟨0, he⟩)
  · intro t ht
    obtain ⟨δ, hδ, hc⟩ := h.close
    change S.K.Fine _ ((G t).optic P.z.1 - (G 0).optic P.z.1,
      ‖P.z.2‖⁻¹ • P.z.2 - ‖P.z.2‖⁻¹ • P.z.2)
    simp only [sub_self]
    unfold Scale.Fine
    dominance [hc t ht]

/-- Peel off a frequency power that is constant on the patch. -/
theorem peel {a b : ℋ (Z4 → E)} {w : ℝ}
    (hb : S.K.ASym P.cap m b P.z)
    (he : ∀ y : ℋ Z4, P.box y → Ev (a y = (‖P.z.2‖ ^ w) • b y)) :
    S.K.ASym P.cap (w * P.ℓ + m) a P.z := /-impl-/ by
  have hc := mag_rpow P.freq.norm (by evt []; positivity) w
  have hloc : Ev (a =ᶠ[𝓝 P.z] fun y => (‖P.z.2‖ ^ w) • b y) :=
    box_ev (p := fun y => a y = (‖P.z.2‖ ^ w) • b y) he
  exact (((Gauge.Sym.const hc.1.dom).smul hb).congr hloc).mono (by dominance)

theorem peel_plot {a b : ℋ (ℝ → E)} {w : ℝ}
    (hb : S.K.Plot .arc b)
    (he : ∀ t : ℋ ℝ, S.K.Bd 0 t → Ev (a t = (‖P.z.2‖ ^ w) • b t)) :
    S.K.Plot .arc a := /-impl-/ by
  have hc := mag_rpow P.freq.norm (by evt []; positivity) w
  exact ((Scale.Plot.const ⟨_, hc.1⟩).smul hb).congr (fun t ht => by
    evt [he t ht] with h
    exact h.symm)

/-- Smooth linear-family trick: differentiate at zero to avoid restricting
the smooth dependence to the locus of linearity. -/
theorem linear_at {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {f : F → E}
    (hf : IsLinearMap ℝ f) (y : F) :
    f y = fderiv ℝ f 0 y := /-impl-/ by
  let L := hf.mk' f |>.toContinuousLinearMap
  change L y = fderiv ℝ L 0 y
  rw [L.hasFDerivAt.fderiv]

@[expose] def jetL (f : Glass → Z4 → E) (s : View) :
    (Four Optic × Aux ℝ) →L[ℝ] E :=
  fderiv ℝ (fun v => jetFn f (s, v)) 0

theorem jetL_reg {w : ℝ} {f : Glass → Z4 → E} (hf : OfJet w f)
    (s : View) (hg : good s) :
    CAt ⊤ (jetL f) s := /-impl-/
  ContDiffAt.fderiv (f := fun s v => jetFn f (s, v)) (g := fun _ => 0)
    (hf.reg hg) contDiffAt_const (by simp)

theorem Fits.jetL_eq (h : P.Fits G) {w : ℝ} {f : Glass → Z4 → E}
    (hf : OfJet w f)
    (ρ : ℋ ℝ) (hp : Ev (0 < ρ)) :
    Ev (f G P.z = (ρ ^ w) •
      jetL f (G.view (P.z.1, ρ⁻¹ • P.z.2)) (G.jet P.z).2) := /-impl-/ by
  evt [h.reg, hp] with hr hp
  have hg := hr.dil (inv_pos.mpr hp)
  conv =>
    lhs
    rw [← show (P.z.1, ρ • (ρ⁻¹ • P.z.2)) = P.z by
      rw [smul_inv_smul₀ hp.ne']]
  rw [hf.dil hg hp, hf.eq hg]
  congr 1
  exact linear_at (hf.linear (good_view.mpr hg.toGood)) _

theorem Fits.view_eq (h : P.Fits G) {w : ℝ} {f : Glass → Z4 → E}
    (hf : OfPoint w f)
    (ρ : ℋ ℝ) (hp : Ev (0 < ρ)) :
    Ev (f G P.z = (ρ ^ w) • pointFn f (G.view (P.z.1, ρ⁻¹ • P.z.2))) := /-impl-/ by
  evt [h.reg, hp] with hr hp
  have hg := hr.dil (inv_pos.mpr hp)
  rw [← hf.raw, ← hf.dil hg.toGood hp]
  dsimp only
  rw [smul_inv_smul₀ hp.ne']

theorem Fits.jet_snd (h : P.Fits G) :
    P.Sym P.d (fun z => (G.jet z).2) := /-impl-/ by
  refine Field.to_sym (f := fun x => (grad4 G.optic x, G.fr.a x)) ?_
  intro x hx
  exact (Gauge.Sym.pi (f := grad4 G.optic)
    (fun i => ((h.optic x hx).pd i le_top).mono (by dominance))).prodMk
      ((h.field x hx).snd.fst.mono (by dominance [P.nonneg]))

theorem Arc.plot_jet {G : ℋ (ℝ → Glass)} (h : P.Arc G) :
    S.K.Plot .arc (fun t => ((G t).jet P.z).2) := /-impl-/ by
  refine (Scale.Plot.pi (f := fun i t => pd i (G t).optic P.z.1) ?_).prodMk
    (h.plot _ P.near_self).snd.fst
  intro i
  have hn {x : ℋ (X 4)} (hx : S.K.Fine (0.02 * S.r) (x - P.z.1)) : P.near x := by
    unfold near
    unfold Scale.Fine at hx
    dominance
  exact Scale.plot_local_pds (m := .arc) (fs := fun t => (G t).optic)
    (fun t ht x hx => (h.fits t ht).optic x (hn hx))
    (fun x hx => (h.plot x (hn hx)).fst) [i]

namespace Fits

variable (h : P.Fits G)
include h

/-- Symbol growth for `OfPoint` quantities is given by homogeneity. -/
theorem sym_ofPoint {w : ℝ} {f : Glass → Z4 → E} (hf : Glass.OfPoint w f) :
    P.Sym (w * P.ℓ) (f G) := /-impl-/ by
  suffices ∀ P : Patch S, P.Fits G → S.K.ASym P.cap (w * P.ℓ) (f G) P.z from
    fun _ hy => this _ (h.atBox hy)
  intro P h
  rw [← add_zero (w * P.ℓ)]
  exact peel (h.asym_normalized (@hf.reg)) (fun y hy => (h.atBox hy).view_eq hf _ P.freq_pos)

/-- Symbol growth for `OfJet` quantities: one additional derivative cost. -/
theorem sym_ofJet {w : ℝ} {f : Glass → Z4 → E} (hf : Glass.OfJet w f) :
    P.Sym (w * P.ℓ + P.d) (f G) := /-impl-/ by
  suffices ∀ P : Patch S, P.Fits G → S.K.ASym P.cap (w * P.ℓ + P.d) (f G) P.z from
    fun _ hy => this _ (h.atBox hy)
  intro P h
  have h₁ := h.asym_normalized (jetL_reg hf)
  have h₂ := h.jet_snd _ P.box_self
  refine peel ((h₁.eval h₂).mono ?_) (fun y hy => (h.atBox hy).jetL_eq hf _ P.freq_pos)
  dominance

theorem sym_ham : P.Sym P.ℓ G.ham := /-impl-/ by
  simpa only [one_mul] using h.sym_ofPoint ham_ofPoint

theorem sym_turn : P.Sym P.d G.turn := /-impl-/ by
  simpa only [zero_mul, zero_add] using h.sym_ofJet turn_ofJet

theorem sym_turnLeft : P.Sym P.d G.turnLeft := /-impl-/ by
  simpa only [zero_mul, zero_add] using h.sym_ofJet turnLeft_ofJet

theorem sym_spin : P.Sym P.d G.spin := /-impl-/ by
  simpa only [zero_mul, zero_add] using h.sym_ofJet spin_ofJet

theorem sym_path_x : P.Sym 0 (fun z => (G.path z).1) := /-impl-/ by
  intro z hz
  have ha := h.sym_ofPoint baseVel_ofPoint z hz
  rw [zero_mul] at ha
  apply ha.congr
  have hr : Ev (G.Reg z) := (h.atBox hz).reg
  evt [hr]
  filter_upwards [hr.eventually] with y hy
  exact hy.clear.path_fst

theorem sym_path_ξ : P.Sym (P.ℓ + P.d) (fun z => (G.path z).2) := /-impl-/ by
  simpa only [one_mul] using h.sym_ofJet path_snd_ofJet

end Fits

namespace Arc

variable {G : ℋ (ℝ → Glass)}

theorem plot_ofPoint {w : ℝ} {f : Glass → Z4 → E} (h : P.Arc G) (hf : Glass.OfPoint w f) :
    S.K.Plot .arc (fun t => f (G t) P.z) := /-impl-/
  peel_plot (h.plot_normalized (@hf.reg))
    (fun t ht => (h.fits t ht).view_eq hf _ P.freq_pos)

theorem plot_ofJet {w : ℝ} {f : Glass → Z4 → E} (h : P.Arc G) (hf : Glass.OfJet w f) :
    S.K.Plot .arc (fun t => f (G t) P.z) := /-impl-/
  peel_plot ((h.plot_normalized (jetL_reg hf)).clm_apply h.plot_jet)
    (fun t ht => (h.fits t ht).jetL_eq hf _ P.freq_pos)

end Arc
end Patch

/-! ## Translation -/

variable {S : Scope} {P : Patch S} {m : ℝ}

theorem Patch.shift_zero (P : Patch S) : P.shift 0 = P := /-impl-/ by
  simp [Patch.shift]

theorem Glass.move_zero (g : Glass) : g.move 0 = g := /-impl-/ by
  simp only [Glass.move, add_zero]
  rfl

namespace Patch

variable {v : ℋ (X 4)} {g : ℋ Glass}

lemma near.shift {x : ℋ (X 4)} (hx : P.near x) (v : ℋ (X 4)) :
    (P.shift v).near (x + v) := /-impl-/ by
  change S.K.Bd _ (x + v - (P.z.1 + v))
  simp only [add_sub_add_right_eq_sub]
  exact hx

lemma near.unshift {x : ℋ (X 4)} (hx : (P.shift v).near x) : P.near (x - v) := /-impl-/ by
  change S.K.Bd _ (x - v - P.z.1)
  have he [Cur] : x - v - P.z.1 = x - (P.z.1 + v) := by abel
  simp only [he]
  exact hx

theorem Field.move {f : ℋ (X 4 → E)} (hf : (P.shift v).Field m f) :
    P.Field m (fun x => f (x + v)) := /-impl-/
  fun _ hx => (hf _ (hx.shift v)).translate

theorem Field.unmove {f : ℋ (X 4 → E)} (hf : P.Field m (fun x => f (x + v))) :
    (P.shift v).Field m f := /-impl-/ by
  intro x hx
  simpa only [neg_add_cancel_right] using!
    (hf _ hx.unshift).translate (v := -v) (x := x)

theorem Fits.move (hg : (P.shift v).Fits g) : P.Fits (g.move v) := /-impl-/
  ⟨hg.valid, hg.field.move, fun _ hx => hg.time _ (hx.shift v)⟩

theorem Fits.unmove (hg : P.Fits (g.move v)) : (P.shift v).Fits g := /-impl-/ by
  refine ⟨hg.valid, Field.unmove hg.field, fun x hx => ?_⟩
  have h : Ev (g.j (x - v + v) 0 = dtCov) := hg.time _ hx.unshift
  simpa only [sub_add_cancel] using h

end Patch

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet
