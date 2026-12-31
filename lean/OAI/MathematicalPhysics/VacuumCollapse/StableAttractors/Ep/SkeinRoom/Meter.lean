module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeDeskAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Watch.CalcWatchAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymFamily
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochCarrier
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcImplicit

/-!
# Joint estimation at free low cost

`Meter` sets the rules of a joint symbol test: one price per parameter; and for
any extra ("physical") input (e.g. time or spacetime), one price R on every axis.
An interface over `Watch` for estimates with the physical point also an independent
variable (no comoving observer needed). Especially useful for chart estimates!

* `Read`, `Jet`, `Stock`: joint `Sym` on a field in parameter and physical variables;
  same after taking any of the low physical derivatives; or additionally, tame values
  of low physical derivatives.
* `Stride` on another field used to replace the physical variable. Substitution
  respects all three tests above (see `Stride.read` etc.), also `Pace`.
* `Pace`: `Stride` + tame value too.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SkeinRoom

set_option autoImplicit false

@[expose] public section
noncomputable section

open Wedge Cyl ER Gauge Set Topology Filter Function
open scoped Accelerate

/-- Joint symbol test on parameters and physical variables (in any axes space),
with physical point and size to be specified separately. -/
structure Meter (l : ℕ) where
  k : ℕ∞
  p : ℋ (X l)
  pc : ℋ (X l)
  R : ℋ ℝ

namespace Meter

variable {l : ℕ} (m : Meter l)

def cost {α : Type} : ℋ (Fin l ⊕ α → ℝ) :=
  Sum.elim m.pc (fun _ ↦ m.R)

abbrev watch {E α : Type} (x : ℋ E) : Watch (X l × E) (Fin l ⊕ α) :=
  ⟨K.g, m.k, (m.p, x), m.cost, ⊤⟩

section
open scoped Price
variable {E α F H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E α]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

abbrev Stock (n : ℕ) (f : ℋ (X l → E → F)) (x : ℋ E) :=
  (m.watch x).Stock n (fun z ↦ f z.1) Prod.snd

abbrev Jet (n : ℕ) (f : ℋ (X l → E → F)) (x : ℋ E) (s : ℋ ℝ) :=
  (m.watch x).Jet n (fun z ↦ f z.1) Prod.snd 1 s

abbrev Read (f : ℋ (X l → E → F)) (x : ℋ E) (s : ℋ ℝ) :=
  (m.watch x).View (uncurry f) s

/-- Test for a physical substitution: low positive-order physical derivatives as in
`Stock`; joint derivatives of positive order with an extra 1/R saving. -/
structure Stride (n : ℕ) (f : ℋ (X l → E → F)) (x : ℋ E) : Prop where
  cap : Ev (1 ≤ m.R)
  drift : K.g.Drift m.k (uncurry f) (m.p, x) m.cost m.R⁻¹
  mobile : (m.watch x).Mobile n (fun z ↦ f z.1) Prod.snd

/-- Same, with tame value too. Implies `Stock`. -/
structure Pace (n : ℕ) (f : ℋ (X l → E → F)) (x : ℋ E) : Prop extends m.Stride n f x where
  bounded : ordinary.Dom (f m.p x) 1

variable {m} {n : ℕ} {f : ℋ (X l → E → F)} {x : ℋ E} {s : ℋ ℝ}

theorem to_R {R : ℋ ℝ} (cap : Ev (1 ≤ R)) : K.g.Dom (1 : ℋ ℝ) R :=
  Dom.of_le (by evt [cap]; price)

theorem to_drift (cap : Ev (1 ≤ m.R)) {g : ℋ (E → F)}
    (h : K.g.Drift m.k g x 1 1) :
    K.g.Drift m.k (fun z : X l × E ↦ g z.2) (m.p, x) m.cost m.R⁻¹ :=
  (h.raise_unit (to_R cap)).liftRight

theorem Pace.stock (h : m.Pace n f x) : m.Stock n f x := by
  have hi : K.g.Dom m.R⁻¹ 1 := Dom.of_le (by evt [h.cap]; price)
  exact h.mobile.stock ⟨(h.drift.mono hi).sym h.bounded.of_ordinary, h.bounded⟩

theorem Pace.slow (cap : Ev (1 ≤ m.R)) {a : ℋ (E → F)}
    (high : K.g.Sym (m.k+n) a x 1 1)
    (low : ordinary.Sym n a x 1 1) :
    m.Pace n (fun _ ↦ a) x := by
  refine ⟨⟨cap, to_drift cap (high.drift.lower le_self_add), ⟨?_, ?_⟩⟩, low.val⟩
  · evt [low.uc _ le_rfl] with e
    exact continuousAt_snd.eventually e.ev_nat
  · intro w _ hw
    have h : K.g.Sym m.k (pds w a) x 1 1 := by
      simpa [Pi.one_def] using high.pds w (l := m.k) (by gcongr)
    exact ⟨(h.cost (c' := fun _ ↦ m.R) (fun _ ↦ to_R cap)).liftRight,
      by simpa [Pi.one_def] using low.bound w (by exact_mod_cast hw)⟩

/-- Low physical derivatives cost at most R each. -/
theorem jet (cap : Ev (1 ≤ m.R))
    (h : K.g.Sym (m.k+n) (uncurry f) (m.p, x) m.cost s) :
    m.Jet n f x (s * m.R ^ n) := by
  have hc := h.uc n le_add_self
  refine ⟨?_, fun w hw ↦ ?_⟩
  · evt [hc]
    filter_upwards [hc.ev_nat] with z hz
    exact hz.chain (f := fun y ↦ (z.1, y)) (contDiffAt_const.prodMk contDiffAt_id)
  · simp only [Pi.one_def, List.prod_map_one, mul_one]
    refine ((h.pds (w.map Sum.inr) (l := m.k) (by rw [List.length_map]; gcongr)).mono ?_).congr ?_
    · apply Dom.mul_left
      apply Dom.of_le
      evt [cap]
      simpa [cost, comp_def, List.map_const'] using
        pow_le_pow_right₀ (cap.trans (le_abs_self _)) hw
    · evt [hc]
      filter_upwards [hc.ev_nat] with z hz
      exact pds_right _ (hz.lower (by exact_mod_cast hw))

omit [NormedSpace ℝ F] in
theorem tame {z : ℋ F} (hz : K.g.Dom z s) (small : ¬ K.g.Dom (1 : ℋ ℝ) s) :
    ordinary.Dom z 1 := by
  apply Dom.of_le
  by_contra h
  rw [← Ev.not_iff] at h
  exact small (hz.mono_left (h.mono fun h ↦ le_of_not_ge h))

theorem Pace.tiny (cap : Ev (1 ≤ m.R))
    (h : K.g.Sym (m.k+n) (uncurry f) (m.p, x) m.cost s)
    (small : ¬ K.g.Dom (1 : ℋ ℝ) (s * m.R ^ (n+1))) :
    m.Pace n f x := by
  have hc : K.g.Dom (s * m.R ^ (n+1)) 1 := (Dom.total _ _).resolve_right small
  have hd : K.g.Dom s m.R⁻¹ := by
    have ht := hc.mul_right (m.R⁻¹)
    simp only [one_mul] at ht
    apply ht.mono_left
    evt [cap]
    rw [pow_succ, ← mul_assoc, mul_inv_cancel_right₀ (one_pos.trans_le cap).ne', norm_mul]
    exact le_mul_of_one_le_right (norm_nonneg _) ((one_le_pow₀ cap).trans (le_abs_self _))
  have hj := (Meter.jet cap h).mono (t := s * m.R ^ (n+1))
    (Dom.of_le (by evt [cap]; rw [pow_succ]; price))
  refine ⟨⟨cap, ((h.lower le_self_add).mono hd).drift,
    ⟨hj.reg, fun w _ hw ↦ ?_⟩⟩, tame hj.val.val small⟩
  have hv := hj.view_one w hw
  exact ⟨hv.mono hc, tame hv.val small⟩

theorem Stride.lower (hf : m.Stride n f x) {j} (hj : j ≤ n) : m.Stride j f x :=
  ⟨hf.cap, hf.drift, hf.mobile.lower hj⟩

theorem Stride.prodMk {g : ℋ (X l → E → H)}
    (hf : m.Stride n f x) (hg : m.Stride n g x) :
    m.Stride n (fun q y ↦ (f q y, g q y)) x :=
  ⟨hf.cap, hf.drift.prodMk hg.drift, hf.mobile.prodMk hg.mobile⟩

theorem Stride.clm (hf : m.Stride n f x) (L : F →L[ℝ] H) :
    m.Stride n (fun q y ↦ L (f q y)) x :=
  ⟨hf.cap, hf.drift.clm L, hf.mobile.clm L⟩

theorem Stride.id (cap : Ev (1 ≤ m.R)) : m.Stride n (fun _ y ↦ y) x :=
  ⟨cap, to_drift cap Drift.id, .id⟩

theorem Stride.linear (cap : Ev (1 ≤ m.R)) (L : E →L[ℝ] F) :
    m.Stride n (fun _ y ↦ L y) x :=
  (id cap).clm L

theorem Pace.prodMk {g : ℋ (X l → E → H)}
    (hf : m.Pace n f x) (hg : m.Pace n g x) :
    m.Pace n (fun q y ↦ (f q y, g q y)) x :=
  ⟨hf.toStride.prodMk hg.toStride, hf.bounded.prodMk hg.bounded⟩

theorem Pace.clm (hf : m.Pace n f x) (L : F →L[ℝ] H) :
    m.Pace n (fun q y ↦ L (f q y)) x :=
  ⟨hf.toStride.clm L, hf.bounded.clm L⟩

theorem Pace.add {g : ℋ (X l → E → F)}
    (hf : m.Pace n f x) (hg : m.Pace n g x) :
    m.Pace n (fun q y ↦ f q y + g q y) x :=
  ⟨⟨hf.cap, hf.drift.add hg.drift, hf.mobile.add hg.mobile⟩, hf.bounded.add hg.bounded⟩

/-- Tiny perturbation of a known pace bound. -/
theorem Pace.of_perturb {a : ℋ (X l → E → F)}
    (base : m.Pace n a x)
    (h : K.g.Sym (m.k+n) (uncurry fun q ↦ f q - a q) (m.p, x) m.cost s)
    (small : ¬ K.g.Dom (1 : ℋ ℝ) (s * m.R ^ (n+1))) :
    m.Pace n f x := by
  simpa using (tiny base.cap (f := fun q y ↦ f q y - a q y) h small).add base

/-- `Pace` for a tiny perturbation of a slow reference field: joint `Sym` on the
perturbation with size staying small even after paying the price of n+1 physical
derivatives. -/
theorem Pace.perturb (cap : Ev (1 ≤ m.R)) {a : ℋ (E → F)}
    (high : K.g.Sym (m.k+n) a x 1 1)
    (low : ordinary.Sym n a x 1 1)
    (h : K.g.Sym (m.k+n) (uncurry fun q ↦ f q - a) (m.p, x) m.cost s)
    (small : ¬ K.g.Dom (1 : ℋ ℝ) (s * m.R ^ (n+1))) :
    m.Pace n f x :=
  (slow cap high low).of_perturb h small

/-! ## Substitution

* `Stride.pull_stock`, `Stride.pull_jet`: observe along `f`. Here only the drift part
  matters: `f` fits the prices for substituting in a joint `Sym`.
* `Stride.stock`, `Stride.jet`: now actually compose. Here also the low physical
  derivatives matter: to compute the new ones, we combine those of `g` (observed
  along `f`) with those of `f`, with no loss.
-/

section
open scoped EvRW
variable {β : Type} [Axes F β] [Fintype β] {g : ℋ (X l → F → H)}
variable {y : ℋ F}

omit [Fintype β] in
theorem Stride.fits (h : m.Stride n f x) :
    K.g.Fits m.k (fun z : X l × E ↦ (z.1, f z.1 z.2)) (m.p, x) m.cost m.cost :=
  Fits.fst_proj.prodMk h.drift.fits_inv

theorem Stride.read (h : m.Stride n f x) (hg : m.Read g y s)
    (he : Ev (f m.p x = y) := by exact Ev.all rfl) :
    m.Read (fun q ↦ g q ∘ f q) x s := by
  change K.g.Sym m.k (uncurry g) (m.p, y) m.cost s at hg
  evrw [← he] at hg
  exact Sym.comp (x := (m.p, x)) (f := fun z ↦ (z.1, f z.1 z.2)) (g := uncurry g) hg h.fits

omit [Axes F β] [Fintype β] in
theorem Stride.pull_reg (h : m.Stride n f x) {j : ℕ}
    (hg : (m.watch (α := β) y).Reg j (fun z ↦ g z.1) Prod.snd)
    (he : Ev (f m.p x = y) := by exact Ev.all rfl) :
    (m.watch (α := α) x).Reg j (fun z ↦ g z.1) (uncurry f) := by
  unfold Watch.Reg at *
  evt [hg, h.drift.uc.continuous, he] with hg hc he
  have ht : Tendsto (fun z : X l × E ↦ (z.1, uncurry f z)) (𝓝 (m.p, x)) (𝓝 (m.p, y)) := by
    rw [← he]
    exact continuousAt_fst.prodMk hc
  exact ht.eventually hg

theorem Stride.pull_stock (h : m.Stride n f x) {j : ℕ}
    (hg : m.Stock j g y) (he : Ev (f m.p x = y) := by exact Ev.all rfl) :
    (m.watch x).Stock j (fun z ↦ g z.1) (uncurry f) := by
  refine ⟨h.pull_reg hg.reg he, fun w hw ↦ ?_⟩
  have hc := hg.clean w hw
  exact ⟨h.read (g := fun q ↦ pds w (g q)) hc.view he,
    hc.tame.congr (he.mono fun e ↦ congrArg (pds w (g m.p)) e.symm)⟩

theorem Stride.pull_jet (h : m.Stride n f x) {j : ℕ}
    (hg : m.Jet j g y s) (he : Ev (f m.p x = y) := by exact Ev.all rfl) :
    (m.watch x).Jet j (fun z ↦ g z.1) (uncurry f) 1 s :=
  ⟨h.pull_reg hg.reg he, fun w hw ↦ h.read (g := fun q ↦ pds w (g q)) (hg.view w hw) he⟩

theorem Stride.stock (h : m.Stride n f x) (hg : m.Stock n g y)
    (he : Ev (f m.p x = y) := by exact Ev.all rfl) :
    m.Stock n (fun q ↦ g q ∘ f q) x :=
  (h.pull_stock hg he).comp (f := fun z ↦ f z.1) (x := Prod.snd) h.mobile

theorem Stride.jet (h : m.Stride n f x) (hg : m.Jet n g y s)
    (he : Ev (f m.p x = y) := by exact Ev.all rfl) :
    m.Jet n (fun q ↦ g q ∘ f q) x s :=
  (h.pull_jet hg he).comp (f := fun z ↦ f z.1) (x := Prod.snd) h.mobile.step

theorem Stride.pace (h : m.Stride n f x) (hg : m.Pace n g y)
    (he : Ev (f m.p x = y) := by exact Ev.all rfl) :
    m.Pace n (fun q ↦ g q ∘ f q) x := by
  have hs := h.stock hg.stock he
  have hd := hg.drift
  evrw [← he] at hd
  exact ⟨⟨h.cap, Drift.comp (x := (m.p, x)) (f := fun z ↦ (z.1, f z.1 z.2))
    (g := uncurry g) hd h.fits, hs.mobile⟩, hs.val.tame⟩

end

theorem Pace.smooth [FiniteDimensional ℝ F]
    (h : m.Pace n f x) {S : Set F} {a : F → H}
    (ha : COn ⊤ a S) (hs : ordinary.Safe S (f m.p x)) :
    m.Pace n (fun q ↦ a ∘ f q) x := by
  let := Axes.ofBasis (Module.finBasis ℝ F)
  have hb := hs.sym ha
  exact h.toStride.pace
    (slow h.cap (hb.of_ordinary.lower le_top) (hb.lower le_top))

end

/-! ## Chart maps as substitutions -/

variable {c : Source.Config}

/-- `Pace` and safety for poses. Compare `Desk.Posed`: we have time as an
independent variable, and also the drift savings needed for substitution. -/
structure Posed (n : ℕ) (D : ℋ (X l → Desk c)) (t : ℋ ℝ) : Prop where
  pose : m.Pace n (fun q ↦ (D q).pose) t
  safe : ordinary.Safe {z | Source.Pose.Valid z} ((D m.p).pose t)

variable {m} {n : ℕ} {D : ℋ (X l → Desk c)} {x : ℋ (X 4)}

theorem time_stride (cap : Ev (1 ≤ m.R)) :
    m.Stride n (fun _ y ↦ y 0) x :=
  Stride.linear cap (.proj 0 : X 4 →L[ℝ] ℝ)

theorem space_pace (cap : Ev (1 ≤ m.R)) (hx : ordinary.Dom (X.tail x) 1) :
    m.Pace n (fun _ y ↦ X.tail y) x :=
  ⟨Stride.linear cap (X.tailL 3), hx⟩

theorem Posed.tail_pace (h : m.Posed n D (x 0)) (hx : ordinary.Dom (X.tail x) 1)
    (a : Source.Pose c → X 3 → X 3)
    (ha : ∀ z : Source.Pose c, z.Valid → ∀ v, CAt ⊤ (uncurry a) (z, v)) :
    m.Pace n (fun q y ↦ a ((D q).pose (y 0)) (X.tail y)) x := by
  have ht := time_stride (n := n) (x := x) h.pose.cap
  have p := (ht.pace h.pose).prodMk (space_pace h.pose.cap hx)
  exact p.smooth (a := uncurry a) (fun _ z ↦ ha _ z.1 _) (h.safe.prod hx.safe_univ_ord)

private theorem Posed.direction (h : m.Posed n D (x 0)) (hx : ordinary.Dom (X.tail x) 1)
    (a : Source.Pose c → X 3 → X 3)
    (ha : ∀ z : Source.Pose c, z.Valid → ∀ v, CAt ⊤ (uncurry a) (z, v)) :
    m.Stride n (fun q y ↦ X.cons (y 0) (a ((D q).pose (y 0)) (X.tail y))) x := by
  have ht := time_stride (n := n) (x := x) h.pose.cap
  have q := h.tail_pace hx a ha
  exact (ht.prodMk q.toStride).clm (X.consEquiv 3).toContinuousLinearEquiv.toContinuousLinearMap

theorem Posed.desk (h : m.Posed n D (x 0)) (hx : ordinary.Dom (X.tail x) 1) :
    Desk.Posed (m.watch x) n (fun z ↦ D z.1) Prod.snd :=
  ⟨(space_pace (n := n) h.pose.cap hx).stock.val,
    (time_stride (n := n) (x := x) h.pose.cap).pull_stock h.pose.stock, h.safe⟩

theorem Posed.phi (h : m.Posed n D (x 0)) (hx : ordinary.Dom (X.tail x) 1) :
    m.Stride n (fun q ↦ (D q).phi) x :=
  h.direction hx _ fun _ v ↦ v.smooth_fwd

theorem Posed.psi (h : m.Posed n D (x 0)) (hx : ordinary.Dom (X.tail x) 1) :
    m.Stride n (fun q ↦ (D q).psi) x :=
  h.direction hx _ fun _ v ↦ v.smooth_back

variable {E α : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E α]

theorem event {t : E →L[ℝ] ℝ} {pose : ℋ (X l → E → Source.Pose c)} {y : ℋ E}
    (h : m.Pace n pose y) (hs : ordinary.Safe {z | Source.Pose.Valid z} (pose m.p y)) :
    m.Stride n (fun q u ↦ (pose q u).event (t u)) y := by
  have hc : COn ⊤ Source.Pose.center {z : Source.Pose c | z.Valid} :=
    fun _ hz ↦ (Source.Pose.Valid.smooth_fwd hz focus).chain
      (f := fun z ↦ (z, focus)) (contDiffAt_id.prodMk contDiffAt_const)
  exact ((Stride.linear h.cap t).prodMk (h.smooth hc hs).toStride).clm
    (X.consEquiv 3).toContinuousLinearEquiv.toContinuousLinearMap

end Meter

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SkeinRoom
