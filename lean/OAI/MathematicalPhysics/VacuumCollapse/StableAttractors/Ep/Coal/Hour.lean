module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Coal.ThirdPacketBurstEmber
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Radio.Rotate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelModes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.VelocityAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.CuspAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Ledger
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.CoordsBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymFamily
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelRolling
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelTame
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSumInduction

/-!
# Rolling calculus with a plot

For mixed derivative costs of plotted Eulerian pulses we use a
grammar. Start with any rolling pulse in fixed comoving
coordinates of the birth; pull it through the moving chart;
allow sums and regular factors. Differentiation (even in the plot)
keeps us in the grammar. Every expression still rolls on taking a
plot slice at the anchor.

All these estimates are for one birth, hour and pricing regime.
We use the Hour proof as a token to keep this context together.

Main application (`rolls`): plot derivatives of the flash of a pulse,
up to order two, satisfy `CPAt`. This is preservation with *rough*
costs — no need for the sharp leading estimates of `Keel`. The damping
after the slot ramp is important, and recorded directly in the grammar
amplitude. To get the beam part we use the node expansion: words preserve
the spatial profile class; coefficients are regular and complex-linear
on the resulting pair.

See `Ember` (lighting hypotheses).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Coal.Hour

set_option autoImplicit false

public section
noncomputable section
open scoped Dominance EvRW Price

open Packet ER Packet.Pour Stitch Wedge Function Filter Topology Set Gauge
open scoped Accelerate FastAdditive FastComplex

variable [Epoch]
variable {γ R : ℋ ℝ} {i : ℋ BID} {s : ℋ Coal} {t : ℋ ℝ}

@[expose] section

/-! ## Grammar definition

Joint variables (two plot, four Eulerian), working at points `(0, Y x)`
for comoving locations `x` in the box.

* `position`: Eulerian point at stage → comoving.
* `cap`: costs for regular factors.
* `pay`: costs for plotted pulses (spacetime derivative costs
  `fee`; plot derivative costs `fee * roof`).
-/

abbrev Joint := X 2 × X 4
abbrev Keys := Fin 2 ⊕ Fin 4

def fee : ℋ ℝ := K.val ^ (2 * p)
def position [Cur] (s : Coal) (i : BID) (v : Joint) :=
  (s.stage v.1).labInv (birth i).center v.2

def Y (_ : Hour γ R i s t) (x : ℋ (X 3)) : ℋ (X 4) := front i (X.cons t x)
def Box (_ : Hour γ R i s t) (x : ℋ (X 3)) := Ev (x ∈ (birth i).parcel.box)

def cap (_ : Hour γ R i s t) : ℋ (Keys → ℝ) :=
  Sum.elim (fun _ => roof γ i t) (fun _ => R)

def pay (_ : Hour γ R i s t) : ℋ (Keys → ℝ) :=
  Sum.elim (fun _ => fee * roof γ i t) (fun _ => fee)

/-- Regular factor. -/
def Reg (d : Hour γ R i s t) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℋ (Joint → E)) (A : ℋ ℝ) :=
  ∀ ⦃x : ℋ (X 3)⦄, d.Box x → K.g.Sym ⊤ f (0, d.Y x) d.cap A

def Germ (d : Hour γ R i s t) {E : Type} (f g : ℋ (Joint → E)) :=
  ∀ ⦃x : ℋ (X 3)⦄, d.Box x → Ev (f =ᶠ[𝓝 (0, d.Y x)] g)

/-- Grammar of plotted pulses. Regular factors applied complex-linearly,
so as to preserve the one-sided spectrum. -/
inductive Pitch (d : Hour γ R i s t) :
    {E : Type} → [NormedAddCommGroup E] → [NormedSpace ℂ E] →
    ℋ (Joint → E) → ℋ ℝ → Prop where
  | move {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℋ (X 4 → E)} {A : ℋ ℝ}
    (hf : Roll (birth i).parcel f t fastT A) : Pitch d (f ∘ position s i) A
  | add {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : ℋ (Joint → E)} {A : ℋ ℝ}
    (hf : Pitch d f A) (hg : Pitch d g A) : Pitch d (fun v => f v + g v) A
  | apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : ℋ (Joint → E)} {M : ℋ (Joint → E →L[ℂ] F)} {A B : ℋ ℝ}
    (hf : Pitch d f A) (hM : d.Reg M B) : Pitch d (fun v => M v (f v)) (B * A)
  | mono {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℋ (Joint → E)} {A B : ℋ ℝ}
    (hf : Pitch d f A) (h : K.g.Dom A B) : Pitch d f B
  | congr {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : ℋ (Joint → E)} {A : ℋ ℝ}
    (hf : Pitch d f A) (e : d.Germ f g) : Pitch d g A

end

/-! ## Geometry and regular factors -/

variable [Ladder] [Loom]
variable {x : ℋ (X 3)} {A B : ℋ ℝ}

section
variable (d : Hour γ R i s t)
include d

@[expose] def axis (_ : Hour γ R i s t) (x : ℋ (X 3)) : ℋ (X 4) :=
  (birth i).com (X.cons t x)

theorem about (hx : d.Box x) : About γ R i s (X.cons t x) :=
  ⟨d, d.shape.box_size hx⟩

theorem stage_y :
    Ev ((s.stage 0).chart (d.axis x) = d.Y x) := by
  evt [d.light.anchor] with ha
  rw [ha]
  rfl

private theorem back (hx : d.Box x) :
    Shines (fun q => (s.stage q).back) 0 (d.Y x) (fun _ => roof γ i t) R := by
  have hg := (d.hot.shines (x := d.axis x) (.all rfl) (d.about hx).bay.space).1.space
  evrw [d.stage_y (x := x)] at hg
  exact (d.hot.shines (.all rfl) hg).2

private def width (_ : Hour γ R i s t) : ℋ ℝ := ((birth i).d t)⁻¹ * R⁻¹

private theorem drift (hx : d.Box x) :
    K.g.Drift ⊤ (position s i) (0, d.Y x) d.cap d.width := by
  evrw [← d.stage_y (x := x)]
  exact (d.about hx).braised.driftInv

private theorem home : Ev (∀ y, position s i (0, front i y) = y) := by
  evt [d.light.anchor, rear_front] with e h
  intro y
  simp only [position, e]
  exact h i y

private theorem here : Ev (position s i (0, d.Y x) = X.cons t x) :=
  d.home.mono fun h => h (X.cons t x)

theorem R_lo : K.g.Dom (1 : ℋ ℝ) R := (meter d.rate).1

theorem R_hi : K.g.Dom R (K.val ^ z) :=
  (meter d.rate).2.trans (by unfold spokes; dominance only)

private theorem pay_cap (k : Keys) : K.g.Dom (d.cap k) (d.pay k) := by
  cases k <;> simp only [cap, pay, fee, Sum.elim_inl, Sum.elim_inr]
  · dominance only
  · dominance only [d.R_hi]

-- Chain-rule budget when moving a profile: derivative of position
-- times derivative cost of profile. Also lets us reprice for "unmoving"
-- symbols, since even fastT is covered (spokes is cheaper).

private theorem pay_motion (k : Keys) :
    K.g.Dom (d.width * d.cap k * fastT) (d.pay k) := by
  cases k <;> simp only [width, cap, fastT, pay, fee, Sum.elim_inl, Sum.elim_inr] <;>
    dominance only [d.R_lo, d.lo]

/-- Transfer a symbol estimate along a ride back to fixed Eulerian
coordinates, paying the rough grammar costs. Used with `About.quiet`
in the step comparison. -/
theorem fixed (hx : d.Box x) {f : ℋ (X 2 → CLight)}
    (hf : K.g.Sym ⊤ (s.ride i f) (0, X.cons t x)
      (Sum.elim (fun _ => roof γ i t) (fun _ => spokes)) A) :
    K.g.Sym ⊤ (uncurry f) (0, d.Y x) d.pay A := by
  have u : K.g.Drift ⊤ (position s i) (0, d.Y x) d.pay spokes⁻¹ := by
    refine (d.drift hx).reprice d.pay_cap fun k => ?_
    have h := d.pay_motion k
    unfold fastT at h
    unfold spokes
    dominance only [h]
  have p : K.g.Fits ⊤ Prod.fst ((0 : X 2), d.Y x) d.pay (fun _ => roof γ i t) :=
    Fits.fst_proj.cost_left d.pay_cap
  evrw [← d.here (x := x)] at hf
  refine (hf.comp (x := (0, d.Y x)) (p.prodMk (u.fits fun _ => by dominance only))).congr ?_
  evt [d.light.round (x := d.Y x) (birth i).center] with h
  exact h.mono fun z e => congrArg (f z.1) e.2.symm

private theorem baton_reg : d.Reg (fun v => baton ((s.stage v.1).input v.2)) 1 := by
  intro x hx
  evrw [← d.stage_y (x := x)]
  exact baton_sym (d.about hx).spot

end

variable {d : Hour γ R i s t}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℋ (Joint → E)}

omit [Ladder] [Loom] in
theorem Reg.diff (hf : d.Reg f A) (k : Keys) :
    d.Reg (pd k f) (A * d.cap k) :=
  fun _ hx => (hf hx).pd k le_top

private theorem Reg.anchor (hf : d.Reg f A) (hx : d.Box x) :
    K.g.Sym ⊤ (fun y => f (0, y)) (d.Y x) (fun _ => K.val ^ z) A :=
  ((hf hx).comp (x := d.Y x) ((Fits.const 0).prodMk Fits.id)).cost fun _ => d.R_hi

end

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-! ## The calculus -/

namespace Pitch

variable {f g : ℋ (Joint → E)}

theorem uc (hf : d.Pitch @f @A) (hx : d.Box x) :
    UCAt ⊤ f (0, d.Y x) := by
  induction hf with
  | move hf =>
    apply uc_then (d.drift hx).uc
    evrw [d.here (x := x)]
    exact hf.loc x hx
  | add _ _ ih jh => exact ih.add jh
  | apply _ hM ih => exact (hM hx).uc.bilinear ih (applyReal _ _)
  | mono _ _ ih => exact ih
  | congr _ e ih => exact ih.congr ((e hx).mono fun he => he.symm)

/-- Zeroth slice rolls. -/
theorem tone (hf : d.Pitch @f @A) :
    Roll (birth i).parcel (fun y => f (0, front i y)) t fastT A := by
  induction hf with
  | move hf =>
    refine hf.congr d.shape ?_
    evt [d.home] with he
    exact fun _ _ => Eventually.of_forall (fun _ => by simp [he])
  | add _ _ ih jh => exact Roll.add ih jh d.shape
  | apply _ hM ih =>
    exact ih.factor d.shape d.hi (fun _ hx => hM.anchor hx)
  | mono _ h ih => exact Roll.mono ih h
  | congr _ e ih =>
    refine ih.congr d.shape (Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_)
    evt [e hx, front_uc i (X.cons t x) 1 le_top] with he hc
    exact (continuousAt_const.prodMk hc.continuousAt).eventually he

section
omit [Ladder] [Loom]

theorem zero : d.Pitch (fun _ => (0 : E)) A :=
  move (f := fun _ => 0) Roll.zero

theorem eq (hf : d.Pitch f A) (e : Ev (∀ v, f v = g v)) : d.Pitch g A :=
  hf.congr fun _ _ => e.mono fun h => Eventually.of_forall h

theorem sum {ι : Type} {u : ℋ (ι → Joint → E)}
    (l : Finset ι) (hu : ∀ i, d.Pitch (u i) A) :
    d.Pitch (fun v => ∑ i ∈ l, u i v) A := by
  rw [← sum_fn₂]
  exact Finset.sum_induction _ (fun f => d.Pitch f A) (fun _ _ => add) zero fun i _ => hu i

theorem clm (hf : d.Pitch f A) (M : E →L[ℂ] F) :
    d.Pitch (fun v => M (f v)) A :=
  (hf.apply (M := fun _ => M) (fun _ _ => .const (.const M))).mono (by dominance only)

theorem sub (hf : d.Pitch f A) (hg : d.Pitch g A) :
    d.Pitch (fun v => f v - g v) A := by
  simp only [sub_eq_add_neg]
  exact hf.add (hg.clm (-ContinuousLinearMap.id _ _))

theorem smul (hf : d.Pitch f A) {r : ℋ (Joint → ℝ)} (hr : d.Reg r B) :
    d.Pitch (fun v => r v • f v) (B * A) :=
  let L : ℝ →L[ℝ] E →L[ℂ] E :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℂ E)
  hf.apply (M := fun v => L (r v)) fun _ hx => (hr hx).clm L

end

omit [Epoch] [Ladder] [Loom] in
private theorem diff_germ {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {a : ℋ U} {l : ℋ (U → V)}
    (h : UCAt ⊤ l a) :
    Ev (∀ᶠ u in 𝓝 a, DifferentiableAt ℝ l u) := by
  evt [h 1 le_top] with h
  exact h.ev_nat.mono fun _ hg => hg.diff1

private theorem move_diff {l : ℋ (X 4 → E)}
    (hl : Roll (birth i).parcel l t fastT A) (k : Keys) :
    d.Pitch (pd k (l ∘ position s i)) (A * d.pay k) := by
  let u : ℋ (Fin 4 → Joint → E) :=
    fun j v => Axes.coord j (pd k (position s i) v) • pd j l (position s i v)
  have dp (j : Fin 4) : Roll (birth i).parcel (pd j l) t fastT (A * fastT) := by
    induction j using Fin.cases with
    | zero => exact hl.time
    | succ j =>
      exact (hl.spatial d.shape j).mono (((tone_spokes d.shape).trans spokes_fast).mul_left _)
  have hu (j : Fin 4) : d.Pitch (u j) (A * d.pay k) :=
    ((move (dp j)).smul (r := Axes.coord j ∘ pd k (position s i))
      (B := d.width * d.cap k) (fun _ hx => ((d.drift hx).pd k le_top).coord j)).mono
      (by dominance only [d.pay_motion k])
  refine (sum Finset.univ hu).congr fun x hx => ?_
  have h : UCAt ⊤ l (position s i (0, d.Y x)) := by
    evrw [d.here (x := x)]
    exact hl.loc x hx
  evt [diff_germ h, diff_germ (d.drift hx).uc] with hl hg
  filter_upwards [hg, hg.self_of_nhds.continuousAt.eventually hl] with v hg hl
  exact (pd_comp k hl hg).symm

/-- Closure under spacetime or plot differentiation. -/
theorem diff (hf : d.Pitch @f @A) (k : Keys) :
    d.Pitch (pd k f) (A * d.pay k) := by
  induction hf with
  | move hl => exact move_diff hl k
  | add hf hg ih jh =>
    refine (ih.add jh).congr fun x hx => ?_
    evt [diff_germ (hf.uc hx), diff_germ (hg.uc hx)] with hf hg
    filter_upwards [hf, hg] with v hf hg
    exact (pd_add k hf hg).symm
  | apply hf hM ih =>
    refine (add ((hf.apply (hM.diff k)).mono ?_) ((ih.apply hM).mono ?_)).congr
      fun x hx => ?_
    · dominance only [d.pay_cap k]
    · dominance only
    evt [diff_germ (hf.uc hx), diff_germ (hM hx).uc] with hf hM
    filter_upwards [hf, hM] with v hf hM
    exact (pd_bilinear (applyReal _ _) k hM hf).symm
  | mono _ h ih => exact ih.mono (by dominance only [h])
  | congr _ e ih =>
    refine ih.congr fun x hx => ?_
    evt [e hx] with he
    exact he.eventuallyEq_nhds.mono fun _ hy => pd_congr k hy

theorem words (hf : d.Pitch f A) (v : List (Fin 2)) :
    d.Pitch (pds (v.map Sum.inl) f) (A * (fee * roof γ i t) ^ v.length) := by
  induction v with
  | nil => simpa using hf
  | cons k v ih =>
    simp only [List.map_cons, pds_cons, List.length_cons, pow_succ]
    simpa only [pay, Sum.elim_inl, mul_assoc] using ih.diff (.inl k)

/-- Plot derivative at zero rolls. -/
theorem sampled {l : ℋ (X 2 → X 4 → E)} (hl : d.Pitch (uncurry l) A)
    (v : List (Fin 2)) :
    Roll (birth i).parcel (slice v l ∘ front i) t fastT (A * (fee * roof γ i t) ^ v.length) := by
  refine (hl.words v).tone.congr d.shape (Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_)
  evt [hl.uc hx v.length le_top, front_uc i (X.cons t x) 1 le_top] with h hc
  filter_upwards [(continuousAt_const.prodMk hc.continuousAt).eventually h.ev_nat]
    with y hy using (pds_left v hy).symm

theorem spatial {l : ℋ (X 2 → X 4 → E)} (hl : d.Pitch (uncurry l) A)
    (k : Fin 4) :
    d.Pitch (uncurry fun q => pd k (l q)) (A * fee) :=
  (hl.diff (.inr k)).congr fun _ hx =>
    (germ_right (hl.uc hx) k).mono fun h => h.symm

omit [Ladder] [Loom] in
theorem pi {ι : Type} [Fintype ι] {u : ℋ (Joint → ι → E)}
    (hu : ∀ j, d.Pitch (fun v => u v j) A) :
    d.Pitch u A := by
  classical
  refine (sum Finset.univ (fun j => (hu j).clm (.single ℂ (fun _ => E) j))).eq ?_
  evt []
  intro v
  funext j
  simp [Finset.sum_apply, Pi.single_apply]

variable {l : ℋ (X 2 → CLight)}

theorem sheeted (hl : d.Pitch (uncurry l) A) :
    d.Pitch (uncurry fun q => sheet (l q)) (A * fee ^ 2) := by
  apply pi
  rintro (⟨j⟩ | ⟨k, j⟩ | ⟨k, h, j⟩ | ⟨_⟩)
  · exact (hl.clm (.proj j)).mono (by unfold fee; dominance only)
  · exact ((hl.spatial k).clm (.proj j)).mono (by unfold fee; dominance only)
  · exact (((hl.spatial h).spatial k).clm (.proj j)).mono (by dominance only)
  · exact zero

/-- Apply the stage operator. -/
theorem wave (hl : d.Pitch (uncurry l) A) :
    d.Pitch (uncurry fun q => (s.stage q).L (l q)) (A * fee ^ 2) :=
  ((hl.sheeted.apply d.baton_reg).mono (by dominance only)).congr fun _ hx =>
    (germ_L (hl.uc hx)).mono fun h => h.symm

end Pitch

/-! ## Radiation words

We need the complex comoving profiles at the nodes of the radiation
tree. Each is packed: take the word on the real and imaginary parts;
the *pair as a whole* stays packed throughout the recursion. -/

open Source

private def twine (f g : Profile) : CMsg :=
  fun x j => ⟨f x j, g x j⟩

private def twill (w : Word) (μ : CMsg) : CMsg :=
  duet (w.profile cfg) μ

section
omit [Loom]
variable {P : ℋ Parcel} (hp : Shape P)
include hp

private theorem twin_diff {f g : ℋ Profile} (h : Packed P (twine f g) A) (j : Fin 3) :
    Packed P (twine (pd j f) (pd j g)) (A * P.tone) := by
  refine (h.spatial hp j).local_congr hp fun x hx => ?_
  evt [Pitch.diff_germ (h.sym hp hx).uc] with h
  filter_upwards [h] with y hy
  have hr := pd_clm j Pour.reCLM hy
  have hi := pd_clm j Pour.imCLM hy
  exact funext fun k => Complex.ext (congrFun hr k) (congrFun hi k)

private theorem twin_diffs {f g : ℋ Profile} (h : Packed P (twine f g) A) (w : List (Fin 3)) :
    Packed P (twine (pds w f) (pds w g)) (A * P.tone ^ w.length) := by
  induction w with
  | nil => simpa using h
  | cons j w ih =>
    simpa only [List.length_cons, pow_succ, pds_cons, mul_assoc] using twin_diff hp ih j

private theorem twin_action {f g : ℋ (ℕ → Profile)} (h : ∀ k, Packed P (twine (f k) (g k)) A)
    (w : Word) (k : ℕ) :
    Packed P (twine (w.act f k) (w.act g k)) (A * P.tone ^ w.order) := by
  induction w generalizing k with
  | nil => simpa [Word.order, Word.act] using h k
  | cons l w ih =>
    change Packed P (twine (l.act (Word.act w f) k) (l.act (Word.act w g) k)) _
    have eo : Word.order (l :: w) = l.order + Word.order w := by simp [Word.order]
    simp only [eo]
    cases l with
    | prim =>
      simp only [Letter.order, zero_add]
      exact ih _
    | diff j =>
      simp only [Letter.order, add_comm 1, pow_succ, ← mul_assoc]
      exact twin_diff hp (ih k) j
    | mul j =>
      simp only [Letter.order, zero_add]
      have h₁ := (ih k).coord hp j
      let c : ℝ := if j = 0 then k else 0
      convert h₁.sub ((ih (k + 1)).fixed (c • ContinuousLinearMap.id ℂ _)) using 1
      funext _ x l
      by_cases he : j = 0 <;>
        apply Complex.ext <;> simp [twine, Letter.act, c, he]

private theorem twill_pack {μ : ℋ CMsg} (h : Packed P μ A) (w : Word) :
    Packed P (twill w μ) (A * P.tone ^ (cfg.moments + w.order)) := by
  have h₀ : Packed P (twine (Pour.reCLM ∘ μ) (Pour.imCLM ∘ μ)) A := h
  simp only [pow_add, ← mul_assoc]
  refine twin_action hp (f := data cfg (Pour.reCLM ∘ μ)) (g := data cfg (Pour.imCLM ∘ μ))
    (fun k => ?_) w 0
  by_cases hk : cfg.moments < k
  · simp only [data, ite_eq_left hk]
    exact Packed.zero
  simp only [data, ite_eq_right hk]
  apply (twin_diffs hp h₀ _).mono
  simp only [List.length_replicate]
  dominance only [hp.tone_lo, Nat.sub_le cfg.moments k]

private theorem node_pack {μ : ℋ CMsg} (h : Packed P μ A) (n : Node cfg) :
    Packed P (twill n.word μ) (A * K.val ^ z) :=
  (twill_pack hp h n.word).mono (by
    have hl : cfg.moments + n.word.order ≤ 12 * srcDepth := by
      have h : n.word.order ≤ 2 * srcDepth := n.order
      change 10 * srcDepth + _ ≤ _
      omega
    have h' : K.g.Dom (P.tone ^ (cfg.moments + n.word.order)) (P.tone ^ (12 * srcDepth)) := by
      dominance only [hp.tone_lo, hl]
    refine Dom.refl.mul ((h'.trans ((tone_spokes hp).pow _)).trans ?_)
    unfold spokes
    dominance only)

end

/-! ## Node coefficients -/

open Source.Radio (rotate rotate_eq sym_rotate)

def blend : (Fin 2 → Ten ℝ) →L[ℝ] X 2 →L[ℝ] Ten ℝ :=
  ∑ j : Fin 2, ((ContinuousLinearMap.smulRightL ℝ (X 2) (Ten ℝ)) (.proj j)).comp (.proj j)

omit [Epoch] [Ladder] [Loom] in
theorem blend_eq (C : Fin 2 → Ten ℝ) (v : X 2) :
    blend C v = ∑ j, v j • C j := by
  simp [blend]

/-- Regular coefficient at a node. Remaining factors in the expansion
of `cast` are `hem` (cutoff), `pennon` (power), word profile. -/
@[expose] def node (S : Packet.Stage) (c t : ℝ) (n : Node cfg) : X 2 →L[ℝ] Ten ℝ :=
  S.amp t • (blend (column (S.axis t) (S.slots t) n)).comp (rotate (2 * rates.ω * (t - c)))

private def hem (S : Packet.Stage) (x : X 4) := cut (X.tail (S.back x))

private def pennon [Cur] (b : Birth) (t : ℝ) (n : Node cfg) :=
  b.d t ^ (Source.m rates + n.word.gain rates)

section
omit [Ladder] [Loom]

theorem node_eq (S : Packet.Stage) (c t : ℝ) (n : Node cfg) (a : X 2) :
    node S c t n a = S.amp t • ∑ j, rot (2 * rates.ω * (t - c)) a j •
      column (S.axis t) (S.slots t) n j := by
  simp only [node, smul_apply, ContinuousLinearMap.comp_apply,
    blend_eq, rotate_eq]

theorem tip_eq (S : Packet.Stage) (c t : ℝ) (a : X 2) :
    S.tip c t a = node S c t (Source.root cfg) a :=
  (node_eq ..).symm

variable [Cur]

private theorem cast_nodes (S : Packet.Stage) (b : Birth) (f : Profile) (x : X 4) :
    S.cast b.center f x = hem S x • ∑ n, pennon b (x 0) n •
      node S b.center (x 0) n (n.word.profile cfg f (X.tail (S.labInv b.center x))) := by
  unfold Packet.Stage.cast
  rw [comp_apply]
  unfold Packet.Stage.casing
  dsimp only
  rw [show S.back x 0 = x 0 from rfl, mul_smul]
  unfold Source.shell Source.singular
  apply congrArg (hem S x • ·)
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [node_eq, smul_comm (pennon ..), Finset.smul_sum (r := pennon b (x 0) n)]
  apply congrArg (S.amp (x 0) • ·)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul]
  rfl

private theorem beam_nodes (S : Packet.Stage) (b : Birth) (μ : CMsg) (x : X 4) :
    S.beam b.center μ x = hem S x • ∑ n, pennon b (x 0) n •
      chord (node S b.center (x 0) n) (twill n.word μ (X.tail (S.labInv b.center x))) := by
  apply Pour.split
  · simp only [re_beam, map_smul, map_sum, re_chord]
    exact cast_nodes ..
  · simp only [im_beam, map_smul, map_sum, im_chord]
    exact cast_nodes ..

end

section
variable (d)
include d

theorem axis_safe : ordinary.Safe {j | Temporal (unpack j)} ((s.stage 0).axis t) := by
  have h := d.hot.spot (x := X.cons t Cyl.focus) (.all rfl) axis_bay.wick
  exact h.safe.map (f := Inp.g) (by unfold Inp.g; fun_prop) fun _ hx => hx

/-- Symbol estimate for a plot of time-only quantities. -/
abbrev clocked {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (_ : Hour γ R i s t) (f : ℋ (X 2 × ℝ → U)) (A : ℋ ℝ) :=
  K.g.Sym ⊤ f (0, t) (Sum.elim (fun _ => roof γ i t) (fun _ => R)) A

theorem slot_sym :
    d.clocked (uncurry fun q => (s.stage q).slots) 1 := by
  have h := d.hot.slots.sym [] (by simp)
  simp only [pds_nil] at h
  exact h

private theorem column_sym :
    d.clocked (fun v => column ((s.stage v.1).axis v.2) ((s.stage v.1).slots v.2)) 1 :=
  (d.hot.axis.prodMk d.slot_sym).smooth
    (fun _ h => smooth_column h.1 h.2) (d.axis_safe.prod d.hot.safe).liftFromOrdinary

theorem node_sym (c : ℋ ℝ) (n : Node cfg) :
    d.clocked (fun v => chord (node (s.stage v.1) c v.2 n)) 1 := by
  have h : K.g.Drift ⊤ Prod.snd ((0 : X 2), t)
      (Sum.elim (fun _ => roof γ i t) (fun _ => R)) 1 :=
    Drift.coord_self (x := ((0 : X 2), t)) (.inr ()) (by simpa using d.R_lo)
  have hr := sym_rotate ((h.sub (.const c)).clm ((2 * rates.ω) • ContinuousLinearMap.id ℝ ℝ))
  have hb := (d.column_sym.clm (.proj n)).clm blend
  exact ((d.hot.amp.smul (hb.bilinear hr (.compL ℝ _ _ _))).mono (by dominance only)).clm chord

private theorem tick (x : ℋ (X 3)) :
    K.g.Drift ⊤ (fun v : Joint => v.2 0) (0, d.Y x) d.cap R⁻¹ :=
  Drift.coord_self (x := ((0 : X 2), d.Y x)) (.inr 0)
    (by change K.g.Dom _ (R⁻¹ * R); dominance only [d.R_lo])

private theorem node_reg (c : ℋ ℝ) (n : Node cfg) :
    d.Reg (fun v => chord (node (s.stage v.1) c (v.2 0) n)) 1 := by
  intro x _
  exact (d.node_sym c n).comp (f := fun v : Joint => (v.1, v.2 0)) (x := (0, d.Y x))
    (Fits.fst_proj.prodMk ((d.tick x).fits fun _ => by dominance only))

private theorem hem_reg : d.Reg (fun v => hem (s.stage v.1) v.2) 1 := by
  intro x hx
  have h := d.back hx
  refine (((h.drift.clm (X.tailL 3)).mono (by dominance only [d.R_lo])).smooth
    (g := cut) (S := Set.univ) (fun _ _ => cut_reg _) ?_)
  obtain ⟨C, hC⟩ := h.space
  refine Safe.of_norm_le (Safe.const (Set.mem_univ C)) ?_
  simpa using hC

private theorem pennon_reg (n : Node cfg) :
    d.Reg (fun v => pennon (birth i) (v.2 0) n) ((birth i).d t ^ Source.m rates) := by
  intro x _
  refine ((sym_depth K.g rates (birth i).center t
    (Source.m rates + n.word.gain rates)).comp (f := fun v : Joint => v.2 0) (x := (0, d.Y x))
    ((d.tick x).fits fun _ => by change K.g.Dom (1 * R⁻¹) _; dominance only [d.R_lo])).mono ?_
  change K.g.Dom ((birth i).d t ^ _) _
  dominance only [d_pos (birth i) t, d.hi, n.gain_nonneg Loom.rates_good]

omit [Ladder] [Loom] in
private theorem q_reg (j : Fin 2) : d.Reg (fun v => v.1 j) (roof γ i t)⁻¹ :=
  fun _ _ => q_sym _ _ (roof_pos ..) j

theorem ramp_reg : d.Reg (fun v => (birth i).ramp (v.2 0)) 1 :=
  fun _ _ => ramp_sym _ d.R_lo

end

/-! ## Plotted fire and flash -/

variable (d)

private theorem beam_pitch {μ : ℋ CMsg} (h : Put (birth i).parcel μ A) :
    d.Pitch (fun v => (s.stage v.1).beam (birth i).center μ v.2)
      ((birth i).d t ^ Source.m rates * (A * K.val ^ z)) := by
  let u : ℋ (Node cfg → Joint → Ten ℂ) := fun n v =>
    pennon (birth i) (v.2 0) n • chord (node (s.stage v.1) (birth i).center (v.2 0) n)
      (twill n.word μ (X.tail ((s.stage v.1).labInv (birth i).center v.2)))
  have hu (n : Node cfg) :
      d.Pitch (u n) ((birth i).d t ^ Source.m rates * (A * K.val ^ z)) := by
    have r := (node_pack d.shape h.packed n).roll d.shape t fastT
    exact (((Pitch.move r).apply (d.node_reg _ n)).smul (d.pennon_reg n)).mono
      (by dominance only)
  exact (((Pitch.sum Finset.univ hu).smul d.hem_reg).mono (by dominance only)).eq
    (.all (fun v => (beam_nodes ..).symm))

omit [Ladder] [Loom] in
private theorem beam_aff (S : Packet.Stage) (c : ℝ) {μ : CMsg} {u : Fin 2 → CMsg}
    (h : Clear μ) (hu : ∀ j, Clear (u j)) (q : X 2) (x : X 4) :
    S.beam c (μ + ∑ j, q j • u j) x = S.beam c μ x + ∑ j, q j • S.beam c (u j) x := by
  rw [beam_add h (.sum fun j _ => (hu j).smul _)]
  simp only [Fin.sum_univ_two]
  rw [beam_add ((hu _).smul _) ((hu _).smul _), beam_smul (hu _), beam_smul (hu _)]

private theorem affine_pitch {M : ℋ (X 2 → CMsg)}
    (h : Affixed (birth i).parcel M 0 (fun _ => roof γ i t) A) :
    d.Pitch (fun v => (s.stage v.1).beam (birth i).center (M v.1) v.2)
      ((birth i).d t ^ Source.m rates * (A * K.val ^ z)) := by
  obtain ⟨h₀, f, he, hf⟩ := h
  refine ((d.beam_pitch h₀).add (Pitch.sum Finset.univ fun j =>
    ((d.beam_pitch (hf j)).smul (d.q_reg j)).mono (by dominance only))).eq ?_
  evt [he, put_clear d.shape h₀, put_clear d.shape (hf 0), put_clear d.shape (hf 1)]
    with he h₀ h1 h2
  simp only [Pi.zero_apply, sub_zero] at he
  rintro ⟨q, y⟩
  conv_rhs => rw [he]
  exact (beam_aff _ _ h₀ (fun j => by fin_cases j <;> assumption) q y).symm

/-- The plotted beam belongs to the grammar. -/
theorem flame_pitch :
    d.Pitch (uncurry (s.flame i)) ((birth i).d t ^ Source.m rates * K.val ^ (2 * z)) :=
  (d.affine_pitch (d.toFuel.pulse.msg t)).mono (by unfold freight; dominance only)

omit [Ladder] [Loom] in
theorem smoke_pitch :
    d.Pitch (uncurry (s.smoke i))
      ((birth i).d t ^ Source.m rates * Real.exp ((birth i).slot - t)) := by
  obtain ⟨f, he, hf⟩ := d.extra
  refine (Pitch.sum Finset.univ fun j =>
    ((Pitch.move ((hf j).roll t)).smul (d.q_reg j)).mono ?_).eq ?_
  · unfold Birth.damp
    have h := (roof_leg (i := i) (t := t) d.weight).1
    unfold charge at h
    dominance only [h]
  · evt [he]
    rintro ⟨q, y⟩
    simp only [smoke, uncurry_apply_pair, he, comp_apply, Finset.sum_apply, Pi.smul_apply,
      position]

/-- The plotted flash belongs at damped amplitude. -/
theorem flash_pitch :
    d.Pitch (uncurry (s.flash i))
      ((birth i).d t ^ Source.m rates * Real.exp ((birth i).slot - t) * K.val ^ (10 * p)) := by
  -- Outside the ramp, flash is just L(smoke) locally;
  -- during the ramp, don't need damping.
  by_cases ht : Ev (t ∈ Icc (birth i).slot ((birth i).slot + 1))
  · have hl := exp_dom_offset (G := K.g) (s := 0) (t := (birth i).slot - t)
      (C := 1) (by evt [ht]; price only [ht.2])
    have hf : d.Pitch (uncurry (s.fire i))
        ((birth i).d t ^ Source.m rates * Real.exp ((birth i).slot - t) * K.val ^ (2 * z)) := by
      refine (Pitch.add ((d.flame_pitch.smul d.ramp_reg).mono ?_)
        (d.smoke_pitch.mono ?_)).eq (.all fun _ => (fire_eq ..).symm) <;>
        dominance only [hl]
    refine (Pitch.sub (hf.wave.mono ?_)
      ((d.flame_pitch.wave.smul d.ramp_reg).mono ?_)).eq
      (.all fun _ => (flash_eq ..).symm) <;>
      unfold fee <;> dominance only [hl]
  · refine (d.smoke_pitch.wave.mono (by unfold fee; dominance only)).congr fun x hx => ?_
    evt [Ev.not_iff.mpr ht, d.flame_pitch.uc hx 2 le_top, d.smoke_pitch.uc hx 2 le_top]
      with ht hf hg
    have hc : ContinuousAt (fun v : Joint => v.2 0) (0, d.Y x) := by fun_prop
    filter_upwards [hc.eventually (isClosed_Icc.isOpen_compl.mem_nhds ht),
      hf.eventually (by simp), hg.eventually (by simp)] with ⟨q, y⟩ ht hf hg
    exact (flash_lone ht (slice_right hf) (slice_right hg)).symm

private theorem span_season (hi : Born i) (ht : Ev (t ∈ (birth i).span)) :
    Ev (t ∈ (birth i).season) := by
  evt [ht, (Loom.roster.timed hi).time] with ht he
  exact he.2.2 ht

theorem of_span (h : Fuel γ R i s) (ht : Ev (t ∈ (birth i).span)) :
    Hour γ R i s t := by
  obtain ⟨hl, hu⟩ := (Loom.roster.timed h.born).span ht
  exact ⟨h, (span_season h.born ht).mono fun hh => .inl hh,
    hu.mono (by price only), hl.mono (by price only)⟩

/-- CP on the fixed-coordinate flash through second order variations. -/
theorem rolls (h : Fuel γ R i s) (v : List (Fin 2)) (hv : v.length ≤ 2) :
    CPAt (birth i) (Source.m rates - 1)
      (fun t => Real.exp (γ * t) ^ v.length * K.val ^ (100 * p))
      (s.sample i v) := by
  refine CPAt.intro_span h.born (h.body v) fun t ht => ?_
  have d := of_span h ht
  apply Roll.mono (d.flash_pitch.sampled v)
  have hm := roof_down h.weight (span_season h.born ht)
  unfold charge at hm
  unfold fee Birth.damp
  dominance only [d.hi, d_pos (birth i) t, hm, hv]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Coal.Hour
