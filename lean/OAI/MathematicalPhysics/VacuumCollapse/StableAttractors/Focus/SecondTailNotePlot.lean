module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondTailNoteMap
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.BlendAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDivide
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTaylorSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.ProfileAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Taylor coefficients read from a logbook (implementation, [V] K)

The error, cusp and column on a logbook can all be read the same way:
a fixed linear map on its entries to finite-dimensional data,
followed by Taylor operations for a fixed smooth map of these data.
Smoothness at the constant entry suffices regardless of the higher
entries; all convenient realizations by plots give the very same coefficients.
This will let us use a different truncation each time, with or without
trimming to enforce alignment.

Here we prove this in a form convenient for
* blending (Taylor interpolation),
* changing the top coefficient (macro correction),
* parity and other degree invariants,
* extracting coefficients from actual plots (also provisional chords).

Key results here:
* `Reading` API for those Taylor operations (including `blend`, `response`);
* `Records` for chord plots and `Logbook.Readable` for the truncated
  polynomial plots used in `Trench` (canonical smooth part);
* `tape_expansion` allows us instead to use plots given by
  joint regularity in plot and spacetime variables, and agreement
  of coefficients. So we can impose a nonlinear constraint on
  actual plots, and read consequences onto the trench coefficients.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false
@[expose] public section
noncomputable section

open Filter Topology
open scoped Accelerate FastAdditive

local notation "𝔓" => ℝ × ℝ

/-! ## Taylor operations -/

section
variable {E F X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [AddCommGroup X] [Module ℝ X]

/-- A plot realizing a prescribed Taylor expansion. -/
structure Expansion (z : Tick) (a : Tick → E) (p : 𝔓 → E) : Prop where
  reg : CAt ⊤ p 0
  coeff {t} : t ≤ z → plotCoeff t p = a t

namespace Expansion
variable {z : Tick} {a : Tick → E} {p : 𝔓 → E}

theorem base (h : Expansion z a p) : p 0 = a 0 := by
  simpa using h.coeff (Tick.zero_le _)

theorem matchTo (h : Expansion z a p) {b} (e : ∀ t ≤ z, a t = b t) :
    Expansion z b p :=
  ⟨h.reg, fun ht => (h.coeff ht).trans (e _ ht)⟩

theorem clm (h : Expansion z a p) (L : E →L[ℝ] F) :
    Expansion z (fun t => L (a t)) (fun e => L (p e)) :=
  ⟨h.reg.clm L, fun ht => by rw [plotCoeff_clm _ _ h.reg, h.coeff ht]⟩

theorem prod (h : Expansion z a p) {b : Tick → F} {q} (k : Expansion z b q) :
    Expansion z (fun t => (a t, b t)) (fun e => (p e, q e)) :=
  ⟨h.reg.prodMk k.reg, fun ht => by
    rw [plotCoeff_prodMk _ h.reg k.reg, h.coeff ht, k.coeff ht]⟩

theorem polynomial {s : Finset Tick} (hs : ∀ t ≤ z, t ∈ s) (a : Tick → E) :
    Expansion z a (fun e => ∑ t ∈ s, t.mono e • a t) := by
  have h (t : Tick) : CAt ⊤ (fun e => t.mono e • a t) 0 :=
    t.mono_c.contDiffAt.fun_smul contDiffAt_const
  refine ⟨ContDiffAt.sum (fun t _ => h t), fun {t} ht => ?_⟩
  rw [plotCoeff_sum t (fun t _ => h t)]
  simp [plotCoeff_mono_const, hs _ ht]

theorem exists_plot (z : Tick) (a : Tick → E) : ∃ p, Expansion z a p :=
  ⟨_, polynomial (fun _ h => Finset.mem_Iic.mpr h) a⟩

theorem insert (h : Expansion z a p) {b} (hl : ∀ t < z, b t = a t) :
    Expansion z b (fun e => p e + z.mono e • (b z - a z)) := by
  have k : CAt ⊤ (fun e => z.mono e • (b z - a z)) 0 :=
    z.mono_c.contDiffAt.fun_smul contDiffAt_const
  refine ⟨h.reg.add k, fun {t} ht => ?_⟩
  rw [plotCoeff_add _ h.reg k, plotCoeff_mono_const, h.coeff ht]
  rcases ht.eq_or_lt with rfl | ht
  · simp
  · simp [ht.ne, hl _ ht]
end Expansion

/-- A coefficient obtained by smooth postcomposition from linear
observations of a series. Reads on *any* plot after observing. -/
structure Reading (z : Tick) (b : Tick → X)
    (L : X →ₗ[ℝ] E) (f : E → F) (u : F) : Prop where
  reg : CAt ⊤ f (L (b 0))
  read {p} : Expansion z (fun t => L (b t)) p →
    plotCoeff z (fun e => f (p e)) = u

namespace Reading
variable {z : Tick} {b : Tick → X} {L : X →ₗ[ℝ] E} {f : E → F} {u : F} {p : 𝔓 → E}

theorem post (h : Reading z b L f u) (hp : Expansion z (fun t => L (b t)) p) :
    CAt ⊤ f (p 0) := hp.base.symm ▸ h.reg

theorem unique (h : Reading z b L f u) {v} (k : Reading z b L f v) : u = v := by
  obtain ⟨_, hp⟩ := Expansion.exists_plot z (fun t => L (b t))
  exact (h.read hp).symm.trans (k.read hp)

/-- Enough to verify on one plot (smooth postcomposition preserves
matching through a tick). -/
theorem of_plot (hp : Expansion z (fun t => L (b t)) p) (hf : CAt ⊤ f (p 0))
    (hu : plotCoeff z (fun e => f (p e)) = u) :
    Reading z b L f u where
  reg := hp.base ▸ hf
  read hq := (plotCoeff_post hq.reg hp.reg
    (fun _ ht => (hq.coeff ht).trans (hp.coeff ht).symm) hf).trans hu

/-- Commutes with graded interpolation. -/
theorem blend {ι : Type} [Fintype ι] {B : Blend ι} (h : Reading z b L f u)
    (hz : z ≤ B.cap) {d : ι → Tick → X} {v : ι → F}
    (hd : ∀ i, Reading z (d i) L f (v i))
    (hr : ∀ t ≤ z, B.Rel t (fun i => d i t) (b t)) : B.Rel z v u := by
  choose p hp using fun i => Expansion.exists_plot z (fun t => L (d i t))
  obtain ⟨q, hq⟩ := Expansion.exists_plot z (fun t => L (b t))
  have k : B.Dials z p q := by
    refine ⟨fun i => (hp i).reg, hq.reg, fun t ht => ?_⟩
    simp only [(hp _).coeff ht, hq.coeff ht]
    exact (hr t ht).map L
  have hh := (k.post hz (h.post hq)).rel z le_rfl
  simpa only [(hd _).read (hp _), h.read hq] using hh

theorem quiet (h : Reading z b L f u) (hq : ∀ t ≤ z, t ≠ 0 → b t = 0) :
    u = if z = 0 then f (L (b 0)) else 0 := by
  rw [← h.read (p := fun _ => L (b 0)) _, plotCoeff_const]
  refine ⟨contDiffAt_const, fun {t} ht => ?_⟩
  rw [plotCoeff_const]
  by_cases he : t = 0
  · simp [he]
  · simp [he, hq _ ht he]

/-- Rescaling symmetry from the inputs. -/
theorem silent (h : Reading z b L f u) (r : 𝔓) (hz : z.mono r ≠ 1)
    (hq : ∀ t ≤ z, t.mono r ≠ 1 → b t = 0) : u = 0 := by
  obtain ⟨p, hp⟩ := Expansion.exists_plot z (fun t => L (b t))
  let d (e : 𝔓) := (r.1 * e.1, r.2 * e.2)
  have hk : Expansion z (fun t => L (b t)) (fun e => p (d e)) := by
    refine ⟨CAt.chain ?_ ?_, fun {t} ht => ?_⟩
    · rw [show d 0 = 0 from Prod.ext (mul_zero _) (mul_zero _)]; exact hp.reg
    · exact (contDiffAt_const.mul contDiffAt_fst).prodMk (contDiffAt_const.mul contDiffAt_snd)
    rw [plotCoeff_scale _ _ hp.reg, hp.coeff ht]
    by_cases he : t.mono r = 1
    · simp [he]
    · simp [hq t ht he]
  have e := h.read hk
  rw [plotCoeff_scale z r ((h.post hp).chain hp.reg), h.read hp] at e
  have : (z.mono r - 1) • u = 0 := by rw [sub_smul, one_smul, e, sub_self]
  exact (smul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hz)

theorem odd (h : Reading z b L f u) (hz : Odd z.n)
    (hq : ∀ t ≤ z, Odd t.n → b t = 0) : u = 0 := by
  refine h.silent (-1, 1) (by norm_num [Tick.mono, hz.neg_one_pow]) (fun t ht he => hq t ht ?_)
  rcases Nat.even_or_odd t.n with h | h
  · exact (he (by simp [Tick.mono, h.neg_one_pow])).elim
  · exact h

theorem var (h : Reading z b L f u) (hz : z.δ = true)
    (hq : ∀ t ≤ z, t.δ = true → b t = 0) : u = 0 := by
  refine h.silent (1, 0) (by simp [Tick.mono, hz]) (fun t ht he => hq t ht ?_)
  cases h : t.δ
  · exact (he (by simp [Tick.mono, h])).elim
  · rfl

/-- Response to a single top-order insertion. -/
theorem response [CompleteSpace F] (h : Reading z b L f u) (hz : z ≠ 0)
    {d : Tick → X} {v} (hd : Reading z d L f v) (he : ∀ t < z, d t = b t) :
    v - u = fderiv ℝ f (L (b 0)) (L (d z - b z)) := by
  obtain ⟨p, hp⟩ := Expansion.exists_plot z (fun t => L (b t))
  let δ := L (d z) - L (b z)
  have hq : Expansion z (fun t => L (d t)) (fun e => p e + z.mono e • δ) :=
    hp.insert (fun t ht => congrArg L (he t ht))
  -- Now divide out the top monomial in f(inserted plot) - f(p).
  have hs : CAt ⊤ (fun e => slopeAt f (p e) δ (z.mono e)) 0 := by
    apply contDiffAt_slopeAt hp.reg contDiffAt_const z.mono_c.contDiffAt
    · simpa using h.post hp
    · simpa [hz] using h.post hp
  rw [← hd.read hq, ← h.read hp,
    ← plotCoeff_sub z (hq.reg.thenPost (hd.post hq)) ((h.post hp).chain hp.reg)]
  simp only [← smul_slopeAt]
  rw [plotCoeff_mono_smul _ _ hs, ite_eq_left le_rfl, (Tick.mix_zero_right.mpr rfl).less_eq,
    plotCoeff_origin, hp.base, z.mono_origin, ite_eq_right hz, slopeAt_zero, map_sub L]

/-- Evaluate that response on an actual curve. -/
theorem along [CompleteSpace F] (h : Reading z b L f u) (hz : z ≠ 0)
    {d : Tick → X} {v} (hd : Reading z d L f v) (he : ∀ t < z, d t = b t)
    {x : X} (hi : d z = b z + x)
    {g : ℝ → E} (h0 : g 0 = L (b 0)) (hg : HasDerivAt g (L x) 0)
    {y} (hy : HasDerivAt (fun a => f (g a)) y 0) :
    v = u + y := by
  have hf : CAt ⊤ f (g 0) := h0.symm ▸ h.reg
  rw [add_comm, ← sub_eq_iff_eq_add, h.response hz hd he, hi, add_sub_cancel_left, ← h0]
  exact ((hf.diff le_top).hasFDerivAt.comp_hasDerivAt _ hg).unique hy

end Reading
end

/-! ## Readings of chord plots -/

open Veil ER Cyl

variable {c : Source.Config}

/-- One plot accurately recording the regular data from chords
through a tick. The fields themselves needn't be polynomial,
nor solve the velocity equation. -/
structure Records (j : Job c) (z : Tick) (b : Tick → Chord c) (p : 𝔓 → Chord c) : Prop where
  acoustic : j.Acoustic
  tuned (t : ℝ) : ∀ᶠ e in 𝓝 0, (p e).Tuned t
  ready (t : ℝ) : (j.key t (b 0)).Ready
  note (x : Pt) : Expansion z (fun t => j.stamp x (b t)) (fun e => (p e).note j x)

namespace Records

variable {j : Job c} {z : Tick} {b : Tick → Chord c} {p : 𝔓 → Chord c}
    (h : Records j z b p)
include h

theorem pitch (t) :
    Expansion z (fun i => j.key t (b i)) (fun e => (p e).pitch t) := by
  have h := (h.note (X.cons t focus)).clm (.fst ℝ _ _)
  change Expansion z (fun i => j.key (X.cons t focus 0) (b i))
    (fun e => (p e).pitch (X.cons t focus 0)) at h
  simpa using h

theorem center (t) : ((p 0).pitch t).Ready :=
  (h.pitch t).base.symm ▸ h.ready t

theorem audible (t) : ∀ᶠ e in 𝓝 0, (p e).Audible t :=
  ((h.tuned t).and ((h.pitch t).reg.continuousAt.eventually (h.center t).eventually)).mono
    fun _ he => ⟨he.1, he.2⟩

theorem error (t) :
    Reading z b (j.key t) (fun a => a.error j t)
      (plotCoeff z (fun e => (p e).error j t)) :=
  Reading.of_plot (h.pitch t) ((h.center t).reg_error h.acoustic t).left
    (plotCoeff_congr z ((h.audible t).mono fun _ he => (he.error_eq h.acoustic).symm))

theorem hears (x : Pt) :
    ∀ᶠ e in 𝓝 0, ((p e).note j x).cusp (X.tail x) = (p e).cusp j x :=
  (h.audible (x 0)).mono fun _ he => he.note_cusp he.valid j

theorem cusp (x : Pt) :
    Reading z b (j.stamp x) (fun a => a.cusp (X.tail x))
      (plotCoeff z (fun e => (p e).cusp j x)) :=
  Reading.of_plot (h.note x) (Note.reg_cusp (h.center (x 0)) _) (plotCoeff_congr z (h.hears x))

theorem raises (τ t) :
    (fun e => ((p e).pitch τ).cols j t) =ᶠ[𝓝 0]
      fun e k => Tail.raise ((p e).play j) τ t (Pi.single k 1) :=
  (h.audible τ).mono fun _ he => he.pitch_cols he.valid j t

theorem column (τ t) :
    Reading z b (j.key τ) (fun a => a.cols j t)
      (plotCoeff z (fun e k => Tail.raise ((p e).play j) τ t (Pi.single k 1))) :=
  Reading.of_plot (h.pitch τ) ((h.center τ).reg_cols j t)
    (plotCoeff_congr z (h.raises τ t))

end Records

/-! ### Canonical (polynomial) readings -/

namespace Chord

/-- A regular chord with valid profile. -/
structure Clear (q : Chord c) : Prop where
  tuned (t) : q.Tuned t
  valid : Source.Valid q.profile

namespace Clear

variable {q r : Chord c}

theorem zero : Clear (0 : Chord c) :=
  ⟨fun _ => ⟨contDiffAt_const, contDiffAt_const⟩, .zero⟩

theorem add (h : q.Clear) (g : r.Clear) : (q+r).Clear :=
  ⟨fun t => ⟨(h.tuned t).metric.add (g.tuned t).metric,
    (h.tuned t).slots.add (g.tuned t).slots⟩, h.valid.add g.valid⟩

theorem smul (h : q.Clear) (a : ℝ) : (a • q).Clear :=
  ⟨fun t => ⟨(h.tuned t).metric.const_smul a,
    (h.tuned t).slots.const_smul a⟩, h.valid.smul a⟩

theorem sum {ι : Type} {s : Finset ι} {f : ι → Chord c} (h : ∀ i ∈ s, (f i).Clear) :
    (∑ i ∈ s, f i).Clear :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h
end Clear
end Chord

theorem Records.polynomial {j : Job c} {b : Tick → Chord c} {z : Tick} (h : j.Acoustic)
    (hr : ∀ t, (j.key t (b 0)).Ready)
    {s : Finset Tick} (hs : ∀ i ≤ z, i ∈ s) (ha : ∀ i ∈ s, ((b i).under j).Clear) :
    Records j z b (fun e => ∑ i ∈ s, i.mono e • (b i).under j) := by
  have hp (e : 𝔓) : (∑ i ∈ s, i.mono e • (b i).under j).Clear :=
    Chord.Clear.sum (fun i hi => (ha i hi).smul _)
  refine ⟨h, fun t => .of_forall fun e => (hp e).tuned t, hr, fun x => ?_⟩
  have he (e : 𝔓) :
      (∑ i ∈ s, i.mono e • (b i).under j).note j x = ∑ i ∈ s, i.mono e • j.stamp x (b i) := by
    rw [← h.stamp_note ((hp e).tuned _) (hp e).valid, map_sum]
    simp only [map_smul, h.stamp_under]
  simp_rw [he]
  exact Expansion.polynomial hs _

namespace Logbook

/-- Regular parts available through a tick; no OK or finiteness
condition on the series as a whole. Then the canonical definitions
of `error`, `cusp` and `column` all give readings. -/
structure Readable (b : Logbook c) (j : Job c) (z : Tick) : Prop where
  acoustic : j.Acoustic
  ready (t) : (j.key t (b.chord 0)).Ready
  clear (i : Tick) (_ : i ≤ z) : ((b.chord i).under j).Clear

namespace Readable

variable {j : Job c} {b : Logbook c} {z : Tick} (h : b.Readable j z)
include h

theorem lower {t} (ht : t ≤ z) : b.Readable j t :=
  ⟨h.acoustic, h.ready, fun _ hi => h.clear _ (hi.trans ht)⟩

theorem records : Records j z b.chord (b.under j z) :=
  .polynomial h.acoustic h.ready (fun _ hi => Finset.mem_Iic.mpr hi)
    (fun _ hi => h.clear _ (Finset.mem_Iic.mp hi))

theorem error (t) : Reading z b.chord (j.key t)
    (fun a => a.error j t) (b.error j z t) := h.records.error _

theorem cusp (x : Pt) : Reading z b.chord (j.stamp x)
    (fun a => a.cusp (X.tail x)) (b.cusp j z x) := h.records.cusp _

theorem column (n : ℤ) (t) : Reading z b.chord (j.key (j.now n t))
    (fun a => a.cols j t) (j.column b z n t) := h.records.column _ _

end Readable
end Logbook

/-! ### Reading coefficients directly

Joint smoothness at the plot center gives another way to verify
`Records`: directly by coefficients (metric just below the strip).
-/

section
variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : 𝔓 → E → F} {x : E} (hf : CAt ⊤ (Function.uncurry f) (0, x))
include hf

theorem reg_plotCoeff (z : Tick) :
    CAt ⊤ (fun y => plotCoeff z (fun e => f e y)) x := by
  have h : CAt ⊤ (Function.uncurry (fun y e => f e y)) (x, 0) :=
    CAt.thenPost (x := (x, 0)) (contDiffAt_snd.prodMk contDiffAt_fst) hf
  exact h.plotCoeff z

variable [Axes E ι]

theorem plotCoeff_pds (z : Tick) (w : List ι) :
    plotCoeff z (fun e => pds w (f e) x) =
    pds w (fun y => plotCoeff z (fun e => f e y)) x := by
  let L := (z.n.factorial : ℝ)⁻¹ • ContinuousLinearMap.id ℝ F
  change L (pds z.word _ _) = pds w (fun y => L (pds z.word _ _)) x
  refine Eq.trans ?_ (pds_clm L w ((hf.lower le_top).sliceL z.word le_rfl)).symm
  exact congrArg L (pds_mixed (hf.lower le_top) z.word w le_rfl).symm

variable [Fintype ι]

theorem tape_plot_reg (n : ℕ) : CAt ⊤ (fun e => tape n (f e) x) 0 :=
  (hf.tape_joint n le_top).left

theorem plotCoeff_tape (z : Tick) (n : ℕ) :
    plotCoeff z (fun e => tape n (f e) x) = tape n (fun y => plotCoeff z (fun e => f e y)) x :=
  funext fun w => (plotCoeff_apply z (tape_plot_reg hf _) w).trans (plotCoeff_pds hf _ _)

theorem tape_expansion (z : Tick) (n : ℕ) {s : Set E} (hx : x ∈ closure (interior s))
    {a : Tick → E → F}
    (he : ∀ i ≤ z, a i =ᶠ[𝓝[s] x] fun y => plotCoeff i (fun e => f e y)) :
    Expansion z (fun i => readTape n s x (a i)) (fun e => tape n (f e) x) :=
  ⟨tape_plot_reg hf n, fun hi => (plotCoeff_tape hf _ n).trans
    (readTape_eq hx ((reg_plotCoeff hf _).lower le_top) (he _ hi)).symm⟩
end

theorem Chord.ev_tuned {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {p : A → Chord c} {t : ℝ}
    (hg : CAt c.arity (Function.uncurry fun e => (p e).metric) (0, X.cons t focus))
    (hs : CAt (c.arity+1) (Function.uncurry fun e => (p e).slots) (0, t)) :
    ∀ᶠ e in 𝓝 0, (p e).Tuned t := by
  filter_upwards [(continuousAt_id.prodMk_nhds continuousAt_const).eventually hg.ev_nat,
    (continuousAt_id.prodMk_nhds continuousAt_const).eventually (hs.ev (by simp))]
    with e g s using ⟨g.right, s.right⟩

/-! ## Consequences for leading waves

Leading term at a given output tone:
* depends only on strictly lower chords (when emission order is positive);
* vanishes if not at the emission tick and the nonconstant chords
  are silent (similarly for variations);
* interpolates under blending the harp and chords through the output tick.
-/

theorem blend_zero_left (a) : blend 0 a = 0 := by ext; simp [blend]

variable {j : Job c}

theorem Logbook.under_congr {b d : Logbook c} {z}
    (h : ∀ t ≤ z, b.chord t = d.chord t) :
    b.under j z = d.under j z :=
  funext fun _ => Finset.sum_congr rfl fun i hi => by rw [h _ (Finset.mem_Iic.mp hi)]

namespace Job
variable {b d : Logbook c} {a : Tone} {e : Tick}

theorem lead_pos_case (he : e ≤ a.tick ∧ Tone.Admits e.n a.k)
    (u : Harp j) (i n x) :
    j.lead e u b a i n x = blend (j.column b (a.tick.less e) n (x 0))
      (u i a.k ((j.beam i).dec x)) := ite_eq_left he

theorem lead_neg_case (he : ¬ (e ≤ a.tick ∧ Tone.Admits e.n a.k))
    (u : Harp j) :
    j.lead e u b a = 0 := by
  funext i n x
  rw [lead, ite_eq_right he]
  rfl

theorem lead_congruence (he : 0 < e.n) (h : ∀ t < a.tick, d.chord t = b.chord t)
    (u : Harp j) : j.lead e u d a = j.lead e u b a := by
  by_cases ha : e ≤ a.tick ∧ Tone.Admits e.n a.k
  · have he' : e ≠ 0 := by rintro rfl; exact lt_irrefl _ he
    have hl := (Tick.mix_less ha.1).lt_right he'
    funext i n x
    rw [lead_pos_case ha, lead_pos_case ha, column,
      Logbook.under_congr (fun _ ht => h _ (ht.trans_lt hl))]
    rfl
  · rw [lead_neg_case ha, lead_neg_case ha]

private theorem lead_zero (h : ∀ t, Tick.Mix e t a.tick → ∀ n τ, j.column b t n τ = 0)
    (u : Harp j) : j.lead e u b a = 0 := by
  by_cases he : e ≤ a.tick ∧ Tone.Admits e.n a.k
  · funext i n x
    rw [lead_pos_case he, h _ (Tick.mix_less he.1), blend_zero_left]
    rfl
  · exact lead_neg_case he u

theorem lead_null (ha : a.tick ≠ e) (h : b.Readable j a.tick)
    (hq : ∀ t ≤ a.tick, t ≠ 0 → b.chord t = 0) (u : Harp j) :
    j.lead e u b a = 0 := by
  refine lead_zero (fun t hm n τ => ?_) u
  have hn : t ≠ 0 := by
    rintro rfl
    exact ha (Tick.mix_zero_right.mp hm).symm
  exact (((h.lower hm.le_right).column n τ).quiet
    (fun _ ht => hq _ (ht.trans hm.le_right))).trans (ite_eq_right hn)

theorem lead_no_var (ha : a.δ = true) (he : e.δ = false) (h : b.Readable j a.tick)
    (hq : ∀ t ≤ a.tick, t.δ = true → b.chord t = 0) (u : Harp j) :
    j.lead e u b a = 0 := by
  refine lead_zero (fun t hm n τ => ?_) u
  have hd : t.δ = true := by
    rw [← hm.less_eq]
    change (a.δ && !e.δ) = true
    simp [ha, he]
  exact ((h.lower hm.le_right).column n τ).var hd (fun _ ht => hq _ (ht.trans hm.le_right))

variable {ι : Type} [Fintype ι] {B : Blend ι}

private theorem weave_rel {V : ι → Fin 2 → Ten ℝ} {W}
    {A : ι → Fin 2 → ℂ} {C} {t e z : Tick}
    (hv : B.Rel t V W) (ha : B.Rel e A C)
    (hm : Tick.Mix e t z) (hz : z ≤ B.cap) :
    B.Rel z (fun i => blend (V i) (A i)) (blend W C) := by
  unfold blend
  refine Blend.Rel.sum fun k _ => Blend.rel_pi.mpr fun l => ?_
  exact (Blend.rel_pi.mp ha k).mul
    ((Blend.rel_pi.mp (Blend.rel_pi.mp hv k) l).map Complex.ofRealCLM.toLinearMap) hm hz

theorem lead_rel (ha : a.tick ≤ B.cap) (h : b.Readable j a.tick)
    {d : ι → Logbook c} (hd : ∀ i, (d i).Readable j a.tick)
    (hr : ∀ t ≤ a.tick, B.Rel t (fun i => (d i).chord t) (b.chord t))
    {ud : ι → Harp j} {u} (hu : B.Rel e ud u) (i n) :
    B.Rel a.tick (fun k => j.lead e (ud k) (d k) a i n)
      (j.lead e u b a i n) := by
  by_cases he : e ≤ a.tick ∧ Tone.Admits e.n a.k
  · have hm := Tick.mix_less he.1
    refine Blend.rel_pi.mpr fun x => ?_
    simp only [lead_pos_case he]
    apply weave_rel _ (Blend.rel_pi.mp (Blend.rel_pi.mp (Blend.rel_pi.mp hu _) _) _) hm ha
    exact ((h.lower hm.le_right).column _ _).blend (hm.le_right.trans ha)
      (fun i => ((hd i).lower hm.le_right).column _ _) (fun _ ht => hr _ (ht.trans hm.le_right))
  · simp only [lead_neg_case he]
    exact .const _
end Job

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
