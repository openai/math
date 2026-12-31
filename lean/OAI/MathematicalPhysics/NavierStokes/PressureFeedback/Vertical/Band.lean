module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Vertical.Fitting
public import OAI.Analysis.AsymptoticField.Integer
public import OAI.Analysis.AsymptoticField.CIWidth
public import OAI.Analysis.AsymptoticField.MovingDomain.CompositionBounds
public import OAI.Analysis.AsymptoticField.SeparatedParameters.Separated
public import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.Analysis.AsymptoticField.Derivative

/-!
# The packet correction in a band

Paper III RX.l. `Band.Reducible` is the seam in the proof towards
`SplitTheory`: a band-parameter family of complex amplitudes at high
vertical frequencies ξ and narrow vertical bandwidth. At synthesis,
the amplitudes are to be modulated back and integrated;
reducibility promises precisely the equations **after** modulation,
projected to reals, for each carrier ξ separately.

After that interface we prove toolkit lemmas for
* working on the ledger of space-angle rates;
* modulation and batch integration;
* differentiating batches via stencils.
-/

open OAI.Analysis AsymptoticField.SeparatedParameters
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Vertical

open PressureFeedback AsymptoticField MovingDomain Set NonlinearStack PolarPhase
open Real (exp)
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

namespace Band
variable [param : Params]

/-- ξ range. Packet bandwidth determined by log lower bound h. -/
structure High (h : ℝ) (I : Set 𝓡) : Prop where
  large : param.B 454.998 ≤ h
  range : ∀ ξ ∈ I, ‖ξ‖ ∈ Icc (exp h) (exp (h + 0.001 * param.B 360))

/-- Log packet bandwidth. -/
def width (h : ℝ) := h - param.B 363

abbrev Packet := 𝓡 → Pt KP → Fin 3 → 𝓒

/-- Components after modulation by ξ (radians frequency). -/
def play (a : Packet) (ξ : 𝓡) (p : Pt KP) : AsymptoticVector3 :=
  fun i => cre (AsymptoticField.wave (ξ * p.2.1 2) * a ξ p i)

variable (w : Wind KP) (h : ℝ) (I : Set 𝓡)

structure Pays (P : ℝ) (a : Packet) : Prop where
  ni : NearlyInternalOn (Function.uncurry a) (I ×ˢ w.sky)
  file : ∀ ξ ∈ I, LineExtensionBound (w.ledger (width h)) (a ξ) P
  cycle : ∀ ξ ∈ I, ∀ p ∈ w.sky, ∀ i,
    a ξ (p + (0, 0, Pi.single i 1)) = a ξ p
  allow : ∀ ξ ∈ I, ∀ p ∈ w.sky, ∀ u, p.2 ∈ w.gate u →
    a ξ (p + (0, 0, u)) = a ξ p
  core : ∀ ξ ∈ I, ∀ p ∈ w.sky, p.2.1 ∉ w.core → a ξ p = 0
  quiet : ∀ ξ ∈ I, ∀ p ∈ w.sky, p.1 ∈ w.pause → a ξ p = 0

structure Solution (P : ℝ) (f a b : Packet) : Prop where
  velocity : Pays w h I P a
  closed : Pays w h I P b
  zero : ∀ ξ ∈ I, EqOn (f ξ) 0 w.sky → EqOn (a ξ) 0 w.sky ∧ EqOn (b ξ) 0 w.sky
  div : ∀ ξ ∈ I, ∀ θ, ∀ t ∈ w.c.dom, ∀ x ∈ w.W,
    cdiv univ (w.sect θ (play a ξ) t) x = 0
  curl : ∀ ξ ∈ I, ∀ θ, ∀ t ∈ w.c.dom, ∀ x ∈ w.W,
    ccurl univ (w.sect θ (play b ξ) t) x = 0
  law : ∀ ξ ∈ I, ∀ p ∈ w.sky,
    w.G p *ᵥ play a ξ p + play b ξ p +
      w.B p *ᵥ w.lift (play a ξ) p = w.lift (play f ξ) p

def Reducible : Prop :=
  ∀ {h I}, High h I →
    ∀ {P : ℝ}, 0 ≤ P → ∀ {f}, Pays w h I P f →
      ∃ a b, Solution w h I (exp (param.B 362.9) * P) f a b

end Band

/-! ## Ledger geometry -/

namespace Bus

abbrev Space := AsymptoticVector3 × Ang KP
abbrev Point := Pt KP

/-- Vertical axis scalar. -/
def vert (p : Point) := p.2.1 2
def mark (s : 𝓡) : Point := (0, Pi.single 2 s, 0)

lemma vert_add (p q) : vert (p + q) = vert p + vert q := rfl
lemma vert_smul (s : 𝓡) (p) : vert (s • p) = s * vert p := rfl

lemma mark_linear : IsLinearMap 𝓡 mark where
  map_add x y := by simp [mark, Pi.single_add]
  map_smul s x := by simp [mark, ← Pi.single_smul]

lemma mark_eq (s) : mark s = s •
    ((0, asymptoticUnitVec 2, 0) : Point) := by simp [mark, asymptoticUnitVec, ← Pi.single_smul]

lemma mark_regular : Regular mark := RegularOn.id.linear (mark_linear.mk' _)
lemma vert_regular : Regular vert := RegularOn.id.snd.fst.apply _

end Bus

namespace Wind

open Bus

variable [param : Params] {w : Wind KP} {b : Banner KP 5}

variable {z z' A : ℝ} {t : 𝓡} {v : Space}

def pitch (z : ℝ) (i : Fin 3) := exp (if i = 2 then z else hLog)

lemma cap_le_iff (h : 0 ≤ A) :
    ‖(w.ledger z).cap t v‖ ≤ A ↔
      (∀ i, pitch z i * ‖v.1 i‖ ≤ A) ∧ exp aLog * ‖v.2‖ ≤ A := by
  rw [Prod.norm_def, max_le_iff, pi_norm_le_iff_of_nonneg h]
  simp [ledger, norm_smul, norm_cpowN, pitch]

lemma pitch_le_cap (i : Fin 3) : pitch z i * ‖v.1 i‖ ≤ ‖(w.ledger z).cap t v‖ :=
  ((cap_le_iff (norm_nonneg _)).mp le_rfl).1 i

lemma cap_mark_le (s) : ‖(w.ledger z).cap t (mark s).2‖ ≤ exp z * ‖s‖ := by
  rw [cap_le_iff (by positivity)]
  constructor
  · intro i
    by_cases h : i = 2
    · subst i; simp [pitch, mark]
    · simp [mark, h]
      positivity
  · simp [mark]; positivity

lemma cap_mono (h : z ≤ z') : ‖(w.ledger z).cap t v‖ ≤ ‖(w.ledger z').cap t v‖ := by
  rw [cap_le_iff (norm_nonneg _)]
  refine ⟨fun i => le_trans ?_ (pitch_le_cap i), ((cap_le_iff (norm_nonneg _)).mp le_rfl).2⟩
  unfold pitch
  split
  · gcongr
  · exact le_rfl

lemma ledger_sub (h : z ≤ z') : (w.ledger z').sheet.Sub (w.ledger z).sheet where
  -- Spell out the components unchanged in z (avoid expensive kernel comparison).
  dom := show w.sky ⊆ w.sky from subset_rfl
  dir {x} _ {d} hv := Or.imp_right (a := d.2 = 0 ∧ d.1 ∈ w.c.width x.1)
    (fun g => ⟨g.1, lt_of_le_of_lt (cap_mono h) g.2⟩) hv

lemma cap_linear : IsLinearMap 𝓡 ((w.ledger z).cap t) where
  map_add := by intros; simp [ledger, smul_add, mul_add]; rfl
  map_smul := by
    intro s v
    apply Prod.ext
    · funext i; exact mul_left_comm ..
    · exact smul_comm _ _ _

lemma vert_lt {p d} (h : d ∈ (w.ledger z).sheet.dir p) : exp z * ‖vert d‖ < 1 := by
  rcases h with ⟨e, _⟩ | ⟨_, g⟩
  · simp [vert, e]
  · simpa [pitch, vert] using lt_of_le_of_lt (pitch_le_cap 2) g

lemma cap_rest :
    ‖(w.ledger z').cap t (v - (mark (v.1 2)).2)‖ ≤ ‖(w.ledger z).cap t v‖ := by
  rw [cap_le_iff (norm_nonneg _)]
  constructor
  · intro i
    by_cases h : i = 2
    · subst i; simp [mark]
    · simpa [mark, pitch, h] using (pitch_le_cap (w := w) (v := v) (t := t) (z := z) i)
  · simpa [mark] using ((cap_le_iff (norm_nonneg _)).mp le_rfl).2

lemma recut {p q d} (h : d ∈ (w.ledger z).sheet.dir p) (he : q.1 = p.1) (z') :
    (d - mark (vert d)) ∈ (w.ledger z').sheet.dir q := by
  rcases h with ⟨e, g⟩ | ⟨e, g⟩
  · exact .inl ⟨by simp [vert, e, mark], by simpa [mark, ledger, he] using g⟩
  exact .inr ⟨by simp [mark, e], cap_rest.trans_lt g⟩

namespace Rigged

variable [Separated param]

omit [Scale] in
private lemma a_h : aLog < hLog := by unfold aLog hLog; separate

lemma cap_upper (h : hLog ≤ z) :
    ‖(w.ledger z).cap t v‖ ≤ exp z * ‖v‖ := by
  rw [cap_le_iff (by positivity)]
  constructor
  · intro i
    apply mul_le_mul_of_nonneg
    · apply Real.exp_le_exp.mpr; split <;> trivial
    · exact le_trans (norm_le_pi_norm _ i) (le_max_left ..)
    · exact (Real.exp_pos _).le
    · positivity
  · gcongr
    · exact a_h.le.trans h
    · exact le_max_right ..

omit [Separated param] in
lemma lower_h (h : hLog ≤ z) : ‖v.1‖ ≤ (exp hLog)⁻¹ * ‖(w.ledger z).cap t v‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [le_inv_mul_iff₀ (by positivity)]
  refine le_trans ?_ (pitch_le_cap i)
  unfold pitch
  gcongr
  split <;> trivial

lemma lower (h : hLog ≤ z) : ‖v‖ ≤ (exp aLog)⁻¹ * ‖(w.ledger z).cap t v‖ := by
  rw [Prod.norm_def, max_le_iff]
  constructor
  · refine le_trans (lower_h (w := w) (v := v) (t := t) h) ?_
    gcongr; exact a_h.le
  · rw [le_inv_mul_iff₀ (by positivity)]
    exact ((cap_le_iff (norm_nonneg _)).mp le_rfl).2

omit [Scale] in
private lemma radius : (exp hLog)⁻¹ < (pr 300)⁻¹ := by
  unfold pr
  gcongr; unfold hLog; separate

variable (hw : w.Rigged b)
include hw

lemma move {x y} (hx : x ∈ w.W) (hy : ‖y - x‖ ≤ (exp hLog)⁻¹) : y ∈ w.W := by
  rw [hw.space] at hx ⊢
  apply hw.surface.annulus.thick x hx
  rw [Metric.mem_ball, dist_eq_norm]
  exact hy.trans_lt radius

lemma ok (h : hLog ≤ z) : (w.ledger z).OK where
  clock := hw.clock
  time := fun hp => hp.1
  mem := by
    intro p q hp hq
    refine ⟨hw.clock.mem hp.1 hq.1, hw.move hp.2.1 ?_, trivial⟩
    refine le_trans (lower_h (w := w) (v := q.2 - p.2) (t := p.1) h) ?_
    exact mul_le_of_le_one_right (by positivity) hq.2.le
  cap_eq := fun _ _ => rfl
  linear := fun _ => cap_linear
  upper := ⟨_, fun _ _ _ => cap_upper h⟩
  lower := ⟨_, fun _ _ _ => lower h⟩

lemma sky_open : IsOpen w.sky := (hw.ok le_rfl).sheet.open_dom

lemma up {p} {s} (hp : p ∈ w.sky) (hs : ‖s‖ ≤ (exp hLog)⁻¹) : p + mark s ∈ w.sky :=
  ⟨by simpa [mark] using hp.1, hw.move hp.2.1 (by simpa [mark, Pi.norm_single]), trivial⟩

end Rigged

/-! ## Modulation and batches -/

omit [Params] in
lemma short_fare {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y]
    [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀] [FiniteDimensional 𝓡 Y]
    {g : 𝓡 → Y} (hg : Regular g) (hj : ∀ x, JetBound {v | ‖v‖ ≤ 1} g x A)
    (a : 𝓡) {c : 𝓡} (hc : ‖c‖ < 1) : Fare (fun s => g (a + s * c)) A := by
  obtain ⟨d, h, hd⟩ := exists_dilator hc
  exact fare_of_cjet hg isOpen_univ (fun _ _ => trivial) (fun _ _ => hj _) h
    (show ‖d • c‖ ≤ 1 by rw [norm_smul]; exact hd.le)

lemma wave_lineExtensionBound {ξ : 𝓡} (h : ‖ξ‖ ≤ exp z) :
    LineExtensionBound (w.ledger z) (fun p => AsymptoticField.wave (ξ * vert p)) 1 := by
  refine LineExtensionBound.mk' zero_le_one (.wave (.mul (.const _) vert_regular.ni.onSet)) ?_
  intro p d hr
  have t : exp z * ‖vert d‖ < 1 := hr.dir.elim vert_lt (fun e => by simp [e, vert])
  simp_rw [vert_add, vert_smul, mul_add, mul_left_comm ξ _ (vert d)]
  exact short_fare regular_wave cjet_wave _ (by trop [t, h])

lemma Pays.add {f g} (hf : w.Pays z A f) (hg : w.Pays z A g) : w.Pays z A (f + g) where
  filed := hf.filed.add_same hg.filed
  cycle i p hp := congrArg₂ (· + ·) (hf.cycle i p hp) (hg.cycle i p hp)
  allow p hp u hu := congrArg₂ (· + ·) (hf.allow p hp u hu) (hg.allow p hp u hu)
  core p hp no := by simp [hf.core p hp no, hg.core p hp no]
  quiet p hp ht := by simp [hf.quiet p hp ht, hg.quiet p hp ht]

lemma Pays.mono {f B} (hf : w.Pays z A f) (h : A ≤ B) : w.Pays z B f :=
  { hf with filed := hf.filed.mono h }

/-- Integrable batch of real signals, input or played output. -/
structure Batch (w : Wind KP) (z : ℝ) (a b : 𝓡) (A : ℝ)
    (f : 𝓡 → Point → AsymptoticVector3) : Prop where
  pays : ∀ ξ ∈ uIcc a b, w.Pays z A (f ξ)
  ni : NearlyInternalOn (Function.uncurry f) (uIcc a b ×ˢ w.sky)

def batch (a b : 𝓡) (f : 𝓡 → Point → AsymptoticVector3) : Point → AsymptoticVector3 :=
  fun p => intervalIntegral a b fun ξ => f ξ p

lemma Batch.integrate {a b f} (h : w.Batch z a b A f) :
    w.Pays z (‖b - a‖ * A) (batch a b f) where
  filed := LineExtensionBound.ci h.ni.swapPair (fun ξ hx => (h.pays ξ hx).filed)
  cycle i p hp := intervalIntegral_congr (fun ξ hx => (h.pays ξ hx).cycle i p hp)
  allow p hp u hu := intervalIntegral_congr (fun ξ hx => (h.pays ξ hx).allow p hp u hu)
  core p hp no := intervalIntegral_eq_zero_of_uIcc fun ξ hx => (h.pays ξ hx).core p hp no
  quiet p hp ht := intervalIntegral_eq_zero_of_uIcc fun ξ hx => (h.pays ξ hx).quiet p hp ht

end Wind

namespace Band
open Bus Wind
variable [param : Params] {w : Wind KP} {a b : 𝓡} {h z A : ℝ} {v : Packet}

omit [Params] in
lemma play_zero {ξ p} (e : v ξ p = 0) : play v ξ p = 0 := by
  funext i; simp [play, e]

/-- Modulation back for a live carrier. -/
lemma play_lineExtensionBound {ξ}
    (hv : LineExtensionBound (w.ledger (width h)) (v ξ) A)
    (hz : width h ≤ z) (hξ : ‖ξ‖ ≤ exp z) :
    LineExtensionBound (w.ledger z) (play v ξ) A := by
  refine LineExtensionBound.pi hv.nonneg (fun i => ?_)
  have W := wave_lineExtensionBound (w := w) hξ
  refine (W.mul ((hv.apply i).restrict (ledger_sub hz))).clm_of cre ?_
  exact fun x hx => (norm_cre_le x).trans (by simpa using hx)

lemma Pays.batch (hv : Pays w h (uIcc a b) A v)
    (alive : ∀ ξ ∈ uIcc a b,
      (width h ≤ z ∧ ‖ξ‖ ≤ exp z) ∨ EqOn (v ξ) 0 w.sky) :
    w.Batch z a b A (play v) where
  pays ξ hξ := by
    have hl := hv.file ξ hξ
    refine ⟨?_, ?_, ?_, fun p hp no => play_zero (hv.core ξ hξ p hp no),
      fun p hp ht => play_zero (hv.quiet ξ hξ p hp ht)⟩
    · rcases alive ξ hξ with g | g
      · exact play_lineExtensionBound hl g.1 g.2
      · exact LineExtensionBound.of_zero hl.nonneg (fun _ hp => play_zero (g hp))
    · intro i p hp
      funext j
      simp [play, hv.cycle ξ hξ p hp]
    · intro p hp u hu
      funext j
      simp [play, hv.allow ξ hξ p hp u hu]
  ni := by
    have nw : NearlyInternalOn (fun q => AsymptoticField.wave (q.1 * vert q.2)) (uIcc a b ×ˢ w.sky) :=
      .wave ((NearlyInternalOn.id.fst).mul (vert_regular.ni.after (.snd .id)))
    exact .pi (fun i => (nw.mul (hv.ni.apply i)).cre)

end Band

/-! ## Differentiating batches -/

namespace Bus

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  [ModelVectorSpace Y Y₀]
  {a b : 𝓡}

lemma under {c d} {f : 𝓡 → 𝓡 → Y} {g : 𝓡 → Y}
    (hf : NearlyInternalOn (Function.uncurry f) (uIcc a b ×ˢ uIcc c d))
    (hg : ∀ x ∈ uIcc c d, HasCI a b (fun ξ => f ξ x) (g x)) :
    HasCI a b (fun ξ => intervalIntegral c d (f ξ)) (intervalIntegral c d g) :=
  ⟨hf.intervalIntegral_const, (intervalIntegral_swap hf).trans
    (intervalIntegral_congr (fun x hx => (hg x hx).eq))⟩

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X]
  [NormedSpace 𝓡 X] [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X] [FiniteDimensional 𝓡 Y]
  {S : MovingDomain.Sheet X} {x : X}

/-- Joint NI with parameters passes through differentiation on a sheet. -/
theorem ni_dirDerivWithin {D : Set 𝓡} {f : 𝓡 → X → Y} (h : S.OK)
    (hn : NearlyInternalOn (Function.uncurry f) (D ×ˢ S.dom))
    (hf : ∀ z ∈ D, HasLineExtensionBound S (f z)) (v : X) :
    NearlyInternalOn (fun p => dirDerivWithin univ v (f p.1) p.2) (D ×ˢ S.dom) := by
  have hv : v ∈ Submodule.span 𝓡 {u | ∀ x ∈ S.dom, u ∈ S.dir x} := by rw [h.span]; trivial
  induction hv using Submodule.span_induction with
  | zero => simp only [dirDerivWithin, map_zero]; exact .const _
  | add _ _ _ _ i j => simp only [dirDerivWithin, map_add]; exact i.add j
  | smul _ _ _ i => simp only [dirDerivWithin, map_smul]; exact .smul (.const _) i
  | mem v hv =>
    have ray {x} (hx : x ∈ S.dom) := h.ray hx (hv _ hx)
    let k (p : 𝓡 × X) (t : 𝓡) := stencil.weight t • f p.1 (p.2 + stencil.arg t • v)
    have nk : NearlyInternalOn (Function.uncurry k) ((D ×ˢ S.dom) ×ˢ uIcc 0 1) :=
      (stencil.weight_regular.ni.after NearlyInternalOn.id.snd).smul
        (hn.comp (NearlyInternalOn.id.fst.fst.prod (NearlyInternalOn.id.fst.snd.add
          ((stencil.arg_regular.ni.after NearlyInternalOn.id.snd).smul (.const v))))
          (fun _ hp => ⟨hp.1.1, (ray hp.1.2).stays _ (stencil.arg_mem _)⟩))
    refine nk.intervalIntegral_const.congr fun p hp => ?_
    have L := (hf _ hp.1).loan
    exact (dirDerivWithin_of_hasDerivAt (hasDerivAt_dirDerivWithin_line (L.diff h hp.2) v)).symm.trans
      (stencil.derivative (L.fare (ray hp.2)))

lemma under_dirDerivWithin {f : 𝓡 → X → Y}
    (h : S.OK) (hn : NearlyInternalOn (Function.uncurry f) (uIcc a b ×ˢ S.dom))
    (hf : ∀ ξ ∈ uIcc a b, HasLineExtensionBound S (f ξ)) (hx : x ∈ S.dom) (v : X) :
    HasCI a b (fun ξ => dirDerivWithin univ v (f ξ) x)
      (dirDerivWithin univ v (fun y => intervalIntegral a b (f · y)) x) := by
  have n w := (ni_dirDerivWithin h hn hf w).swapPair
  refine ⟨(n v).holdLeft hx, ?_⟩
  simp only [dirDerivWithin_univ] at n ⊢
  obtain ⟨_, d, e⟩ := (isNIFunctional_intervalIntegral a b).hasFDerivWithinAt (.of_isOpen h.open_dom)
    (f := fun y ξ => f ξ y) hn.swapPair
    (fun y hy ξ hξ => ((hf ξ hξ).loan.diff h hy).hasFDerivAt.hasFDerivWithinAt) n hx
  rw [(d.hasFDerivAt (h.open_dom.mem_nhds hx)).fderiv, e]

end Bus
end PressureFeedback.Vertical

end

end OAI.MathematicalPhysics.NavierStokes
