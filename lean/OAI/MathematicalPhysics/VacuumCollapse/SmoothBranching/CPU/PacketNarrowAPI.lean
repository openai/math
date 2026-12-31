module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.PacketDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CbFocus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Local
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CbJet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Narrow tests

Rules for narrow wavefront detection in the chamber. See Ch7.1 and Ck.
In particular:

* detection is stable under movement of a beam within packet
  resolution (`BeamClose`);
* at the *same basepoint* we can add frequencies literally (product
  rule), even after moving tests from nearby beams;
* narrow tests and ordinary local Fourier tests control each other
  on just continuous signals, with an explicit frequency uncertainty;
* we can identify the frequency of a phased signal.

The underlying test `NarrowK` is an ordinary test `FoundK` in a
packet chart. To keep the use of these rules simple we wrap many of
the `FoundK` lemmas; names are similar. We use `Narrow` and `NarrowR`
for the positive-sign (complex linear) convention and the real
(symmetrized) convention respectively. Due to the definition in
terms of a pulled field, in some wrapper lemmas when inferring the
field from a pointwise operation one may have to specify the arguments
(e.g. `(f := @f)`).

The contracts: after elementary lemmas, `BoxChartAPI` gives estimates
on the chart and suffices for many rules. `NarrowAPI` gives movement,
Fourier conversion, carrier tests and differentiation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Ultra.Grow Ultra.LocalTactic Ultra.ShowStd

open Param Ultra
open scoped ContDiff
open scoped FastInstances

variable [Clock] [Drum]

section Elementary
variable [Scale] {b : Hy Beam} {a c : Hy ℝ}
variable {𝕜 : Type} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ]
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]

variable [NormedSpace 𝕜 E] {f g : Hy (V 4 → E)}

namespace NarrowK

theorem congr_ev (h : NarrowK 𝕜 f b a) (e : Ev (f = g)) : NarrowK 𝕜 g b a :=
  FoundK.congr_ev h (e.mono (congrArg _))

theorem mono (h : NarrowK 𝕜 f b a) (ok : Scale.Ok) (le : Ev (a ≤ c)) :
    NarrowK 𝕜 f b c :=
  FoundK.mono h ok le

theorem neg (h : NarrowK 𝕜 f b a) : NarrowK 𝕜 (fun y => -f y) b a :=
  FoundK.neg h

theorem of_neg (h : NarrowK 𝕜 (fun y => -f y) b a) : NarrowK 𝕜 f b a :=
  FoundK.of_neg h

theorem of_add (h : NarrowK 𝕜 (fun y => f y + g y) b a) :
    NarrowK 𝕜 f b a ∨ NarrowK 𝕜 g b a :=
  FoundK.of_add h

theorem of_sub (h : NarrowK 𝕜 (fun y => f y - g y) b a) :
    NarrowK 𝕜 f b a ∨ NarrowK 𝕜 g b a :=
  FoundK.of_sub h

theorem of_sum {I : Type} {s : Hy (Finset I)} {f : Hy (I → V 4 → E)}
    (h : NarrowK 𝕜 (fun y => ∑ i ∈ s, f i y) b a)
    (ok : Scale.Ok) (hs : s.card ≲[sub] hh ^ (-c)) :
    ∃ i : Hy I, Ev (i ∈ s) ∧ NarrowK 𝕜 (f i) b (a + c) :=
  FoundK.of_sum (s := @s) (f := fun i => pulled b.x (f i)) h ok hs

theorem of_sum_small {I : Type} {s : Hy (Finset I)} {f : Hy (I → V 4 → E)}
    (h : NarrowK 𝕜 (fun y => ∑ i ∈ s, f i y) b a)
    (ok : Scale.Ok) (hs : s.card ≲[sub] 1) :
    ∃ i : Hy I, Ev (i ∈ s) ∧ NarrowK 𝕜 (f i) b a :=
  FoundK.of_sum_small (s := @s) (f := fun i => pulled b.x (f i)) h ok hs

theorem of_fintype_sum {I : Type} [Fintype I] {f : Hy (I → V 4 → E)}
    (h : NarrowK 𝕜 (fun y => ∑ i, f i y) b a)
    (ok : Scale.Ok) :
    ∃ i : I, NarrowK 𝕜 (f i) b a :=
  FoundK.of_fintype_sum h ok

theorem of_smul_cost {z : Hy 𝕜} (h : NarrowK 𝕜 (fun y => z • f y) b a)
    (ok : Scale.Ok) (hz : ‖z‖ ≲[sub] hh ^ c) :
    NarrowK 𝕜 f b (a - c) :=
  FoundK.of_smul_cost h ok hz

theorem of_smul {z : Hy 𝕜} (h : NarrowK 𝕜 (fun y => z • f y) b a)
    (hz : ‖z‖ ≲[sub] 1) :
    NarrowK 𝕜 f b a :=
  FoundK.of_smul h hz

variable [NormedSpace 𝕜 F]

theorem of_clm_cost {l : Hy (E →L[𝕜] F)} (h : NarrowK 𝕜 (fun y => l (f y)) b a)
    (ok : Scale.Ok) (hl : ‖l‖ ≲[sub] hh ^ c) :
    NarrowK 𝕜 f b (a - c) :=
  FoundK.of_clm_cost h ok hl

theorem of_clm {l : Hy (E →L[𝕜] F)} (h : NarrowK 𝕜 (fun y => l (f y)) b a)
    (hl : ‖l‖ ≲[sub] 1) :
    NarrowK 𝕜 f b a :=
  FoundK.of_clm h hl

theorem of_clm_const (l : E →L[𝕜] F) (h : NarrowK 𝕜 (fun y => l (f y)) b a) :
    NarrowK 𝕜 f b a :=
  FoundK.of_clm_const l h

end NarrowK

theorem not_narrowK_zero (ok : Scale.Ok) :
    ¬NarrowK 𝕜 (fun _ => (0 : E)) b a :=
  not_foundK_zero ok

theorem narrowK_iff :
    NarrowK 𝕜 f b a ↔
      ∃ m : Hy (E →L[𝕜] ℂ), ‖m‖ ≲[sub] 1 ∧ Narrow (fun y => m (f y)) b a :=
  foundK_iff

theorem narrowK_equiv_iff [NormedSpace 𝕜 F] (l : E ≃L[𝕜] F) :
    NarrowK 𝕜 (fun y => l (f y)) b a ↔ NarrowK 𝕜 f b a :=
  foundK_equiv_iff l

theorem narrowK_prod_iff [NormedSpace 𝕜 F] {f : Hy (V 4 → E × F)} :
    NarrowK 𝕜 f b a ↔
      NarrowK 𝕜 (fun y => (f y).1) b a ∨ NarrowK 𝕜 (fun y => (f y).2) b a :=
  foundK_prod_iff

theorem narrowK_pi_iff {I : Type} [Fintype I] {G : I → Type}
    [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace 𝕜 (G i)]
    (ok : Scale.Ok) {f : Hy (V 4 → (i : I) → G i)} :
    NarrowK 𝕜 f b a ↔ ∃ i : I, NarrowK 𝕜 (fun y => f y i) b a :=
  foundK_pi_iff ok

theorem narrowK_scalar_iff {f : Hy (V 4 → 𝕜)} :
    NarrowK 𝕜 f b a ↔ Narrow (fun y => algebraMap 𝕜 ℂ (f y)) b a :=
  foundK_scalar_iff

theorem narrowR_real_iff {f : Hy (V 4 → ℝ)} :
    NarrowR f b a ↔ Narrow (fun y => (f y : ℂ)) b a :=
  foundR_real_iff

theorem NarrowK.neg_freq [NormedSpace ℝ E] (h : NarrowR f b a) :
    NarrowR f b.neg a :=
  FoundK.neg_freq h

theorem NarrowK.narrowR [NormedSpace ℝ E] [NormedSpace ℂ E] (h : Narrow f b a) :
    NarrowR f b a :=
  FoundK.foundR h

theorem narrowR_iff [NormedSpace ℝ E] [NormedSpace ℂ E] :
    NarrowR f b a ↔ Narrow f b a ∨ Narrow f b.neg a :=
  foundR_iff

theorem narrow_conj_iff {f : Hy (V 4 → ℂ)} :
    Narrow (star f) b a ↔ Narrow f b.neg a :=
  found_conj_iff

theorem narrow_star_iff {I : Type} [Fintype I] {f : Hy (V 4 → I → ℂ)}
    (ok : Scale.Ok) :
    Narrow (star f) b a ↔ Narrow f b.neg a := by
  unfold Narrow
  rw [narrowK_pi_iff ok, narrowK_pi_iff ok]
  exact exists_congr fun _ => narrow_conj_iff

theorem narrow_toCFld_iff {f : Hy Fld} (ok : Scale.Ok) :
    Narrow (toCFld f) b a ↔ NarrowR f b a := by
  unfold Narrow NarrowR
  rw [narrowK_pi_iff ok, narrowK_pi_iff ok]
  exact exists_congr fun _ => narrowR_real_iff.symm

end Elementary

/-! ## Box chart estimates -/

class BoxChartAPI : Prop where
  isChart : Bend.IsChart Bend.chart

  zero : Ev (∀ x, fromBox x 0 = x)

  smooth : Ev (∀ x, ContDiff ℝ ∞ (fromBox x))

  lim_bend [Scale] {x : Hy (V 4)} :
    InCh x → Lim ‖bend x‖

  mic [Scale] {p : Hy ℝ} {x z : Hy (V 4)} :
    InCh x → Mic p 0 z → Mic p x (fromBox x z)

  typed [Scale] {x z : Hy (V 4)} :
    InCh x → Mic 0 0 z → Typed 0 0 (fun w => fromBox x w - x) z

  pulled_typed_iff [Scale] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {f : Hy (V 4 → E)} {p a : Hy ℝ} {x z : Hy (V 4)} :
    InCh x → Mic 0 0 z → Std YY p → Ev (0 ≤ p) → Std YY a →
    (Typed p a (pulled x f) z ↔ Typed p a f (fromBox x z))

  -- pointwise version to avoid congruence with the chart center
  pulled_typed_zero [Scale] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {f : Hy (V 4 → E)} {p a : Hy ℝ} {x : Hy (V 4)} :
    InCh x → Std YY p → Ev (0 ≤ p) → Std YY a →
    (Typed p a (pulled x f) 0 ↔ Typed p a f x)

export BoxChartAPI (lim_bend pulled_typed_iff pulled_typed_zero)

namespace fromBox
export BoxChartAPI (zero smooth mic typed)
end fromBox

section Chart
variable [BoxChartAPI] [Scale]
variable {x : Hy (V 4)} {b : Hy Beam} {p q a c : Hy ℝ}
variable {𝕜 : Type} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ]
variable {E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
variable {f g : Hy (V 4 → E)}

theorem MicCont.pull (h : MicCont p f x) (hx : InCh x) :
    MicCont p (pulled x f) 0 := by
  intro y hy
  filter_upwards [h _ (fromBox.mic hx hy), fromBox.smooth] with i h s
  exact h.comp (s x).continuous.continuousAt

theorem MicMod.pull (h : MicMod p f x) (hx : InCh x) :
    MicMod p (pulled x f) 0 :=
  ⟨h.1.pull hx, fun _ hy => h.2 _ (fromBox.mic hx hy)⟩

theorem MicTyped.pull [NormedSpace ℝ E] (h : MicTyped p q f x)
    (hx : InCh x) (sq : Std YY q) (hq : Ev (0 ≤ q)) :
    MicTyped p q (pulled x f) 0 := by
  obtain ⟨c, sc, h⟩ := h
  refine ⟨c, sc, fun y hy => ?_⟩
  have hy' : Mic 0 0 y := by
    refine ⟨hy.1, ?_⟩
    simpa using hy.1.bound.mono level_le_sub
  exact (pulled_typed_iff hx hy' sq hq sc).mpr (h _ (fromBox.mic hx hy))

variable [NormedSpace 𝕜 E]

namespace NarrowK

theorem congr (h : NarrowK 𝕜 f b a) (hx : InCh b.x)
    (e : ∀ y : Hy (V 4), Mic (1/3) b.x y → Ev (f y = g y)) :
    NarrowK 𝕜 g b a :=
  FoundK.congr h (fun _ hy => e _ (fromBox.mic hx hy))

theorem value (h : NarrowK 𝕜 f b a) (hx : InCh b.x)
    (hf : MicCont (1/3) f b.x) :
    ∃ y : Hy (V 4), Mic (1/3) b.x y ∧ hh ^ (a - 4 * (1/3)) ≲[sub] ‖f y‖ := by
  obtain ⟨z, hz, v⟩ := FoundK.value h hx.1.ok (hf.pull hx)
  exact ⟨_, fromBox.mic hx hz, v⟩

theorem price (h : NarrowK 𝕜 f b a) (hx : InCh b.x)
    (sa : Std YY a) (sc : Std YY c) (hf : MicCont (1/3) f b.x)
    (v : ∀ y : Hy (V 4), Mic (1/3) b.x y → ‖f y‖ ≲[sub] hh ^ c) :
    Ev (c + 4 * (1/3) ≤ a) :=
  FoundK.price h hx.1.ok (.const _) sa sc (hf.pull hx) (fun _ hy => v _ (fromBox.mic hx hy))

theorem approx (h : NarrowK 𝕜 f b a) (hx : InCh b.x)
    (hc : MicCont (1/3) (fun y => f y - g y) b.x)
    (v : ∀ y : Hy (V 4), Mic (1/3) b.x y → ‖f y - g y‖ ≺[sub] hh ^ (a - 4 * (1/3))) :
    NarrowK 𝕜 g b a :=
  FoundK.approx h hx.1.ok (hc.pull hx) (fun _ hy => v _ (fromBox.mic hx hy))

theorem of_tiny (h : NarrowK 𝕜 f b a) (hx : InCh b.x)
    (sa : Std YY a) (hf : MicCont (1/3) f b.x) (hg : MicCont (1/3) g b.x)
    (v : ∀ y : Hy (V 4), Mic (1/3) b.x y → ‖f y - g y‖ ≺[powb] 1) :
    NarrowK 𝕜 g b a :=
  FoundK.of_tiny h hx.1.ok (.const _) sa (hf.pull hx) (hg.pull hx)
    (fun _ hy => v _ (fromBox.mic hx hy))

variable [FocusTheory]

omit [BoxChartAPI] in
theorem shift {l : Hy (V 4)}
    (h : NarrowK 𝕜 f b a) (ok : Scale.Ok)
    (e : ‖l - b.k‖ ≲[sub] hh ^ (-(1/3 : ℝ))) :
    NarrowK 𝕜 f ⟨b.x, l⟩ a :=
  FoundK.shift h ok (.const _) (.of_forall (by intro; positivity)) e

variable [NormedSpace ℝ E]

theorem freq (h : NarrowK 𝕜 f b a) (hx : InCh b.x)
    (sa : Std YY a) (sq : Std YY q) (hq : Ev (0 ≤ q)) (hf : MicTyped (1/3) q f b.x) :
    ‖b.k‖ ≲[sub] hh ^ (-(max (1/3) q)) :=
  FoundK.freq h hx.1.ok (.const _) (.of_forall (by intro; positivity)) sa sq (hf.pull hx sq hq)

theorem of_bilinear [NormedSpace 𝕜 F] [NormedSpace 𝕜 G] [FiniteDimensional 𝕜 E]
    {B : Hy (E →L[𝕜] F →L[𝕜] G)} {g : Hy (V 4 → F)}
    (h : NarrowK 𝕜 (fun y => B (f y) (g y)) b a) (hx : InCh b.x)
    (sa : Std YY a) (sq : Std YY q) (hq : Ev (0 ≤ q))
    (hf : MicTyped (1/3) q f b.x) (hg : MicMod (1/3) g b.x)
    (hB : ‖B‖ ≲[sub] 1) :
    ∃ (l : Hy (V 4)) (c : Hy ℝ), Std YY c ∧ NarrowK 𝕜 f ⟨b.x, l⟩ c ∧
      NarrowK 𝕜 g ⟨b.x, b.k - l⟩ (a + 4 * max (1/3) q - c) :=
  FoundK.of_bilinear (B := @B) (f := pulled b.x f) (g := pulled b.x g) h hx.1.ok (.const _)
    (.of_forall (by intro; positivity)) sa sq
    (hf.pull hx sq hq) (hg.pull hx) hB

theorem of_bilinear_slow [NormedSpace 𝕜 F] [NormedSpace 𝕜 G] [FiniteDimensional 𝕜 E]
    {B : Hy (E →L[𝕜] F →L[𝕜] G)} {g : Hy (V 4 → F)}
    (h : NarrowK 𝕜 (fun y => B (f y) (g y)) b a) (hx : InCh b.x)
    (sa : Std YY a) (sc : Std YY c)
    (hf : ∀ y : Hy (V 4), Mic (1/3) b.x y → Typed (1/3) c f y)
    (hg : MicMod (1/3) g b.x) (hB : ‖B‖ ≲[sub] 1) :
    NarrowK 𝕜 g b (a - c) := by
  have hp : Ev ((0 : ℝ) ≤ 1/3) := .of_forall (by intro; positivity)
  have ft : MicTyped (1/3) (1/3) f b.x := ⟨_, sc, hf⟩
  obtain ⟨l, u, su, fl, gl⟩ := of_bilinear h hx sa (.const _) hp ft hg hB
  have fe (y : Hy (V 4)) (hy : Mic (1/3) b.x y) := hf y hy 0 (.const _)
  have lo := price fl hx su sc (fun y hy => (fe y hy).1.mono fun d => d.continuousAt)
    fun y hy => by simpa using (fe y hy).2 0 (.of_forall le_rfl)
  have k := fl.freq hx su (.const _) hp ft
  have gl' := gl.shift (l := b.k) hx.1.ok (by simpa using k)
  exact gl'.mono hx.1.ok (lo.mono fun e => by rw [max_self]; linarith only [e])

end NarrowK

variable [FocusTheory]

theorem NarrowK.of_smul_slow {r : Hy (V 4 → 𝕜)}
    (h : NarrowK 𝕜 (fun y => r y • f y) b a) (hx : InCh b.x)
    (sa : Std YY a) (sc : Std YY c)
    (hr : ∀ y : Hy (V 4), Mic (1/3) b.x y → Typed (1/3) c r y)
    (hf : MicMod (1/3) f b.x) :
    NarrowK 𝕜 f b (a - c) :=
  NarrowK.of_bilinear_slow (B := ContinuousLinearMap.lsmul 𝕜 𝕜) (f := @r) (g := @f)
    h hx sa sc hr hf (.const _)

variable (𝕜) [NormedSpace ℝ E]

theorem exists_narrowK (hx : InCh x)
    (sa : Std YY a) (sq : Std YY q) (hq : Ev (0 ≤ q)) (hf : MicTyped (1/3) q f x)
    (v : hh ^ a ≲[sub] ‖f x‖) :
    ∃ k : Hy (V 4), NarrowK 𝕜 f ⟨x, k⟩ (a + 4 * max (1/3) q) :=
  FocusTheory.exists_foundK 𝕜 (p := 1/3) (q := @q) (a := @a) (x := 0) (f := pulled x f)
    hx.1.ok (.const _)
    (.of_forall (by intro; positivity)) sa sq
    (hf.pull hx sq hq) (v.trans (.of_ev_eq
      (fromBox.zero.mono fun e => congrArg (fun z => ‖f z‖) (e x).symm)))

theorem typed_of_narrowK (hx : InCh x)
    (sa : Std YY a) (sq : Std YY q) (hq : Ev (0 ≤ q))
    (sp : Std YY p) (hp : Ev (1/3 ≤ p))
    (hf : MicTyped (1/3) q f x)
    (v : ∀ y : Hy (V 4), Mic (1/3) x y → ‖f y‖ ≲[sub] hh ^ a)
    (h : ∀ (k : Hy (V 4)) (d : Hy ℝ), Std YY d →
      NarrowK 𝕜 f ⟨x, k⟩ d → ‖k‖ ≲[sub] hh ^ (-p)) :
    Typed p a f x :=
  (pulled_typed_zero hx sp (hp.mono fun hp => le_trans (by positivity) hp) sa).mp
    (FocusTheory.typed_of_foundK 𝕜 hx.1.ok (.const _) (.of_forall (by intro; positivity))
      sq sa sp hp (hf.pull hx sq hq) (fun _ hy => v _ (fromBox.mic hx hy)) h)

omit [FocusTheory] in
theorem NarrowTest.boxTest {X : Hy CFld} (h : NarrowTest b X) (hx : InCh b.x) :
    BoxTest (1/3) b X :=
  ⟨_, lim_bend hx, h⟩

end Chart

/-! ## Movement and conversion -/

class NarrowAPI : Prop where
  narrow_iff_pair [Scale] {b : Hy Beam} {f : Hy CFld} {a : Hy ℝ} :
    InCh b.x → Std YY a → MicMod (1/3) f b.x →
    (Narrow f b a ↔
      ∃ X : Hy CFld, NarrowTest b X ∧ hh ^ a ≲[sub] ‖pair X f‖)

  conj [Scale] {b : Hy Beam} {X : Hy CFld} :
    NarrowTest b X → InCh b.x → NarrowTest b.neg (star X)

  at_x_iff [Scale] {b : Hy Beam} {k : Hy (V 4)} :
    InCh b.x →
    (BeamClose b ⟨b.x, k⟩ ↔ ‖k - b.k‖ ≲[sub] hh ^ (-(1/3 : ℝ)))

  symm [Scale] {b c : Hy Beam} :
    BeamClose b c → InCh b.x → b.freq ≲[sub] hh⁻¹ → BeamClose c b

  trans [Scale] {b c d : Hy Beam} :
    BeamClose b c → BeamClose c d → InCh b.x → b.freq ≲[sub] hh⁻¹ → BeamClose b d

  neg [Scale] {b c : Hy Beam} :
    BeamClose b c → InCh b.x → BeamClose b.neg c.neg

  /-- Value bound on the principal symbol. -/
  beamSym_bound [Scale] {b : Hy Beam} :
    InCh b.x → beamSym b ≲[sub] b.freq ^ 2

  /-- Movement error in symbol value. -/
  symbol [Scale] {b c : Hy Beam} :
    BeamClose b c → InCh b.x → b.freq ≲[sub] hh⁻¹ →
    beamSym c - beamSym b ≲[sub] hh ^ (-(1/3 : ℝ)) * (b.freq + c.freq)

  moved [Scale] {b c : Hy Beam} {X : Hy CFld} :
    NarrowTest b X → InCh b.x → b.freq ≲[sub] hh⁻¹ →
    BeamClose b c → NarrowTest c X

  move [Scale] {𝕜 : Type} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ]
      {E : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
      {b c : Hy Beam} {a : Hy ℝ} {f : Hy (V 4 → E)} :
    NarrowK 𝕜 f b a → InCh b.x → Std YY a → b.freq ≲[sub] hh⁻¹ →
    MicMod (1/3) f b.x → BeamClose b c →
    NarrowK 𝕜 f c a

  of_pd [Scale] {𝕜 : Type} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ]
      {E : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E]
      {b : Hy Beam} {i : Hy (Fin 4)} {a w : Hy ℝ} {f : Hy (V 4 → E)} :
    NarrowK 𝕜 (pd i f) b a → InCh b.x →
    Ev (1/3 ≤ w) → b.freq ≲[sub] hh ^ (-w) →
    (∀ y : Hy (V 4), Mic (1/3) b.x y → Ev (ContDiffAt ℝ 1 f y)) →
    NarrowK 𝕜 f b (a + w)

  plane [Scale] {𝕜 : Type} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ]
      {E : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
      {b : Hy Beam} {a u : Hy ℝ} {f : Hy (V 4 → E)} :
    NarrowK 𝕜 f b a → InCh b.x → Std YY a → Freq b.k u → Ev (u ≤ 1) →
    MicMod (1/3) f b.x →
    ∃ l : Hy (V 4), ‖l - b.k‖ ≲[sub] hh ^ (-max (1/3) (u - 1/3)) ∧
      FoundK 𝕜 (1/3) f b.x l (a + 4)

  box [Scale] {𝕜 : Type} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ]
      {E : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
      {x k : Hy (V 4)} {a u : Hy ℝ} {f : Hy (V 4 → E)} :
    FoundK 𝕜 (1/3) f x k a → InCh x → Std YY a → Freq k u → Ev (u ≤ 1) →
    MicMod (1/3) f x →
    ∃ l : Hy (V 4), ‖l - k‖ ≲[sub] hh ^ (-max (1/3) (u - 1/3)) ∧
      NarrowK 𝕜 f ⟨x, l⟩ (a + 4)

  /-- Carrier frequency at narrow detection, up to chart shear
  uncertainty and the possible amplitude bandwidth. -/
  carrier [Scale] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
      {b : Hy Beam} {a u c h : Hy ℝ} {φ : Hy (V 4 → ℝ)} {f : Hy (V 4 → E)} :
    Narrow (fun y => Micro.cis (φ y / h) • f y) b a → InCh b.x → Std YY a →
    Std YY u → Ev (0 ≤ u ∧ u ≤ 1) → Std YY c → h ≐[sub] hh →
    (∀ y : Hy (V 4), Mic (1/3) b.x y →
      Typed 0.01 0 φ y ∧ Jet 2 0 0 φ y ∧ Typed u c f y) →
    ‖h • b.k - grad φ b.x‖ ≲[sub] hh ^ (1 - max (2/3) u)

export NarrowAPI (narrow_iff_pair beamSym_bound)

namespace NarrowTest
export NarrowAPI (conj moved)
end NarrowTest

namespace BeamClose
export NarrowAPI (at_x_iff symm trans neg symbol)
end BeamClose

namespace NarrowK
export NarrowAPI (move of_pd plane carrier)
end NarrowK

namespace FoundK
export NarrowAPI (box)
end FoundK

section
omit [Clock] [Drum]

private theorem transfer {B : Budget} {E : Type} [NormedAddCommGroup E]
    {x y z : Hy E} {r : Hy ℝ}
    (e : ‖x - y‖ ≲[B] r) (d : ‖y - z‖ ≲[B] r) :
    ‖x - z‖ ≲[B] r :=
  (Budget.Bound.of_le (.of_forall (norm_nonneg _))
    (.of_forall (by intro; simpa only [← dist_eq_norm] using dist_triangle x y z))).trans
    (e.add d)

variable [Scale] {E : Type} [NormedAddCommGroup E]
variable {v w : Hy E} {u : Hy ℝ}

/-- At frequency exponent above a third, chart and movement uncertainty
cannot alter the exponent. -/
theorem Freq.box_perturb (h : Freq v u) (ok : Scale.Ok) (hu : Ev (1/3 < u))
    (b : ‖w - v‖ ≲[sub] hh ^ (-max (1/3) (u - 1/3))) :
    Freq w u :=
  h.perturb_of_bound ok (by show_std [h.std])
    (hu.mono fun e => max_lt e (sub_lt_self _ (by norm_num))) b

end

namespace BeamClose
variable [Scale] {b c : Hy Beam} {u : Hy ℝ}

theorem mic (h : BeamClose b c) : Mic (1/3) b.x c.x := h.1

theorem inCh [ClockOK] (h : BeamClose b c) (hx : InCh b.x) :
    InCh c.x :=
  hx.mic h.mic

theorem extend {x : Hy (V 4)} (hx : Mic (1/3) b.x x) :
    ∃ k : Hy (V 4), BeamClose b ⟨x, k⟩ := by
  refine ⟨grad (boxPhase (bend b.x) b) x, hx, ?_⟩
  simp only [sub_self, norm_zero]
  ugrow []

theorem refl [NarrowAPI] (hx : InCh b.x) : BeamClose b b := by
  refine (at_x_iff hx).mpr ?_
  simp only [sub_self, norm_zero]
  ugrow []

variable [BoxChartAPI] [TestAPI]

theorem shear (h : BeamClose b c) (hx : InCh b.x) (fb : Freq b.k u) :
    ‖c.k - b.k‖ ≲[sub] hh ^ (-max (1/3) (u - 1/3)) := by
  have := hx.ok.fact
  refine transfer (h.2.trans (hx.ok.rpow_le (.of_forall (neg_le_neg (le_max_left ..))))) ?_
  exact (grad_boxPhase (lim_bend hx) fb h.mic).trans (hx.ok.rpow_le (.of_forall (by
    intro; rw [neg_le, neg_sub]; exact le_max_right ..)))

theorem freq (h : BeamClose b c) (hx : InCh b.x) (fb : Freq b.k u) (hu : Ev (1/3 < u)) :
    Freq c.k u :=
  fb.box_perturb hx.ok hu (h.shear hx fb)

theorem bound (h : BeamClose b c) (hx : InCh b.x) (su : Std YY u) (hu : Ev (1/3 ≤ u))
    (fb : b.freq ≲[sub] hh ^ (-u)) :
    c.freq ≲[sub] hh ^ (-u) := by
  unfold Beam.freq at fb ⊢
  obtain ⟨r, hr⟩ := Freq.exists hx.ok
    ((fb.mono sub_le_powb).trans (hx.ok.powb_rpow (su.map (-·))).1)
  have rl := (hr.bound_iff hx.ok su (hu.mono fun e => le_trans (by norm_num) e)).mp fb
  have m := (h.shear hx hr).trans (hx.ok.rpow_le ((hu.and rl).mono fun e =>
    neg_le_neg (max_le e.1 ((sub_le_self _ (by norm_num)).trans e.2))))
  exact (Budget.Bound.of_le (.of_forall (norm_nonneg _))
    (.of_forall (norm_le_norm_sub_add _ _))).trans (m.add fb)

end BeamClose

namespace NearCone
variable [Scale] {b c : Hy Beam}

theorem neg (h : NearCone b) : NearCone b.neg := by
  simpa [NearCone, Beam.neg, Beam.freq, beamSym, bil, Matrix.mulVec_neg] using h

variable [NarrowAPI]

theorem of_low (hx : InCh b.x) (hb : b.freq ≲[sub] hh ^ (-(1/3 : ℝ))) :
    NearCone b := by
  have t := beamSym_bound hx
  unfold NearCone
  unfold Beam.freq at *
  ugrow [t, hb]

theorem move [ClockOK] [BoxChartAPI] [TestAPI]
    (h : NearCone b) (hx : InCh b.x) (hb : b.freq ≲[sub] hh⁻¹)
    (hc : BeamClose b c) : NearCone c := by
  obtain ⟨u, fb⟩ := Freq.exists hx.ok
    ((hb.mono sub_le_powb).trans (by
      ugrow [hx.ok.powb_rpow (.const 1), hx.ok.pos]))
  rcases em (Ev (1/3 < u)) with hi|lo
  · have fe : ‖b.k‖ + 1 ≐[sub] ‖c.k‖ + 1 := by
      ugrow [fb.2, (hc.freq hx fb hi).2]
    have t := hc.symbol hx hb
    unfold NearCone at *
    unfold Beam.freq at *
    ugrow [t, h, fe]
  · exact of_low (hc.inCh hx) (hc.bound hx (.const _) (.of_forall le_rfl)
      (fb.bound.trans (hx.ok.rpow_le
        ((ev_not.mpr lo).mono fun e => neg_le_neg (not_lt.mp e)))))

end NearCone

section
variable [Scale] [FocusTheory] [NarrowAPI]
variable {𝕜 : Type} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable {b : Hy Beam} {x k : Hy (V 4)} {a u p : Hy ℝ}
variable {f : Hy (V 4 → E)}

theorem NarrowK.found
    (h : NarrowK 𝕜 f b a) (hx : InCh b.x) (sa : Std YY a)
    (fk : Freq b.k u) (hu : Ev (u ≤ 1)) (sp : Std YY p) (hp : Ev (0 ≤ p ∧ p ≤ 1/3))
    (hf : MicMod p f b.x) :
    ∃ l : Hy (V 4), ‖l - b.k‖ ≲[sub] hh ^ (-max (1/3) (u - 1/3)) ∧
      FoundK 𝕜 p f b.x l (a + 4) := by
  have := hx.ok.fact
  have hf' : MicMod (1/3) f b.x :=
    ⟨fun _ hy => hf.1 _ (hy.mono hp.right), fun _ hy => hf.2 _ (hy.mono hp.right)⟩
  obtain ⟨m, me, mf⟩ := h.plane hx sa fk hu hf'
  obtain ⟨l, le, lf⟩ := mf.coarser hx.ok (.const _) (by show_std [sa]) sp hp.left hp.right hf
  exact ⟨l, transfer (le.trans (hx.ok.rpow_le
    (.of_forall (neg_le_neg (le_max_left ..))))) me, lf⟩

theorem FoundK.narrow [ClockOK]
    (h : FoundK 𝕜 p f x k a) (hx : InCh x) (sa : Std YY a)
    (fk : Freq k u) (hu : Ev (u ≤ 1)) (sp : Std YY p) (hp : Ev (0 ≤ p ∧ p ≤ 1/3))
    (hf : MicMod p f x) :
    ∃ y l : Hy (V 4), Mic p x y ∧ ‖l - k‖ ≲[sub] hh ^ (-max (1/3) (u - 1/3)) ∧
      NarrowK 𝕜 f ⟨y, l⟩ (a + 6) := by
  have := hx.ok.fact
  obtain ⟨y, hy, yf⟩ := h.finer hx.ok sp hp.left (.const _) hp.right hf.1
  have hf' : MicMod (1/3) f y :=
    ⟨fun _ hz => hf.1 _ (hy.trans (hz.mono hp.right)),
      fun _ hz => hf.2 _ (hy.trans (hz.mono hp.right))⟩
  obtain ⟨l, le, lf⟩ := yf.box (hx.mic hy) (by show_std [sa, sp]) fk hu hf'
  exact ⟨y, l, hy, le, lf.mono hx.ok (hp.left.mono fun e => by
    change a + (4 : ℝ) * (1/3 - p) + 4 ≤ a + 6; linarith only [e])⟩

end

/-! ## Locality -/

@[local_rule] lemma local_NarrowK
    {𝕜 : Type} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ]
    {E : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    Local YY (fun v : Hy (ℝ × (V 4 → E) × Beam × ℝ) =>
      letI : Scale := ⟨v.1⟩
      NarrowK 𝕜 v.2.1 v.2.2.1 v.2.2.2) := by
  show_local

@[local_rule] lemma local_BeamClose :
    Local YY (fun v : Hy (ℝ × Beam × Beam) =>
      letI : Scale := ⟨v.1⟩
      BeamClose v.2.1 v.2.2) := by
  show_local

@[local_rule] lemma local_NearCone :
    Local YY (fun v : Hy (ℝ × Beam) =>
      letI : Scale := ⟨v.1⟩
      NearCone v.2) := by
  show_local

section
omit [Clock] [Drum]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma boxAmp_iff [Scale] {σ : Hy ℝ} {x : Hy (V 4)} {a : Hy (V 4 → E)} :
    BoxAmp σ x a ↔ Ev (ContDiff ℝ ∞ a) ∧ (∀ y : Hy (V 4), Typed σ 0 a y) ∧
      ∀ y : Hy (V 4), Ev (a y ≠ 0) → Mic σ x y :=
  ⟨fun h => ⟨h.smooth, h.small, h.supp⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

@[local_rule] lemma local_BoxAmp :
    Local YY (fun v : Hy (ℝ × ℝ × V 4 × (V 4 → E)) =>
      letI : Scale := ⟨v.1⟩
      BoxAmp v.2.1 v.2.2.1 v.2.2.2) := by
  simp only [boxAmp_iff]
  show_local

@[local_rule] lemma local_Bent :
    Local YY (fun v : Hy (ℝ × Bend × ℝ × Beam × CFld) =>
      letI : Scale := ⟨v.1⟩
      Bent v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2) := by
  show_local

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
