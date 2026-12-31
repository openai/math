module

public import OAI.Analysis.IncompressibleFlow.Vorticity.Chamber.ParabolicContinuation
public import OAI.Analysis.IncompressibleFlow.Vorticity.Families
public import OAI.Analysis.IncompressibleFlow.Vorticity.Chamber.SpeedJetTheory

/-! # Solutions and variations along a chord

Applies to bounded measurable load histories and quadratic variation
of all inputs to the real viscous chamber. We assume positive viscosity
(uniformly), spatially smooth data and success of the base run throughout
one time window. Construct a family solving through order two in the
variation parameter, on the same time window, from the chamber `Families`
theorem used at each spatial order. Uniqueness is proved in a weaker class
than spatially smooth, also for the coefficient equations.

Finally return to right-continuous histories and equations in
derivative form, proving `SpeedJetTheory` (including identification
of actual derivatives).
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.IncompressibleFlow

@[expose] public noncomputable section

open Filter Set _root_.MeasureTheory
open scoped Topology ContDiff NormEstimates.FastNormed FastVector

namespace Vorticity

open scoped FastVorticity

variable {L a b : ℝ} {I S : Set ℝ}
local notation "J" => Icc a b

/-!
## Computing two coefficients through evolution equations

Differentiate a path in an external real parameter `z` on an open `S`.
Product/chain rules for two coefficients, using paths in the space of
bounded measurable histories in time. Commute with time integration.
-/
section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

namespace MeasHist

def integral (hab : a ≤ b) : MeasHist E →L[ℝ] E :=
  LinearMap.mkContinuous {
    toFun := fun f => ∫ t in a..b, f t
    map_add' f g := intervalIntegral.integral_add (f.histOn.intervalIntegrable hab)
      (g.histOn.intervalIntegrable hab)
    map_smul' c f := intervalIntegral.integral_smul c f
  } |b-a| (fun f => mul_comm ‖f‖ _ ▸
    intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ => f.bound t))

def fromCurve (hab : a ≤ b) : C(Icc a b, E) →L[ℝ] MeasHist E :=
  LinearMap.mkContinuous {
    toFun := fun f => ofBound (f.continuous.comp
      (continuous_projIcc (h := hab))).aestronglyMeasurable (fun _ => f.norm_coe_le_norm _)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
  } 1 (fun f => by rw [one_mul]; exact norm_le fun _ => f.norm_coe_le_norm _)

end MeasHist

namespace Chamber.Paths

namespace Coeff

variable {f f₁ f₂ p p₁ p₂ : ℝ → E}

lemma congr (h : Coeff S f f₁ f₂) (hs : IsOpen S)
    (e : EqOn p f S) (e₁ : EqOn p₁ f₁ S) (e₂ : EqOn p₂ f₂ S) :
    Coeff S p p₁ p₂ where
  der _ hz := e₁ hz ▸ (h.der _ hz).congr_of_eventuallyEq (e.eventuallyEq_of_mem (hs.mem_nhds hz))
  der₂ _ hz := e₂ hz ▸ (h.der₂ _ hz).congr_of_eventuallyEq
    (e₁.eventuallyEq_of_mem (hs.mem_nhds hz))

lemma identify (h : Coeff S f f₁ f₂) (hs : IsOpen S) (e : EqOn p f S) (z) (hz : z ∈ S) :
    deriv p z = f₁ z ∧ (2 : ℝ)⁻¹ • deriv (deriv p) z = f₂ z := by
  have e₁ : EqOn (deriv p) f₁ S := fun _ hw =>
    ((h.der _ hw).congr_of_eventuallyEq (e.eventuallyEq_of_mem (hs.mem_nhds hw))).deriv
  rw [e₁ hz, (e₁.eventuallyEq_of_mem (hs.mem_nhds hz)).deriv_eq, (h.der₂ _ hz).deriv]
  simp

lemma unique (h : Coeff S f f₁ f₂) (h' : Coeff S p p₁ p₂) (hs : IsOpen S)
    (e : EqOn f p S) (z) (hz : z ∈ S) :
    f₁ z = p₁ z ∧ f₂ z = p₂ z :=
  let ⟨e₁, e₂⟩ := h.identify hs (eqOn_refl ..) z hz
  e₁ ▸ e₂ ▸ h'.identify hs e z hz

lemma add (h : Coeff S f f₁ f₂) (h' : Coeff S p p₁ p₂) :
    Coeff S (fun z => f z + p z) (fun z => f₁ z + p₁ z) (fun z => f₂ z + p₂ z) where
  der z hz := (h.der z hz).add (h'.der z hz)
  der₂ z hz := by rw [smul_add]; exact (h.der₂ z hz).add (h'.der₂ z hz)

lemma map (h : Coeff S f f₁ f₂) (L : E →L[ℝ] F) :
    Coeff S (fun z => L (f z)) (fun z => L (f₁ z)) (fun z => L (f₂ z)) where
  der z hz := L.hasFDerivAt.comp_hasDerivAt z (h.der z hz)
  der₂ z hz := by rw [← map_smul]; exact L.hasFDerivAt.comp_hasDerivAt z (h.der₂ z hz)

lemma bil {g g₁ g₂ : ℝ → F} (h : Coeff S f f₁ f₂) (h' : Coeff S g g₁ g₂)
    (B : E →L[ℝ] F →L[ℝ] G) :
    Coeff S (fun z => B (f z) (g z))
      (fun z => B (f₁ z) (g z) + B (f z) (g₁ z))
      (fun z => B (f₂ z) (g z) + B (f z) (g₂ z) + B (f₁ z) (g₁ z)) where
  der z hz := ((h.map B).der z hz).clm_apply (h'.der z hz)
  der₂ z hz := by
    convert! (((h.map B).der₂ z hz).clm_apply (h'.der z hz)).add
      (((h.map B).der z hz).clm_apply (h'.der₂ z hz)) using 1
    simp only [two_smul ℝ, map_add, add_apply]; abel

lemma of_smooth (h : ∀ z ∈ S, ContDiffAt ℝ ∞ f z) :
    Coeff S f (deriv f) (fun z => (2 : ℝ)⁻¹ • deriv (deriv f) z) where
  der z hz := ((h z hz).differentiableAt (by decide)).hasDerivAt
  der₂ z hz := by
    rw [smul_inv_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact (((h z hz).derivWithin (m := ∞) le_rfl).differentiableAt (by decide)).hasDerivAt

lemma primitive {f f₁ f₂ : ℝ → ℝ → E} {g g₁ g₂ : ℝ → MeasHist E}
    (hf : ∀ t ∈ Icc a b, Coeff S (f · t) (f₁ · t) (f₂ · t))
    (hg : Coeff S g g₁ g₂) (hs : IsOpen S)
    (h : ∀ z ∈ S, PrimPath a b (f z) (g z)) (z) (hz : z ∈ S) :
    PrimPath a b (f₁ z) (g₁ z) ∧ PrimPath a b (f₂ z) (g₂ z) := by
  have e t (ht : t ∈ Icc a b) :=
    (hf t ht).unique ((hg.map (MeasHist.integral ht.1)).add
      (hf a (left_mem_Icc.mpr (ht.1.trans ht.2)))) hs
      (fun _ hw => sub_eq_iff_eq_add.mp ((h _ hw).integral t ht)) z hz
  exact ⟨⟨(g₁ z).histOn, fun _ ht => sub_eq_iff_eq_add.mpr (e _ ht).1⟩,
    ⟨(g₂ z).histOn, fun _ ht => sub_eq_iff_eq_add.mpr (e _ ht).2⟩⟩

end Coeff

lemma contDiff_arc (s : ℝ) (x y c : E) : ContDiff ℝ ∞ (arc s x y c) :=
  have h : ContDiff ℝ ∞ (fun r => r - s) := contDiff_id.sub contDiff_const
  (contDiff_const.add (h.smul contDiff_const)).add ((h.pow 2).smul contDiff_const)

lemma coeff_arc (s : ℝ) (x y c : E) :
    Coeff S (arc s x y c) (tangent s y c) (fun _ => c) where
  der z _ := by
    have h := (hasDerivAt_id' z).sub_const s
    simpa [tangent] using! ((h.smul_const y).const_add x).add ((h.pow 2).smul_const c)
  der₂ z _ := by
    unfold tangent
    simpa using ((((hasDerivAt_id' z).sub_const s).const_mul 2).smul_const c).const_add y

end Chamber.Paths
end

namespace Chamber.Paths

local notation "VF" => R3 → R3
local notation "Flow" => ℝ → VF

section
/-! ## Spatial fields -/

variable {f f₁ f₂ g g₁ g₂ : ℝ → Flow}

namespace Fields

lemma lin (h : Fields I S f f₁ f₂) {d : VF → VF} {m}
    (hd : BUCLin ℝ m d) :
    Fields I S (fun z t => d (f z t)) (fun z t => d (f₁ z t)) (fun z t => d (f₂ z t)) := by
  intro k
  obtain ⟨_, _, _, hu, he⟩ := h (k+m)
  refine ⟨_, _, _, hu.map (MeasHist.map (hd.lift k)), ?_⟩
  intro z hz t ht
  simp only [he z hz t ht]
  repeat constructor

lemma bil (h : Fields I S f f₁ f₂) (h' : Fields I S g g₁ g₂) {B : VF → VF → VF} {m n}
    (hB : BUCBil ℝ m n B) :
    Fields I S (fun z t => B (f z t) (g z t))
      (fun z t => B (f₁ z t) (g z t) + B (f z t) (g₁ z t))
      (fun z t => B (f₂ z t) (g z t) + B (f z t) (g₂ z t) + B (f₁ z t) (g₁ z t)) := by
  intro k
  obtain ⟨_, _, _, hu, he⟩ := h (k+m)
  obtain ⟨_, _, _, hv, he'⟩ := h' (k+n)
  refine ⟨_, _, _, hu.bil hv (MeasHist.bil (hB.lift k)), ?_⟩
  intro z hz t ht
  simp only [he z hz t ht, he' z hz t ht]
  repeat constructor

lemma add (h : Fields I S f f₁ f₂) (h' : Fields I S g g₁ g₂) :
    Fields I S (f + g) (f₁ + g₁) (f₂ + g₂) := by
  intro k
  obtain ⟨_, _, _, hu, he⟩ := h k
  obtain ⟨_, _, _, hv, he'⟩ := h' k
  refine ⟨_, _, _, hu.add hv, ?_⟩
  intro z hz t ht
  simp only [Pi.add_apply, he z hz t ht, he' z hz t ht]
  repeat constructor

lemma sub (h : Fields I S f f₁ f₂) (h' : Fields I S g g₁ g₂) :
    Fields I S (f - g) (f₁ - g₁) (f₂ - g₂) :=
  h.add (h'.lin (.map (-ContinuousLinearMap.id ℝ R3)))

lemma arc_smul (h : Fields I S f f₁ f₂) (s : ℝ) (hI : MeasurableSet I)
    {x y c : ℝ → ℝ} (hx : HistOn x I) (hy : HistOn y I) (hc : HistOn c I) :
    let p := arc s x y c
    let p₁ := tangent s y c
    Fields I S (fun z t => p z t • f z t)
      (fun z t => p₁ z t • f z t + p z t • f₁ z t)
      (fun z t => c t • f z t + p z t • f₂ z t + p₁ z t • f₁ z t) := by
  obtain ⟨X, ex, -⟩ := HistOn.history hx hI
  obtain ⟨Y, ey, -⟩ := HistOn.history hy hI
  obtain ⟨C, ec, -⟩ := HistOn.history hc hI
  intro p p₁ k
  obtain ⟨_, _, _, hu, he⟩ := h k
  refine ⟨_, _, _, (coeff_arc s X Y C).bil hu (MeasHist.bil (.lsmul ℝ ℝ)), ?_⟩
  intro z hz t ht
  simp only [p, p₁, arc, tangent, Pi.add_apply, Pi.smul_apply, he z hz t ht,
    ← ex ht, ← ey ht, ← ec ht]
  repeat constructor

lemma of_arc (s : ℝ) (hL : 0 < L) (hI : MeasurableSet I) {x y c : Flow}
    (hx : ∀ k, MeasPer k L x I) (hy : ∀ k, MeasPer k L y I) (hc : ∀ k, MeasPer k L c I) :
    Fields I S (arc s x y c) (tangent s y c) (fun _ => c) := by
  intro k
  have aux {x : Flow} (hx : MeasPer k L x I) :
      ∃ X : MeasHist (BUC k R3 R3), ∀ t ∈ I, x t = ⇑(X t) := by
    obtain ⟨X, e, -⟩ := HistOn.history (hx.histOn_toBUC hL hI) hI
    exact ⟨X, fun t ht => by rw [e ht, hx.coe_toBUC hL t ht]⟩
  obtain ⟨X, ex⟩ := aux (hx k)
  obtain ⟨Y, ey⟩ := aux (hy k)
  obtain ⟨C, ec⟩ := aux (hc k)
  refine ⟨_, _, _, coeff_arc s X Y C, ?_⟩
  intro z hz t ht
  simp only [arc, tangent, Pi.add_apply, Pi.smul_apply, ex t ht, ey t ht, ec t ht]
  repeat constructor

lemma to_buc (h : Fields I S f f₁ f₂) (hs : IsOpen S) (k : ℕ) {t} (ht : t ∈ I) :
    Coeff S (fun z => toBUC k (f z t))
      (fun z => toBUC k (f₁ z t)) (fun z => toBUC k (f₂ z t)) := by
  obtain ⟨_, _, _, hu, he⟩ := h k
  exact (hu.map (MeasHist.eval ℝ t)).congr hs
    (fun z hz => by rw [(he z hz t ht).1, toBUC_coe]; rfl)
    (fun z hz => by rw [(he z hz t ht).2.1, toBUC_coe]; rfl)
    (fun z hz => by rw [(he z hz t ht).2.2, toBUC_coe]; rfl)

lemma point (h : Fields I S f f₁ f₂) (x) :
    ∃ u u₁ u₂ : ℝ → MeasHist R3, Coeff S u u₁ u₂ ∧ ∀ z ∈ S,
      EqOn (f z · x) (u z) I ∧
      EqOn (f₁ z · x) (u₁ z) I ∧ EqOn (f₂ z · x) (u₂ z) I := by
  obtain ⟨_, _, _, hu, he⟩ := h 0
  exact ⟨_, _, _, hu.map (MeasHist.map (BUC.evalCLM ℝ x)), fun z hz =>
    ⟨fun _ ht => congrFun (he z hz _ ht).1 x,
     fun _ ht => congrFun (he z hz _ ht).2.1 x,
     fun _ ht => congrFun (he z hz _ ht).2.2 x⟩⟩

lemma eval (h : Fields I S f f₁ f₂) (hs : IsOpen S) (x) {t} (ht : t ∈ I) :
    Coeff S (f · t x) (f₁ · t x) (f₂ · t x) := by
  obtain ⟨_, _, _, hu, he⟩ := h.point x
  exact (hu.map (MeasHist.eval ℝ t)).congr hs
    (fun _ hz => (he _ hz).1 ht)
    (fun _ hz => (he _ hz).2.1 ht)
    (fun _ hz => (he _ hz).2.2 ht)

end Fields

def Evolves (a b : ℝ) (f g : Flow) : Prop := ∀ x, PrimPath a b (f · x) (g · x)

lemma Fields.primitive (hf : Fields (Icc a b) S f f₁ f₂)
    (hg : Fields (Icc a b) S g g₁ g₂) (hs : IsOpen S)
    (he : ∀ z ∈ S, Evolves a b (f z) (g z)) (z) (hz : z ∈ S) :
    Evolves a b (f₁ z) (g₁ z) ∧ Evolves a b (f₂ z) (g₂ z) := by
  unfold Evolves
  rw [← forall_and]
  intro x
  obtain ⟨_, _, _, hu, e⟩ := hg.point x
  obtain ⟨h₁, h₂⟩ := Coeff.primitive (fun _ ht => hf.eval hs x ht) hu hs
    (fun z hz => (he z hz x).congr (eqOn_refl ..) (e z hz).1.symm) z hz
  exact ⟨h₁.congr (eqOn_refl ..) (e z hz).2.1, h₂.congr (eqOn_refl ..) (e z hz).2.2⟩

/-! ## Extracting coefficients from smooth paths -/

def first (f : ℝ → Flow) (z : ℝ) : Flow := fun t x => deriv (f · t x) z

def second (f : ℝ → Flow) (z : ℝ) : Flow := (2 : ℝ)⁻¹ • first (first f) z

def SmoothFlow (I S : Set ℝ) [CompactSpace I] (f : ℝ → Flow) : Prop :=
  ∀ k : ℕ, ∃ u : ℝ → C(I, BUC k R3 R3), (∀ z ∈ S, ContDiffAt ℝ ∞ u z) ∧
    ∀ z ∈ S, ∀ t : I, f z t = ⇑(u z t)

lemma SmoothFlow.align (h : SmoothFlow J S f) (hs : IsOpen S) (hab : a ≤ b) (k : ℕ) :
    ∃ u v w : ℝ → MeasHist (BUC k R3 R3),
      (∀ z, Continuous (u z) ∧ Continuous (v z) ∧ Continuous (w z)) ∧
      Coeff S u v w ∧ ∀ z ∈ S, ∀ t ∈ J,
        f z t = ⇑(u z t) ∧ first f z t = ⇑(v z t) ∧ second f z t = ⇑(w z t) := by
  obtain ⟨u, hu, e⟩ := h k
  let T := MeasHist.fromCurve (E := BUC k R3 R3) hab
  have cont g : Continuous (T g) := g.continuous.comp continuous_projIcc
  have hc := (Coeff.of_smooth hu).map T
  refine ⟨_, _, _, fun z => ⟨cont _, cont _, cont _⟩, hc, fun z hz t ht => ?_⟩
  have e' z (hz : z ∈ S) : f z t = ⇑(T (u z) t) := by
    change _ = ⇑(u z (projIcc a b hab t))
    rw [projIcc_of_mem hab ht]; exact e z hz ⟨t, ht⟩
  have eqn x := ((hc.map (MeasHist.eval ℝ t)).map (BUC.evalCLM ℝ x)).identify
    (p := (f · t x)) hs (fun z hz => congrFun (e' z hz) x) z hz
  exact ⟨e' z hz, funext (fun x => (eqn x).1), funext (fun x => (eqn x).2)⟩

lemma SmoothFlow.fields (h : SmoothFlow J S f) (hs : IsOpen S) (hab : a ≤ b) :
    Fields J S f (first f) (second f) :=
  fun k => let ⟨_, _, _, _, g⟩ := h.align hs hab k; ⟨_, _, _, g⟩

lemma SmoothFlow.cx (h : SmoothFlow J S f) (hs : IsOpen S) (hab : a ≤ b)
    (hf : ∀ z ∈ S, ∀ t ∈ J, IsPer L (f z t)) (z) (hz : z ∈ S) :
    CxPer ∞ L (first f z) J ∧ CxPer ∞ L (second f z) J := by
  have hv := h.fields hs hab
  have hp t ht i x := (hv.eval hs _ ht).unique (hv.eval hs _ ht) hs
    (fun z hz => hf z hz t ht i x) z hz
  rw [cxPer_infty_iff, cxPer_infty_iff, ← forall_and]
  intro k
  obtain ⟨_, _, _, c, -, e⟩ := h.align hs hab k
  exact ⟨.of_lift (fun t ht i x => (hp t ht i x).1) (c z).2.1.continuousOn
      (fun t ht => (e z hz t ht).2.1.symm),
    .of_lift (fun t ht i x => (hp t ht i x).2) (c z).2.2.continuousOn
      (fun t ht => (e z hz t ht).2.2.symm)⟩

end

/-! ## Evolution and the base solution -/

open RHS
variable {s : ℝ}
section

structure Hist (L a b : ℝ) (A : Load) : Prop where
  nu : HistOn A.ν (Icc a b)
  speed : HistOn A.σ (Icc a b)
  ambient : ∀ k, MeasPer k L A.H (Icc a b)

structure Setting (L a b : ℝ) (A : Load) : Prop where
  pos : 0 < L
  hab : a ≤ b
  reg : Hist L a b A
  visc : Diffusive A.ν (Icc a b)

structure Motion (n : ℕ∞ω) (L a b : ℝ) (w g : Flow) : Prop where
  cx : CxPer n L w (Icc a b)
  eqn : Evolves a b w g

variable {A B C : Load} {u v w z y : Flow} {k : ℕ}

lemma Setting.adm (h : Setting L a b A) (hk : 2 ≤ k) :
    Admissible k L a b A.ν A.σ A.H 0 :=
  ⟨hk, h.pos, h.hab, h.visc, h.reg.speed, h.reg.ambient k, .zero⟩

section Regularity

variable (hL : 0 < L)
include hL

lemma Hist.rhs (h : Hist L a b A) (hv : MeasPer 4 L v J) (hw : CxPer 4 L w J) :
    MeasPer 2 L (rhs A v w) J :=
  have g := CxPer.measPer (k := 4) hw hL isCompact_Icc
  ((g.lin hL measurableSet_Icc (.coordLaplacian ℝ) (le_refl (2+2))).smul_time h.nu hL).sub
    (hv.bil g hL measurableSet_Icc .lieTwo (by decide) (by decide)) hL

variable [KernelTheory]

lemma Hist.delta (h : Hist L a b A) (hw : CxPer 4 L w J) :
    MeasPer 4 L (A.σ • selfField L w) J :=
  ((hw.measPer hL isCompact_Icc).biotSavart hL measurableSet_Icc).smul_time h.speed hL

lemma Hist.vel (h : Hist L a b A) (hw : CxPer 4 L w J) :
    MeasPer 4 L (vel L A w) J :=
  (h.ambient 4).add (h.delta hL hw) hL

lemma Hist.vel₁ (h : Hist L a b A) (hw : CxPer 4 L w J) (g : Hist L a b B)
    (hz : CxPer 4 L z J) :
    MeasPer 4 L (vel₁ L A w B z) J :=
  (g.vel hL hw).add (h.delta hL hz) hL

lemma Hist.vel₂ (h : Hist L a b A) (hw : CxPer 4 L w J) (g : Hist L a b B)
    (hz : CxPer 4 L z J) (g' : Hist L a b C) (hy : CxPer 4 L y J) :
    MeasPer 4 L (vel₂ L A w B z C y) J :=
  (h.vel₁ hL hw g' hy).add (g.delta hL hz) hL

end Regularity

lemma Motion.finite {g : Flow} (h : Motion ∞ L a b w g) : Motion 4 L a b w g :=
  ⟨h.cx.of_le (by decide), h.eqn⟩

lemma Motion.congr {g g' : Flow} {n} (h : Motion n L a b w g) (eu : EqOn u w J) (eg : EqOn g' g J) :
    Motion n L a b u g' :=
  ⟨h.cx.congr eu, fun x =>
    (h.eqn x).congr (fun _ ht => congrFun (eu ht) x) (fun _ ht => congrFun (eg ht) x)⟩

structure Success (L a b : ℝ) (A : Load) (f : VF) : Prop extends Setting L a b A where
  init : SpatiallyPeriodic ∞ L f
  mild : MildSpeedRegular 2 L A.ν A.σ A.H 0 a f b

section Base

variable {F : Flow} {f : VF}

variable [KernelTheory]

lemma evolves_iff (h : Admissible 2 L a b A.ν A.σ A.H F) (hw : CxPer 2 L w J) :
    Evolves a b w (rhs₀ L A w + F) ↔ MildVorticityEquation A.ν (vel L A w) F w J :=
  h.visc.vorts_iff h.hL ((h.hH.inducedSpeed
    (hw.measPer h.hL isCompact_Icc) h.hL h.speed measurableSet_Icc).of_le h.hL (by decide))
    (h.hF.of_le h.hL (by decide)) hw

lemma Setting.evolves_iff (h : Setting L a b A) (hw : CxPer 2 L w J) :
    Evolves a b w (rhs₀ L A w) ↔ MildVorticityEquation A.ν (vel L A w) 0 w J := by
  simpa only [add_zero] using Paths.evolves_iff (h.adm le_rfl) hw

lemma Motion.complete (hw : Motion 4 L a b w (rhs₀ L A w))
    (h : Setting L a b A) (hi : w a = f) (hf : SpatiallyPeriodic ∞ L f) :
    Success L a b A f ∧ EqOn w (A.run L a f) J :=
  have cx : CxPer 2 L w J := hw.cx.of_le (by decide)
  let ⟨hm, e⟩ := (h.adm le_rfl).success cx ((h.evolves_iff cx).mp hw.eqn) hi
  ⟨⟨h, hf, hm⟩, e⟩

lemma Success.regular (h : Success L a b A f) (hk : 2 ≤ k) :
    MildSpeedRegular k L A.ν A.σ A.H 0 a f b :=
  (h.adm hk).upgrade (perX_infty_iff.mp h.init k) h.mild

lemma Success.motion (h : Success L a b A f) :
    Motion ∞ L a b (A.run L a f) (rhs₀ L A (A.run L a f)) :=
  ⟨cxPer_of_ge (n := 2) (by decide) le_rfl
    (fun _ hk _ => (h.regular hk).cx),
   (h.evolves_iff h.mild.cx).mpr h.mild.eqn⟩

end Base

/-! ## Linearized uniqueness -/

private lemma smooth (hw : CxPer 4 L w J) {t} (ht : t ∈ J) :
    Smooth₂ w t :=
  (hw.slice t ht).smooth.of_le (by decide)

private lemma smooth_v (hv : MeasPer 4 L v J) {t} (ht : t ∈ J) :
    Smooth₂ v t :=
  (hv.slice t ht).smooth.of_le (by decide)

section

variable [KernelTheory]

/-- Trick for linearized uniqueness by changing the data once more.
Suppose d is a zero-data homogeneous variation about a solution w.
Subtract the induced velocity of d from the ambient velocity.
Then w and w+d solve a nonlinear problem with a shared forcing F. -/
private lemma linear_unique (h : Setting L a b A) (hw : Motion 4 L a b w (rhs₀ L A w))
    {d : Flow} (hd : Motion 4 L a b d (linear L A w w d)) (hi : d a = 0) :
    EqOn d 0 J := by
  have hc : CxPer 4 L (w+d) J := hw.cx.add hd.cx
  have hv := h.reg.vel h.pos hw.cx
  let H := vel L A w - A.σ • selfField L (w+d)
  let B := Load.mk A.ν A.σ H
  let F := rhs₀ L A w - rhs₀ L B w
  have hH : MeasPer 4 L H J :=
    hv.sub (h.reg.delta h.pos hc) h.pos
  have hv' : MeasPer 4 L (vel L B w) J :=
    hH.add (h.reg.delta (A := A) h.pos hw.cx) h.pos
  have hadm : Admissible 2 L a b B.ν B.σ B.H F :=
    ⟨le_rfl, h.pos, h.hab, h.visc, h.reg.speed, hH.of_le h.pos (by decide),
      (h.reg.rhs h.pos hv hw.cx).sub (h.reg.rhs (A := A) h.pos hv' hw.cx) h.pos⟩
  have delta {t} (ht : t ∈ J) :
      rhs₀ L B (w+d) t - rhs₀ L B w t = linear L A w w d t := by
    have e : vel L B (w+d) = vel L A w := sub_add_cancel ..
    have sv : Smooth₂ (vel L B (w+d)) t := e ▸ smooth_v hv ht
    rw [rhs₀_sub h.pos (smooth hc ht) (smooth hw.cx ht) sv (smooth_v hv' ht), add_sub_cancel_left]
    rw [linear, e]; rfl
  have e₀ : Evolves a b w (rhs₀ L B w + F) := by
    rw [show rhs₀ L B w + F = rhs₀ L A w from add_sub_cancel ..]
    exact hw.eqn
  have e₁ : Evolves a b (w+d) (rhs₀ L B (w+d) + F) := by
    intro x
    refine ((e₀ x).add (hd.eqn x)).congr (eqOn_refl ..) (fun t ht => ?_)
    dsimp only [Pi.add_apply]
    rw [← delta ht, Pi.sub_apply]
    abel
  have canon {u : Flow} (hu : CxPer 4 L u J) (he : Evolves a b u (rhs₀ L B u + F)) :=
    have c : CxPer 2 L u J := hu.of_le (by decide)
    hadm.eq (f := w a) c ((evolves_iff hadm c).mp he)
  intro t ht
  exact add_left_cancel ((canon hc e₁ (by simp [hi]) ht).trans
    ((canon hw.cx e₀ rfl ht).symm.trans (add_zero (w t)).symm))

private lemma unique (h : Setting L a b A) (hw : Motion 4 L a b w (rhs₀ L A w))
    {f g : Flow} (hu : Motion 4 L a b u f) (hv : Motion 4 L a b v g)
    (hi : u a = v a) (hd : ∀ t ∈ J, f t - g t = linear L A w w (u-v) t) :
    EqOn u v J := by
  have hm : Motion 4 L a b (u-v) (linear L A w w (u-v)) :=
    ⟨hu.cx.sub hv.cx, fun x => ((hu.eqn x).sub (hv.eqn x)).congr (eqOn_refl ..)
      (fun t ht => congrFun (hd t ht).symm x)⟩
  exact fun _ ht => sub_eq_zero.mp (linear_unique h hw hm (sub_eq_zero.mpr hi) ht)

lemma Setting.first_unique (h : Setting L a b A) (hw : Motion 4 L a b w (rhs₀ L A w))
    (hb : Hist L a b B)
    (hu : Motion 4 L a b u (rhs₁ L A w B u)) (hv : Motion 4 L a b v (rhs₁ L A w B v))
    (hi : u a = v a) :
    EqOn u v J :=
  unique h hw hu hv hi fun _ ht => rhs₁_sub h.pos (smooth hu.cx ht) (smooth hv.cx ht)
    (smooth_v (h.reg.vel₁ h.pos hw.cx hb hu.cx) ht)
    (smooth_v (h.reg.vel₁ h.pos hw.cx hb hv.cx) ht)

lemma Setting.second_unique (h : Setting L a b A) (hw : Motion 4 L a b w (rhs₀ L A w))
    (hb : Hist L a b B) (hz : CxPer 4 L z J) (hc : Hist L a b C)
    (hu : Motion 4 L a b u (rhs₂ L A w B z C u))
    (hv : Motion 4 L a b v (rhs₂ L A w B z C v)) (hi : u a = v a) :
    EqOn u v J :=
  unique h hw hu hv hi fun _ ht => rhs₂_sub h.pos (smooth hu.cx ht) (smooth hv.cx ht)
    (smooth_v (h.reg.vel₂ h.pos hw.cx hb hz hc hu.cx) ht)
    (smooth_v (h.reg.vel₂ h.pos hw.cx hb hz hc hv.cx) ht)

end

/-! ## Construction along a quadratic input path -/

section

lemma Hist.add (h : Hist L a b A) (h' : Hist L a b B) (hL : 0 < L) :
    Hist L a b (A+B) :=
  ⟨h.nu.add h'.nu, h.speed.add h'.speed, fun k => (h.ambient k).add (h'.ambient k) hL⟩

lemma Hist.smul (h : Hist L a b A) (c : ℝ) (hL : 0 < L) :
    Hist L a b (c • A) :=
  ⟨h.nu.map (c • ContinuousLinearMap.id ℝ ℝ), h.speed.map (c • ContinuousLinearMap.id ℝ ℝ),
    fun k => (h.ambient k).smul_time (.const c) hL⟩

open Knobs
variable {f g i : VF}

lemma Hist.knobs (h : Hist L a b A) (hL : 0 < L) (hf : SpatiallyPeriodic ∞ L f) :
    ∃ p : Knobs ℝ k L, Represents a b p A.ν A.σ A.H f :=
  exists_knobs hL h.nu h.speed (h.ambient k) (perX_infty_iff.mp hf k)

variable (ha : Success L a b A f) (hb : Hist L a b B) (hc : Hist L a b C)
  (hg : SpatiallyPeriodic ∞ L g) (hi : SpatiallyPeriodic ∞ L i)
include ha hb hc hg hi

variable [KernelTheory] [Families]

private lemma smooth_arc :
    let P := arc s A B C
    let p := arc s f g i
    ∃ S, IsOpen S ∧ s ∈ S ∧
      (∀ r ∈ S, Success L a b (P r) (p r)) ∧ SmoothFlow J S (fun r => (P r).run L a (p r)) := by
  intro P p
  have path k :
      ∃ d : ℝ → Knobs ℝ k L, ContDiff ℝ ∞ d ∧
        ∀ r, Represents a b (d r) (P r).ν (P r).σ (P r).H (p r) := by
    obtain ⟨x, ex⟩ := ha.reg.knobs (k := k) ha.pos ha.init
    obtain ⟨y, ey⟩ := hb.knobs (k := k) ha.pos hg
    obtain ⟨z, ez⟩ := hc.knobs (k := k) ha.pos hi
    exact ⟨arc s x y z, contDiff_arc .., fun r =>
      (ex.add (ey.smul (r-s))).add (ez.smul ((r-s)^2))⟩
  -- Stay successful in order two.
  obtain ⟨q, hq, e⟩ := path 2
  have ws : Works a b (q s) := by
    simp only [(e s).works_iff, P, p, arc_self]
    exact ⟨ha.mild, ha.visc.pos⟩
  have hev := hq.continuous.continuousAt.eventually
    (Families.smooth le_rfl ha.pos ha.hab ws).2
  obtain ⟨S, hS, ho, hs⟩ := mem_nhds_iff.mp hev
  have succ r (hr : r ∈ S) : Success L a b (P r) (p r) := by
    have reg := (ha.reg.add (hb.smul (r-s) ha.pos) ha.pos).add (hc.smul ((r-s)^2) ha.pos) ha.pos
    obtain ⟨hm, hl⟩ := (e r).works_iff.mp (hS hr)
    exact ⟨⟨ha.pos, ha.hab, reg, .of_positive reg.nu hl⟩,
      (ha.init.add (hg.smul (r-s))).add (hi.smul ((r-s)^2)), hm⟩
  refine ⟨S, ho, hs, succ, fun k => ?_⟩
  -- Same neighborhood works in all higher orders by continuation.
  let m := max 2 k
  have hm : 2 ≤ m := le_max_left ..
  obtain ⟨d, hd, ed⟩ := path m
  have works r (hr : r ∈ S) : Works a b (d r) :=
    (ed r).works_iff.mpr ⟨(succ r hr).regular hm, (succ r hr).visc.pos⟩
  let T : C(J, BUC m R3 R3) →L[ℝ] C(J, BUC k R3 R3) :=
    (BUC.orderCLM ℝ (le_max_right ..)).compLeftContinuous ℝ J
  refine ⟨fun r => T (motion a b (d r)), ?_, ?_⟩
  · intro r hr
    have h := (Families.smooth hm ha.pos ha.hab (works r hr)).1
    exact T.contDiff.comp_contDiffAt r (h.comp r hd.contDiffAt)
  · exact fun r hr t => ((ed r).raw (works r hr) ha.pos t).symm

lemma family :
    let P := arc s A B C
    let p := arc s f g i
    let D := tangent s B C
    ∃ S w w₁ w₂, IsOpen S ∧ s ∈ S ∧ w = (fun r => (P r).run L a (p r)) ∧
      Fields J S w w₁ w₂ ∧
      Fields J S (fun r => vel L (P r) (w r))
        (fun r => vel₁ L (P r) (w r) (D r) (w₁ r))
        (fun r => vel₂ L (P r) (w r) (D r) (w₁ r) C (w₂ r)) ∧
      ∀ r ∈ S, Success L a b (P r) (p r) ∧
        Motion ∞ L a b (w r) (rhs₀ L (P r) (w r)) ∧
        Motion ∞ L a b (w₁ r) (rhs₁ L (P r) (w r) (D r) (w₁ r)) ∧
        Motion ∞ L a b (w₂ r) (rhs₂ L (P r) (w r) (D r) (w₁ r) C (w₂ r)) ∧
        w r a = p r ∧ w₁ r a = tangent s g i r ∧ w₂ r a = i := by
  intro P p D
  let w r := (P r).run L a (p r)
  let w₁ := first w
  let w₂ := second w
  obtain ⟨S, hS, hs, succ, hu⟩ := smooth_arc (s := s) ha hb hc hg hi
  have hf : Fields J S w w₁ w₂ := hu.fields hS ha.hab
  -- Compute velocity and RHS coefficients.
  have hv : Fields J S (fun r => vel L (P r) (w r))
      (fun r => vel₁ L (P r) (w r) (D r) (w₁ r))
      (fun r => vel₂ L (P r) (w r) (D r) (w₁ r) C (w₂ r)) := by
    convert! (Fields.of_arc s ha.pos measurableSet_Icc ha.reg.ambient hb.ambient hc.ambient).add
      ((hf.lin (.biotSavart ha.pos)).arc_smul s
        measurableSet_Icc ha.reg.speed hb.speed hc.speed) using 1
    all_goals funext r t; simp only [vel₂, vel₁, vel, inducedSpeed, Pi.add_apply, add_assoc]; rfl
  have he : Fields J S (fun r => rhs₀ L (P r) (w r))
      (fun r => rhs₁ L (P r) (w r) (D r) (w₁ r))
      (fun r => rhs₂ L (P r) (w r) (D r) (w₁ r) C (w₂ r)) := by
    convert! ((hf.lin (.coordLaplacian ℝ)).arc_smul s measurableSet_Icc ha.reg.nu hb.nu hc.nu).sub
      (hv.bil hf .lieTwo) using 1
    all_goals funext r
    · rw [rhs₁, rhs, rhs, add_comm, sub_add_sub_comm]
      rfl
    · rw [rhs₂, rhs, rhs, rhs, ← add_assoc, add_comm, ← add_assoc,
        sub_add_sub_comm, sub_add_sub_comm]
      rfl
  -- Identify evolution and initial data.
  have hm r hr := (succ r hr).motion
  refine ⟨S, _, _, _, hS, hs, rfl, hf, hv, fun r hr => ?_⟩
  obtain ⟨e₁, e₂⟩ := hf.primitive he hS (fun r hr => (hm r hr).eqn) r hr
  obtain ⟨c₁, c₂⟩ := hu.cx hS ha.hab (fun r hr => (hm r hr).cx.per) r hr
  have beg r : w r a = p r := chamberSpeed_initial ..
  have beg' x := (hf.eval hS x (left_mem_Icc.mpr ha.hab)).unique
    (coeff_arc s (f x) (g x) (i x)) hS (fun r _ => congrFun (beg r) x) r hr
  exact ⟨succ r hr, hm r hr, ⟨c₁, e₁⟩, ⟨c₂, e₂⟩, beg r,
    funext (fun x => (beg' x).1), funext (fun x => (beg' x).2)⟩

end

end

/-! ## Specialization to right-continuous loads -/

variable {A A₁ A₂ : Load} {w w₁ w₂ : Flow}

section Algebra

lemma smooth2 (h : CxPer ∞ L w I) (t) (ht : t ∈ I) :
    ContDiff ℝ 2 (w t) := (h.slice t ht).smooth.of_le (by decide)

variable [KernelTheory]

lemma vel₁_diff (h : Linearized L A w A₁ w₁ I) (t) (ht : t ∈ I) :
    Differentiable ℝ (vel₁ L A w A₁ w₁ t) :=
  have r := h.mono (singleton_subset_iff.mpr ht)
  have v := r.reg.vel₁ (r.cx.cxRPer r.pos isCompact_singleton) r.reg₁
    (r.cx₁.cxRPer r.pos isCompact_singleton) r.pos
  (v.slice t rfl).smooth.differentiable (by decide)

lemma lin_add (h : Linearized L A w A₁ w₁ I) (h' : Linearized L A w A₂ w₂ I) :
    Linearized L A w (A₁+A₂) (w₁+w₂) I := by
  refine ⟨h.toSol, h.reg₁.add h'.reg₁ h.pos, h.cx₁.add h'.cx₁,
    (h.eqn₁.add h'.eqn₁ (smooth2 h.cx₁) (smooth2 h'.cx₁)).congr_F (fun t ht => ?_)⟩
  have hv : vel₁ L A w (A₁+A₂) (w₁+w₂) t = vel₁ L A w A₁ w₁ t + vel₁ L A w A₂ w₂ t := by
    simp only [vel₁, vel, inducedSpeed, Load.H_add, Load.σ_add, Pi.add_apply]
    rw [biotSavart_add (smooth2 h.cx₁ t ht).continuous (smooth2 h'.cx₁ t ht).continuous (.inl h.pos),
      add_smul, smul_add]
    abel
  funext x
  simp only [force₁, hv, Load.ν_add, Pi.add_apply, add_smul, Pi.sub_apply]
  rw [lieTwo_op.add_left_pi (vel₁_diff h t ht x) (vel₁_diff h' t ht x)]
  abel

end Algebra

/-! ## Coefficient equations in derivative vs integral form -/

lemma to_hist (h : A.Reg L J) (hL : 0 < L) : Hist L a b A :=
  ⟨h.nu.histOn measurableSet_Icc, h.speed.histOn measurableSet_Icc,
    fun k => (cxRPer_infty_iff.mp h.ambient k).measPer hL measurableSet_Icc⟩

lemma setting (h : Sol L A w J) (hab : a ≤ b) : Setting L a b A :=
  ⟨h.pos, hab, to_hist h.reg h.pos, h.visc.diffusive⟩

private lemma bridge (hL : 0 < L) {g : Flow} {P : Prop}
    (hg : CxRPer ∞ L w J → CxRPer ∞ L g J)
    (pack : CxPer ∞ L w J → HasDtR w g J → P)
    (unpack : P → CxPer ∞ L w J ∧ HasDtR w g J) :
    P ↔ Motion ∞ L a b w g :=
  have iff (hc : CxPer ∞ L w J) := primPath_iff_hasDtR (u := w) hL
    ((hg (hc.cxRPer hL isCompact_Icc)).of_le (by decide))
  ⟨fun hp => let ⟨hc, he⟩ := unpack hp; ⟨hc, (iff hc).mpr he⟩,
    fun h => pack h.cx ((iff h.cx).mp h.eqn)⟩

variable [KernelTheory]

lemma solution_iff (hL : 0 < L) (ha : A.Reg L J) (hv : Visc A.ν J) :
    Sol L A w J ↔ Motion ∞ L a b w (rhs₀ L A w) :=
  bridge hL (fun hw => ha.rhs (ha.vel hw hL) hw hL)
    (fun hc he => ⟨hL, ha, hv, hc, vorts_iff.mpr he⟩)
    (fun h => ⟨h.cx, dt₀ h⟩)

lemma solution_motion (h : Sol L A w J) : Motion 4 L a b w (rhs₀ L A w) :=
  ((solution_iff h.pos h.reg h.visc).mp h).finite

lemma lin_iff (h : Sol L A w J) (ha : A₁.Reg L J) :
    Linearized L A w A₁ w₁ J ↔ Motion ∞ L a b w₁ (rhs₁ L A w A₁ w₁) := by
  refine bridge h.pos (fun hc => ?_) (fun hc he => ⟨h, ha, hc, he⟩)
    (fun g => ⟨g.cx₁, dt₁ g⟩)
  have hw := h.cx.cxRPer h.pos isCompact_Icc
  exact (h.reg.rhs (h.reg.vel hw h.pos) hc h.pos).add
    (ha.rhs (h.reg.vel₁ hw ha hc h.pos) hw h.pos) h.pos

lemma quad_iff (h : Linearized L A w A₁ w₁ J) (ha : A₂.Reg L J) :
    Quadratic L A w A₁ w₁ A₂ w₂ J ↔ Motion ∞ L a b w₂ (rhs₂ L A w A₁ w₁ A₂ w₂) := by
  refine bridge h.pos (fun hc => ?_) (fun hc he => ⟨h, ha, hc, he⟩)
    (fun g => ⟨g.cx₂, dt₂ g⟩)
  have hw := h.cx.cxRPer h.pos isCompact_Icc
  have hw₁ := h.cx₁.cxRPer h.pos isCompact_Icc
  exact (h.reg.rhs (h.reg.vel hw h.pos) hc h.pos).add
    ((h.reg₁.rhs (h.reg.vel₁ hw h.reg₁ hw₁ h.pos) hw₁ h.pos).add
      (ha.rhs (h.reg.vel₂ hw h.reg₁ hw₁ ha hc h.pos) hw h.pos) h.pos) h.pos

variable {v : Flow}

lemma lin_unique (hab : a ≤ b) (h : Linearized L A w A₁ w₁ J)
    (h' : Linearized L A w A₁ w₂ J) (hi : w₁ a = w₂ a) :
    EqOn w₁ w₂ J :=
  (setting h.toSol hab).first_unique (solution_motion h.toSol) (to_hist h.reg₁ h.pos)
    ((lin_iff h.toSol h.reg₁).mp h).finite ((lin_iff h.toSol h.reg₁).mp h').finite hi

lemma quad_unique (hab : a ≤ b) (h : Quadratic L A w A₁ w₁ A₂ w₂ J)
    (h' : Quadratic L A w A₁ w₁ A₂ v J) (hi : w₂ a = v a) :
    EqOn w₂ v J :=
  (setting h.toSol hab).second_unique (solution_motion h.toSol) (to_hist h.reg₁ h.pos)
    (h.cx₁.of_le (by decide)) (to_hist h.reg₂ h.pos)
    ((quad_iff h.toLinearized h.reg₂).mp h).finite
    ((quad_iff h.toLinearized h.reg₂).mp h').finite hi

variable [Families] {g₁ g₂ : VF}

lemma arc_family (s : ℝ) (hab : a ≤ b) (h : Sol L A w J)
    (h₁ : A₁.Reg L J) (h₂ : A₂.Reg L J)
    (hg₁ : SpatiallyPeriodic ∞ L g₁) (hg₂ : SpatiallyPeriodic ∞ L g₂) :
    ∃ S u v c, IsOpen S ∧ s ∈ S ∧ Fields J S u v c ∧
      ∀ z ∈ S,
        Quadratic L (arc s A A₁ A₂ z) (u z) (tangent s A₁ A₂ z) (v z) A₂ (c z) J ∧
        u z a = arc s (w a) g₁ g₂ z ∧ v z a = tangent s g₁ g₂ z ∧ c z a = g₂ := by
  have hs := ((solution_motion h).complete (setting h hab) rfl
    (h.cx.slice a (left_mem_Icc.mpr hab))).1
  obtain ⟨S, u, v, c, op, mem, -, hf, -, hm⟩ :=
    family (s := s) hs (to_hist h₁ h.pos) (to_hist h₂ h.pos) hg₁ hg₂
  refine ⟨S, u, v, c, op, mem, hf, fun z hz => ?_⟩
  obtain ⟨succ, b₀, b₁, b₂, hi⟩ := hm z hz
  have base := (h.reg.add (h₁.smul (z-s) h.pos) h.pos).add (h₂.smul ((z-s)^2) h.pos) h.pos
  have dir := h₁.add (h₂.smul (2*(z-s)) h.pos) h.pos
  have sol := (solution_iff h.pos base
    ⟨base.nu.cont, base.nu.bdd, succ.visc.pos, succ.visc.sector⟩).mpr b₀
  exact ⟨(quad_iff ((lin_iff sol dir).mpr b₁) h₂).mpr b₂, hi⟩

variable [SpeedTheory]

lemma through (hab : a ≤ b) (h : Sol L A w J)
    (h₁ : A₁.Reg L J) (h₂ : A₂.Reg L J)
    (hg₁ : SpatiallyPeriodic ∞ L g₁) (hg₂ : SpatiallyPeriodic ∞ L g₂) :
    ∃ v c, Quadratic L A w A₁ v A₂ c J ∧ v a = g₁ ∧ c a = g₂ := by
  obtain ⟨_, u, v, c, _, hs, _, hall⟩ := arc_family 0 hab h h₁ h₂ hg₁ hg₂
  obtain ⟨hq, hi, hi₁, hi₂⟩ := hall 0 hs
  rw [arc_self, tangent_self] at hq
  have e := h.unique hq.toSol hab (by rw [hi, arc_self])
  exact ⟨_, _, hq.congr e (eqOn_refl ..) (eqOn_refl ..), by simpa using hi₁, hi₂⟩

omit [KernelTheory] [SpeedTheory] [Families] in
lemma Fields.transfer {D : Set ℝ} {u v c : ℝ → Flow}
    {t : ℝ} {p q : ℝ → VF}
    (h : Fields I D u v c) (hD : IsOpen D) (hd : s ∈ D) (hs : s ∈ S) (ht : t ∈ I)
    (he : ∀ᶠ z in 𝓝[S] s, p z = u z t ∧ q z = v z t) :
    Derivatives p q (c s t) S s := by
  have aux {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : VF → E)
      (hc : Coeff D (fun z => T (u z t)) (fun z => T (v z t)) (fun z => T (c z t))) :
      HasDerivWithinAt (fun z => T (p z)) (T (q s)) S s ∧
      HasDerivWithinAt (fun z => T (q z)) ((2 : ℝ) • T (c s t)) S s := by
    rw [(he.self_of_nhdsWithin hs).2]
    exact ⟨(hc.der s hd).hasDerivWithinAt.congr_of_eventuallyEq_of_mem
        (he.mono fun _ e => congrArg T e.1) hs,
      (hc.der₂ s hd).hasDerivWithinAt.congr_of_eventuallyEq_of_mem
        (he.mono fun _ e => congrArg T e.2) hs⟩
  have point x := aux (· x) (h.eval hD x ht)
  have buc k := aux (toBUC k) (h.to_buc hD k ht)
  exact ⟨fun x => (point x).1, fun x => (point x).2, fun k => (buc k).1, fun k => (buc k).2⟩

theorem jetTheory : SpeedJetTheory where
  linearized_exists hab h h₁ hf := by
    obtain ⟨v, _, hq, hi, _⟩ := through hab h h₁ .zero hf .zero
    exact ⟨v, hq.toLinearized, hi⟩
  quadratic_exists hab h h₂ hf := by
    obtain ⟨_, c, hq, hi, hi₂⟩ := through hab h.toSol h.reg₁ h₂
      (h.cx₁.slice _ (left_mem_Icc.mpr hab)) hf
    exact ⟨c, hq.congr (eqOn_refl ..)
      (lin_unique hab h hq.toLinearized hi.symm) (eqOn_refl ..), hi₂⟩
  linearized_unique := lin_unique
  quadratic_unique hab := quad_unique hab
  linearized_add := lin_add
  quadratic_derivatives {a b L s S P Q R p q r} hab hs h hq hP hQ hp hq' t ht := by
    have ha := left_mem_Icc.mpr hab
    obtain ⟨D, u, v, c, hD, hd, hf, hall⟩ := arc_family s hab hq.toSol hq.reg₁ hq.reg₂
      (hq.cx₁.slice _ ha) (hq.cx₂.slice _ ha)
    have he z (hz : z ∈ S) (hz' : z ∈ D) :
        EqOn (p z) (u z) (Icc a b) ∧ EqOn (q z) (v z) (Icc a b) := by
      have hh := h z hz
      rw [hP z hz, hQ z hz] at hh
      obtain ⟨hc, hi, hi₁, -⟩ := hall z hz'
      have e := hh.unique hc.toSol hab ((hp z hz).trans hi.symm)
      exact ⟨e, lin_unique hab hh (hc.toLinearized.congr e (eqOn_refl ..))
        ((hq' z hz).trans hi₁.symm)⟩
    obtain ⟨hc, -, -, hi₂⟩ := hall s hd
    rw [arc_self, tangent_self] at hc
    obtain ⟨e, e₁⟩ := he s hs hd
    rw [quad_unique hab hq (hc.congr e e₁ (eqOn_refl ..)) hi₂.symm ht]
    refine hf.transfer hD hd hs ht ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hD.mem_nhds hd)]
      with z hz hz'
    exact ⟨(he z hz hz').1 ht, (he z hz hz').2 ht⟩

end Chamber.Paths
end Vorticity

end

end OAI.Analysis.IncompressibleFlow
