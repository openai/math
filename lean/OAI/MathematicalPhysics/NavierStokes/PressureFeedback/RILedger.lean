module

public import OAI.Analysis.AsymptoticField.Integral
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.ActiveTimeNeighborhoods
public import OAI.Analysis.AsymptoticField.MovingDomain.ZeroExtensionOnLedger
public import OAI.Analysis.AsymptoticField.SpacetimeFrames
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.MovingDomain.ColorAlgebra

/-!
# Ledger bridges on a desk

* Elementary deviator calculations.
* Spatial sheet, useful in particular for launch data.
* Paying globally for late fields billed on the active ledger.
* Ships (compact fields, filed and sky-lit). Time primitive on
  the growing workspace by extending by zero.
* Glass (fields as for ships, without support restriction).
  Basic algebra; for geometry prices see Press.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open SmoothRepresentative
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.StressInverse

open Analysis.AsymptoticField MovingDomain Set
open scoped FastCol FastMatrix Matrix Matrix.Norms.Elementwise

/-! ## Deviator -/
section Deviator
variable [Scale]

lemma deviator_add (A B : AsymptoticMatrix3) :
    deviator (A + B) = deviator A + deviator B := by
  rw [deviator, deviator, deviator, Matrix.trace_add, add_div, add_smul]
  exact add_sub_add_comm ..

lemma deviator_smul (a : 𝓡) (A : AsymptoticMatrix3) :
    deviator (a • A) = a • deviator A := by
  rw [deviator, deviator, Matrix.trace_smul, smul_eq_mul, mul_div_assoc,
    mul_smul, smul_sub]

def deviatorCLM : AsymptoticMatrix3 →L[𝓡] AsymptoticMatrix3 :=
  LinearMap.toContinuousLinearMap
    { toFun := deviator, map_add' := deviator_add, map_smul' := deviator_smul }

lemma deviator_zero : deviator (0 : AsymptoticMatrix3) = 0 := map_zero deviatorCLM

lemma deviator_sub (A B : AsymptoticMatrix3) :
    deviator (A - B) = deviator A - deviator B := map_sub deviatorCLM ..

lemma deviator_one : deviator (1 : AsymptoticMatrix3) = 0 := by
  rw [deviator]
  norm_num

lemma trace_deviator (A : AsymptoticMatrix3) : (deviator A).trace = 0 := by
  rw [deviator, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul,
    div_mul_cancel₀ _ (by norm_num : (3 : 𝓡) ≠ 0), sub_self]

lemma deviator_symm {A : AsymptoticMatrix3} (h : A.IsSymm) : (deviator A).IsSymm :=
  h.sub (Matrix.isSymm_one.smul _)

lemma norm_deviator_le (A : AsymptoticMatrix3) : ‖deviator A‖ ≤ ‖A‖ := by
  rw [deviator, sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le le_rfl ?_)
  rw [norm_neg, norm_smul, norm_one, mul_one, norm_div,
    show ‖(3 : 𝓡)‖ = 1 by norm_num, div_one]
  exact norm_trace_ultra A

lemma norm_deviatorCLM_le : deviatorCLM.opNorm ≤ 1 :=
  deviatorCLM.opNorm_le_bound zero_le_one fun A =>
    (norm_deviator_le A).trans (one_mul _).symm.le

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {f : X → AsymptoticMatrix3}

lemma _root_.OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Asymptotic.RegOn.deviator
    {S : Set X} (hf : RegularOn f S) :
    RegularOn (deviator ∘ f) S :=
  hf.clm deviatorCLM

lemma _root_.OAI.MathematicalPhysics.NavierStokes.PressureFeedback.MovingDomain.Loan.deviator
    {S : MovingDomain.Sheet X} {a} (hf : MovingDomain.LineExtensionBound S f a) :
    MovingDomain.LineExtensionBound S (deviator ∘ f) a :=
  (hf.clm deviatorCLM).mono (mul_le_of_le_one_left hf.nonneg norm_deviatorCLM_le)

end Deviator

section

variable [Scale]
  {E : Type} {E₀ : ℕ → Type} [Model E E₀]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E]

section Space

lemma space_ok (H Z) : (space H Z).OK :=
  MovingDomain.plate_ok_cap (cap_linear H Z) fun _ _ _ _ => mem_univ _

variable [ModelVectorSpace E E₀] [FiniteDimensional 𝓡 E]
  {f : AsymptoticVector3 → E} {H Z C : ℝ}

lemma space_regular (hf : MovingDomain.LineExtensionBound (space H Z) f C) : Regular f :=
  hf.reg (space_ok H Z)

lemma space_dirDerivWithin (hf : MovingDomain.LineExtensionBound (space H Z) f C)
    (v : AsymptoticVector3) :
    MovingDomain.LineExtensionBound (space H Z) (dirDerivWithin univ v f) (C * ‖cap H Z v‖) :=
  hf.dirDerivWithin_cap (space_ok H Z) (cap_linear H Z) v

lemma lineExtensionBound_space (hf : Regular f) (hb : ∀ x, JetBound {v | ‖cap H Z v‖ ≤ 1} f x C) :
    MovingDomain.LineExtensionBound (space H Z) f C :=
  MovingDomain.lineExtensionBound_plate_of_cjet (space_ok H Z)
    (MovingDomain.cap_dilates (cap_linear H Z))
    (hb 0).nonneg hf (fun x _ => (hb x).mono_set fun v hv => show ‖cap H Z v‖ ≤ 1 from le_of_lt hv)

lemma space_improve (hf : MovingDomain.HasLineExtensionBound (space H Z) f) (hb : ∀ x, ‖f x‖ ≤ C) :
    MovingDomain.LineExtensionBound (space H Z) f C :=
  hf.improve_plate (space_ok H Z) (MovingDomain.cap_dilates (cap_linear H Z))
    ((norm_nonneg _).trans (hb 0)) (fun x _ => hb x)

end Space

namespace ProbeBudget
variable [Params] {d : ProbeBudget} {C : ℝ} {t : 𝓡} {q : ST}

namespace Climate
variable (h : d.Climate)
include h

lemma sheet : d.L.sheet.OK := h.ok.sheet

section Late
variable [HarmonicTransfer.FarApart] [ModelVectorSpace E E₀] {f : ST → E}

/-- To pay for a late field, it suffices to pay on active times. -/
lemma lineExtensionBound_of_active (hf : MovingDomain.LineExtensionBound d.daybook f C)
    (he : ∀ q ∈ d.D, q.1 ∉ d.late → f q = 0) :
    MovingDomain.LineExtensionBound d.L f C := by
  have hn : NearlyInternalOn f d.D := by
    -- The gap between active and late supplies an overlapping cover.
    refine niOn_of_pull_cover₂ NearlyInternalOn.id.fst
      (openRep_after d.act) (OpenRep.Iio d.act) ?_ ?_ ?_
    · exact fun _ _ => (le_or_gt _ _).imp_left fun h => .inl h
    · exact hf.ni.mono fun _ hp => ⟨hp.1, hp.2, mem_univ _⟩
    · exact (NearlyInternalOn.const 0).congr fun _ hp => he _ hp.1 (before_act (le_of_lt hp.2))
  refine hf.fill_of_ni h.daybook_ok (S := d.D) h.ok ?_ hn
  intro p hp hf
  have : p.1 ∈ d.late := not_not.mp fun ht => hf (he _ hp ht)
  exact ⟨hp, late_active this, mem_univ _⟩

end Late

section Sky
omit [Model E E₀]
variable {f g : ST → E}

lemma starry_congr (hf : d.Starry f) (he : EqOn g f d.D) : d.Starry g :=
  fun s hs => (hf s hs).congr (h.epoch.stable hs) (he.mono (h.fit hs).sub)

lemma starry_zero (he : ∀ q ∈ d.D, q.1 ≤ d.pier → f q = 0) : d.Starry f :=
  fun _ hs => (Lit.const 0).congr (h.epoch.stable hs) fun _ hq =>
    he _ ((h.fit hs).sub hq) (h.sky_time hs hq.1)

lemma starry_late [HarmonicTransfer.FarApart]
    (he : ∀ q ∈ d.D, q.1 ∉ d.active → f q = 0) : d.Starry f :=
  h.starry_zero fun _ hq ht => he _ hq (h.early ht)

/-- The sky over all space sees the zero extension. -/
lemma lit_over (hf : d.Starry f) {s} (hs : s ∈ d.stars) :
    Lit (s.over univ) (d.D.indicator f) := by
  refine (hf s hs).extend_zero (h.epoch.stable hs) ?_ ?_
  · exact fun _ hp => indicator_of_mem ((h.fit hs).sub hp) _
  · exact fun p hp => indicator_of_notMem
      (fun (hq : p ∈ d.D) => hp.2 ((h.sky_eq hs hp.1).le hq)) _

end Sky

end Climate

section Primitive

/-- Compact field within main marker; filed and illuminated. -/
structure Ship (d : ProbeBudget) (f : ST → E) : Prop where
  filed : MovingDomain.HasLineExtensionBound d.L f
  lit : d.Starry f
  inside : MovingDomain.Inside d.D d.K f

/-- Time primitive of a spatially compact field. -/
def integral (d : ProbeBudget) (a : 𝓡) (f : ST → E) (q : ST) :=
  intervalIntegral a q.1 fun s => d.D.indicator f (s, q.2)

/-- Admissible anchor; in K only launch because of the
workspace expansion and color tests. -/
structure Anchor (d : ProbeBudget) (a : 𝓡) : Prop where
  time : a ∈ d.U
  start : a = d.launch ∨ d.tier ≠ .K

lemma Climate.launch (h : d.Climate) : d.Anchor d.launch :=
  ⟨h.timing.start, .inl rfl⟩

variable {f g : ST → E} {a : 𝓡}

lemma Ship.congr (hf : d.Ship f) (h : d.Climate) (he : EqOn g f d.D) : d.Ship g :=
  ⟨hf.filed.congr he, h.starry_congr hf.lit he, hf.inside.congr he⟩

lemma Anchor.K_mono (ha : d.Anchor a) (h : d.Climate)
    (ht : t ∈ d.U) {s} (hs : s ∈ uIcc a t) :
    MovingDomain.fibre d.K s ⊆ MovingDomain.fibre d.K t := by
  rcases ha.start with rfl | hn
  · exact (h.layout.increase t ht s hs).2
  exact (h.fiber_K hn (h.timing.ord.uIcc_subset ha.time ht hs)).le.trans (h.fiber_K hn ht).ge

variable [ModelVectorSpace E E₀]

omit [Params] in
lemma integral_start (x) : d.integral a f (a, x) = 0 := intervalIntegral_same _ _

lemma Climate.integral_inside (h : d.Climate) (hi : MovingDomain.Inside d.D d.K f) (ha : d.Anchor a) :
    MovingDomain.Inside d.D d.K (d.integral a f) := by
  intro q hq hne
  by_contra hout
  apply hne
  apply intervalIntegral_eq_zero_of_uIcc
  intro s hs
  exact hi.indicator.eq_zero (mem_univ _) fun hk => hout (ha.K_mono h (h.time hq) hs hk)

lemma Climate.integral_reg (h : d.Climate) (ha : d.Anchor a)
    (hr : RegularOn f d.D) (hi : MovingDomain.Inside d.D d.K f) :
    RegularOn (d.integral a f) d.D ∧
      ∀ p ∈ d.D, HasDerivAt (fun t => d.integral a f (t, p.2)) (f p) p.1 := by
  have ho := h.open_U.isOpen.prod (isOpen_univ (X := AsymptoticVector3))
  have star := TimeStar.prod h.timing.ord ha.time (univ : Set AsymptoticVector3)
  have hz := h.layout.inlage.reg_indicator hr hi
  have sub := h.layout.inlage.world
  have reg := hz.timePrimitive ho star
  refine ⟨reg.mono sub, fun p hp => ?_⟩
  rw [← indicator_of_mem hp f, ← MovingDomain.dot_primitive ho star hz (sub hp)]
  exact (reg.regAt (ho.mem_nhds (sub hp))).hasDerivAt_dot

variable [FiniteDimensional 𝓡 E]

lemma Ship.reg (hf : d.Ship f) (h : d.Climate) : RegularOn f d.D := hf.filed.reg h.sheet

lemma Ship.blank (hf : d.Ship f) (h : d.Climate) :
    MovingDomain.HasLineExtensionBound d.L.blank (d.D.indicator f) :=
  hf.filed.blank_indicator h.ok h.layout.inlage hf.inside

lemma Ship.trace_ni (hf : d.Ship f) (h : d.Climate) (x) :
    NearlyInternalOn (fun t => d.D.indicator f (t, x)) d.U :=
  (hf.blank h).ni.comp (f := fun t => (t, x)) (by fun_prop) fun _ ht => ⟨ht, mem_univ _⟩

lemma Ship.integral_norm [HarmonicTransfer.FarApart] (hf : d.Ship f) (h : d.Climate)
    (ha : a ∈ d.U) (hq : q.1 ∈ d.U) (hc : 0 ≤ C)
    (hb : ∀ s ∈ uIcc a q.1, (s, q.2) ∈ d.D → ‖f (s, q.2)‖ ≤ C) :
    ‖d.integral a f q‖ ≤ C := by
  refine (norm_intervalIntegral_le ((hf.trace_ni h _).mono (h.timing.ord.uIcc_subset ha hq)) ?_).trans
    (mul_le_of_le_one_left hc (h.timing.norm_sub hq ha))
  intro s hs
  by_cases hp : (s, q.2) ∈ d.D
  · rw [indicator_of_mem hp]; exact hb s hs hp
  · rwa [indicator_of_notMem hp, norm_zero]

variable [EpochAPI]

lemma Ship.integral (hf : d.Ship f) (h : d.Climate) (ha : d.Anchor a) :
    d.Ship (d.integral a f) := by
  let stars := Sky.over univ '' d.stars
  have epoch : Epoch d.L.blank d.launch d.pier stars :=
    h.epoch.resize univ fun _ _ _ _ => mem_univ _
  have lit : ∀ s ∈ stars, Lit s (d.D.indicator f) := by
    rintro _ ⟨s, hs, rfl⟩
    exact h.lit_over hf.lit hs
  have legal : a = d.launch ∨ ∀ s ∈ stars, s.color.gate ≤ a := by
    refine ha.start.imp_right ?_
    rintro hn _ ⟨s, hs, -⟩
    exact ((h.no_sky hn).le hs).elim
  obtain ⟨he, hc⟩ := epoch.prim (hf.blank h) lit ha.time legal
  refine ⟨he.restrict h.ok.blank_sub, ?_, h.integral_inside hf.inside ha⟩
  intro s hs x _ u hu
  exact hc (s.over univ) (mem_image_of_mem _ hs) (mem_univ x) hu

omit [EpochAPI] in
lemma Ship.dot_integral (hf : d.Ship f) (h : d.Climate) (ha : d.Anchor a) :
    EqOn (MovingDomain.dot (d.integral a f)) f d.D := by
  have step := h.integral_reg ha (hf.reg h) hf.inside
  intro p hp
  exact ((step.1.regAt (h.op.isOpen.mem_nhds hp)).hasDerivAt_dot).unique (step.2 p hp)

lemma Ship.integral_day [HarmonicTransfer.FarApart] (hf : d.Ship f) (h : d.Climate) (ha : d.Anchor a)
    (ht : t ∈ d.U) (hd : MovingDomain.LineExtensionBound (d.L.day t) f C)
    (hb : ∀ q ∈ (d.L.day t).dom, ∀ s ∈ uIcc a q.1, (s, q.2) ∈ d.D → ‖f (s, q.2)‖ ≤ C) :
    MovingDomain.LineExtensionBound (d.L.day t) (d.integral a f) C :=
  ((hf.integral h ha).filed.day _).day_of_dot h.ok ht
    (hd.congr fun _ hq => hf.dot_integral h ha hq.1)
    (fun q hq => hf.integral_norm h ha.time (h.time hq.1) hd.nonneg (hb q hq))
    (mul_le_of_le_one_left hd.nonneg (show d.clock.span t ≤ 1 from
      (h.span ht).trans (by ratify d.tier [])))

end Primitive

end ProbeBudget

end

/-! ## Sky-lit fields -/

namespace ProbeBudget
variable [Scale] [Params] {d : ProbeBudget}
  {E : Type} {E₀ : ℕ → Type} [Model E E₀]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E]
  {f g : ST → E} {a : ST → 𝓡} {u : Vec} {M : ST → AsymptoticMatrix3}

structure Glass (d : ProbeBudget) (f : ST → E) : Prop where
  filed : MovingDomain.HasLineExtensionBound d.L f
  lit : d.Starry f

lemma Glass.congr (hf : d.Glass f) (c : d.Climate) (he : EqOn g f d.D) : d.Glass g :=
  ⟨hf.filed.congr he, c.starry_congr hf.lit he⟩

lemma Glass.ship (hf : d.Glass f) (hi : MovingDomain.Inside d.D d.K f) : d.Ship f :=
  ⟨hf.filed, hf.lit, hi⟩

lemma Ship.glass (hf : d.Ship f) : d.Glass f := ⟨hf.filed, hf.lit⟩

lemma Glass.const (x : E) : d.Glass (fun _ => x) :=
  ⟨(LineExtensionBound.const _ x).filed, fun _ _ => Lit.const x⟩

lemma Ship.zero : d.Ship (fun _ => (0 : E)) :=
  (Glass.const 0).ship .zero

/-- loan with unspecified cost. -/
lemma Glass.loan (hf : d.Glass f) :
    MovingDomain.LineExtensionBound d.L f (MovingDomain.quote d.L f) :=
  hf.filed.loan

variable [ModelVectorSpace E E₀]

lemma Glass.neg (h : d.Glass f) : d.Glass (fun p => -f p) :=
  ⟨h.loan.neg.filed, fun _ hs => (h.lit _ hs).neg⟩

lemma Ship.neg (h : d.Ship f) : d.Ship (fun p => -f p) :=
  h.glass.neg.ship h.inside.neg

lemma Glass.add (h : d.Glass f) (k : d.Glass g) : d.Glass (fun p => f p + g p) :=
  ⟨(h.loan.add k.loan).filed, fun _ hs => (h.lit _ hs).add (k.lit _ hs)⟩

lemma Ship.add (h : d.Ship f) (k : d.Ship g) : d.Ship (fun p => f p + g p) :=
  (h.glass.add k.glass).ship (h.inside.add k.inside)

lemma Glass.sub (h : d.Glass f) (k : d.Glass g) : d.Glass (fun p => f p - g p) :=
  ⟨(h.loan.sub k.loan).filed, fun _ hs => (h.lit _ hs).sub (k.lit _ hs)⟩

lemma Ship.sub (h : d.Ship f) (k : d.Ship g) : d.Ship (fun p => f p - g p) :=
  (h.glass.sub k.glass).ship (h.inside.sub k.inside)

lemma Glass.smul (h : d.Glass a) (k : d.Glass f) : d.Glass (fun p => a p • f p) :=
  ⟨(h.loan.smul k.loan).filed, fun _ hs => (h.lit _ hs).smul (k.lit _ hs)⟩

lemma Glass.mulVec (h : d.Glass M) (k : d.Glass u) : d.Glass (fun p => M p *ᵥ u p) :=
  ⟨(h.loan.mulVec k.loan).filed, fun _ hs => (h.lit _ hs).mulVec (k.lit _ hs)⟩

lemma Glass.transpose (h : d.Glass M) : d.Glass (fun p => (M p)ᵀ) :=
  ⟨h.loan.transpose.filed, fun _ hs => (h.lit _ hs).transpose⟩

lemma Glass.smul_ship (h : d.Glass a) (k : d.Ship f) : d.Ship (fun p => a p • f p) :=
  (h.smul k.glass).ship (k.inside.smul _)

lemma Glass.mulVec_ship (h : d.Glass M) (k : d.Ship u) : d.Ship (fun p => M p *ᵥ u p) :=
  (h.mulVec k.glass).ship (k.inside.of_imp fun _ _ hp => by rw [hp, Matrix.mulVec_zero])

lemma Ship.mulVec_glass (h : d.Ship M) (k : d.Glass u) : d.Ship (fun p => M p *ᵥ u p) :=
  (h.glass.mulVec k).ship (h.inside.of_imp fun _ _ hp => by rw [hp, Matrix.zero_mulVec])

lemma Glass.row (h : d.Glass M) (i) : d.Glass (fun p => M p i) :=
  ⟨(h.loan.rowApply i).filed, fun _ hs => (h.lit _ hs).rowApply i⟩

variable [FiniteDimensional 𝓡 E]

lemma Glass.reg (h : d.Glass f) (c : d.Climate) : RegularOn f d.D := h.filed.reg c.sheet

end ProbeBudget

end PressureFeedback.StressInverse

end

end OAI.MathematicalPhysics.NavierStokes
