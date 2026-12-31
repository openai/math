module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RILedger
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.Receipt


open OAI.Analysis.AsymptoticField SeparatedParameters
open SpatialIntegral
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.StressInverse

open Analysis.AsymptoticField MovingDomain Set
open scoped FastCol FastMatrix Matrix Matrix.Norms.Elementwise

/-! ## Streaming

Intermediate negative-price currency at the heart of right inversion.
A stream consists of a raw remainder and horizontal reservoirs. In
K-tier the horizontal directions are fixed by the late anchor: we use
these **throughout**, since the reservoirs are supported late anyway.
In P-tier the horizontal reservoir terms are actually zero (we can
pay for one horizontal derivative already at rough reduction).

The use of conservative form `spill` will be important both to derive
streams from stress, and to use their structure in kernel testing.
-/

section Stream

/-- Intermediate rates: a bounded (!) number of separated priorities
above the geometry price but below diagnosis price. E.g. stages 1 to
99 fit even under the template-ink price. -/
abbrev Tier.rate [Params] (s : Tier) (i : ℚ) :=
  s.fee (307 + i / 100) (338 + i / 100) (541 + i / 100)

abbrev Horiz := {i : Fin 3 // i ≠ 2}

variable [Scale] [Params]

namespace ProbeBudget
variable (d : ProbeBudget)

/-- Allowance stretch (only through deep E tier). -/
def stretch (t : 𝓡) := if d.tier = .E then d.depth t else 1

/-- Label divergence along the anchor axis. -/
def spill {E : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    (i : Horiz) (f : ST → E) (p : ST) : E :=
  d.anchored i f p + (MovingDomain.frame (d.axis i) p).trace • f p

/-- Horizontal reservoir. -/
structure Well (r : Vec) (C : ℝ) : Prop extends d.Ship r where
  day : ∀ t ∈ d.U, MovingDomain.LineExtensionBound (d.L.day t) r (d.stretch t * C)
  late : d.tier ≠ .E → MovingDomain.Inside d.D d.roof r
  zero : d.tier = .P → EqOn r 0 d.D

/-- Streaming currency with circle weight test through the pier.
Used with a separate `Alpha` (not folded into this budget). -/
structure Stream (X : 𝓡) (f : Vec) (C : ℝ) : Prop extends d.Ship f where
  spill : ∃ r : Horiz → Vec,
    (∀ i, d.Well (r i) C) ∧ d.Raw (f - ∑ i, d.spill i (r i)) C
  weighted : d.tier = .E → ∀ p ∈ d.D, p.1 ≤ d.pier →
    ‖f p - X • MovingDomain.sdivY d.Y d.circleS p‖ ≤
      (weight * d.tier.H / (d.depth p.1) ^ 3) * C

/-! ### Zeros and streams without reservoirs -/

variable {d}

section
omit [Params]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E]

private lemma anchored_zero (d : ProbeBudget) (i) : d.anchored i (0 : ST → E) = 0 :=
  funext fun _ => dirDerivWithin_const _ _

private lemma spill_zero (d : ProbeBudget) (i) : d.spill i (0 : ST → E) = 0 := by
  funext p
  rw [spill, anchored_zero, Pi.zero_apply, smul_zero, add_zero]

end

lemma slow_zero (d : ProbeBudget) : d.Slow 0 where
  loan := (LineExtensionBound.zero _).mono (Real.exp_pos _).le
  paid := (LineExtensionBound.zero _).mono (Real.exp_pos _).le
  dot := by
    have h : MovingDomain.dot (0 : Stress) = 0 := funext fun _ => dirDerivWithin_const _ _
    rw [h]
    exact (LineExtensionBound.zero _).mono
      (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  inside := Inside.zero
  symm _ _ := Matrix.isSymm_zero
  trace _ _ := Matrix.trace_zero _ _
  anchor _ i := by
    rw [anchored_zero]
    exact (LineExtensionBound.zero _).mono
      (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)

namespace Climate

variable (h : d.Climate) {f : Vec} {C : ℝ}
include h

lemma stretch_lo {t} (ht : t ∈ d.U) : 1 ≤ d.stretch t := by
  unfold stretch
  split
  · exact (h.depth ‹_›).lo _ ht
  · exact le_rfl

private lemma well_zero (hc : 0 ≤ C) : d.Well 0 C where
  filed := (LineExtensionBound.zero _).filed
  lit := h.starry_zero fun _ _ _ => rfl
  inside := Inside.zero
  day _ ht := (LineExtensionBound.zero _).mono
    (mul_nonneg ((h.stretch_lo ht).trans' zero_le_one) hc)
  late _ := Inside.zero
  zero _ := eqOn_refl _ _

variable [HarmonicTransfer.FarApart]

/-- No horizontal representation is needed for a raw field; in E
its early allowance pays the weighted test. -/
lemma stream_raw (hf : d.Raw f C) : d.Stream 0 f C where
  filed := hf.loan.filed
  lit := hf.lit
  inside := hf.inside
  spill := ⟨fun _ => 0, fun _ => h.well_zero hf.loan.nonneg,
    by simpa only [spill_zero, Finset.sum_const_zero, sub_zero] using hf⟩
  weighted he p hp ht := by
    rw [zero_smul, sub_zero]
    have ha := h.time hp
    have hl : p.1 ∉ d.late :=
      fun hm => ht.not_gt (h.timing.pier_active (late_active hm))
    refine ((hf.early _ ha hl).bound (h.ok.day_mem hp)).trans
      (mul_le_mul_of_nonneg_right ?_ hf.loan.nonneg)
    have hg := h.depth he
    ratify he [hg.lo _ ha, hg.hi _ ha]

lemma raw_late (hf : MovingDomain.LineExtensionBound d.L f C)
    (hi : MovingDomain.Inside d.D d.roof f) : d.Raw f C where
  loan := hf
  inside := hi.weaken inter_subset_left
  lit := h.starry_late fun _ hp hn => hi.eq_zero hp fun hm => hn (late_active hm.2.1)
  early _ ht hn :=
    ((LineExtensionBound.zero _).mono
      (mul_nonneg (inv_nonneg.mpr (Real.exp_pos _).le) hf.nonneg)).congr
      fun _ hp => hi.eq_zero hp.1 fun hm => hn ((h.timing.same_late ht hp.2).mp hm.2.1)

end Climate
end ProbeBudget

end Stream

/-! ## Postage

Bills through a first derivative, with surcharge. Including germ
regularity reduces
instance requirements for generic operations and doesn't require us
to carry ledger validity in the statements.
-/

variable [Scale]

/-- Bill through actual derivative in direction `v`, at a possible
extra rate `r`. The derivative direction doesn't incorporate clock
scaling. Using `max r 0` avoids sign conditions in default rules
such as billing constants. -/
structure Post
    {X Y : Type} {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    (S : MovingDomain.Sheet X) (v : X) (r : ℝ) (f : X → Y) (A : ℝ) : Prop where
  loan : MovingDomain.LineExtensionBound S f A
  dot : MovingDomain.LineExtensionBound S (dirDerivWithin univ v f) (max r 0 * A)
  germ : ∀ {x}, x ∈ S.dom → RegularAt f x

namespace Post

variable {X Y : Type} {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  {S : MovingDomain.Sheet X} {v : X} {r A B : ℝ} {f g : X → Y} {x : X}

lemma cdAt (hf : Post S v r f A) (hx : x ∈ S.dom) :
    HasRegularDerivAlongAt x v f (dirDerivWithin univ v f x) := (hf.germ hx).cdat _

lemma via {df : X → Y}
    (hf : MovingDomain.LineExtensionBound S f A)
      (hd : MovingDomain.LineExtensionBound S df (max r 0 * A))
    (he : ∀ x ∈ S.dom, HasRegularDerivAlongAt x v f (df x)) :
    Post S v r f A :=
  ⟨hf, hd.congr fun x hx => (he x hx).eqn, fun hx => (he _ hx).reg⟩

lemma mono (hf : Post S v r f A) (h : A ≤ B) : Post S v r f B :=
  ⟨hf.loan.mono h,
    hf.dot.mono (mul_le_mul_of_nonneg_left h (le_max_right ..)), hf.germ⟩

lemma rate {s} (hf : Post S v r f A) (h : r ≤ s) : Post S v s f A :=
  ⟨hf.loan, hf.dot.mono
    (mul_le_mul_of_nonneg_right (max_le_max_right _ h) hf.loan.nonneg), hf.germ⟩

open Filter Topology

lemma congr (hf : Post S v r f A) (ho : IsOpen S.dom) (he : EqOn g f S.dom) :
    Post S v r g A := by
  refine via (hf.loan.congr he) hf.dot fun x hx => ?_
  have h : g =ᶠ[𝓝 x] f := (ho.eventually_mem hx).mono he
  exact ⟨(hf.germ hx).congr h, cds_congr_nhds h [_]⟩

lemma restrict {T : MovingDomain.Sheet X} (hf : Post S v r f A) (h : T.Sub S) :
    Post T v r f A :=
  ⟨hf.loan.restrict h, hf.dot.restrict h, fun hx => hf.germ (h.dom hx)⟩

section Comp
variable {U : Type} {U₀ : ℕ → Type} [Model U U₀]
  [NormedAddCommGroup U] [NormedSpace 𝓡 U]

lemma comp (hf : Post S v r f A)
    {T : MovingDomain.Sheet U} {u : U} {g : U → X} (hg : T.Maps S g)
    (hc : ∀ x ∈ T.dom, HasRegularDerivAlongAt x u g v) :
    Post T u r (fun x => f (g x)) A :=
  via (hf.loan.comp hg) (hf.dot.comp hg) fun x hx =>
    (hf.cdAt (hg.maps hx)).comp (hc x hx)

end Comp

section
variable [ModelVectorSpace X X₀] [ModelVectorSpace Y Y₀] [FiniteDimensional 𝓡 X]
  [FiniteDimensional 𝓡 Y]

lemma make (hs : S.OK) (hf : MovingDomain.LineExtensionBound S f A)
    (hd : MovingDomain.LineExtensionBound S (dirDerivWithin univ v f) (r * A)) :
    Post S v r f A :=
  ⟨hf, hd.mono (mul_le_mul_of_nonneg_right (le_max_left ..) hf.nonneg),
    fun hx => (hf.reg hs).regAt (hs.open_dom.mem_nhds hx)⟩

end

lemma nonneg (hf : Post S v r f A) : 0 ≤ A := hf.loan.nonneg

lemma one_dot (hf : Post S v 1 f A) :
    MovingDomain.LineExtensionBound S (dirDerivWithin univ v f) A := by
  simpa using hf.dot

lemma const (y : Y) : Post S v r (fun _ => y) ‖y‖ :=
  via (LineExtensionBound.const ..)
    ((LineExtensionBound.zero S).mono (mul_nonneg (le_max_right ..) (norm_nonneg _)))
    fun _ _ => HasRegularDerivAlongAt.const _

lemma zero : Post S v r (0 : X → Y) 0 :=
  norm_zero (E := Y) ▸ const _

section
variable [ModelVectorSpace Y Y₀]

lemma neg (hf : Post S v r f A) : Post S v r (fun x => -f x) A :=
  via hf.loan.neg hf.dot.neg fun _ hx => (hf.cdAt hx).neg

lemma add_same (hf : Post S v r f A) (hg : Post S v r g A) :
    Post S v r (fun x => f x + g x) A :=
  via (hf.loan.add_same hg.loan) (hf.dot.add_same hg.dot) fun _ hx =>
    (hf.cdAt hx).add (hg.cdAt hx)

lemma add (hf : Post S v r f A) (hg : Post S v r g B) :
    Post S v r (fun x => f x + g x) (max A B) :=
  (hf.mono (le_max_left ..)).add_same (hg.mono (le_max_right ..))

lemma sub (hf : Post S v r f A) (hg : Post S v r g B) :
    Post S v r (fun x => f x - g x) (max A B) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

lemma smul {a : X → 𝓡} (ha : Post S v r a A) (hf : Post S v r f B) :
    Post S v r (fun x => a x • f x) (A * B) :=
  via (ha.loan.smul hf.loan)
    (((ha.dot.smul hf.loan).add (ha.loan.smul hf.dot)).mono
      (max_le (mul_assoc ..).le (mul_left_comm ..).le))
    (fun _ hx => (ha.cdAt hx).smul (hf.cdAt hx))

lemma mul {a b : X → 𝓡} (ha : Post S v r a A) (hb : Post S v r b B) :
    Post S v r (fun x => a x * b x) (A * B) :=
  ha.smul hb

lemma sum {ι : Type} {f : ι → X → Y} {s : Finset ι}
    (ha : 0 ≤ A) (hf : ∀ i ∈ s, Post S v r (f i) A) :
    Post S v r (fun x => ∑ i ∈ s, f i x) A := by
  simpa only [← Finset.sum_apply] using
    Finset.sum_induction f (Post S v r · A) (fun _ _ => add_same) (zero.mono ha) hf

variable {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀] [NormedAddCommGroup Z]
  [NormedSpace 𝓡 Z] [ModelVectorSpace Z Z₀]

lemma clm [FiniteDimensional 𝓡 Y] (hf : Post S v r f A) (L : Y →L[𝓡] Z) :
    Post S v r (fun x => L (f x)) (‖L‖ * A) :=
  via (hf.loan.clm L) ((hf.dot.clm L).mono (mul_left_comm ..).le)
    fun _ hx => (hf.cdAt hx).clm L

end

section
variable {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀] [NormedAddCommGroup Z]
  [NormedSpace 𝓡 Z]

lemma prod {g : X → Z} (hf : Post S v r f A) (hg : Post S v r g B) :
    Post S v r (fun x => (f x, g x)) (max A B) :=
  via (hf.loan.prod hg.loan)
    ((hf.dot.prod hg.dot).mono (max_le
      (mul_le_mul_of_nonneg_left (le_max_left ..) (le_max_right ..))
      (mul_le_mul_of_nonneg_left (le_max_right ..) (le_max_right ..))))
    fun _ hx => (hf.cdAt hx).prod (hg.cdAt hx)

end

variable {m n l : Type} [Fintype m] [Fintype n] [Fintype l]

lemma pi {f : m → X → Y} (ha : 0 ≤ A) (hf : ∀ i, Post S v r (f i) A) :
    Post S v r (fun x i => f i x) A :=
  via (LineExtensionBound.pi ha fun i => (hf i).loan)
    (LineExtensionBound.pi (mul_nonneg (le_max_right ..) ha) fun i => (hf i).dot)
    fun _ hx => HasRegularDerivAlongAt.pi (fun i => (hf i).cdAt hx)

lemma matrix_of {f : X → m → n → Y} (hf : Post S v r f A) :
    Post S v r (fun x => Matrix.of (f x)) A := hf

section
variable [ModelVectorSpace Y Y₀] [FiniteDimensional 𝓡 Y]

lemma apply {f : X → m → Y} (hf : Post S v r f A) (i : m) :
    Post S v r (fun x => f x i) A :=
  via (hf.loan.apply i) (hf.dot.apply i) fun _ hx => (hf.cdAt hx).apply i

variable {f : X → Matrix m n Y}

lemma rowApply (hf : Post S v r f A) (i) : Post S v r (fun x => f x i) A :=
  apply (f := fun x z => f x z) hf i

lemma entry (hf : Post S v r f A) (i j) : Post S v r (fun x => f x i j) A :=
  (hf.rowApply i).apply j

lemma transpose (hf : Post S v r f A) : Post S v r (fun x => (f x)ᵀ) A :=
  (pi hf.nonneg fun j => pi hf.nonneg fun i => hf.entry i j).matrix_of

end

lemma dotProduct {f g : X → m → 𝓡} (hf : Post S v r f A) (hg : Post S v r g B) :
    Post S v r (fun x => f x ⬝ᵥ g x) (A * B) :=
  sum (mul_nonneg hf.nonneg hg.nonneg) fun i _ => (hf.apply i).mul (hg.apply i)

lemma mulVec {f : X → Matrix m n 𝓡} {g : X → n → 𝓡}
    (hf : Post S v r f A) (hg : Post S v r g B) :
    Post S v r (fun x => f x *ᵥ g x) (A * B) :=
  pi (mul_nonneg hf.nonneg hg.nonneg) fun i => (hf.rowApply i).dotProduct hg

lemma matMul {f : X → Matrix m n 𝓡} {g : X → Matrix n l 𝓡}
    (hf : Post S v r f A) (hg : Post S v r g B) :
    Post S v r (fun x => f x * g x) (A * B) :=
  have h := mul_nonneg hf.nonneg hg.nonneg
  (pi h fun i => pi h fun j =>
    (hf.rowApply i).dotProduct (hg.transpose.rowApply j)).matrix_of

lemma vecMulVec {f : X → m → 𝓡} {g : X → n → 𝓡}
    (hf : Post S v r f A) (hg : Post S v r g B) :
    Post S v r (fun x => Matrix.vecMulVec (f x) (g x)) (A * B) :=
  have h := mul_nonneg hf.nonneg hg.nonneg
  (pi h fun i => pi h fun j => (hf.apply i).mul (hg.apply j)).matrix_of

lemma trace {f : X → Matrix m m 𝓡} (hf : Post S v r f A) :
    Post S v r (fun x => (f x).trace) A :=
  sum hf.nonneg fun i _ => hf.entry i i

end Post

/-! ## The late yard and bills turned in there -/

variable [Params]

namespace Tier

/-- Rate allowed on late-force derivatives. -/
abbrev flick (s : Tier) := s.fee 315 344 549

/-- Intermediate price of late residual: above re-pin. -/
abbrev closing (s : Tier) := s.fee 310.75 341.25 545.5

end Tier

namespace ProbeBudget

variable (d : ProbeBudget)

/-- Workspace on active days (product form). -/
abbrev yard := d.days ×ˢ d.omega

/-- Active clock. -/
abbrev sundial := d.clock.restrict d.days

/-- A ledger over the late yard, with cap argument. -/
def press (k : 𝓡 → AsymptoticVector3 → AsymptoticVector3) : MovingDomain.Ledger AsymptoticVector3 :=
  { clock := d.sundial, cap := k, dom := d.yard }

/-- Active ledger in product form. -/
abbrev journal := d.press d.L.cap

/-- Paid ledger in product form. -/
abbrev magazine := d.press d.paid.cap

def total {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
    [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] (f : ST → Y) (t : 𝓡) :=
  spaceIntegral (d.omega.indicator (MovingDomain.freeze f t))

/-- A late residual in core. The negative representation uses physical
stress, with one derivative paid at extra rate on that representation
only (not on the divergence). The force bound itself is important to
ultimately deliver a smoother command in late-anchor coordinates. -/
structure Letter (core : Set AsymptoticVector3) (m : Vec) (C : ℝ) : Prop where
  loan : MovingDomain.LineExtensionBound d.journal m (d.tier.H * C)
  inside : MovingDomain.Inside d.yard (d.late ×ˢ core) m
  weak : ∃ n : Vec, ∃ r : Stress,
    EqOn m (n + MovingDomain.sdivY d.Y r) d.yard ∧
    Post d.journal (1, 0) d.tier.flick n C ∧
    Post d.journal (1, 0) d.tier.flick r C ∧
    MovingDomain.Inside d.yard (d.late ×ˢ core) n ∧
    MovingDomain.Inside d.yard (d.late ×ˢ core) r

/-- Unit-mass kernel in the core. -/
structure Stamp (core : Set AsymptoticVector3) (f : ST → 𝓡) : Prop where
  total : ∀ t ∈ d.days, d.total f t = 1
  inside : MovingDomain.Inside d.yard (d.days ×ˢ core) f
  post : Post d.journal (1, 0) 1 f (d.tier.rate 10)
  ddot : MovingDomain.LineExtensionBound d.journal
    (MovingDomain.dot (MovingDomain.dot f)) (d.tier.rate 10)
  grad : Post d.journal (1, 0) 1 (MovingDomain.gradY d.Y f) (d.tier.rate 10)

end ProbeBudget

end PressureFeedback.StressInverse

end

end OAI.MathematicalPhysics.NavierStokes
