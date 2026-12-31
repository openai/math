module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.IVSquareHub
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigMCoreZoom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.IVMixedGround
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Trial

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Target residual tests from wave optics

Interface separating the high-frequency part (computing fourth obstruction
coefficients for a rectangular residual family) from the passage to retracted
vacuum probes and actual measured obstructions.
-/

set_option autoImplicit false

noncomputable section
open SmoothBranching
open scoped SmoothBranching.FilterAll

@[expose] public section

/-!
## The Mc mixed error class

Squarefree four-slot jets obey polynomial bounds; error jets additionally have every
proper slot tiny (smaller than every power of wavelength) and fourth slot at worst
inverse wavelength with subpower losses. We work with true jets at a class of standard
regularities. Here `b` is the small probe wavelength scale.
-/

section
open Stabilization.Branching

open SmoothBranching.Ultra SmoothBranching.Rig SmoothBranching.Rig.Zoom
open scoped SmoothBranching.FastInstances

variable {P E : Type*} [Zoom]

/-- Allowed error at a set of labels. -/
structure Error (p : Hy (Gauge E)) (s : Finset (Fin 4)) (x : Hy E) : Prop where
  proper : s ≠ Finset.univ → x ≺₀g[poly, p] 1
  bound : x ≲g[subp, p] b⁻¹

variable [NormedAddCommGroup P] [NormedSpace ℝ P]
  [AddCommGroup E] [Module ℝ E]

/-- Admissible (polynomial cost) jet. Center and gauges may be slow parameters
but must be known before the wavelength. -/
structure Grows (v : Fin 4 → P) (p : Hy (Gauge E)) (f : Hy (P → E)) : Prop where
  cd : Ev (p.CdAt 4 f 0)
  space : Std 2 p
  center : Std 2 (f 0)
  slot (s : Finset (Fin 4)) : p.mixG v f 0 s ≲g[poly, p] 1

/-- Error jet vanishing at the center. -/
structure Errs (v : Fin 4 → P) (p : Hy (Gauge E)) (f : Hy (P → E)) : Prop where
  cd : Ev (p.CdAt 4 f 0)
  space : Std 2 p
  zero : Ev (f 0 = 0)
  slot (s : Finset (Fin 4)) : Error p s (p.mixG v f 0 s)

end

/-! ## Shots -/

open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.Ha.Reactor Stabilization.Branching.Ha.Reactor
open scoped Topology Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "U" => Ground (Ten ℝ)
variable {d m : ℕ}

/-!
## Rectangular residuals in real center parameter

We use *actual* families `G (a, x)`, retaining squarefree derivatives in the trial
parameters `a`. At `a=0`, varying `x` turns on the input `x•v` (we'll take `v` itself
scaled by the wavelength). For each squarefree jet, the equation residual can depend
on `x` only via some coefficients `z` of the bordering columns.
-/

abbrev Readout (m d : ℕ) :=
  (Fin 4 → Fin m) → Finset (Fin 4) → ℝ → V d

/-- Axis through the base, including the quadratic correction. -/
def axis (base u w : U) (x : ℝ) : U :=
  base + x • u + x^2 • w

structure Turn (γ : ℕ) (P : ℝ) (h : Cell)
    (A : U → V d) (B : V d → U)
    (v : V d) (u w : U) (k : ℕ)
    (G : Space m × ℝ → U) (z : Readout m d) : Prop where
  cd : (Cyclic P k).CdAt 7 G 0
  base : ∀ᶠ x in 𝓝 0, G (0, x) = axis h.u u w x
  supported : ∀ᶠ p in 𝓝 (0 : Space m × ℝ),
    (∀ t, h.shop.Safe t ((G p - G (p.1, 0)) t)) ∧
    A (G p - G (p.1, 0)) = p.2 • v
  readout (j) (s) (hs : s.Nonempty) : ContDiffAt ℝ 2 (z j s) 0
  residual (j) (s) (hs : s.Nonempty) :
    ∃ r : U, ∀ᶠ x in 𝓝 0,
      mixMap₂ (dirs j) (fun a => (clip γ).eval h.scene (G (a, x))) 0 s =
        B (z j s x) + r

/-! ## Testing with the two polarizations -/

open SmoothBranching.Ultra SmoothBranching.Rig SmoothBranching.Rig.Zoom

/-- Lead affine perturbation for an array of incident fields. -/
def incident {E : Type*} [AddCommGroup E] [Module ℝ E]
    (w : Fin 4 → Fin m → E) (a : Space m) : E :=
  ∑ i, ∑ j, a i j • w i j

variable [Zoom]

/-- Properties needed for vacuum correction on the base slice. -/
structure ShotBase (γ : Hy ℕ) (P : Hy ℝ) (h : Hy Cell)
    (inc : Hy (Fin 4 → Fin m → U))
    (F : Hy (Space m → U)) : Prop where
  center : Ev (F 0 = h.u)
  grows (j) (k : ℕ) : Grows (dirs j) (Cyclic P k) F
  exterior : Ev (∀ᶠ a in 𝓝 0, ∀ t, h.shop.Safe t ((F a - h.u - incident inc a) t))
  single (j : Fin 4 → Fin m) (i : Fin 4) :
    Ev (mixMap₂ (dirs j) F 0 {i} = inc i (j i))
  higher (j : Fin 4 → Fin m) (s : Finset (Fin 4)) (hs : 2 ≤ s.card) (k : ℕ) :
    Error (Cyclic P k) s (mixMap₂ (dirs j) (fun a => (clip γ).eval h.scene (F a)) 0 s)

/-- Leading derivative tests on one axis. Here `v` is *unscaled*, so that the actual
input is `b • v`. If testing the quadratic return (`quad`), we only need bounds
for the first derivatives. -/
structure Aim (quad : Bool) (Z : Hy (V d)) (Yv : Hy ℝ)
    (scale : Hy (Fin m → ℝ)) (z : Hy (Readout m d)) : Prop where
  first (j : Fin 4 → Fin m) (hq : quad = false) :
    ‖(b * scale (j 3)) • deriv (z j Finset.univ) 0 - (diag j * Yv) • Z‖ ≺₀[mac] 1
  first_bound (j : Fin 4 → Fin m) (hq : quad = true) :
    ‖deriv (z j Finset.univ) 0‖ ≲[subp] b⁻¹
  second (j : Fin 4 → Fin m) (hq : quad = true) :
    ‖(b * scale (j 3) / 2) • deriv (deriv (z j Finset.univ)) 0 -
      (diag j * Yv^2) • Z‖ ≺₀[mac] 1

/-- Wave-optics output. `linear` and `square` are the field responses to center test,
unscaled (we include factors of wavelength explicitly rather than evaluate them
at a smaller argument). -/
structure Shot (γ : Hy ℕ) (P : Hy ℝ) (h : Hy Cell)
    (inc : Hy (Fin 4 → Fin m → U)) (F : Hy (Space m → U))
    (A : Hy (U → V d)) (B linear square : Hy (V d → U))
    (Y : Hy (V d → ℝ)) (Z : Hy (V d))
    (tests : Hy (Fin d × Fin d → V d)) (quad : Bool) : Prop extends ShotBase γ P h inc F where
  shot :
    ∃ scale : Hy (Fin m → ℝ), (∀ l : Fin m, scale l ≲[subp] 1) ∧
      ∀ i : Fin d × Fin d,
      ∃ G : Hy (Space m × ℝ → U), ∃ z : Hy (Readout m d),
        Ev (∀ᶠ a in 𝓝 0, G (a, 0) = F a) ∧
        (∀ k : ℕ, Ev (Turn γ P h A B (b • tests i)
          (b • linear (tests i)) (b^2 • square (tests i)) k G z)) ∧
        Aim quad Z (Y (tests i)) scale z

end

/-!
## Stability under maps fixed before the wavelength

On polynomially-growing jets, a smooth map sends error-equivalent
jets to error-equivalent jets. This works even with a relatively
large allowed **fourth** error: the fourth input slot only contributes
through the *linear* part of the chain rule, which has bounded cost
up to losses fixed before choosing the wavelength.
-/

public section

/-!
## Basic operations on the mixed error class
-/

open Stabilization.Branching
open SmoothBranching.Ultra SmoothBranching.Rig SmoothBranching.Rig.Zoom Filter
open scoped Topology SmoothBranching.FastInstances

variable {P E F : Type*} [Zoom]
  {p : Hy (Gauge E)} {q : Hy (Gauge F)}
  {s : Finset (Fin 4)}

omit [Zoom] in
lemma card_le_four (s : Finset (Fin 4)) : s.card ≤ 4 := by simpa using s.card_le_univ

namespace Error
open scoped SmoothBranching.Ultra.Grow

variable {x y : Hy E} {z : Hy F}

lemma mem (hx : Error p s x) : Ev (p.mem x) := hx.bound.mem

lemma congr (hx : Error p s x) (e : Ev (x = y)) : Error p s y :=
  ⟨fun hs => (hx.proper hs).congr e, hx.bound.congr e⟩

lemma fast [Early] (hx : Error p s x) : x ≲g[poly, p] 1 :=
  (hx.bound.mono subp_poly).trans (by ugrow [b_poly])

lemma of_tiny [Early] (hx : x ≺₀g[poly, p] 1) : Error p s x :=
  ⟨fun _ => hx, (hx.little_mono subp_poly).bound.trans (by ugrow [b_tick])⟩

lemma map (hx : Error p s x) (h : Ev (∀ r, p x r → q z r)) : Error q s z :=
  ⟨fun hs => (hx.proper hs).map h, hx.bound.map h⟩

lemma op (hx : Error p s x) {L : Hy (E → F)} (h : L ≲g[subp, p.op q] 1) :
    Error q s (L x) :=
  ⟨fun hs => by simpa using (h.mono subp_poly).apply_right (hx.proper hs),
   by simpa using h.apply_right hx.bound⟩

variable [AddCommGroup E] [Module ℝ E]

lemma zero (hp : EvValid p) : Error p s 0 := ⟨fun _ => hp.zero, hp.zero⟩

lemma add (hx : Error p s x) (hp : EvValid p) (hy : Error p s y) : Error p s (x + y) :=
  ⟨fun hs => hp.add (hx.proper hs) (hy.proper hs), hp.add hx.bound hy.bound⟩

lemma sub (hx : Error p s x) (hp : EvValid p) (hy : Error p s y) : Error p s (x - y) :=
  ⟨fun hs => hp.sub (hx.proper hs) (hy.proper hs), hp.sub hx.bound hy.bound⟩

lemma neg (hx : Error p s x) (hp : EvValid p) : Error p s (-x) :=
  ⟨fun hs => hp.neg (hx.proper hs), hp.neg hx.bound⟩

lemma sum {ι : Type*} {a : Finset ι} {f : Hy (ι → E)}
    (hp : EvValid p) (h : ∀ i ∈ a, Error p s (f i)) :
    Error p s (∑ i ∈ a, f i) :=
  ⟨fun hs => hp.sum fun i hi => (h i hi).proper hs, hp.sum fun i hi => (h i hi).bound⟩

lemma prodMk [AddCommGroup F] [Module ℝ F]
    (hx : Error p s x) (hp : EvValid p) (hq : EvValid q) (hz : Error q s z) :
    Error (p.prod q) s (x, z) :=
  ⟨fun hs => (hp.prod_iff hq).mpr ⟨hx.proper hs, hz.proper hs⟩,
   (hp.prod_iff hq).mpr ⟨hx.bound, hz.bound⟩⟩

lemma iff_of_sub (hp : EvValid p) (h : Error p s (x - y)) :
    Error p s x ↔ Error p s y :=
  ⟨fun g => (g.sub hp h).congr (.of_forall (sub_sub_cancel ..)),
   fun g => (h.add hp g).congr (.of_forall (sub_add_cancel ..))⟩

end Error

variable [NormedAddCommGroup P] [NormedSpace ℝ P]
  [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F]
  {v : Fin 4 → P}
  {f g : Hy (P → E)}

lemma fast_of_std [Early] (hp : EvValid p) (hp' : Std 2 p)
    {x : Hy E} (hx : Std 2 x) (h : Ev (p.mem x)) :
    x ≲g[poly, p] 1 :=
  hp.iff.mpr ⟨h, ((hp'.map₂ hx Gauge.norm).level_bound.mono mac_subp).mono subp_poly⟩

namespace Grows

lemma strong (hf : Grows v p f) : Ev p.Strong := hf.cd.mono fun h => h.strong

lemma valid (hf : Grows v p f) : EvValid p := hf.strong.mono fun h => h.valid

lemma congr (hf : Grows v p f) (e : Ev (f =ᶠ[𝓝 0] g)) : Grows v p g :=
  ⟨filter_all _i => (¡hf.cd).congr ¡e, hf.space,
   hf.center.congr (e.mono fun h => h.self_of_nhds),
   fun s => (hf.slot s).congr (e.mono fun h => Gauge.mixG_congr h)⟩

lemma add (hf : Grows v p f) (hg : Grows v p g) : Grows v p (fun t => f t + g t) :=
  ⟨filter_all _i => (¡hf.cd).add ¡hg.cd, hf.space,
   hf.center.map₂ hg.center (· + ·),
   fun s => (hf.valid.add (hf.slot s) (hg.slot s)).congr
     (filter_all _i => ((¡hf.cd).mixG_add ¡hg.cd (card_le_four s)).symm)⟩

lemma neg (hf : Grows v p f) : Grows v p (fun t => -f t) :=
  ⟨hf.cd.mono fun h => h.neg, hf.space, hf.center.map (- ·),
   fun s => (hf.valid.neg (hf.slot s)).congr
     (hf.cd.mono fun h => (h.mixG_neg (card_le_four s)).symm)⟩

lemma sub (hf : Grows v p f) (hg : Grows v p g) : Grows v p (fun t => f t - g t) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma prodMk (hf : Grows v p f) {g : Hy (P → F)} (hg : Grows v q g) :
    Grows v (p.prod q) (fun t => (f t, g t)) where
  cd := filter_all _i => (¡hf.cd).prodMk ¡hg.cd
  space := hf.space.map₂ hg.space Gauge.prod
  center := hf.center.map₂ hg.center Prod.mk
  slot s := by
    have h : (p.mixG v f 0 s, q.mixG v g 0 s) ≲g[poly, p.prod q] 1 :=
      (hf.valid.prod_iff hg.valid).mpr ⟨hf.slot s, hg.slot s⟩
    exact h.congr (filter_all _i => ((¡hf.cd).mixG_prodMk ¡hg.cd (card_le_four s)).symm)

lemma of_std [Early] (hc : Ev (p.CdAt 4 f 0)) (hp : Std 2 p) (hf : Std 2 f) :
    Grows v p f :=
  ⟨hc, hp, hf.map (· 0), fun s => fast_of_std (hc.mono fun h => h.strong.valid) hp
    (hp.map₂ hf fun p f => p.mixG v f 0 s) (hc.mono fun h => h.strong.mixG_mem)⟩

lemma const [Early] (hp : Ev p.Strong) (hp' : Std 2 p)
    {x : Hy E} (hx : Std 2 x) (hm : Ev (p.mem x)) : Grows v p (fun _ => x) :=
  of_std (filter_all _i => (¡hp).cdAt_const ¡hm) hp' (hx.map fun x _ => x)

end Grows

namespace Errs

lemma strong (hf : Errs v p f) : Ev p.Strong := hf.cd.mono fun h => h.strong

lemma valid (hf : Errs v p f) : EvValid p := hf.strong.mono fun h => h.valid

lemma grows [Early] (hf : Errs v p f) : Grows v p f :=
  ⟨hf.cd, hf.space, (Std.const 0).congr (hf.zero.mono fun h => h.symm),
   fun s => (hf.slot s).fast⟩

lemma congr (hf : Errs v p f) (e : Ev (f =ᶠ[𝓝 0] g)) : Errs v p g :=
  ⟨filter_all _i => (¡hf.cd).congr ¡e, hf.space,
   filter_all _i => (¡e).self_of_nhds.symm.trans ¡hf.zero,
   fun s => (hf.slot s).congr (e.mono fun h => Gauge.mixG_congr h)⟩

lemma zero_family (hp : Ev p.Strong) (hp' : Std 2 p) : Errs v p (fun _ => 0) :=
  ⟨hp.mono fun h => h.cdAt_zero, hp', .of_forall rfl,
   fun _ => (Error.zero (show EvValid p from hp.mono fun h => h.valid)).congr
     (.of_forall Gauge.mixG_zero.symm)⟩

lemma add (hf : Errs v p f) (hg : Errs v p g) : Errs v p (fun t => f t + g t) :=
  ⟨filter_all _i => (¡hf.cd).add ¡hg.cd, hf.space,
   filter_all _i => (congrArg₂ (· + ·) ¡hf.zero ¡hg.zero).trans (add_zero _),
   fun s => ((hf.slot s).add hf.valid (hg.slot s)).congr
     (filter_all _i => ((¡hf.cd).mixG_add ¡hg.cd (card_le_four s)).symm)⟩

lemma neg (hf : Errs v p f) : Errs v p (fun t => -f t) :=
  ⟨hf.cd.mono fun h => h.neg, hf.space, hf.zero.mono fun h => neg_eq_zero.mpr h,
   fun s => ((hf.slot s).neg hf.valid).congr
     (hf.cd.mono fun h => (h.mixG_neg (card_le_four s)).symm)⟩

lemma sub (hf : Errs v p f) (hg : Errs v p g) : Errs v p (fun t => f t - g t) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma prodMk (hf : Errs v p f) {g : Hy (P → F)} (hg : Errs v q g) :
    Errs v (p.prod q) (fun t => (f t, g t)) :=
  ⟨filter_all _i => (¡hf.cd).prodMk ¡hg.cd, hf.space.map₂ hg.space Gauge.prod,
   filter_all _i => Prod.ext ¡hf.zero ¡hg.zero,
   fun s => ((hf.slot s).prodMk hf.valid hg.valid (hg.slot s)).congr
     (filter_all _i => ((¡hf.cd).mixG_prodMk ¡hg.cd (card_le_four s)).symm)⟩

end Errs

/-- Slotwise characterization of error-equivalence. -/
lemma Grows.errs_sub_iff (hf : Grows v p f) (hg : Grows v p g) :
    Errs v p (fun t => f t - g t) ↔
      Ev (f 0 = g 0) ∧ ∀ s, Error p s (p.mixG v f 0 s - p.mixG v g 0 s) := by
  constructor
  · exact fun h => ⟨h.zero.mono fun h => sub_eq_zero.mp h, fun s => (h.slot s).congr
      (filter_all _i => (¡hf.cd).mixG_sub ¡hg.cd (card_le_four s))⟩
  · rintro ⟨h0, h⟩
    exact ⟨(hf.sub hg).cd, hf.space, h0.mono fun e => sub_eq_zero.mpr e,
      fun s => (h s).congr (filter_all _i => ((¡hf.cd).mixG_sub ¡hg.cd (card_le_four s)).symm)⟩

lemma Grows.of_errs_sub [Early] (hf : Grows v p f) (h : Errs v p (fun t => f t - g t)) :
    Grows v p g := by
  simpa only [sub_sub_cancel] using hf.sub h.grows

end

/-! ## Stability -/

open Stabilization.Branching
open SmoothBranching.Ultra SmoothBranching.Rig SmoothBranching.Rig.Zoom Filter
open scoped Topology SmoothBranching.FastInstances

variable {P E F : Type*} [Zoom]
  {p : Hy (Gauge E)} {q : Hy (Gauge F)}
  {s : Finset (Fin 4)}

variable [NormedAddCommGroup P] [NormedSpace ℝ P]
  [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F]
  {v : Fin 4 → P}
  {f g : Hy (P → E)}

variable {Φ : Hy (E → F)}

open Finset

/-! ## Coefficient maps -/

omit [Zoom] in
private lemma rel_sum {B : Budget} {R : Hy ℝ → Hy ℝ → Prop} [GRel R B] {r : Hy ℝ}
    {ι : Type*} {t : Finset ι} {x : Hy (ι → ℝ)} (h : ∀ i, R (x i) r) :
    R (∑ i ∈ t, x i) r := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [sum_empty]; exact GRel.zero
  | @insert i t hi ih =>
    simp only [sum_insert hi]
    exact GRel.add (h _) ih

private structure FixedCoef
    (p : Hy (Gauge E)) (q : Hy (Gauge F)) (Φ : Hy (E → F)) (z : Hy E) : Prop where
  src : Ev p.Strong
  tgt : Ev q.Strong
  p_std : Std 2 p
  q_std : Std 2 q
  map_std : Std 2 Φ
  z_std : Std 2 z

variable [Early]

namespace FixedCoef

variable {z : Hy E} (h : FixedCoef p q Φ z)
  {k : ℕ} {x y : Hy (Fin k → E)}
include h

private lemma cost : p.coefCost q Φ z k ≲[subp] 1 := by
  have hs : Std 2 (p.coefCost q Φ z k) :=
    ((h.p_std.map₂ h.q_std fun p q Φ z => p.coefCost q Φ z k).app h.map_std).app h.z_std
  exact hs.level_bound.mono mac_subp

private lemma sub {B : Budget} {R : Hy ℝ → Hy ℝ → Prop} [GRel R B] {r : Hy ℝ}
    (hB : subp ≤ B) (hcase : k = 1 ∨ poly ≤ B)
    (hx : ∀ i, x i ≲g[poly, p] 1)
    (hy : ∀ i, y i ≲g[poly, p] 1)
    (hd : ∀ i, GBound R p (x i - y i) r) :
    GBound R q (p.coefG q Φ z k x - p.coefG q Φ z k y) r := by
  have mx : Ev (∀ i, p.mem (x i)) := eventually_all.mpr fun i => (hx i).mem
  have my : Ev (∀ i, p.mem (y i)) := eventually_all.mpr fun i => (hy i).mem
  have hp : EvValid p := h.src.mono fun h => h.valid
  have hpow : (∑ i, p.norm (x i) + ∑ i, p.norm (y i)) ^ (k-1) ≲[B] 1 := by
    rcases hcase with rfl | hpB
    · simp only [tsub_self, pow_zero]
      exact .refl _
    have hx' : ∑ i, p.norm (x i) ≲[poly] 1 := rel_sum fun i => hp.norm (hx i)
    have hy' : ∑ i, p.norm (y i) ≲[poly] 1 := rel_sum fun i => hp.norm (hy i)
    simpa using ((hx'.add hy').pow (k-1)).mono hpB
  have hd' : R (∑ i, p.norm (x i - y i)) r := rel_sum fun i => hp.norm (hd i)
  refine ⟨_, filter_all _i => (¡h.src).coefG_lip ¡h.tgt Φ z ¡mx ¡my, ?_⟩
  simpa using GRel.mul_right ((h.cost (k := k)).mono hB |>.mul hpow) hd'

private lemma bound (hk : 1 ≤ k) (hx : ∀ i, x i ≲g[poly, p] 1) :
    p.coefG q Φ z k x ≲g[poly, q] 1 := by
  have hp : EvValid p := h.src.mono fun h => h.valid
  exact (h.sub subp_poly (.inr le_rfl) hx (y := fun _ => 0) (fun _ => hp.zero)
    (fun i => hp.sub (hx i) hp.zero)).congr
    (filter_all _i => sub_eq_self.mpr ((¡h.src).coefG_zero ¡h.tgt hk))

private lemma sub_one (hk : k = 1)
    (hx : ∀ i, x i ≲g[poly, p] 1)
    (hy : ∀ i, y i ≲g[poly, p] 1)
    (hd : ∀ i, Error p s (x i - y i)) :
    Error q s (p.coefG q Φ z k x - p.coefG q Φ z k y) :=
  ⟨fun hs => h.sub subp_poly (.inl hk) hx hy fun i => (hd i).proper hs,
   h.sub le_rfl (.inl hk) hx hy fun i => (hd i).bound⟩

private lemma sub_tiny
    (hx : ∀ i, x i ≲g[poly, p] 1)
    (hy : ∀ i, y i ≲g[poly, p] 1)
    (hd : ∀ i, x i - y i ≺₀g[poly, p] 1) :
    Error q s (p.coefG q Φ z k x - p.coefG q Φ z k y) :=
  Error.of_tiny (h.sub subp_poly (.inr le_rfl) hx hy hd)

end FixedCoef

/-! ## Mixed estimates -/

namespace Grows

variable (hf : Grows v p f) (hq : Ev q.Strong) (sq : Std 2 q)
  (sΦ : Std 2 Φ) (hΦ : Ev (p.SmoothNear q 5 Φ (f 0)))

include hf hq sq sΦ hΦ

/-- Polynomial growth through fixed smooth mappings. -/
public lemma through : Grows v q (fun t => Φ (f t)) := by
  have h : FixedCoef p q Φ (f 0) := ⟨hf.strong, hq, hf.space, sq, sΦ, hf.center⟩
  have qv : EvValid q := hq.mono fun h => h.valid
  have hc : Ev (q.CdAt 4 (fun t => Φ (f t)) 0) :=
    filter_all _i => (¡hf.cd).through ¡hq ¡hΦ (by decide)
  refine ⟨hc, sq, sΦ.app hf.center, fun s => ?_⟩
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact (fast_of_std qv sq (sΦ.app hf.center) (hc.mono fun h => h.mem)).congr
      (hc.mono fun h => h.mixG_empty.symm)
  refine GBound.congr ?_ (filter_all _i =>
    ((¡hf.cd).mixG_through (v := v) ¡hq ¡hΦ (by decide) (card_le_four s) hs).symm)
  exact qv.sum fun k hk => qv.sum fun _ _ =>
    h.bound (mem_Icc.mp hk).1 (fun _ => hf.slot _)

/-- Given error-small differences at all proper subslots of s,
the difference at s propagates by the first derivative at the center,
modulo error. Thus output difference is small precisely when
its linear contribution is small. Useful both for direct estimates
and when recovering the input slots inductively. -/
public lemma step (hg : Grows v p g) (e : Ev (f 0 = g 0)) (s : Finset (Fin 4))
    (low : ∀ t, t ⊂ s → Error p t (p.mixG v f 0 t - p.mixG v g 0 t)) :
    Error q s (q.mixG v (fun t => Φ (f t)) 0 s - q.mixG v (fun t => Φ (g t)) 0 s) ↔
      Error q s (p.coefG q Φ (f 0) 1 (fun _ => p.mixG v f 0 s) -
        p.coefG q Φ (f 0) 1 (fun _ => p.mixG v g 0 s)) := by
  have hgΦ : Ev (p.SmoothNear q 5 Φ (g 0)) := filter_all _i => ¡e ▸ ¡hΦ
  have h : FixedCoef p q Φ (f 0) := ⟨hf.strong, hq, hf.space, sq, sΦ, hf.center⟩
  have qv : EvValid q := hq.mono fun h => h.valid
  apply Error.iff_of_sub qv
  rcases s.eq_empty_or_nonempty with rfl | hs
  · refine (Error.zero qv).congr ?_
    filter_upwards [hf.cd, hg.cd, hq, hΦ, hgΦ, e] with i hf hg hq hΦ hgΦ e
    rw [(hf.through hq hΦ (by decide)).mixG_empty,
      (hg.through hq hgΦ (by decide)).mixG_empty, hf.mixG_empty, hg.mixG_empty, e,
      sub_self, sub_self, sub_self]
  let diff (k : ℕ) (part : Fin k → Finset (Fin 4)) : Hy F :=
    p.coefG q Φ (f 0) k (fun i => p.mixG v f 0 (part i)) -
    p.coefG q Φ (f 0) k (fun i => p.mixG v g 0 (part i))
  have hall : Error q s (∑ k ∈ Ioc 1 s.card, ∑ part ∈ Cc.parts s k, diff k part) := by
    refine Error.sum qv fun k hk => Error.sum qv fun _ ha =>
      h.sub_tiny (fun _ => hf.slot _) (fun _ => hg.slot _) ?_
    intro i
    have hsub := (Cc.mem_parts.mp ha).ssubset (mem_Ioc.mp hk).1 i
    exact (low _ hsub).proper (fun e => hsub.2 (e.symm ▸ subset_univ s))
  refine hall.congr ?_
  filter_upwards [hf.cd, hg.cd, hq, hΦ, hgΦ, e] with i hf hg hq hΦ hgΦ e
  rw [hf.mixG_through hq hΦ (by decide) (card_le_four s) hs,
    hg.mixG_through hq hgΦ (by decide) (card_le_four s) hs, ← e]
  rw [← sum_sub_distrib, ← Ioc_insert_left (show 1 ≤ _ from hs.card_pos),
    sum_insert left_notMem_Ioc,
    parts_one hs, sum_singleton, sum_singleton, add_sub_cancel_left]
  simp only [diff, sum_sub_distrib]

/-- On jets with polynomial bounds, errors propagate through fixed smooth mappings. -/
public lemma errs_through (he : Errs v p (fun t => f t - g t)) :
    Errs v q (fun t => Φ (f t) - Φ (g t)) := by
  have hg := hf.of_errs_sub he
  obtain ⟨e, h⟩ := (hf.errs_sub_iff hg).mp he
  have hgΦ : Ev (p.SmoothNear q 5 Φ (g 0)) := filter_all _i => ¡e ▸ ¡hΦ
  refine ((hf.through hq sq sΦ hΦ).errs_sub_iff (hg.through hq sq sΦ hgΦ)).mpr
    ⟨e.mono (fun e => congrArg Φ e),
     fun s => (hf.step hq sq sΦ hΦ hg e s (fun t _ => h t)).mpr ?_⟩
  have hc : FixedCoef p q Φ (f 0) := ⟨hf.strong, hq, hf.space, sq, sΦ, hf.center⟩
  exact hc.sub_one rfl (fun _ => hf.slot _) (fun _ => hg.slot _) (fun _ => h s)

end Grows

/-- Pointed version. -/
public lemma Errs.through (hf : Errs v p f) (hq : Ev q.Strong) (sq : Std 2 q)
    (sΦ : Std 2 Φ) (hΦ : Ev (p.SmoothNear q 5 Φ 0)) (hz : Ev (Φ 0 = 0)) :
    Errs v q (fun t => Φ (f t)) := by
  have hfΦ : Ev (p.SmoothNear q 5 Φ (f 0)) := filter_all _i => (¡hf.zero).symm ▸ ¡hΦ
  have h : Errs v p (fun t => f t - 0) := by simpa using hf
  refine (hf.grows.errs_through (g := fun _ => 0) hq sq sΦ hfΦ h).congr ?_
  exact hz.mono fun h => .of_forall fun _ => sub_eq_self.mpr h

/-- Through a smooth map vanishing on the horizontal axis. -/
public lemma Grows.errs_through_zero {G : Type*} [AddCommGroup G] [Module ℝ G]
    {g : Hy (P → F)} {Φ : Hy (E × F → G)} {r : Hy (Gauge G)}
    (hf : Grows v p f) (hg : Errs v q g)
    (hr : Ev r.Strong) (sr : Std 2 r)
    (sΦ : Std 2 Φ) (hΦ : Ev ((p.prod q).SmoothNear r 5 Φ (f 0, 0)))
    (hz : Ev (∀ᶠ y in p.around (f 0), Φ (y, 0) = 0)) :
    Errs v r (fun t => Φ (f t, g t)) := by
  have hfΦ : Ev ((p.prod q).SmoothNear r 5 Φ (f 0, g 0)) :=
    filter_all _i => (¡hg.zero).symm ▸ ¡hΦ
  have h : Errs v (p.prod q) (fun t => (f t, g t) - (f t, 0)) :=
    ((Errs.zero_family hf.strong hf.space).prodMk hg).congr
      (.of_forall (.of_forall fun _ => Prod.ext (sub_self _).symm (sub_zero _).symm))
  refine ((hf.prodMk hg.grows).errs_through (g := fun t => (f t, 0)) hr sr sΦ hfΦ h).congr ?_
  exact filter_all _i =>
    ((¡hf.cd).tendsto.around.eventually ¡hz).mono fun _ h => sub_eq_self.mpr h

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Trial
