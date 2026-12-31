module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CriterionForStableStages
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.RegularStages.Basic
public import OAI.Analysis.AsymptoticField.Ultrametric
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Through a gate at two prices

Tools for arrows (model operations on the program variables,
including transportation of variations).

* Transport of identities through stable arrows.
* Lifting raw lens estimates (e.g. by complex disks) to the model
  with a custom perturbation fee. We need:
  * general, coarse-cost stability for once-pinned play and nearby
    perturbations;
  * fine control on individual gate prices and especially on certain
    variations. (Paper IV, sharp responses.)

The `Quote` criterion below covers both. From a lens bound along
directions accepted at unit fee, get

* coarse stability with any adequately large price, by plugging
  into the isotropic criterion (`Armor.Lined`); in particular
  may represent pushes by **secants** at a rapid step;
* prices on outputs, differences and pushes scaling with that fee.
  Key: even for arbitrary fee values (including zero), can bring
  back to the raw unit estimate with suitable choice of representatives
  and of step length.

Everything here is generic.
-/

open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.CapsuleExposure

open Analysis.AsymptoticField RegularStages Armor
open Set Filter
open scoped FastCol Topology

variable [Scale]

/-! ## Transport of identities to dotted values

For many identities (say, two paths through a sub-circuit must give
equal outputs), we want the corresponding statement on **dotted**
values. It suffices to have the identity on actual paths of points
through the relevant tangents, then differentiate. See `Shows.eq`
and `Stable.through`. In particular `Stable.eq` compares two calls
by running straight lines through their inputs.
-/

/-- At some cost. -/
def Stable {A B : VS} (f : A ⇝ B) := ∃ L, f.Reg L

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E]
  [NormedAddCommGroup F] [NormedSpace 𝓡 F]

/-- A path displaying a given tangent. -/
structure Shows (p : 𝓡 → E) (x : Dot E) : Prop where
  val : p 0 = x.val
  vel : HasDerivAt p x.vel 0

namespace Shows

variable {p : 𝓡 → E} {x : Dot E}

lemma zero : Shows (fun _ => (0 : E)) 0 := ⟨rfl, hasDerivAt_const ..⟩

lemma eq {q y} (h : Shows p x) (g : Shows q y) (e : p =ᶠ[𝓝 0] q) : x = y :=
  Prod.ext (h.val.symm.trans (e.eq_of_nhds.trans g.val))
    (h.vel.unique (g.vel.congr_of_eventuallyEq e))

lemma lim (h : Shows p x) : Tendsto p (𝓝 0) (𝓝 x.val) := by
  rw [← h.val]; exact h.vel.continuousAt

lemma clm (L : E →L[𝓡] F) (h : Shows p x) :
    Shows (fun t => L (p t)) (L x.val, L x.vel) :=
  ⟨congrArg L h.val, L.hasFDerivAt.comp_hasDerivAt _ h.vel⟩

lemma pair {q : 𝓡 → F} {y} (h : Shows p x) (g : Shows q y) :
    Shows (fun t => (p t, q t)) ⦗x, y⦘ :=
  ⟨Prod.ext h.val g.val, h.vel.prodMk g.vel⟩

end Shows

abbrev beam (x : Dot E) (t : 𝓡) := x.val + t • x.vel

lemma shows_beam (x : Dot E) : Shows (beam x) x where
  val := by simp [beam]
  vel := by
    simpa using ((hasDerivAt_id (𝕜 := 𝓡) 0).smul_const x.vel).const_add x.val

end

section
variable {A B : VS} {f : A ⇝ B}

namespace Stable

variable (s : Stable f) {p : 𝓡 → A.X} {x : Dot A.X} {y : Dot B.X}
include s

lemma through (h : Shows p x) (a : f.At x y) : Shows (fun t => f.out (p t)) y where
  val := (congrArg f.out h.val).trans a.val
  vel := by
    obtain ⟨_, r⟩ := s
    rw [← a.vel, r.push a.ok]
    exact (r.hasFDerivAt a.ok).comp_hasDerivAt_of_eq _ h.vel h.val.symm

lemma eventually (h : Shows p x) (ok : f.Ok x.val) : ∀ᶠ t in 𝓝 0, f.Ok (p t) :=
  let ⟨_, r⟩ := s; h.lim (r.isOpen.mem_nhds ok)

lemma near (ok : f.Ok x.val) : ∀ᶠ t in 𝓝 0, f.Ok (beam x t) :=
  s.eventually (shows_beam x) ok

lemma shoots (a : f.At x y) : Shows (fun t => f.out (beam x t)) y :=
  s.through (shows_beam x) a

lemma eq {x' y'} (a : f.At x y) (b : f.At x' y')
    (e : ∀ t, f.Ok (beam x t) → f.Ok (beam x' t) →
      f.out (beam x t) = f.out (beam x' t)) : y = y' := by
  apply (s.shoots a).eq (s.shoots b)
  filter_upwards [s.near a.ok, s.near b.ok] using e

lemma smul {x} (ok : f.Ok x) (c : 𝓡) (v) :
    f.push x (c • v) = c • f.push x v :=
  let ⟨_, r⟩ := s; by rw [r.push ok, map_smul]

end Stable

end

/-! ## The Quote criterion -/

/--
A rule pricing perturbations `v` in units `t`.
Besides scalability we ask that it accept all perturbations
of norm ≤ exp(-b), at unit price.
-/
structure Tariff (A : VS) (fee : ℝ → A.X → Prop) (b : ℝ) : Prop where
  nonneg {t v} : fee t v → 0 ≤ t
  rescale {t v} {c : 𝓡} : fee t v → ‖c‖ * t ≤ 1 → fee 1 (c • v)
  small {v} : ‖v‖ ≤ Real.exp (-b) → fee 1 v

abbrev combo {E F : Type} (f : ℝ → E → Prop) (g : ℝ → F → Prop) :=
  fun t (p : E × F) => f t p.1 ∧ g t p.2

scoped infixr:35 " ×ₜ " => combo

lemma Tariff.prod {A B f g b} (h : Tariff A f b) (k : Tariff B g b) :
    Tariff (A ×ₚ B) (f ×ₜ g) b :=
  ⟨fun h' => h.nonneg h'.1,
    fun h' le => ⟨h.rescale h'.1 le, k.rescale h'.2 le⟩,
    fun v => ⟨h.small (max_le_iff.mp v).1, k.small (max_le_iff.mp v).2⟩⟩

abbrev normFee {E : Type} [Norm E] (r t : ℝ) (v : E) := ‖v‖ ≤ t * r

lemma fee_rescale {x t D : ℝ} {c : 𝓡}
    (h : x ≤ t * D) (hc : ‖c‖ * t ≤ 1) (h0 : 0 ≤ D) :
    ‖c‖ * x ≤ 1 * D :=
  (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hc h0)

lemma tariff_norm (A : VS) {r b} (h : Real.exp (-b) ≤ r) :
    Tariff A (normFee r) b := by
  have pos := (Real.exp_pos _).trans_le h
  constructor
  · exact fun v => nonneg_of_mul_nonneg_left ((norm_nonneg _).trans v) pos
  · intro t v c hv le
    rw [normFee, norm_smul]
    exact fee_rescale hv le pos.le
  · intro v hv; rw [normFee, one_mul]; exact hv.trans h

lemma Tariff.zero {A f b} (h : Tariff A f b) : f 1 0 := h.small (by rw [norm_zero]; positivity)

abbrev Safe (A : VS) (Ok : A.X → Prop) (b : ℝ) :=
  ∀ ⦃x y⦄, Ok x → ‖y - x‖ ≤ Real.exp (-b) → Ok y

lemma Safe.prod {A B f g b} (h : Safe A f b) (k : Safe B g b) :
    Safe (A ×ₚ B) (fun x => f x.1 ∧ g x.2) b := fun _ _ hx hy =>
  ⟨h hx.1 (max_le_iff.mp hy).1, k hx.2 (max_le_iff.mp hy).2⟩

lemma safe_norm (A : VS) {r b} (h : Real.exp (-b) ≤ r) :
    Safe A (fun x => ‖x‖ ≤ r) b :=
  fun _ _ hx hy => um_stay hx (hy.trans h)

/-- Recover homogeneous estimate from testing rescaled inputs.
Allows t=0. -/
lemma unscale {E : Type} [SeminormedAddCommGroup E] [NormedSpace 𝓡 E] {x : E} {t R : ℝ}
    (ht : 0 ≤ t)
    (h : ∀ c : 𝓡, ‖c‖ * t ≤ 1 → ‖c • x‖ ≤ R) :
    ‖x‖ ≤ t * R := by
  apply ge_of_tendsto ((tendsto_nhdsWithin_of_tendsto_nhds (a := t)
    (s := Ioi t) Filter.tendsto_id).mul_const R)
  filter_upwards [self_mem_nhdsWithin] with s hs
  change t < s at hs
  have pos := ht.trans_lt hs
  rw [id, ← inv_mul_le_iff₀ pos]
  obtain ⟨c, rfl'⟩ := exists_norm_col_eq (inv_pos.mpr pos)
  simpa only [norm_smul, rfl'] using h c (by rw [rfl', inv_mul_le_iff₀ pos, mul_one]; exact hs.le)

section

variable (A B : VS)
  [∀ i, SeminormedAddCommGroup (A.raw i)] [∀ i, NormedSpace ℝ (A.raw i)]
  [∀ i, SeminormedAddCommGroup (B.raw i)] [∀ i, NormedSpace ℝ (B.raw i)]

/--
A raw stage guarantee. Use `Arrow.rising` to make a model arrow.
Controls base price, perturbations, and overall regularity.
-/
structure Quote (Ok : A.X → Prop) (f : ∀ i, A.raw i → B.raw i)
    (fee : ℝ → A.X → Prop) (b charge : ℝ) : Prop where
  tariff : Tariff A fee b
  safe : Safe A Ok b
  lens {x X v V} : Ok x → Represents X x → fee 1 v → Represents V v →
    ∃ S, S ≼ scalePower charge ∧ Ev i, Lens (S i) (fun t => f i (X i + t • V i))

namespace Quote

variable {A B Ok f fee b charge}
variable (h : Quote A B Ok f fee b charge)
variable [ModelNorm A.X A.raw]
include h

lemma lined {a b'} (h₀ : 0 ≤ b') (h₁ : b ≤ b') (h₂ : charge < b') (h₃ : 2 * b' < a) :
    Lined A B Ok f a b' where
  nonneg := h₀
  margin := h₃
  safe ho d := h.safe ho (d.trans (by rw [← Real.exp_neg, Real.exp_le_exp]; linarith))
  lens ho hx V hv := by
    have g := (Growth.of_le_scalePower hv).mono_scalePower (neg_le_neg h₁)
    obtain ⟨v, rv⟩ := (poly_iff_represents (X := A.X)).mp g.polyGrowth
    obtain ⟨S, g, t⟩ := h.lens ho hx (h.tariff.small (rv.norm_le_exp_iff.mpr g)) rv
    filter_upwards [t, g.lt_scalePower h₂] with i l le
    exact l.weaken ((le_abs_self _).trans le.le)

private lemma has_lined : ∃ a b', Lined A B Ok f a b' := by
  obtain ⟨d, hd⟩ := exists_gt (max (max 0 b) charge)
  rw [max_lt_iff, max_lt_iff] at hd
  obtain ⟨a, ha⟩ := exists_gt (2 * d)
  exact ⟨a, d, h.lined hd.1.1.le hd.1.2.le hd.2 ha⟩

variable [ModelNorm B.X B.raw] {x v y : A.X} {X V : ∀ i, A.raw i}

local notation "F" => Arrow.rising A B Ok f

lemma regular : Stable (F) :=
  let ⟨_, _, l⟩ := h.has_lined; ⟨_, l.reg⟩

lemma rep (ho : Ok x) (hx : Represents X x) : Represents (fun i => f i (X i)) ((F).out x) :=
  let ⟨_, _, l⟩ := h.has_lined; l.rep ho hx

lemma represents_push (ho : Ok x) (hx : Represents X x) (hv : Represents V v) :
    Represents (fun i => (microstep i)⁻¹ • (f i (X i + microstep i • V i) - f i (X i)))
      ((F).push x v) :=
  let ⟨_, _, l⟩ := h.has_lined; l.represents_push ho hx hv rapid_microstep (holds_of_all microstep_ne)

lemma price (ho : Ok x) : ‖(F).out x‖ ≤ Real.exp charge := by
  obtain ⟨X, hx⟩ := exists_represents x
  obtain ⟨S, g, t⟩ := h.lens ho hx h.tariff.zero Represents.zero
  apply (h.rep ho hx).norm_le_exp_iff.mpr
  apply g.mono
  filter_upwards [t] with i l
  simpa using (l.value (t := 0) (by simp)).trans (le_abs_self _)

omit [ModelNorm A.X A.raw] [ModelNorm B.X B.raw] in
private lemma sec_growth {s : RepresentativeSequence ℝ} (ho : Ok x) (hv : fee 1 v)
    (rx : Represents X x) (rv : Represents V v) (hs : Ev i, |s i| < 1) :
    (fun i => (s i)⁻¹ • (f i (X i + s i • V i) - f i (X i))) ≼ scalePower charge := by
  obtain ⟨S, g, t⟩ := h.lens ho rx hv rv
  apply (g.add g).mono
  filter_upwards [t, hs] with i l si
  simpa [two_mul] using (l.sec si).trans (le_abs_self _)

lemma push (ho : Ok x) {t} (hv : fee t v) :
    ‖(F).push x v‖ ≤ t * Real.exp charge := by
  refine unscale (h.tariff.nonneg hv) fun c hc => ?_
  rw [← h.regular.smul ho]
  exact (h.represents_push ho (represents_reprSeq _) (represents_reprSeq _)).norm_le_exp_iff.mpr
    (h.sec_growth ho (h.tariff.rescale hv hc) (represents_reprSeq _) (represents_reprSeq _)
      (holds_of_all abs_microstep_lt))

lemma shot {x y} (a : (F).At x y) {t} (hv : fee t x.vel) :
    ‖y.vel‖ ≤ t * Real.exp charge := by rw [← a.vel]; exact h.push a.ok hv

lemma lip (hx : Ok x) (hy : Ok y) {t} (hd : fee t (x - y)) :
    ‖(F).out x - (F).out y‖ ≤ t * Real.exp charge := by
  refine unscale (h.tariff.nonneg hd) fun c hc => ?_
  rcases le_or_gt ‖c‖ 1 with le | lt
  · exact um_smul_left le (um_sub (h.price hx) (h.price hy))
  -- Difference is an actual raw secant, at a small step representing c⁻¹.
  have ne := norm_pos_iff.mp (zero_lt_one.trans lt)
  obtain ⟨s, hs⟩ := exists_represents c⁻¹
  obtain ⟨Y, ry⟩ := exists_represents y
  obtain ⟨W, rw⟩ := exists_represents (c • (x - y))
  have rx := ry.add (hs.smul rw)
  rw [inv_smul_smul₀ ne, add_sub_cancel] at rx
  have ci := hs.inv (inv_ne_zero ne)
  rw [inv_inv] at ci
  apply (ci.smul ((h.rep hx rx).sub (h.rep hy ry))).norm_le_exp_iff.mpr
  apply h.sec_growth hy (h.tariff.rescale hd hc) ry rw
  simpa [Real.norm_eq_abs, scalePower_zero] using
    hs.eventually_lt (r := 0) (by rw [norm_inv, Real.exp_zero]; exact inv_lt_one_of_one_lt₀ lt)

omit h in
lemma shot_zero_charge (g : Quote A B Ok f fee b 0)
    {x y} (a : (F).At x y) {t} (hv : fee t x.vel) : ‖y.vel‖ ≤ t := by
  simpa using g.shot a hv

end Quote

end

end StableCascade.CapsuleExposure

end

end OAI.MathematicalPhysics.NavierStokes
