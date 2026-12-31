module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.PricesAndConservativeDerivatives
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.Light


open OAI.Analysis.AsymptoticField SeparatedParameters
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.StressInverse
open Analysis.AsymptoticField MovingDomain Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

/-!
## Negative price by horizontal spills

A compact field may be affordable only when priced as a distribution of
order one. `Negative` tests that it is built additively from low-priced
data (soil) and from horizontal spills of reservoirs. Reservoirs are not
allowed to contribute in P; in K only late; in E they can charge the
depth stretch.

This representation can pass through further operations, and yields
an ordinary negative price (see `Negative.physical`): up to a physical
divergence of a priced compact tensor, a priced compact field. We allow
both weak prices and prices through one time derivative.
-/

section

variable [Scale]

section
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]

/-- Price, optionally through one time derivative. -/
structure Sent (δ : Prop) (S : MovingDomain.Sheet ST) (f : ST → E) (A : ℝ) : Prop where
  loan : MovingDomain.LineExtensionBound S f A
  post : δ → Post S (1, 0) 1 f A

variable {δ : Prop} {S : MovingDomain.Sheet ST} {A B : ℝ} {f g : ST → E}

lemma Post.sent (h : Post S (1, 0) 1 f A) : Sent δ S f A := ⟨h.loan, fun _ => h⟩

namespace Sent

lemma zero : Sent δ S (0 : ST → E) 0 := Post.zero.sent

lemma mono (h : Sent δ S f A) (he : A ≤ B) : Sent δ S f B :=
  ⟨h.loan.mono he, fun hd => (h.post hd).mono he⟩

lemma congr (h : Sent δ S f A) (ho : IsOpen S.dom) (he : EqOn g f S.dom) : Sent δ S g A :=
  ⟨h.loan.congr he, fun hd => (h.post hd).congr ho he⟩

variable [ModelVectorSpace E E₀]

lemma neg (h : Sent δ S f A) : Sent δ S (fun p => -f p) A :=
  ⟨h.loan.neg, fun hd => (h.post hd).neg⟩

lemma add (h : Sent δ S f A) (k : Sent δ S g B) :
    Sent δ S (fun p => f p + g p) (max A B) :=
  ⟨h.loan.add k.loan, fun hd => (h.post hd).add (k.post hd)⟩

lemma add_same (h : Sent δ S f A) (k : Sent δ S g A) : Sent δ S (f + g) A :=
  (h.add k).mono (max_le le_rfl le_rfl)

lemma smul {a : ST → 𝓡} (h : Sent δ S a A) (k : Sent δ S f B) :
    Sent δ S (fun p => a p • f p) (A * B) :=
  ⟨h.loan.smul k.loan, fun hd => (h.post hd).smul (k.post hd)⟩

lemma vecMulVec {x y : Vec} (h : Sent δ S x A) (k : Sent δ S y B) :
    Sent δ S (fun p => Matrix.vecMulVec (x p) (y p)) (A * B) :=
  ⟨h.loan.vecMulVec k.loan, fun hd => (h.post hd).vecMulVec (k.post hd)⟩

lemma transpose {M : Stress} (h : Sent δ S M A) :
    Sent δ S (fun p => (M p)ᵀ) A :=
  ⟨h.loan.transpose, fun hd => (h.post hd).transpose⟩

lemma mulVec {M : Stress} {x : Vec} (h : Sent δ S M A) (k : Sent δ S x B) :
    Sent δ S (fun p => M p *ᵥ x p) (A * B) :=
  ⟨h.loan.mulVec k.loan, fun hd => (h.post hd).mulVec (k.post hd)⟩

variable [FiniteDimensional 𝓡 E]

lemma make (ho : S.OK) (h : MovingDomain.LineExtensionBound S f A)
    (hd : δ → MovingDomain.LineExtensionBound S (MovingDomain.dot f) A) :
    Sent δ S f A :=
  ⟨h, fun hδ => Post.make ho h (by rw [one_mul]; exact hd hδ)⟩

end Sent

variable [Params] {d : ProbeBudget}

lemma ProbeBudget.Climate.lineExtensionBound_days (c : d.Climate) (hf : RegularOn f d.D)
    (h : ∀ t ∈ d.U, MovingDomain.LineExtensionBound (d.L.day t) f A) :
      MovingDomain.LineExtensionBound d.L f A :=
  LineExtensionBound.of_days c.ok (h _ c.timing.start).nonneg hf.ni h

variable [FiniteDimensional 𝓡 E] [ModelVectorSpace E E₀]

lemma ProbeBudget.Climate.sent_days (c : d.Climate) (hf : RegularOn f d.D)
    (h : ∀ t ∈ d.U, Sent δ (d.L.day t) f A) : Sent δ d.L f A :=
  Sent.make c.sheet (c.lineExtensionBound_days hf fun t ht => (h t ht).loan) fun hδ =>
    c.lineExtensionBound_days (hf.cds_univ c.ok.open_dom [_]) fun t ht => ((h t ht).post hδ).one_dot

end

namespace ProbeBudget
variable [Params] {d : ProbeBudget}

/-- A reservoir with extra support `J`, through a time derivative if `δ`. -/
structure Basin (d : ProbeBudget) (δ : Prop) (J : Set ST) (r : Vec) (C : ℝ) : Prop
    extends d.Well r C where
  localize : MovingDomain.Inside d.D J r
  post : δ → ∀ t ∈ d.U, Post (d.L.day t) (1, 0) 1 r (d.stretch t * C)

/-- Negative currency. The extra localization is on representatives,
hence cuts down support for relatively closed `J`. -/
inductive Negative (d : ProbeBudget) (δ : Prop) (J : Set ST) (C : ℝ) : Vec → Prop where
  | soil {m} : d.Ship m → MovingDomain.Inside d.D J m → Sent δ d.L m C → Negative d δ J C m
  | wet {r} (h : d.Basin δ J r C) (i : Horiz) : Negative d δ J C (d.spill i r)
  | add {m n} : Negative d δ J C m → Negative d δ J C n → Negative d δ J C (m + n)
  | congr {m n} : Negative d δ J C m → EqOn n m d.D → Negative d δ J C n

variable {δ : Prop} {J : Set ST} {r m : Vec} {C C' : ℝ} {t : 𝓡}

lemma Basin.sent (h : d.Basin δ J r C) (ht : t ∈ d.U) :
    Sent δ (d.L.day t) r (d.stretch t * C) :=
  ⟨h.day _ ht, fun hd => h.post hd _ ht⟩

lemma Well.cost_zero_le (h : d.Well r C) (c : d.Climate) : 0 ≤ C :=
  nonneg_of_mul_nonneg_right (h.day _ c.timing.start).nonneg (c.stretch_pos c.timing.start)

lemma Basin.mono (h : d.Basin δ J r C) (c : d.Climate) (he : C ≤ C') : d.Basin δ J r C' :=
  { h with
    day t ht := (h.day t ht).mono (mul_le_mul_of_nonneg_left he (c.stretch_pos ht).le)
    post hd t ht := (h.post hd t ht).mono (mul_le_mul_of_nonneg_left he (c.stretch_pos ht).le) }

lemma Negative.nonneg (h : d.Negative δ J C m) (c : d.Climate) : 0 ≤ C := by
  induction h with
  | soil _ _ k => exact k.loan.nonneg
  | wet k _ => exact k.cost_zero_le c
  | add _ _ ih _ | congr _ _ ih => exact ih

lemma Negative.mono (h : d.Negative δ J C m) (c : d.Climate) (he : C ≤ C') :
    d.Negative δ J C' m := by
  induction h with
  | soil hf hi k => exact .soil hf hi (k.mono he)
  | wet k i => exact .wet (k.mono c he) i
  | add _ _ a b => exact a.add b
  | congr _ e ih => exact ih.congr e

lemma Negative.zero (hC : 0 ≤ C) : d.Negative δ J C 0 :=
  .soil Ship.zero Inside.zero (Sent.zero.mono hC)

lemma Negative.sum {ι : Type} (hC : 0 ≤ C) (s : Finset ι) {f : ι → Vec}
    (h : ∀ i, d.Negative δ J C (f i)) : d.Negative δ J C (∑ i ∈ s, f i) :=
  Finset.sum_induction f _ (fun _ _ => add) (.zero hC) (fun i _ => h i)

lemma Stream.debit {X} (h : d.Stream X m C) : d.Negative False univ C m := by
  obtain ⟨r, k, f⟩ := h.spill
  let n := ∑ i, d.spill i (r i)
  have wn : d.Negative False univ C n := Negative.sum f.loan.nonneg _ fun i =>
    .wet ⟨k i, fun _ _ _ => trivial, False.elim⟩ i
  have mf : d.Negative False univ C (m - n) :=
    .soil ⟨f.loan.filed, f.lit, f.inside⟩ (fun _ _ _ => trivial) ⟨f.loan, False.elim⟩
  exact sub_add_cancel m n ▸ mf.add wn

/-! ### Support and timing -/

section Support

omit [Params] in
lemma spill_inside (ho : IsOpen (d.D \ J)) (hin : MovingDomain.Inside d.D J r) (i : Horiz) :
    MovingDomain.Inside d.D J (d.spill i r) := by
  refine hin.of_local ho fun p _ he => ?_
  change Filter.EventuallyEq (nhds p) r (fun _ => 0) at he
  rw [spill_congr he, spill, anchored, dirDerivWithin_const, smul_zero, add_zero]

lemma Negative.inside (h : d.Negative δ J C m)
    (ho : IsOpen (d.D \ J)) : MovingDomain.Inside d.D J m := by
  induction h with
  | soil _ hi _ => exact hi
  | wet k i => exact spill_inside ho k.localize i
  | add _ _ a b => exact a.add b
  | congr _ e ih => exact ih.congr e

lemma Climate.spill_slice_zero {E : Type} {E₀ : ℕ → Type} [Model E E₀]
    [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]
    (c : d.Climate) {f : ST → E} {p : ST} (hp : p ∈ d.D) (hr : RegularAt f p)
    (h : ∀ y ∈ MovingDomain.fibre d.D p.1, f (p.1, y) = 0) (i : Horiz) :
    d.spill i f p = 0 := by
  have he : Filter.EventuallyEq (nhds p.2) (MovingDomain.freeze f p.1) (fun _ => 0) :=
    ((c.open_fibre _).isOpen.eventually_mem hp).mono fun _ hy => h _ hy
  rw [spill, show f p = 0 from h _ hp, smul_zero, add_zero,
    anchored, ← MovingDomain.dirDerivWithin_freeze hr,
    MovingDomain.dirDerivWithin_congr he, dirDerivWithin_const]

/-- Times when a reservoir may be present (all E, late in K). -/
def Flow (d : ProbeBudget) (t : 𝓡) : Prop := d.tier = .E ∨ (d.tier = .K ∧ t ∈ d.late)

lemma Flow.workday (f : d.Flow t) (ht : t ∈ d.U) : d.Workday t :=
  ⟨ht, f.imp id (fun h => late_active h.2)⟩

lemma Well.dry (h : d.Well r C) {p : ST} (hp : p ∈ d.D) (f : ¬d.Flow p.1) : r p = 0 := by
  cases he : d.tier with
  | E => exact (f (.inl he)).elim
  | P => exact h.zero he hp
  | K => exact (h.late (by simp [he])).eq_zero hp fun hk => f (.inr ⟨he, hk.2.1⟩)

end Support

variable [HarmonicTransfer.FarApart]

lemma Climate.dry (c : d.Climate) (ht : t ∈ d.U) (f : ¬d.Flow t)
    {p : ST} (hp : p ∈ (d.L.day t).dom) : ¬d.Flow p.1 :=
  fun h => f (h.imp id (fun ⟨k, l⟩ => ⟨k, (c.timing.same_late ht hp.2).mp l⟩))

lemma Climate.starry_wet (c : d.Climate) {m : Vec}
    (hd : ∀ p ∈ d.D, ¬d.Flow p.1 → m p = 0) : d.Starry m := by
  by_cases he : d.tier = .E
  · exact c.starry (by simp [he])
  exact c.starry_late fun p hp hn => hd p hp fun h => h.elim he (fun hl => hn (late_active hl.2))

lemma Climate.basin (c : d.Climate)
    (hr : RegularOn r d.D) (hi : MovingDomain.Inside d.D d.K r) (hj : MovingDomain.Inside d.D J r)
    (hd : ∀ p ∈ d.D, ¬d.Flow p.1 → r p = 0) (hc : 0 ≤ C)
    (hs : ∀ t ∈ d.U, Sent δ (d.L.day t) r (d.stretch t * C)) :
    d.Basin δ J r C where
  filed := (c.lineExtensionBound_days hr fun t ht => (hs t ht).loan.mono
    (mul_le_mul_of_nonneg_right (c.stretch_hi ht) hc)).filed
  lit := c.starry_wet hd
  inside := hi
  day t ht := (hs t ht).loan
  late h p hp hn := by
    have wet : d.Flow p.1 := by_contra fun nh => hn (hd p hp nh)
    exact ⟨hi hp hn, (wet.resolve_left h).2, trivial⟩
  zero h p hp := hd p hp (by simp [Flow, h])
  localize := hj
  post h t ht := (hs t ht).post h

lemma Well.spill_ship (h : d.Well r C) (c : d.Climate) (i : Horiz) : d.Ship (d.spill i r) where
  filed := (c.spill_bill h.toShip.glass.loan i).filed
  inside := spill_inside c.layout.complement h.inside i
  lit := c.starry_wet fun _ hp f => c.spill_slice_zero hp (c.germ (h.reg c) hp)
    (fun _ hy => h.dry hy f) i

lemma Negative.ship (h : d.Negative δ J C m) (c : d.Climate) : d.Ship m := by
  induction h with
  | soil k _ _ => exact k
  | wet k i => exact k.spill_ship c i
  | add _ _ a b => exact a.add b
  | congr _ e ih => exact ih.congr c e

lemma Negative.day (h : d.Negative δ J C m) (c : d.Climate) (ht : t ∈ d.U) :
    MovingDomain.LineExtensionBound (d.L.day t) m (d.tier.H * (d.stretch t * C)) := by
  induction h with
  | soil _ _ k => exact (k.loan.day t).mono (by ratify d.tier [k.loan.nonneg, c.stretch_lo ht])
  | wet k i => exact c.spill_day ht (k.day _ ht) i
  | add _ _ a b => exact a.add_same b
  | congr _ e ih => exact ih.congr fun _ hp => e hp.1

lemma Negative.loan (h : d.Negative δ J C m) (c : d.Climate) :
    MovingDomain.LineExtensionBound d.L m (d.tier.H * (d.tier.resolution * C)) :=
  c.lineExtensionBound_days ((h.ship c).reg c) fun _ ht => (h.day c ht).mono
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (c.stretch_hi ht) (h.nonneg c))
      d.tier.H_pos.le)

/-! ### Rendering horizontal spills as physical divergence

On days when a reservoir can be wet, the horizontal column β is
priced on the reciprocal scale. Conservative form of spill is
exactly what is needed to write the wet term as a divergence after
forming the tensor product.
-/

lemma Basin.pair (h : d.Basin δ J r C) (c : d.Climate) (i : Horiz) :
    Sent δ d.L (fun p => Matrix.vecMulVec (r p) (d.beta i p)) (d.tier.G ^ 2 * C) := by
  apply c.sent_days ((h.reg c).vecMulVec (c.beta_reg i))
  intro t ht
  have hc := h.cost_zero_le c
  by_cases f : d.Flow t
  · have b := c.beta_post (f.workday ht) i
    rw [flare_h i.property] at b
    exact ((h.sent ht).vecMulVec b.sent).mono (by ratify d.tier [hc, c.stretch_pos ht])
  · refine (Sent.zero.mono (mul_nonneg (sq_nonneg _) hc)).congr
      (c.ok.day ht).open_dom fun p hp => ?_
    rw [h.dry hp.1 (c.dry ht f hp), Matrix.zero_vecMulVec]; rfl

/-- Render in physical coordinates as a priced vector plus the divergence
of a priced tensor (all still represented on label space). -/
lemma Negative.physical (h : d.Negative δ J C m) (c : d.Climate) :
    ∃ n : Vec, ∃ Q : Stress,
      Sent δ d.L n (d.tier.G ^ 2 * C) ∧ Sent δ d.L Q (d.tier.G ^ 2 * C) ∧
      MovingDomain.Inside d.D (d.K ∩ J) n ∧ MovingDomain.Inside d.D (d.K ∩ J) Q ∧
      ∀ p ∈ d.D, m p = n p + MovingDomain.sdivY d.Y Q p := by
  have hc := h.nonneg c
  have price : C ≤ d.tier.G ^ 2 * C := by ratify d.tier [hc]
  induction h with
  | soil k i s =>
    refine ⟨_, fun _ => 0, s.mono price, Sent.zero.mono (hc.trans price), k.inside.inter i,
      Inside.zero, fun p _ => ?_⟩
    rw [MovingDomain.sdivY_const, add_zero]
  | wet h i =>
    refine ⟨fun _ => 0, _, Sent.zero.mono (hc.trans price),
      h.pair c i, Inside.zero, ?_, ?_⟩
    · refine (h.inside.inter h.localize).of_imp fun _ _ hz => ?_
      rw [hz, Matrix.zero_vecMulVec]
    · intro p hp
      rw [zero_add]
      exact c.spill_to_sdiv hp (c.germ (h.reg c) hp) i
  | add _ _ a b =>
    obtain ⟨n, Q, s, v, i, j, e⟩ := a
    obtain ⟨n', Q', s', v', i', j', e'⟩ := b
    refine ⟨_, _, s.add_same s', v.add_same v', i.add i', j.add j', fun p hp => ?_⟩
    rw [Pi.add_apply, e p hp, e' p hp, Pi.add_apply]
    rw [show Q + Q' = fun q => Q q + Q' q from rfl,
      MovingDomain.sdivY_add (c.germ (v.loan.reg c.sheet) hp) (c.germ (v'.loan.reg c.sheet) hp)]
    exact add_add_add_comm _ _ _ _
  | congr _ f ih =>
    obtain ⟨n, Q, s, v, i, j, e⟩ := ih
    exact ⟨n, Q, s, v, i, j, fun p hp => (f hp).trans (e p hp)⟩

lemma Negative.letter {core : Set AsymptoticVector3}
    (h : d.Negative True (d.late ×ˢ core) C m) (c : d.Climate) (hs : IsClosed core) :
    d.Letter core m (d.tier.G ^ 2 * C) where
  loan := by
    have hc := h.nonneg c
    refine LineExtensionBound.of_days c.journal_ok (by ratify d.tier [hc])
      (((h.ship c).reg c).mono c.yard_sub).ni ?_
    intro t ht
    rw [c.journal_day ht]
    have hd := h.day c ht.1
    rw [c.stretch_one ht, one_mul] at hd
    exact hd.mono (by ratify d.tier [hc])
  inside := (h.inside (c.ok.open_dom.sdiff (d.closed_late.prod hs))).mono c.yard_sub
  weak := by
    obtain ⟨n, Q, s, v, i, j, e⟩ := h.physical c
    have hf : 1 ≤ d.tier.flick := by ratify d.tier []
    exact ⟨n, Q, fun p hp => e p (c.yard_sub hp),
      ((s.post trivial).rate hf).restrict c.journal_sub,
      ((v.post trivial).rate hf).restrict c.journal_sub,
      fun _ hp hn => (i (c.yard_sub hp) hn).2, fun _ hp hn => (j (c.yard_sub hp) hn).2⟩

end ProbeBudget

end

/-!
## Horizontal commutators for the two impulse actions

We estimate on a whole ledger day and include a time derivative
on active days (`Window`). A horizontal derivative
of the zeroth-order coefficients gains one inverse stretch where reservoirs
are possible. This also
holds for Leray feedback commuted in conservative form: the pressure
commutator itself is affordable against skew, by moving-kernel estimates.
-/

section

variable [Scale] [Params]

namespace ProbeBudget

/-- Two actions on impulses; drive has the form time derivative +
advective (frame coupling) action − tint times feedback. -/
inductive Action
  | advect
  | feedback

section
variable (d : ProbeBudget) (a : Action)

/-- Coefficient. -/
def effect : Stress :=
  match a with
  | .advect => fun p => (d.A p)ᵀ
  | .feedback => d.B

/-- Operator before multiplying by coefficient. -/
def rayOp : Vec → Vec :=
  match a with
  | .advect => id
  | .feedback => d.light

def actOn (m : Vec) (p : ST) := d.effect a p *ᵥ d.rayOp a m p

/-- Commutator with spill. -/
def kick (r : Vec) (i : Horiz) : Vec :=
  d.spill i (d.actOn a r) - d.actOn a (d.spill i r)

/-- Cost through a day; also covers time derivative on active days. -/
abbrev Window (t : 𝓡) {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E]
    [NormedSpace 𝓡 E] (f : ST → E) (C : ℝ) :=
  Sent (t ∈ d.active) (d.L.day t) f C

end

variable {d : ProbeBudget} {r m n : Vec} {t : 𝓡} {C : ℝ}

namespace Climate
variable (c : d.Climate) (a : Action)
include c

lemma strain_regular : RegularOn d.A d.D := c.move.reg_strainY

lemma effect_reg : RegularOn (d.effect a) d.D := by
  have h := c.strain_regular
  cases a
  · exact h.transpose
  · exact h.transpose.sub h

lemma act_inside (hi : MovingDomain.Inside d.D d.K m) :
    MovingDomain.Inside d.D d.K (d.actOn a m) := by
  cases a
  · refine hi.of_imp fun p _ he => ?_
    change (d.A p)ᵀ *ᵥ m p = 0
    rw [he, Matrix.mulVec_zero]
  · refine c.ribbon.inside.of_imp fun p _ he => ?_
    change d.B p *ᵥ d.light m p = 0
    rw [he, Matrix.zero_mulVec]

lemma act_congr (he : EqOn m n d.D) : EqOn (d.actOn a m) (d.actOn a n) d.D := by
  intro p hp
  refine congrArg (d.effect a p *ᵥ ·) ?_
  cases a
  · exact he hp
  · exact c.light_congr p.2 fun _ hx => he hx

section
variable [NearlyInternal.ColKernelTheory]

lemma act_zero {p : ST} (hp : p ∈ d.D) (hm : ∀ x ∈ MovingDomain.fibre d.D p.1, m (p.1, x) = 0) :
    d.actOn a m p = 0 := by
  have hr : d.rayOp a m p = 0 := by
    cases a
    · exact hm p.2 hp
    · exact c.light_zero hm p.2
  rw [actOn, hr, Matrix.mulVec_zero]

lemma act_add (hm : d.Ship m) (hn : d.Ship n) :
    d.actOn a (m + n) = d.actOn a m + d.actOn a n := by
  funext p
  have hr : d.rayOp a (m + n) p = d.rayOp a m p + d.rayOp a n p := by
    cases a
    · rfl
    · exact c.light_add (hm.boat c _) (hn.boat c _) p.2
  rw [actOn, hr, Matrix.mulVec_add]
  rfl

end

/-! ### Coefficients -/

lemma anchored_simple {E : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    (hk : d.tier ≠ .K) (i) (f : ST → E) : d.anchored i f = Geo.dh i f := by
  funext p
  change dirDerivWithin univ (0, d.axis i p) f p = _
  rw [c.axis_simple hk]
  rfl

lemma strain_post : Post d.L (1, 0) 1 d.A d.tier.G :=
  Post.make c.sheet c.belt.grad (by rw [one_mul]; exact c.belt.dotGrad)

lemma skew_post : Post d.L (1, 0) 1 d.B d.tier.G :=
  c.strain_post.transpose.add_same c.strain_post.neg

lemma effect_post : Post d.L (1, 0) 1 (d.effect a) d.tier.G := by
  cases a
  · exact c.strain_post.transpose
  · exact c.skew_post

lemma skew_window (ht : t ∈ d.U) : d.Window t d.B (d.tier.G / d.stretch t) := by
  refine ⟨c.skew_day ht, fun hd => ?_⟩
  rw [c.stretch_one ⟨ht, hd⟩, div_one]
  exact c.skew_post.restrict (d.L.day_sub t)

lemma strain_anchored (ht : t ∈ d.U) (f : d.Flow t) (i : Horiz) :
    d.Window t (d.anchored i d.A) (d.tier.G / d.stretch t) := by
  apply Sent.make (c.ok.day ht).sheet
  · rcases f with he | ⟨hk, hl⟩
    · rw [c.anchored_simple (by simp [he]), stretch_E he]
      exact ((c.depth he).horiz t ht).hGrad i i.property
    · rw [stretch_other (by simp [hk]), div_one]
      exact (c.columns.anchor hk).grad t ⟨ht, late_active hl⟩ i i.property
  · intro hd
    rw [c.stretch_one ⟨ht, hd⟩, div_one]
    refine LineExtensionBound.congr
      (f := d.anchored i (MovingDomain.dot d.A)) ?_ fun _ hp =>
      c.dot_anchored hp.1 (c.germ c.strain_regular hp.1) i
    rcases f with he | ⟨hk, _⟩
    · rw [c.anchored_simple (by simp [he])]
      exact ((c.depth he).horiz t ht).h_dotGrad i i.property
    · exact (c.columns.anchor hk).gradDot t ⟨ht, hd⟩ i i.property

lemma effect_anchored (ht : t ∈ d.U) (f : d.Flow t) (i : Horiz) :
    d.Window t (d.anchored i (d.effect a)) (d.tier.G / d.stretch t) := by
  have b := c.strain_anchored ht f i
  have op := (c.ok.day ht).open_dom
  cases a
  · exact b.transpose.congr op fun _ hp =>
      (c.germ c.strain_regular hp.1).cdr.dirDerivWithin_transpose _
  · refine (b.transpose.add_same b.neg).congr op fun p hp => ?_
    have hr := c.germ c.strain_regular hp.1
    change dirDerivWithin univ _ (fun q => (d.A q)ᵀ - d.A q) p = _
    rw [hr.transpose.cdr.dirDerivWithin_sub hr.cdr, hr.cdr.dirDerivWithin_transpose]
    rfl

/-! ### Spill/light commutator

The commutator part of the moving-kernel budget applies to each
axis. Passing to the commutator with conservative spill amounts
to tacking on the trace-times-light term (`light_cross`).
-/

lemma axis_lips (ht : t ∈ d.U) (f : d.Flow t) (i : Horiz) :
    ∃ w : Vec,
      (∀ p ∈ (d.L.day t).dom, MovingDomain.frame d.Y p *ᵥ d.axis i p = w p) ∧
      (d.L.day t).Lips d.Y w d.tier.G ∧
      (d.L.day t).Lips d.Y (MovingDomain.dot w) d.tier.G := by
  rcases f with he | ⟨hk, hl⟩
  · have b := (c.depth he).horiz t ht
    rw [c.axis_simple (by simp [he])]
    exact ⟨_, fun _ hp => MovingDomain.frame_mulVec (c.move.regAt hp.1) _, b.lipH i i.property,
      b.lip_dot_h i i.property⟩
  · have b := c.columns.anchor hk
    have hd : t ∈ d.days := ⟨ht, late_active hl⟩
    exact ⟨_, fun _ _ => (beta_frame _ _).symm, b.lip t hd i i.property,
      b.lipDot t hd i i.property⟩

lemma axis_trace_post (i : Horiz) :
    Post d.L (1, 0) 1 (fun p => (MovingDomain.frame (d.axis i) p).trace) d.tier.G := by
  refine Post.make c.sheet (c.axis_div_bill i.property)
    (((LineExtensionBound.zero _).mono (by ratify d.tier [])).congr fun _ hp => ?_)
  exact static_dot (c.axis_trace_at hp i) fun _ => rfl

variable [HarmonicTransfer.FarApart] [NearlyInternal.ColKernelTheory]

lemma comm_window (ht : t ∈ d.U) (f : d.Flow t)
    (h : d.Ship m) (s : d.Window t m C) (i : Horiz) :
    d.Window t (MovingDomain.pullComm NearlyInternal.cLeray d.D d.Y (d.axis i) m)
      (d.tier.G ^ 2 * C) := by
  have p := passage_day c.pass_zero ht
  have b := h.lading c
  obtain ⟨w, e, l, z⟩ := c.axis_lips ht f i
  have v := c.axis_reg i
  have fv := ((c.axis_bill i.property).day t).filed
  have hc := s.loan.nonneg
  apply Sent.make p.ok.sheet
  · exact (MovingDomain.door_cLeray.cargo.lineExtensionBound_comm p b s.loan v fv e l).mono
      (by ratify d.tier [hc])
  · intro hd
    exact (MovingDomain.door_cLeray.cargo.lineExtensionBound_dot_comm p b s.loan (s.post hd).one_dot
      (c.ribbon.lips t ⟨ht, hd⟩) v fv e l z).mono (by ratify d.tier [hc])

lemma light_window (ht : t ∈ d.U) (h : d.Ship m) (s : d.Window t m C) :
    d.Window t (d.light m) (d.tier.G * C) := by
  have hc := s.loan.nonneg
  refine Sent.make (c.ok.day ht).sheet ((h.light_day c ht s.loan).mono (by ratify d.tier [hc]))
    fun hd => ?_
  rw [c.pull_light]
  exact (MovingDomain.door_cLeray.cargo.lineExtensionBound_dot
    (passage_day c.pass_zero ht) (h.lading c) s.loan
    (s.post hd).one_dot (c.ribbon.lips t ⟨ht, hd⟩)).mono (by ratify d.tier [hc])

lemma ray_window (ht : t ∈ d.U) (h : d.Ship m) (s : d.Window t m C) :
    d.Window t (d.rayOp a m) (d.tier.G * C) := by
  cases a
  · exact s.mono (by ratify d.tier [s.loan.nonneg])
  · exact c.light_window ht h s

lemma act_window (ht : t ∈ d.U) (h : d.Ship m) (s : d.Window t m C) :
    d.Window t (d.actOn a m) (d.tier.G ^ 2 * C) := by
  rw [sq, mul_assoc]
  exact ((c.effect_post a).restrict (d.L.day_sub t)).sent.mulVec (c.ray_window a ht h s)

omit [HarmonicTransfer.FarApart] in
lemma ray_reg (h : d.Ship m) : RegularOn (d.rayOp a m) d.D := by
  cases a
  · exact h.reg c
  · exact (h.light_bill c h.glass.loan).reg c.sheet

omit [HarmonicTransfer.FarApart] in
lemma act_reg (h : d.Ship m) : RegularOn (d.actOn a m) d.D :=
  (c.effect_reg a).mulVec (c.ray_reg a h)

lemma light_cross (ht : t ∈ d.U) (f : d.Flow t) (h : d.Ship m) (s : d.Window t m C)
    (i : Horiz) :
    d.Window t (d.spill i (d.light m) - d.light (d.spill i m)) (d.tier.G ^ 2 * C) := by
  have u := ((c.axis_trace_post i).restrict (d.L.day_sub t)).sent.smul (c.light_window ht h s)
  rw [← mul_assoc, ← sq] at u
  have e : d.spill i (d.light m) - d.light (d.spill i m) =
      MovingDomain.pullComm NearlyInternal.cLeray d.D d.Y (d.axis i) m +
        (fun p => (MovingDomain.frame (d.axis i) p).trace • d.light m p) := by
    rw [c.pull_light, c.pull_light]
    funext p
    exact add_sub_right_comm _ _ _
  rw [e]
  exact (c.comm_window ht f h s i).add_same u

/-! ### Spill/action commutator -/

variable {J : Set ST}

lemma kick_wet (ht : t ∈ d.U) (f : d.Flow t) (h : d.Basin True J r C) (i : Horiz) :
    d.Window t (d.kick a r i) (d.tier.G ^ 3 * C) := by
  have s : d.Window t r (d.stretch t * C) := (h.post trivial t ht).sent
  have hc := h.cost_zero_le c
  -- Derivative on the coefficient gains the inverse stretch.
  have k₁ := (c.effect_anchored a ht f i).mulVec (c.ray_window a ht h.toShip s)
  -- For Leray feedback there's a commutator with the projection;
  -- there the coefficient (skew) already has the inverse stretch.
  have k₂ : d.Window t
      (fun p => d.effect a p *ᵥ (d.spill i (d.rayOp a r) p - d.rayOp a (d.spill i r) p))
      (d.tier.G ^ 3 * C) := by
    cases a
    · simpa only [rayOp, id_eq, sub_self, Matrix.mulVec_zero] using
        (show d.Window t (fun _ => (0 : AsymptoticVector3)) (d.tier.G ^ 3 * C) from
          Sent.zero.mono (by ratify d.tier [hc]))
    · exact ((c.skew_window ht).mulVec (c.light_cross ht f h.toShip s i)).mono
        (by ratify d.tier [hc, c.stretch_pos ht])
  refine ((k₁.add k₂).mono (by ratify d.tier [hc, c.stretch_pos ht])).congr
    (c.ok.day ht).open_dom fun p hp => ?_
  rw [kick, Pi.sub_apply]
  unfold actOn
  rw [spill_mulVec (c.germ (c.effect_reg a) hp.1) (c.germ (c.ray_reg a h.toShip) hp.1),
    add_sub_assoc, ← Matrix.mulVec_sub]

lemma kick_reg (h : d.Well r C) (i : Horiz) : RegularOn (d.kick a r i) d.D :=
  (c.spill_reg c.ok.open_dom Subset.rfl (c.act_reg a h.toShip) i).sub
    (c.act_reg a (h.spill_ship c i))

omit [HarmonicTransfer.FarApart] in
lemma kick_dry (h : d.Well r C) (i : Horiz) {p : ST} (hp : p ∈ d.D)
    (f : ¬d.Flow p.1) : d.kick a r i p = 0 := by
  have hz : ∀ x ∈ MovingDomain.fibre d.D p.1, r (p.1, x) = 0 := fun _ hx => h.dry hx f
  apply sub_eq_zero.mpr
  exact (c.spill_slice_zero hp (c.germ (c.act_reg a h.toShip) hp)
    (fun _ hx => c.act_zero a hx hz) i).trans
    (c.act_zero a hp fun _ hx => c.spill_slice_zero hx (c.germ (h.reg c) hx) hz i).symm

lemma kick_window (ht : t ∈ d.U) (h : d.Basin True J r C) (i : Horiz) :
    d.Window t (d.kick a r i) (d.tier.G ^ 3 * C) := by
  by_cases f : d.Flow t
  · exact c.kick_wet a ht f h i
  · exact (Sent.zero.mono (by ratify d.tier [h.cost_zero_le c])).congr
      (c.ok.day ht).open_dom fun _ hp => c.kick_dry a h.toWell i hp.1 (c.dry ht f hp)

lemma kick_bill (h : d.Basin True J r C) (i : Horiz) :
    MovingDomain.LineExtensionBound d.L (d.kick a r i) (d.tier.G ^ 3 * C) :=
  c.lineExtensionBound_days (c.kick_reg a h.toWell i) fun _ ht => (c.kick_window a ht h i).loan

end Climate
end ProbeBudget

end

end PressureFeedback.StressInverse

end

end OAI.MathematicalPhysics.NavierStokes
