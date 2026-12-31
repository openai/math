module

public import OAI.MathematicalPhysics.NewtonianGravity.NC.NCAnalysisBasic
public import OAI.MathematicalPhysics.NewtonianGravity.NC.Bridges
import OAI.MathematicalPhysics.NewtonianGravity.NC.Bits

/-!
# Transport of evaluation, branching, random access

Transfer discrete closure rules to numerical computation. The context filter
and extension machinery is useful both ways:

* Quantifying over extensions lets us move to a context where convenient
  auxiliary quantities are available without losing earlier data.
* For instance, when evaluating an array entrywise (`EachV`), passing to the
  universal extension with index (`over`) gives one uniform algorithm. We can
  approximate at all indices simultaneously (`EachV.approx`).
-/

@[expose] public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.NC
open Filter
open scoped Topology

universe u v

variable {α : Type u} {C : Ctx α} {m : Mode}

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Coord X]
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Coord Y]
variable {E : α → Type} [∀ a, NormedAddCommGroup (E a)]
  [∀ a, NormedSpace ℝ (E a)] [∀ a, Coord (E a)]
variable {F : α → Type} [∀ a, NormedAddCommGroup (F a)]
  [∀ a, NormedSpace ℝ (F a)] [∀ a, Coord (F a)]

/-! Register predicates for the `nc` tactic. -/

attribute [nc_pred] RunsV Moderate Guarded
attribute [nc_alias] RunsR
attribute [nc_pred 3] GoodDim
attribute [nc_pred 1] NCAt
attribute [nc_pred 0 0 intro] NCConst
attribute [nc_pred 1 1 intro] NCOn
attribute [nc_pred 1 2 intro] RunsROn RunsVOn
attribute [nc_pred 0 2 intro] EachR EachV EachFinR EachFinV

attribute [nc high] Moderate.const Guarded.const
attribute [nc] RunsV.unword Moderate.mag Moderate.natCast Moderate.max Moderate.add
  Moderate.mul Moderate.pow Guarded.eps Guarded.mul Guarded.min

variable {β : Type v} {D : Ctx β} {p : β → α}

namespace GoodDim

@[nc high] theorem const (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [Coord X] :
    GoodDim m C (fun _ => X) :=
  ⟨Runs.const _, IsPoly.const _, Moderate.const _, Moderate.const _⟩

theorem lift (hE : GoodDim m C E) (he : Ext C D p) :
    GoodDim m D (fun b => E (p b)) :=
  ⟨hE.runs.lift he, he.poly hE.poly, hE.forward.lift he, hE.backward.lift he⟩

theorem of_runs {m'} (hE : GoodDim m C E) (hr : Runs m' C (fun a => Coord.d (E a))) :
    GoodDim m' C E :=
  ⟨hr, hE.poly, hE.forward, hE.backward⟩

theorem up (hE : GoodDim .nc C E) : GoodDim m C E :=
  hE.of_runs hE.runs.up

end GoodDim

namespace RunsV

variable {x y : ∀ a, E a}

theorem up (hx : RunsV .nc C x) : RunsV m C x := by
  intro k
  obtain ⟨w, hw, he⟩ := hx k
  exact ⟨w, hw.up, he⟩

theorem lift (hx : RunsV m C x) (he : Ext C D p) :
    RunsV m D (fun b => x (p b)) := by
  intro k
  obtain ⟨w, hw, ha⟩ := hx k
  refine ⟨_, hw.lift he, ?_⟩
  exact (he.tendsto.eventually ha).mono fun b h => by
    unfold Ctx.eps Ctx.mag
    rw [← he.n]
    exact h

variable {r s t : ℝ}

theorem more [Encode β] (hx : RunsV m C x) {z : α → β} (hz : C.Small z) :
    RunsV m (C.more z hz) x :=
  hx.lift (.more hz)

theorem supply [Encode β] {z : α → β} (hz : Runs m C z)
    (hx : RunsV .nc (C.more z hz.small) x) :
    RunsV m C x := by
  intro k
  obtain ⟨w, hw, he⟩ := hx k
  exact ⟨w, hz.supply hw, he⟩

theorem rate_supply [Encode β] {z : α → β} (hz : Runs (.rate s) C z)
    (hx : RunsV (.rate r) (C.more z hz.small) x)
    (hs : 0 ≤ s) (hr : 0 ≤ r) :
    RunsV (.rate (s+r)) C x := by
  intro k
  obtain ⟨w, hw, he⟩ := hx k
  exact ⟨w, hz.rate_supply hw hs hr, he⟩

private theorem feed_of {m' : Mode} (hx : RunsV m C x)
    (hp : Tendsto p D.l C.l) (hb : IsPoly D.l (fun b => C.n (p b)) D.n)
    (h : ∀ w : α → RWord, Runs m C w → Runs m' D (fun b => w (p b))) :
    RunsV m' D (fun b => x (p b)) := by
  intro k
  obtain ⟨j, hj⟩ := hb.trans (.base k)
  obtain ⟨w, hw, ha⟩ := hx j
  refine ⟨_, h w hw, ((hp.eventually ha).and hj).mono fun b hb => hb.1.trans ?_⟩
  exact inv_anti₀ (D.mag_pos k b) (pow_le_pow_right₀ one_le_two hb.2)

/-- As in discrete computation; also require that the original polynomial precisions
suffice after rescaling. -/
theorem feed (hx : RunsV .nc C x)
    (hp : Tendsto p D.l C.l) (hb : D.Poly (fun b => C.n (p b)))
    (hn : Runs m D (fun b => C.n (p b))) (hi : Runs m D (fun b => C.inp (p b)))
    (hb' : IsPoly D.l (fun b => C.n (p b)) D.n) :
    RunsV m D (fun b => x (p b)) :=
  feed_of hx hp hb' fun _ hw => hw.feed hp hb hn hi

theorem rate_feed (hx : RunsV (.rate r) C x)
    (hp : Tendsto p D.l C.l) (hb : RateBound D.l D.n t (fun b => C.n (p b)))
    (hn : Runs (.rate s) D (fun b => C.n (p b)))
    (hi : Runs (.rate s) D (fun b => C.inp (p b))) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hb' : IsPoly D.l (fun b => C.n (p b)) D.n) :
    RunsV (.rate (s+r*t)) D (fun b => x (p b)) :=
  feed_of hx hp hb' fun _ hw => hw.rate_feed hp hb hn hi hr hs

theorem of_false (h : ∀ᶠ _ in C.l, False) : RunsV m C x :=
  fun _ => ⟨fun _ => [], Runs.const _, h.mono fun _ ha => ha.elim⟩

theorem of_subtype {s : Set α} (hs : ∀ᶠ a in C.l, a ∈ s)
    (hx : RunsV m (C.pull Subtype.val) (fun a : s => x a)) :
    RunsV m C x := by
  classical
  intro k
  obtain ⟨w, hw, ha⟩ := hx k
  refine ⟨fun a => if h : a ∈ s then w ⟨a, h⟩ else [], Runs.of_subtype hs ?_, ?_⟩
  · exact hw.congr (Eventually.of_forall fun a => by rw [dite_eq_left a.property])
  filter_upwards [hs, eventually_comap.mp ha] with a hs hae
  rw [dite_eq_left hs]
  exact hae ⟨a, hs⟩ rfl

theorem cases {p : α → Prop} (hp : Runs m C p)
    (ht : RunsV m (C.on {a | p a}) x) (hf : RunsV m (C.on {a | ¬p a}) x) :
    RunsV m C x := by
  classical
  intro k
  obtain ⟨wt, hwt, hat⟩ := ht k
  obtain ⟨wf, hwf, haf⟩ := hf k
  refine ⟨_, hp.ite_on hwt hwf, ?_⟩
  filter_upwards [C.eventually_on.mp hat, C.eventually_on.mp haf] with a hat haf
  by_cases ha : p a
  · rw [ite_eq_left ha]; exact hat ha
  · rw [ite_eq_right ha]; exact haf ha

@[nc] theorem ite {p : α → Prop} [DecidablePred p] (hp : Runs m C p)
    (hx : RunsV m C x) (hy : RunsV m C y) :
    RunsV m C (fun a => if p a then x a else y a) :=
  cases hp
    ((hx.on _).congr (C.mem_on.mono fun _ h => (ite_eq_left h).symm))
    ((hy.on _).congr (C.mem_on.mono fun _ h => (ite_eq_right h).symm))

private theorem of_subtype_on {s : Set α}
    (h : RunsV m (C.pull Subtype.val) (fun a : s => x a)) :
    RunsV m (C.on s) x :=
  of_subtype C.mem_on (h.lift
    (Ext.of_pull ((Ext.on C s).trans (Ext.pull _ Subtype.val))))

/-- Dependent branching, evaluating on the corresponding subtypes. -/
@[nc] theorem dite {p : α → Prop} [DecidablePred p] (hp : Runs m C p)
    {x : ∀ a, p a → E a} {y : ∀ a, ¬p a → E a}
    (hx : RunsV m (C.pull Subtype.val) (fun a : {a // p a} => x a a.property))
    (hy : RunsV m (C.pull Subtype.val) (fun a : {a // ¬p a} => y a a.property)) :
    RunsV m C (fun a => if h : p a then x a h else y a h) :=
  cases hp
    (of_subtype_on (hx.congr (Eventually.of_forall fun a => (dite_eq_left a.property).symm)))
    (of_subtype_on (hy.congr (Eventually.of_forall fun a => (dite_eq_right a.property).symm)))

/-- Finitely many computable guards covering all valid cases suffice. -/
theorem cover [Finite β] {p : β → α → Prop} (hp : ∀ i, Runs m C (p i))
    (hc : ∀ᶠ a in C.l, ∃ i, p i a)
    (hx : ∀ i, RunsV m (C.on {a | p i a}) x) : RunsV m C x := by
  classical
  let := Fintype.ofFinite β
  have h' (s : Finset β) : RunsV m (C.on {a | ∃ i ∈ s, p i a}) x := by
    induction s using Finset.induction_on with
    | empty =>
      refine of_false (C.eventually_on.mpr (Eventually.of_forall fun _ h => ?_))
      obtain ⟨_, h, _⟩ := h
      exact Finset.notMem_empty _ h
    | insert i s _ ih =>
      refine cases ((hp i).on _) ?_ ?_
      · exact (hx i).lift (((Ext.on C _).trans (Ext.on _ _)).of_on (Ctx.mem_on _))
      · refine ih.lift (((Ext.on C _).trans (Ext.on _ _)).of_on ?_)
        refine (Ctx.eventually_on _).mpr (C.eventually_on.mpr
          (Eventually.of_forall fun a h hn => ?_))
        exact ((Finset.exists_mem_insert i s (fun j => p j a)).mp h).resolve_left hn
  exact (h' Finset.univ).lift ((Ext.refl C).of_on
    (hc.mono fun _ => Exists.imp fun _ h => ⟨Finset.mem_univ _, h⟩))

/-- Branch on a value of fixed finite type. -/
theorem finite_cases [Finite β] [Encode β] {i : α → β} (hi : Runs m C i)
    (h : ∀ j, RunsV m (C.on {a | i a = j}) x) :
    RunsV m C x :=
  cover (fun j => hi.eq (.const j)) (Eventually.of_forall fun _ => ⟨_, rfl⟩) h

theorem switch [Finite β] [Encode β] {x : ∀ a, β → E a} {i : α → β}
    (hx : ∀ j, RunsV m C (fun a => x a j)) (hi : Runs m C i) :
    RunsV m C (fun a => x a (i a)) :=
  finite_cases hi fun j =>
    ((hx j).on _).congr (C.mem_on.mono fun a h => congrArg (x a) (Eq.symm h))

end RunsV

namespace RunsR

variable {x y : α → X}

theorem up (hx : RunsR .nc C x) : RunsR m C x :=
  RunsV.up hx

theorem lift (hx : RunsR m C x) (he : Ext C D p) :
    RunsR m D (fun b => x (p b)) :=
  RunsV.lift hx he

variable {r s t : ℝ}

theorem more [Encode β] (hx : RunsR m C x) {z : α → β} (hz : C.Small z) :
    RunsR m (C.more z hz) x :=
  RunsV.more hx hz

theorem supply [Encode β] {z : α → β} (hz : Runs m C z)
    (hx : RunsR .nc (C.more z hz.small) x) :
    RunsR m C x :=
  RunsV.supply hz hx

theorem rate_supply [Encode β] {z : α → β} (hz : Runs (.rate s) C z)
    (hx : RunsR (.rate r) (C.more z hz.small) x)
    (hs : 0 ≤ s) (hr : 0 ≤ r) :
    RunsR (.rate (s+r)) C x :=
  RunsV.rate_supply hz hx hs hr

theorem feed (hx : RunsR .nc C x)
    (hp : Tendsto p D.l C.l) (hb : D.Poly (fun b => C.n (p b)))
    (hn : Runs m D (fun b => C.n (p b))) (hi : Runs m D (fun b => C.inp (p b)))
    (hb' : IsPoly D.l (fun b => C.n (p b)) D.n) :
    RunsR m D (fun b => x (p b)) :=
  RunsV.feed hx hp hb hn hi hb'

theorem rate_feed (hx : RunsR (.rate r) C x)
    (hp : Tendsto p D.l C.l) (hb : RateBound D.l D.n t (fun b => C.n (p b)))
    (hn : Runs (.rate s) D (fun b => C.n (p b)))
    (hi : Runs (.rate s) D (fun b => C.inp (p b))) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hb' : IsPoly D.l (fun b => C.n (p b)) D.n) :
    RunsR (.rate (s+r*t)) D (fun b => x (p b)) :=
  RunsV.rate_feed hx hp hb hn hi hr hs hb'

theorem of_false (h : ∀ᶠ _ in C.l, False) : RunsR m C x :=
  RunsV.of_false h

theorem of_subtype {s : Set α} (hs : ∀ᶠ a in C.l, a ∈ s)
    (hx : RunsR m (C.pull Subtype.val) (fun a : s => x a)) :
    RunsR m C x :=
  RunsV.of_subtype hs hx

theorem cases {p : α → Prop} (hp : Runs m C p)
    (ht : RunsR m (C.on {a | p a}) x) (hf : RunsR m (C.on {a | ¬p a}) x) :
    RunsR m C x :=
  RunsV.cases hp ht hf

theorem ite {p : α → Prop} [DecidablePred p] (hp : Runs m C p)
    (hx : RunsR m C x) (hy : RunsR m C y) :
    RunsR m C (fun a => if p a then x a else y a) :=
  RunsV.ite hp hx hy

theorem dite {p : α → Prop} [DecidablePred p] (hp : Runs m C p)
    {x : ∀ a, p a → X} {y : ∀ a, ¬p a → X}
    (hx : RunsR m (C.pull Subtype.val) (fun a : {a // p a} => x a a.property))
    (hy : RunsR m (C.pull Subtype.val) (fun a : {a // ¬p a} => y a a.property)) :
    RunsR m C (fun a => if h : p a then x a h else y a h) :=
  RunsV.dite hp hx hy

theorem finite_cases [Finite β] [Encode β] {i : α → β} (hi : Runs m C i)
    (h : ∀ j, RunsR m (C.on {a | i a = j}) x) :
    RunsR m C x :=
  RunsV.finite_cases hi h

theorem switch [Finite β] [Encode β] {x : α → β → X} {i : α → β}
    (hx : ∀ j, RunsR m C (fun a => x a j)) (hi : Runs m C i) :
    RunsR m C (fun a => x a (i a)) :=
  RunsV.switch hx hi

end RunsR

theorem NCConst.runsR {x : X} (hx : NCConst x) :
    RunsR m C (fun _ => x) :=
  (hx.runsR_nc C).up

/-! ### Evaluation and random access -/

variable {γ : Type u} {D₁ : Ctx γ} {p₁ : γ → α}

namespace RunsVOn

variable {f : ∀ a, E a → F a} {s : ∀ a, Set (E a)}

theorem apply (hf : RunsVOn m C f s)
    {x : ∀ a, E a} (hx : RunsV m C x) (he : ∀ᶠ a in C.l, x a ∈ s a) :
    RunsV m C (fun a => f a (x a)) :=
  hf (.refl C) hx he

theorem lift (hf : RunsVOn m C f s) (he : Ext C D₁ p₁) :
    RunsVOn m D₁ (fun b => f (p₁ b)) (fun b => s (p₁ b)) :=
  fun _ _ _ he' => hf (he.trans he')

theorem mono (hf : RunsVOn m C f s)
    {t : ∀ a, Set (E a)} (ht : ∀ᶠ a in C.l, t a ⊆ s a) :
    RunsVOn m C f t := by
  intro _ _ _ he _ hx ha
  exact hf he hx ((ha.and (he.tendsto.eventually ht)).mono fun _ h => h.2 h.1)

end RunsVOn

theorem RunsROn.v {f : α → X → Y} {s : α → Set X}
    (hf : RunsROn m C f s) : RunsVOn m C f s := hf

theorem RunsVOn.r {f : α → X → Y} {s : α → Set X}
    (hf : RunsVOn m C f s) : RunsROn m C f s := hf

namespace RunsROn

variable {f : α → X → Y} {s : α → Set X}

theorem apply (hf : RunsROn m C f s)
    {x : α → X} (hx : RunsR m C x) (he : ∀ᶠ a in C.l, x a ∈ s a) :
    RunsR m C (fun a => f a (x a)) :=
  hf.v.apply hx he

theorem lift (hf : RunsROn m C f s) (he : Ext C D₁ p₁) :
    RunsROn m D₁ (fun b => f (p₁ b)) (fun b => s (p₁ b)) :=
  hf.v.lift he

theorem mono (hf : RunsROn m C f s)
    {t : α → Set X} (ht : ∀ᶠ a in C.l, t a ⊆ s a) :
    RunsROn m C f t :=
  hf.v.mono ht

end RunsROn

variable {n : α → ℕ}

namespace EachV

variable {x : ∀ a, ℕ → E a}

theorem up (hx : EachV .nc C n x) : EachV m C n x := by
  intro _ _ _ he _ hi ha
  exact (hx he hi ha).up

theorem lift (hx : EachV m C n x) (he : Ext C D₁ p₁) :
    EachV m D₁ (fun b => n (p₁ b)) (fun b => x (p₁ b)) :=
  fun _ _ _ he' => hx (he.trans he')

theorem iff_over (hn : C.Small n) :
    EachV m C n x ↔ RunsV m (C.over n hn) (fun a => x a.1 a.2) :=
  ⟨fun hx => hx (.over hn) (.index hn)
      (C.eventually_over.mpr (Eventually.of_forall fun _ _ => id)),
    fun h _ _ _ he _ hi hil => h.lift (he.of_over hi hil)⟩

theorem approx (hx : EachV m C n x) (hn : C.Small n) (k : ℕ) :
    ∃ w, Each m C n w ∧ ∀ᶠ a in C.l, ∀ i, i < n a →
      dist (x a i) (unword (E a) (w a i)) ≤ C.eps k a := by
  obtain ⟨w, hw, ha⟩ := (iff_over hn).mp hx k
  exact ⟨fun a i => w (a, i), Each.of_over (f := fun a i => w (a, i)) hw, C.eventually_over.mp ha⟩

/-- For polynomially many options, the access index need not itself be NC. -/
theorem get (hx : EachV m C n x) (hn : Runs m C n) (hp : C.Poly n)
    {i : α → ℕ} (hi : Runs m C i) (hi' : ∀ᶠ a in C.l, i a < n a) :
    RunsV m C (fun a => x a (i a)) := by
  intro k
  obtain ⟨w, hw, ha⟩ := hx.approx hn.small k
  exact ⟨_, hw.get hp hi hi', (ha.and hi').mono fun _ h => h.1 _ h.2⟩

theorem fin (hx : EachV m C n x) : EachFinV m C n (fun a i => x a i.val) := by
  intro _ _ _ he i hi
  exact hx he hi (Eventually.of_forall fun _ => (i _).isLt)

end EachV

namespace EachFinV

variable {x : ∀ a, Fin (n a) → E a}

theorem up (hx : EachFinV .nc C n x) : EachFinV m C n x := by
  intro _ _ _ he i hi
  exact (hx he i hi).up

theorem lift (hx : EachFinV m C n x) (he : Ext C D₁ p₁) :
    EachFinV m D₁ (fun b => n (p₁ b)) (fun b => x (p₁ b)) :=
  fun _ _ _ he' => hx (he.trans he')

theorem nat (hx : EachFinV m C n x) :
    EachV m C n (fun a i => if h : i < n a then x a ⟨i, h⟩ else 0) := by
  intro _ D p he i hi hil
  refine RunsV.of_subtype (s := {b | i b < n (p b)}) hil ?_
  have e := Ext.pull D (Subtype.val (p := fun b => i b < n (p b)))
  exact (hx (he.trans e) (fun b => ⟨i b, b.property⟩) (hi.lift e)).congr
      (Eventually.of_forall fun b => by
        dsimp only
        rw [dite_eq_left (show i b < n (p b) from b.property)])

theorem get (hx : EachFinV m C n x) (hn : Runs m C n) (hp : C.Poly n)
    (i : ∀ a, Fin (n a)) (hi : Runs m C (fun a => (i a).val)) :
    RunsV m C (fun a => x a (i a)) :=
  (hx.nat.get hn hp hi (Eventually.of_forall fun a => (i a).isLt)).congr
    (Eventually.of_forall fun a => dite_eq_left (i a).isLt)

end EachFinV

theorem EachR.v {x : α → ℕ → X}
    (hx : EachR m C n x) : EachV m C n x := hx

theorem EachV.r {x : α → ℕ → X}
    (hx : EachV m C n x) : EachR m C n x := hx

namespace EachR

variable {x : α → ℕ → X}

theorem up (hx : EachR .nc C n x) : EachR m C n x :=
  hx.v.up

theorem lift (hx : EachR m C n x) (he : Ext C D₁ p₁) :
    EachR m D₁ (fun b => n (p₁ b)) (fun b => x (p₁ b)) :=
  hx.v.lift he

theorem iff_over (hn : C.Small n) :
    EachR m C n x ↔ RunsR m (C.over n hn) (fun a => x a.1 a.2) :=
  EachV.iff_over (x := x) hn

theorem approx (hx : EachR m C n x) (hn : C.Small n) (k : ℕ) :
    ∃ w, Each m C n w ∧ ∀ᶠ a in C.l, ∀ i, i < n a →
      dist (x a i) (unword X (w a i)) ≤ C.eps k a :=
  hx.v.approx hn k

theorem get (hx : EachR m C n x) (hn : Runs m C n) (hp : C.Poly n)
    {i : α → ℕ} (hi : Runs m C i) (hi' : ∀ᶠ a in C.l, i a < n a) :
    RunsR m C (fun a => x a (i a)) :=
  hx.v.get hn hp hi hi'

theorem fin (hx : EachR m C n x) : EachFinR m C n (fun a i => x a i.val) :=
  hx.v.fin

end EachR

theorem EachFinR.v {x : ∀ a, Fin (n a) → X}
    (hx : EachFinR m C n x) : EachFinV m C n x := hx

theorem EachFinV.r {x : ∀ a, Fin (n a) → X}
    (hx : EachFinV m C n x) : EachFinR m C n x := hx

namespace EachFinR

variable {x : ∀ a, Fin (n a) → X}

theorem up (hx : EachFinR .nc C n x) : EachFinR m C n x :=
  hx.v.up

theorem lift (hx : EachFinR m C n x) (he : Ext C D₁ p₁) :
    EachFinR m D₁ (fun b => n (p₁ b)) (fun b => x (p₁ b)) :=
  hx.v.lift he

theorem nat (hx : EachFinR m C n x) :
    EachR m C n (fun a i => if h : i < n a then x a ⟨i, h⟩ else 0) :=
  hx.v.nat

theorem get (hx : EachFinR m C n x) (hn : Runs m C n) (hp : C.Poly n)
    (i : ∀ a, Fin (n a)) (hi : Runs m C (fun a => (i a).val)) :
    RunsR m C (fun a => x a (i a)) :=
  hx.v.get hn hp i hi

end EachFinR

attribute [nc_via] RunsV.up GoodDim.up NCConst.runsR
attribute [nc_forward] RunsV.lift GoodDim.lift Moderate.lift Guarded.lift

end OAI.MathematicalPhysics.NewtonianGravity.NC
