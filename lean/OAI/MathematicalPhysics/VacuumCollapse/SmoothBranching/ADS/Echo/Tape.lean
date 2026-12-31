module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.SolverCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.BoxStep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore

/-!
# Fixed-plan families

Even at a single palette setting, it pays to work with operations on
families, analytic arc conditions included. We can get strong Taylor
estimates using families at the same plan but depending on an
auxiliary scalar.

* `P.fixed k U`: fixed-plan families over a parameter set, testing
  all analytic arcs.
* `Tape p q`: analyticity and bound of price p on a scalar ball of
  valuation radius −q, or unit size if larger.
* `P.reel k q`: fixed-plan families over such a ball.

Example: having an operation F on small inputs g and wanting to
compare F(g) and F(j), say our input cost threshold is c
(we need to have price c) and g−j has price v. We take q = v−c,
and use the reel. The family x ↦ j + x • (g−j) will have the
required price c. The resulting output family has price p say;
it will satisfy the tape condition, and in particular we get
price p+v−c on F(g)−F(j), p+2(v−c) on the Taylor remainder.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Lab

/-! ## One-variable estimate -/

section

variable [Zoom]

def breadth (q : ℝ) : Set K :=
  {t | Price (-(max 0 q)) t}

structure Tape (p q : ℝ) {A : Type} [Prices A] [Arcs A] (f : K → A) : Prop where
  price (t) : t ∈ breadth q → Price p (f t)
  hol : Hol f (breadth q)

variable {p q : ℝ}

theorem zero_mem_breadth : 0 ∈ breadth q :=
  (Price.zero : Price (-(max 0 q)) (0 : K))

theorem breadth_disc : disc (-q) (0 : K) ⊆ breadth q := by
  intro t ht
  have h : High (-q) (t - 0) := ht
  rw [sub_zero] at h
  exact h.price.mono (neg_le_neg (le_max_right ..))

theorem one_mem_breadth : 1 ∈ breadth q :=
  (Price.one (A := K)).mono (neg_nonpos.mpr (le_max_left 0 q))

theorem delta_breadth : delta ⊆ breadth q :=
  fun _ ht => (show High 0 _ from ht).price.mono (neg_nonpos.mpr (le_max_left ..))

namespace Tape

variable {A : Type} [Prices A] [Arcs A] {f : K → A}

theorem arc (h : Tape p q f) : Arc f :=
  h.hol .id delta_breadth

variable [ArcTheory] [AddCommGroup A] [Module K A] [Cart A]

theorem slope (h : Tape p q f) : Price (p + q) (difZ f 0 1) := by
  have d := h.hol.mono breadth_disc
  simpa only [add_zero, sub_neg_eq_add] using
    d.price_difZ_disc (fun _ ht => h.price _ (breadth_disc ht)) mem_disc_self (Price.one (A := K))

theorem lip (h : Tape p q f) : Price (p + q) (f 1 - f 0) := by
  refine h.hol.price_sub_scaled h.price one_mem_breadth zero_mem_breadth fun t ht => ?_
  rw [sub_zero, smul_eq_mul, smul_eq_mul, zero_add, mul_one]
  exact ((show High 0 t from ht).price.mul (Price.mon _)).mono
    (by rw [zero_add]; exact neg_le_neg (le_max_right ..))

theorem quad (h : Tape p q f) : Price (p + 2*q) (f 1 - f 0 - difZ f 0 1) := by
  rcases le_or_gt q 0 with hq|hq
  · exact (h.lip.sub h.slope).mono (by linarith only [hq])
  have e : (1 : K) ∈ disc (-q) 0 := (by
    change High _ ((1 : K) - 0)
    rw [sub_zero]; exact Price.one.high (neg_neg_of_pos hq))
  have d := h.hol.mono breadth_disc
  simpa only [sub_zero, zero_sub, neg_neg] using
    d.price_sub_difZ_disc (fun _ ht => h.price _ (breadth_disc ht)) e
      (q := 0) (by rw [sub_zero]; exact Price.one)

end Tape
end

/-! ## Constant plan -/

variable [Request] [Design] [Block] [Loom]
variable {P : Plan} {k p q : ℝ}

section Fixed

variable {X R : Type} [Arcs X]

/-- Constant-plan family settings. -/
def Plan.fixed (P : Plan) (k : ℝ) (U : Set X) : Family X where
  k := k
  plan _ := P
  dom := U
  paths μ f := Arc μ ∧ Set.MapsTo μ delta U ∧ f = (fun _ => id)

variable [Reps X R] {U : Set X}

theorem Plan.Valid.fixed (h : P.Valid k) (U : Set X) : (P.fixed k U).Valid :=
  ⟨h.lower, fun _ _ => h, h.strip.joint U, fun hp => hp.2.1, by
    rintro μ _ ⟨-, -, rfl⟩; exact h.strip.slide⟩

section Item

variable {B T : Type} [Prices B] [Arcs B] [Reps B T] {f : X → B}

theorem Family.Item.hol_fixed (h : (P.fixed k U).Item p f) : Hol f U :=
  fun _ ha hm => h.arc ⟨ha, hm, rfl⟩

theorem Family.Item.of_fixed
    (hp : ∀ x ∈ U, Price p (f x)) (hl : LiftsOn f U) (ha : Hol f U) :
    (P.fixed k U).Item p f :=
  ⟨hp, hl, fun h => ha h.1 h.2.1⟩

end Item

variable {A T : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

section Bulk

theorem Plan.Bulk.fixed [Box.StepTheory] {f : TField A} (h : P.Bulk k f) (hp : PriceT p f)
    (U : Set X) : (P.fixed k U).Bulk p (fun _ => f) := by
  intro i
  refine ⟨fun _ _ => h i, fun _ _ θ x hx => Cart.price_iff.mp (hp θ x hx) i, ?_, ?_⟩
  · exact (h i).regular.liftsOn.comp LiftsOn.id.snd (fun _ hx => hx.2)
  · rintro μ _ ⟨-, -, rfl⟩ θ x -
    simp only [Box.turnT_id]
    exact .const _

variable [Box.StepTheory] {f : X → TField A}

theorem Family.Bulk.hol_fixed (h : (P.fixed k U).Bulk p f) (θ x) (hx : x ∈ kTube) :
    Hol (fun a => f a θ x) U := by
  intro μ ha hm
  simpa only [Box.turnT_id] using h.arc ⟨ha, hm, rfl⟩ θ x hx

theorem Family.Bulk.of_fixed [Reps A T] [AddCommGroup T] [Module ℝ T] [RepsCart A T]
    (h : ∀ a ∈ U, P.Bulk k (f a))
    (hp : ∀ a ∈ U, PriceT p (f a))
    (hj : JointT f U kTube)
    (ha : ∀ θ x, x ∈ kTube → Hol (fun a => f a θ x) U) : (P.fixed k U).Bulk p f := by
  refine .mk h hp hj ?_
  rintro μ _ ⟨ha', hm, rfl⟩ θ x hx
  simpa only [Box.turnT_id] using ha θ x hx ha' hm

end Bulk

section Face

theorem Plan.Face.fixed {f : WField A} (h : P.Face k f) (hp : Price p f)
    (U : Set X) : (P.fixed k U).Face p (fun _ => f) := by
  intro i
  refine ⟨fun _ _ => h i, fun _ _ θ x => Cart.price_iff.mp (hp θ x) i, ?_, ?_⟩
  · exact (h i).regular.liftsOn.comp LiftsOn.id.snd (fun _ hx => hx.2)
  · rintro μ _ ⟨-, -, rfl⟩ θ x
    simp only [Box.turnW_id]
    exact .const _

variable {f : X → WField A}

theorem Family.Face.hol_fixed (h : (P.fixed k U).Face p f) (θ x) :
    Hol (fun a => f a θ x) U := by
  intro μ ha hm
  simpa only [Box.turnW_id] using h.arc ⟨ha, hm, rfl⟩ θ x

theorem Family.Face.of_fixed [Reps A T] [AddCommGroup T] [Module ℝ T] [RepsCart A T]
    (h : ∀ a ∈ U, P.Face k (f a))
    (hp : ∀ a ∈ U, Price p (f a))
    (hj : JointW f U)
    (ha : ∀ θ x, Hol (fun a => f a θ x) U) : (P.fixed k U).Face p f := by
  refine .mk h hp hj ?_
  rintro μ _ ⟨ha', hm, rfl⟩ θ x
  simpa only [Box.turnW_id] using ha θ x ha' hm

end Face

namespace Plan

variable {σ : Speed} {g : LabTen} {v : WallTen}

theorem Run.fixed (h : P.Run k σ) (U : Set X) : (P.fixed k U).Run (fun _ => σ) :=
  ⟨h.valid.fixed U,
   .of_fixed (fun _ _ => h.speed) (.const _) (fun _ _ _ => .const _)⟩

theorem Signal.fixed (h : P.Signal k p v) (U : Set X) :
    (P.fixed k U).Signal p (fun _ => v) :=
  ⟨fun _ _ => h.signal, h.face.fixed h.price U⟩

variable [Box.StepTheory]

theorem Metric.fixed (h : P.Metric k σ p g) (U : Set X) :
    (P.fixed k U).Metric (fun _ => σ) p (fun _ => g) :=
  ⟨fun _ _ => h.ready, h.bulk.fixed h.price U⟩

theorem Variation.fixed (h : P.Variation k σ p g) (U : Set X) :
    (P.fixed k U).Variation (fun _ => σ) p (fun _ => g) :=
  ⟨fun _ _ => h.ready, h.bulk.fixed h.price U⟩

theorem Source.fixed (h : P.Source k p g) (U : Set X) :
    (P.fixed k U).Source p (fun _ => g) :=
  ⟨fun _ _ => h.ready, h.bulk.fixed h.price U⟩

end Plan

end Fixed

/-! ## Segments -/

/-- The tape family, containing points 0 and 1. -/
abbrev Plan.reel (P : Plan) (k q : ℝ) : Family K := P.fixed k (breadth q)

theorem Plan.Valid.reel (h : P.Valid k) (q) : (P.reel k q).Valid :=
  h.fixed _

theorem Family.Item.reel : (P.reel k q).Item (-(max 0 q)) id :=
  .of_fixed (fun _ h => h) .id .id

theorem Family.Item.tape {A T : Type} [Prices A] [Arcs A] [Reps A T] {f : K → A}
    (h : (P.reel k q).Item p f) : Tape p q f :=
  ⟨h.price, h.hol_fixed⟩

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

namespace Family.Bulk

variable [Box.StepTheory] {f : K → TField A}

theorem tape (h : (P.reel k q).Bulk p f) (θ x) (hx : x ∈ kTube) :
    Tape p q (fun t => f t θ x) :=
  ⟨fun t ht => h.price t ht θ x hx, h.hol_fixed θ x hx⟩

variable [ArcTheory]

theorem lip (h : (P.reel k q).Bulk p f) : PriceT (p+q) (f 1 - f 0) :=
  fun θ x hx => (h.tape θ x hx).lip

theorem quad (h : (P.reel k q).Bulk p f) {D : TField A}
    (hd : ∀ θ x, x ∈ kTube → difZ (fun t => f t θ x) 0 1 = D θ x) :
    PriceT (p + 2*q) (f 1 - f 0 - D) := by
  intro θ x hx
  simpa only [Pi.sub_apply, hd θ x hx] using (h.tape θ x hx).quad

end Family.Bulk

namespace Family.Face

variable {f : K → WField A}

theorem tape (h : (P.reel k q).Face p f) (θ x) :
    Tape p q (fun t => f t θ x) :=
  ⟨fun t ht => h.price t ht θ x, h.hol_fixed θ x⟩

variable [ArcTheory]

theorem lip (h : (P.reel k q).Face p f) : Price (p+q) (f 1 - f 0) :=
  fun θ x => (h.tape θ x).lip

theorem quad (h : (P.reel k q).Face p f) {D : WField A}
    (hd : ∀ θ x, difZ (fun t => f t θ x) 0 1 = D θ x) :
    Price (p + 2*q) (f 1 - f 0 - D) := by
  intro θ x
  simpa only [Pi.sub_apply, hd θ x] using (h.tape θ x).quad

end Family.Face

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo
