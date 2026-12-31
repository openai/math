module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Neck.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDefs

/-!
# Laurent neck operations with parameters

This API extends `Theory`. We address liftability to actual raw
representatives (`LiftsOn`), integration, and analytic families (`Arc`).
These are **separate** concerns; for example, in the arc calculus there is
no need to separately check joint liftability with the parameter.

For the log-indicial solve, we include a nilpotence criterion detectable
locally in external parameter space, with uniformity on compact parameters
(e.g., a sphere). This matters because although each coefficient has a
Tate expansion, there need not be a uniform bound on the log degree
even modulo a fixed price.

For gap changes along arc families one can typically reduce to a fixed gap
by pointwise scaling (see `Both.scale`, `Both.outer_scale`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Neck

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

open Filter

local macro "∀cart " A:ident ", " e:term : term =>
  `(∀ {$A : Type} [AddCommGroup $A] [Module K $A] [Prices $A] [Arcs $A] [Cart $A], $e)

local macro "∀shape " A:ident R:ident ", " e:term : term =>
  `(∀cart $A, ∀ {$R : Type} [Reps $A $R] [AddCommGroup $R] [Module ℝ $R] [RepsCart $A $R],
    $e)
local macro "∀rep " X:ident S:ident ", " e:term : term =>
  `(∀ {$X $S : Type} [Reps $X $S], $e)

/-- Order `n` suffices to reduce a log coefficient by differentiation. -/
def Killed [Zoom] {A : Type} [AddCommGroup A] [Module K A] [Prices A]
    (p : ℝ) (n : ℕ) (g : K → A) : Prop :=
  ∀ z : K, Price 0 z → High p (prime^[n] g z)

class FamilyTheory : Prop where
  -- Tate, lifts and local nilpotence
  tate_lifts : ∀ [Zoom], ∀shape A R, ∀ {g : K → A},
    Tate g → LiftsOn g logDisk
  high : ∀ [Zoom], ∀cart A, ∀ {g : K → A} {p : ℝ},
    Tate g → (∀ z : K, Price 0 z → High p (g z)) →
    ∃ q : ℝ, p < q ∧ ∀ z : K, Price 0 z → Price q (g z)
  lifts_deriv : ∀ [Zoom], ∀shape A R, ∀rep X S,
    ∀ {U : Set X} {g : X → K → A}, (∀ x ∈ U, Tate (g x)) →
    LiftsOn (Function.uncurry g) (U ×ˢ logDisk) →
    LiftsOn (fun v => prime (g v.1) v.2) (U ×ˢ logDisk)
  lifts_unslope : ∀ [Zoom], ∀shape A R, ∀rep X S,
    ∀ {U : Set X} {g : X → K → A} {k : K}, (∀ x ∈ U, Tate (g x)) →
    LiftsOn (Function.uncurry g) (U ×ˢ logDisk) → RootOK k →
    LiftsOn (fun v => unslope k (g v.1) v.2) (U ×ˢ logDisk)
  detect_killed : ∀ [Zoom], ∀shape A R, ∀rep X S,
    ∀ {U : Set X} {g : X → K → A}, (∀ x ∈ U, Tate (g x)) →
    LiftsOn (Function.uncurry g) (U ×ˢ logDisk) →
    ∀ p n, DetectOn U (fun x => Killed p n (g x))

  killed_compact : ∀ [Zoom], ∀shape A R, ∀rep X S,
    ∀ {U : Set X} {g : X → K → A}, (∀ x ∈ U, Tate (g x)) →
    LiftsOn (Function.uncurry g) (U ×ˢ logDisk) → CompactZ U →
    ∀ p, ∀ᶠ n in atTop, ∀ x ∈ U, Killed p n (g x)

  -- Laurent, lifts
  lifts_synth : ∀ [Zoom], ∀shape A R, ∀rep X S,
    ∀ {U : Set X} {e : X → K} {a : X → ℤ → K → A},
    LiftsOn e U → (∀ u ∈ U, Table (a u)) →
    (∀ j, LiftsOn (fun v => a v.1 j v.2) (U ×ˢ logDisk)) →
    (∃ p : ℝ, ∀ u ∈ U, ∀ j (z : K), Price 0 z → Price p (a u j z)) →
    LiftsOn (fun v : X × K => synth (e v.1) (a v.1) v.2) {v | v.1 ∈ U ∧ v.2 ∈ belt (e v.1)}
  lifts : ∀ [Zoom], ∀shape A R, ∀ {e : K} {f : K → A},
    Both e f → LiftsOn f (belt e)
  lifts_coeff : ∀ [Zoom], ∀shape A R, ∀rep X S,
    ∀ {U : Set X} {e : X → K} {f : X → K → A},
    LiftsOn e U → (∀ u ∈ U, Both (e u) (f u)) →
    LiftsOn (Function.uncurry f) {v | v.1 ∈ U ∧ v.2 ∈ belt (e v.1)} →
    ((∀ u ∈ U, 0 < e u) ∨ (∀ u ∈ U, e u = 0)) →
    ∀ j, LiftsOn (fun v => coeff (e v.1) (f v.1) j v.2) (U ×ˢ logDisk)
  lifts_outer : ∀ [Zoom], ∀shape A R, ∀rep X S,
    ∀ {U : Set X} {e : X → K} {f : X → K → A},
    LiftsOn e U → (∀ u ∈ U, Both (e u) (f u)) →
    LiftsOn (Function.uncurry f) {v | v.1 ∈ U ∧ v.2 ∈ belt (e v.1)} →
    (∀ u ∈ U, 0 < e u) →
    (∃ p : ℝ, ∀ u ∈ U, ∀ x ∈ belt (e u), Price p (f u x)) →
    ∀ {x : X → K}, LiftsOn x U → (∀ u ∈ U, 0 < x u) →
    LiftsOn (fun u => f u (x u)) {u ∈ U | High 0 (e u / x u)} →
    LiftsOn (fun u => outer (e u) (f u) (x u)) U

  -- Arcs and transverse derivatives
  tate_difZ : ∀ [Zoom], ∀cart A, ∀ {X : Type} [AddCommGroup X] [Module K X]
    {f : X → K → A} {u v : X},
    (∀ t ∈ delta, Tate (f (u + t • v))) →
    (∀ z : K, Price 0 z → Arc (fun t : K => f (u + t • v) z)) →
    Tate (fun z => difZ (fun x => f x z) u v)
  arc_unslope : ∀ [Zoom], ∀cart A, ∀ {g : K → K → A} {k : K},
    (∀ t ∈ delta, Tate (g t)) →
    (∀ z : K, Price 0 z → Arc (fun t => g t z)) → RootOK k →
    ∀ z, Arc (fun t => unslope k (g t) z)
  both_difZ : ∀ [Zoom], ∀cart A, ∀ {X : Type} [AddCommGroup X] [Module K X]
    {e : K} {f : X → K → A} {u v : X},
    (∀ t ∈ delta, Both e (f (u + t • v))) →
    (∀ x ∈ belt e, Arc (fun t : K => f (u + t • v) x)) →
    Both e (fun x => difZ (fun w => f w x) u v)

  coeff_difZ : ∀ [Zoom], ∀cart A, ∀ {X : Type} [AddCommGroup X] [Module K X]
    {e : K} {f : X → K → A} {u v : X},
    (∀ t ∈ delta, Both e (f (u + t • v))) →
    (∀ x ∈ belt e, Arc (fun t : K => f (u + t • v) x)) →
    ∀ j z, coeff e (fun x => difZ (fun w => f w x) u v) j z =
      difZ (fun w => coeff e (f w) j z) u v
  arc_coeff : ∀ [Zoom], ∀cart A, ∀ {e : K} {f : K → K → A},
    (∀ t ∈ delta, Both e (f t)) →
    (∀ x ∈ belt e, Arc (fun t => f t x)) →
    ∀ j z, Arc (fun t => coeff e (f t) j z)
  arc_synth : ∀ [Zoom], ∀cart A, ∀ {a : K → ℤ → K → A},
    (∀ t ∈ delta, Table (a t)) →
    (∀ j (z : K), Price 0 z → Arc (fun t => a t j z)) →
    ∀ {e x : K}, x ∈ belt e → Arc (fun t => synth e (a t) x)
  arc_outer : ∀ [Zoom], ∀cart A, ∀ {e : K} {f : K → K → A},
    (∀ t ∈ delta, Both e (f t)) →
    (∀ x ∈ belt e, Arc (fun t => f t x)) →
    0 < e →
    ∀ {x : K → K}, Arc x → 0 < x 0 → (∀ t ∈ delta, Price 0 (x t / x 0)) →
    (High 0 (e / x 0) → Arc (fun t => f t (x t))) →
    Arc (fun t => outer e (f t) (x t))

  -- Integration
  tate_integralZ : ∀ [Zoom], ∀shape A R, ∀rep X S,
    ∀ {μ : MeasureZ X} [μ.Finite] {f : X → K → A},
    (∀ u ∈ μ.set, Tate (f u)) →
    LiftsOn (Function.uncurry f) (μ.set ×ˢ logDisk) →
    Tate (fun z => ∫ᶻ u, f u z ∂μ)
  both_integralZ : ∀ [Zoom], ∀shape A R, ∀rep X S,
    ∀ {μ : MeasureZ X} [μ.Finite] {e : K} {f : X → K → A},
    Gap e → (∀ u ∈ μ.set, Both e (f u)) →
    LiftsOn (Function.uncurry f) (μ.set ×ˢ belt e) →
    (∃ p : ℝ, ∀ u ∈ μ.set, ∀ x ∈ belt e, Price p (f u x)) →
    Both e (fun x => ∫ᶻ u, f u x ∂μ)
  coeff_integralZ : ∀ [Zoom], ∀shape A R, ∀rep X S,
    ∀ {μ : MeasureZ X} [μ.Finite] {e : K} {f : X → K → A},
    Gap e → (∀ u ∈ μ.set, Both e (f u)) →
    LiftsOn (Function.uncurry f) (μ.set ×ˢ belt e) →
    (∃ p : ℝ, ∀ u ∈ μ.set, ∀ x ∈ belt e, Price p (f u x)) →
    ∀ j z, coeff e (fun x => ∫ᶻ u, f u x ∂μ) j z =
      ∫ᶻ u, coeff e (f u) j z ∂μ

  -- Additional closure properties
  /-- Pointwise strict valuation inequality becomes uniform on closed
  subannuli. -/
  high_uniform : ∀ [Zoom], ∀cart A, ∀ {e : K} {f : K → A} {p : ℝ},
    Both e f → (∀ x ∈ belt e, High p (f x)) →
    ∀ r : ℝ, 0 < r → ∃ q : ℝ, p < q ∧
      ∀ x ∈ belt e, Price r x → Price r (e / x) → Price q (f x)

  /-- Substitute a small Laurent argument into an arc of Laurent
  expansions. -/
  both_substitute : ∀ [Zoom], ∀cart A, ∀ {e : K} {f : K → K → A},
    (∀ t ∈ delta, Both e (f t)) →
    (∀ x ∈ belt e, Arc (fun t => f t x)) →
    (∃ p : ℝ, ∀ t ∈ delta, ∀ x ∈ belt e, Price p (f t x)) →
    ∀ {b : K → K}, Both e b → Set.MapsTo b (belt e) delta →
    Both e (fun x => f (b x) x)
  /-- Converse for the Euler derivative; a criterion for primitive
  closure. Liftability here is essential. -/
  both_of_euler : ∀ [Zoom], ∀shape A R, ∀ {e : K} {F f : K → A},
    LiftsOn F (belt e) → (∀ x ∈ belt e, HasDifZ F x x (f x)) →
    Both e f → Both e F

namespace Tate
export FamilyTheory (tate_lifts high)
end Tate
namespace Both
export FamilyTheory (lifts high_uniform)
end Both
export FamilyTheory
  (lifts_deriv lifts_unslope detect_killed killed_compact
   lifts_synth lifts_coeff lifts_outer
   tate_difZ arc_unslope both_difZ coeff_difZ arc_coeff arc_synth arc_outer
   tate_integralZ both_integralZ coeff_integralZ both_substitute both_of_euler)

variable [Zoom] {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {e : K} {p : ℝ}

section
variable [TateTheory]

theorem Tate.prime_iterate {g : K → A} (hg : Tate g) (n : ℕ) : Tate (prime^[n] g) := by
  induction n with
  | zero => exact hg
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.deriv

theorem Tate.killed_mono [FamilyTheory] {g : K → A} (hg : Tate g) {n : ℕ} (hn : Killed p n g)
    {m : ℕ} (hm : n ≤ m) : Killed p m g := by
  induction m, hm using Nat.le_induction with
  | base => exact hn
  | succ m _ ih =>
    have h := hg.prime_iterate m
    obtain ⟨q,hq,hp⟩ := h.high ih
    intro z hz
    rw [Function.iterate_succ_apply']
    exact (h.price_deriv hp z hz).high hq

theorem Tate.eventually_killed {g : K → A} (hg : Tate g) (p : ℝ) :
    ∀ᶠ n in atTop, Killed p n g :=
  let ⟨_,hq⟩ := exists_gt p
  (hg.nil _).mono fun _ h z hz => (h z hz).high hq

end

/-! ### Composition -/

section
variable [ExpansionTheory] [FamilyTheory]

theorem Both.arc_comp {b : K → K} (hb : Both e b) (hd : Set.MapsTo b (belt e) delta)
    {f : K → A} (hf : Arc f) (hp : ∃ p : ℝ, ∀ t ∈ delta, Price p (f t)) :
    Both e (fun x => f (b x)) :=
  let ⟨p,hp⟩ := hp
  both_substitute (f := fun t _ => f t) (fun _ _ => .const hb.gap _) (fun _ _ => hf)
    ⟨p,fun t ht _ _ => hp t ht⟩ hb hd

theorem Both.inv_of_near_one [ArcTheory] {f : K → K} (hf : Both e f)
    (hd : ∀ x ∈ belt e, High 0 (f x - 1)) :
    Both e (fun x => (f x)⁻¹) := by
  have h (t : K) (ht : t ∈ delta) : ExactPrice 0 (1+t) := ExactPrice.one.add ht
  have ha : Arc (fun t : K => (1+t)⁻¹) :=
    Arc.inv (.add (.const _) .id) (fun t ht => (h t ht).price) (h _ zero_mem_delta).low
  refine ((hf.sub (.const hf.gap 1)).arc_comp (fun x hx => hd x hx)
    ha ⟨-0,fun t ht => (h t ht).inv.price⟩).congr (fun x _ => ?_)
  simp only [add_sub_cancel]

theorem Both.comp_mul [NeckTheory] {f : K → A} (hf : Both e f) {b : K → K}
    (hb : Both e b) (hd : Set.MapsTo b (belt e) delta) :
    Both e (fun x => f (x * (1 + b x))) := by
  obtain ⟨p,hp⟩ := hf.bound
  refine both_substitute (f := fun t x => f (x * (1 + t))) ?_
    (fun x hx => hf.arc hx)
    ⟨p,fun _ ht _ hx => hp _ (belt_window hx ht)⟩ hb hd
  intro t ht
  have h : ExactPrice 0 (1+t) := ExactPrice.one.add ht
  refine (hf.scale hf.gap (u := 1+t) (v := (1+t)⁻¹) ?_
    (pos_in_window ht) h.price ?_).congr (fun x _ => congrArg f (mul_comm _ _))
  · rw [mul_inv_cancel₀ h.ne_zero, one_mul]
  · simpa only [neg_zero] using h.inv.price

variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

/-- Vector-parameter substitution, by one coordinate at a time. -/
theorem both_substitute_disc {f : A → K → B} {r : ℝ} {a : A}
    (hf : ∀ y ∈ disc r a, Both e (f y))
    (ha : ∀ x ∈ belt e, Hol (fun y => f y x) (disc r a))
    (hp : ∃ p : ℝ, ∀ y ∈ disc r a, ∀ x ∈ belt e, Price p (f y x))
    {b : K → A} (hb : Both e b) (hd : Set.MapsTo b (belt e) (disc r a)) :
    Both e (fun x => f (b x) x) := by
  classical
  let := Fintype.ofFinite (Cart.Index A)
  obtain ⟨p,hp⟩ := hp
  let v (s : Finset (Cart.Index A)) (x : K) : A :=
    ∑ i ∈ s, Cart.coord (b x - a) i • Cart.unit i
  have cv (i : Cart.Index A) {x : K} (hx : x ∈ belt e) :
      High r (Cart.coord (b x - a) i) :=
    Cart.high_iff.mp (hd hx) i
  have mv (s : Finset (Cart.Index A)) {x : K} (hx : x ∈ belt e) {y : A} (hy : y ∈ disc r a) :
      y + v s x ∈ disc r a := by
    refine disc_subset hy (add_mem_disc (.sum fun i _ => ?_))
    simpa only [add_zero] using (cv i hx).smul_price (Cart.price_unit i)
  have aux (s : Finset (Cart.Index A)) :
      ∀ y ∈ disc r a, Both e (fun x => f (y + v s x) x) := by
    induction s using Finset.induction_on with
    | empty =>
      simpa only [v, Finset.sum_empty, add_zero] using hf
    | insert i s hi ih =>
      intro y hy
      let w := mon r • Cart.unit i
      have pw : Price r w := by
        simpa only [add_zero,w] using (Price.mon r).smul (Cart.price_unit i)
      have mw : Set.MapsTo (fun t : K => y + t • w) delta (disc r a) :=
        fun _ ht => disc_subset hy (mapsTo_line_disc y pw ht)
      let c := fun x => (mon r)⁻¹ • Cart.coord (b x - a) i
      have hc : Both e c := ((hb.sub (.const hb.gap _)).coord i).const_smul _
      have dc : Set.MapsTo c (belt e) delta := by
        intro x hx
        simpa only [mem_delta,c,neg_add_cancel] using
          (ExactPrice.mon r).inv.price.smul_high (cv i hx)
      have H := both_substitute (f := fun t x => f (y + t • w + v s x) x)
        (fun _ ht => ih _ (mw ht))
        (fun x hx => ha x hx ((Arc.line y w).add (.const _))
          (fun _ ht => mv s hx (mw ht)))
        ⟨p,fun _ ht _ hx => hp _ (mv s hx (mw ht)) _ hx⟩ hc dc
      refine H.congr (fun x _ => ?_)
      have eq : c x • w = Cart.coord (b x - a) i • Cart.unit i := by
        dsimp only [w,c]
        rw [smul_smul, smul_eq_mul, mul_comm (mon r)⁻¹, mul_assoc,
          inv_mul_cancel₀ (mon_pos r).ne', mul_one]
      simp only [eq, v, add_assoc, Finset.sum_insert hi]
  simpa only [v, Cart.sum_coord, add_sub_cancel] using aux Finset.univ a mem_disc_self

theorem Both.hol_comp {b : K → A} (hb : Both e b) {f : A → B} {r : ℝ} {a : A}
    (hf : Hol f (disc r a)) (hd : Set.MapsTo b (belt e) (disc r a))
    (hp : ∃ p : ℝ, ∀ y ∈ disc r a, Price p (f y)) :
    Both e (fun x => f (b x)) :=
  let ⟨p,hp⟩ := hp
  both_substitute_disc (f := fun y _ => f y) (fun _ _ => .const hb.gap _)
    (fun _ _ => hf) ⟨p,fun y hy _ _ => hp y hy⟩ hb hd

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Neck
