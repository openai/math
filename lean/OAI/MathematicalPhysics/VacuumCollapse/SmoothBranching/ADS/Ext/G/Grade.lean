module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore

/-!
# Implicit solutions on a decreasing filtration

An elementary perturbation / Neumann-series argument in the form
we use for equations in profiles.

* A `Grade` tells us which elements have at least a given price.
  It need not cover all elements (e.g., we may want to describe fields
  of some regularity with given price lower bound); and elements with
  every price are considered zero (e.g., fields vanishing on the
  region of interest).
* The comparator `L` for an equation is to be invertible
  (`Grips`), with loss `loss` which can have either sign.
  The remainder has better price (`Slope`); its gain dominates
  the loss.
* Then the equation has a solution for sufficiently small right hand
  side, and a corresponding a priori / uniqueness estimate.
* We include a secant estimate for checking the gain of the remainder,
  using analytic planes in zoom calculus.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Filter
open scoped FastAdd

/-- A descending additive filtration. -/
structure Grade (A : Type) [AddCommGroup A] where
  fits : ℝ → A → Prop
  zero {p} : fits p 0
  sub {p x y} : fits p x → fits p y → fits p (x - y)
  mono {p q x} : fits p x → q ≤ p → fits q x

variable {A B X : Type} [AddCommGroup A] [AddCommGroup B]

namespace Grade
variable (P : Grade A)
variable {p : ℝ} {x y z : A}

theorem neg (h : P.fits p x) : P.fits p (-x) :=
  zero_sub x ▸ P.sub P.zero h

theorem add (hx : P.fits p x) (hy : P.fits p y) : P.fits p (x + y) :=
  sub_neg_eq_add x y ▸ P.sub hx (P.neg hy)

theorem sub_symm (h : P.fits p (x - y)) : P.fits p (y - x) :=
  neg_sub x y ▸ P.neg h

theorem sub_trans (h : P.fits p (x - y)) (g : P.fits p (y - z)) :
    P.fits p (x - z) :=
  sub_add_sub_cancel x y z ▸ P.add h g

theorem of_sub (h : P.fits p (x - y)) (g : P.fits p y) : P.fits p x :=
  sub_add_cancel x y ▸ P.add h g

def prod (Q : Grade B) : Grade (A × B) where
  fits p x := P.fits p x.1 ∧ Q.fits p x.2
  zero := ⟨P.zero, Q.zero⟩
  sub h g := ⟨P.sub h.1 g.1, Q.sub h.2 g.2⟩
  mono h e := ⟨P.mono h.1 e, Q.mono h.2 e⟩

def comap (g : B →+ A) : Grade B where
  fits p x := P.fits p (g x)
  zero := by rw [map_zero]; exact P.zero
  sub hx hy := by rw [map_sub]; exact P.sub hx hy
  mono h := P.mono h

end Grade

namespace Grade
variable (P : Grade A)

/-- Sequential completeness. -/
def Complete : Prop :=
  ∀ ⦃u : ℕ → A⦄, (∀ p, ∃ n, ∀ i ≥ n, ∀ j ≥ n, P.fits p (u i - u j)) →
    ∃ x, ∀ p, ∀ᶠ n in atTop, P.fits p (u n - x)

variable {P}

theorem Complete.series (h : P.Complete)
    (a : ℕ → ℝ) (hm : Monotone a) (ht : Tendsto a atTop atTop)
    {u : ℕ → A} (hs : ∀ n, P.fits (a n) (u (n+1) - u n)) :
    ∃ x, ∀ n, P.fits (a n) (x - u n) := by
  have he n i (hi : n ≤ i) : P.fits (a n) (u i - u n) := by
    induction i, hi using Nat.le_induction with
    | base => rw [sub_self]; exact P.zero
    | succ i hi ih => exact P.sub_trans (P.mono (hs i) (hm hi)) ih
  obtain ⟨x, hx⟩ := h (u := u) fun p =>
    let ⟨n, hn⟩ := (ht.eventually (eventually_ge_atTop p)).exists
    ⟨n, fun i hi j hj => P.mono (P.sub_trans (he n i hi) (P.sub_symm (he n j hj))) hn⟩
  exact ⟨x, fun n =>
    let ⟨i, h', hi⟩ := ((hx (a n)).and (eventually_ge_atTop n)).exists
    P.sub_trans (P.sub_symm h') (he n i hi)⟩

theorem Complete.prod {Q : Grade B} (h : P.Complete) (k : Q.Complete) :
    (P.prod Q).Complete := by
  intro u hu
  obtain ⟨a, ha⟩ := h (u := fun n => (u n).1) fun p =>
    let ⟨n, hn⟩ := hu p
    ⟨n, fun i hi j hj => (hn i hi j hj).1⟩
  obtain ⟨b, hb⟩ := k (u := fun n => (u n).2) fun p =>
    let ⟨n, hn⟩ := hu p
    ⟨n, fun i hi j hj => (hn i hi j hj).2⟩
  exact ⟨(a, b), fun p => (ha p).and (hb p)⟩

theorem Complete.comap (h : P.Complete) (g : B →+ A) (hg : Function.Surjective g) :
    (P.comap g).Complete := by
  intro u hu
  change (∀ p, ∃ n, ∀ i ≥ n, ∀ j ≥ n, P.fits p (g _)) at hu
  simp only [map_sub] at hu
  obtain ⟨x, hx⟩ := h (u := fun n => g (u n)) hu
  obtain ⟨y, rfl⟩ := hg x
  exact ⟨y, fun p => (hx p).mono fun n hn => show P.fits p (g _) from map_sub g .. ▸ hn⟩

theorem complete_pullback {Q : Grade B} (h : Q.Complete)
    (g : A →+ B) (hg : Function.Surjective g)
    (incl : ∀ ⦃p a⦄, P.fits p a → Q.fits p (g a))
    (closed : ∀ ⦃p x⦄, (∀ q, ∃ y, P.fits p y ∧ Q.fits q (g y - g x)) → P.fits p x) :
    P.Complete := by
  intro u hu
  obtain ⟨x, hx⟩ := (h.comap g hg) (u := u) fun p =>
    let ⟨n, hn⟩ := hu p
    ⟨n, fun i hi j hj => incl (hn i hi j hj)⟩
  refine ⟨x, fun p => ?_⟩
  obtain ⟨n, hn⟩ := hu p
  refine (eventually_ge_atTop n).mono fun i hi => closed fun q => ?_
  obtain ⟨j, hj, h'⟩ := ((eventually_ge_atTop n).and (hx q)).exists
  refine ⟨u i - u j, hn i hi j hj, ?_⟩
  rw [← map_sub, sub_sub_sub_cancel_left]
  exact (Q.comap g).sub_symm h'

variable [Prices B] [PriceGroup B]

def priced : Grade B where
  fits := Price
  zero := Price.zero
  sub := Price.sub
  mono := Price.mono

theorem priced_complete [PriceComplete B] : (priced : Grade B).Complete :=
  fun _ h => PriceCauchy.complete h

/-- Completeness for fields with regularity and price on a region.
`ev` can uncurry. Use e.g. with `Fringe.limit` for closedness. -/
theorem complete_fields [PriceComplete B] (S : Set X) (ev : A → X → B)
    (add : ∀ a b x, ev (a + b) x = ev a x + ev b x)
    (surj : Function.Surjective ev)
    (price : ∀ ⦃p a⦄, P.fits p a → ∀ x ∈ S, Price p (ev a x))
    (closed : ∀ ⦃p a⦄, (∀ q, ∃ b, P.fits p b ∧
      ∀ x ∈ S, Price q (ev b x - ev a x)) → P.fits p a) :
    P.Complete := by
  classical
  let g : A →+ (S → B) :=
    AddMonoidHom.mk' (fun a x => ev a x) fun a b => funext fun x => add a b x
  apply complete_pullback priced_complete g
  · intro v
    obtain ⟨a, ha⟩ := surj (fun x => if hx : x ∈ S then v ⟨x, hx⟩ else 0)
    exact ⟨a, funext fun x => show ev a x = v x by simp only [ha, dite_eq_left x.property]⟩
  · exact fun _ _ h x => price h x x.property
  · intro p a h
    apply closed; intro q
    obtain ⟨b, hb, hd⟩ := h q
    exact ⟨b, hb, fun x hx => hd ⟨x, hx⟩⟩

end Grade

/-- Inversion at bounded cost. Usually `L` is a linear operator,
at least on the quotient. `loss` pertains to inverse estimates;
forward cost need only be finite. -/
structure Grips (P : Grade A) (Q : Grade B) (L : A → B) (loss : ℝ) : Prop where
  bound : ∃ C : ℝ, ∀ ⦃p v⦄, P.fits p v → Q.fits (p-C) (L v)
  onto {p w} : Q.fits p w → ∃ v, P.fits (p-loss) v ∧ ∀ q, Q.fits q (L v - w)
  est {p q v} : P.fits q v → Q.fits p (L v) → P.fits (p-loss) v

/-- Secant estimate on the ball of price `r`. -/
def Slope (P : Grade A) (Q : Grade B) (f L : A → B) (r gain : ℝ) : Prop :=
  ∀ ⦃p⦄, r ≤ p → ∀ ⦃x v⦄, P.fits r x → P.fits p v →
    Q.fits (p+gain) (f (x+v) - f x - L v)

variable {P : Grade A} {Q : Grade B} {f L : A → B} {loss r gain : ℝ}

/-! ## Nonlinear inversion -/

namespace Slope
variable {p : ℝ} {w : B}

/-- The candidate inverse estimate transfers to `f`. -/
theorem est (s : Slope P Q f L r gain) (h : Grips P Q L loss) (gap : loss < gain)
    {x y} (hx : P.fits r x) (hy : P.fits r y) (he : Q.fits p (f x - f y)) :
    P.fits (p-loss) (x-y) := by
  by_contra bad
  -- Unless the estimate holds, applying the linear estimate to x-y
  -- upgrades the price each time by the size of the gap.
  let a (n : ℕ) := r + n * (gain-loss)
  have up n : P.fits (a n) (x-y) := by
    induction n with
    | zero => simpa [a] using P.sub hx hy
    | succ n ih =>
      have ha : r ≤ a n :=
        le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr gap.le))
      have hl := Q.sub_symm (s ha hy ih)
      rw [add_sub_cancel] at hl
      rcases le_total p (a n + gain) with hp|hp
      · exact (bad (h.est ih (Q.of_sub (Q.mono hl hp) he))).elim
      · rw [show a (n+1) = a n + gain - loss by simp only [a, Nat.cast_add,
          Nat.cast_one, add_mul, one_mul, add_sub_assoc, add_assoc]]
        exact h.est ih (Q.of_sub hl (Q.mono he hp))
  obtain ⟨n, hn⟩ := Archimedean.arch (p-loss-r) (sub_pos.mpr gap)
  rw [nsmul_eq_mul, sub_le_iff_le_add'] at hn
  exact bad (P.mono (up n) hn)

/-- Nonlinear inversion on the ball. -/
theorem onto (s : Slope P Q f L r gain) (h : Grips P Q L loss) (gap : loss < gain)
    (c : P.Complete) (hp : r + loss ≤ p) (hw : Q.fits p (f 0 - w)) :
    ∃ x, P.fits (p-loss) x ∧ ∀ q, Q.fits q (f x - w) := by
  -- At step n, error has price a(n)+loss; add a correction
  -- of price a(n), making the error a(n)+gain. Then pass to limit.
  let a (n : ℕ) := p - loss + n * (gain-loss)
  have a0 : a 0 = p-loss := by simp [a]
  have hm : Monotone a := fun n m e =>
    add_le_add le_rfl <| mul_le_mul_of_nonneg_right (Nat.cast_le.mpr e) (sub_nonneg.mpr gap.le)
  have ht : Tendsto a atTop atTop := tendsto_atTop_add_const_left _ _
    (tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.mpr gap))
  have ha n : r ≤ a n :=
    (show r ≤ a 0 by rwa [a0, le_sub_iff_add_le]).trans (hm n.zero_le)
  let X n := {x // P.fits r x ∧ Q.fits (a n + loss) (f x - w)}
  let init : X 0 := ⟨0, P.zero, by rwa [a0, sub_add_cancel]⟩
  have step (n : ℕ) (x : X n) : ∃ y : X (n+1), P.fits (a n) (y.val-x.val) := by
    obtain ⟨v, hv, e⟩ := h.onto (Q.sub_symm x.property.2)
    rw [add_sub_cancel_right] at hv
    have en : a (n+1)+loss = a n + gain := by
      simp only [a, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc, sub_add_cancel]
    have ey := Q.sub_trans (s (ha n) x.prop.1 hv) (e _)
    rw [sub_sub_sub_cancel_right] at ey
    exact ⟨⟨x.val + v, P.add x.prop.1 (P.mono hv (ha n)), by rwa [en]⟩,
      show P.fits _ (x.val + v - x.val) by rwa [add_sub_cancel_left]⟩
  choose stepper ok using step
  let u : (n : ℕ) → X n := Nat.rec init stepper
  obtain ⟨x, hx⟩ := c.series a hm ht (u := fun n => (u n).val) fun n => ok n (u n)
  refine ⟨x, ?_, fun q => ?_⟩
  · simpa only [a0, sub_zero] using show P.fits _ (x - 0) from hx 0
  obtain ⟨C, hC⟩ := h.bound
  obtain ⟨n, hn, hn', hn''⟩ := ((ht.eventually (eventually_ge_atTop (q-gain))).and
    ((ht.eventually (eventually_ge_atTop (q+C))).and
      (ht.eventually (eventually_ge_atTop (q-loss))))).exists
  have hy := s (ha n) (u n).prop.1 (hx n)
  rw [add_sub_cancel] at hy
  exact Q.sub_trans (Q.of_sub (Q.mono hy (sub_le_iff_le_add.mp hn))
    (Q.mono (hC (hx n)) (le_sub_iff_add_le.mpr hn')))
    (Q.mono (u n).prop.2 (sub_le_iff_le_add.mp hn''))

theorem solve (s : Slope P Q f L r gain) (h : Grips P Q L loss) (gap : loss < gain)
    (c : P.Complete) (hw : Q.fits (r + loss) (f 0)) :
    ∃ x, P.fits r x ∧ ∀ q, Q.fits q (f x) := by
  simpa only [add_sub_cancel_right, sub_zero] using
    s.onto h gap c le_rfl (w := 0) (by rwa [sub_zero])

theorem uniqueness (s : Slope P Q f L r gain) (h : Grips P Q L loss) (gap : loss < gain)
    {x y} (hx : P.fits r x) (hy : P.fits r y)
    (e : ∀ q, Q.fits q (f x - f y)) (q : ℝ) : P.fits q (x-y) := by
  simpa using s.est h gap hx hy (e (q+loss))

theorem mono (s : Slope P Q f L r gain) {r' g} (er : r ≤ r') (eg : g ≤ gain) :
    Slope P Q f L r' g := fun _ hp _ _ hx hv =>
  Q.mono (s (er.trans hp) (P.mono hx er) hv) (add_le_add le_rfl eg)

end Slope

namespace Grips

theorem mono (h : Grips P Q L loss) {k} (e : loss ≤ k) : Grips P Q L k where
  bound := h.bound
  onto hw :=
    let ⟨v, hv, eq⟩ := h.onto hw
    ⟨v, P.mono hv (sub_le_sub le_rfl e), eq⟩
  est hv he := P.mono (h.est hv he) (sub_le_sub le_rfl e)

/-- Global version (e.g. for the linear Neumann series). -/
theorem perturb (h : Grips P Q L loss) (c : P.Complete) (gap : loss < gain)
    (s : ∀ r, Slope P Q f L r gain) (zero : ∀ p, Q.fits p (f 0)) :
    Grips P Q f loss where
  bound := by
    obtain ⟨C, hC⟩ := h.bound
    refine ⟨max C (-gain), fun p v hv => ?_⟩
    have sv := s p le_rfl P.zero hv
    rw [zero_add] at sv
    exact Q.of_sub (Q.of_sub (Q.mono sv (by
      rw [← sub_neg_eq_add]
      exact sub_le_sub le_rfl (le_max_right ..)))
      (Q.mono (hC hv) (sub_le_sub le_rfl (le_max_left ..)))) (zero _)
  onto {p} _ hw := (s (p-loss)).onto h gap c (le_of_eq (sub_add_cancel ..)) (Q.sub (zero _) hw)
  est {p q v} hv he := by
    simpa using (s q).est h gap hv P.zero (Q.sub he (zero p))

theorem refl (P : Grade A) : Grips P P id 0 where
  bound := ⟨0, fun p v hv => by simpa⟩
  onto {p w} hw := ⟨w, by simpa, fun _ => by rw [id_eq, sub_self]; exact P.zero⟩
  est _ he := by simpa

end Grips

/-- A contraction on the ball of price `r`. -/
def Pulls (P : Grade A) (φ : A → A) (r gain : ℝ) : Prop :=
  ∀ ⦃p⦄, r ≤ p → ∀ ⦃x y⦄, P.fits r x → P.fits r y → P.fits p (x-y) →
    P.fits (p+gain) (φ x - φ y)

namespace Pulls
variable {φ : A → A}

theorem slope (s : Pulls P φ r gain) :
    Slope P P (fun x => x - φ x) id r gain := by
  intro p hp x v hx hv
  rw [id_eq, sub_sub_sub_comm, add_sub_cancel_left, sub_right_comm, sub_self, zero_sub]
  exact P.neg (s hp (P.add hx (P.mono hv hp)) hx (by rwa [add_sub_cancel_left]))

theorem fix (s : Pulls P φ r gain) (gap : 0 < gain) (c : P.Complete) (h : P.fits r (φ 0)) :
    ∃ x, P.fits r x ∧ ∀ q, P.fits q (x - φ x) :=
  s.slope.solve (.refl P) gap c (by simpa using P.neg h)

theorem est (s : Pulls P φ r gain) (gap : 0 < gain) {x y p}
    (hx : P.fits r x) (hy : P.fits r y) (ex : P.fits p (x - φ x)) (ey : P.fits p (y - φ y)) :
    P.fits p (x-y) := by
  simpa using s.slope.est (.refl P) gap hx hy (P.sub ex ey)

end Pulls

/-! ## Secant estimates

One way to obtain slopes is by looking at components of the equation
on analytic planes through the origin, using that admissible directions
can be amplified.
-/

section
variable [Zoom] [Module K A] [Module K B] [Prices B] [Arcs B] [Cart B]

/-- Test on a plane through 0 with directions amplified--or reduced--to
allow displacements x at parameter of price q and v at price p. -/
def SecantPlane (f : A → B) (s q : ℝ) (x : A) (p : ℝ) (v : A) : Prop :=
  let X := mon (-q) • x
  let V := mon (-p) • v
  let F := fun t : K × K => f (t.1 • X + t.2 • V)
  Hol F (disc 0 0) ∧ ∀ t ∈ disc 0 0, Price s (F t)

namespace SecantPlane
variable [ArcTheory] {p q s : ℝ} {x v : A}

/-- Estimates for displacement v from x, v as a differentiation
direction, and the secant error.
`x` is in the plane-disc; for estimates at `x+v` so is `v`. -/
theorem estimates (h : SecantPlane f s q x p v) (hq : 0 < q) :
    Price (s + p) (difZ f x v) ∧
    Price (s + p + q) (difZ f x v - difZ f 0 v) ∧
    (0 < p → Price (s + p) (f (x+v) - f x)) ∧
    (0 < p → Price (s + p + min q p) (f (x+v) - f x - difZ f 0 v)) := by
  let M : (K × K) →ₗ[K] A :=
    LinearMap.coprod (LinearMap.toSpanSingleton _ _ (mon (-q) • x))
      (LinearMap.toSpanSingleton _ _ (mon (-p) • v))
  let a : K × K := (mon q, 0)
  let b : K × K := (0, mon p)
  have pa : Price q a := .pair (.mon _) .zero
  have pa' : Price q (a - 0) := by rwa [sub_zero]
  have pb : Price p b := .pair .zero (.mon _)
  have ma : a ∈ disc 0 0 := mem_disc.mpr (pa'.high hq)
  have mab (hp : 0 < p) : a + b ∈ disc 0 0 := by
    rw [mem_disc, sub_zero]; exact (pa.high hq).add (pb.high hp)
  have pd : Price p (a+b-a) := by rwa [add_sub_cancel_left]
  have ea : M a = x := by
    change mon q • (_ : A) + (0 : K) • (_ : A) = _
    rw [zero_smul, add_zero, smul_smul, ← mon_add, add_neg_cancel, mon_zero, one_smul]
  have eb : M b = v := by
    change (0 : K) • (_ : A) + mon p • (_ : A) = _
    rw [zero_smul, zero_add, smul_smul, ← mon_add, add_neg_cancel, mon_zero, one_smul]
  have d u : difZ (f ∘ M) u b = difZ f (M u) v :=
    difZ_congr_line (.of_forall fun t => by rw [Function.comp_apply, map_add, map_smul, eb])
  have g : Hol (f ∘ M) (disc 0 0) := h.1
  have gp := fun u (hu : u ∈ disc 0 0) => g.price_difZ_disc h.2 hu pb
  refine ⟨?_, ?_, fun hp => ?_, fun hp => ?_⟩
  · simpa only [sub_zero, d, ea] using gp a ma
  · simpa only [sub_zero, d, ea, map_zero] using
      (g.hol_difZ_const (.disc ..) b).price_sub_disc gp ma mem_disc_self pa'
  · simpa only [sub_zero, Function.comp_apply, map_add, ea, eb] using
      g.price_sub_disc h.2 (mab hp) ma pd
  · have e := g.price_secant_disc h.2 ma (mab hp)
      (min_le_right q p) (pa'.mono (min_le_left ..)) pd
    rw [add_sub_cancel_left, d] at e
    simpa only [sub_zero, map_zero, Function.comp_apply, map_add, ea, eb] using e

theorem price_dif (h : SecantPlane f s q x p v) (hq : 0 < q) :
    Price (s+p) (difZ f x v) :=
  (h.estimates hq).1

theorem price_dif_sub (h : SecantPlane f s q x p v) (hq : 0 < q) :
    Price (s+p+q) (difZ f x v - difZ f 0 v) :=
  (h.estimates hq).2.1

theorem price_sub (h : SecantPlane f s q x p v) (hq : 0 < q) (hp : 0 < p) :
    Price (s+p) (f (x+v) - f x) :=
  (h.estimates hq).2.2.1 hp

theorem price_secant (h : SecantPlane f s q x p v) (hq : 0 < q) (hp : q ≤ p) :
    Price (s+p+q) (f (x+v) - f x - difZ f 0 v) := by
  rw [← min_eq_left hp]
  exact (h.estimates hq).2.2.2 (hq.trans_le hp)

end SecantPlane
end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
