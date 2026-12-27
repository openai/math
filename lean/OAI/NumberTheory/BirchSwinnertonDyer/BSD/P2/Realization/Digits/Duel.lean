module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits.Expressions
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits.TrackAPI

/-!
# The two-play induction
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits

open BSD BSD.P3
open _root_.CategoryTheory CategoryTheory Limits Filter Topology

open Probe Probe.RAb P3 P3.Vol P3.Support SharedCat
open scoped ENNReal ERankMetric
attribute [-simp] End.one_def End.mul_def

variable (R : Realization)

variable {R} {p : Nat.Primes} {i j : ℕ} {w : Well}

variable {X Y : Play R} {s t : Systems R} {B C : Set (Play R)} {f g : Word R}

/-- Compatibility across plays, to be achieved on disjoint supports. -/
structure Match (X Y : Play R) : Prop where
  out {p j x y} : Out p X j x → Out p Y j y → Commute x y
  rat {f g : Word R} : X = .rational f → Y = .rational g → Commute f g

lemma Match.symm (h : Match X Y) : Match Y X where
  out b a := (h.out a b).symm
  rat b a := (h.rat a b).symm

lemma Match.of_comm (h : Commute f g) : Match (.rational f) (.rational g) where
  out a b := by
    cases a with | rational a =>
    cases b with | rational b =>
    exact a.comm b h _
  rat a b := by cases a; cases b; exact h

/-- Preservation of the seeds by an opponent. -/
def SafeFor (s : Systems R) (Y : Play R) : Prop :=
  ∀ ⦃p j y⦄, Out p Y j y → s p j ≤ PPSystem.preserved y.asHom

/-- Induction hypothesis for the step against a given opponent. -/
structure Duel (s : Systems R) (B : Set (Play R)) (Y : Play R) : Prop where
  safe : SafeFor s Y
  ih : ∀ X ∈ B, Match X Y

namespace Duel

lemma input_preserved (d : Duel s B Y) {y} (o : Out p Y j y) :
    input s B p j ≤ PPSystem.preserved y.asHom := by
  refine sup_le (d.safe o) (PPSystem.ofOps_le_preserved ?_)
  rintro _ ⟨X,h,a⟩
  exact (d.ih X h).out a o

lemma at_finite (d : Duel s B Y) {x}
    (l : Law w s B (.finite p j x)) {y} (o : Out p Y j y) :
    Commute x y := by
  cases l with | finite h => exact PPSystem.commute_of_le_preserved (d.input_preserved o) h

variable {κ μ : Coil R p}

lemma finite_coil (d : Duel s B Y) {x}
    (l : Law w s B (.finite p j x)) (o : Out p Y j (μ.entry j)) (h : i ≤ j) :
    Commute (R.red (pow_dvd_pow _ h) x) (μ.entry i) := by
  rw [← μ.red h]
  exact (d.at_finite l o).map _

lemma tower_coil (d : Duel s B Y)
    (l : Law w s B (.tower p κ)) (o : ∀ j, Out p Y j (μ.entry j)) (j : ℕ) :
    Commute (κ.entry j) (μ.entry j) := by
  cases l with | tower h =>
  exact Tracks.comm μ (h.mono fun j _ ha => d.input_preserved (o j) ha) j

/-- The key rational step against an integral opponent (also used to
get guarded spectator safety by a single induction on X). -/
lemma rat_integral (d : Duel s B (.rational g)) (l : Law w s B (.rational f))
    (i : Integral g) : Commute f g := by
  have o (p : Nat.Primes) (j : ℕ) :
      Out p (.rational g) j (ink _ i) :=
    .rational (integralCoil_acts p i)
  cases l with
  | integral _ h =>
    exact Shadows.comm i (h.mono fun p j _ ha => d.input_preserved (o p j) ha)
  | ultra h =>
    refine screen_comm (s' := fun _ => {ink _ i}) w ?_ h
      (screen_integral w i (fun _ => rfl))
    rintro p _ ⟨X,h,a⟩ _ rfl
    exact (d.ih X h).out a (o p 1)
  | hearth _ h =>
    apply arch_injective R
    rw [map_mul,map_mul]
    exact hut_comm h fun f hf => ((d.ih _ hf).rat rfl rfl).map _

lemma vsRat (d : Duel s B (.rational g)) (l : Law w s B X)
    (rat : ∀ f, X = .rational f → Commute f g) : Match X (.rational g) := by
  cases X with
  | finite =>
    refine ⟨?_,by simp⟩
    intro p j x y a b
    cases a with | finite i =>
    cases b with | rational c =>
    exact d.finite_coil l (.rational c) i
  | tower =>
    refine ⟨?_,by simp⟩
    intro p j x y a b
    cases a with | tower =>
    cases b with | rational c =>
    exact d.tower_coil l (fun _ => .rational c) _
  | rational => exact Match.of_comm (rat _ rfl)

lemma vsIntegral (d : Duel s B (.rational g)) (l : Law w s B X)
    (i : Integral g) : Match X (.rational g) := by
  refine d.vsRat l ?_
  rintro f rfl
  exact d.rat_integral l i

lemma both_rat (d : Duel s B (.rational g)) (e : Duel t C (.rational f))
    (ih : ∀ X ∈ B, ∀ Y ∈ C, Match X Y)
    (l : Law w s B (.rational f)) (r : Law w t C (.rational g)) :
    Commute f g := by
  cases l with
  | integral i _ | hearth i _ => exact (e.rat_integral r i).symm
  | ultra a =>
    cases r with
    | integral i _ | hearth i _ => exact d.rat_integral (.ultra a) i
    | ultra b =>
      refine screen_comm w ?_ a b
      rintro p _ ⟨X,h,o⟩ _ ⟨Y,k,o'⟩
      exact (ih X h Y k).out o o'

lemma smaller {k : ℕ} {x : At R (p.val^j)} {y : At R (p.val^k)}
    (d : Duel s B (.finite p k y)) (l : Law w s B (.finite p j x))
    (a : i ≤ j) (b : i ≤ k) (h : j ≤ k) :
    Commute (R.red (pow_dvd_pow _ a) x) (R.red (pow_dvd_pow _ b) y) := by
  simpa only [red_red] using
    (d.at_finite l (.finite h)).map (R.red (pow_dvd_pow _ a))

/-- Inductive step for a pair of expressions. -/
lemma pair (d : Duel s B Y) (e : Duel t C X)
    (ih : ∀ X ∈ B, ∀ Y ∈ C, Match X Y)
    (l : Law w s B X) (r : Law w t C Y) : Match X Y where
  rat := by
    rintro f g rfl rfl
    exact d.both_rat e ih l r
  out a b := by
    cases a with
    | @finite _ n _ i =>
      cases b with
      | @finite _ m _ j =>
        rcases le_total n m with h|h
        · exact d.smaller l i j h
        · exact (e.smaller r j i h).symm
      | tower => exact d.finite_coil l .tower i
      | rational c => exact d.finite_coil l (.rational c) i
    | tower =>
      cases b with
      | finite j => exact (e.finite_coil r .tower j).symm
      | tower => exact d.tower_coil l (fun _ => .tower) _
      | rational c => exact d.tower_coil l (fun _ => .rational c) _
    | rational c =>
      cases b with
      | finite j => exact (e.finite_coil r (.rational c) j).symm
      | tower => exact (e.tower_coil r (fun _ => .rational c) _).symm
      | rational c' => exact c.comm c' (d.both_rat e ih l r) _

end Duel

lemma Expr.pair
    (safe : ∀ Y, Expr w t Y → SafeFor s Y)
    (safe' : ∀ X, Expr w s X → SafeFor t X)
    (hX : Expr w s X) (hY : Expr w t Y) :
    Match X Y := by
  induction hX generalizing Y with
  | build l cl a ih =>
    induction hY with
    | build r cr b ih' =>
      have x := Expr.build l cl a
      have y := Expr.build r cr b
      exact Duel.pair
        ⟨safe _ y,fun _ h => ih _ h y⟩
        ⟨safe' _ x,fun _ h => (ih' _ h).symm⟩
        (fun _ h _ k => ih _ h (b _ k)) l r

lemma Expr.vsIntegral (hX : Expr w s X)
    (i : Integral g) (safe : SafeFor s (.rational g)) :
    Match X (.rational g) := by
  induction hX with
  | build l _ _ ih => exact Duel.vsIntegral ⟨safe,ih⟩ l i

/-- Compatibility of packages in one direction. -/
structure Cross (P Q : Pack R) : Prop where
  stable {p : Nat.Primes} {j : ℕ} {y} :
    y ∈ (Q.1 p j).maps → P.1 p j ≤ PPSystem.preserved y.asHom
  comm {f g : Word R} : f ∈ P.2 → g ∈ Q.2 → Commute f g

lemma Cross.mono {P P' Q Q' : Pack R} (h : Cross P Q) (l : P' ≤ P) (r : Q' ≤ Q) :
    Cross P' Q' where
  stable hy := (l.1 _ _).trans (h.stable (PPSystem.maps_mono (r.1 _ _) hy))
  comm hf hg := h.comm (l.2 hf) (r.2 hg)

lemma cross_stage
    (safe : ∀ Y, Expr w t Y → SafeFor s Y)
    (safe' : ∀ X, Expr w s X → SafeFor t X) :
    Cross (stage w s) (stage w t) where
  stable hy :=
    let he := expr_finite hy
    Duel.input_preserved ⟨safe _ he,fun _ h => Expr.pair safe safe' h he⟩ (.self ..)
  comm hf hg := (Expr.pair safe safe' hf hg).rat rfl rfl

/-- Compatibility vs integral spectators. -/
structure Watch (P : Pack R) {g : Word R} (i : Integral g) : Prop where
  stable (p : Nat.Primes) (j : ℕ) : P.1 p j ≤ PPSystem.preserved (ink _ i).asHom
  comm {f : Word R} : f ∈ P.2 → Commute f g

lemma Watch.mono {P P' : Pack R} {i : Integral g} (h : Watch P i) (l : P' ≤ P) :
    Watch P' i where
  stable p j := (l.1 p j).trans (h.stable p j)
  comm hf := h.comm (l.2 hf)

lemma watch_stage (w) (i : Integral g) (safe : SafeFor s (.rational g)) :
    Watch (stage w s) i where
  stable p _ :=
    Duel.input_preserved ⟨safe,fun _ h => Expr.vsIntegral h i safe⟩
      (.rational (integralCoil_acts p i))
  comm hf := (Expr.vsIntegral hf i safe).rat rfl rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits
