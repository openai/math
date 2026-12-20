module

public import OAI.NumberTheory.BSD.C02.Timbre.Cost
import OAI.NumberTheory.RankCircuits.Cash

noncomputable section

namespace OAI.NumberTheory.BSD.C02.Timbre

open RankCircuits Spectrum Momentum
open Set Filter MeasureTheory Bell
open scoped RealInnerProductSpace

variable {p : Nat.Primes} {A : Type} [CommRing A] [Algebra (Cp p) A]
variable {b : Bell p A} {x : Base} {F : Frame scene}


@[expose] public section

/-- A family of gates that's natural in the signal algebra and free to run
on live inputs. -/
structure Routine (p : Nat.Primes) where
  run {A : Type} [CommRing A] [Algebra (Cp p) A] : A → Gate p A
  sim {A : Type} [CommRing A] [Algebra (Cp p) A] {B : Type}
      [CommRing B] [Algebra (Cp p) B] (g : A →ₐ[Cp p] B) (y : A) :
      (run y).Sim (run (g y)) g
  free {A : Type} [CommRing A] [Algebra (Cp p) A]
      {b : Bell p A} {x : Base} {y : A} :
      (sheet b x).Live y → (run y).Free x b

/-- Implementation of a projection. -/
structure Resolver (p : Nat.Primes) (F : Frame scene) (U : Set F.M) extends Routine p where
  image {A : Type} [CommRing A] [Algebra (Cp p) A]
    (root : Base) {b : Bell p A} {x : Base} {y : A} (hy : (sheet b x).Live y) :
    (sheet ((run y).lift root b) x).Image F U ((run y).f y) (run y).out

end

namespace Steep

def Pair (F : Frame scene) (u : F.M) (r : ℝ) (b : Bell p A)
    (y l z : A) : Prop :=
  l + z = y ∧ ∀ x, (sheet b x).Boost F u r y l ∧ (sheet b x).Boost F (-u) (-r) y z

def Splits (T : Routine p) (F : Frame scene) (u : F.M) (r : ℝ) : Prop :=
  ∀ {A : Type} [CommRing A] [Algebra (Cp p) A] (root) (b : Bell p A) (y : A),
    ∃ z, Pair F u r ((T.run y).lift root b) ((T.run y).f y) (T.run y).out z

def swap (T : Routine p) : Routine p where
  run y := { T.run y with out := (T.run y).f y - (T.run y).out }
  sim g y := by
    obtain ⟨i,h⟩ := T.sim g y
    exact ⟨i,h.comm,h.pay,(map_sub i _ _).trans (congrArg₂ _ (h.comm y) h.output)⟩
  free hy := T.free hy

lemma swap_splits {u : F.M} {r} {T : Routine p} (h : Splits T F u r) :
    Splits (swap T) F (-u) (-r) := by
  intro A _ _ root b y
  obtain ⟨z,e,g⟩ := h root b y
  change ∃ l, Pair F (-u) (-r) ((T.run y).lift root b) ((T.run y).f y)
    ((T.run y).f y - (T.run y).out) l
  rw [sub_eq_of_eq_add' e.symm]
  exact ⟨_, (add_comm ..).trans e, fun x => ⟨(g x).2, by simpa using (g x).1⟩⟩

def posn (u : F.M) (m : ℕ+ → ℝ) (t : ℕ+) := m t • u

def depth (m k : ℕ+ → ℝ) (t : ℕ+) := 2*(t:ℝ)^2 - m t * k t

lemma curve_eq (u : F.M) (m k) (t) (q) :
    curve (posn u m) (depth m k) t q = 2*(t:ℝ)^2 + m t*(⟪u,q⟫ - k t) := by
  rw [curve,posn,depth,real_inner_smul_left]
  ring

/-- Excess at large t bounded by a tail hinge. -/
lemma excess (h m w k v r a : ℝ)
    (ha : 0 ≤ a) (hm : a ≤ m) (hk : a*(k-r) ≤ 1) :
    w + a*(v-r) - 1 - max (h + m*(v-k)) (min w (h + m*(-v - -k))) ≤ max (w-h) 0 := by
  rcases le_total v k with l|l
  · have : w + a*(v-r) - 1 ≤ w := by cash
    have : h ≤ h + m*(-v - -k) := by cash
    cash
  · have : a*(v-r) - 1 ≤ m*(v-k) := by cash
    cash

def Hot (b : Bell p A) (root : Base) (l : A) (u : F.M) (m k : ℕ+ → ℝ) : Prop :=
  b.Absorbs (taps p (fun _ => l) (fun t => here root F (posn u m t)) (depth m k))

variable {m k : ℕ+ → ℝ} {u : F.M} {l z : A} {root : Base}

lemma Hot.bigger (hl : Hot b root l u m k)
    (G : Frame scene) (i : F.M →ₗᵢ[ℝ] G.M)
    (hi : ∀ v, here root G (i v) = here root F v) :
    Hot b root l (i u) m k := by
  simpa only [Hot,posn,← map_smul i,hi] using hl

lemma Hot.bare (hl : Hot b root l u m k) :
    Bare b (here root F) (fun _ => l) (curve (posn u m) (depth m k)) :=
  .leaf hl

variable {r : ℝ}

lemma Hot.boost_root [Charges] (hl : Hot b root l u m k) (hz : Hot b root z (-u) m (-k))
    (hm : ∀ t : ℕ+, (t : ℝ) ≤ m t) (hk : ∀ t : ℕ+, k t - r ≤ (t : ℝ)⁻¹) :
    (sheet b root).Boost F u r (l+z) l := by
  intro a ha v d h
  apply (priced_tap l (v + a • u) _).tiny
    (via_split hl.bare hz.bare (bare_fixed h))
    (fun t q => ⟪v,q⟫ + d - 2*(t:ℝ)^2)
  · intro ε hε
    exact tendsto_real.eventually (budget_tail v d hε)
  · filter_upwards [tendsto_real.eventually (eventually_ge_atTop a)] with t ht q
    have ha' : a * (k t - r) ≤ 1 := by
      have : (0:ℝ) < t := by positivity
      cash [hk t]
    rw [inner_add_left,real_inner_smul_left,curve_eq,curve_eq,inner_neg_left,Pi.neg_apply,
      show ⟪v,q⟫ + a*⟪u,q⟫ + (d - a*r - 1) =
        ⟪v,q⟫ + d + a*(⟪u,q⟫ - r) - 1 by ring]
    exact excess _ _ _ _ _ _ _ ha (ht.trans (hm t)) ha'

lemma Hot.boost [Charges] (hl : Hot b root l u m k) (hz : Hot b root z (-u) m (-k))
    (hm : ∀ t : ℕ+, (t : ℝ) ≤ m t) (hk : ∀ t : ℕ+, k t - r ≤ (t : ℝ)⁻¹) (x) :
    (sheet b x).Boost F u r (l+z) l := by
  intro a ha v d h
  obtain ⟨G,i,j,g⟩ := Timbre.bigger F
  have hi (w) : here root G (i w) = here root F w := by simpa using g root 0 w
  have hj (w) : here root G (i w + j (x-root)) = here x F w := by simpa using g root (x-root) w
  have hz' : Hot b root z (-(i u)) m (-k) := by rw [← map_neg]; exact hz.bigger G i hi
  change b.Absorbs (tap p l (here x F _) _)
  rw [← hj, map_add, map_smul, add_right_comm (i v)]
  refine (hl.bigger G i hi).boost_root hz' hm hk a ha _ d ?_
  exact show b.Absorbs (tap p _ (here root G _) _) from by rw [hj]; exact h

def offset (r : ℝ) (t : ℕ+) := r + (t:ℝ)⁻¹

lemma offset_pos (hr : 0 ≤ r) (t) : 0 < offset r t :=
  add_pos_of_nonneg_of_pos hr (by positivity)

lemma hot_pair [Charges] {y}
    (hl : Hot b root l u m (offset r)) (hz : Hot b root z (-u) m (-offset r))
    (hm : ∀ t : ℕ+, (t : ℝ) ≤ m t) (e : l+z=y) : Pair F u r b y l z := by
  subst y
  refine ⟨rfl,fun x => ⟨hl.boost hz hm (by simp [offset]) _, ?_⟩⟩
  rw [add_comm]
  refine hz.boost (by simpa using hl) hm (fun t => ?_) _
  rw [Pi.neg_apply,offset]
  have : (0:ℝ) < t := by positivity
  cash

def spike (u : F.M) (r : ℝ) (m : ℕ+ → ℝ) (t : ℕ+) (q) :=
  2*(t:ℝ)^2 + t - m t * |⟪u,q⟫ - offset r t|

structure Plan (u : F.M) (r : ℝ) where
  m : ℕ+ → ℝ
  large (t : ℕ+) : (t:ℝ) ≤ m t
  nn : 0 ≤ r
  small (t : ℕ+) : Budget t (spike u r m t) (t:ℝ)⁻¹

lemma plan (hu : u ≠ 0) (hr : 0 ≤ r) : Nonempty (Plan u r) := by
  choose m hm sm using fun t : ℕ+ =>
    budget_spike hu (offset_pos hr t).ne' t (2*(t:ℝ)^2+t)
      (by positivity : 0 < (t:ℝ)⁻¹)
  exact ⟨⟨m,hm,hr,sm⟩⟩

namespace Plan

variable (P : Plan u r)

lemma pos (t : ℕ+) : 0 < P.m t := (by positivity : (0:ℝ) < t).trans_le (P.large t)

lemma tiny (ε) (hε : 0 < ε) : ∀ᶠ t : ℕ+ in divF, Budget t (spike u r P.m t) ε := by
  filter_upwards [tendsto_real.inv_tendsto_atTop.eventually (ge_mem_nhds hε)] with t ht
  exact ⟨(P.small t).1, (P.small t).2.trans ht⟩

def up := place F.site (posn (-u) P.m) (depth P.m (-offset r))
def down := place F.site (posn u P.m) (depth P.m (offset r))

lemma gap :
    ∀ᶠ t in divF, depth P.m (offset r) t < depth P.m (-offset r) t := by
  refine .of_forall fun t => ?_
  rw [depth,depth,Pi.neg_apply]
  cash [P.pos t,offset_pos P.nn t]

variable [Charges]

lemma good (p : Nat.Primes) : Gate.Good p P.up P.down :=
  fork_good P.gap

lemma free (y : A) (hy : (sheet b x).Live y) (out) :
    (Gate.fork (P.good p) y out).Free x b := by
  obtain ⟨a,ha⟩ := hy
  rw [Gate.fork_free]
  apply (priced_masks y (posn (-u) P.m) (posn u P.m) P.gap).tiny (low_const F ha).2 _ P.tiny
  filter_upwards [tendsto_real.eventually (eventually_ge_atTop (-a))] with t ht q
  rw [curve_eq,curve_eq,inner_neg_left,Pi.neg_apply,spike]
  cash [P.pos t]

open Polynomial

def routine (p : Nat.Primes) : Routine p where
  run y := Gate.fork (P.good p) y (C y - X)
  sim g y := Gate.sim_fork _ _ _ _ (by simp)
  free hy := P.free _ hy _

lemma works (p : Nat.Primes) : Splits (P.routine p) F u r := by
  intro A _ _ root b y
  let E := Gate.fork (P.good p) y (C y - X)
  change ∃ z : A[X], Pair F u r (E.lift root b) (C y) (C y-X) z
  exact ⟨X, hot_pair (root := root)
    (Gate.fork_down (P.good p) y _ _ _)
    (Gate.fork_up (P.good p) y _ _ _)
    P.large (sub_add_cancel ..)⟩

end Plan

lemma splitter [Charges] (p : Nat.Primes) (hu : u ≠ 0) (r) :
    ∃ T : Routine p, Splits T F u r := by
  rcases le_total 0 r with hr|hr
  · exact ⟨_, (plan hu hr).some.works p⟩
  · obtain ⟨P⟩ := plan (neg_ne_zero.mpr hu) (neg_nonneg.mpr hr)
    refine ⟨swap (P.routine p), ?_⟩
    intro A _ _ root b y
    simpa using swap_splits (P.works p) root b y

end Steep

namespace Resolver

open Steep

def all (p : Nat.Primes) (F : Frame scene) : Resolver p F univ where
  run := Gate.pure p
  sim := Gate.sim_pure
  free _ := Gate.free_pure _
  image _ _ _ _ hy := hy.image F

def none (p : Nat.Primes) (F : Frame scene) : Resolver p F ∅ where
  run _ := Gate.pure p 0
  sim g _ := by simpa using Gate.sim_pure g 0
  free _ := Gate.free_pure _
  image _ _ _ _ _ := (sheet _ _).image_empty F _

def cut {U : Set F.M} {u r} (c : IsCut U u r) (he : (U ∩ half u r).Nonempty)
    (D : Resolver p F U) {T : Routine p} (h : Splits T F u r) :
    Resolver p F (U ∩ half u r) where
  run y :=
    let E := D.run y
    let Z := T.run E.out
    E.chain Z Z.out
  sim g y := by
    obtain ⟨i,hi⟩ := D.sim g y
    have step := T.sim i (D.run y).out
    rw [hi.output] at step
    obtain ⟨_,hj⟩ := step
    exact hi.chain hj hj.output
  free hy := (D.free hy).chain (T.free (D.image _ hy).live) _
  image root b x y hy := by
    let E := D.run y
    let Z := T.run E.out
    have before := D.image root hy
    obtain ⟨_,e,k⟩ := h root (E.lift root b) E.out
    exact (before.push (Z.push root x _)).cut c he e (k x).1 (k x).2

public theorem resolve [Charges] (p : Nat.Primes) (F : Frame scene)
    {U : Set F.M} (hU : IsCell U) : Nonempty (Resolver p F U) := by
  induction hU with
  | univ => exact ⟨all p F⟩
  | empty => exact ⟨none p F⟩
  | @cut U h u r hu g ih =>
    rcases (U ∩ half u r).eq_empty_or_nonempty with e|he
    · rw [e]; exact ⟨none p F⟩
    · obtain ⟨_,k⟩ := splitter p hu r
      exact ⟨cut ⟨h,hu,g⟩ he ih.some k⟩

end Resolver
end OAI.NumberTheory.BSD.C02.Timbre
