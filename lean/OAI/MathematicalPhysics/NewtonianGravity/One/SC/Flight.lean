module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Flux.Motion
public import OAI.MathematicalPhysics.NewtonianGravity.One.SC.Product
import OAI.MathematicalPhysics.NewtonianGravity.One.Kinematic.Launch
import OAI.MathematicalPhysics.NewtonianGravity.Cluster
import OAI.MathematicalPhysics.NewtonianGravity.One.UTrop

/-!
# Flight probes: separation criterion and application to cuts

Paper I §SC. Propagation from a high speed test, with suitable funding
and control on a prefix: for the rest of the motion, we control speeds
of separated subsets, and we have all but at
most one mutual distance large (`flight`). Used both for Theorem S
radial bounds and the finite-time fast-trajectory volume theorem.

Here the core dynamical argument is a version of the separation
criterion (SC.2). We follow this by its application to early cuts
(SC.3), using the product estimates as in SC.1.
-/

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.One.SC

/-!
## Tools for the slow-edge argument (SC.2)

`Clock` for simple integral estimates. A two-ended return estimate by chord
comparison, for vector trajectories with an acceleration bound when distant.
-/

section Return
open Ul Set
open scoped Gauge

variable [World]

/-- A positive weight with bounded primitive. -/
def Clock (p : Ul ℝ → Ul ℝ) : Prop :=
  ∃ P, ∀ t, 0 < p t ∧ UDeriv P (p t) t ∧ P t ≼₀ 1

variable {p q : Ul ℝ → Ul ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Clock

lemma pos (h : Clock p) (t) : 0 < p t := (h.choose_spec t).1

lemma add (h : Clock p) (g : Clock q) : Clock (fun t => p t + q t) := by
  obtain ⟨P, h⟩ := h
  obtain ⟨Q, g⟩ := g
  exact ⟨fun t => P t + Q t, fun t =>
    ⟨add_pos (h t).1 (g t).1, (h t).2.1.add (g t).2.1, by trop [(h t).2.2, (g t).2.2]⟩⟩

lemma mvt {a b} (h : Clock p) (hab : a ≤ b) (f : Ul ℝ → Ul E) :
    ∃ t ∈ Icc a b, ∀ ⦃v⦄, UDeriv f v t → un (f b - f a) ≼₀ un v / p t := by
  obtain ⟨P, h⟩ := h
  obtain ⟨t, ht, hm⟩ := umvt f P hab
  exact ⟨t, ht, fun _ dv => by
    trop [hm dv (h t).2.1, (h t).1, (h a).2.2, (h b).2.2]⟩

/-- Build a base clock from the change of variables sending t to
`u = sqrt (t^2 + 1) + t`, then using a slow power of u. -/
lemma base :
    ∃ p, Clock p ∧ ∀ t, (1 : Ul ℝ) ≼₀ p t * sqrt (sqrt (1+ |t|))^5 := by
  let R (t : Ul ℝ) := sqrt (t^2 + 1)
  let F (t : Ul ℝ) := -((sqrt (sqrt (R t + t)) + 1)⁻¹)
  have aux t : ∃ d, 0 < d ∧ UDeriv F d t ∧ (1 : Ul ℝ) ≼₀ d * sqrt (sqrt (1+ |t|))^5 := by
    have rpos : 0 < R t := by utrop
    have he : 0 < R t + t ∧ (R t + t)*(R t - t) = 1 := by
      unfold R
      transfer
      rename_i i
      have hp : |t.rep i| < Real.sqrt ((t.rep i)^2 + 1) :=
        (Real.lt_sqrt (abs_nonneg _)).mpr (by simp)
      rw [← sq_sub_sq, Real.sq_sqrt (by positivity)]
      exact ⟨by linarith [(abs_lt.mp hp).1], by ring⟩
    have dy : UDeriv (fun u => R u + u) ((R t + t) / R t) t := by
      have dr : UDeriv R (t / R t) t := by
        refine (((UDeriv.id.pow 2).add_const 1).sqrt (by trop)).congr ?_
        change _ / (2 * R t) = _
        norm_num
        exact mul_div_mul_left _ _ (by trop)
      exact (dr.add UDeriv.id).congr (by rw [add_div, div_self rpos.ne', add_comm])
    have dz := (dy.sqrt he.1.ne').sqrt (by trop [he])
    refine ⟨_, ?_, ((dz.add_const 1).inv (by trop)).neg, ?_⟩
    · trop [he, rpos]
    · utrop [he]
  choose p hp dp cost using aux
  exact ⟨p, ⟨F, fun t => ⟨hp t, dp t, by utrop⟩⟩, cost⟩

/-- A clock paying for power −5/4 of distance to a given time. -/
lemma pulse (c : Ul ℝ) {w} (hw : 0 < w) :
    ∃ p, Clock p ∧ ∀ t,
      w ≼₀ p t * sqrt (sqrt (1+ |w*(t-c)|))^5 := by
  obtain ⟨p, ⟨P, h⟩, cost⟩ := base
  refine ⟨fun t => w*p (w*(t-c)), ⟨fun t => P (w*(t-c)), fun t => ?_⟩,
    fun t => by trop [cost (w*(t-c))]⟩
  have d : UDeriv (fun u => w*(u-c)) w t :=
    ((UDeriv.id.sub_const c).const_smul w).congr (mul_one w)
  obtain ⟨pos, dP, b⟩ := h (w*(t-c))
  exact ⟨mul_pos hw pos, dP.comp (p := fun u => w*(u-c)) d, b⟩

lemma common {ι : Type} [Finite ι] (f : ι → Ul ℝ → Ul ℝ) (h : ∀ i, Clock (f i)) :
    ∃ p, Clock p ∧ ∀ i t, f i t ≤ p t := by
  classical
  have aux (s : Finset ι) : ∃ p, Clock p ∧ ∀ i ∈ s, ∀ t, f i t ≤ p t := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨p, hp, _⟩ := base
      exact ⟨p, hp, by simp⟩
    | @insert i s _ ih =>
      obtain ⟨p, hp, b⟩ := ih
      refine ⟨_, hp.add (h i), fun j hj t => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact le_add_of_nonneg_left (hp.pos t).le
      · exact (b j hj t).trans (le_add_of_nonneg_right ((h i).pos t).le)

  let := Fintype.ofFinite ι
  simpa using aux Finset.univ

end Clock

/-- A vector trajectory with two derivatives. -/
def Twice (s : Set (Ul ℝ)) (x v f : Ul ℝ → Ul E) : Prop :=
  ∀ ⦃t⦄, t ∈ s → UDeriv x (v t) t ∧ UDeriv v (f t) t

variable {x v f : Ul ℝ → Ul E} {T : Ul ℝ} {s : Set (Ul ℝ)}

lemma Twice.drift (h : Twice s x v f) {a b} (hab : a ≤ b) (sub : Icc a b ⊆ s)
    (z : Ul E) :
    ∃ t ∈ Icc a b, un (x b - x a - (b-a) • z) ≤ (b-a)*un (v t - z) := by
  obtain ⟨t, ht, hm⟩ := umvt_sub x z hab
  exact ⟨t, ht, hm (h (sub ht)).1⟩

/-- If speed stays within a small factor of a given velocity,
accelerations inverse-square in distance are paid by a pulse, provided
a lower distance bound holds. We include tail decay to pay for torques. -/
lemma Twice.pulse (h : Twice s x v f) {a b} (hab : a ≤ b) (sub : Icc a b ⊆ s)
    {z : Ul E} (hz : 0 < un z) (hv : ∀ t ∈ Icc a b, un (v t - z) ≤ un z / 64)
    {d} (hd : 0 < d) (clear : ∀ t ∈ Icc a b, d ≤ un (x t)) :
    ∃ p, Clock p ∧ ∀ t ∈ Icc a b,
      (d * un z / un (x t)^2) *
        sqrt (sqrt (1 + (t-a)*un z / un (x a)))^3 ≼₀ p t := by
  obtain ⟨c, hc, min⟩ := uminOn hab (fun _ ht => (h (sub ht)).1.continuous.un)
  obtain ⟨p, hp, bill⟩ := Clock.pulse c (div_pos hz hd)
  have travel {i j} (hi : i ∈ Icc a b) (hj : j ∈ Icc a b) (hij : i ≤ j) :
      (j-i)*un z ≼₀ un (x i) + un (x j) := by
    have sub' := Icc_subset_Icc hi.1 hj.2
    obtain ⟨t, ht, e⟩ := h.drift hij (sub'.trans sub) z
    trop [e, hv t (sub' ht)]
  refine ⟨p, hp, fun t ht => ?_⟩
  have start := left_mem_Icc.mpr hab
  have move : (t-c)*un z ≼₀ un (x t) := by
    rcases le_total c t with l | l
    · trop [travel hc ht l, min t ht]
    · rw [← neg_sub c]
      trop [travel ht hc l, min t ht]
  trop [bill t, move, travel start ht ht.1, hd, clear t ht, clear a start]

/-- Soft version of the slow-edge velocity variation estimate.
The mutual acceleration needs no sign. The exterior part need only
have a small total impulse. -/
lemma Twice.speed (h : Twice (Icc 0 T) x v f)
    (hp : Clock p) {d} (hd : 0 < d)
    (clear : ∀ t ∈ Icc 0 T, d ≤ un (x t))
    (acc : ∀ t ∈ Icc 0 T, un (f t) ≼₀ 1 / un (x t)^2 + p t / sqrt d)
    {t} (ht : t ∈ Icc 0 T) :
    un (v t) ≼₀ un (v 0) + 1 / sqrt d := by
  by_contra fast
  have hz : 0 < un (v t) := by trop [fast]
  have sub := Icc_subset_Icc (le_refl 0) ht.2
  obtain ⟨a, ha, e, hv⟩ := ulast ht.1
    (fun _ hu => (((h (sub hu)).2.sub_const (v t)).continuous.un))
    (fun _ _ => UContinuousAt.const (un (v t) / 64))
    (by trop [fast]) (by rw [sub_self]; trop)
  have sub' := Icc_subset_Icc ha.1 ht.2
  obtain ⟨q, hq, bill⟩ := h.pulse ha.2 sub' hz
    (fun u hu => hu.1.eq_or_lt.elim (fun h => h ▸ e.le)
      (fun h => (hv u ⟨h, hu.2⟩).le))
    hd (fun u hu => clear u (sub' hu))
  obtain ⟨u, hu, hm⟩ := (hp.add hq).mvt ha.2 v
  specialize hm (h (sub' hu)).2
  rw [← neg_sub, un_neg] at hm
  trop [hm, bill u hu, e, acc u (sub' hu), hp.pos u, hq.pos u, fast, sub_nonneg.mpr hu.1, hd]

def tailW (A t : Ul ℝ) := sqrt (sqrt (1 + A⁻¹^3*t))

attribute [local utrop] tailW

/-- Return estimate giving sublinear control of lever arms before a possible
return to small distances. Rather than radial-speed comparison we give a
chord estimate on a connected component of the region of small acceleration.
We use a 3/4 power instead of 2/3. -/
lemma Twice.lever (h : Twice (Icc 0 T) x v f)
    (hp : Clock p) {A} (hA : 0 < A)
    (acc : ∀ t ∈ Icc 0 T,
      un (f t) ≼₀ 1 / un (x t)^2 + p t / (A * tailW A t))
    (back : un (x T) ≤ un (x 0)) {t} (ht : t ∈ Icc 0 T) :
    un (x t) ≼₀ un (x 0) + A^2 * tailW A t ^ 3 := by
  let R u := un (x 0) + A^2 * tailW A u ^ 3
  rcases le_total (un (x t)) (R t) with easy | hi
  · utrop [easy]
  have cont (u) : UContinuousAt R u := .add (.const _) (.mul (.const _)
    ((UContinuousAt.sqrt (.sqrt (.add (.const _) (.mul (.const _) .id)))).pow _))
  have start u : un (x 0) ≤ R u := le_add_of_nonneg_right (by utrop)
  have cx {u} (hu : u ∈ Icc 0 T) := (h hu).1.continuous.un
  obtain ⟨a, ha, ea, hx⟩ := ulast ht.1 (fun _ _ => cont _)
    (fun _ hu => cx (Icc_subset_Icc le_rfl ht.2 hu)) (start _) hi
  obtain ⟨b, hb, eb, hy⟩ := ufirst ht.2 (fun _ _ => cont _)
    (fun _ hu => cx (Icc_subset_Icc ht.1 le_rfl hu)) hi (back.trans (start _))
  have sub := Icc_subset_Icc ha.1 hb.2
  obtain ⟨q, hq, bill⟩ := Clock.pulse 0 (show 0 < A⁻¹^3 by trop [hA])
  have paid u (hu : u ∈ Icc a b) :
      un (f u) / (p u + q u) ≼₀ 1 / (A * tailW A u) := by
    have high : R u ≤ un (x u) := by
      rcases le_total u t with l | l
      · exact hu.1.eq_or_lt.elim (fun e => e ▸ ea.le) (fun e => (hx u ⟨e, l⟩).le)
      · exact hu.2.eq_or_lt.elim (fun e => e.symm ▸ eb.le) (fun e => (hy u ⟨l, e⟩).le)
    specialize bill u
    rw [sub_zero] at bill
    utrop [high, acc u (sub hu), bill, hA, hp.pos u, hq.pos u, (sub hu).1]
  -- On the stretch [a,b] above R we can now do two estimates:
  -- position minus linear motion (at current velocity), and the
  -- error of replacing that velocity by the velocity at b.
  have drift {z} (hz : z ∈ Icc a b) :
      un ((x z - (z-a) • v z) - x a) ≼₀ A^2 * tailW A z ^ 3 := by
    obtain ⟨u, hu, hm⟩ := (hp.add hq).mvt hz.1 (fun u => x u - (u-a) • v u)
    have ub : u ∈ Icc a b := Icc_subset_Icc le_rfl hz.2 hu
    obtain ⟨dx, dv⟩ := h (sub ub)
    specialize hm (dx.sub ((UDeriv.id.sub_const a).smul dv))
    simp only [sub_self, zero_smul, sub_zero, one_smul] at hm
    rw [sub_add_eq_sub_sub_swap, sub_self] at hm
    utrop [hm, paid u ub, hA, ha.1, hu.1, hu.2]
  have tail : un (v b - v t) ≼₀ 1 / (A * tailW A t) := by
    obtain ⟨u, hu, hm⟩ := (hp.add hq).mvt hb.1 v
    have ub := Icc_subset_Icc ha.2 le_rfl hu
    utrop [hm (h (sub ub)).2, paid u ub, ht.1, hu.1, hA]
  -- Both errors are small enough for our target. Now use the
  -- endpoints and the shape of R to bound the linear part too.
  have hab := ha.2.trans hb.1
  have end_speed : (t-a)*un (v b) ≼₀ R t := by
    have end_speed : (b-a)*un (v b) ≼₀ R b := by
      utrop [drift (right_mem_Icc.mpr hab), ea, eb, hA, ha.1, hab]
    utrop [end_speed, hA, ha.1, ha.2, hb.1,
      sub_nonneg.mpr ha.2, sub_le_sub hb.1 (le_refl a)]
  utrop [drift ⟨ha.2, hb.1⟩, end_speed, tail, ea, hA, ha.1, ha.2]

end Return

/-!
## Separation criterion (SC.2)

A version with asymptotic margins; maintains in particular stability of
the site velocities to leading order. In the applications this will suffice
to rule out the particular future events (or growth) under study; it needn't
rule out the maximal solution ending at, say, a binary collision.

* Assign each site edge an angular scale `a`. Roughly: large scales,
  products on adjacent edges large compared to either length, angular
  momenta at least the given scale (or very favorable straight escape).
* Bootstrap a lower bound for each separation and velocity stability for
  the fast edges (speed × scale large).
* Fast edges have integrable inverse-square law; see `Return`.
* Slow edges isolated. Relative speed stays bounded by order
  inverse scale. Together with exterior impulse estimates this gives
  control also over the velocities of the two sites (even if the mutual
  force has large total integral in norm).
* For a "poor" edge (scale squared not very large compared with length):
  all neighbors are fast; they cannot give enough torque to allow contact.
  Here we use a return estimate to bound lever arms.
* For a "rich" edge we don't need torque integration by parts against
  forces from possibly slow neighbors: the velocity control already
  rules out contact.
-/

section Criterion
open Ul Set Sites
open scoped Gauge

variable [World]
variable {ι κ : Type} {m : Mass ι} {d : ℕ}
variable {g : Gauge (Ul ℝ)} {D : Ul ℝ}

/-- Stability conclusions used after openings. -/
structure Stable (s : Sites m κ) (v₀ q v : Ul (Config ι d)) : Prop where
  vel : ∀ i, un (s.upos i v - s.upos i v₀) ≺₀ 1
  binary : un (s.ux q) ≼₀ 1
  far : ∀ ⦃i j⦄, i ≠ j → 1 ≺₀ un (s.uedge i j q)

/-- Conditions on an edge at a cut, setting an angular scale a.
Poor edges need actual wedge norm at least of this order; all edges
need an analogous bound using length on a straight ray. -/
structure Good (g : Gauge (Ul ℝ)) (a : Ul ℝ) (x v : Ul (V d)) : Prop where
  large : 0 < a ∧ 1 ≺⟦g⟧ a
  speed : un v ≼₀ 1
  line : ∀ t : Ul ℝ, 0 ≤ t → a ≼₀ un (x + t • v) * un v
  angular : a^2 ≼⟦g⟧ un x → a ≼₀ un (uwedge x v)

/-- Separation criterion: each edge is good at some angular scale,
and products of scales on incident edges are large relative to either
edge length. We also have binary tightness, unit sibling speed, and
a margin D (large, but only order one in gauge g). See `Safe.stable`. -/
structure Safe (g : Gauge (Ul ℝ)) (D : Ul ℝ) (s : Sites m κ)
    (q v : Ul (Config ι d)) (a : Site κ → Site κ → Ul ℝ) : Prop where
  high : 0 < D ∧ 1 ≺₀ D ∧ D ≼⟦g⟧ 1
  hit : un (s.uY v) ≍₀ 1
  binary : un (s.ux q) ≼₀ 1
  good : ∀ ⦃i j⦄, i ≠ j → Good g (a i j) (s.uedge i j q) (s.uedge i j v)
  swap (i j) : a j i = a i j
  pair : ∀ ⦃i j k⦄, i ≠ j → i ≠ k → j ≠ k →
    un (s.uedge i j q) ≺⟦g⟧ a i j * a i k

def fast (g : Gauge (Ul ℝ)) (a w : Ul ℝ) := 1 ≺⟦g⟧ a*w

/-- The lower bound for separation in the bootstrap. -/
def b (D a w : Ul ℝ) := a^2 / (D * (1+a*w))

def poor (g : Gauge (Ul ℝ)) (a r : Ul ℝ) := a^2 ≼⟦g⟧ r

/-- Fast-edge tag: cost bound with weighted tail. -/
def tag (g : Gauge (Ul ℝ)) (a r w p t d : Ul ℝ) : Prop :=
  (a / d^2) * sqrt (sqrt (1+t*w/r))^3 ≼⟦g⟧ p

def stats (g : Gauge (Ul ℝ)) (a r w : Ul ℝ) : Prop :=
  0 < a ∧ 1 ≺⟦g⟧ a ∧ 0 < w ∧ w ≼₀ 1 ∧ a ≼₀ r*w

attribute [local utrop] stats fast b poor tag tailW

lemma bounds {x v : Ul (V d)} {a} (h : Good g a x v) :
    stats g a (un x) (un v) := by
  have h₀ := h.line 0 le_rfl
  rw [zero_smul, add_zero] at h₀
  utrop [h₀, h.large, h.speed]

/-- A poor edge has its neighbors fast, with especially small impulses.
Neighbor variables indicated with primes. The two estimates correspond
to the growing and stationary terms of the return estimate respectively. -/
lemma neighbor {a a' r r' w w' p t d' : Ul ℝ}
    (hr' : 0 ≤ r') (h : stats g a r w) (h' : stats g a' r' w')
    (cross : r ≺⟦g⟧ a*a') (cross' : r' ≺⟦g⟧ a'*a)
    (low : poor g a r) (ht : 0 ≤ t) (hp : 0 < p)
    (paid : fast g a' w' → tag g a' r' w' p t d') :
    (1 / d'^2) ≺₀ p / (a * tailW a t ^ 3) ∧ r / d'^2 ≺₀ p*a := by
  have ratio : a ≺⟦g⟧ a' := by utrop [low, cross]
  specialize paid (by utrop [h', ratio, cross'])
  utrop [h, h', ratio, cross, cross', paid, hr', ht, hp]

variable [Fintype ι]
variable {s : Sites m κ} {A : UArc m d} {a : Site κ → Site κ → Ul ℝ}

local notation "V" i:arg "@" t:arg => s.upos i (A.v t)
local notation "X" i:arg j:arg "@" t:arg => s.uedge i j (A.q t)
local notation "U" i:arg j:arg "@" t:arg => s.uedge i j (A.v t)
local notation "L" i:arg j:arg "@" t:arg => un (X i j @ t)
local notation "R" i:arg j:arg => un (X i j @ 0)
local notation "G" i:arg j:arg => un (U i j @ 0)
local notation "B" i:arg j:arg => b D (a i j) (G i j)
local notation "Poor" i:arg j:arg => poor g (a i j) (R i j)
local notation "Fast" i:arg j:arg => fast g (a i j) (G i j)

variable {T : Ul ℝ}

section
variable (A s a g D)

/-- Bootstrap bounds; we use this with ≤ and with <. -/
def fields (cmp : Ul ℝ → Ul ℝ → Prop) (t : Ul ℝ) : Prop :=
  cmp (un (s.ux (A.q t))) D ∧ ∀ i j, i ≠ j →
    cmp (B i j) (L i j @ t) ∧
    (Fast i j → cmp (un (U i j @ t - U i j @ 0)) (G i j / D))

variable (T)

structure Trial (p : Ul ℝ → Ul ℝ) : Prop extends Safe g D s (A.q 0) (A.v 0) a where
  time : 0 ≤ T
  sub : Icc 0 T ⊆ A.I
  energy : A.energy ≺₀ 1
  weak : ∀ ⦃t⦄, t ∈ Icc 0 T → fields g D s A a (· ≤ ·) t
  clock : Clock p
  pay : ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ ⦃i j⦄, i ≠ j → Fast i j →
    tag g (a i j) (R i j) (G i j) (p t) t (L i j @ t)

end

lemma edge_twice (sub : Icc 0 T ⊆ A.I) (i j) :
    Twice (Icc 0 T) (fun t => X i j @ t) (fun t => U i j @ t)
      (fun t => s.uedge i j (m.ua (A.q t))) :=
  fun _ ht => ⟨(A.deriv_q (sub ht)).uedge s i j, (A.deriv_v (sub ht)).uedge s i j⟩

/-- Given bootstrap bounds, build a clock applicable to all fast edges. -/
lemma trial [Finite κ] (h : Safe g D s (A.q 0) (A.v 0) a) (time : 0 ≤ T)
    (sub : Icc 0 T ⊆ A.I) (energy : A.energy ≺₀ 1)
    (weak : ∀ t ∈ Icc 0 T, fields g D s A a (· ≤ ·) t) :
    ∃ p, Trial g D s A a T p := by
  have aux : ∀ ij : {z : Site κ × Site κ // z.1 ≠ z.2 ∧ Fast z.1 z.2},
      ∃ p, Clock p ∧ ∀ t ∈ Icc 0 T,
        let i := ij.val.1
        let j := ij.val.2
        tag g (a i j) (R i j) (G i j) (p t) t (L i j @ t) := by
    rintro ⟨⟨i, j⟩, hne, hf⟩
    change i ≠ j at hne
    change Fast i j at hf
    have st := bounds (h.good hne)
    obtain ⟨p, hp, bill⟩ := (edge_twice (s := s) sub i j).pulse time Subset.rfl
      (z := U i j @ 0) (by utrop [st])
      (fun t ht => ((weak t ht).2 _ _ hne |>.2 hf).trans (by utrop [h.high]))
      (d := B i j) (by utrop [st, h.high]) (fun t ht => ((weak t ht).2 _ _ hne).1)
    refine ⟨p, hp, fun t ht => ?_⟩
    specialize bill t ht
    rw [sub_zero] at bill
    utrop [bill, st, h.high, hf]
  choose f cf paid using aux
  obtain ⟨p, hp, dom⟩ := Clock.common f cf
  refine ⟨p, h, time, sub, energy, fun _ => weak _, hp,
    fun t ht i j hne hf => ?_⟩
  utrop [paid ⟨⟨i, j⟩, hne, hf⟩ t ht, dom ⟨⟨i, j⟩, hne, hf⟩ t,
    (cf ⟨⟨i, j⟩, hne, hf⟩).pos t]

lemma flip_len (i j) (t) : L j i @ t = L i j @ t := by
  rw [s.uedge_swap, un_neg]

lemma flip_vel (i j) : G j i = G i j := by
  rw [s.uedge_swap, un_neg]

namespace Trial
variable {p : Ul ℝ → Ul ℝ} (h : Trial g D s A a T p)
variable {i j k : Site κ} {t : Ul ℝ}

include h

lemma st (hij : i ≠ j) : stats g (a i j) (R i j) (G i j) :=
  bounds (h.good hij)

lemma flip (low : Poor i j) : Poor j i := by
  rwa [h.swap, flip_len]

lemma slow (hij : i ≠ j) (slow : ¬ Fast i j) : Poor i j := by
  utrop [slow, h.st hij, h.high]

lemma dist (ht : t ∈ Icc 0 T) (hij : i ≠ j) : B i j ≤ L i j @ t :=
  ((h.weak ht).2 i j hij).1

lemma clear (ht : t ∈ Icc 0 T) : s.Clear (A.q t) := by
  refine ⟨s.ux_pos A (h.sub ht), fun i j hij => ?_⟩
  utrop [(h.weak ht).1, h.dist ht hij, h.st hij, h.high]

/-! ### A poor edge: neighboring impulses and costs -/

lemma cost (ht : t ∈ Icc 0 T) (hij : i ≠ j) (low : Poor i j)
    {m : Site κ} (hm : m = i ∨ m = j) (hik : i ≠ k) (hjk : j ≠ k) :
    (1 / (L m k @ t)^2) ≺₀ p t / (a i j * tailW (a i j) t ^ 3) ∧
    (R i j) / (L m k @ t)^2 ≺₀ p t * a i j := by
  rcases hm with hm | hm
  · subst m
    exact neighbor (un_nonneg _) (h.st hij) (h.st hik)
      (h.pair hij hik hjk) (h.pair hik hij hjk.symm) low ht.1 (h.clock.pos t) (h.pay ht hik)
  · subst m
    rw [h.swap, flip_len _ _ 0]
    exact neighbor (un_nonneg _) (h.st hij.symm) (h.st hjk)
      (h.pair hij.symm hjk hik) (h.pair hjk hij.symm hik.symm)
      (h.flip low) ht.1 (h.clock.pos t) (h.pay ht hjk)

variable [Finite κ]

lemma acc_site (ht : t ∈ Icc 0 T) (hij : i ≠ j) (low : Poor i j) :
    un (s.upos i (m.ua (A.q t))) ≼₀
      1 / (L i j @ t)^2 + p t / (a i j * tailW (a i j) t) := by
  obtain ⟨k, hik, e⟩ := (h.clear ht).acc i
  by_cases hjk : j = k
  · subst k
    utrop [h.clock.pos t, h.high, h.st hij, e]
  · utrop [h.cost ht hij low (.inl rfl) hik hjk, e,
      h.clock.pos t, h.high, h.st hij, ht.1]

lemma acc (hij : i ≠ j) (low : Poor i j) (t) (ht : t ∈ Icc 0 T) :
    un (s.uedge i j (m.ua (A.q t))) ≼₀
      1 / (L i j @ t)^2 + p t / (a i j * tailW (a i j) t) := by
  have e := h.acc_site ht hij.symm (h.flip low)
  rw [h.swap, flip_len] at e
  utrop <uedge> [e, h.acc_site ht hij low]

/-! ### Velocity changes -/

lemma slow_vel (ht : t ∈ Icc 0 T) (hij : i ≠ j) (hs : ¬ Fast i j) :
    un (U i j @ t) ≼₀ G i j + 1 / sqrt (B i j) := by
  have st := h.st hij
  refine (edge_twice (s := s) h.sub i j).speed h.clock (by utrop [st, h.high])
    (fun _ hu => h.dist hu hij) ?_ ht
  intro u hu
  utrop [h.acc hij (h.slow hij hs) u hu, hu.1, h.high, st, h.clock.pos u]

variable [Nonempty κ]

lemma duo (ht : t ∈ Icc 0 T) (hij : i ≠ j) (low : Poor i j) :
    un (m.uc (s.duo i j) (A.v t) - m.uc (s.duo i j) (A.v 0)) ≺₀ 1 / a i j := by
  obtain ⟨u, hu, hm⟩ := h.clock.mvt ht.1 (fun u => m.uc (s.duo i j) (A.v u))
  have um := Icc_subset_Icc le_rfl ht.2 hu
  obtain ⟨z, k, hz, hik, hjk, ha⟩ := (h.clear um).acc_duo i j
  utrop [hm ((A.deriv_v (h.sub um)).uc m _),
    h.cost um hij low hz hik hjk, ha, h.clock.pos u, h.st hij, h.high, hu.1]

omit [Nonempty κ] in
lemma solo (ht : t ∈ Icc 0 T) (hij : i ≠ j) (hs : ¬ Fast i j) :
    un (V i @ t - m.uc (s.duo i j) (A.v t)) ≼⟦g⟧ 1 / a i j := by
  classical
  have e : V j @ t - m.uc (s.duo i j) (A.v t) =
      std (s.wt i / (s.wt i + s.wt j)) • (U i j @ t) := by
    rw [s.duo_eq]
    transfer
    exact s.hm.center_sub_center_union (s.disj hij) _
  have slow : un (U i j @ t) ≼⟦g⟧ 1 / a i j := by
    utrop [h.slow_vel ht hij hs, hs, h.st hij, h.high]
  have jcost : un (V j @ t - m.uc (s.duo i j) (A.v t)) ≼⟦g⟧ 1 / a i j := by
    rw [e]
    trop [slow]
  vtrop <uedge> [jcost, slow]

/-- Each velocity change can be charged to some neighbor. -/
lemma impulse (ht : t ∈ Icc 0 T) (i) :
    ∃ j, i ≠ j ∧ un (V i @ t - V i @ 0) ≼⟦g⟧ 1 / a i j := by
  obtain ⟨u, hu, hm⟩ := h.clock.mvt ht.1 (fun u => V i @ u)
  have um := Icc_subset_Icc le_rfl ht.2 hu
  obtain ⟨j, hij, ha⟩ := (h.clear um).acc i
  refine ⟨j, hij, ?_⟩
  by_cases hf : Fast i j
  · utrop [hm ((A.deriv_v (h.sub um)).upos s i), ha,
      h.pay um hij hf, h.clock.pos u, h.high, h.st hij, hu.1]
  vtrop [h.solo ht hij hf, h.solo (left_mem_Icc.mpr h.time) hij hf,
    h.duo ht hij (h.slow hij hf), h.high]

lemma site_vel (ht : t ∈ Icc 0 T) (i) :
    un (V i @ t - V i @ 0) ≺₀ 1 := by
  obtain ⟨j, hij, ch⟩ := h.impulse ht i
  utrop [ch, h.st hij, h.high]

lemma vel_fast (ht : t ∈ Icc 0 T) (hij : i ≠ j) (hf : Fast i j) :
    un (U i j @ t - U i j @ 0) ≺₀ G i j / D ∧
    (¬ Poor i j → (R i j) * un (U i j @ t - U i j @ 0) ≺₀ a i j) := by
  have one i j (hij : i ≠ j) (hf : Fast i j) :
      un (V i @ t - V i @ 0) ≺₀ G i j / D ∧
      (¬ Poor i j → (R i j) * un (V i @ t - V i @ 0) ≺₀ a i j) := by
    obtain ⟨k, hik, ch⟩ := h.impulse ht i
    by_cases e : j = k
    · subst k
      utrop [ch, hf, h.st hij, h.high]
    · utrop [ch, h.pair hij hik e, h.st hij, h.high]
  have e := one j i hij.symm
  rw [flip_vel, flip_len, h.swap] at e
  vtrop <uedge> [one i j hij hf, e hf]

lemma stable (ht : t ∈ Icc 0 T) : Stable s (A.v 0) (A.q t) (A.v t) := by
  refine ⟨h.site_vel ht, ?_, fun i j hij => by utrop [h.dist ht hij, h.st hij, h.high]⟩
  have hit : un (U Site.A Site.B @ t) ≍₀ 1 := by
    vtrop <uY, uedge> [h.site_vel ht Site.A, h.site_vel ht Site.B, h.hit]
  trop [hit, (h.clear ht).binary_bound_of_fast A (h.sub ht)
    (i := Site.A) (j := Site.B) (by trop [h.energy, hit])]

lemma spin (ht : t ∈ Icc 0 T) (hij : i ≠ j) :
    un (s.moment i j (A.z t) - uwedge (X i j @ t) (U i j @ t)) ≼₀ 1 := by
  utrop <UArc.v, UArc.q> [s.moment_sub hij (A.z t), (h.stable ht).binary,
    s.ux_bound (A.v t), h.energy, (h.clear ht).speed_arc A (h.sub ht)]

/-! ### No contact -/

lemma at_speed (ht : t ∈ Icc 0 T) (hij : i ≠ j) :
    (B i j) * un (U i j @ t) ≺₀ a i j := by
  by_cases hf : Fast i j
  · utrop [h.st hij, (h.vel_fast ht hij hf).1, h.high]
  utrop [h.slow_vel ht hij hf, h.st hij, h.high]

lemma torque (hij : i ≠ j) (low : Poor i j) (back : L i j @ T ≤ R i j) :
    un (s.moment i j (A.z T) - s.moment i j (A.z 0)) ≺₀ a i j := by
  obtain ⟨u, hu, hm⟩ := h.clock.mvt h.time (fun t => s.moment i j (A.z t))
  specialize hm (s.deriv_moment A (h.sub hu) i j)
  have lever := (edge_twice (s := s) h.sub i j).lever h.clock
    (by utrop [h.st hij, h.high]) (h.acc hij low) back hu
  obtain ⟨z, k, hz, hik, hjk, bill⟩ := (h.clear hu).torque_bound hij
  trop [hm, lever, bill, h.cost hu hij low hz hik hjk, h.clock.pos u]

/-- The torque argument for poor edges (including all slow edges);
straight line comparison for the others. -/
lemma no_contact (hij : i ≠ j) :
    B i j < L i j @ T := by
  have ht := right_mem_Icc.mpr h.time
  have st := h.st hij
  by_contra! contact
  by_cases low : Poor i j
  · have budget := h.torque hij low (by utrop [contact, st, h.high])
    utrop [budget, h.spin ht hij, h.spin (left_mem_Icc.mpr h.time) hij,
      (h.good hij).angular low, h.at_speed ht hij, contact, st, h.high]
  have hf : Fast i j := by_contra fun hs => low (h.slow hij hs)
  obtain ⟨u, hu, drift⟩ := (edge_twice (s := s) h.sub i j).drift h.time Subset.rfl (U i j @ 0)
  rw [sub_zero, sub_sub] at drift
  obtain ⟨v₁, v₂⟩ := h.vel_fast hu hij hf
  utrop [drift, v₁, v₂ low, contact, st, (h.good hij).line _ h.time, h.high]

lemma strict : fields g D s A a (· < ·) T := by
  have ht := right_mem_Icc.mpr h.time
  exact ⟨by trop [(h.stable ht).binary, h.high], fun i j hij =>
    ⟨h.no_contact hij, fun hf => by utrop [(h.vel_fast ht hij hf).1, h.st hij, h.high]⟩⟩

end Trial

variable [Finite κ] [Nonempty κ]

/-- Separation criterion ensures stability all along the arc. -/
theorem Safe.stable (A : UArc m d) (he : A.energy ≺₀ 1)
    (time : 0 ≤ T) (h₀ : 0 ∈ A.I) (hT : T ∈ A.I)
    (h : Safe g D s (A.q 0) (A.v 0) a) :
    Stable s (A.v 0) (A.q T) (A.v T) := by
  have sub : Icc 0 T ⊆ A.I := Icc_subset_Icc h₀.1 hT.2
  have fence : Fence 0 T (fields g D s A a (· ≤ ·)) (fields g D s A a (· < ·)) := by
    refine .and (.le (fun t ht => ((A.deriv_q (sub ht)).ux s).continuous.un)
      (fun _ _ => .const _)) (.all fun i => .all fun j => .all fun _ => ?_)
    exact .and
      (.le (fun _ _ => .const _) (fun t ht => ((A.deriv_q (sub ht)).uedge s i j).continuous.un))
      (.all fun _ => .le (fun t ht =>
        (((A.deriv_v (sub ht)).uedge s i j).sub_const _).continuous.un) (fun _ _ => .const _))
  have init : fields g D s A a (· ≤ ·) 0 := by
    refine ⟨by trop [h.high, h.binary], fun i j hij => ?_⟩
    rw [sub_self]
    utrop [bounds (h.good hij), h.high]
  have weak := fence.bootstrap init fun z hz hw =>
    (trial h hz.1 ((Icc_subset_Icc le_rfl hz.2).trans sub) he hw).choose_spec.strict
  obtain ⟨_, run⟩ := trial h time sub he weak
  exact run.stable (right_mem_Icc.mpr time)

end Criterion

/-!
## Stability from an early cut

Turns the tests in the SC entropy estimate into the hypotheses of the
separation criterion. This is the content of SC.3; we also include the
early separation stability conclusions to maintain control for *all*
times after an opening.
-/

section Cut
open Ul Set Sites Site
open scoped Gauge

variable [World] {ι κ : Type} {m : Mass ι} {d : ℕ} {s : Sites m κ}
variable {q v : Ul (Config ι d)} {g : Gauge (Ul ℝ)}

lemma stable_speed {v₀ : Ul (Config ι d)}
    (hv : ∀ i, un (s.upos i v - s.upos i v₀) ≺₀ 1)
    (hz : un (s.uY v₀) ≍₀ 1) : un (s.uY v) ≍₀ 1 := by
  vtrop <uY, uedge> [hv Site.A, hv Site.B, hz]

lemma Stable.trans {q' v₀ v' : Ul (Config ι d)} (h : Stable s v₀ q v)
    (h' : Stable s v q' v') : Stable s v₀ q' v' :=
  ⟨fun i => by vtrop [h.vel i, h'.vel i], h'.binary, h'.far⟩

lemma root_zero {i j : Site κ} (hr : i.root = j.root) (x : Ul (Config κ d)) :
    uredge i j x = 0 := by
  transfer
  rw [redge_eq, hr, sub_self]

lemma back (h : s.Cut g q v) (i j) :
    un (s.uedge i j q - (uredge i j (s.uretro q v) + s.uclock q v • s.uedge i j v)) ≼⟦g⟧ 1 := by
  rw [s.retro_eq]
  trop [h.align]

lemma wedge_shift (x u : Ul (V d)) (t : Ul ℝ) :
    uwedge (x + t • u) u = uwedge x u := by
  rw [uwedge_swap, uwedge_swap x]
  transfer
  rw [ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul, wedge_self, smul_zero, add_zero]

variable {D : Ul ℝ}

lemma exterior {q u x : Ul (V d)} {τ : Ul ℝ}
    (speed : un u ≼₀ 1)
    (err : un (q - (x + τ • u)) ≼⟦g⟧ 1)
    (high : 1 ≺⟦g⟧ un x * (un (uwedge x u) / un x)) :
    Good g (un x * (un (uwedge x u) / un x)) q u := by
  have bill : un x * (un (uwedge x u) / un x) ≼₀ un (uwedge q u) := by
    have e : uwedge (q - (x + τ • u)) u = uwedge q u - uwedge x u := by
      rw [← wedge_shift x u τ, uwedge_swap, uwedge_swap q, uwedge_swap (x+τ•u)]
      transfer
      rw [ContinuousLinearMap.map_sub, neg_sub']
    trop [congrArg un e, err, speed, high]
  exact ⟨by trop [high], speed, fun t _ => by rw [← wedge_shift q u t] at bill; trop [bill],
    fun _ => bill⟩

lemma sib {q u : Ul (V d)} {τ : Ul ℝ}
    (speed : un u ≍₀ 1)
    (err : un (q - τ • u) ≼⟦g⟧ 1) (high : 0 < τ ∧ 1 ≺⟦g⟧ τ) :
    Good g τ q u := by
  refine ⟨by trop [high], by trop [speed], ?_, ?_⟩
  · intro t ht
    have e : q + t • u = (q - τ • u) + (τ+t) • u := by
      rw [add_smul, ← add_assoc, sub_add_cancel]
    rw [e]
    trop [err, ht, high, speed]
  · intro poor
    trop [poor, err, speed, high]

/-- The product tests give all requirements for separation.
Assign the siblings the clock τ; assign each exterior edge its
retro wedge norm (radius × transverse speed). -/
lemma safe {v₀} (st : Stable s v₀ q v) (hz : un (s.uY v₀) ≍₀ 1)
    (hv : ∀ i, un (s.upos i v₀) ≼₀ 1)
    (high : 0 < D ∧ 1 ≺₀ D) (dp : D ≼⟦g⟧ 1)
    (cut : s.Cut g q v)
    (size : ∀ ⦃i j : Site κ⦄, i.root ≠ j.root →
      un (s.uedge i j q) ≼₀ un (uredge i j (s.uretro q v)))
    (pass : Pass g (s.uretro q v) (fun i j => s.uedge i j v)) :
    ∃ a, Safe g D s q v a := by
  classical
  let τ := s.uclock q v
  let x i j := uredge i j (s.uretro q v)
  let r i j := un (x i j)
  let w i j := un (uwedge (x i j) (s.uedge i j v)) / r i j
  change SC.Tests g r w at pass
  have ht : 0 < τ ∧ 1 ≺⟦g⟧ τ := by
    utrop <uY> [cut.clock_pos, cut.align, cut.speed, cut.far A_ne_B]
  let a (i j : Site κ) := if i.root = j.root then τ else r i j * w i j
  have speed := stable_speed st.vel hz
  have vel i j : un (s.uedge i j v) ≼₀ 1 := by
    utrop <uedge> [st.vel i, st.vel j, hv i, hv j]
  have good {i j} (hne : i ≠ j) : Good g (a i j) (s.uedge i j q) (s.uedge i j v) := by
    have err := back cut i j
    unfold a
    split
    next hr =>
      rw [root_zero hr, zero_add] at err
      exact sib (by rwa [s.un_sib _ hne hr]) err ht
    next hr => exact exterior (vel i j) err (pass.large hr)
  have large (i j) : 0 < a i j ∧ 1 ≺⟦g⟧ a i j := by
    unfold a
    split
    · exact ht
    · rename_i hr; utrop [pass.large hr]
  refine ⟨a, ⟨high.1, high.2, dp⟩, speed, st.binary, @good, ?_, ?_⟩
  · have flip (x v : Ul (V d)) : uwedge (-x) (-v) = uwedge x v := by
      transfer
      simp only [ContinuousLinearMap.map_neg, neg_apply, neg_neg]
    intro i j
    unfold a w r x
    rw [uredge_swap _ i j, s.uedge_swap v i j, flip, un_neg]
    simp only [eq_comm (a := j.root)]
  · intro i j k hij hik hjk
    by_cases same : i.root = j.root
    · have aeq : a i j = τ := ite_eq_left same
      rw [s.un_sib _ hij same]
      have align : un (s.uY q) ≼⟦g⟧ τ := by utrop [cut.align, cut.speed, ht]
      trop [align, aeq, ht, large i k]
    have cross : 1 ≺⟦g⟧ w i j * a i k := by
      unfold a
      split
      · rename_i h
        obtain ⟨b, c, bc, anchor⟩ := cut.anchor
        change r b c ≍⟦g⟧ τ at anchor
        have sibling : i.root = none := by
          rcases sib_cases hik h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
        trop [anchor, pass.sibling bc same sibling]
      · rename_i h
        rw [mul_comm]
        exact pass.pair h same hjk.symm
    have bound : un (s.uedge i j q) ≼₀ r i j := size same
    trop [bound, cross, show a i j = r i j * w i j from ite_eq_right same,
      large i j, large i k]

variable [Fintype ι] [Fintype κ] [Nonempty κ]

lemma early_stable {T : UArc m d} {a b} (early : SB.Early s g T a b)
    (hz : un (s.uY (T.v a)) ≍₀ 1) :
    Stable s (T.v a) (T.q b) (T.v b) := by
  refine ⟨fun i => by trop [early.vel i, hz], by trop [early.binary, hz], fun i j hij => ?_⟩
  by_cases same : i.root = j.root
  · trop [early.start.fast, hz, s.un_sib (T.q b) hij same, early.separation.2]
  · trop [early.persists same, early.start.far same]

lemma after (T : UArc m d) {c t a}
    (hc : c ∈ T.I) (ht : t ∈ T.I) (hct : c ≤ t)
    (he : T.energy ≺₀ 1) (safe : Safe g D s (T.q c) (T.v c) a) :
    Stable s (T.v c) (T.q t) (T.v t) := by
  have h := Safe.stable (a := a) (s := s) (D := D) (T.shift c) he (sub_nonneg.mpr hct)
    (by simpa) (by simpa) (by simpa)
  simpa using h

/-- If queried early, stability is already part of the opening
estimates. Otherwise we can sample a cut on the trajectory that
passes the tests, and then apply the separation criterion. -/
lemma travel (hd : d = 2 ∨ d = 3)
    (count : Fintype.card κ = 2 ∨ Fintype.card κ = 3 ∧ d = 3)
    {L B : Ul ℝ} (T : UArc m d)
    (budget : Budget (Fintype.card ι) g L B)
    (fund : Funded B (fun i => std (edgeProbe (m := m) (κ := κ) i) L) T)
    {a t} (ha : a ∈ T.I) (ht : t ∈ T.I) (hat : a ≤ t) (he : T.energy ≺₀ 1)
    (hi : 0 < D ∧ 1 ≺₀ D) (dp : D ≼⟦g⟧ 1)
    (ho : s.Opening g (T.q a) (T.v a))
    (hv : ∀ i, un (s.upos i (T.v a)) ≼₀ 1)
    (hz : un (s.uY (T.v a)) ≍₀ 1) (hL : T.R a ≼⟦g⟧ L) :
    Stable s (T.v a) (T.q t) (T.v t) := by
  rcases SB.window T ha ht hat ho (by trop [hz, he]) with e | ⟨x, y, lt, hr, sub, dur, early⟩
  · exact early_stable e hz
  -- Otherwise sample a paid cut.
  obtain ⟨c, hc, _, hy, ok⟩ := fund lt sub
  obtain ⟨e, dur'⟩ := early c hc
  have cut := e.cut dur'
  have tests := pass_of_paid hd count budget ok
    (by rw [T.H_eq (sub hc)]; trop [he]) cut.toCut
    (by utrop <UArc.q, UArc.v> [cut.clock, dur, dur', hy])
    (fun i k hne => by
      utrop <UArc.q, UArc.v> [ho.far hne, cut.retro hne, s.uedge_bound i k (T.q a),
        T.R_asymp a, hL])
  have st := early_stable e hz
  obtain ⟨_, safe⟩ := safe st hz hv hi dp cut.toCut (fun _ _ hn => by
    trop [cut.retro hn, e.persists hn]) tests
  exact st.trans (after T (sub hc) ht (hc.2.trans hr) he safe)

end Cut

/-! ## Flight probes -/

open Ul Set Flux
open scoped Gauge

abbrev Others (ι : Type) [Fintype ι] := Fin (Fintype.card ι - 3)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ} {m : Mass ι}

/-- Probe both frames for short-mode exclusion, and cuts for edge products. -/
public def Tag (m : Mass ι) :=
  let κ := Others ι
  Third.Tag ι ⊕ Sites m κ × Frame κ × Site κ × Site κ

public instance : Finite (Tag m) := by unfold Tag; dsimp only; infer_instance

public def flightProbe : Tag m → ℝ → Probe (Phase ι d × ℝ) :=
  Sum.elim (Third.probe m) edgeProbe

variable [World] {g : Gauge (Ul ℝ)} {L D B : Ul ℝ}

/-- For five bodies (plane or space) and six bodies (space), under
funding and initial bounds. Suppose on a prefix of radius up to L we
already have a speed ceiling at separation D/4. Then on this
prefix we already have exclusion of three short modes. And if that
ceiling is achieved at separation D, we have a speed ceiling (at
separation D) also after that prefix, and at most one close pair. -/
public theorem flight (total : m.total = 1)
    (hd : d = 2 ∨ d = 3) (count : Fintype.card ι = 5 ∨ Fintype.card ι = 6 ∧ d = 3)
    (budget : Budget (Fintype.card ι) g L B)
    (pos : 0 < D) (big : 1 ≺₀ D) (dp : D ≼⟦g⟧ 1)
    {T : UArc m d}
    (fund : Funded B (fun i => std (flightProbe (m := m) i) L) T)
    (energy : T.energy ≺₀ 1) (init : un (T.v T.lo) ≺₀ 1)
    (far : 1 ≺⟦g⟧ uminSep (T.q T.lo))
    {r} (mem : r ∈ T.I)
    (size : ∀ t ∈ Icc T.lo r, T.R t ≼⟦g⟧ L)
    (cap : ∀ t ∈ Icc T.lo r, ∀ S, USep (T.q t) (D/4) S → un (m.uc S (T.v t)) ≼₀ 1) :
    (∀ t ∈ Icc T.lo r, 0 < ugap 2 (T.q t) ∧ 1 ≺⟦g⟧ ugap 2 (T.q t)) ∧
    ((∃ t ∈ Icc T.lo r, ∃ S, USep (T.q t) D S ∧ 1 ≼₀ un (m.uc S (T.v t))) →
      ∀ t ∈ T.I, r ≤ t →
        1 ≺₀ ugap 1 (T.q t) ∧ (∀ S, USep (T.q t) D S → un (m.uc S (T.v t)) ≼₀ 1)) := by
  let κ := Others ι
  have card : Fintype.card ι = Fintype.card κ + 3 := by rw [Fintype.card_fin]; omega
  have : Nonempty κ := ⟨⟨0, by omega⟩⟩
  have cheap : (if Fintype.card ι = 5 then L else L ^ 3) ≺⟦g⟧ B := by
    have high := log_inf (show 0 < L ∧ 1 ≺₀ L by trop [budget.pos, budget.large])
    split
    · trop [budget.large, budget.five ‹_›, high]
    · trop [budget.large, budget.six (by omega), high]
  let T₀ := T.subarc mem.1 le_rfl mem.2
  have paid : Funded B (fun i => std (Third.probe m i) L) T₀ :=
    (fund.reindex Sum.inl).subarc _ _ _
  have modes := Third.twoModes (by omega) hd budget.pos cheap paid
    (show T.energy ≼⟦g⟧ 1 by trop [energy]) far size
    (show 0 < D/4 by trop [pos]) (by trop [dp])
    (fun t ht S sep => (cap t ht S sep).mono bot_le)
  refine ⟨modes, fun witness => ?_⟩
  obtain ⟨z, hz, S, sep, reach⟩ := witness
  let v := un (m.uc S (T.v z))
  have vp : 0 < v ∧ 1 ≼₀ v := by utrop [reach]
  obtain ⟨s, a, launch⟩ := Kinematic.launch total κ card T₀ pos vp.1 (by trop [big, vp]) dp
    (show un (T.v T.lo) ≺₀ v by trop [init, vp])
    (show T.energy ≺₀ v^2 by trop [energy, vp]) (fun t ht => twoModes_of_gap (modes t ht))
    cap ⟨z, hz, S, sep, le_rfl⟩

  intro t ht hrt
  have ha : a ∈ T.I := ⟨launch.mem.1, launch.mem.2.trans mem.2⟩
  have speed : un (s.uY (T₀.v a)) ≍₀ 1 := by
    utrop <Sites.uY, Sites.uedge> [launch.speed, launch.bounded Site.A, launch.bounded Site.B, vp]
  have bounded : ∀ i, un (s.upos i (T.v a)) ≼₀ 1 := launch.bounded
  have st := travel hd (κ := κ) (by omega) T budget (fund.reindex Sum.inr) ha ht
    (launch.mem.2.trans hrt) energy ⟨pos, big⟩ dp launch.opening bounded speed
    (size _ launch.mem)
  refine ⟨sites_sparse s st.binary st.far, fun S sep => ?_⟩
  obtain ⟨i, h⟩ := via_site s (T.v t) sep (by trop [st.binary, pos, big])
  trop [h, st.vel i, bounded i]

end OAI.MathematicalPhysics.NewtonianGravity.One.SC
