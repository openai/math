module

public import OAI.MathematicalPhysics.NewtonianGravity.One.SD.Rays
public import OAI.MathematicalPhysics.NewtonianGravity.One.EntropyBasic
import OAI.MathematicalPhysics.NewtonianGravity.One.Angle
import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
import OAI.MathematicalPhysics.NewtonianGravity.Cluster

/-!
# Packet volume bound for bad rays (Paper I, SD)

The final lemma here is `estimate`. It's the key volume calculation
for the exclusion of bad rays at a cut.
We recall packet coordinates:

* The two positions x(C), x(D) are the outsider positions (relative to
  the sibling site-pair center), extrapolated back to clock zero.
  We'll have x(C) of size S between 1 and L, and x(D) of size L.
* A velocity datum consists of the two outsider velocities in these
  same relative coordinates, and sibling relative velocity. Thus
  9 dimensions.
* From these we get all the cross-edge rays.

Velocity is bounded and there's a root angular momentum constraint.
Our two ray tests (with and without impulse correction) take a common
form, with three edge labels i,j,k and an extra label θ. The appropriate
width product is too small.

We peel off the position coordinates, pricing in particular the
near-collinearity of the root triangle; set up velocity coordinates;
then count the velocity volume within a fixed triangle. This gives a
cloud cost of L, in the gauge controlling log L. Relevant
volume here is ambient packet volume; the reduction from the
actual phase space is separate.
-/

noncomputable section

open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed

namespace OAI.MathematicalPhysics.NewtonianGravity.One.SD.Gate
open Ul Scale
open scoped FastEntropy

@[expose] public section

-- Table (system of sites), Labels, Triangle: ambient data. We
-- make them classes so we don't have to carry them in the notation.
class Table where
  ι : Type
  m : Mass ι
  s : Sites m Bool

open Table

/-- The finite test labels:
* C shorter outsider, D the other.
* i, j, k form a tree.
* θ for a normal component cost.
-/
class Labels where
  C : Bool
  i : Edge
  j : Edge
  k : Edge
  θ : Edge
  tree : Tree i j k

instance : Finite Labels := by
  apply Finite.of_injective (fun l => (@Labels.C l, @Labels.i l, @Labels.j l, @Labels.k l, @Labels.θ l))
  rintro ⟨⟩ ⟨⟩ h
  cases h
  rfl

abbrev Positions := Config Bool 3
abbrev Velocities := Positions × V 3
abbrev Packets := Packet Bool 3

abbrev Pos [World] := Ul Positions
abbrev Vel [World] := Ul Velocities

open Labels

def D [Labels] := !C

lemma either [Labels] (a : Bool) : a = C ∨ a = D := by
  unfold D; cases a <;> cases C <;> decide

section
variable [World]

def r (x : Pos) (a : Bool) := un (x.at a)

variable [Table] [Labels]

/-- Ray data from the packet. -/
def rays (x : Pos) (v : Vel) (a : Edge) : Ray where
  x := x.at a.2
  v := v.fst.at a.2 - std (s.coeff a.src) • v.snd

/-- Width product: four factors, with `Z` for j. -/
def product (c : K) (R : Edge → Ray) :=
  (R θ).w * (R i).w * (R k).w * (R i).Z (R j) c

variable [Scale]

structure Shape (x : Pos) : Prop where
  lower : 1 ≼ r x C
  upper : r x C ≼ L
  long : r x D ≍* L

/-- Our target data. j₀ is the specified angular momentum.
c is the impulse coefficient, possibly zero (plain width test). -/
structure Target (j₀ : E) (c : K) (x : Pos) (v : Vel) : Prop where
  shape : Shape x
  speed (hc : c ≠ 0) : 1 ≼ (rays x v i).l
  narrow : (r x C)^2 * product c (rays x v) ≼ 1
  vel : un v ≼ 1
  ang : un (s.urootJ x v.fst - j₀) ≼ 1

end

end

open Table Labels

/-! ## The triangle -/

section
variable [World]

def axis (x : Pos) (a : Bool) := dir (x.at a)

variable [Labels]

def sine (x : Pos) := un (axis x D ×ₚ axis x C)

variable [Scale] {x : Pos}

lemma Shape.pos (h : Shape x) (a) : 0 < r x a := by
  rcases either a with rfl | rfl
  · utrop <r> [h.lower]
  · utrop <r> [h.long, large]

lemma Shape.unit (h : Shape x) (a) : un (axis x a) = 1 :=
  un_dir (h.pos a)

lemma Shape.sine_le (h : Shape x) : sine x ≼ 1 := by
  utrop <sine> [h.unit C, h.unit D]

/-- Fixed triangle in the bounds, away from exact collinearity. -/
class Triangle where
  x : Pos
  shape : Shape x
  good : 0 < sine x
  goal : E
  c : K
  /-- Optional offset, so that even in the uncorrected case we have a
  good denominator when taking a ratio of longitudinal velocities. -/
  d : K
  small : d ≼ 1
  trueRatio : c ≠ 0 → d = 0

end

/-! ## Position rate -/

lemma positions_dim : Module.finrank ℝ Positions = 6 := by
  rw [Module.finrank_pi_fintype, Fintype.sum_bool, finrank_euclideanSpace_fin]

lemma pair_sub [World] {A B : Type} [AddGroup A] [AddGroup B]
    (a a' : Ul A) (b b' : Ul B) :
    pair a b - pair a' b' = pair (a - a') (b - b') := by transfer; rfl

/-- Scalar component at variable rate, within a polynomial range. -/
lemma charge [World] [Scale] {α : Type} {u : Set α} {f ρ : α → K}
    (n : ℕ) (z : K)
    (h : ∀ a ∈ u, f a - z ≼ ρ a)
    (hr : ∀ a ∈ u, ∀ b ∈ u, ρ a ≼ L ^ n * ρ b) :
    Code g u f ρ :=
  (Code.log_real large n z h hr).mono fun _ _ => by trop [log_le]

section
variable [World] [Scale] [Labels]

lemma positions_change {u : Set Pos} :
    Change g u (fun x => pair (x.at D) (x.at C)) := by
  refine Change.of_lower ?_ ?_ large ?_
  · rw [Module.finrank_prod, positions_dim, finrank_euclideanSpace_fin]
  · transfer
    exact ⟨trivial, Cloud.mapB_iff.mpr (Continuous.measurable (by fun_prop))⟩
  · intro x _ y _
    obtain ⟨a, eq⟩ := exists_un_at (x - y)
    rw [eq, pair_sub, sub_at, un_pair]
    rcases either a with rfl | rfl <;> trop

def tangentialRate (x : Pos) := r x C * (sine x + (L^3)⁻¹)

/-- Sphere-volume pricing with cutoff at extreme near-collinearity.
Above the cutoff this is of order L³ times S³ times sine squared.
We achieve the gain by using the transverse position of C relative
to the D axis. -/
def positionRate (x : Pos) := L^3 * (r x C * (tangentialRate x)^2)

omit [Scale] in
lemma short_tang (a : Axis 3) {x} (he : axis x D = a.dir) (h : 0 ≤ r x C) :
    un (a.tang (x.at C)) = r x C * sine x := by
  have cx : r x C • axis x C = x.at C := smul_dir _
  rw [← cx, Axis.tang_smul, un_smul, abs_of_nonneg h, Axis.norm_tang, sine, he]
  rfl

lemma position_code {u : Set Pos} (hs : ∀ x ∈ u, Shape x) :
    Code g u id positionRate := by
  have first : Code g u (fun x => x.at D) (fun _ => L^3) :=
    Code.vnorm (fun x hx => (hs x hx).long.1)
  apply Code.change positions_change
  refine first.prod (σ := fun x => r x C * (tangentialRate x)^2) fun y hy => ?_
  let a : Axis 3 := ⟨axis y D, (hs y hy).unit D⟩
  apply Code.axis a
  apply Code.prod_of
  · apply charge 1 0
    · intro x _
      utrop <r>
    · intro x hx z hz
      trop [(hs x hx.1).upper, (hs z hz.1).lower]
  · refine (Code.vlog_ball (ρ := tangentialRate) large 4 0 ?_ ?_).mono ?_
    · intro x hx
      have eq : axis x D = a.dir := congrArg dir hx.2
      rw [id_eq, sub_zero, short_tang a eq ((hs x hx.1).pos C).le]
      utrop <tangentialRate, sine> [Scale.pos]
    · intro x hx z hz
      utrop <tangentialRate, sine> [(hs x hx.1).upper, (hs x hx.1).sine_le, (hs z hz.1).lower,
        Scale.pos, large]
    · intro x _
      change log L * (tangentialRate x)^2 ≼ _
      trop [log_le]

end

open Triangle

section
variable [World] [Scale] [Labels] [Triangle]

def S := r x C
def σ := sine x
def fiberRate := (L^2 * S^3 * σ^2)⁻¹

variable [Table]

structure Candidate (v : Vel) : Prop extends Target goal c x v where
  den : 1 ≼ ((rays x v i).l + d)

def slice : Set Vel := {v | Candidate v}

end

/-! ## Root angular momentum -/

lemma root_sum [Labels] {A : Type} [AddCommMonoid A] (f : Option Bool → A) :
    ∑ a, f a = f none + (f (some C) + f (some D)) := by
  rw [Fintype.sum_option, Fintype.sum_bool]
  unfold D; cases C
  · rw [add_comm (f (some true))]; rfl
  · rfl

variable [World]

/-- Outsider velocity relative to sibling CM. -/
def raw (a : Bool) : Vel →ₗ[K] E where
  toFun v := v.fst.at a
  map_add' _ _ := by transfer; rfl
  map_smul' _ _ := by rw [RingHom.id_apply]; transfer; rfl

lemma raw_eq (a) (v) : raw a v = v.fst.at a := rfl

/-- The sibling relative velocity. -/
def split : Vel →ₗ[K] E where
  toFun v := v.snd
  map_add' _ _ := by transfer; rfl
  map_smul' _ _ := by rw [RingHom.id_apply]; transfer; rfl

def proj (x : E) : E →ₗ[K] K where
  toFun y := inn x y
  map_add' _ _ := by uvector
  map_smul' _ _ := by rw [RingHom.id_apply, smul_eq_mul]; uvector

lemma component (x : E) (f : Vel →ₗ[K] E) (v) :
    ((proj x).comp f) v = inn x (f v) := rfl

def spin (x : E) : E →ₗ[K] E where
  toFun y := x ×ₚ y
  map_add' _ _ := by uvector
  map_smul' _ _ := by rw [RingHom.id_apply]; uvector

section
variable [Table]

/-- Root masses (`none` for the siblings). -/
def wt (a) := std (s.rmass a)

lemma wt_pos (a) : 0 < wt a := by
  unfold wt; transfer; exact s.rootMass_pos _

lemma wt_one [Scale] (a) : wt a ≍* 1 := by
  utrop <wt> [wt_pos a]

variable [Labels]

def total := wt none + (wt C + wt D)

lemma total_pos : 0 < total := add_pos (wt_pos none) (add_pos (wt_pos _) (wt_pos _))

lemma total_one [Scale] : total ≍* 1 := by
  utrop <total> [wt_one C, wt_one D, wt_one none, wt_pos C, wt_pos D, wt_pos none]

def cm : Vel →ₗ[K] E := total⁻¹ • (wt C • raw C + wt D • raw D)

/-- Centered outsider velocity. -/
def centered (a) := raw a - cm

/-- Root angular momentum as a function of packet velocities. -/
def angular (x : Pos) :=
  wt C • (spin (x.at C)).comp (centered C) + wt D • (spin (x.at D)).comp (centered D)

lemma cm_eq (v) : cm v = total⁻¹ • (wt C • raw C v + wt D • raw D v) := rfl

lemma centered_eq (a) (v) : centered a v = raw a v - cm v := rfl

lemma angular_formula (x : Pos) (v : Vel) :
    angular x v = wt C • (x.at C ×ₚ centered C v)
      + wt D • (x.at D ×ₚ centered D v) := rfl

lemma angular_eq (x : Pos) (v : Vel) :
    s.urootJ x v.fst = angular x v := by
  simp only [angular_formula, centered_eq, cm_eq, raw_eq, total, wt]
  transfer
  rw [Sites.rootJ, Mass.cJ, Mass.J, s.rootMass_pos.form_rel_left, Mass.inMass_form, root_sum]
  simp only [Mass.rel_apply, Mass.center_apply, Mass.weight, root_sum, Sites.embed_none,
    Sites.embed_some, ContinuousLinearMap.map_zero, zero_apply, smul_zero, zero_add]

lemma balance (v : Vel) :
    wt none • cm v = wt C • centered C v + wt D • centered D v := by
  simp only [centered_eq]
  have e : total • cm v = wt C • raw C v + wt D • raw D v :=
    smul_inv_smul₀ total_pos.ne' _
  unfold total at e
  uvector [e]

end

lemma raw_le [Scale] (a) (v : Vel) : un (raw a v) ≼ un v := by
  rw [raw_eq]
  trop [un_prod v, un_at_le v.fst a]

/-! ## The tree -/

omit [World] in
/-- Our three edges cover a row and a column. -/
lemma tree_cover [Labels] (P : Edge → Prop) (hi : P i) (hj : P j) (hk : P k) :
    ∃ a b, (∀ y, P (a, y)) ∧ (∀ x, P (x, b)) := by
  let s : Finset Edge := {i, j, k}
  have size : s.card = 3 := by simp [s, tree.ij, tree.ik, tree.jk]
  have : sᶜ.card = 1 := by rw [Finset.card_compl, size]; decide
  obtain ⟨⟨a, b⟩, e⟩ := Finset.card_eq_one.mp this
  have h : ∀ u ∈ s, P u := by simp [s, hi, hj, hk]
  have h' (x y) (ne : (x, y) ≠ (a, b)) : P (x, y) := by
    apply h
    rwa [← Finset.notMem_compl, e, Finset.mem_singleton]
  exact ⟨!a, !b, fun y => h' _ _ (by simp), fun x => h' _ _ (by simp)⟩

section
variable [Table]

def coeff (a : Bool) := std (s.coeff (.inl a))

/-- Cross edge velocity. -/
def edge (a : Edge) := raw a.2 - coeff a.1 • split

lemma edge_eq (a) (v) : edge a v = raw a.2 v - coeff a.1 • v.snd := rfl

lemma coeff_sign : coeff false < 0 ∧ 0 < coeff true := by
  unfold coeff; transfer
  have pos := add_pos (s.wt_pos Site.A) (s.wt_pos Site.B)
  exact ⟨neg_lt_zero.mpr (div_pos (s.wt_pos _) pos), div_pos (s.wt_pos _) pos⟩

variable [Scale]

lemma coeff_one (a : Bool) : coeff a ≍* 1 := by
  cases a <;> utrop <coeff> [coeff_sign]

lemma edge_le (a) (v : Vel) : un (edge a v) ≼ un v := by
  rw [edge_eq]
  trop [coeff_one a.1, raw_le a.2 v, un_prod v]

lemma via_edges [Labels] {v : Vel} {r : K}
    (hi : un (edge i v) ≼ r) (hj : un (edge j v) ≼ r) (hk : un (edge k v) ≼ r) :
    un v ≼ r := by
  obtain ⟨a, b, row, col⟩ := tree_cover (fun i => un (edge i v) ≼ r) hi hj hk
  simp only [edge_eq] at row col
  have hz : un v.snd ≼ r := by
    vtrop [col true, col false, coeff_sign, coeff_one false] via [(coeff true - coeff false) • v.snd]
  obtain ⟨y, hy⟩ := exists_un_at v.fst
  rw [← raw_eq] at hy
  trop [row y, hz, hy, coeff_one a, un_prod v]

end

/-! ## Frame and coordinates -/

variable [Scale] [Labels] [Triangle]

lemma S_pos : 0 < S := shape.pos C
lemma S_upper : S ≼ L := shape.upper
lemma σ_pos : 0 < σ := good
lemma σ_upper : σ ≼ 1 := shape.sine_le

def n := axis x

def N := dir (n D ×ₚ n C)

def tangent (a) := N ×ₚ n a

lemma unit (a) : un (n a) = 1 := shape.unit a
lemma coord (a) : r x a • n a = x.at a := smul_dir _
lemma N_unit : un N = 1 := un_dir good
lemma N_cross : n D ×ₚ n C = σ • N := (smul_dir _).symm

lemma perp (a) : inn N (n a) = 0 := by
  unfold N dir
  rcases either a with rfl | rfl
  · uvector [inn_cross (n C) (n D), @wedge_swap 3]
  · uvector [inn_cross (n D) (n C)]

lemma tangent_cross (a b) : tangent a ×ₚ n b = -(inn (n a) (n b)) • N := by
  rw [tangent, triple, perp, zero_smul, zero_sub, neg_smul]

lemma inn_tangent (a) (y) :
    inn (tangent a) y = inn N (n a ×ₚ y) := by
  unfold tangent
  uvector [cycle y N (n a)]

lemma tangent_unit (a) : un (tangent a) = 1 :=
  (un_cross_of_orth N_unit (perp a)).trans (unit a)

lemma self (a) : inn (n a) (n a) = 1 := by rw [inn_self, unit, one_pow]
lemma N_self : inn N N = 1 := by rw [inn_self, N_unit, one_pow]

lemma frame (a) (y) : y =
    inn (n a) y • n a + (inn (tangent a) y • tangent a + inn N y • N) := by
  have h := triple (tangent a) y (tangent a)
  have e : tangent a ×ₚ y = inn N y • n a - inn (n a) y • N := triple ..
  rw [inn_self, tangent_unit, one_pow, e] at h
  have e' : tangent a ×ₚ N = n a := by
    unfold tangent
    uvector [triple N (n a) N, N_self, perp a]
  uvector [h, tangent_cross a a, self a, e', @wedge_swap 3]

variable [Table]

/-- Centered velocity normal components. -/
def h (a) := (proj N).comp (centered a)

def normal (a) := (proj N).comp (edge a)
def long (a : Edge) := (proj (n a.2)).comp (edge a)
def tang (a : Edge) := (proj (tangent a.2)).comp (edge a)

/-- Ratio used in the lever prediction. In the plain width test
we still use this coordinate, with a suitable translation d. -/
def ξ (v : Vel) := long j v / (long i v + d)

lemma edge_frame (a) (v) :
    edge a v =
      long a v • n a.2 + (tang a v • tangent a.2 + normal a v • N) :=
  frame _ _

lemma transverse (a) (v) :
    (rays x v a).p = tang a v • tangent a.2 + normal a v • N :=
  sub_eq_of_eq_add' (edge_frame a v)

/-- One edge normal component and the centered ones control all the rest. -/
lemma normal_control {v : Vel} {M}
    (hc : h C v ≼ M) (hd : h D v ≼ M) (ht : normal θ v ≼ M)
    (a) : normal a v ≼ M := by
  have bal : wt none * inn N (cm v) = wt C * h C v + wt D * h D v := by
    simp only [h, component]
    uvector [congrArg (inn N) (balance v)]
  have center : inn N (cm v) ≼ M := by
    trop [bal, hc, hd, wt_one none, wt_one C, wt_one D]
  have any (a) : h a v ≼ M := (either a).elim (fun e => e.symm ▸ hc) (fun e => e.symm ▸ hd)
  have eq (a) :
      normal a v = h a.2 v + inn N (cm v) - coeff a.1 * inn N v.snd := by
    rw [normal, component, edge_eq, h, component, centered_eq]; uvector
  trop [eq θ, ht, any θ.2, coeff_one θ.1, eq a, any a.2, coeff_one a.1, center]

lemma normal_transverse (a : Edge) (v) :
    normal a v ≼ (rays x v a).w := by
  have e : normal a v = inn N (rays x v a).p := by
    change inn N _ = inn N (edge a v - long a v • n a.2)
    uvector [perp a.2]
  rw [e, ← (rays x v a).un_p (shape.pos a.2)]
  trop [N_unit]

lemma tang_transverse (a : Edge) (v) :
    tang a v ≼ (rays x v a).w := by
  rw [tang, component, inn_tangent]
  change _ ≼ un (n a.2 ×ₚ edge a v)
  trop [N_unit]

variable {v w : Vel}

lemma long_le (hv : v ∈ slice) (a) : long a v ≼ 1 := by
  rw [long, component]; trop [unit a.2, edge_le a v, hv.vel]

lemma tang_bound (hv : v ∈ slice) (a) : tang a v ≼ 1 := by
  rw [tang, component]; trop [tangent_unit a.2, edge_le a v, hv.vel]

lemma denominator (hv : v ∈ slice) : (long i v + d) ≍* 1 :=
  ⟨by trop [long_le hv i, small], hv.den⟩

lemma ratio_le (hv : v ∈ slice) : ξ v ≼ 1 := by
  utrop <ξ> [long_le hv j, denominator hv]

lemma via_ratio (hv : v ∈ slice) : long j v = ξ v * (long i v + d) :=
  (div_mul_cancel₀ _ (by trop [denominator hv])).symm

lemma via_ratio_sub (hv : v ∈ slice) (hw : w ∈ slice) :
    long j (v - w) =
      ξ v * long i (v - w) + (ξ v - ξ w) * (long i w + d) := by
  rw [map_sub, map_sub, via_ratio hv, via_ratio hw]
  uvector

lemma angular_error (hv : v ∈ slice) (hw : w ∈ slice) :
    un (angular x (v - w)) ≼ 1 := by
  rw [map_sub, ← angular_eq, ← angular_eq]
  vtrop [hv.ang, hw.ang]

/-! ## Chart

We organize the coordinates to facilitate peeling in the next step.
`bundle` (six coordinates) is enough to fix the correction in our
prediction on j. We can then price the transverse coordinate on j.
We leave two longitudinal coordinates to the end.
-/

def normals (v) := pair (h C v) (h D v)

def thin (v) := pair (normal θ v) (pair (tang i v) (tang k v))

def bundle (v) := pair (ξ v) (pair (normals v) (thin v))

def longs (v) := pair (long i v) (long k v)

def chart (v) := pair (bundle v) (pair (tang j v) (longs v))

structure Same (v w : Vel) : Prop where
  ratio : ξ v = ξ w
  normals (a) : normal a v = normal a w
  first : tang i v = tang i w
  third : tang k v = tang k w

lemma same (e : bundle v = bundle w) : Same v w := by
  simp only [bundle, normals, thin, Cloud.pair_inj] at e
  obtain ⟨ratio, ⟨hc, hd⟩, hθ, ti, tk⟩ := e
  refine ⟨ratio, fun a => ?_, ti, tk⟩
  have b : normal a (v - w) ≼ 0 :=
    normal_control (by rw [map_sub, hc, sub_self])
      (by rw [map_sub, hd, sub_self]) (by rw [map_sub, hθ, sub_self]) _
  rw [map_sub] at b
  exact sub_eq_zero.mp (by trop [b])

omit [Table] [Triangle] [Labels] in
lemma pair_close {A B : Type} [NormedAddCommGroup A] [NormedAddCommGroup B]
    (a a' : Ul A) (b b' : Ul B) (r : K) :
    un (pair a b - pair a' b') ≼ r ↔ un (a - a') ≼ r ∧ un (b - b') ≼ r := by
  rw [pair_sub, un_pair]
  constructor <;> intro h <;> trop [h]

omit [Table] [Triangle] [Labels] in
lemma real_close (x r : K) : un x ≼ r ↔ x ≼ r := by
  constructor <;> intro h <;> trop [h]

lemma chart_lower (hv : v ∈ slice) (hw : w ∈ slice) {r}
    (near : un (chart v - chart w) ≼ r) : un (v - w) ≼ r := by
  simp only [chart, bundle, normals, thin, longs, pair_close, real_close] at near
  obtain ⟨⟨ratio, ⟨short, other⟩, theta, ti, tk⟩, tj, li, lk⟩ := near
  rw [← map_sub] at short other theta ti tj tk li lk
  have bound (a) (l : long a (v - w) ≼ r) (t : tang a (v - w) ≼ r) :
      un (edge a (v - w)) ≼ r := by
    rw [edge_frame]
    trop [l, t, normal_control short other theta a, unit a.2, tangent_unit a.2, N_unit]
  refine via_edges (bound _ li ti) (bound _ ?_ tj) (bound _ lk tk)
  rw [via_ratio_sub hv hw]
  trop [ratio_le hv, li, ratio, denominator hw]

lemma chart_borel : Cloud.Borel chart := by
  unfold chart
  simp only [bundle, normals, thin, ξ, longs, h, normal, long, tang, component,
    centered_eq, cm_eq, edge_eq, raw_eq]
  transfer
  exact ⟨trivial, Cloud.mapB_iff.mpr (by fun_prop)⟩

lemma chart_change : Change g slice chart := by
  refine Change.of_lower ?_ chart_borel large
    (fun _ hv _ hw => chart_lower hv hw (.refl ..))
  simp only [Velocities, Module.finrank_prod, Module.finrank_self, positions_dim,
    V, finrank_euclideanSpace_fin]

end OAI.MathematicalPhysics.NewtonianGravity.One.SD.Gate

/-!
# Velocity slicing (Paper I SD)

In a fixed triangle we use the chart constructed above. Here is
the rate calculation. It's the same for both the plain and corrected
velocity tests. The four factors in the tested width product are now
assigned to four different coordinates in the volume count.

* Two centered velocities normal to the triangle: cost 1/(S L σ),
  using angular constraint, where σ is sine of the angle. No
  collinearity (that case already handled).
* Normal edge velocity on θ, and transverse in-plane velocities on i,k:
  cost their widths (clipped between 1/L² and 1).
* Also pay for ξ, a longitudinal velocity ratio. This completes
  `bundle`, so the correction in the predicted angular momentum
  is fixed. Therefore:
* Transverse in-plane velocity on j: cost the prediction magnitude (again clipped).
* Two longitudinal velocities: cost (including ξ) 1/(L σ), using
  angular constraint. We give ξ a nonuniform rate, to compensate
  cancellation.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.One.SD.Gate
open Ul Scale Table Labels Triangle
open scoped FastEntropy

section
variable [World] [Scale] [Labels] [Triangle] [Table]

/-! ## Normal components: in-plane angular constraints -/

lemma first_angular (v) :
    inn (n D) (angular x v) = wt C * S * σ * h C v := by
  rw [angular_formula, ← coord C, ← coord D]
  have e : inn (n D) (n C ×ₚ centered C v) = σ * h C v := by
    rw [← cycle, N_cross]
    simp only [h, component]; uvector
  unfold S
  uvector [e, inn_cross (n D) (centered D v)]

lemma second_angular {v} (hv : h C v = 0) :
    inn (tangent D) (angular x v) = -(wt D * r x D * h D v) := by
  have e (a) : inn (tangent D) (n a ×ₚ centered a v) =
      -(inn (n D) (n a) * h a v) := by
    rw [← cycle, tangent_cross]
    simp only [h, component]; uvector
  rw [angular_formula, ← coord C, ← coord D]
  uvector [e C, e D, self D, hv]

def normalRate := (S * σ)⁻¹ * L⁻¹

lemma normals_code : Code g slice normals (fun _ => normalRate) := by
  apply Code.prod
  · refine Code.real_diam fun v hv w hw => ?_
    rw [← map_sub]
    trop [first_angular (v - w), angular_error hv hw, unit D, wt_one C, S_pos, σ_pos]
  · intro z _
    refine Code.real_diam fun v hv w hw => ?_
    have e : h C (v - w) = 0 := by rw [map_sub, hv.2, hw.2, sub_self]
    rw [← map_sub]
    trop [second_angular e, angular_error hv.1 hw.1, tangent_unit D,
      wt_one D, shape.long, large]

/-! ## Four transverse coordinates -/

def clip (w : K) := min 1 |w| + (L^2)⁻¹

def narrow (a : Edge) (v) := clip (rays x v a).w
def Z (R : Edge → Ray) := (R i).Z (R j) c
def thinRate (v) := narrow θ v * (narrow i v * narrow k v)
def predictionRate (v) := clip (Z (rays x v))

omit [Triangle] [Table] [Labels] in
lemma thin_charge {u : Set Vel} {f : Vel → K} (w : Vel → K) (z : K)
    (h : ∀ v ∈ u, f v ≼ 1) (hw : ∀ v ∈ u, f v - z ≼ w v) :
    Code g u f (fun v => clip (w v)) := by
  have radius : ∃ y, ∀ v ∈ u, f v - y ≼ clip (w v) := by
    rcases g.le_or_gt z 1 with hz | hz
    · exact ⟨z, fun v hv => by utrop <clip> [hz, h v hv, hw v hv]⟩
    · exact ⟨0, fun v hv => by utrop <clip> [hz, h v hv, hw v hv]⟩
  obtain ⟨y, hy⟩ := radius
  exact charge 2 y hy (fun _ _ _ _ => by utrop <clip> [large])

/-- Product of the four transverse widths is at most 1/S² by `Target`; the
same holds for their clipped values. -/
lemma width_product {v} (hv : v ∈ slice) :
    S^2 * thinRate v * predictionRate v ≼ 1 := by
  utrop <S, product, Z, thinRate, narrow, clip, predictionRate>
    [hv.narrow, S_upper, large]

lemma thin_code : Code g slice thin thinRate := by
  have a : Code g slice (normal θ) (narrow θ) :=
    thin_charge _ 0 (fun v hv => by rw [normal, component]; trop [N_unit, edge_le θ v, hv.vel])
      (fun _ _ => by rw [sub_zero]; exact normal_transverse ..)
  have b (k) : Code g slice (tang k) (narrow k) :=
    thin_charge _ 0 (fun _ hv => tang_bound hv k)
      (fun _ _ => by rw [sub_zero]; exact tang_transverse ..)
  exact a.prod_of ((b i).prod_of (b k))

def correction (v) :=
  (c * (rays x v i).lever (rays x v j)) • (rays x v i).kick

lemma correction_fixed {v w} (e : Same v w) : correction v = correction w := by
  unfold correction
  by_cases hc : c = 0
  · simp only [hc, zero_mul, zero_smul]
  have p : (rays x v i).p = (rays x w i).p := by
    rw [transverse, transverse, e.first, e.normals i]
  have speed : (rays x v i).w = (rays x w i).w := by
    rw [← (rays x v i).un_p (shape.pos i.2), ← (rays x w i).un_p (shape.pos i.2), p]
  have ratio :
      (rays x v i).ratio (rays x v j) = (rays x w i).ratio (rays x w j) := by
    simpa only [ξ, trueRatio hc, add_zero] using! e.ratio
  unfold Ray.lever Ray.kick
  rw [speed, ratio, p]
  rfl

def mates (w) := {v ∈ slice | bundle v = bundle w}

lemma prediction_code (w) :
    Code g (mates w) (tang j) predictionRate := by
  let z := -inn (tangent j.2) (correction w)
  refine thin_charge _ z (fun _ hv => tang_bound hv.1 _) fun v hv => ?_
  have e : tang j v - z = inn N (n j.2 ×ₚ (edge j v + correction v)) := by
    simp only [z, tang, component]
    rw [← inn_tangent, correction_fixed (same hv.2)]
    uvector
  rw [e]
  change _ ≼ un (n j.2 ×ₚ (edge j v + correction v))
  trop [N_unit]

end

/-! ## Angular slopes -/

section
variable [World] [Scale] [Labels] [Triangle] [Table]

def J := (proj N).comp (angular x)

/-- Coefficients in the remaining angular component for changes
along the three longitudinal directions in tree coordinates. -/
structure Slopes (A B P : K) : Prop where
  eval (v) (t u w : K)
    (hi : edge i v = t • n i.2)
    (hj : edge j v = u • n j.2)
    (hk : edge k v = w • n k.2) :
    J v = t * A + u * B + w * P

lemma slopes : ∃ A B P, Slopes A B P := by
  let F := (edge i).prod ((edge j).prod (edge k))
  have inj : F.ker = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun v eq => ?_
    obtain ⟨hi, e⟩ := Prod.mk.inj eq
    obtain ⟨hj, hk⟩ := Prod.mk.inj e
    have bound (a) (h : edge a v = 0) : un (edge a v) ≼ 0 := by rw [h, un_zero]
    have h := via_edges (bound _ hi) (bound _ hj) (bound _ hk)
    exact un_eq_zero.mp (by trop [h])
  -- Express J as a linear functional ℓ of tree velocities.
  obtain ⟨f, hf⟩ := F.exists_leftInverse_of_injective inj
  let ℓ := J.comp f
  refine ⟨ℓ (n i.2, 0, 0), ℓ (0, n j.2, 0), ℓ (0, 0, n k.2), ⟨fun v t u w hi hj hk => ?_⟩⟩
  have e : ℓ (F v) = J v := congrArg J (LinearMap.congr_fun hf v)
  simp only [← e, ← smul_eq_mul, ← ℓ.map_smul, ← ℓ.map_add]
  change ℓ (edge i v, edge j v, edge k v) = _
  simp only [hi, hj, hk, Prod.smul_mk, Prod.mk_add_mk, smul_zero, zero_add, add_zero]

variable {A B P : K}

def H := L * σ

omit [Table] in
lemma H_pos : 0 < H := mul_pos Scale.pos σ_pos

omit [Table] in
lemma trial : ∃ v : Vel, raw C v = n C ∧ raw D v = 0 ∧ v.snd = 0 := by
  simp only [raw_eq]; transfer
  refine ⟨(fun a => if a = C then _ else 0, 0), ite_eq_left rfl, ite_eq_right ?_, rfl⟩
  unfold D; cases C <;> decide

/-- A large slope. Test by moving the first outsider alone, longitudinally.
On the tree this has purely longitudinal velocities, with coefficients
0 or 1, but the angular functional sees size L σ. -/
lemma Slopes.large (hs : Slopes A B P) :
    H ≼ |A| + |B| + |P| := by
  obtain ⟨v, vc, vd, vz⟩ := trial
  have move (a) : ∃ t : K, t ≼ 1 ∧ edge a v = t • n a.2 := by
    rw [edge_eq, vz, smul_zero, sub_zero]
    rcases either a.2 with e | e
    · exact ⟨1, by rfl, by rw [e, vc, one_smul]⟩
    · exact ⟨0, by trop, by rw [e, vd, zero_smul]⟩
  have eq : angular x v =
      (-(wt D * r x D * total⁻¹ * wt C * σ)) • N := by
    rw [angular_formula, ← coord C, ← coord D]
    simp only [centered_eq, cm_eq, vc, vd]
    uvector [N_cross, @wedge_swap 3]
  have jval : J v = -(wt D * r x D * total⁻¹ * wt C * σ) := by
    rw [J, component, eq]
    uvector [N_self]
  have big : H ≼ J v := by
    utrop <H> [jval, wt_one C, wt_one D, total_one, shape.long]
  obtain ⟨t, ht, hi⟩ := move i
  obtain ⟨u, hu, hj⟩ := move j
  obtain ⟨w, hw, hk⟩ := move k
  trop [hs.eval v t u w hi hj hk, ht, hu, hw, big]

/-- Remaining linear constraint, on fibers with same bundle and j
transverse coordinate. -/
lemma Slopes.strip (hs : Slopes A B P) {v w} (hv : v ∈ slice) (hw : w ∈ slice)
    (e : Same v w) (tj : tang j v = tang j w) :
    (long i v - long i w) * (A + ξ v * B) + (long k v - long k w) * P ≼ 1 := by
  have frame (a) (eq : tang a v = tang a w) :
      edge a (v - w) = long a (v - w) • n a.2 := by
    rw [edge_frame]
    simp only [map_sub, eq, e.normals a, sub_self, zero_smul, add_zero]
  have ratio : long j (v - w) = ξ v * long i (v - w) := by
    rw [via_ratio_sub hv hw, e.ratio, sub_self, zero_mul, add_zero]
  have eq := hs.eval _ _ _ _ (frame i e.first) (frame j tj) (frame k e.third)
  rw [ratio, mul_comm (ξ v), mul_assoc (long i _), ← mul_add] at eq
  rw [← map_sub, ← map_sub, ← eq, J, component]
  trop [angular_error hv hw, N_unit]

/-! ## Paying for the ratio -/

/-- Effective leverage after fixing the ratio. Besides the two
remaining slopes we can use 1 (since velocity is bounded). -/
def slope (A B P t : K) := 1 + |A + t * B| + |P|

lemma Slopes.ratio_code (hs : Slopes A B P) :
    Code g slice ξ (fun v => slope A B P (ξ v) / H) := by
  rcases g.le_or_gt (|A| + |B| + |P|) B with dominates | small
  · -- Cancellation possible. Price by distance from the critical ratio.
    refine (thin_charge (fun v => slope A B P (ξ v) / H) (-A / B)
      (fun _ hv => ratio_le hv) ?_).mono ?_
    · intro v hv
      have big := hs.large.trans dominates
      have hn : B ≠ 0 := by trop [big, H_pos]
      have eq : ξ v - -A / B = (A + ξ v * B) / B := by uvector [hn]
      utrop <slope> [big, H_pos, eq]
    · intro v _
      utrop <slope, H, clip> [σ_upper, H_pos, Scale.large]
  · -- Trivial rate suffices.
    refine (Code.real (fun _ hv => ratio_le hv)).mono (fun v hv => ?_)
    utrop <slope> [hs.large, small, H_pos, ratio_le hv]

/-! ## The last two coordinates -/

omit [Table] [Triangle] [Labels] in
lemma strip_code {α : Type} {u : Set α} {f k : α → K} {a b : K}
    (hf : ∀ v ∈ u, f v ≼ 1) (hk : ∀ v ∈ u, k v ≼ 1)
    (h : ∀ v ∈ u, ∀ w ∈ u, (f v - f w) * a + (k v - k w) * b ≼ 1) :
    Code g u (fun v => pair (f v) (k v)) (fun _ => (1 + |a| + |b|)⁻¹) := by
  rw [← one_mul ((1 + |a| + |b|)⁻¹)]
  rcases g.le_or_gt a b with le | gt
  · refine (Code.real hf).prod fun z _ => Code.real_diam fun v hv w hw => ?_
    have bill := h v hv.1 w hw.1
    rw [hv.2, hw.2, sub_self, zero_mul, zero_add] at bill
    trop [bill, le, hk v hv.1, hk w hw.1]
  · refine Code.swap ((Code.real hk).prod fun z _ => Code.real_diam fun v hv w hw => ?_)
    have bill := h v hv.1 w hw.1
    rw [hv.2, hw.2, sub_self, zero_mul, add_zero] at bill
    trop [bill, gt, hf v hv.1, hf w hw.1]

lemma Slopes.longs_code (hs : Slopes A B P) (y z) :
    Code g {v ∈ mates y | tang j v = tang j z} longs
      (fun v => (slope A B P (ξ v))⁻¹) := by
  refine Code.mono (ρ := fun _ => (slope A B P (ξ y))⁻¹) ?_ ?_
  · refine strip_code (a := A + ξ y * B) (b := P)
      (fun _ hv => long_le hv.1.1 i) (fun _ hv => long_le hv.1.1 k) ?_
    intro v hv w hw
    rw [← (same hv.1.2).ratio]
    exact hs.strip hv.1.1 hw.1.1 (same (hv.1.2.trans hw.1.2.symm)) (hv.2.trans hw.2.symm)
  · intro v hv
    rw [(same hv.1.2).ratio]

/-! ## Assembling -/

lemma Slopes.chart_code (hs : Slopes A B P) :
    Code g slice chart (fun _ => fiberRate) := by
  have first :
      Code g slice bundle (fun v =>
        slope A B P (ξ v) / H * (normalRate * thinRate v)) :=
    hs.ratio_code.prod_of (normals_code.prod_of thin_code)
  have rest (y) :
      Code g (mates y) (fun v => pair (tang j v) (longs v))
        (fun v => predictionRate v * (slope A B P (ξ v))⁻¹) :=
    (prediction_code y).prod (fun z _ => hs.longs_code y z)
  refine (first.prod (fun y _ => rest y)).mono (fun v hv => ?_)
  utrop <H, normalRate, fiberRate> [width_product hv, S_pos, σ_pos, Scale.pos]

end

variable [World] [Scale] [Labels] [Table]

lemma velocity [Triangle] : Cost g slice fiberRate := by
  obtain ⟨A, B, P, hs⟩ := slopes
  apply Code.cost_id
  exact Code.change (m := chart) (by rw [Set.image_id]; exact chart_change) hs.chart_code

/-- Removing the auxiliary parameter d. If c = 0 we can shift
the longitudinal velocity by a fixed amount on a cloud for a good denominator,
since this won't affect the correction term (zero). -/
lemma fiber (p : Pos) (hp : Shape p) (good : 0 < sine p) (j₀ : E) (c : K) :
    Cost g {v | Target j₀ c p v} ((L^2 * (r p C)^3 * (sine p)^2)⁻¹) := by
  intro cloud hc
  let f (v) := inn (axis p i.2) (edge i v)
  suffices ∃ d, d ≼ 1 ∧ (c ≠ 0 → d = 0) ∧ ∀ v ∈ cloud.set, 1 ≼ f v + d by
    obtain ⟨d, small, hd, bound⟩ := this
    let : Triangle := ⟨p, hp, good, j₀, c, d, small, hd⟩
    exact velocity cloud (fun v hv => ⟨hc hv, bound v hv⟩)
  by_cases ne : c ≠ 0
  · exact ⟨0, by trop, fun _ => rfl, fun v hv => by rw [add_zero]; exact (hc hv).speed ne⟩
  obtain ⟨u, hu⟩ : ∃ u : Ul (Set ℝ), ∀ t, t ∈ u ↔ ∃ v ∈ cloud.box, -f v = t := by
    simp only [f, edge_eq, raw_eq]
    transfer
    exact ⟨{ t | _ }, fun _ => Iff.rfl⟩
  have bounded : ∀ t ∈ u, t ≼ 1 := by
    intro t ht
    obtain ⟨v, hv, rfl⟩ := (hu t).mp ht
    utrop [hp.unit i.2, edge_le i v, (hc hv).vel]
  obtain ⟨k, -, small, le⟩ := Cloud.uniform large bounded
  refine ⟨k + 1, by trop [small], fun e => (ne e).elim, fun v hv => ?_⟩
  rw [← add_assoc]
  trop [neg_le_iff_add_nonneg'.mp (le _ ((hu _).mpr ⟨v, hv, rfl⟩))]

/-- Cost of small width product. -/
public lemma estimate (j₀ : E) (c : K) :
    Cost g {q : Ul Packets | Target j₀ c q.fst q.snd} L := by
  refine Cost.peel (position_code ?_) ?_
  · rintro _ ⟨q, hq, rfl⟩
    exact hq.shape
  · intro p hp hn
    have h : Shape p := by
      obtain ⟨q, hq, rfl⟩ := hp
      exact hq.shape
    change Cost g {v | Target j₀ c (pair p v).fst (pair p v).snd} _
    simp only [fst_pair, snd_pair]
    rcases g.le_or_gt (sine p) (L^3)⁻¹ with le | big
    · -- Nearly collinear: trivial velocity cost suffices.
      refine (Cost.norm (a := 1) (fun _ hv => hv.vel)).mono ?_
      rw [one_pow]
      utrop <positionRate, tangentialRate> [le, large, hn, h.upper]
    · have good : 0 < sine p := by utrop <sine> [big]
      apply (fiber p h good j₀ c).mono
      utrop <positionRate, tangentialRate> [big, hn]

end OAI.MathematicalPhysics.NewtonianGravity.One.SD.Gate
