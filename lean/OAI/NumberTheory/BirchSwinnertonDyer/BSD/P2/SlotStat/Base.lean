module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotStat.Budget
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotStat.Mixed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Status


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotStat

open BSD.SharedCat Filter Finset Twist
open scoped Classical

variable {I P S : Type*}

local notation "T" => Twist I P S

section

variable [Fintype I]
  [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
  [Mass P ℝ] [Mass S ℝ] [Apart S] [Nulls S] [RREnergy S]
  [ParentEdges S] [SeamSite S] [IsDirectedOrder P] [IsDirectedOrder S]
variable {b : SlotStat (Twist I P S)} {s t v : Finset I} {q k : ℤ} {c : ℝ}
variable {Ω : Set (Twist I P S)} {D E : Twist I P S} {i j : I}
variable {ps qs : List (Cut (Twist I P S))} {A : Cut (Twist I P S)}

-- Uniform blocks of assumptions in this proof.

section

variable {U : Type*} [Zero U] [LE U] (a : SlotStat U)

/-- Signed Euler, with respect to a shift of the degrees. -/
def signed (q : ℤ) (ps : List (Cut U)) (D : U) : ℝ :=
  (-1)^q * a.euler ps D

@[simp] theorem signed_zero (ps : List (Cut U)) (D : U) :
    a.signed 0 ps D = a.euler ps D := by simp [signed]

theorem signed_succ (q : ℤ) (ps : List (Cut U)) (D : U) :
    a.signed (q+1) ps D = -a.signed q ps D := by
  simp [signed, zpow_add₀]

end


/-- An estimate from killing a map between double slots. -/
def BoundsDouble (b : SlotStat T) (A B G : Cut T) : Prop :=
  ∀ ps D k, b.betti (B :: A :: ps) D k ≤
    b.betti (G :: A :: ps) D k + b.betti (A :: ps) (D - B) (k+1)

/-- Arbitrarily large invisible unary cuts. -/
def Pliable (b : SlotStat T) (ps : List (Cut T)) (v : Finset I) : Prop :=
  ∀ i ∈ v, ∀ M : ℝ, ∃ p : Cut P, M ≤ mass p.val ∧
    ∀ D, b.Vanishes (unaryCut i p :: ps) D

/-- Pair guard inequality on a function of the seam determined
from Euler (the function destined to equal the energy). See `Kit.rigid`. -/
def RespectsCosts (b : SlotStat T) (i j : I) (f : S → ℝ) : Prop :=
  ∀ (r t : Cut S) (p : Cut P),
    let A := seamCut i j r
    let B := seamCut i j t
    let G := unaryCut j p
    b.BoundsDouble A B G →
    b.Pliable [B,A] {i,j} → b.Pliable [G,A] {i,j} →
    ∀ x,
      mass r.val * mass (rev t.val) + mass t.val * mass (rev r.val) -
        (f (x+r+t) - f (x+r) - f (x+t) + f x)
        ≤ mass r.val * mass p.val

/-- The inputs to the star calculation (besides inertia and normalization).

`rigid` is where the analytic and field-theoretic inputs are abstracted
out. Nonnegativity, the allowance bound and a certain mixed-difference
inequality are to force the energy of each seam.

`pin`: a sequence of rays of pins (e.g. choose each at a different prime).
`grid`: vanishing whenever we've cut by pins at two different locations,
and also by a seam on the same pair.
-/
structure Kit (b : SlotStat T) extends b.IsLES where
  pin (n : ℕ) : ℝ →+o P
  mass_pin (n x) : mass (pin n x) = x
  fresh_pin (x : Cut P) : ∀ᶠ n in atTop, ∀ y, apart x.val (pin n y)
  chinese (i : I) {x y : Cut P} : apart x.val y.val →
    ∀ ps D, b.Vanishes (unaryCut i x :: unaryCut i y :: ps) D
  grid {i j : I} {n m : ℕ} {p p' : Cut P} :
    pin n (mass p.val) = p.val → pin m (mass p'.val) = p'.val →
    n ≠ m → i ≠ j → ∀ (r : Cut S) {ps D},
      b.Vanishes (seamCut i j r :: unaryCut i p :: unaryCut j p' :: ps) D
  cheap : Cheap S
  rigid {i j : I} : i ≠ j → ∀ f : S → ℝ, (∀ x, 0 ≤ f x) →
    (∀ x u v, Allowance x u v → f x ≤ u*v) →
    b.RespectsCosts i j f → ∀ x, f x = rrEnergy x

attribute [simp] Kit.mass_pin

lemma cuts_sub {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
    [IsDirectedOrder U] (x : U) : ∃ p p' : Cut U, x = p.val - p'.val :=
  let ⟨y,h,hy⟩ := exists_ge_ge x 0
  ⟨⟨y,hy⟩, ⟨y-x,sub_nonneg.mpr h⟩, (sub_sub_cancel _ _).symm⟩

namespace Kit

def Pin (K : b.Kit) (n : ℕ) (p : Cut P) : Prop :=
  K.pin n (mass p.val) = p.val

end Kit

end

namespace Kit

lemma signed_cons [Fintype I]
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [Mass P ℝ] [Mass S ℝ] [Apart S] [Nulls S] [RREnergy S]
    [ParentEdges S] [SeamSite S] [IsDirectedOrder P] [IsDirectedOrder S]
    {b : SlotStat T}
    (K : b.Kit) (A : Cut T) (ps) (D) (q) :
    b.signed q (A :: ps) D = b.signed q ps D - b.signed q ps (D - A) := by
  simp [signed, K.euler_cons, mul_sub]

lemma signed_perm [Fintype I]
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [Mass P ℝ] [Mass S ℝ] [Apart S] [Nulls S] [RREnergy S]
    [ParentEdges S] [SeamSite S] [IsDirectedOrder P] [IsDirectedOrder S]
    {b : SlotStat T} {q : ℤ} {D : T} {ps qs : List (Cut T)}
    (K : b.Kit) (hp : ps.Perm qs) : b.signed q ps D = b.signed q qs D := by
  simp [signed, K.euler_perm hp]

lemma signed_sub [Fintype I]
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [Mass P ℝ] [Mass S ℝ] [Apart S] [Nulls S] [RREnergy S]
    [ParentEdges S] [SeamSite S] [IsDirectedOrder P] [IsDirectedOrder S]
    {b : SlotStat T} {q : ℤ} {D : T} {ps : List (Cut T)} {A : Cut T}
    (K : b.Kit) (hA : b.Vanishes (A :: ps) D) :
    b.signed q ps (D - A) = b.signed q ps D := by
  simp [signed, K.euler_sub hA]

lemma signed_add [Fintype I]
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [Mass P ℝ] [Mass S ℝ] [Apart S] [Nulls S] [RREnergy S]
    [ParentEdges S] [SeamSite S] [IsDirectedOrder P] [IsDirectedOrder S]
    {b : SlotStat T} {q : ℤ} {D : T} {ps : List (Cut T)} {A : Cut T}
    (K : b.Kit) (hA : b.Vanishes (A :: ps) (D + A)) :
    b.signed q ps (D + A) = b.signed q ps D := by
  simp [signed, K.euler_add hA]

lemma mass_surj [Fintype I]
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [Mass P ℝ] [Mass S ℝ] [Apart S] [Nulls S] [RREnergy S]
    [ParentEdges S] [SeamSite S] [IsDirectedOrder P] [IsDirectedOrder S]
    {b : SlotStat T}
    (K : b.Kit) (w : ℝ) : ∃ x : P, mass x = w := ⟨_,K.mass_pin 0 w⟩

lemma exists_pin [Fintype I]
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [Mass P ℝ] [Mass S ℝ] [Apart S] [Nulls S] [RREnergy S]
    [ParentEdges S] [SeamSite S] [IsDirectedOrder P] [IsDirectedOrder S]
    {b : SlotStat T}
    (K : b.Kit) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∃ p : Cut P, K.Pin n p ∧ mass p.val = x :=
  ⟨⟨K.pin n x, map_nonneg _ hx⟩, by simp [Pin]⟩

section

variable [Fintype I]
  [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
  [Mass P ℝ] [Mass S ℝ] [Apart S] [Nulls S] [RREnergy S]
  [ParentEdges S] [SeamSite S] [IsDirectedOrder P] [IsDirectedOrder S]
variable {b : SlotStat (Twist I P S)} {q : ℤ} {D : Twist I P S} {i j : I}
variable {ps : List (Cut (Twist I P S))} {K : b.Kit}

lemma grid_signed {n m} {p p'} (hp : K.Pin n p) (hp' : K.Pin m p')
    (ne : n ≠ m) (hij : i ≠ j) (x : S) :
    b.signed q (unaryCut i p :: unaryCut j p' :: ps) (D + pair i j x) =
    b.signed q (unaryCut i p :: unaryCut j p' :: ps) D := by
  obtain ⟨r,t,rfl⟩ := cuts_sub x
  rw [pair_sub, ← add_sub_assoc]
  exact (K.signed_sub (K.grid hp hp' ne hij t)).trans
    (K.signed_add (K.grid hp hp' ne hij r))

/-- Adding any signed fresh pin does not affect the signed Euler
of a unary cut. -/
lemma fresh_signed (K : b.Kit) (p : Cut P) (i : I) (q : ℤ) (ps) :
    ∀ᶠ n in atTop, ∀ x D,
      b.signed q (unaryCut i p :: ps) (D + unary i (K.pin n x)) =
      b.signed q (unaryCut i p :: ps) D := by
  filter_upwards [K.fresh_pin p] with n hn x D
  let f (y : Cut ℝ) : Cut P := ⟨K.pin n y, map_nonneg _ y.2⟩
  have h (y : Cut ℝ) (E) :
      b.Vanishes (unaryCut i (f y) :: unaryCut i p :: ps) E :=
    K.chinese i (Apart.symm (hn _)) _ _
  obtain ⟨y,z,rfl⟩ := cuts_sub x
  rw [map_sub, unary_sub, ← add_sub_assoc]
  exact (K.signed_sub (h z _)).trans (K.signed_add (h y _))

lemma flexible (K : b.Kit) (q : ℤ) (ps) : Flexible (b.signed q ps) := by
  intro E i a a' w
  obtain ⟨d,ha,ha'⟩ := exists_ge_ge a a'
  have step (x : P) (hx : x ≤ d) : ∀ᶠ n in atTop,
      b.signed q ps (E + unary i (d + K.pin n w)) -
        b.signed q ps (E + unary i (x + K.pin n w)) =
        b.signed q ps (E + unary i d) - b.signed q ps (E + unary i x) := by
    filter_upwards [K.fresh_signed ⟨d-x,sub_nonneg.mpr hx⟩ i q ps] with n hn
    specialize hn w (E + unary i d)
    rw [K.signed_cons, K.signed_cons] at hn
    rw [add_sub_right_comm] at hn
    simpa [add_assoc, add_sub_assoc] using hn
  obtain ⟨n,h,h'⟩ := ((step a ha).and (step a' ha')).exists
  exact ⟨_,K.mass_pin n w,by linarith⟩

end

lemma pliable_unary [Fintype I]
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [Mass P ℝ] [Mass S ℝ] [Apart S] [Nulls S] [RREnergy S]
    [ParentEdges S] [SeamSite S] [IsDirectedOrder P] [IsDirectedOrder S]
    {b : SlotStat T} {v : Finset I} {ps : List (Cut T)}
    (K : b.Kit) (h : ∀ i ∈ v, ∃ p : Cut P, unaryCut i p ∈ ps) :
    b.Pliable ps v := by
  intro i hi M
  obtain ⟨p,hp⟩ := h i hi
  obtain ⟨n,hn⟩ := (K.fresh_pin p).exists
  refine ⟨⟨K.pin n (max M 0),map_nonneg _ (le_max_right ..)⟩,
    by simp, fun D => ?_⟩
  apply (K.vanishes_perm ((List.perm_cons_erase hp).cons _)).mpr
  exact K.chinese i (Apart.symm (hn _)) _ _

lemma pliable_append [Fintype I]
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [Mass P ℝ] [Mass S ℝ] [Apart S] [Nulls S] [RREnergy S]
    [ParentEdges S] [SeamSite S] [IsDirectedOrder P] [IsDirectedOrder S]
    {b : SlotStat T} {v : Finset I} {ps : List (Cut T)}
    (K : b.Kit) (h : b.Pliable ps v) (qs) : b.Pliable (ps ++ qs) v := by
  intro i hi M
  obtain ⟨p,hp,hv⟩ := h i hi M
  refine ⟨p,hp,fun D => ?_⟩
  rw [← List.cons_append]
  exact (K.vanishes_perm List.perm_append_comm).mpr (K.append_vanishes qs hv)

end Kit

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotStat
