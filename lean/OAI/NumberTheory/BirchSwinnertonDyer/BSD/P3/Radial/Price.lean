module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Radial.Bed
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Data.Matrix.Mul

/-!
# Price: finite length on bounded solutions

We use lengths of equations (on bounded zones). A price on a given V has an
alphabet of allowed expressions, containing cuts and rewrites and closed under
ring operations. In particular we may use this API later with V taken to be
tuples, and the alphabet containing all integer matrices.
-/

@[expose] public section
noncomputable section
universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Radial
open scoped Classical
open Function

variable {ι : Type} {V : Type*} [AddCommGroup V]

namespace Bed

variable (R : Bed ι V)

/-- Finite system of equations on V (conjunctions of kernels). -/
inductive Equations (A : Subring (Op V)) : Set V → Prop
| ker {f} (hf : f ∈ A) : Equations A {x | f x = 0}
| inter {S T} (s : Equations A S) (t : Equations A T) : Equations A (S ∩ T)

/-- Solutions of such a system known supported in a bounded zone. -/
structure Local (A : Subring (Op V)) (S : Set V) : Prop where
  equations : Equations A S
  bound : ∃ s : Zone ι, s.Bdd ∧ ∀ x ∈ S, R.On s x

/-- The price of a local solution group.

Use faithful finite additive length in the sense **strictly increasing**
for proper inclusions (e.g., faithful length on PP-quotients).
Because we only use equations for the groups/expressions in the proof
we formulate the requirement just with these:
in a complex, injective first arrow and surjective last arrow,
the sum of outer lengths is at most the middle length,
with equality iff exact.

Indeed, compare im(first) to ker(last), using also projected
solution groups to interpret images in such a derivation.
Giving a price this way doesn't require existential PP syntax. -/
structure Price where
  ink : Subring (Op V)
  cut (s) : R.P s ∈ ink
  wr (e I) : R.W e I ∈ ink
  len : Set V → ℝ
  zero : len {0} = 0
  complex {S T U} (s : R.Local ink S) (t : R.Local ink T) (u : R.Local ink U)
      {f g} (hf : f ∈ ink) (hg : g ∈ ink)
      (ff : ∀ x ∈ S, f x ∈ T) (gg : ∀ y ∈ T, g y ∈ U)
      (c : ∀ x ∈ S, g (f x) = 0)
      (inj : ∀ x ∈ S, f x = 0 → x = 0) (surj : Set.SurjOn g T U) :
    len S + len U ≤ len T ∧
      (len S + len U = len T ↔ ∀ y ∈ T, g y = 0 → ∃ x ∈ S, f x = y)

variable {R} {A : Subring (Op V)} {S T U : Set V} {s : Zone ι}
variable {f : Op V} {x y : V}

namespace Equations

lemma univ : Equations A Set.univ := by
  have h : {x : V | (0 : Op V) x = 0} = Set.univ := by ext; simp
  rw [← h]
  exact .ker A.zero_mem

lemma singleton : Equations A {0} := .ker A.one_mem

lemma zero (s : Equations A S) : (0 : V) ∈ S := by
  induction s with
  | ker => exact map_zero _
  | inter _ _ i j => exact ⟨i, j⟩

lemma add (s : Equations A S) (h : x ∈ S) (k : y ∈ S) : x+y ∈ S := by
  induction s with
  | ker => simp only [_root_.Set.mem_ofPred_eq] at *; rw [map_add, h, k, zero_add]
  | inter _ _ i j => exact ⟨i h.1 k.1, j h.2 k.2⟩

lemma sub (s : Equations A S) (h : x ∈ S) (k : y ∈ S) : x-y ∈ S := by
  induction s with
  | ker => simp only [_root_.Set.mem_ofPred_eq] at *; rw [map_sub, h, k, sub_self]
  | inter _ _ i j => exact ⟨i h.1 k.1, j h.2 k.2⟩

lemma pre (s : Equations A S) (hf : f ∈ A) : Equations A {x | f x ∈ S} := by
  induction s with
  | ker hg => exact .ker (A.mul_mem hg hf)
  | inter _ _ i j => exact i.inter j

end Equations

namespace Local

lemma singleton : R.Local A {0} :=
  ⟨.singleton, _, Zone.bdd_bot, by rintro x (rfl : x = 0); exact .zero⟩

lemma inter (s : R.Local A S) (t : Equations A T) : R.Local A (S ∩ T) :=
  ⟨s.equations.inter t, let ⟨_, h, k⟩ := s.bound; ⟨_, h, fun x hx => k x hx.1⟩⟩

end Local

namespace Price

variable (p : R.Price)

abbrev Eqns (S : Set V) := Equations p.ink S

abbrev Team (S : Set V) := R.Local p.ink S

lemma clip (f I) : R.clip f I ∈ p.ink := p.cut _

lemma zone (s) : p.Eqns {x | R.On s x} := by
  have h : {x | R.On s x} = {x | (R.P s - 1) x = 0} := by
    ext; simp only [_root_.Set.mem_ofPred_eq, op_sub, op_one, sub_eq_zero, On]
  rw [h]; exact .ker (p.ink.sub_mem (p.cut _) p.ink.one_mem)

lemma band (f I) : p.Eqns {x | R.In f I x} := p.zone _

lemma injects (s : p.Team S) (t : p.Team T)
    (hf : f ∈ p.ink) (ff : ∀ x ∈ S, f x ∈ T) (inj : ∀ x ∈ S, f x = 0 → x = 0) :
    p.len S ≤ p.len T ∧ (p.len S = p.len T ↔ Set.SurjOn f S T) := by
  have surj : Set.SurjOn (0 : Op V) T {0} := by
    rintro x (rfl : x = 0)
    exact ⟨_, t.equations.zero, rfl⟩
  have h := p.complex s t Local.singleton hf p.ink.zero_mem ff
    (fun _ _ => rfl) (fun _ _ => rfl) inj surj
  rw [p.zero, add_zero] at h
  refine ⟨h.1, h.2.trans ?_⟩
  exact ⟨fun k y hy => k y hy rfl, fun k y hy _ => k hy⟩

lemma start (t : p.Team T) : 0 ≤ p.len T ∧ (0 = p.len T ↔ ∀ x ∈ T, x = 0) := by
  have h := p.injects Local.singleton t p.ink.zero_mem (fun _ _ => t.equations.zero)
    (fun _ k _ => k)
  rw [p.zero] at h
  refine ⟨h.1, h.2.trans ?_⟩
  constructor
  · intro k y hy
    obtain ⟨_, _, rfl⟩ := k hy
    rfl
  · exact fun k y hy => ⟨0, rfl, (k y hy).symm⟩

lemma nonneg (t : p.Team T) : 0 ≤ p.len T := (p.start t).1

lemma pos (t : p.Team T) (hx : x ∈ T) (hn : x ≠ 0) : 0 < p.len T :=
  (p.nonneg t).lt_of_ne fun k => hn ((p.start t).2.mp k x hx)

end Price
end Bed
end BSD.P3.Radial

/-!
# Tuple radial systems and the finite cost condition
-/

namespace BSD.P3.Radial
open scoped Classical
open Function

variable {ι : Type} {V : Type*} [AddCommGroup V]

section Matrix
variable {κ : Type}

/-- Apply an operation coordinatewise. -/
def diagonal (f : Op V) : Op (κ → V) where
  toFun x i := f (x i)
  map_zero' := funext fun _ => map_zero f
  map_add' _ _ := funext fun _ => map_add f _ _

lemma diagonal_apply (f : Op V) (x : κ → V) (i) :
    diagonal f x i = f (x i) := rfl

variable [Fintype κ]

abbrev Mat (κ : Type) := Matrix κ κ ℤ

/-- Action of an integer matrix on tuples. -/
def act (M : Mat κ) : Op (κ → V) where
  toFun x i := ∑ j, M i j • x j
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp [smul_add, Finset.sum_add_distrib]

lemma act_apply (M : Mat κ) (x : κ → V) (i) :
    act M x i = ∑ j, M i j • x j := rfl

lemma diagonal_act (f : Op V) (M : Mat κ) (x) :
    diagonal f (act M x) = act M (diagonal f x) :=
  funext fun i => by simp [diagonal_apply, act_apply, map_zsmul]

variable (V) in
def actHom [DecidableEq κ] : Mat κ →+* Op (κ → V) where
  toFun := act
  map_zero' := by ext; simp [act_apply]
  map_add' _ _ := by ext; simp [act_apply, op_add, add_smul, Finset.sum_add_distrib]
  map_one' := by ext; simp [act_apply, Matrix.one_apply, ite_smul, op_one]
  map_mul' _ _ := by
    ext; simp [act_apply, op_mul, Matrix.mul_apply, Finset.sum_smul, mul_smul,
      Finset.smul_sum]
    rw [Finset.sum_comm]

end Matrix

namespace Bed

variable (R : Bed ι V) (κ : Type) [Fintype κ]

/-- System on a product. -/
def power : Bed ι (κ → V) where
  P s := diagonal (R.P s)
  W e I := diagonal (R.W e I)
  top x := funext fun _ => R.top _
  compl s x := funext fun _ => R.compl ..
  comp s t x := funext fun _ => R.comp ..
  bounded x := by
    suffices ∀ S : Finset κ, ∃ s : Zone ι, s.Bdd ∧ ∀ i ∈ S, R.On s (x i) by
      obtain ⟨s, b, h⟩ := this Finset.univ
      exact ⟨s, b, funext fun i => h i (Finset.mem_univ _)⟩
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨⊥, Zone.bdd_bot, by simp⟩
    | @insert i S _ ih =>
      obtain ⟨s, b, h⟩ := ih
      obtain ⟨t, c, k⟩ := R.bound (x i)
      refine ⟨s ⊔ t, b.sup c, ?_⟩
      simp only [Finset.mem_insert]
      rintro j (rfl|hj)
      · exact k.mono le_sup_right
      · exact (h j hj).mono le_sup_left
  proj e I x := funext fun _ => R.proj ..
  incl e I x := funext fun _ => R.incl ..
  shrink _ _ _ _ h w _ := funext fun _ => R.shrink _ _ _ _ h w _
  leaf _ _ _ _ h _ := funext fun _ => R.leaf _ _ _ _ h _
  triangle _ _ _ _ _ _ a b c w _ := funext fun _ => R.triangle _ _ _ _ _ _ a b c w _
  level _ _ _ h _ _ := funext fun _ => R.level _ _ _ h _ _

variable {κ}

/-- Length condition: a price on V itself and on each tuple system,
with all matrix operations allowed. -/
def Priced :=
  Nonempty R.Price ∧
  ∀ (α : Type) [Fintype α], ∃ p : (R.power α).Price, ∀ M, act M ∈ p.ink

lemma power_P (s) (x : κ → V) (i) :
    (R.power κ).P s x i = R.P s (x i) := rfl

lemma power_W (e I) (x : κ → V) (i) :
    (R.power κ).W e I x i = R.W e I (x i) := rfl

lemma power_on {s} {x : κ → V} : (R.power κ).On s x ↔ ∀ i, R.On s (x i) :=
  funext_iff

end Bed
end BSD.P3.Radial


namespace BSD.P3.Radial
open scoped Classical
open Function

variable {ι : Type} {V : Type*} [AddCommGroup V]
variable {e : Edge ι} {s : Zone ι} {I J : Band}

namespace Edge

/-- A condition on the pair total and spectators; bounded after
any leaf band is imposed. -/
structure Side (e : Edge ι) (s : Zone ι) : Prop where
  flat : e.Flat s
  bdd (I : Band) : (s ⊓ I.cut (ax e.i)).Bdd

lemma Flat.inf_many {α : Type*} (s : Finset α) (z : α → Zone ι)
    (h : ∀ i ∈ s, e.Flat (z i)) : e.Flat (s.inf z) := by
  induction s using Finset.induction with
  | empty => simpa using (top (e := e))
  | @insert i s _ ih =>
    rw [Finset.inf_insert]
    exact (h i (by simp)).inf (ih fun j hj => h j (by simp [hj]))

end Edge

section box

open Filter
variable [Fintype ι]

/-- Slice for one edge. -/
structure SideBox (e : Edge ι) where
  low : ℝ
  up : ℝ
  left : ι → ℝ
  right : ι → ℝ

namespace SideBox

variable (d : SideBox e)

def side : Zone ι := by
  classical
  exact slab total d.low d.up ⊓ (Finset.univ.filter e.Away).inf
    (fun i => slab (ax i) (d.left i) (d.right i))

lemma mem {x} : x ∈ d.side ↔ (d.low ≤ total x ∧ total x < d.up) ∧
    (∀ i, e.Away i → d.left i ≤ x i ∧ x i < d.right i) := by
  simp [side, Set.mem_Ico]

def strip (I : Band) : Zone ι := d.side ⊓ I.cut (ax e.i)

lemma mem_strip {x} : x ∈ d.strip I ↔ x ∈ d.side ∧ x e.i ∈ I := by simp [strip]

lemma bdd (I : Band) : (d.strip I).Bdd := by
  let F := principal (d.strip I).carrier
  have all : ∀ᶠ x in F, x ∈ d.strip I := mem_principal_self _
  rw [Zone.bdd_iff]
  refine Tight.omitted e.j ⟨_, _, all.mono (fun _ hx => (d.mem.mp hx.1).1)⟩ ?_
  intro i hi
  by_cases h : i = e.i
  · subst i
    exact Tight.band (all.mono fun _ hx => (d.mem_strip.mp hx).2)
  · exact ⟨_, _, all.mono fun _ hx => (d.mem.mp hx.1).2 i ⟨h, hi⟩⟩

lemma isSide : e.Side d.side := by
  refine ⟨?_, d.bdd⟩
  unfold side
  refine (e.total_balanced.slab ..).inf (Edge.Flat.inf_many _ _ ?_)
  intro i hi
  exact (Finset.mem_filter.mp hi).2.bal.slab _ _

end SideBox

lemma Bed.side (R : Bed ι V) (e : Edge ι) (x) : ∃ s, e.Side s ∧ R.On s x := by
  obtain ⟨z, b, h⟩ := R.bound x
  obtain ⟨a, c, k⟩ := b.form total
  choose l r t using b
  let d : SideBox e := ⟨a, c, l, r⟩
  exact ⟨_, d.isSide, h.mono fun _ hx => d.mem.mpr ⟨k _ hx, fun i _ => t i _ hx⟩⟩

end box

namespace Bed
variable {R : Bed ι V}

/-- Invariant equations on a slice (side in the pair-total/spectator
coordinates). -/
structure Slice (p : R.Price) (e : Edge ι) where
  body : Set V
  eqns : p.Eqns body
  bound : ∃ s, e.Side s ∧ ∀ x ∈ body, R.On s x
  leaf {x} (hx : x ∈ body) (I) : R.clip (ax e.i) I x ∈ body
  wr {x} (hx : x ∈ body) (I) : R.W e I x ∈ body

def slice (p : R.Price) (h : e.Side s) : Slice p e where
  body := {x | R.On s x}
  eqns := p.zone _
  bound := ⟨s, h, fun _ hx => hx⟩
  leaf hx _ := On.clip hx _ _
  wr hx _ := On.wr hx h.flat _

namespace Slice
variable {p : R.Price} (A : Slice p e)

def lane (I : Band) := {x ∈ A.body | R.In (ax e.i) I x}

def double (I J : Band) := {x ∈ A.body | R.On (I.cut (ax e.i) ⊔ J.cut (ax e.i)) x}

lemma lane_team (I) : p.Team (A.lane I) := by
  obtain ⟨_, side, b⟩ := A.bound
  exact ⟨A.eqns.inter (p.band ..), _, side.bdd I, fun x h => (b x h.1).inf h.2⟩

lemma double_team (I J) : p.Team (A.double I J) := by
  obtain ⟨s, side, b⟩ := A.bound
  refine ⟨A.eqns.inter (p.zone _), _, (side.bdd I).sup (side.bdd J), ?_⟩
  rw [← inf_sup_left]
  exact fun x h => (b x h.1).inf h.2

lemma wr_lane (I : Band) {x} (h : x ∈ A.body) : R.W e I x ∈ A.lane I :=
  ⟨A.wr h I, R.out ..⟩

lemma len_mono (le : I.width ≤ J.width) : p.len (A.lane I) ≤ p.len (A.lane J) := by
  refine (p.injects (A.lane_team _) (A.lane_team _) (p.wr e J)
    (fun _ h => A.wr_lane _ h.1) ?_).1
  intro x h k
  rw [← h.2.fix, ← R.shrink _ _ _ _ (.inl rfl) le, k, map_zero]

lemma len_eq (k : I.width = J.width) : p.len (A.lane I) = p.len (A.lane J) :=
  le_antisymm (A.len_mono k.le) (A.len_mono k.ge)

lemma len_add (dis : I.hi ≤ J.lo) :
    p.len (A.lane I) + p.len (A.lane J) = p.len (A.double I J) := by
  refine (p.complex (A.lane_team _) (A.double_team ..) (A.lane_team _)
    p.ink.one_mem (p.clip (ax e.i) J)
    (fun _ h => ⟨h.1, h.2.mono le_sup_left⟩)
    (fun _ h => ⟨A.leaf h.1 _, R.clip_in ..⟩)
    ?_ (fun _ _ => id) ?_).2.mpr ?_
  · intro x h
    apply on_compl.mp
    exact h.2.mono (fun _ a b => (Band.mem_cut.mp a).2.not_ge (dis.trans (Band.mem_cut.mp b).1))
  · intro x h
    exact ⟨x, ⟨h.1, h.2.mono le_sup_right⟩, h.2.eq⟩

  · intro x h k
    have h' := h.2.inf (on_compl.mpr k)
    refine ⟨x, ⟨h.1, h'.mono ?_⟩, rfl⟩
    exact fun _ a => (Zone.mem_sup.mp a.1).resolve_right a.2

lemma len_add_lane (K : Band) (h : I.width + J.width = K.width) :
    p.len (A.lane I) + p.len (A.lane J) = p.len (A.lane K) := by
  let M := I.move K.lo
  let N := J.move (K.lo + I.width)
  have join : M.cut (ax e.i) ⊔ N.cut (ax e.i) = K.cut (ax e.i) := by
    ext
    simp [M, N, Band.move, Band.mem, ← h]
    have := I.pos; have := J.pos; grind
  rw [A.len_eq (I := I) (J := M) rfl, A.len_eq (I := J) (J := N) rfl,
    A.len_add le_rfl, double, join]
  rfl

lemma stretch (I : Band) (n : ℕ) (pos : 0 < n) :
    ∃ J : Band, J.width = n * I.width ∧ p.len (A.lane J) = n * p.len (A.lane I) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  clear pos
  induction n with
  | zero => exact ⟨I, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨J, w, len⟩ := ih
    let K : Band := ⟨0, J.width + I.width, add_pos J.pos I.pos⟩
    refine ⟨K, by simp [K, w, add_mul], ?_⟩
    rw [← A.len_add_lane K rfl, len, Nat.cast_succ (n+1), add_mul, one_mul]

lemma ratio (I J : Band) : p.len (A.lane I) * J.width ≤ p.len (A.lane J) * I.width := by
  by_contra! bad
  have gap := sub_pos.mpr bad
  have bj := p.nonneg (A.lane_team J)
  obtain ⟨n, hn⟩ := exists_nat_gt ((p.len (A.lane J)*J.width) /
    (p.len (A.lane I)*J.width-p.len (A.lane J)*I.width))
  have np : 0 < (n : ℝ) :=
    lt_of_le_of_lt (div_nonneg (mul_nonneg bj J.pos.le) gap.le) hn
  rw [div_lt_iff₀ gap] at hn
  let m := ⌈(n * I.width)/J.width⌉₊
  have p0 := div_pos (mul_pos np I.pos) J.pos
  have ceil : n * I.width ≤ m * J.width := (div_le_iff₀ J.pos).mp (Nat.le_ceil _)
  have other : ((m : ℝ)-1) * J.width < n * I.width :=
    (lt_div_iff₀ J.pos).mp (sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one p0.le))
  obtain ⟨_, a, b⟩ := A.stretch I n (by exact_mod_cast np)
  obtain ⟨_, c, d⟩ := A.stretch J m (Nat.ceil_pos.mpr p0)
  have h := A.len_mono (a.trans_le (ceil.trans c.ge))
  rw [b, d] at h
  linarith only [hn, mul_le_mul_of_nonneg_right h J.pos.le, mul_le_mul_of_nonneg_right other.le bj]

/-- Price per unit leaf width. -/
def rate := p.len (A.lane ⟨0, 1, zero_lt_one⟩)

lemma len_lane (I) : p.len (A.lane I) = A.rate * I.width := by
  let J : Band := ⟨0, 1, zero_lt_one⟩
  have h := (A.ratio I J).antisymm (A.ratio J I)
  rw [show J.width = 1 from rfl, mul_one] at h
  exact h

lemma len_double (d : I.hi ≤ J.lo) :
    p.len (A.double I J) = A.rate * (I.width + J.width) := by
  rw [← A.len_add d, A.len_lane, A.len_lane, mul_add]

lemma rate_pos [Fintype ι] {x} (hx : x ∈ A.body) (hn : x ≠ 0) : 0 < A.rate := by
  obtain ⟨I, i⟩ := R.in_band (ax e.i) x
  have h := p.pos (A.lane_team I) ⟨hx, i⟩ hn
  rw [A.len_lane] at h
  exact pos_of_mul_pos_left h I.pos.le

end Slice
end Bed
end BSD.P3.Radial

end OAI.NumberTheory.BirchSwinnertonDyer
