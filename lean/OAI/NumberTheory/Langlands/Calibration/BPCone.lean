module

public import OAI.NumberTheory.Langlands.Calibration.BP
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.BiproDefs
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Cone tests on bipartite charts, using complexes

An optional dictionary in support of the BP criterion:
verifies that the readings needed indeed result from the cone tests
on such charts, by a block rank calculation in the abelian category.

Take as input exactly the indicated tests on the bipartite chart.
On the source side this only uses the triangulated category with
ordinary action: evaluating the two-term test with differential
an external arrow combination means taking a cone of that arrow combination;
thus evaluation on any completing triangle, testing also with shifts.
On the realizing side, ask for the readings to match cohomology lengths.
We include here the complexes X, Y and arrows F themselves.
The same two-term test applied to such a strict diagram of complexes
takes the ordinary cone complex of the corresponding combination:
representables evaluate to vertices, arrows of representables to the
corresponding arrows, then totalize with ordinary cochain signs.
(Vertex tests alone even need no totalization; we use also without
coefficients, or what amounts to the same thing, with unit coefficient.)

This input is `Tests`, with actual complexes and cones; see `Tests.bp`.
We are not formalizing more general charts, tests, or enhancements.
-/

namespace OAI.NumberTheory.Langlands.Calibration.BPCone

open CategoryTheory.Langlands

open Law
open scoped Ac

noncomputable section

variable {D : Ac.{0}} [Abel D] {n : ℕ}

@[expose] public section

structure Cpx (D : Ac.{0}) where
  X : ℤ → D
  d (i) : Mor (X i) (X (i+1))
  dd (i) : d i ≫ₐ d (i+1) = 0

variable {X Y : Cpx D}

def k (X : Cpx D) (i : ℤ) := (X.d (i+1)).ker.incl
def c (X : Cpx D) (i : ℤ) := (X.d i).range.proj
def p (X : Cpx D) (i : ℤ) := k X i ≫ₐ c X i

/-- Cohomology length: image of cycles modulo boundaries.
`p X i` uses degree i+1. -/
def h [Measured D] (X : Cpx D) (j : ℤ) : ℝ :=
  (len D).rk (p X (j-1))

structure Map (X Y : Cpx D) where
  f (i) : Mor (X.X i) (Y.X i)
  comm (i) : f i ≫ₐ Y.d i = X.d i ≫ₐ f (i+1)

def cone (F : Map X Y) : Cpx D where
  X i := bip (X.X (i+1)) (Y.X i)
  d i := bip.desc (bip.lift (-X.d (i+1)) (F.f (i+1))) (Y.d i ≫ₐ bip.inr)
  dd i := by
    apply bip.ext_out
    · rw [bip.inl_desc_seq, bip.lift_desc]
      apply bip.ext_in <;>
        simp [Mor.add_seq, Mor.seq_assoc, Mor.seq_neg, Mor.neg_seq, F.comm, X.dd]
    · rw [bip.inr_desc_seq, Mor.seq_assoc, bip.inr_desc, ← Mor.seq_assoc, Y.dd]
      simp

variable [Tensor D]

def tw (X : Cpx D) (a : D) : Cpx D where
  X i := tObj (X.X i) a
  d i := tMap (X.d i) (aid a)
  dd i := by rw [← tMap_seq, X.dd, Mor.aid_seq]; exact (tRight a).map_zero _ _

def extMap (F : Fin n → Map X Y) (a : Fmt D (Fin n)) :
    Map (tw X a.src) (tw Y a.tgt) where
  f i := ∑ j, tMap ((F j).f i) (a.arr j)
  comm i := by
    change (∑ _, _) ≫ₐ tMap _ _ = tMap _ _ ≫ₐ (∑ _, _)
    simp only [Mor.sum_seq, Mor.seq_sum, ← tMap_seq, Map.comm, Mor.seq_aid, Mor.aid_seq]

variable [Serre.Available.{0}] {C : TriCat.{0}} {A : Ac.{0}}
variable [Abel A] [Tensor A] [Measured A] [TensorMeasured A]

/-- Cone tests on bipartite charts, including shifted vertex tests and shifts
of the cones themselves (thus extracting cohomology lengths in all degrees). -/
def Tests (S : ActionA C.ac A) (w : C → ℝ) : Prop :=
  ∀ (Z : C.ac) (n : ℕ) (g : Fin n → Mor Z Z),
    ∃ (I : Type) (U : UFrame I)
      (X Y : Cpx (Step U A)) (F : Fin n → Map X Y),
      w (C.unpack Z) = h X 0 ∧
      w (C.unpack Z) = h Y 0 ∧
      (∀ (a : A) (j : ℤ),
        w (C.shift (C.unpack (S.obj Z a)) j) = h (tw X ((U.rankedDiag A).obj a)) j) ∧
      (∀ (a : A) (j : ℤ),
        w (C.shift (C.unpack (S.obj Z a)) j) = h (tw Y ((U.rankedDiag A).obj a)) j) ∧
      ∀ (q : Fmt A (Fin n)) ⦃T u⦄, C.tri (Fmt.pair S ⟨Z,Z,g⟩ q).untri (Z := T) u →
        ∀ j, w (C.shift T j) = h (cone (extMap F (q.map (U.rankedDiag A)))) j

end

variable {X Y : Cpx D} [Measured D]

local notation "R" => Length.rk (len D)

lemma h_eq (X : Cpx D) (i) :
    h X (i+1) = len D (X.X (i+1)) - R (X.d i) - R (X.d (i+1)) := by
  rw [h, add_sub_cancel_right, p]
  have s := (len D).rk_seq_add (k X i) (c X i)
  have b : (c X i).ker ≤ (k X i).range := by
    rw [c, k, Sb.ker_proj, Sb.range_incl, Mor.range_le_ker_iff]
    exact X.dd i
  rw [inf_eq_right.mpr b, show (c X i).ker = (X.d i).range by simp [c]] at s
  change _ + R (X.d i) = _ at s
  have e : ExactA (k X i) (X.d (i+1)) := Mor.exact_ker _
  linarith only [s, (len D).rk_add e]

section
variable {A B C W K Q : D}

lemma lift (a : Mor A C) (f : Mor A B) (k : Mor K A) (hk : ExactA k a) :
    R (bip.lift (-a) f) = R a + R (k ≫ₐ f) := by
  have u := (len D).ker_add_rk (bip.lift (-a) f)
  rw [bip.ker_lift, Mor.ker_neg, ← hk.range] at u
  linarith only [u, (len D).rk_add hk, (len D).rk_seq_add k f]

lemma desc (a : Mor A C) (b : Mor B C) (q : Mor C Q) (hq : ExactA b q) :
    R (bip.desc a b) = R b + R (a ≫ₐ q) := by
  have u := (len D).rk_seq_add a q
  rw [← hq.range] at u
  unfold Length.rk at *
  rw [bip.range_desc]
  linarith only [u, (len D).modular a.range b.range]

-- Rank of block [[−a,0],[f,b]].
lemma block (a : Mor A C) (b : Mor B W) (f : Mor A W)
    (k : Mor K A) (q : Mor W Q)
    (ha : ExactA k a) (hb : ExactA b q) :
    R (bip.desc (bip.lift (-a) f) (b ≫ₐ bip.inr)) =
      R b + (R a + R (k ≫ₐ f ≫ₐ q)) := by
  have r := (len D).rk_seq_monic b (bip.short_inr C W).monic
  have e : ExactA (b ≫ₐ bip.inr) (bip.map (aid C) q) := by
    apply (show (len D).Faithful from Measured.faithful).exact_of_rk_add
    · rw [Mor.seq_assoc, bip.inr_map, ← Mor.seq_assoc, hb.seq_eq_zero, Mor.zero_seq]
    · rw [r, Length.rk_map, Length.rk_aid, Length.bip]
      linarith only [(len D).rk_add hb]
  have u : bip.lift (-a) f ≫ₐ bip.map (aid C) q = bip.lift (-a) (f ≫ₐ q) := by
    apply bip.ext_in <;> simp [Mor.seq_assoc]
  rw [desc _ _ _ e, r, u, lift _ _ k ha]

end

omit [Measured D] in
lemma exists_induced (F : Map X Y) (i : ℤ) :
    ∃ f : Mor (p X i).range.obj (p Y i).range.obj,
      k X i ≫ₐ F.f (i+1) ≫ₐ c Y i =
      (p X i).factor ≫ₐ f ≫ₐ (p Y i).range.incl := by
  obtain ⟨l, hl⟩ := (p Y i).range.incl_monic.exists_lift
    (k X i ≫ₐ F.f (i+1) ≫ₐ c Y i) (by
      rw [Sb.range_incl, p, Mor.range_seq (k Y i),
        ← Mor.seq_assoc, Mor.range_seq]
      apply Mor.push_mono
      rw [k, k, Sb.range_incl, Mor.range_le_ker_iff, Mor.seq_assoc,
        F.comm, ← Mor.seq_assoc, (Mor.exact_ker _).seq_eq_zero, Mor.zero_seq])
  obtain ⟨f, hf⟩ := (p X i).factor_epic.exists_desc l (by
    rw [← (p Y i).range.incl_monic.ker_seq, hl, Mor.ker_factor,
      p, Mor.ker_seq, Mor.ker_seq (k X i)]
    apply Mor.pull_mono
    rw [c, Sb.ker_proj, Mor.range_le_ker_iff, ← Mor.seq_assoc, ← F.comm, Mor.seq_assoc]
    rw [c, (Mor.exact_range _).seq_eq_zero, Mor.seq_zero])
  exact ⟨f, by rw [← Mor.seq_assoc _ f, hf, hl]⟩

/-- Induced maps on cohomology in degree i+1. -/
def rep (F : Fin n → Map X Y) (i : ℤ) : Fmt D (Fin n) :=
  ⟨_, _, fun j => (exists_induced (F j) i).choose⟩

variable [Tensor D] [TensorMeasured D]

omit [Abel D] [Measured D] [TensorMeasured D] in
lemma sandwich {A B C W : D} (a : Fmt D (Fin n))
    (l : Mor A B) (m : Fin n → Mor B C) (r : Mor C W) :
    tMap l (aid a.src) ≫ₐ (∑ j, tMap (m j) (a.arr j)) ≫ₐ tMap r (aid a.tgt) =
      ∑ j, tMap (l ≫ₐ m j ≫ₐ r) (a.arr j) := by
  simp only [Mor.sum_seq, Mor.seq_sum, ← tMap_seq, Mor.seq_aid, Mor.aid_seq]

-- Each cone differential is such a block; the third summand descends to
-- the cohomologies, by tensor functoriality and exactness.
lemma rank_edge (F : Fin n → Map X Y) (a : Fmt D (Fin n)) (i) :
    R ((cone (extMap F a)).d i) =
    R ((tw Y a.tgt).d i) +
      (R ((tw X a.src).d (i+1)) + R (Fmt.pair (tensorBi D) (rep F i) a)) := by
  have hl := TensorExact.tRight_exact a.src
  have hr := TensorExact.tRight_exact a.tgt
  let l := tRight a.src
  let r := tRight a.tgt
  have kl : ExactA (l.map (k X i)) ((tw X a.src).d (i+1)) :=
    hl.map_exact (Mor.exact_ker _)
  have cr : ExactA ((tw Y a.tgt).d i) (r.map (c Y i)) :=
    hr.map_exact (Mor.exact_range _)
  have fac :
      l.map (k X i) ≫ₐ (extMap F a).f (i+1) ≫ₐ r.map (c Y i) =
      l.map (p X i).factor ≫ₐ Fmt.pair (tensorBi D) (rep F i) a ≫ₐ
        r.map (p Y i).range.incl := by
    refine (sandwich a (k X i) (fun j => (F j).f (i+1)) (c Y i)).trans ?_
    refine Eq.trans ?_ (sandwich a (p X i).factor (rep F i).arr (p Y i).range.incl).symm
    exact Finset.sum_congr rfl fun j _ =>
      congrArg (tMap · (a.arr j)) (exists_induced (F j) i).choose_spec
  refine (block _ _ ((extMap F a).f (i+1)) _ _ kl cr).trans ?_
  have ep : (l.map (p X i).factor).Epic := hl.map_epic (Mor.factor_epic _)
  have mo : (r.map (p Y i).range.incl).Monic := hr.map_monic (Sb.incl_monic _)
  erw [fac, Length.rk_epic_seq _ ep, Length.rk_seq_monic _ _ mo]
  rfl

lemma on_cone (F : Fin n → Map X Y) (a : Fmt D (Fin n)) (j) :
    let r := fun u => R (Fmt.pair (tensorBi D) (rep F (u-1)) a)
    h (cone (extMap F a)) j =
      h (tw Y a.tgt) j - r j + (h (tw X a.src) (j+1) - r (j+1)) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i+1 := ⟨_, (sub_add_cancel _ _).symm⟩
  dsimp only
  rw [h_eq, h_eq, h_eq, rank_edge, rank_edge]
  rw [show ((cone (extMap F a)).X (i+1)) =
    bip ((tw X a.src).X (i+1+1)) ((tw Y a.tgt).X (i+1)) from rfl,
    Length.bip, add_sub_cancel_right, add_sub_cancel_right]
  ring

end

variable [Serre.Available.{0}] {C : TriCat.{0}} {A : Ac.{0}}
variable [Abel A] [Tensor A] [Measured A] [TensorMeasured A]

public theorem Tests.bp {S : ActionA C.ac A} {w : C → ℝ} (t : Tests S w) : BP S w := by
  intro Z n g
  obtain ⟨I,U,X,Y,F,vx,vy,hx,hy,h⟩ := t Z n g
  refine ⟨I,U,(fun j => rep F (j-1)), vx.symm, vy.symm, ?_⟩
  intro a T u hu j
  rw [h a hu, hy a.tgt, hx a.src]
  exact on_cone F _ j

end OAI.NumberTheory.Langlands.Calibration.BPCone
