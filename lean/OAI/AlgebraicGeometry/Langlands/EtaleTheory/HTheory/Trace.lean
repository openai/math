module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Lefschetz
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Pieces

/-! # Alternating trace from PD and reduction to connected components -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
open CategoryTheory NumberTheory.Langlands.AG Space

variable {K R : Type} [Field K] [Field R]
variable {X Y : Over (spec K)} {i n : ℕ}

variable (T : HTheory K R)

-- Alternating traces
def altTrace (s : Finset ℕ) (g : X ⟶ X) : R :=
  ∑ i ∈ s, (-1 : R)^i * LinearMap.trace R (T.H X i) (T.pull g i)

variable {T} {d : ℕ} {S : Square X d} {z : T.H S.Y (2*d)}

namespace PD

variable (h : T.PD S z) (g : X ⟶ X)

private lemma sign {j : ℕ} (e : i+j=2*d) : (-1 : R)^(i*j) = (-1)^i := by
  rcases Nat.even_or_odd i with hi | hi
  · rw [(hi.mul_right j).neg_one_pow, hi.neg_one_pow]
  · have hj : Odd j := by rcases hi with ⟨k, _⟩; exact ⟨j/2, by omega⟩
    rw [(hi.mul hj).neg_one_pow, hi.neg_one_pow]

lemma trace_pure {j : ℕ} (e : i+j=2*d) (x : T.H X i) (y : T.H X j) :
    (-1 : R)^i * LinearMap.trace R (T.H X i)
      ((h.act i (T.cross S.l S.r e x y)).comp (T.pull g i)) =
    h.orientation ((T.H X).cup e (T.pull g i x) y) := by
  let φ := h.orientation.comp (((T.H X).cup (by omega) y).comp (T.pull g i))
  have eq : (h.act i (T.cross S.l S.r e x y)).comp (T.pull g i) = φ.smulRight x :=
    LinearMap.ext fun _ => h.act_cross ..
  have := h.finite i
  rw [eq, LinearMap.trace_smulRight, (T.H X).cup_comm, ← Int.cast_smul_eq_zsmul R, map_smul,
    Int.cast_pow, Int.cast_neg, Int.cast_one, sign e]
  rfl

lemma trace_identity {s} (hs : T.Covers X s) (w : T.H S.Y (2*d)) :
    ∑ i ∈ s, (-1 : R)^i * LinearMap.trace R (T.H X i) ((h.act i w).comp (T.pull g i)) =
    h.orientation (T.pull (S.pair g (𝟙 X)) _ w) := by
  induction w using h.kunneth.induction with
  | zero => simp
  | add _ _ a b => simp [LinearMap.add_comp, mul_add, Finset.sum_add_distrib, a, b]
  | @pure i j e x y =>
    by_cases hi : i ∈ s
    · rw [Finset.sum_eq_single_of_mem i hi, h.trace_pure, GAlg.cross_apply, GAlg.Hom.map_cup,
        ← pull_comp_apply, ← pull_comp_apply, S.pair_l, S.pair_r, pull_id_apply]
      intro k _ hk
      have eq : h.act k (T.cross S.l S.r e x y) = 0 :=
        LinearMap.ext fun _ => h.act_cross_of_ne _ hk ..
      rw [eq]
      simp
    rw [(hs i hi).allEq x 0]
    simp

lemma altTrace_eq {s} (hs : T.Covers X s) :
    T.altTrace s g = h.orientation (T.pull (S.pair g (𝟙 X)) _ z) := by
  rw [← h.trace_identity g hs]
  have eq (i) : (h.act i z).comp (T.pull g i) = T.pull g i :=
    LinearMap.ext fun _ => h.act_self _
  simp only [altTrace, eq]

include h in
lemma formula (hf : Finite (FixedPts g))
    (hz : T.pull (S.pair g (𝟙 X)) _ z = Nat.card (FixedPts g) • T.pointClass S z) :
    T.Formula g := by
  refine ⟨hf, fun hs => ?_⟩
  change T.altTrace _ g = _
  rw [h.altTrace_eq g hs, hz, map_nsmul, pointClass, h.orientation_pt, nsmul_one]

include h in
lemma bounded : ∃ s, T.Covers X s :=
  ⟨Finset.range (2*d+1), fun _ hi => h.vanishes (by rw [Finset.mem_range] at hi; omega)⟩

end PD

variable (C : Components X)

structure PieceAction (g : X ⟶ X) where
  idx : C.ι → C.ι
  run {a b : C.ι} (e : idx a = b) : C.Y a ⟶ C.Y b
  comm {a b : C.ι} (e : idx a = b) : C.inc a ≫ g = run e ≫ C.inc b

structure Points : Prop where
  lifts (x : basePt K ⟶ X) : ∃ a, ∃ y, y ≫ C.inc a = x
  index {a b} {x : basePt K ⟶ C.Y a} {y : basePt K ⟶ C.Y b} :
    x ≫ C.inc a = y ≫ C.inc b → a = b
  unique {a} {x y : basePt K ⟶ C.Y a} : x ≫ C.inc a = y ≫ C.inc a → x = y

variable {C} {g : X ⟶ X}

namespace PieceAction
variable (A : PieceAction C g)

abbrev Stationary := {a // A.idx a = a}

def includeFixed : (Σ a : A.Stationary, FixedPts (A.run a.2)) → FixedPts g
  | ⟨a, y⟩ => ⟨y.1 ≫ C.inc _, by rw [Category.assoc, A.comm a.2, ← Category.assoc, y.2]⟩

lemma bijective (h : Points C) : Function.Bijective A.includeFixed := by
  constructor
  · rintro ⟨a, x⟩ ⟨b, y⟩ e
    have he := congrArg Subtype.val e
    obtain rfl : a = b := Subtype.ext (h.index he)
    obtain rfl : x = y := Subtype.ext (h.unique he)
    rfl
  rintro ⟨x, hx⟩
  obtain ⟨a, y, rfl⟩ := h.lifts x
  rw [Category.assoc] at hx
  have hf : A.idx a = a := by
    rw [A.comm rfl, ← Category.assoc] at hx
    exact h.index hx
  rw [A.comm hf, ← Category.assoc] at hx
  exact ⟨⟨⟨a, hf⟩, ⟨y, h.unique hx⟩⟩, rfl⟩

end PieceAction

namespace Basic
variable (h : T.Basic)

include h in
lemma covers_sub {s} (hs : T.Covers X s) (C : Components X) (a : C.ι) :
    T.Covers (C.Y a) s := by
  intro i hi
  constructor
  intro x y
  rw [← h.pull_insert C a x, (hs i hi).allEq (h.insert C a x) (h.insert C a y), h.pull_insert]

include h in
lemma bounded_components (C : Components X) (hc : ∀ a, ∃ s, T.Covers (C.Y a) s) :
    ∃ s, T.Covers X s := by
  choose s hs using hc
  refine ⟨Finset.univ.biUnion s, fun i hi => ⟨fun _ _ => h.components_ext C fun a => ?_⟩⟩
  exact (hs a i (fun e => hi (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, e⟩))).allEq _ _

def block (C : Components X) (g : X ⟶ X) (i : ℕ) (a : C.ι) :=
  (T.pull (C.inc a) i).comp ((T.pull g i).comp (h.insert C a))

lemma trace_block (C : Components X) (g : X ⟶ X) (i : ℕ)
    (hf : ∀ a, Module.Finite R (T.H (C.Y a) i)) :
    LinearMap.trace R _ (T.pull g i) = ∑ a, LinearMap.trace R _ (h.block C g i a) := by
  have := h.components_finite C hf
  have eq : T.pull g i =
      ∑ a, ((T.pull g i).comp (h.insert C a)).comp (T.pull (C.inc a) i) := by
    ext x
    simp [← map_sum, insert_sum]
  rw [eq, map_sum]
  exact Finset.sum_congr rfl fun a _ => LinearMap.trace_comp_comm' _ _

variable (A : PieceAction C g)

lemma block_run (a : A.Stationary) (i : ℕ) :
    h.block C g i a.1 = T.pull (A.run a.2) i := by
  ext x
  change T.pull _ _ (T.pull _ _ _) = _
  rw [← pull_comp_apply, A.comm a.2, pull_comp_apply, pull_insert]

lemma block_zero (a) (ha : A.idx a ≠ a) (i : ℕ) :
    h.block C g i a = 0 := by
  ext x
  change T.pull _ _ (T.pull _ _ _) = 0
  rw [← pull_comp_apply, A.comm rfl, pull_comp_apply, pull_insert_other _ _ ha.symm, map_zero]

variable (hf : ∀ a i, Module.Finite R (T.H (C.Y a) i))

include h hf

lemma trace_run [Fintype A.Stationary] (i : ℕ) :
    LinearMap.trace R _ (T.pull g i) =
      ∑ a : A.Stationary, LinearMap.trace R _ (T.pull (A.run a.2) i) := by
  rw [h.trace_block C g i (fun a => hf a i)]
  symm
  apply Fintype.sum_of_injective _ Subtype.val_injective
  · intro a ha
    rw [h.block_zero A a (fun e => ha ⟨⟨_, e⟩, rfl⟩), map_zero]
  · intro a; rw [h.block_run A]

lemma altTrace_run [Fintype A.Stationary] (s : Finset ℕ) :
    T.altTrace s g = ∑ a : A.Stationary, T.altTrace s (A.run a.2) := by
  simp only [altTrace, h.trace_run A hf, Finset.mul_sum]
  rw [Finset.sum_comm]

lemma formula_components (p : Points C) (hc : ∀ a : A.Stationary, T.Formula (A.run a.2)) :
    T.Formula g := by
  classical
  have hf' (a : A.Stationary) : Finite (FixedPts (A.run a.2)) := (hc a).finite
  refine ⟨Finite.of_surjective _ (A.bijective p).2, fun {s} hs => ?_⟩
  change T.altTrace s g = _
  rw [h.altTrace_run A hf, ← Nat.card_congr (Equiv.ofBijective _ (A.bijective p)),
    Nat.card_sigma, Nat.cast_sum]
  exact Finset.sum_congr rfl (fun a _ => (hc a).eq (h.covers_sub hs C a.1))

end Basic
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
