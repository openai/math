module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Tame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Topology
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic

/-!
# Supports and dormant projectors for routing

A finite set of labels (target and auxiliary triples); support
algebras for sets of blocks; unmarked (dormant) projectors.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.Route

open CategoryTheory BSD.Bound BSD.P3.Vol

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C] [CostCat C]
variable {W : C}

/-- Indices of the three auxiliary triples. -/
abbrev Tri := Fin 3

/-- Labels for auxiliary positive complexes (Bᵢ, Cᵢ). -/
inductive Fresh
  | b (i : Tri)
  | c (i : Tri)
  deriving DecidableEq, Fintype

/-- Labels for positive complexes (X, Bᵢ, Cᵢ). -/
inductive PosLabel
  | x
  | made (q : Fresh)
  deriving DecidableEq, Fintype

abbrev PosLabel.b (i : Tri) : PosLabel := .made (.b i)
abbrev PosLabel.c (i : Tri) : PosLabel := .made (.c i)

/-- Positive labels and one negative label (L) per triple. -/
inductive Block
  | pos (q : PosLabel)
  | neg (i : Tri)
  deriving DecidableEq, Fintype

abbrev Scope := Finset Block

abbrev home (q : PosLabel) : Scope := {.pos q}

abbrev pair (q r : PosLabel) : Scope := {.pos q, .pos r}

lemma pairL (q r : PosLabel) : home q ⊆ pair q r :=
  Finset.singleton_subset_iff.mpr (Finset.mem_insert_self ..)

lemma pairR (q r : PosLabel) : home r ⊆ pair q r :=
  Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

lemma pair_sub {q r : PosLabel} {s : Scope} (hq : home q ⊆ s) (hr : home r ⊆ s) :
    pair q r ⊆ s :=
  Finset.insert_subset_iff.mpr ⟨Finset.singleton_subset_iff.mp hq, hr⟩

lemma pair_same (q : PosLabel) : pair q q = home q :=
  Finset.Subset.antisymm (pair_sub (by rfl) (by rfl)) (pairL ..)

/-- Auxiliary scope. -/
def aux : Scope := Finset.univ.erase (.pos .x)

def triple (i : Tri) : Scope :=
  {.pos (.b i), .pos (.c i), .neg i}

/-- Algebras of operators supported on each scope. -/
structure Supports (W : C) where
  S : Scope → Subalgebra ℝ (End W)
  mono : Monotone S
  closed (s) : IsClosed (S s : Set (End W))
  comm {s t} : Disjoint s t → ∀ {a}, a ∈ S s → ∀ {b}, b ∈ S t → Commute a b

/-- Dormant projectors, trivial on the target block. -/
structure Chamber (W : C) {I : Type*} (u : I → ℝ) extends Supports W where
  p : Scope → I → End W
  mem (s i) : p s i ∈ S s
  weight (s) : Weight u (fun _ => 0) (p s)
  empty (i) : p ∅ i = 1
  union (s t i) : p (s ∪ t) i = p s i * p t i
  target (i) : p {.pos .x} i = 1

namespace Chamber

variable {I J : Type*} {u : I → ℝ} (D : Chamber W u)

lemma idem (s : Scope) (i : I) : D.p s i * D.p s i = D.p s i := by
  rw [← D.union, Finset.union_idempotent]

lemma commute (s t : Scope) (i : I) : Commute (D.p s i) (D.p t i) := by
  show _ * _ = _ * _
  rw [← D.union, ← D.union, Finset.union_comm]

lemma mul_of_subset {s t : Scope} (h : s ⊆ t) (i : I) :
    D.p s i * D.p t i = D.p t i := by
  rw [← D.union, Finset.union_eq_right.mpr h]

lemma mul_of_subset' {s t : Scope} (h : s ⊆ t) (i : I) :
    D.p t i * D.p s i = D.p t i :=
  (D.commute t s i).trans (D.mul_of_subset h i)

lemma tame (s : Scope) (i : I) : Tame (D.p s i) :=
  ((D.weight s).reindex (fun _ : Unit => i)).mono (Poly.const ..)

lemma pull_weight {v : J → ℝ} (r : J → I) (h : Poly v (fun j => u (r j))) (s : Scope) :
    Weight v (fun _ => 0) (fun j => D.p s (r j)) :=
  ((D.weight s).reindex r).mono h

lemma at_poly (i : I) :
    Poly (fun _ : Unit => 0) (fun _ => u i) := Poly.const ..

@[instance_reducible]
def pull {v : J → ℝ} (r : J → I) (h : Poly v (fun j => u (r j))) :
    Chamber W v where
  toSupports := D.toSupports
  p s j := D.p s (r j)
  mem _ _ := D.mem ..
  weight s := D.pull_weight _ h s
  empty _ := D.empty _
  union _ _ _ := D.union ..
  target _ := D.target _

abbrev atIndex (i : I) : Chamber W (fun _ : Unit => 0) :=
  D.pull (fun _ => i) (at_poly i)

end Chamber

/-- Two disjoint scopes with given union. -/
structure Split (a b c : Scope) : Prop where
  disjoint : Disjoint a b
  union : a ∪ b = c

namespace Split

variable {a b c : Scope}

lemma left (h : Split a b c) : a ⊆ c := h.union ▸ Finset.subset_union_left

lemma right (h : Split a b c) : b ⊆ c := h.union ▸ Finset.subset_union_right

lemma swap (h : Split a b c) : Split b a c :=
  ⟨h.disjoint.symm, (Finset.union_comm ..).trans h.union⟩

lemma of_disjoint (h : Disjoint a b) : Split a b (a ∪ b) := ⟨h, rfl⟩

lemma of_subset (h : a ⊆ c) : Split a (c \ a) c :=
  ⟨Finset.disjoint_sdiff, Finset.union_sdiff_of_subset h⟩

lemma sdiff (h : Split a b c) : c \ a = b := by
  rw [← h.union]
  ext
  simp only [Finset.mem_sdiff, Finset.mem_union]
  exact ⟨fun h => h.1.resolve_left h.2,
    fun hb => ⟨Or.inr hb, fun ha => Finset.disjoint_left.mp h.disjoint ha hb⟩⟩

lemma unit (a : Scope) : Split a ∅ a :=
  ⟨Finset.disjoint_empty_right _, Finset.union_empty _⟩

end Split

abbrev VX := home .x
abbrev VB (i : Tri) := home (.b i)
abbrev VC (i : Tri) := home (.c i)
abbrev VL (i : Tri) : Scope := {.neg i}
def VBL (i : Tri) := VB i ∪ VL i
def VLC (i : Tri) := VL i ∪ VC i

lemma splitBL (i : Tri) : Split (VB i) (VL i) (VBL i) :=
  .of_disjoint (by simp [VB, VL, home])

lemma splitLC (i : Tri) : Split (VL i) (VC i) (VLC i) :=
  .of_disjoint (by simp [VL, VC, home])

lemma splitBL_C (i : Tri) : Split (VBL i) (VC i) (triple i) where
  disjoint := by simp [VBL, VB, VC, VL, home, PosLabel.b, PosLabel.c]
  union := by
    ext
    simp [triple, VBL, VB, VL, VC, home]
    tauto

lemma splitB_LC (i : Tri) : Split (VB i) (VLC i) (triple i) where
  disjoint := by simp [VLC, VB, VC, VL, home, PosLabel.b, PosLabel.c]
  union := by
    rw [VLC, ← Finset.union_assoc]
    exact (splitBL_C i).union

lemma aux_fresh (q : Fresh) : home (.made q) ⊆ aux := by
  simp [home, aux]

lemma aux_triple (i : Tri) : triple i ⊆ aux := by
  simp [triple, aux, PosLabel.b, PosLabel.c, Finset.insert_subset_iff]

lemma split_aux : Split VX aux Finset.univ where
  disjoint := by simp [VX, home, aux]
  union := by simp [VX, home, aux]

end BSD.P6.Route
namespace BSD.P6.Route.Chamber

open CategoryTheory BSD.Bound BSD.P3.Vol

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C] [CostCat C]
variable {W : C}

variable {I : Type*} {u : I → ℝ} (D : Chamber W u)

/-- Coefficients supported on a scope and commuting with all the
corner idempotents. On compressing to the corner, we can therefore
insert idempotents anywhere. -/
def rel (s : Scope) (i : I) : Subalgebra ℝ (End W) :=
  D.S s ⊓ Subalgebra.centralizer ℝ (Set.range fun t => D.p t i)

variable {D} {i : I} {s t : Scope} {x : End W}

lemma mem_rel_iff :
    x ∈ D.rel s i ↔ x ∈ D.S s ∧ ∀ t, Commute (D.p t i) x := by
  simp [rel, Subalgebra.mem_centralizer_iff, Commute, SemiconjBy]

lemma commute_rel (h : x ∈ D.rel s i) (t : Scope) : Commute (D.p t i) x :=
  (mem_rel_iff.mp h).2 t

variable (D)

lemma rel_le (s : Scope) (i : I) : D.rel s i ≤ D.S s := inf_le_left

lemma rel_mono (h : s ⊆ t) (i : I) : D.rel s i ≤ D.rel t i :=
  inf_le_inf_right _ (D.mono h)

lemma rel_idem (s : Scope) (i : I) : D.p s i ∈ D.rel s i :=
  mem_rel_iff.mpr ⟨D.mem s i, fun _ => D.commute ..⟩

lemma rel_closed (s : Scope) (i : I) : IsClosed (D.rel s i : Set (End W)) := by
  have e : (D.rel s i : Set (End W)) =
      (D.S s : Set (End W)) ∩ ⋂ t, {x | D.p t i * x = x * D.p t i} := by
    ext x
    simp [mem_rel_iff, Commute, SemiconjBy]
  rw [e]
  refine (D.closed s).inter (isClosed_iInter fun t => ?_)
  exact isClosed_eq (continuous_const.mul continuous_id)
    (continuous_id.mul continuous_const)

/-- From absorption of the one local mask on both sides. -/
lemma mem_rel_of_mask (hx : x ∈ D.S s) (hl : D.p s i * x = x) (hr : x * D.p s i = x) :
    x ∈ D.rel s i := by
  refine mem_rel_iff.mpr ⟨hx, fun t => ?_⟩
  rw [← Finset.sdiff_union_inter t s, D.union]
  refine Commute.mul_left (D.comm Finset.disjoint_sdiff.symm (D.mem _ _) hx) ?_
  rw [Commute,SemiconjBy]
  have h : t ∩ s ⊆ s := Finset.inter_subset_right
  trans x
  · rw [← hl, ← mul_assoc, D.mul_of_subset h]
  · rw [← hr, mul_assoc, D.mul_of_subset' h]

end BSD.P6.Route.Chamber

end OAI.NumberTheory.BirchSwinnertonDyer
