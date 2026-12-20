module
public import OAI.NumberTheory.HeckeWeil.EN.Split

/-!
# Tail flips and split projection

Here the split product is closure of states with eventual fixing under certain
partial flips. A nonempty closed geoconvex tail-invariant set reduces
the split projection, because projection onto the set preserves
eventual fixing.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent.Extract

open Filter OAI.NumberTheory.Transcendence.Schanuel.CAT

variable {s : Scale} {G : Geo s} {A B C D : Reg s}

lemma dist_projects {X : Type*} [MetricSpace X] {K : Set X} {x z p : X}
    (hp : Projects K z p) (hx : x ∈ K) : dist x p ≤ dist x z := by
  rw [dist_comm, dist_comm _ z]
  exact le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans (hp.sq_le hx)) dist_nonneg

/-- Flip data on state spaces. The action `part` on `AB` represents acting on the
`A` factor (while `full` acts on the whole register). -/
structure Tail (G : Geo s) where
  /-- Full-register action. -/
  full (n : ℕ) {A : Reg s} : G A → G A
  /-- Partial action on first factor. -/
  part (n : ℕ) {A B : Reg s} : G (A ×ₑ B) → G (A ×ₑ B)
  iso (n : ℕ) (A B : Reg s) : Isometry (part n (A := A) (B := B))
  ten (n : ℕ) {A B : Reg s} (x : G A) (y : G B) : part n (x ⊗ₑ y) = full n x ⊗ₑ y
  mixed (n : ℕ) {A B C D : Reg s} (x : G (A ×ₑ B)) (y : G (C ×ₑ D)) :
    part n ((Gate.inter _ _ _ _).act (x ⊗ₑ y)) =
      (Gate.inter _ _ _ _).act (part n x ⊗ₑ part n y)
  dense (A : Reg s) : Dense {x : G A | ∀ᶠ n in atTop, full n x = x}
  factor {A B : Reg s} {x : G (A ×ₑ B)} (h : ∀ᶠ n in atTop, part n x = x) :
    x ∈ splitSet G A B

namespace Tail

variable (t : Tail G)

/-- Eventually fixed under the full actions. -/
def Fixed (x : G A) := ∀ᶠ n in atTop, t.full n x = x

lemma fixed_ten {a : G A} (ha : t.Fixed a) (b : G B) :
    ∀ᶠ n in atTop, t.part n (a ⊗ₑ b) = a ⊗ₑ b :=
  ha.mono fun _ e => by rw [ten, e]

@[elab_as_elim]
lemma induct {P : G A → Prop} (a : G A) (hc : IsClosed {x | P x})
    (h : ∀ x, t.Fixed x → P x) : P a :=
  closure_minimal (fun {x} => h x) hc (t.dense A a)

lemma projected_mem {K : Set (G (A ×ₑ B))} (hc : IsClosed K) (hv : Geoconvex K)
    (hi : ∀ᶠ n in atTop, Set.MapsTo (t.part n) K K) {x} (hx : x ∈ K) :
    projected x ∈ K := by
  have p := hv.projects hc.isComplete ⟨_, hx⟩
  have c := (hv.lipschitz_project hc.isComplete ⟨_, hx⟩).continuous
  have m (b : G B) (a : G A) : project K (a ⊗ₑ b) ∈ splitSet G A B := by
    refine t.induct a
      (closedEmbedding_tensor.isClosed_range.preimage
        (c.comp (show Continuous (· ⊗ₑ b) by fun_prop))) ?_
    intro a ha
    apply t.factor
    filter_upwards [hi, t.fixed_ten ha b] with n hi e
    exact (p _).unique (hi (p _).mem) (by
      conv_lhs => lhs; rw [← e]
      exact ((t.iso n A B).dist_eq _ _).le)
  -- Thus projecting `projected x` onto `K` can't change it.
  have eq := (projects_split x).unique (m _ _) (dist_projects (p (projected x)) hx)
  exact eq ▸ (p (projected x)).mem

/-- Project `a ⊗ b` (`AC|BD` split) to `AB|CD` split. Result is actually
split in *all four* factors — we suppose `a` tail fixed so `A`- and `C`-part
actions together fix the input and transfer to projected points. -/
lemma dual {a : G (A ×ₑ C)} (ha : t.Fixed a) (b : G (B ×ₑ D)) :
    let z := (Gate.inter _ _ _ _).symm.act (a ⊗ₑ b)
    (split z).1 ∈ splitSet G A B ∧ (split z).2 ∈ splitSet G C D := by
  let g := Gate.inter A B C D
  let z := g.symm.act (a ⊗ₑ b)
  have h : ∀ᶠ n in atTop, t.part n (split z).1 = (split z).1 ∧
      t.part n (split z).2 = (split z).2 := by
    filter_upwards [t.fixed_ten ha b] with n e
    rw [← tensor_inj]
    apply (projects_split z).unique (tensor_mem ..)
    rw [← g.dist_act, ← t.mixed, show g.act z = a ⊗ₑ b from g.act_symm_act _,
      ← e, (t.iso n _ _).dist_eq, ← g.symm.dist_act, g.symm_act_act]
    exact le_rfl
  exact ⟨t.factor (h.mono fun _ => And.left), t.factor (h.mono fun _ => And.right)⟩

include t in
lemma group : GroupLaw G := by
  apply GroupLaw.mk'
  intro A B C D x y
  apply split_eq
  intro a b
  refine t.induct a (isClosed_le continuous_const (by fun_prop)) ?_
  intro a ha
  rw [← Gate.act_inter, Gate.dist_act, Gate.dist_act_eq]
  -- Compare via that fully split output.
  apply le_trans _ (dist_projects (projects_split _) (tensor_mem x y))
  apply le_of_sq_le_sq _ dist_nonneg
  rw [projected, dist_sq_tensor, dist_sq_tensor]
  exact add_le_add
    (pow_le_pow_left₀ dist_nonneg ((projects_split x).dist_le (t.dual ha b).1) _)
    (pow_le_pow_left₀ dist_nonneg ((projects_split y).dist_le (t.dual ha b).2) _)

end Tail

end OAI.NumberTheory.HeckeWeil.Ent.Extract
