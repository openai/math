module

public import OAI.NumberTheory.Langlands.AG.Wing.Crowd
public import OAI.NumberTheory.Langlands.AG.SpaceOpen

/-! # Top cycles through a shared open -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Wing

open _root_.CategoryTheory Space QC

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k] [FlatCyclesAPI k]
  {X Y U V : Space k} [Good X] [Good Y] [Good U] {d : ℕ}

lemma restrict_eq {i : U ⟶ X} (hi : OpenImm i)
    {a b : Cy X}
    (ha : a ∈ Cy.supported (Set.range (ptMap i))) (hb : b ∈ Cy.supported (Set.range (ptMap i)))
    (e : Cy.pull i a = Cy.pull i b) : a = b := by
  rw [← sub_eq_zero, ← map_sub, Cy.ker_pull hi.bsmooth.flat] at e
  have h := Submodule.sub_mem _ ha hb
  apply sub_eq_zero.mp
  exact Finsupp.ext fun x => not_ne_iff.mp fun ne =>
    e (Finsupp.mem_support_iff.mpr ne) (h (Finsupp.mem_support_iff.mpr ne))

omit [ChowBM k] [Biv (Space k)] [Orientation k] [FlatCyclesAPI k] [Good X] in
lemma undercut {i j : ℤ} {a : Cy X} (ha : a ∈ Cy.graded X i)
    (hs : Cy.carrier a ⊆ dimLE X j) (h : j < i) : a = 0 :=
  Finsupp.ext fun x => not_ne_iff.mp fun ne => by
    have hx := Finsupp.mem_support_iff.mpr ne
    exact not_le.mpr h ((ha hx).symm.le.trans (hs (Cy.supported_carrier _ hx)))

/-- An open missing no points of the given dimension. -/
structure Door (i : U ⟶ X) (d : ℕ) : Prop where
  imm : OpenImm i
  top : {x | iDim x = d} ⊆ Set.range (ptMap i)

namespace Door

variable {i : U ⟶ X} {j : U ⟶ Y}

omit [ChowBM k] [Biv (Space k)] [Orientation k] [FlatCyclesAPI k] [Good X] [Good U] in
lemma of_low {m : ℤ} (hi : OpenImm i) (hc : (Set.range (ptMap i))ᶜ ⊆ dimLE X m)
    (hl : m < d) : Door i d :=
  ⟨hi, fun x hx => by
    change iDim x = d at hx
    exact by_contradiction fun h => not_le.mpr hl (hx.symm.le.trans (hc h))⟩

omit [ChowBM k] [Biv (Space k)] [Orientation k] [FlatCyclesAPI k] [Good X] [Good U] in
lemma pre_iso (h : Door i d) (e : V ⟶ U) [IsIso e] : Door (e ≫ i) d :=
  ⟨(OpenImm.of_isIso e).comp h.imm, by
    have : Set.range (ptMap e) = Set.univ := (ptHomeo (asIso e)).surjective.range_eq
    rw [ptMap_comp', Set.range_comp, this, Set.image_univ]; exact h.top⟩

omit [ChowBM k] [Biv (Space k)] [Orientation k] [FlatCyclesAPI k] [Good X] [Good U] in
lemma supported (h : Door i d) {a : Cy X} (ha : a ∈ Cy.graded X d) :
    a ∈ Cy.supported (Set.range (ptMap i)) :=
  fun _ hx => h.top (ha hx)

lemma inj (h : Door i d) {a b : Cy X}
    (ha : a ∈ Cy.graded X d) (hb : b ∈ Cy.graded X d) (e : Cy.pull i a = Cy.pull i b) :
    a = b :=
  restrict_eq h.imm (h.supported ha) (h.supported hb) e

lemma nonneg (h : Door i d) {a : Cy X} (ha : a ∈ Cy.graded X d)
    (hp : 0 ≤ Cy.pull i a) : 0 ≤ a := by
  intro x
  by_cases he : a x = 0
  · exact he.ge
  obtain ⟨u, rfl⟩ := h.supported ha (Finsupp.mem_support_iff.mpr he)
  have p := hp u
  rw [Cy.pull_apply h.imm.bsmooth.flat] at p
  exact nonneg_of_mul_nonneg_left p (FlatCyclesAPI.pull_pos h.imm.bsmooth.flat rfl (by
    rw [Nat.cast_zero, add_zero, Cy.iDim_flat h.imm.bsmooth.flat]))

end Door

lemma Full.pull {z : Cy X} (h : Full z d)
    {i : U ⟶ X} (hi : OpenImm i) : Full (Cy.pull i z) d :=
  ⟨by simpa using Cy.pull_graded hi.bsmooth.flat h.graded,
    by rw [Cy.carrier_pull hi.bsmooth.flat, h.carrier]; rfl,
    Cy.pull_nonneg hi.bsmooth.flat h.nonneg⟩

/-- Through a proper modification, a full cycle has a unique proper transform;
it fills at least the common open part. -/
structure Transform (f : X ⟶ Y) (i : U ⟶ X) (d : ℕ) (z : Cy Y) (w : Cy X) : Prop where
  graded : w ∈ Cy.graded X d
  push : Cy.push f w = z
  nonneg : 0 ≤ w
  carrier : Set.range (ptMap i) ⊆ Cy.carrier w
  uniq : ∀ w' ∈ Cy.graded X d, Cy.push f w' = z → w' = w

lemma restrict_push {i : U ⟶ X} {j : V ⟶ Y} {p : U ⟶ V} [IsIso p]
    {f : X ⟶ Y} (s : IsPullback i p f j) (hj : OpenImm j) (hf : BProper f) (w : Cy X) :
    Cy.pull (p ≫ j) (Cy.push f w) = Cy.pull i w := by
  have s' : IsPullback i (𝟙 U) f (p ≫ j) := by
    refine .mk' (by simpa using s.w) (by simp) ?_
    intro T a b e
    refine ⟨b, ?_, by simp⟩
    rw [← Category.assoc] at e
    have t : s.lift _ _ e = b := (cancel_mono p).mp (s.lift_snd ..)
    exact t ▸ s.lift_fst a (b ≫ p) e
  rw [Cy.pull_push s'.flip hf ((OpenImm.of_isIso p).comp hj).bsmooth.flat, Cy.push_id]

lemma through {i : U ⟶ X} {j : V ⟶ Y} {p : U ⟶ V} [IsIso p] {f : X ⟶ Y}
    (s : IsPullback i p f j) (hi : Door i d) (hj : Door j d) (hf : BProper f)
    {z : Cy Y} (h : Full z d) : ∃ w : Cy X, Transform f i d z w := by
  have hj' := hj.pre_iso p
  have c := h.pull hj'.imm
  obtain ⟨w, _, hw, e⟩ := Cy.exists_pull hi.imm.bsmooth.flat hi.imm.injective (t := Set.univ)
    Cy.supported_univ c.graded
  rw [← e] at c
  refine ⟨w, hw, ?_, hi.nonneg hw c.nonneg, ?_, ?_⟩
  · apply hj'.inj (Cy.push_graded hf hw) h.graded
    rw [restrict_push s hj.imm hf, e]
  · rintro _ ⟨u, rfl⟩
    exact show u ∈ ptMap i ⁻¹' Cy.carrier w from by
      rw [← Cy.carrier_pull hi.imm.bsmooth.flat, c.carrier]; trivial
  · intro w' hw' e'
    apply hi.inj hw' hw
    rw [← restrict_push s hj.imm hf, e', e]

lemma push_fund {i : U ⟶ X} {j : V ⟶ Y} {p : U ⟶ V} [IsIso p] {f : X ⟶ Y}
    (s : IsPullback i p f j) (hi : OpenImm i) (hj : Door j d) (hf : BProper f)
    (hx : BFlat (toPt X) d) (hy : BFlat (toPt Y) d) [Good (pt k)] :
    Cy.push f (Cy.fund X) = Cy.fund Y := by
  apply (hj.pre_iso p).inj (Cy.push_graded hf (Cy.fund_graded hx)) (Cy.fund_graded hy)
  rw [restrict_push s hj.imm hf, Cy.pull_fund hi.bsmooth.flat hx,
    Cy.pull_fund (hj.pre_iso p).imm.bsmooth.flat hy]

end OAI.NumberTheory.Langlands.AG.Wing
