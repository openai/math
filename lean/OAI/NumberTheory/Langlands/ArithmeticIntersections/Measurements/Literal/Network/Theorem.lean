module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Network.Cost
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Network.Feedback

/-!
# Literal DAG contraction theorems
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Network


open OC Filter
open Classical

variable {s : Scale} {A B : Bundle s} {E I : Type} [Finite E] [Finite I]
variable {F : Type} [CommRing F] {p : Budget s F}
variable (d : DAG A B E I)
variable [LinearOrder E]

omit [Finite E] in
lemma physical {N : Type} (M : Meter s F N) (h : d.Forward) {b}
    (he : ∀ {D} {r : Reader s F N D}, r.Law p → M r → ∀ i,
      r.wire (d.wire i) (d.outTime i) (d.inTime i) (-d.outScores i) (-d.inScores i) ≤ b i) :
    Wired d M p b := by
  intro i
  refine ⟨.forward rfl (fun _ _ => h.time i) (fun _ _ => .of_bool rfl ?_),?_⟩
  · intros; split <;> simp
  · intro D r l m
    convert he l m i using 1
    unfold Reader.wire Reader.cost
    congr 1
    funext _ k y x
    by_cases h : y = x
    · erw [ite_eq_left h.symm, ite_eq_left h]
    · erw [ite_eq_right (Ne.symm h),ite_eq_right h]

omit [Finite E] in
lemma physical₀ (h : d.Forward) : Wired d mute p 0 :=
  physical d mute h fun _ m => m.elim

lemma quiet_cover (h : d.Forward) (f : d.Nodes F) (hf : d.Valid p f) :
    ∀ U, Covered p mute d 0 0 (fun _ => False) .one (fun _ => f) U :=
  cover h (physical₀ d h) (by simp) fun e => Fly.quiet (quiet (hf e) _)

lemma runs (h : d.Forward) (f : d.Nodes F) (hf : d.Valid p f) :
    Runs p A B (d.contract f) :=
  (total (quiet_cover d h f hf _)).runs ()

lemma price {N D} {r : Reader s F N D} (law : r.Law p) (h : d.Forward)
    (grade : A.grade = B.grade) (T : Tag N)
    (f : T.Val → d.Nodes F) (hf : ∀ t, d.Valid p (f t)) (e₀ : E)
    (indep : ∀ e ≠ e₀, ∀ t u, f t e = f u e)
    (c : E → ℝ) (b : I → ℝ)
    (special : r.price (d.inputs e₀) (d.outputs e₀) T (fun t => f t e₀) ≤ c e₀)
    (others : ∀ e ≠ e₀, ∀ t, r.cost (d.inputs e) (d.outputs e) (f t e) ≤ c e)
    (edges : ∀ i, r.wire (d.wire i) (d.outTime i) (d.inTime i)
      (-d.outScores i) (-d.inScores i) ≤ b i) :
    r.price A B T (fun t => d.contract (f t)) ≤ ↑((∑ᶠ e, c e) + (∑ᶠ i, b i)) := by
  rcases isEmpty_or_nonempty T.Val with he | ⟨⟨t⟩⟩
  · have eq : (fun t => d.contract (f t)) = (fun _ _ _ _ => 0) := by funext t; exact isEmptyElim t
    rw [eq,Reader.price,law.zero T grade,Probe.price_bot]
    exact bot_le
  let pack : (D : ProbeData.{1}) → Reader s F N D → (Σ D, Reader s F N D) := fun D r => ⟨D,r⟩
  let M : Meter s F N := fun D' r' => pack D' r' = pack D r
  have hw : Wired d M p b := by
    refine physical d M h ?_
    intro D' r' _ m
    cases m
    exact edges
  have cov : ∀ U, Covered p M d c b (· = e₀) T f U := by
    refine cover h hw (fun _ _ a b => a.trans b.symm) fun e => ?_
    by_cases he : e = e₀
    · subst e
      refine Fly.on rfl ⟨⟨(hf t _).grade,fun _ u => hf u _⟩,?_⟩
      intro D' r' _ m
      cases m
      exact special
    · rw [show (fun u => f u e) = (fun _ => f t e) by funext u; exact indep e he u t]
      refine Fly.off he ⟨⟨(hf t e).grade,fun _ _ => hf t e⟩,?_⟩
      intro D' r' _ m
      cases m
      exact others e he t
  exact ((total (cov _)).active ⟨_,rfl⟩).price law rfl

namespace Cut

variable {d : DAG A B E I} {L R : Set E} (g : Cut d Set.univ L R)

def inputs := (allIn d).trans g.splitIn
def outputs := ((allOut d).trans g.splitOut).trans (.comm ..)

omit [LinearOrder E] [Finite E] in
lemma consume (i) : d.consume (g.inputs.slot (.inl i)) ∈ L := by
  rcases i with i|i
  · exact i.2
  · have q := g.inp.left i.2
    exact (q.2 trivial).elim

omit [LinearOrder E] [Finite E] in
lemma produce (i) : d.produce (g.outputs.slot (.inl i)) ∈ R := by
  rcases i with i|i
  · exact i.2
  · have q := g.out.right i.2
    exact (q.2 trivial).elim

end Cut

lemma returnsVia {A' B' Z} (h : d.Forward)
    (f : d.Nodes F) (hf : d.Valid p f)
    (i : Route (A' ⊗ᵦ Z.opp) A) (j : Route (B' ⊗ᵦ Z) B)
    (cut : ∀ x y, d.produce (j.slot.symm (.inr x)) < d.consume (i.slot.symm (.inr y))) :
    ReturnsVia p A' B' Z (fun k b a => d.contract f k (j.row k b) (i.row k a)) := by
  let L := {e : E | ∀ y, e < d.consume (i.slot.symm (.inr y))}
  let g : Cut d Set.univ L Lᶜ :=
    { union := (Set.union_compl_self L).symm
      disj := fun _ h g => g h
      no := fun i hi hi' => hi fun y => (h.edge i).trans (hi' y) }
  have cov := quiet_cover d h f hf
  have hl := (g.lower_fly (physical₀ d h) (cov L)).runs ()
  have hl' : Runs p _ (G d Set.univ L ⊗ᵦ sub d.ins (link d L Lᶜ)) (g.bottomSeg f) :=
    hl.rescore _ _
  have hr := (g.upper_fly (cov Lᶜ)).runs ()
  have lc x y : i.slot (g.inputs.slot (.inl x)) ≠ .inr y := by
    intro he
    have := g.consume x y
    rw [← he, Equiv.symm_apply_apply] at this
    exact (lt_irrefl _ this)
  have rc x y : j.slot (g.outputs.slot (.inl x)) ≠ .inr y := by
    intro he
    apply g.produce x
    intro z
    have := cut y z
    rw [← he, Equiv.symm_apply_apply] at this
    exact this
  refine (ReturnsVia.cut hl' hr (i.trans g.inputs.route) (j.trans g.outputs.route) lc rc).pull
    (.refl _) (.refl _) ?_
  intro k b z a w
  exact (seg_all ..).symm.trans (g.split ..)

theorem theoremNetwork : DAGTheorem where
  runs d h := runs d h
  price law _ _ _ _ _ _ _ d := price d law
  returns d h f hf i j cut := (returnsVia d h f hf i j cut).returns
  runs_feedback d h f hf i j cut := (returnsVia d h f hf i j cut).feed

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Network
