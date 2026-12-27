module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Runs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.MomentStatic

/-!
# Running with polynomial moment estimates

`Ticks`: PM support and propagation delays both in the given interval.
This synchronization is important when bounding values at large `z`.
Attaching a time stamp post-composes an ordinary runner by a
time-localized PM arrow with neutral propagation; for us this
will typically be an exponential of a clock.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Depth

open CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound BSD.P3.Vol

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C] [Linear ℝ C]
  {I J : Type*}
  {X Y : I → DSeq (Formal C)} {A B : I → DSeq C}
  {u v a b : I → ℝ}

/-- Runs, with PM bounds tagged by the same interval as the propagation delay. -/
abbrev Ticks (u v a b : I → ℝ) (F : ∀ i, Mat (X i) (Y i)) : Prop :=
  DRuns (pmSys C) u v a b F

namespace DRuns

variable {F : ∀ i, Mat (X i) (Y i)} {G : ∀ i, Mat (A i) (B i)}

lemma pmreindex (h : Ticks u v a b F) (e : J → I) :
    Ticks (fun j => u (e j)) (fun j => v (e j))
      (fun j => a (e j)) (fun j => b (e j)) (fun j => F (e j)) :=
  h.rebase (pmSys C) e

lemma pmhead (h : Ticks u v a b F) : Runs u v a b (fun i => (F i).head) := by
  obtain ⟨_,hl,hf⟩ := h
  exact ⟨_,hl,hf.pmhead⟩

variable [CostLinear ℝ C]

lemma entire (h : Ticks u v a b F) : DRuns (entireSys C) u v a b F := by
  have ha := h.poly_a; have hb := h.poly_b
  obtain ⟨_,hl,hf⟩ := h
  exact ⟨_,hl,hf.entire ha hb⟩

lemma pmformal' (h : Runs u v a b G) (ha : ∀ i, a i ≤ 0) (hb : ∀ i, 0 ≤ b i) :
    Ticks u v a b (fun i => (G i).formal) := by
  obtain ⟨_,hl,hf⟩ := h
  exact ⟨_,hl,hf.pmformal.relax fun i => ⟨ha i,hb i⟩⟩

lemma pmformal (h : Runs u v (fun _ => 0) (fun _ => 0) G) :
    Ticks u v (fun _ => 0) (fun _ => 0) (fun i => (G i).formal) :=
  h.pmformal' (fun _ => le_rfl) (fun _ => le_rfl)

/-- Attach a time stamp on target. -/
lemma stamp (h : Runs u v a b G) {H : ∀ i, Mat (B i).formal (Y i)} {m : I → Label}
    (hm : Cruise v (fun _ => 0) (fun _ => 0) m)
    (hh : PMWt u m (fun i => (a i, b i)) (fun _ => 0) H)
    (ha : ExpLin v fun i => Real.exp (-a i)) :
    Ticks u v a b (fun i => (G i).formal.comp (H i)) := by
  obtain ⟨_,hl,hf⟩ := h
  refine ⟨_,(hl.mul hm ha).congr (fun _ => add_zero _) (fun _ => add_zero _),?_⟩
  simpa only [zero_add] using hf.pmformal.comp hh

/-- Attach a time stamp on source. -/
lemma prestamp (h : Runs u v a b G) {H : ∀ i, Mat (X i) (A i).formal} {m : I → Label}
    (hm : Cruise v (fun _ => 0) (fun _ => 0) m)
    (hh : PMWt u m (fun i => (a i, b i)) (fun _ => 0) H) :
    Ticks u v a b (fun i => (H i).comp (G i).formal) := by
  obtain ⟨_,hl,hf⟩ := h
  refine ⟨_,(hm.mul hl (.const ..)).congr (fun _ => zero_add _) (fun _ => zero_add _),?_⟩
  simpa only [add_zero] using hh.comp hf.pmformal

end DRuns

end BSD.Depth

namespace BSD.Depth
open CategoryTheory

universe w

variable {C D : Type*} [Category* C] [Category* D]
  [∀ X Y : C, TopologicalSpace (X ⟶ Y)] [∀ X Y : D, TopologicalSpace (X ⟶ Y)]
  {R : Type} [AddCommMonoid R] [SemilatticeSup R] [RunTag R]
  {S : WSys.{w} C R} {T : WSys.{w} D R} {P : C ⥤ D}
  {I : Type w} {X Y : I → DSeq C} {F : ∀ i, Mat (X i) (Y i)}
  {u v a b : I → ℝ}

lemma DRuns.map (h : DRuns S u v a b F) (hp : S.Preserves T P _root_.id) :
    DRuns T u v a b (fun i => (F i).map P) := by
  obtain ⟨_,hl,hf⟩ := h
  exact ⟨_,hl,hf.map hp⟩

end BSD.Depth

namespace BSD.Depth
/-! ## Examples -/

open CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P3.Vol

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
    [Linear ℝ C] [CostLinear ℝ C]
    {I : Type*} {A B : I → PMCat C} {f : ∀ i, A i ⟶ B i}
    {u v a b : I → ℝ}

-- Unpacking
example (h : Ticks u v a b (fun i => (f i).mat)) :
    ∃ l, Cruise v a b l ∧ PMWt u l (fun i => (a i, b i)) 0 (fun i => (f i).mat) :=
  h

example (h : Ticks u v a b (fun i => (f i).mat)) (i : I) :
    Delayed (a i) (f i) := by
  obtain ⟨l,hl,hf⟩ := h
  exact ⟨l i,_,(hl.a i).ge,hf.pmbound i⟩

-- Identity (matrix/family inference may require explicit arrow types or binder)
example (h : Format u fun i => (A i).toShape) :
    Ticks u v 0 0 (fun i => (𝟙 (A i) : A i ⟶ A i).mat) :=
  .id h

-- Composition, prepend, addition etc.
example (h : Ticks u v a b (fun i => (f i).mat))
    {g : ∀ i, A i ⟶ A i} (k : Ticks u v 0 0 (fun i => (g i).mat)) :
    Ticks u v a b (fun i => (g i ≫ f i).mat) :=
  k.pre h

-- Estimate sum
example {J : Type} [Fintype J] [Nonempty J]
    {g : ∀ i, J → (A i ⟶ B i)}
    (h : Ticks (fun p : I × J => u p.1) (fun p => v p.1)
      (fun p => a p.1) (fun p => b p.1) (fun p => (g p.1 p.2).mat)) :
    Ticks u v a b (fun i => (∑ j, g i j).mat) := by
  simp only [MatSystem.mat_sum]
  apply DRuns.sum_nonempty (J := fun _ => J) (fun _ => inferInstance) (.const ..)
  exact h.reindex (fun p : Σ _ : I, J => (p.1,p.2))

-- Widening stamp
example {A B : I → PropCat C} {f : ∀ i, A i ⟶ B i}
    (h : Runs u v 0 0 (fun i => (f i).mat)) :
    Ticks u v (fun _ => -1) (fun _ => 1)
      (fun i => ((PMCat.static C).map (f i)).mat) :=
  h.pmformal.widen (.const ..) (.const ..) (by simp) (by simp)

end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
