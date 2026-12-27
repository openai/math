module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Slender
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windows.Data
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fold.Strict
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Ticks
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Eval
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic

/-!
# From polynomial moments to recurrence estimates

Converts `Ticks` estimates to:
* `Pinned` static comparison maps (at zero-delay).
* `Strict` recurrence estimates (short or long horizon, fixed).

For strictness, one also needs the lane-thickness hypotheses.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.P3.Vol BSD.P3.Paired BSD.Depth
open BSD.P4 BSD.P5.Windows
open scoped ENNReal

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
  [Linear ℝ C] [CostLinear ℝ C]
variable {I : Type*}

namespace BSD.Depth

variable {X Y : I → DSeq (Formal C)} {F : ∀ i, Mat (X i) (Y i)}
  {u v a b w : I → ℝ} {l : I → Label}

/-- A polynomial-moment estimate at zero is in fact static. -/
lemma DWt.at_origin (h : PMWt u l (fun _ => (0,0)) w F) (i : I) :
    (F i).head.formal = F i := by
  ext y x n
  have e := h.entries.pmweight.eq_atom ⟨i,x,y⟩ le_rfl
  exact congrArg (fun f => f n) ((Formal.atom_zero_time _).symm.trans e.symm)

lemma DRuns.pinned {A B : I → EntCat C} {f : ∀ i, A i ⟶ B i}
    (h : Ticks u v 0 0 (fun i => (f i).mat)) (i : I) :
    Pinned (f i) := by
  obtain ⟨l,hl,hf⟩ := h
  exact ⟨⟨l i, (), (hl.a i).ge, (hf.pmbound i).entire⟩, by
    ext : 1
    exact hf.at_origin i⟩

variable [Linear ℂ C] [CostLinear ℂ C] {z : I → ℂ}

/-- Moment estimates yield propagation after evaluation. -/
lemma DWt.eval_of_pm_le (h : PMWt u l (fun i => (a i,b i)) w F)
    (ha : Moderate u a) (hb : Moderate u b) (hz : Moderate u (fun i => ‖z i‖))
    (hv : ∀ i t, t ∈ Set.Icc (a i) (b i) → -t*(z i).re + w i ≤ v i) :
    PWt u l v (fun i => (F i).eval (z i)) := by
  refine ⟨h.source,h.target,h.regular,of_weight ?_⟩
  refine h.entries.pmweight.eval_le ((ha.comp Entry.i).mono (Entry.poly u))
    ((hb.comp Entry.i).mono (Entry.poly u)) ((hz.comp Entry.i).mono (Entry.poly u))
    (fun e t ht => ?_)
  rw [← add_assoc]
  exact add_le_add_left (hv e.i t ht) _

lemma DWt.eval_of_pm (h : PMWt u l (fun i => (a i,b i)) w F)
    (ha : Moderate u a) (hb : Moderate u b) (hz : Moderate u (fun i => ‖z i‖)) :
    PWt u l (fun i => typeShift (a i) (b i) (z i) + w i) (fun i => (F i).eval (z i)) :=
  h.eval_of_pm_le ha hb hz (fun _ _ ht => add_le_add_left (le_typeShift ht _) _)

lemma DRuns.daylight (h : Ticks u v a b F) :
    ∃ l, Cruise v a b l ∧
      PWt (fun p : I × ℂ => |u p.1| + ell ‖p.2‖) (fun p => l p.1)
        (fun p => typeShift (a p.1) (b p.1) p.2) (fun p => (F p.1).eval p.2) := by
  have hp : Poly (fun p : I × ℂ => |u p.1| + ell ‖p.2‖) (fun p => u p.1) := by growth_bound
  have ha := hp.trans (h.poly_a.comp Prod.fst)
  have hb := hp.trans (h.poly_b.comp Prod.fst)
  obtain ⟨l,hl,hf⟩ := h
  refine ⟨l,hl,?_⟩
  simpa using ((hf.reindex Prod.fst).mono hp).eval_of_pm
    ha.moderate hb.moderate (z := Prod.snd) (by growth_bound)

omit [Linear ℂ C] [CostLinear ℂ C] in
lemma DRuns.fold_runs (h : Ticks u (fun i => ell (u i)) a b F)
    {d : ℝ} (ha : ∀ i, d ≤ a i) : Fold.Runs u d F :=
  let ⟨_,hl,hf⟩ := h.entire
  ⟨_,⟨fun i => (hl.a i).symm ▸ ha i, hl.budget.poly_ell⟩, hf⟩

lemma DRuns.east (h : Ticks u (fun i => ell (u i)) a b F)
    {d : ℝ} (hd : 0 < d) (ha : ∀ i, d ≤ a i) :
    Fold.East u F := by
  obtain ⟨l,hl,hf⟩ := h.daylight
  have hp : Poly (fun p : I × ℂ => |u p.1| + ell ‖p.2‖) (fun p => u p.1) := by growth_bound
  exact ⟨d,d,hd,hd,(fun p => l p.1),
    ⟨fun p => (hl.a p.1).symm ▸ ha _, hp.trans (hl.budget.poly_ell.comp Prod.fst)⟩,
    hf.of_le_add ((hp.trans (h.poly_b.comp Prod.fst)).pow 2)
      (fun _ => typeShift_le (h.ab _) (fun _ ht => Course.le_of_time
        ((ha _).trans ht.1) ht.2 _))⟩

end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
