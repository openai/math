module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.Hems
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.OpenPortLit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Clock.Exp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.SupportRank

/-!
# Corner support

To test support of an arrow between projectives, read each
component between copies of W in the presenting sums.
`PMInk` applies this test to each power-series coefficient.
-/

@[expose] public noncomputable section

/-!
## Supported static matrices
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Invariant

open _root_.CategoryTheory CategoryTheory Depth P2 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide Shore OpenPort P3.Vol

/-- Real support ring on the full footprint. -/
abbrev pool (C : Context) :=
  C.R.realSupport (physical (C.model.spread C.model.axes))

abbrev page (C : Context) :=
  Ban.evalRaw C.R.W.actArchA

/-- Corner entries in the support ring. -/
def Dot (C : Context) (X Y : Raw C.R.A)
    (f : (page C).obj X ⟶ (page C).obj Y) : Prop :=
  ∀ i j, End.of (Ban.evalIncl _ X i ≫ f ≫ Ban.evalProj _ Y j) ∈ pool C

/-- Supported static matrices. -/
def Ink (C : Context) (X Y : L C.R)
    (f : (lit C.R.W).obj X ⟶ (lit C.R.W).obj Y) : Prop :=
  ∀ i j, Dot C (X.seq.obj j) (Y.seq.obj i) (f.mat i j)

variable {C : Context}
namespace Dot
variable {X Y Z : Raw C.R.A}

theorem closed : IsClosed {f | Dot C X Y f} := by
  simp only [Dot,Set.ofPred_forall]
  exact isClosed_iInter (fun _ => isClosed_iInter (fun _ =>
    (C.R.realSupport_closed _).preimage (continuous_cost_comp continuous_const
      (continuous_cost_comp continuous_id continuous_const))))

theorem lit {f : X ⟶ Y} (h : f.over (block C)) : Dot C X Y ((page C).map f) := by
  intro j i
  rw [Ban.evalIncl_map_proj]
  exact h i j

theorem zero : Dot C X Y 0 := by
  intro i j
  rw [Limits.zero_comp,Limits.comp_zero]
  exact (pool C).zero_mem

variable {f g : (page C).obj X ⟶ (page C).obj Y}

theorem add (hf : Dot C X Y f) (hg : Dot C X Y g) : Dot C X Y (f + g) := by
  intro i j
  rw [Preadditive.add_comp,Preadditive.comp_add]
  exact (pool C).add_mem (hf i j) (hg i j)

theorem smul (hf : Dot C X Y f) (r : ℝ) : Dot C X Y (r • f) := by
  intro i j
  rw [Linear.smul_comp,Linear.comp_smul]
  exact (pool C).smul_mem (hf i j) _

theorem comp (hf : Dot C X Y f) {g} (hg : Dot C Y Z g) :
    Dot C X Z (f ≫ g) := by
  let ρ := C.R.W.actArchA
  have total : ∑ j, Ban.evalProj ρ Y j ≫ Ban.evalIncl ρ Y j = 𝟙 _ :=
    (Ban.rawFrame ρ Y).total
  intro i k
  rw [← Category.id_comp g, ← total]
  simp only [Preadditive.sum_comp,Preadditive.comp_sum]
  refine (pool C).sum_mem fun j _ => ?_
  simpa [End.mul_def, Category.assoc] using
    (pool C).mul_mem (hg j k) (hf i j)

end Dot

namespace Ink
open Filter
variable {X Y Z : L C.R}
variable {f g : (lit C.R.W).obj X ⟶ (lit C.R.W).obj Y}

theorem litMap {f : X ⟶ Y} (h : hem C f) : Ink C X Y ((lit C.R.W).map f) :=
  fun i j => Dot.lit (h i j)

theorem id (h : selvage C X) : Ink C X X (𝟙 _) := by
  rw [← (lit C.R.W).map_id]
  refine litMap ?_
  intro i j
  by_cases e : i = j
  · subst j
    simp only [MatSystem.mat_id, Mat.id_self]
    exact h i
  · simp only [MatSystem.mat_id, Mat.id_ne e]
    exact .zero

theorem zero : Ink C X Y 0 := fun _ _ => Dot.zero

theorem add (hf : Ink C X Y f) (hg : Ink C X Y g) : Ink C X Y (f + g) :=
  fun i j => Dot.add (hf i j) (hg i j)

theorem smul (hf : Ink C X Y f) (r : ℝ) : Ink C X Y (r • f) :=
  fun i j => Dot.smul (hf i j) _

theorem comp (hf : Ink C X Y f) {g} (hg : Ink C Y Z g) : Ink C X Z (f ≫ g) :=
  fun i j => Dot.closed.mem_of_tendsto ((f.pair g).hasComp i j)
    (.of_forall fun _ => Finset.sum_induction _ _ (fun _ _ => Dot.add) Dot.zero
      (fun k _ => Dot.comp (hf k j) (hg i k)))

theorem of_tendsto {I : Type*} {l : Filter I} [l.NeBot]
    {p : I → ((lit C.R.W).obj X ⟶ (lit C.R.W).obj Y)}
    (ht : Tendsto (fun i => (p i).mat) l (nhds f.mat))
    (h : ∀ i, Ink C X Y (p i)) : Ink C X Y f :=
  fun i j => Dot.closed.mem_of_tendsto (Mat.tendsto_iff.mp ht i j)
    (.of_forall (fun k => h k i j))

theorem sum {I : Type*} {s : Finset I}
    {p : I → ((lit C.R.W).obj X ⟶ (lit C.R.W).obj Y)}
    (h : ∀ i, Ink C X Y (p i)) : Ink C X Y (∑ i ∈ s, p i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero (fun i _ => h i)

theorem neg (hf : Ink C X Y f) : Ink C X Y (-f) := by
  simpa using hf.smul (-1)

end Ink

end BSD.P4.Invariant

/-!
## Supported moments
-/

namespace BSD.P4.Invariant

open _root_.CategoryTheory CategoryTheory Depth P2 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide Shore OpenPort P3.Vol

open PMCat

abbrev pagePM (C : Context) (X : L C.R) :=
  (static _).obj ((lit C.R.W).obj X)

/-- Coefficientwise support for power series between slots. -/
def PMInk (C : Context) (X Y : L C.R)
    (f : pagePM C X ⟶ pagePM C Y) : Prop :=
  ∀ n, Ink C X Y (series f n)

namespace PMInk
variable {C : Context} {X Y Z : L C.R}

theorem staticMap {f} (hf : Ink C X Y f) :
    PMInk C X Y ((static _).map f) := by
  intro n
  rw [series_static]
  cases n with
  | zero => exact hf
  | succ n => exact Ink.zero

theorem id (h : selvage C X) : PMInk C X X (𝟙 _) := by
  have hf := staticMap (Ink.id h)
  rwa [(static _).map_id] at hf

theorem zero : PMInk C X Y 0 := by
  intro n
  rw [series_zero]
  exact Ink.zero

variable {f g : pagePM C X ⟶ pagePM C Y}

theorem add (hf : PMInk C X Y f) (hg : PMInk C X Y g) : PMInk C X Y (f + g) := by
  intro n
  rw [series_add, Formal.add_apply]
  exact (hf n).add (hg n)

theorem neg (hf : PMInk C X Y f) : PMInk C X Y (-f) := by
  intro n
  rw [series_neg, Formal.neg_apply]
  exact (hf n).neg

theorem comp (hf : PMInk C X Y f) {g} (hg : PMInk C Y Z g) : PMInk C X Z (f ≫ g) := by
  intro n
  rw [series_comp,Formal.comp_apply]
  exact Ink.sum (fun _ => Ink.comp (hf _) (hg _))

theorem sum {I : Type*} {s : Finset I} {f : I → (pagePM C X ⟶ pagePM C Y)}
    (h : ∀ i, PMInk C X Y (f i)) : PMInk C X Y (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero (fun i _ => h i)

variable (x : Clock ((lit C.R.W).obj X))

theorem time (hx : selvage C X) (h : ∀ n, Ink C X X (x.bits.bit n).asHom) :
    Ink C X X x.time.asHom := by
  have hp := x.tendsto_pref_left (𝟙 _)
  simp only [Category.id_comp] at hp
  refine Ink.of_tendsto hp (fun n => ?_)
  rw [Clock.pref_asHom]
  refine Ink.add ((Ink.id hx).smul _) (Ink.smul ?_ _)
  induction n with
  | zero =>
    rw [Bit.pref_zero]
    exact Ink.zero
  | succ n ih =>
    rw [Bit.pref_succ]
    exact ih.add ((h n).smul _)

theorem exp (hx : selvage C X) (h : ∀ n, Ink C X X (x.bits.bit n).asHom) :
    PMInk C X X x.exp := by
  intro n
  rw [Clock.series_exp,Formal.Exp_apply]
  refine Ink.smul ?_ _
  induction n with
  | zero => exact Ink.id hx
  | succ n ih => exact (time x hx h).comp ih

end PMInk
end BSD.P4.Invariant

end OAI.NumberTheory.BirchSwinnertonDyer
