module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Table
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets.Regular
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets.Survey
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Chart
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Functor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sheet.SheetBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank

/-!
# Global splitting from matched obstruction lengths

In a synthetic theatre. It suffices to upper-bound the would-be
colength of global kernel sum (computed with disjointness) at
the target profile by the sum of local obstructions. The actual
colength is never smaller than that sum: impose all local conditions
simultaneously on the wire; this costs the full sum as the target
profile pays all relevant durations. Thus equality holds and the
global kernel sum is a purely local condition. Splitting on a
starting profile follows at once.

This reduces global splitting to

* local Laurent detection in one sector, to get disjointness;
* sizes of simultaneous global jets;
* the local split and obstruction colength in each involved sector.

These all have transfer rules (including that for obstruction,
`Chart.Pair.size_join`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Subobject
open SharedCat P2 P3.Jets

/-- A finite table of jet indices with prescribed depths. -/
structure Deck (I : Type) where
  j : I → JetIndex
  dep : I → ℝ

def Table.deck (s : PencilSlot) {I : Type} (T : Table s.P s.a I) : Deck I :=
  ⟨fun i => ⟨s,T.pt i⟩, T.dep⟩

namespace Deck

universe v u
variable {I : Type} [Finite I] (D : Deck I)
variable {C : Type u} [Category.{v} C] [Abelian C]
section
variable [Length C] [Length.Complete C]
variable {P : ProCompletion C} (T : Theatre P)

def job (S : Set I) : Job :=
  .family (fun i : S => D.j i) (fun i => D.dep i)

abbrev cut (p : Pole) (S : Set I) := T.cut p (D.job S)

def Regular : Prop := ∀ i, T.Regular (D.j i)

variable {D T}
namespace Regular

variable (r : D.Regular T) {Z : Sector} {p : Pole} {h : ℝ}

def chart (r : D.Regular T) (Z : Sector) : Chart (T.run Z) I :=
  ⟨fun i => (r i).jet Z, D.dep⟩

lemma eval_cut (hp : Z.Below p h) (S) :
    T.view Z h (D.cut T p S) ≤ (r.chart Z).K h S := by
  refine le_iInf₂ fun i hi => le_trans (T.view_mono Z h ?_) ((r i).eval_jet hp (D.dep i))
  apply (Stage.le_cut_iff _ (D.job S) _).mp le_rfl (D.j i, D.dep i)
  exact (Job.mem_family ..).mpr ⟨⟨i,hi⟩,rfl⟩

lemma read_cut (hp : Z.Below p h) (S d) :
    (D.cut T p S).push (T.read Z h d p) ≤ (T.run Z).image d ((r.chart Z).K h S) := by
  rw [← T.image_view hp]
  exact (T.run Z).image_mono d (r.eval_cut hp S)

lemma disjoint_cut (hz : Z.U ≠ ⊥) (det : (r.chart Z).Detects) (hp : Z.Below p h) (S) :
    Disjoint (D.cut T p S) (D.cut T p Sᶜ) := by
  rw [disjoint_iff]
  apply fmap_injective P.i
  have := T.mono_eval hz hp
  apply push_injective (T.eval Z h p)
  rw [fmap_bot, push_bot]
  apply bot_unique
  rw [← det.inf_compl h S]
  exact le_inf ((T.view_mono _ _ inf_le_left).trans (r.eval_cut hp S))
    ((T.view_mono _ _ inf_le_right).trans (r.eval_cut hp Sᶜ))

lemma disjoint (hz : Z.U ≠ ⊥) (det : (r.chart Z).Detects) (S) :
    Disjoint (T.kernel (D.job S)) (T.kernel (D.job Sᶜ)) := by
  apply (Stage.disjoint_kernel_iff ..).mpr
  intro p
  obtain ⟨b,hb⟩ := p.finite_range.bddAbove
  exact r.disjoint_cut hz det (h := b) (fun _ _ => hb ⟨_,rfl⟩) S

def feeSpace (r : D.Regular T) (Z : Sector) (S : Set I) (h d : ℝ) :=
  (T.run Z).image d ((r.chart Z).K h S ⊔ (r.chart Z).K h Sᶜ)

def fee (r : D.Regular T) (Z : Sector) (S : Set I) (h d : ℝ) :=
  len ((T.run Z).slot h d) - size (r.feeSpace Z S h d)

variable {ι : Type} [Fintype ι]

/-- Upper bound needed on the colength of the sum. -/
def Bound (r : D.Regular T) (S : Set I) (Z : ι → Sector) (q : Pole) (h d : ι → ℝ) : Prop :=
  len (T.W.obj q) - (size (D.cut T q S) + size (D.cut T q Sᶜ)) ≤
    ∑ i, r.fee (Z i) S (h i) (d i)

variable {Z : ι → Sector} {S : Set I} {q : Pole} {h d : ι → ℝ}

lemma cover
    (dis : Disjoint (T.kernel (D.job S)) (T.kernel (D.job Sᶜ)))
    (hpq : p ≤ q)
    (ha : Pairwise fun i j => apart (Z i).pole (Z j).pole)
    (hq : ∀ i, (Z i).At q (h i))
    (hp : ∀ i, (Z i).Below p (h i - (d i)⁺))
    (hw : ∑ i, (d i)⁺ * (Z i).width ≤ q.width)
    (b : r.Bound S Z q h d) :
    T.W.cut hpq ≤ D.cut T q S ⊔ D.cut T q Sᶜ := by
  let f i := T.read (Z i) (h i) (d i) q
  let U i := r.feeSpace (Z i) S (h i) (d i)
  have eq : D.cut T q S ⊔ D.cut T q Sᶜ = impose f U := by
    apply eq_of_le_of_size_le
    · refine le_impose.mpr fun i => ?_
      dsimp [U, f, feeSpace]
      rw [push_sup, Run.image_sup]
      exact sup_le_sup (r.read_cut (hq i).below ..) (r.read_cut (hq i).below ..)
    · have e : D.cut T q S ⊓ D.cut T q Sᶜ = ⊥ :=
        ((Stage.disjoint_kernel_iff ..).mp dis q).eq_bot
      rw [← sub_le_sub_iff_left (len (T.W.obj q))]
      have s : Survey f := T.survey_read ha hq hw
      rw [s.impose_size, ← zero_add (size (_ ⊔ _)),
        ← show size (D.cut T q S ⊓ D.cut T q Sᶜ) = 0 from by rw [e, size_bot],
        size_inf_add_size_sup]
      exact b
  rw [eq]
  apply le_impose.mpr
  intro i
  apply le_trans _ bot_le
  unfold f
  rw [push_le_iff_le_pull, pull_bot, Sheet.cut_eq_image,
    image_le_kernel_iff, T.incl_read hpq (hq i).below]
  exact P3.Pane.read_zero T.binary (hp i).blind

end Regular
end

/-! ## Algebra on global kernels -/

variable (T : Stage C)

lemma mem (x : T.W.Union) (S) :
    x ∈ T.kernel (D.job S) ↔ ∀ i ∈ S, x ∈ T.van (D.j i) (D.dep i) := by
  simp [job, T.mem_kernel_family]

def Plays (F : Set I → T.Action) : Prop :=
  ∀ S, T.Factors (F S) (D.job Sᶜ) (D.job S)

variable {D T} {F : Set I → T.Action}

namespace Plays
variable (h : D.Plays T F)
include h

lemma hit (S : Set I) (x) {i} (hi : i ∉ S) :
    F S x ∈ T.van (D.j i) (D.dep i) :=
  (D.mem T ..).mp ((h S).hit x) i hi

lemma miss (S : Set I) (x) {i} (hi : i ∈ S) :
    x - F S x ∈ T.van (D.j i) (D.dep i) :=
  (D.mem T ..).mp ((h S).miss x) i hi

lemma univ : F Set.univ = 1 := by
  apply LinearMap.ext
  intro x
  apply ((h _).fixed x).mpr
  simp [D.mem]

lemma union {S A : Set I} (dis : Disjoint S A) :
    F (S ∪ A) = F S + F A := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.add_apply, (h _).eq_iff, D.mem, D.mem]
  constructor
  · simp only [Set.mem_compl_iff, Set.mem_union, not_or]
    rintro i ⟨hs,ha⟩
    exact add_mem (h.hit _ x hs) (h.hit _ x ha)
  · rintro i (hs|ha)
    · rw [← sub_sub]
      exact sub_mem (h.miss _ x hs) (h.hit _ x (Set.disjoint_left.mp dis hs))
    · rw [add_comm, ← sub_sub]
      exact sub_mem (h.miss _ x ha) (h.hit _ x (Set.disjoint_left.mp dis.symm ha))

lemma commute (g : T.Action)
    (hg : ∀ i, ∀ x ∈ T.van (D.j i) (D.dep i), g x ∈ T.van (D.j i) (D.dep i)) (S) :
    Commute (F S) g :=
  have aux (S) : ∀ x ∈ T.kernel (D.job S), g x ∈ T.kernel (D.job S) :=
    fun x hx => (D.mem T ..).mpr fun i hi => hg i x ((D.mem T ..).mp hx i hi)
  (h S).commute _ (aux _) (aux _)

lemma mul_zero {J : Type} [Finite J] {D' : Deck J} {F' : Set J → T.Action}
    (h' : D'.Plays T F') {S A}
    (dis : ∀ i ∈ S, ∃ k ∉ A, D.j i = D'.j k ∧ D.dep i ≤ D'.dep k) :
    F S * F' A = 0 := by
  apply LinearMap.ext
  intro x
  apply ((h S).zero _).mpr
  refine (D.mem T ..).mpr fun i hi => ?_
  obtain ⟨k,hk,e,hle⟩ := dis i hi
  rw [e]
  exact T.van_anti _ hle (h'.hit A x hk)

end Plays
end Deck

universe v u v' u'
variable {C : Type u} [Category.{v} C] [Abelian C] [Length C] [Length.Complete C]
variable {P : ProCompletion C}
variable {I ι : Type} [Fintype ι]
variable {R : ι → Run P}

/-- Local obstruction quotient costed via this subobject. -/
def Chart.splitImage {R : Run P} (T : Chart R I) (S : Set I) (h d : ℝ) :=
  R.image d (T.K h S ⊔ T.K h Sᶜ)

/-- Literal global colength estimate. -/
def LiteralBound (T : ∀ i, Chart (R i) I) (S : Set I)
    (h d : ι → ℝ) {X : C} (A B : Subobject X) : Prop :=
  len X - (size A + size B) ≤
    ∑ i, (len ((R i).slot (h i) (d i)) - size ((T i).splitImage S (h i) (d i)))

variable {T : ∀ i, Chart (R i) I} {S : Set I}
variable {h d : ι → ℝ} {X : C} {A B : Subobject X}

/-- Criterion from local condition. -/
lemma literalBound_of_le (f : ∀ i, X ⟶ (R i).slot (h i) (d i))
    (hle : impose f (fun i => (T i).splitImage S (h i) (d i)) ≤ A ⊔ B) :
    LiteralBound T S h d A B := by
  have le := (size_mono hle).trans (show size (A ⊔ B) ≤ size A + size B from
    (le_add_of_nonneg_left (size_nonneg _)).trans (size_inf_add_size_sup A B).le)
  refine (sub_le_sub_left le _).trans ?_
  simpa only [impose_top, dirDist_top_left, size_top] using
    impose_bound f (fun _ => ⊤) (fun i => (T i).splitImage S (h i) (d i))

variable {C' : Type u'} [Category.{v'} C'] [Abelian C'] [Length C'] [Length.Complete C']
variable {P' : ProCompletion C'} [Finite I]

lemma Deck.Regular.bound_of_literal
    {D : Deck I} {G : Theatre P'} (r : D.Regular G)
    {Z : ι → Sector} {q : Pole}
    (b : LiteralBound T S h d A B)
    {c : ℝ} (hc : 0 ≤ c)
    (hlen : len (G.W.obj q) = c * len X)
    (hA : size (D.cut G q S) = c * size A)
    (hB : size (D.cut G q Sᶜ) = c * size B)
    (hp : ∀ i, (T i).Pos)
    (W : ∀ i, Comparison (R i) (G.run (Z i)))
    (hw : ∀ i, (W i).scale = c)
    (pairing : ∀ i, Chart.Pair (W i) (T i) (r.chart (Z i)))
    (hs : ∀ i, (T i).Split S (d i))
    (hs' : ∀ i, (r.chart (Z i)).Split S (d i)) :
    r.Bound S Z q h d := by
  rw [Bound, hlen, hA, hB, ← mul_add, ← mul_sub]
  refine (mul_le_mul_of_nonneg_left b hc).trans (le_of_eq ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Chart.splitImage, fee, feeSpace, (pairing i).size_join (hp i) (hs i) (hs' i),
    (G.run (Z i)).len_slot, (R i).len_slot, (W i).weight_eq, hw i, mul_sub,
    mul_left_comm c]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks
