module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template.Walk
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template.Splicing

/-!
# Preparing stars and supporting frames

Families of prints are supported by recoverable literal frames on
sufficiently prepared stars.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template

open OC Filter _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal Oscillator
open scoped Ac

variable {p : ℕ} [Fact p.Prime] {s : Scale} {C : Ac.{0}} [Tensor C]
  {good : C → Prop} {N : Type} {q : Scene C (RayStar N) good}
  {I : Incarnation s C (QpBar p)}
  {f : Frame s} {r : Reader s (QpBar p) N q.data} {R : Reserve f r}

open ArithmeticIntersections.Literal (Sheet SheetDom stageImage SheetTheory)
open scoped Topology

variable {S : Reel.StudyOf p} {A : S.Star} {l : Lot A}
open Reel BLine
variable {U : Region p}

/-- "Take a star inside U, sufficiently prepared". -/
def previews (S : StudyOf p) (U : Region p) : Filter S.Star where
  sets := {V | ∃ G : Set (Ground p → Ground p), G.Finite ∧
    (∀ g ∈ G, S.RegOn U g) ∧
    ∀ A : S.Star, A.dom.set ⊆ U → A.Gauged → (∀ g ∈ G, A.Approx g) → A ∈ V}
  univ_sets := ⟨∅, Set.finite_empty, by simp, by simp⟩
  sets_of_superset := by
    rintro _ _ ⟨G, fin, reg, h⟩ i
    exact ⟨G, fin, reg, fun _ a b c => i (h _ a b c)⟩
  inter_sets := by
    rintro _ _ ⟨G, fin, reg, h⟩ ⟨H, finite, regular, k⟩
    exact ⟨G ∪ H, fin.union finite, fun _ m => m.elim (reg _) (regular _),
      fun _ a b c => ⟨h _ a b fun g m => c g (.inl m),
        k _ a b fun g m => c g (.inr m)⟩⟩

lemma preview {G : Set (Ground p → Ground p)}
    (fin : G.Finite) (reg : ∀ g ∈ G, S.RegOn U g) :
    ∀ᶠ A in previews S U, A.dom.set ⊆ U ∧ A.Gauged ∧ ∀ g ∈ G, A.Approx g :=
  ⟨G, fin, reg, fun _ a b c => ⟨a, b, c⟩⟩

lemma exists_preview (study : S.Admissible) (sub : U ⊆ S.region)
    {P : S.Star → Prop} (h : ∀ᶠ A in previews S U, P A)
    {x : BLine (Ground p)} {V} (vsub : V ⊆ U) (hv : V ∈ 𝓝 x) :
    ∃ A, P A ∧ A.dom.set ∈ 𝓝 x ∧ A.dom.set ⊆ V := by
  have hx := vsub (mem_of_mem_nhds hv)
  obtain ⟨G, fin, reg, k⟩ := h
  obtain ⟨A, mem, j, gauge, app⟩ :=
    (study x (sub hx)).approx fin.toFinset (by simpa using fun g m => reg g m x hx) V hv
  exact ⟨A, k A (j.trans vsub) gauge (by simpa using app), mem, j⟩

variable {W W' : Wire s} {P : Prints I W} {P' : Prints I W'}

def Prints.Poster (P : Prints I W) (l : Lot A) (D : ℕ)
    (m : Mor (I.obj W) (I.obj W)) : Prop :=
  ∃ M : Face p W.space, M.Small ∧ I.map W W M = m ∧
    ∀ᶠ w in tight l s, ∃ N : w.c.J → Face p W.space,
      (∀ j, (N j).Small ∧ I.map W W (N j) ∈ P (w.anchor j)) ∧
      ∃ π : Pads w.c W.space, π.Work D M N

namespace Prints.Poster

variable {d e : ℕ} {m : Mor (I.obj W) (I.obj W)} {n : Mor (I.obj W') (I.obj W')}

lemma mono (h : P.Poster l d m) (le : d ≤ e) : P.Poster l e m := by
  obtain ⟨M, a, b, c⟩ := h
  refine ⟨M, a, b, ?_⟩
  filter_upwards [c] with w h
  obtain ⟨N, g, π, k⟩ := h
  exact ⟨N, g, π, k.mono le⟩

lemma pair (law : I.Law Mat.Small) (h : P.Poster l d m) (k : P'.Poster l e n) :
    (P.pair P').Poster l (d + e) (m ⊗ₐ n) := by
  obtain ⟨M, a, rfl, h⟩ := h
  obtain ⟨M', b, rfl, k⟩ := k
  refine ⟨M.tensor M', (Mat.small_admission p).tensor a b, law.tensor a b, ?_⟩
  filter_upwards [h, k] with w h k
  obtain ⟨N, g, π, v⟩ := h
  obtain ⟨N', g', π', v'⟩ := k
  exact ⟨_, fun j =>
    ⟨(Mat.small_admission p).tensor (g j).1 (g' j).1,
      _, (g j).2, _, (g' j).2, (law.tensor (g j).1 (g' j).1).symm⟩, _, v.pair v'⟩

lemma id (law : I.Law Mat.Small) (W : Wire s) :
    Poster (I := I) (W := W) (fun _ => {aid _}) l 0 (aid _) := by
  let M : Face p W.space := .id _
  have small : M.Small := (Mat.small_admission p).ofFn rfl _
  refine ⟨M, small, law.id W, .of_forall fun w =>
    ⟨fun _ => M, fun _ => ⟨small, law.id W⟩,
      fun i _ _ _ => M i, ⟨?_, ?_, ?_⟩⟩⟩
  · exact small.2.mono fun _ e => e.mono fun _ g _ _ _ => g
  · intro ε he
    refine .of_forall fun i _ _ _ y x => ?_
    classical
    simp only [M, Mat.id_apply, Matrix.one_apply]
    split
    · exact grade_one.mono
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr he.le) (Nat.cast_nonneg _))
    simp
  · refine .of_forall fun i k y x => ?_
    convert (w.c.grid k).const _ (M i y x) using 1
    funext t
    rcases t with _ | ⟨j, b⟩
    · rfl
    classical
    simp only [paint, M, Mat.id_apply, Matrix.one_mul]

end Prints.Poster

/-- Every allowed print at a center can be driven. -/
def Prints.PrintsOn (P : Prints I W) (A : S.Star) : Prop :=
  ∀ z : SheetDom A, ∀ m ∈ P z, ∀ᶠ l in fine A, l.atPt = z → ∃ d, P.Poster l d m

lemma Shows.printsOn (law : I.Law Mat.Small) (h : Shows I S U W P) :
    ∀ᶠ A in previews S U, P.PrintsOn A := by
  induction h with
  | id W =>
    refine .of_forall fun _ _ m hm => ?_
    cases Set.mem_singleton_iff.mp hm
    exact .of_forall fun _ _ => ⟨_, Prints.Poster.id law W⟩
  | pair _ _ ih jh =>
    filter_upwards [ih, jh] with A h k z
    rintro _ ⟨m, hm, n, hn, rfl⟩
    filter_upwards [h z m hm, k z n hn] with l h k eq
    obtain ⟨d, m⟩ := h eq
    obtain ⟨e, n⟩ := k eq
    exact ⟨_, Prints.Poster.pair law m n⟩
  | @blur r δ hr hd le =>
    filter_upwards [preview (Finset.finite_toSet _) hr.info.germs] with A h z
    rintro _ ⟨M, mem, rfl⟩
    have hc := hr.info.toClean
    filter_upwards [Splicing.propagate s hr h.1 h.2.2 hd le mem] with l h eq
    obtain ⟨d, k⟩ := h eq
    refine ⟨d, _, (Request.good_blur hc mem).small.stretch s r.a, rfl, ?_⟩
    filter_upwards [k] with w v
    obtain ⟨N, good, π, pads⟩ := v
    exact ⟨_, fun j =>
      ⟨(Request.good_blur hc (good j)).small.stretch s r.a, N j, good j, rfl⟩,
      π, pads⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template
