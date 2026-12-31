module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Folio
public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Docket.DocketStitch

/-!
# Stitching back the strands of a row

In the horizontal docket, first stitch the raw global correction and
remainder. Each of the strands (the x term, or a movement-weighted y term)
is then free to choose its own raw representative by stitching at the teeth.
The resulting discrepancy reads as Tiny at each tooth. This is how we'll
invoke MUL: glue each strand as a sample, then glue the discrepancy as low.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal

open Y

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

namespace Docket
variable {V : Type} {E : Point} {T X : Type}
    [AddCommGroup T] [Module E.R T] [AddCommGroup X] [Module E.R X] {s : Board K V E T X}

variable {ι : Type} [Fintype ι] (B : Docket s ι)

def source (v : Place ℚ) : Option ι → (T →ₗ[E.R] X) :=
  (Option.elim · (B.root v) (B.bud v))

def weight (i : B.Tooth) : Option ι → ℤ :=
  (Option.elim · (B.trial i).root (B.trial i).leaf)

/-- y matches the given strand at the trial weight. -/
def Strand (v : Place ℚ) (t : T) (j : Option ι) (y : X) : Prop :=
  ∀ i, y - B.weight i j • B.source v j t ∈ B.ker i (B.d v + B.fee)

/-- y matches low pulses. -/
def Thin (v : Place ℚ) (y : X) : Prop :=
  ∀ i, ∃ z, s.low (B.d v) B.cap z ∧ y - z ∈ B.ker i (B.d v + B.fee)

variable {B} {v : Place ℚ} {t : T} {j : Option ι}
omit [Fintype ι] in
lemma Strand.smul {y} (h : B.Strand v t j y) (m : E.M) : B.Strand v (m • t) j (m • y) := by
  intro i
  change E.of m • y - _ • B.source v j (E.of m • t) ∈ _
  rw [map_smul, smul_comm _ (E.of m), ← smul_sub]
  exact Submodule.smul_mem _ _ (h i)

omit [Fintype ι] in
lemma strand (joins : B.Joins (B.d v)) (h : B.source v j t ∈ s.W (B.d v)) :
    ∃ y ∈ s.W (B.d v + B.fee), B.Strand v t j y :=
  joins (fun i => B.weight i j • B.source v j t)
    (fun _ => Submodule.smul_of_tower_mem _ _ h)

lemma Paid.blends {g w} (h : B.Paid v t g w)
    {y : Option ι → X} (hy : ∀ j, B.Strand v t j (y j)) :
    B.Thin v (y none - (∑ j, y (some j)) - (g + w)) := by
  intro i
  obtain ⟨z,hz,k⟩ := h.2 i
  have leaf := Submodule.sum_mem _ (t := Finset.univ) fun j _ => hy (some j) i
  rw [Finset.sum_sub_distrib] at leaf
  have match_y : y none - (∑ j, y (some j)) - B.signal v i t ∈ B.ker i (B.d v + B.fee) := by
    rw [signal_apply, sub_sub_sub_comm]
    exact Submodule.sub_mem _ (hy none i) leaf
  refine ⟨z,hz,?_⟩
  simpa only [← add_sub_assoc, sub_add_cancel] using Submodule.add_mem _ match_y k

end Docket

namespace Folio

open Filter Scale

variable {V : Type} {E : Point} {X₀ X : ℕ → Type}
    [∀ n, AddCommGroup (X₀ n)] [∀ n, Module E.R (X₀ n)]
    [∀ n, AddCommGroup (X n)] [∀ n, Module E.R (X n)]
    {s : ∀ n, Board K V E (X₀ n) (X n)}


variable {I : Batch} {ι : Type} [Fintype ι]
    {κ : ℕ → Cardinal} {T : Transfer (fun _ => E) κ}
    (F : Folio s I ι)

abbrev StrandBox (v : Place ℚ) (n : ℕ) :=
  ∀ i, (s n).W ((F.row n i).d v + (F.row n i).fee)

/-- Clause for one strand at v after transfer. -/
def Strand (v : Place ℚ) (x : T.Obj (PacketsOf I X₀)) (j : Option ι)
    (y : T.Obj (F.StrandBox v)) : Prop :=
  ∀ᶠ ω in T.env, ∀ i,
    (F.row (T.idx ω) i).Strand v (T.rep x ω i) j (T.rep y ω i).val

variable {F} {v : Place ℚ} {x : T.Obj (PacketsOf I X₀)}

omit [Fintype ι] in
lemma strand (joins : ∀ᶠ n in uf.f, ∀ i, (F.row n i).Joins ((F.row n i).d v)) (j : Option ι)
    (mem : ∀ᶠ ω in T.env, ∀ i,
      (F.row (T.idx ω) i).source v j (T.rep x ω i) ∈
        (s (T.idx ω)).W ((F.row (T.idx ω) i).d v)) :
    ∃ y, F.Strand v x j y := by
  let P : ∀ n, Set (PacketsOf I X₀ n × F.StrandBox v n) := fun n =>
    {p | ∀ i, (F.row n i).Strand v (p.1 i) j (p.2 i).val}
  refine T.solve P (.of_forall fun n => ?_) x ?_
  · intro m p hp i
    exact (hp i).smul m
  · filter_upwards [T.eventually_iff.mp joins,mem] with ω joins mem
    choose y hy ok using fun i => Docket.strand (joins i) (mem i)
    exact ⟨fun i => ⟨y i, hy i⟩, ok⟩

lemma Paid.blends {g w} (h : F.Paid v x g w)
    {y : Option ι → T.Obj (F.StrandBox v)}
    (hy : ∀ j, F.Strand v x j (y j)) :
    ∀ᶠ ω in T.env, ∀ i, (F.row (T.idx ω) i).Thin v
      ((T.rep (y none) ω i).val - (∑ j, (T.rep (y (some j)) ω i).val) -
        ((T.rep g ω i).val + (T.rep w ω i).val)) := by
  unfold Strand at hy
  filter_upwards [h, eventually_all.mpr hy] with ω h hy i
  exact Docket.Paid.blends (y := fun j => (T.rep (y j) ω i).val) (h i) fun j => hy j i

end Folio

end OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal
