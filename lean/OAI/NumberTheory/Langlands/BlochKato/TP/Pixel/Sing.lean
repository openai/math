module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Pod
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Tune
public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Film.Lit.Extend

/-!
# Pixel: choral coordinates via ghost extension

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pixel

set_option linter.unusedSectionVars false

open Real TimeGroup Set Filter _root_.Topology
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]


variable {B : Type} [Fintype B]

open Light

variable {R : Rates K} [R.Valid] {J : Type} [Finite J] {v : Place ℚ}
  {e e' : J → Echo K} {h : ∀ i, (e i).I}

lemma heard_alias {a b : Echo K} {i j}
    (c : ∃ n, Light.Contact v (a.deep i n) (b.deep j n)) :
    ∃ x y, Alias v x y ∧ Heard a i x ∧ Heard b j y := by
  obtain ⟨n,c⟩ := c
  obtain ⟨x,y,o,p,q⟩ := contact_alias c
  exact ⟨x,y,o,⟨n,p⟩,n,q⟩

lemma Live.assign (live : Live R v e h) (law : SealLaw R)
    (ce : ∀ i, (e i).Chamber R v)
    (ce' : ∀ i, (e' i).Chamber R v)
    (same : ∀ i, (e' i).P = (e i).P) :
    ∃ (h' : ∀ i, (e' i).I) (X : J → Option (J ⊕ J) → TimeGroup K),
      (∀ i w, Heard (e' i) (h' i) (X i w)) ∧
      (∀ i j, Alias v (X i (some (.inl j))) (X j (some (.inr i)))) ∧
      ∀ i, ∃ z, Heard (e i) (h i) z ∧ Alias v z (X i none) := by
  obtain ⟨_,_,_,_,_,_,_,a,b,_,lit,pa,pb,max,ne⟩ := live
  let q : Pins K := ⟨v,a,b,pa,pb⟩
  obtain ⟨h',pair,root⟩ := lit.extend law (q := q) ce ce'
    (fun i => by rw [same]; exact max i) ne
  choose x y o px py using fun i j => heard_alias (pair i j)
  choose z t oz pz pt using fun i => heard_alias (root i i)
  let X (i : J) (w : Option (J ⊕ J)) := match w with
    | none => t i
    | some (.inl j) => x i j
    | some (.inr j) => y j i
  refine ⟨h', X, ?_,fun i j => o i j,fun i => ⟨_,pz i, oz i⟩⟩
  rintro i (_|(_|_))
  · exact pt i
  · exact px _ _
  · exact py _ _

variable {l : LieQuotient K} {q : Nat.Primes} {c : J → ℝ} {δ : ℝ}
  {α : B → TimeGroup K → ℝ}

lemma sing [HaveEdgeGeometry] (law : SealLaw R)
    (g : Good l q) (a : Aligned q c) (r : ∀ b, Letter l (α b))
    (p : ∀ i, Pod R q (c i) α δ (e i)) : Choral R l q c α δ e := by
  intro h live
  let target (i) : Set (TimeGroup K) :=
    {z | ∀ b, |cuffed (c i) (α b) z - cuffed (c i) (α b) ((e i).tag (h i))| ≤ δ}
  have cl (i) : IsClosed (target i) :=
    closed_all fun b => isClosed_le
      ((continuous_cuffed (r b).continuous _).sub continuous_const).abs continuous_const
  apply tune a g.tall cl
  intro F ε pos
  let β (b : ↥F) := b.val.val
  have s (b) : Letter l (β b) := b.val.prop
  choose e' same p' using fun i => pod_exists R (p i).gentle (p i).span g s (half_pos pos)
  obtain ⟨h',X,heard,o,t⟩ := live.assign law (fun i => (p i).chamber)
    (fun i => (p' i).chamber) same
  have port (i w) := (p' i).port (heard i w)
  refine ⟨X, port, ?_,o,?_⟩
  · intro i b
    obtain ⟨z,hz,oz⟩ := t i
    rw [← oz.cuffed_eq g ((p i).port hz) (port i none) (r b)]
    exact (p i).read hz b
  · intro f hf i w
    have u (v) : |cuffed (c i) f.val (X i v) -
        cuffed (c i) f.val ((e' i).tag (h' i))| ≤ ε / 2 :=
      (p' i).read (heard i v) ⟨f,hf⟩
    rw [abs_le]
    have u₁ := abs_le.mp (u w)
    have u₂ := abs_le.mp (u none)
    constructor <;> linarith only [u₁.1,u₁.2,u₂.1,u₂.2]

end OAI.NumberTheory.Langlands.BlochKato.TP.Pixel
