module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Docket
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Batch
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Transfer

/-!
# Horizontal dockets in the transfer
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal

open Y Scale Filter

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

variable {V : Type} {E : Point} {X₀ X : ℕ → Type}
    [∀ n, AddCommGroup (X₀ n)] [∀ n, Module E.R (X₀ n)]
    [∀ n, AddCommGroup (X n)] [∀ n, Module E.R (X n)]
    {s : ∀ n, Board K V E (X₀ n) (X n)}

/-- A horizontal docket for each member of each batch. -/
structure Folio (s : ∀ n, Board K V E (X₀ n) (X n)) (I : Batch) (ι : Type) where
  row : ∀ n, I n → Docket (s n) ι

abbrev PacketsOf (I : Batch) (V : ℕ → Type) (n : ℕ) := I n → V n

namespace Folio

variable {I : Batch} {ι : Type} [Fintype ι]
    {κ : ℕ → Cardinal} {T : Transfer (fun _ => E) κ}
    (F : Folio s I ι)

def Honest : Prop :=
  ∀ᶠ n in uf.f, ∀ i, (F.row n i).Honest

/-- Batch box in which we seek a global raw correction. -/
abbrev Grand (n : ℕ) :=
  ∀ i, (s n).W ((F.row n i).D + (F.row n i).fee)

/-- Signed batch box in which we seek a raw correction at v. -/
abbrev Lesser (v : Place ℚ) (n : ℕ) :=
  ∀ i, (s n).W ((F.row n i).d v + (F.row n i).fee - (F.row n i).pin v)

def Balanced (x : T.Obj (PacketsOf I X₀)) : Prop :=
  ∀ᶠ ω in T.env, ∀ i, (F.row (T.idx ω) i).Solvent (T.rep x ω i)

def Covers (x : T.Obj (PacketsOf I X₀)) (g : T.Obj F.Grand) : Prop :=
  ∀ᶠ ω in T.env, ∀ i,
    (F.row (T.idx ω) i).Covered (T.rep x ω i) (T.rep g ω i).val

def Paid (v : Place ℚ) (x : T.Obj (PacketsOf I X₀)) (g : T.Obj F.Grand)
    (w : T.Obj (F.Lesser v)) : Prop :=
  ∀ᶠ ω in T.env, ∀ i,
    (F.row (T.idx ω) i).Paid v (T.rep x ω i) (T.rep g ω i).val (T.rep w ω i).val

variable {F}

lemma balanced_of_force (h : F.Honest) {x : T.Obj (PacketsOf I X₀)}
    (cost : ∀ᶠ ω in T.env, E.Force 1 fun m =>
      ∀ i, (F.row (T.idx ω) i).Solvent (m • T.rep x ω i)) :
    F.Balanced x := by
  refine Transfer.reflect_force T (x := x)
    (A := fun n => {y : PacketsOf I X₀ n | ∀ i, (F.row n i).Solvent (y i)}) ?_ cost
  filter_upwards [h] with _ hn
  exact fun m _ ht i => (hn i).solvent_stable m (ht i)

lemma Balanced.covers (h : F.Honest) {x : T.Obj (PacketsOf I X₀)} (b : F.Balanced x) :
    ∃ g : T.Obj F.Grand, F.Covers x g := by
  let P : ∀ n, Set (PacketsOf I X₀ n × F.Grand n) :=
    fun n => {p | ∀ i, (F.row n i).Covered (p.1 i) (p.2 i).val}
  refine T.solve P ?_ x ?_
  · filter_upwards [h] with n hn
    intro m p hp i
    exact (hp i).smul (hn i) m
  · filter_upwards [b] with ω hb
    choose g hg using hb
    exact ⟨fun i => ⟨g i, (hg i).1⟩, hg⟩

lemma Covers.paid (h : F.Honest) {x : T.Obj (PacketsOf I X₀)} {g : T.Obj F.Grand}
    (hg : F.Covers x g)
    {v : Place ℚ} (hv : ∀ᶠ n in uf.f, ∀ i, v ∈ (F.row n i).S) :
    ∃ w : T.Obj (F.Lesser v), F.Paid v x g w := by
  let P : ∀ n, Set ((PacketsOf I X₀ n × F.Grand n) × F.Lesser v n) :=
    fun n => {p | ∀ i, (F.row n i).Paid v (p.1.1 i) (p.1.2 i).val (p.2 i).val}
  refine Exists.elim (T.solve P ?_ (T.pair x g) ?_) ?_
  · filter_upwards [h,hv] with n hn hv
    intro m p hp i
    exact (hp i).smul (hn i) (hv i) m
  · filter_upwards [hg,T.rep_pair x g,T.eventually_iff.mp hv] with ω hg hp hv
    rw [hp]
    choose w hw using fun i => (hg i).2 v (hv i)
    exact ⟨fun i => ⟨w i, (hw i).1⟩, hw⟩
  · intro w hw
    refine ⟨w, ?_⟩
    filter_upwards [hw,T.rep_pair x g] with ω hw hp
    rwa [hp] at hw

end Folio

end OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal
