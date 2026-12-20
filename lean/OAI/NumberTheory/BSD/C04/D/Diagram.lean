module

public import OAI.NumberTheory.BSD.C04.D.Laws
public import OAI.NumberTheory.BSD.C04.D.Cheap
public import OAI.NumberTheory.BSD.C04.D.Cost
public import OAI.NumberTheory.BSD.C04.Ambient.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C04

open RankCircuits RankCircuits.EC HeckeWeil.AR C02

section Frames

variable {ι : Type} [Finite ι] {pr : Set Nat.Primes}

structure FrameColors (E : Geo) (C : ℝ) (T : AgeError.Input)
    (X : State ι) (A : Ambient Sector) (S : SpecSet A.L) (g : TapeSym ι pr → A.L)
    {α : Type} [Fintype α] (B : Box) (v : α → Col ι) (F : NF) (P : α → Pt) where
  rep : F.Gal → DownRep B.h (fun i => X.span (v i)) A.L
  mass (c : F.Gal) : len ((rep c).cut ⊤) = X.boxRank B / F.deg
  indep : iSupIndep (fun c => (rep c).cut ⊤)
  age {t : ℝ} (ht : 0 < t) (hh : t ≤ B.h) :
    g (.age B.band t) = ⨆ c, (rep c).cut (Age.uPrefix t)
  pt (i : α) {β t : ℝ} (hβ : 0 < β) (ht : 0 < t) (hh : t ≤ B.h) :
    g (.pt B.band (v i) (P i) β t) =
      ⨆ c, (rep c).cut (TapeAtom.event (.pt i β t))
  /-- It suffices to supply the threshold `B.h`, since shifts
  and positive parts give smaller thresholds. -/
  specified (c : F.Gal) (β : α → ℝ) (hβ : ∀ i, 0 ≤ β i) :
    S.flag ((rep c).profile B.h β)
  cost (c : F.Gal) :
    (rep c).CostBound A.ht
      (fun u d => ageBound E C X.2 B.band u F (fun i => X.span (v i)) P d)
  add (c : F.Gal) :
    (rep c).CostAdd A.ht (X.boxRank B) X.2
      (T (fun i => X.span (v i)) P F B)

/-- Frames required on first side. -/
structure TapeFrames (E : Geo) (C : ℝ) (T : AgeError.Input)
    (X : State ι) (A : Ambient Sector) (S : SpecSet A.L) (g : TapeSym ι pr → A.L) where
  colors {α : Type} [Fintype α]
    (B : Box) (hu : B.m ≤ X.2) (v : α → Col ι) (hv : ValidFrame X.1 v)
    (F : NF) (P : α → Pt) (hP : ∀ i, P i ∈ ShaFiniteness.Defined E F) :
    FrameColors E C T X A S g B v F P
  pt_add
    (B : Box) (hu : B.m ≤ X.2) (v : Bool → Col ι) (hv : ValidFrame X.1 v)
    (F : NF) (P : Bool → Pt) (hP : ∀ i, P i ∈ ShaFiniteness.Defined E F)
    {w : Col ι} (hw : w.Allowed) (hsum : ∀ i, w i = v false i + v true i)
    (c : F.Gal) {β : ℝ} (hβ : 0 < β) :
    ((colors B hu v hv F P hP).rep c).cut (profileSupport B.h (fun _ => β)) ≤
      g (.pt B.band w (P false + P true) β B.h)

/-- Tests on a tape input to profile transfer. -/
structure FirstTape (E : Geo) (C : ℝ) (T : AgeError.Input)
    (X : State ι) (A : Ambient Sector) (S : SpecSet A.L) (g : TapeSym ι pr → A.L) :
    Prop extends TapeBase E X A.overlap g where
  frames : Nonempty (TapeFrames E C T X A S g)
  witness : WitnessRule X g S.cut

end Frames

namespace GRW

abbrev Index (b : GRW) (pr : Set Nat.Primes) := TIndex (Fin b.g) pr

variable {pr : Set Nat.Primes}

/-- A nonnegative index yielding positive rank. -/
def Valid (b : GRW) (i : b.Index pr) : Prop :=
  0 ≤ i ∧ (b.state i).Ok

end GRW

/-- Both sides have the same format of index cuts and tapes. -/
structure Diagram (E : Geo) (pr : Set Nat.Primes) (b : GRW) (A : Ambient Sector) where
  cut : b.Index pr → A.L
  zero : cut 0 = ⊥
  sup {i j} (hi : 0 ≤ i) (hj : 0 ≤ j) : cut (i ⊔ j) = cut i ⊔ cut j
  height {i} (hi : 0 ≤ i) : A.ht (cut i) = 0
  rank {i} (hi : 0 ≤ i) : total A.L - len (cut i) = (b.state i).rank
  gen : ∀ i, TapeSym (Fin b.g) pr → Set.Ici (cut i)
  inc {i} (hi : b.Valid i) (e : b.Index pr) (he : 0 ≤ e) :
    (gen i (.inc e)).1 = cut (i + e)
  projection {i j} (hi : b.Valid i) (hj : b.Valid j) (hij : i ≤ j)
    (z : TapeSym (Fin b.g) pr) (hz : z.IsProfile)
    (hz₁ : z.Valid E (b.state i)) (hz₂ : z.Valid E (b.state j)) :
    (gen i z).1 ≤ (gen j z).1

structure FirstDiagram (E : Geo) (pr : Set Nat.Primes) (C : ℝ) (T : AgeError.Input)
    (b : GRW) (A : Ambient Sector) (S : SpecSet A.L) extends Diagram E pr b A where
  specified {i} (hi : 0 ≤ i) : S.cut (cut i)
  tapes {i} (hi : b.Valid i) :
    FirstTape E C T (b.state i)
      (A.above _ (height hi.1)) (S.above (cut i)) (gen i)

structure SecondDiagram (E : Geo) (pr : Set Nat.Primes) (C : ℝ) (T : AgeError.Output)
    (b : GRW) (A : Ambient Sector) extends Diagram E pr b A where
  laws {i} (hi : b.Valid i) :
    TapeLaws E C (b.state i)
      (A.above _ (height hi.1)).ht (A.above _ (height hi.1)).overlap (gen i)
  cheap {i} (hi : b.Valid i) :
    TapeCheap .averaged E C T (b.state i)
      (A.above _ (height hi.1)).ht (gen i)

class DiagramGap : Prop where
  transfer (E : Geo) (pr : Set Nat.Primes) (C : ℝ) (hC : 0 ≤ C) (T : AgeError.Input) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∃ T' : AgeError.Output,
      ∀ (b : GRW) (A B : Ambient.{1,0} Sector) (S : SpecSet A.L)
        (m : Match A B S),
        (∀ s : Sector, s.p ∈ pr → LocalMatch m s) →
        FirstDiagram E pr C T b A S →
        Nonempty (SecondDiagram E pr C' T' b B)

end OAI.NumberTheory.BSD.C04
