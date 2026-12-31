module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Stage.Rough
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Stage.Screen

/-!
# Inner construction: source criterion at positive sector widths
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox


open Filter _root_.Topology

variable {K : Type} [TopologicalSpace K] [MeasurableSpace K] {I C : Type}

/-- For each (positive) sector, a raw model and its one-axis activations. -/
structure Board (K : Type) [TopologicalSpace K] [MeasurableSpace K] (I C : Type) where
  raw : Stage K I C
  active : I → Stage K I C

namespace Board

variable [Group K] [BorelSpace K] [IsTopologicalGroup K] [CompactSpace K]

structure Sound (B : Board K I C) (w : Shape I) (v : Magazine C) : Prop where
  basic : B.raw.Basic w v
  activated i : (B.active i).Basic w v
  screen i : Nonempty ((B.active i).Screen i (w i))

variable [SecondCountableTopology K]

/-- Sufficient conditions at a fixed shape. -/
structure Good {Ω : Type} (l : Filter Ω) (B : Ω → Board K I C)
    (w : Shape I) (v : Magazine C) (S : Site K) : Prop where
  sound n : (B n).Sound w v
  coalesces i x :
    Tendsto (fun n => ((B n).active i).score x - (B n).raw.score x) l (𝓝 0)
  upper (i j c) (A F : Light K) (hf : A.mass + F.mass ≤ v c)
      (hd : i = j → Disjoint (tsupport A) (tsupport F))
      (r) (hr : S.query i j A F / v c / w i < r) :
    ∀ᶠ n in l, let X := (B n).active j
    rk (X.packet i c A ⊓ X.packet j c F) ≤ r
  beam (n i c) (A F Y : Light K) (ha : A.mass ≤ v c) (hf : F.mass ≤ v c)
      (hy : Y.Away) (h : A.Clears F Y) :
    let X := (B n).active i
    X.packet i c A ⊓ X.axis i (S.depth Y) ≤ X.packet i c F
  slit i j (ne : i ≠ j) :
    ∃ P : ∀ n, ((B n).active j).Rough w v S i j, ∀ F, S.Covers (w i) (w j) F →
      Tendsto (fun n => rk ((P n).slit F)) l (𝓝 (S.toll F / w i))

end Board

variable [Group K] [BorelSpace K] [IsTopologicalGroup K] [CompactSpace K] [SecondCountableTopology K]

/-- Boards synchronized across shapes; pad on the raw side, turn or slice one axis
via the active side. -/
structure Source {Ω : Type} (l : Filter Ω) (S : Site K) where
  board : ∀ {I C : Type} [Fintype I] [Fintype C], Shape I → Magazine C → Ω → Board K I C
  good {I C : Type} [Fintype I] [Fintype C] (w : Shape I) (v : Magazine C) :
    Board.Good l (board w v) w v S
  pad {I C : Type} [Fintype I] [Fintype C] (w : Shape I) (v : Magazine C)
      {J D : Type} [Fintype J] [Fintype D] (w' : Shape J) (v' : Magazine D)
      (f : I ↪ J) (g : C ↪ D)
      (hw : ∀ i, w' (f i) = w i) (hv : ∀ c, v'.label (g c) = v.label c) (n) :
    (board w v n).raw.PadScores (board w' v' n).raw f g 1
  turn {I C : Type} [Fintype I] [Fintype C] (w w' : Shape I) (v : Magazine C)
      (i : I) (a : I → TimeGroup K)
      (ha : a i ∈ S.D) (ho : ∀ j, j ≠ i → a j = 1)
      (hw : ∀ j, w' j = TimeGroup.scale (a j) * w j) (n) :
    ((board w v n).active i).PadScores ((board w' v n).active i)
      (.refl _) (.refl _) a
  slice {I C : Type} [Fintype I] [Fintype C] (u w : Shape I) (v : Magazine C)
      (R : u.Slice w) (n) :
    ((board u v n).active R.i).SliceScores ((board w v n).active R.i) R

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
