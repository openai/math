module

public import OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge.Profile
public import OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge.Pane
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ClearSplitAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.MotionHeight
import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Splitting

/-!
# Horizontal lifting criterion and assembly at peaks

Paper 2, attainment argument.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge

open ArithmeticIntersections Arith ED Spec Filter _root_.MeasureTheory
open scoped Ac Analysis.Langlands.Frobenius Topology

variable [Division]
variable {G : Type} [Group G] [TopologicalSpace G] {S : Arith} [Full S]
variable {L' : PrimePlaces S} {m' : PrimeMotion L' G} {s : Scalar S}
variable {N : S.N}

section horizontal
variable {d Y : Type} [Fintype d] [MeasurableSpace Y]

structure LocalArray (m' : PrimeMotion L' G) (N : S.N)
    (d Y : Type) [Fintype d] where
  X : Diagram d (m'.horiz false).R.B
  p : ArrayProj (X.post (tRight ((m'.horiz false).F N))) Y

/-- Ambient frame realized by a horizontal diagram, with specified lifts of
all its event projectors (in the form of comparison of raw arrays). -/
def LocalArray.Witness (u : LocalArray m' N d Y) (s : Scalar S)
    (A : FramedList (S.nIncl N) d Y) : Prop :=
  (m'.scalar s false).Horizontal u.X ∧
  ∃ q μ, Glass A.full q μ ∧ Displays A.full q μ A.m ∧
    ArrayTurn (m'.horiz false).realize.toTMap ((m'.horiz false).realize.iso.app N)
      u.X A.A u.p q

def LocalArray.Move (u v : LocalArray m' N d Y) (z : TimeGroup G) : Prop :=
  ArrayTurn (m'.D.translate false z).toTMap ((m'.D.translate false z).iso.app N)
    u.X v.X u.p v.p

variable {u v : LocalArray m' N d Y} {z : TimeGroup G}
    {A B : FramedList (S.nIncl N) d Y}

theorem LocalArray.cohere (hu : u.Witness s A) (hv : v.Witness s B) (h : u.Move v z) :
    Cohere m'.D s false z A B := by
  have hr := (m'.horiz false).realize.rank_eq
  obtain ⟨xu, _, _, gu, du, cu⟩ := hu
  obtain ⟨-, _, _, gv, dv, cv⟩ := hv
  obtain ⟨x,hx⟩ := (cu.glass hr gu).displays
  obtain ⟨y,hy⟩ := (cv.glass hr gv).displays
  let X : LocalSlot m'.D false N d Y := ⟨_,x⟩
  let Z : LocalSlot m'.D false N d Y := ⟨_,y⟩
  refine ⟨X, xu, hx.paints, ArrayTurn.iso (A := X) hr cu hx du, fun hz => ?_⟩
  exact framed_iso_trans
    (framed_iso_post _ hr _ (ArrayTurn.iso (A := X) (B := Z) hz h hx hy))
    (ArrayTurn.iso hr cv hy dv)

end horizontal

variable [MeasurableSpace G] [BorelSpace G] [IsCompactLie G]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {q : TimeMode G} {d : Type} [Fintype d] {M : Model q d V}
variable {r : Label (S.nIncl N ⊗ₒ S.nIncl N) (Rotation V)}
    {F : Test (S.nIncl N) d V}

theorem assemble [ClearSplitAPI] [SlotAPI] (scope : S.DescentScope)
    (motion : Motion m'.D s false) (ready : Ready M s r F)
    (ok : Profile G → Prop)
    (peaks : ∃ v : ℕ → Profile G, PeaksAt v 1 ∧ ∀ n z, ok ((v n).right z))
    (a : ∀ f, ok f → d → FramedList (S.nIncl N) Unit (Columns q d V))
    (good : ∀ {f} (hf : ok f) j,
      GoodSlot s r F M.exactSet (mat q f) f.moment j (a f hf j))
    (same : ∀ {f} (hf : ok f) j k, (a f hf j).Same (a f hf k))
    (cohere : ∀ {f} (hf : ok f) z (hz : ok (f.right z)) j,
      Cohere m'.D s false z (a f hf j) (a _ hz j)) :
    (m'.heightRep s false).Attains q (Fintype.card d) := by
  apply SlotAPI.attain ready.valid motion ready.edge (ready.edge.splits scope)
    ready.reference ready.firm
  obtain ⟨v,hv,h⟩ := peaks
  refine ⟨_,ready.good.exactSet,
    (fun n z => mat q ((v n).right z)), (fun n z => ((v n).right z).moment),
    fun z => (hv.right z).tendsto_mat q, fun z => (hv.right z).tendsto_moment,
    fun n => ⟨fun z => a _ (h n z), fun z => good (h n z), same _, ?_⟩⟩
  intro z j
  have e : (v n).right 1 = v n := by ext; simp [Profile.right_apply]
  simpa only [e] using cohere (h n 1) z (by rw [e]; exact h n z) j

end OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge
