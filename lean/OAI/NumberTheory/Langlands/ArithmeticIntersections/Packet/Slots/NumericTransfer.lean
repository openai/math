module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Numeric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotMDS
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartBasic

/-!
# Seam transfer from finite numerical matching
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots

open Set _root_.Filter TimeGroup
open scoped Topology

open CellPair

variable {G ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {S T : Space} {A : Slots G ι S} {B : Slots G ι T}
variable {P Q R U : Chart G ι}

/-- Paired closed lattice calculation (rank metric). -/
def Synced (A : Slots G ι S) (P Q : Chart G ι)
    (B : Slots G ι T) (R U : Chart G ι) (X : Cut S) (Y : Cut T) : Prop :=
  (X, Y) ∈ closure (Set.range fun w =>
    (eval (A.slice P) (A.slice Q) w, eval (B.slice R) (B.slice U) w))

variable {X X' : Cut S} {Y Y' : Cut T}

namespace Synced

section
omit [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]
lemma size (h : A.pairLaw P Q = B.pairLaw R U) (xy : Synced A P Q B R U X Y) :
    (A.box P Q).size X = (B.box R U).size Y := by
  have c : IsClosed {p : Cut S × Cut T | (A.box P Q).size p.1 = (B.box R U).size p.2} :=
    isClosed_eq
      ((Cut.continuous_rk.comp continuous_fst).sub continuous_const)
      ((Cut.continuous_rk.comp continuous_snd).sub continuous_const)
  change (X,Y) ∈ {p : Cut S × Cut T | (A.box P Q).size p.1 = (B.box R U).size p.2}
  unfold Synced at xy
  refine closure_minimal ?_ c xy
  rintro _ ⟨w, rfl⟩
  exact congrFun h w

lemma sup (h : Synced A P Q B R U X Y) (k : Synced A P Q B R U X' Y') :
    Synced A P Q B R U (X ⊔ X') (Y ⊔ Y') := by
  unfold Synced at *
  refine map_mem_closure₂ (f := fun a b : Cut S × Cut T => (a.1 ⊔ b.1, a.2 ⊔ b.2)) ?_ h k ?_
  · exact (continuous_fst.fst.sup continuous_snd.fst).prodMk
      (continuous_fst.snd.sup continuous_snd.snd)
  · rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩
    exact ⟨.sup v w, by simp [eval]⟩

lemma inf (h : Synced A P Q B R U X Y) (k : Synced A P Q B R U X' Y') :
    Synced A P Q B R U (X ⊓ X') (Y ⊓ Y') := by
  unfold Synced at *
  refine map_mem_closure₂ (f := fun a b : Cut S × Cut T => (a.1 ⊓ b.1, a.2 ⊓ b.2)) ?_ h k ?_
  · exact (continuous_fst.fst.inf continuous_snd.fst).prodMk
      (continuous_fst.snd.inf continuous_snd.snd)
  · rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩
    exact ⟨.inf v w, by simp [eval]⟩


lemma gap (h : A.pairLaw P Q = B.pairLaw R U)
    (xy : Synced A P Q B R U X Y) (xy' : Synced A P Q B R U X' Y') :
    X.gap X' = Y.gap Y' := by
  have h₁ := xy'.size h
  have h₂ := (xy.sup xy').size h
  rw [Cut.gap_eq, Cut.gap_eq]
  unfold Ivl.size at h₁ h₂
  linarith

lemma rect (F H : MP G ι) :
    Synced A P Q B R U (A.rect P Q F H) (B.rect R U F H) :=
  subset_closure ⟨.rect F H, by simp only [eval]; rfl⟩

lemma dual (F H : MP G ι) :
    Synced A P Q B R U (A.box (P.cut F) (Q.cut H)).lo (B.box (R.cut F) (U.cut H)).lo :=
  subset_closure ⟨.dual F H, by simp only [eval]; rfl⟩

lemma lo : Synced A P Q B R U (A.box P Q).lo (B.box R U).lo := by
  simpa using (dual (A := A) (B := B) (P := P) (Q := Q) (R := R) (U := U) 0 0)

lemma union {τ : Type} (h : Synced A P Q B R U X Y)
    {f : τ → Cut S} {g : τ → Cut T}
    (bf : BddAbove (Set.range f)) (bg : BddAbove (Set.range g))
    (hf : ∀ i, Synced A P Q B R U (f i) (g i)) :
    Synced A P Q B R U (X ⊔ Cut.span f) (Y ⊔ Cut.span g) := by
  have t : Tendsto (fun s : Finset τ => (X ⊔ s.sup f, Y ⊔ s.sup g)) atTop
      (𝓝 (X ⊔ Cut.span f, Y ⊔ Cut.span g)) :=
    (tendsto_const_nhds.sup_nhds (Cut.tendsto_span bf)).prodMk_nhds
      (tendsto_const_nhds.sup_nhds (Cut.tendsto_span bg))
  unfold Synced
  refine isClosed_closure.mem_of_tendsto t (Eventually.of_forall fun s => ?_)
  change Synced A P Q B R U (X ⊔ s.sup f) (Y ⊔ s.sup g)
  classical
  induction s using Finset.induction with
  | empty => simpa
  | @insert i s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, sup_left_comm X, sup_left_comm Y]
    exact (hf i).sup ih

end

lemma triOn (f : Profile G) (E : Set ι) :
    Synced A P Q B R U (A.triOn P Q f E) (B.triOn R U f E) := by
  unfold Slots.triOn
  refine union lo ⟨(A.box P Q).hi, ?_⟩ ⟨(B.box R U).hi, ?_⟩ (fun _ => rect _ _)
  · rintro _ ⟨_, rfl⟩
    exact (A.has_tile ..).2
  · rintro _ ⟨_, rfl⟩
    exact (B.has_tile ..).2

lemma tri (f : Profile G) : Synced A P Q B R U (A.tri P Q f) (B.tri R U f) :=
  triOn f univ

lemma kernel (f : Profile G) (F H : MP G ι) :
    Synced A P Q B R U (A.kernel P Q f F H) (B.kernel R U f F H) :=
  (tri f).inf (dual F H)

private lemma scale (ha : A.MDS) (F H X Y) :
    A.rect (P.cut F) (Q.cut H) X Y =
    A.rect P Q (F + X) (H + Y) ⊔ (A.box (P.cut F) (Q.cut H)).lo := by
  have le : (A.obj P ⊗ᵥ A.obj Q).lo ≤ (A.box (P.cut F) (Q.cut H)).lo := by
    rw [box, Ivl.tensor_lo, Ivl.tensor_lo]
    exact sup_le_sup (Cut.tensor_mono (ha.has_slot P F).1 le_rfl)
      (Cut.tensor_mono le_rfl (ha.has_slot Q H).1)
  rw [Slots.rect, Slots.rect, slot_cut, slot_cut, Ivl.rect, Ivl.rect, sup_assoc, sup_eq_right.mpr le]
  rfl

lemma smaller (ha : A.MDS) (hb : B.MDS) (F H : MP G ι) (w : Poly (MP G ι)) :
    Synced A P Q B R U
      (eval (A.slice (P.cut F)) (A.slice (Q.cut H)) w)
      (eval (B.slice (R.cut F)) (B.slice (U.cut H)) w) := by
  induction w with
  | rect X Y =>
    rw [eval, eval]
    change Synced A P Q B R U
      (A.rect (P.cut F) (Q.cut H) X Y) (B.rect (R.cut F) (U.cut H) X Y)
    rw [scale ha, scale hb]
    exact (rect _ _).sup (dual F H)
  | dual X Y =>
    rw [eval, eval]
    change Synced A P Q B R U
      (A.box ((P.cut F).cut X) ((Q.cut H).cut Y)).lo
      (B.box ((R.cut F).cut X) ((U.cut H).cut Y)).lo
    simp only [Chart.cut_cut]
    exact dual _ _
  | sup _ _ i j => rw [eval, eval]; exact i.sup j
  | inf _ _ i j => rw [eval, eval]; exact i.inf j

end Synced

lemma pairLaw_cut (ha : A.MDS) (hb : B.MDS)
    (h : A.pairLaw P Q = B.pairLaw R U) (F H) :
    A.pairLaw (P.cut F) (Q.cut H) = B.pairLaw (R.cut F) (U.cut H) := by
  funext w
  have h₁ := Synced.size h (Synced.smaller ha hb F H w)
  have h₂ := Synced.size h (Synced.dual F H)
  change (A.box (P.cut F) (Q.cut H)).size (eval _ _ w) =
    (B.box (R.cut F) (U.cut H)).size (eval _ _ w)
  unfold Ivl.size at h₁ h₂ ⊢
  linarith
namespace Mimics

variable (m : A.Mimics B) (ha : A.MDS)
include m ha

lemma chart (hb : B.MDS) (d : P.wire ≠ Q.wire) :
    ∃ R U : Chart G ι, R.wire ≠ U.wire ∧ R.width = P.width ∧ U.width = Q.width ∧
      A.pairLaw P Q = B.pairLaw R U := by
  obtain ⟨R, U, d', er, eu, h⟩ := m P.pack Q.pack d
  refine ⟨R.cut P.base, U.cut Q.base, d', ?_, ?_, ?_⟩
  · rw [Chart.width_cut, er]; rfl
  · rw [Chart.width_cut, eu]; rfl
  · simpa only [Chart.chart_cut] using pairLaw_cut ha hb h P.base Q.base

variable (hb : B.Seams)
include hb

lemma size_tri (d : P.wire ≠ Q.wire) (f : Profile G) :
    (A.box P Q).size (A.tri P Q f) = B.number f P.width Q.width := by
  obtain ⟨R, U, d', er, eu, h⟩ := m.chart ha hb.mds d
  exact (Synced.size h (Synced.tri f)).trans (by rw [hb.size d', er, eu])

lemma number_eq : A.number = B.number := by
  funext f d e
  unfold number
  congr 1
  ext x
  constructor <;> rintro ⟨P, Q, n, rfl, rfl, rfl⟩ <;>
    refine ⟨P, Q, n, rfl, rfl, ?_⟩ <;>
    rw [hb.size n, m.size_tri ha hb n]

lemma seams (mob : A.Mobile) : A.Seams where
  mds := ha
  mobile := mob
  generate := by
    intro P Q d f E i
    obtain ⟨R, U, d', er, eu, h⟩ := m.chart ha hb.mds d
    refine le_antisymm (A.triOn_le_tri ..) (Cut.gap_eq_zero.mp ?_)
    rw [Synced.gap h (Synced.tri _) (Synced.triOn _ _), hb.generate d' f i]
    exact Cut.gap_self _
  market := by rw [m.number_eq ha hb]; exact hb.market
  size d f := by rw [m.number_eq ha hb]; exact m.size_tri ha hb d f
  band_size := by
    intro α l z f μ b P Q d hp hq
    obtain ⟨R, U, d', er, eu, h⟩ := m.chart ha hb.mds d
    simp only [Synced.size h (Synced.tri _), ← er, ← eu]
    exact hb.band_size b d' (er ▸ hp) (eu ▸ hq)
  kernel_size := by
    intro α l z f μ b P Q d hp hq X Y X₀ Y₀ k
    obtain ⟨R, U, d', er, eu, h⟩ := m.chart ha hb.mds d
    simp only [Synced.size h (Synced.kernel _ _ _)]
    rw [← er, ← eu] at k
    exact hb.kernel_size b d' (er ▸ hp) (eu ▸ hq) k
  kernel_gap := by
    intro α l z f μ b P Q d hp hq X Y X₀ Y₀ k X' Y' X₁ Y₁ k' hn
    obtain ⟨R, U, d', er, eu, h⟩ := m.chart ha hb.mds d
    simp only [Synced.gap h (Synced.kernel _ _ _) (Synced.kernel _ _ _)]
    rw [← er, ← eu] at k k'
    exact hb.kernel_gap b d' (er ▸ hp) (eu ▸ hq) k k' hn

end Mimics

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots
