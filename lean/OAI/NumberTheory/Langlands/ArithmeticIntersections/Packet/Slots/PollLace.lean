module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Poll
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Draw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.LaceCut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.MenuGeneration
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Seam.KneeFull
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPAllot
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutSize

/-!
# Full kernels on polls via covariance
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} {S : Space}

namespace Slots

variable {A : Slots G ι S} {P Q P' Q' : Chart G ι}

namespace Covariant
variable (c : A.Covariant)
    (e : P.wire ≠ Q.wire) (e' : P'.wire ≠ Q'.wire)
    (hp : P.width = P'.width) (hq : Q.width = Q'.width)
include c e e' hp hq

theorem draw_eq (u : Set (Vote G ι)) :
    (A.box P Q).size (A.draw P Q u) = (A.box P' Q').size (A.draw P' Q' u) := by
  have t (P Q : Chart G ι) :
      Tendsto (fun s : Finset u =>
        (A.box P Q).size (A.draw P Q (s.map (Function.Embedding.subtype _)))) atTop
        (𝓝 ((A.box P Q).size (A.draw P Q u))) :=
    ((Cut.continuous_rk.tendsto _).comp (A.tendsto_draw P Q u)).sub_const _
  refine tendsto_nhds_unique ((t P Q).congr' (.of_forall fun s => ?_)) (t P' Q')
  rw [draw_menu, draw_menu, c.menu_eq e e' hp hq]

theorem gap_piece_draw (u : Set (Vote G ι)) (v) :
    (A.piece P Q v).gap (A.draw P Q u) = (A.piece P' Q' v).gap (A.draw P' Q' u) := by
  have g (P Q : Chart G ι) : A.draw P Q (insert v u) = A.piece P Q v ⊔ A.draw P Q u := by
    refine le_antisymm (A.draw_le P Q ((A.has_draw ..).1.trans le_sup_right) ?_)
      (sup_le (A.piece_le_draw P Q (mem_insert ..)) (A.draw_mono P Q (subset_insert ..)))
    rintro w (rfl|hw)
    · exact le_sup_left
    · exact (A.piece_le_draw P Q hw).trans le_sup_right
  have d := congrArg₂ (· - ·) (c.draw_eq e e' hp hq (insert v u))
    (c.draw_eq e e' hp hq u)
  rw [Cut.gap_eq, Cut.gap_eq, ← g, ← g]
  simpa only [Ivl.size_def, sub_sub_sub_cancel_right] using d

end Covariant

namespace Poll

variable {α : Type} {l : Filter α} {z : TimeGroup G} {f : α → Profile G} {m : α → ℝ}
variable {b : Band l z f m} {σ : α → Set ι}
    (s : A.Poll P Q b σ)
    (h : A.MDS) (mob : A.Mobile)
    (sep : P.wire ≠ Q.wire) (e : ∀ i, ∀ᶠ a in l, i ∉ σ a)

include e h mob sep

private theorem proj (t : Finset ι) :
    ∀ᶠ a in l, ∀ {X Y : MP G ι}, X.support ⊆ t → Y.support ⊆ t →
      A.draw (P.cut X) (Q.cut Y) (s.votes a) =
        A.draw P Q (s.votes a) ⊔ (A.box (P.cut X) (Q.cut Y)).lo := by
  have u : ∀ᶠ a in l, ∀ i ∈ t, i ∉ σ a :=
    (eventually_all_finset _).mpr fun i _ => e i
  refine u.mono fun a ha X Y hx hy => h.draw_cut mob sep fun v hv => ?_
  have hn : v.i ∉ t := fun w => ha _ w (s.early a v hv)
  exact ⟨Finsupp.notMem_support_iff.mp fun w => hn (hx w),
    Finsupp.notMem_support_iff.mp fun w => hn (hy w)⟩

variable [l.NeBot] [Infinite ι] [T2Space G] [SecondCountableTopology G]

theorem lace (c : A.Covariant) :
    A.Lace P Q b (fun a => A.draw P Q (s.votes a)) False := by
  obtain ⟨U, a, _⟩ := MP.allot (G := G) (ι := ι) infinite_univ (fun _ : Unit => ∅)
    (fun _ => 1) (fun _ => zero_le_one)
  refine ⟨s.seed.full_of_eventually ?_ (a ()).2.1 (a ()).1, fun _ => A.has_draw ..⟩
  intro t
  refine (s.proj h mob sep e t).mono fun a ha X Y X' Y' hx hy hx' hy' ex ey => ?_
  have g {X Y : MP G ι} (hx : X.support ⊆ t) (hy : Y.support ⊆ t) :
      (A.draw P Q (s.votes a)).gap (A.lost P Q (A.draw P Q (s.votes a)) X Y) =
        (A.box (P.cut X) (Q.cut Y)).size (A.draw (P.cut X) (Q.cut Y) (s.votes a)) := by
    rw [gap_lost, Cut.gap_eq, ha hx hy]
    rfl
  rw [g hx hy, g hx' hy']
  exact c.draw_eq (show (P.cut X).wire ≠ (Q.cut Y).wire from sep)
    (show (P.cut X').wire ≠ (Q.cut Y').wire from sep)
    (by rw [P.width_cut, P.width_cut, ex])
    (by rw [Q.width_cut, Q.width_cut, ey]) _

open scoped Classical in
theorem cut (c : A.Covariant) (X Y : MP G ι) :
    A.Lace (P.cut X) (Q.cut Y) b (fun a => A.draw (P.cut X) (Q.cut Y) (s.votes a)) False :=
  (s.lace h mob sep e c).cut h (fun _ => A.has_draw ..)
    ((s.proj h mob sep e (X.support ∪ Y.support)).mono
      fun _ ha => ha Finset.subset_union_left Finset.subset_union_right)

end Poll
end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
