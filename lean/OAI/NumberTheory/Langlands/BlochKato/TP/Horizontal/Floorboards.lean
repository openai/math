module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Floorplan
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Tableau
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Widths

/-!
# Floorplan illuminates the rectangular chambers
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal

open Studio Scale Filter Y

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

variable {I : ℕ → Type}
    (A : Aura K)

abbrev floorRows (f : ∀ n, I n → Costs K) (n : ℕ) (i : I n) : Paint K :=
  rect (f n i).1

lemma Tiles.tableau {d : HD I K} {f} (t : Tiles d f)
    (nn : ∀ᶠ n in uf.f, ∀ i j, 0 ≤ Pole.width ((f n i).1 j)) :
    A.Tableau d (floorRows f) := by
  refine ⟨?_,(Draw.high A.P A.b t).mpr ?_,t⟩
  · exact (Draw.snd t).eq draw_zero |>.mpr (.of_forall fun _ _ => rfl)
  · filter_upwards [nn] with n hn i
    refine ⟨Bar.null_rect _ _, fun j => ?_⟩
    rw [Bed.w_rect]
    exact add_nonneg (A.D.pos j).le (hn i j)

namespace Floorplan

variable (p : Floorplan K I)

abbrev hall := p.base + p.fee
abbrev stand (v : Place ℚ) := p.room v + p.fee
abbrev wingtip (v : Place ℚ) := p.stand v - p.markAt v

abbrev hallRows := floorRows fun n i => (p.row n i).bank + (p.row n i).fee

abbrev standRows (v : Place ℚ) := floorRows fun n i => (p.row n i).branch v + (p.row n i).fee

abbrev wingtipRows (v : Place ℚ) := floorRows fun n i =>
  (p.row n i).branch v + (p.row n i).fee - (p.row n i).pin v

namespace Safe
variable {p} (h : p.Safe)
include h

lemma hall : A.Tableau p.hall p.hallRows :=
  (p.base_tiles.add p.fee_tiles).tableau A
    (h.row.mono fun _ hn i => ((hn i).core.plus (hn i).fee).all)

lemma stand (v) : A.Tableau (p.stand v) (p.standRows v) :=
  ((p.room_tiles v).add p.fee_tiles).tableau A
    (h.row.mono fun _ hn i => (((hn i).ray v).plus (hn i).fee).all)

lemma wingtip (v) : A.Tableau (p.wingtip v) (p.wingtipRows v) := by
  refine (((p.room_tiles v).add p.fee_tiles).sub (p.mark_tiles v)).tableau A ?_
  filter_upwards [h.row] with _ hn i
  rw [add_sub_right_comm]
  exact (((hn i).signed v).plus (hn i).fee).all

end Safe
end Floorplan

end OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal
