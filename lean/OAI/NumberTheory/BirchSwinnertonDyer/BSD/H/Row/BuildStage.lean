module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.MellinDef
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.SiteMap.Drama

/-!
# Construction: implementation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row

open CategoryTheory MonoidalCategory H2 _root_.Filter Filter Topology

variable {I R J K : Type} [Nonempty I] [CommRing R] [CharZero R] [NormedField K]

def buildStage (s : SiteMap I R J K) (m : Menu I) : Stage s m where
  geo := (s.venue m).room
  eval := s.perform
  dist_ten_sq := by
    intros
    rw [dist_ten_sq,Raw.Factor.eq]
    ring
  pair_table := s.pair_table
  pair_tensor := fun X Y _ _ _ _ h k => s.pair_tensor X Y h k
  pair_shift := fun X _ _ h => s.pair_shift X h
  pair_act := fun e _ _ h => s.pair_act e h
  eval_congr := s.perform_congr
  eval_origin := s.perform_origin
  eval_tensor := s.perform_tensor
  eval_shift := s.perform_shift
  eval_act := fun e _ h => s.perform_act e h
  table_le := s.table_le
  table_blk := fun t _ _ d e f g => s.table_blk t d e f g
  vol_table := s.vol_table
  dist_table := s.dist_table

theorem exact_buildStage (s : SiteMap I R J K) (m : Menu I) :
    (buildStage s m).Exact where
  mellin := fun X _ _ _ h k d hd =>
    ⟨(s.performance X h k d hd).1, (s.performance X h k d hd).2.2⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row
