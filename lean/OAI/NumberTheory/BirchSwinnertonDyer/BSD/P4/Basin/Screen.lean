module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Song
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Enamel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.SongAccessor


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.Basin

variable (B : Basin)
variable {C : Type*} [Category.{1} C] [Abelian C]
variable (J : Air B.R ⥤ C) [J.Additive]

theorem has_patina (p : Rect.Site) :
    Nonempty (B.Patina J p B.song) := by
  rw [funext (song_eq B), funext (Rec.aria_eq B)]; exact Rec.enamelled ..

open Rec

theorem has_screen {p : Rect.Site} {Y : Primary} (y : p.Admits Y) :
    Nonempty (Screen (Air.lee J) (B.enter p.guard y.good)
      (B.song Y).motif
      (B.qPipe (Air.lee J) p.guard y.good)
      (B.bundle J y).k) := by
  obtain ⟨t⟩ := B.has_patina J p
  exact ⟨t.screen y⟩

end BSD.P4.Basin

end OAI.NumberTheory.BirchSwinnertonDyer
