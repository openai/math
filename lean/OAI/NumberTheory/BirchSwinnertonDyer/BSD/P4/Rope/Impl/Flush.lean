module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Script.Wake
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Impl.Win


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits
open Category Preadditive

namespace BSD.P4.Rope.Impl
open SharedCat P3.Paired Relay

variable {P : Config} {C : Type*} [Category* C] [Abelian C]
  {X Y : Sys P C} {l : X.Laws} {m : Y.Laws}
  (F : Expansion l) (G : Expansion m) (φ : X ⟶ Y)

def packetMorph : F.packet.Map G.packet :=
  F.attach.map G.attach (F.morph G φ.slice).app
    (fun hs => F.sector_morph G hs _)
    (fun _ => (F.morph G φ.slice).naturality _)
    (fun d hr => F.anchor_naturality hr G φ d)

def clippedMorph : F.clipped.Map G.clipped :=
  (packetMorph F G φ).clip P.range F.packet_window G.packet_window

def leftMorph : left F ⟶ left G :=
  Packet.pairMap _ _ _ (clippedMorph F G φ)

@[reassoc]
lemma sec_naturality (n) :
    sec F n ≫ (F.morph G φ.slice).app (Relay.initial n) =
      (Pair.complexMap' (twins F) (twins G) (leftMorph F G φ)).f n ≫ sec G n :=
  (clippedMorph F G φ).sec_f P.range (twins F) (twins G) n

variable [HasLimitsOfSize.{0,0} C]

@[reassoc]
lemma firstLeg_naturality (n) :
    (firstLeg F).f n ≫ (Pair.complexMap' (twins F) (twins G) (leftMorph F G φ)).f n =
      (cell.cochainMap (F.morph G φ.slice)).f n ≫ (firstLeg G).f n :=
  congrArg (fun f => f.f n) <|
    Packet.pairProj_naturality _ F.clipped_fits G.clipped_fits
      (navigator F) (navigator G) (twins F) (twins G) (clippedMorph F G φ)
      (F.morph G φ.slice) (fun _ => rfl)

lemma sweep_naturality (k i j) :
    sweep F k i j ≫ (cell.cochainMap (F.morph G φ.slice)).f j =
      (cell.cochainMap (F.morph G φ.slice)).f i ≫ sweep G k i j := by
  simp only [sweep, assoc, cell.ι_cochainMap]
  rw [sec_naturality_assoc, ← Pair.shiftIterHomotopy_naturality_assoc, firstLeg_naturality_assoc]

lemma Win.wake {s : Script P} (w : Win F s) :
    s.Wake F (sweep F) := by
  intro Y L S y h Z f k u hf
  obtain ⟨g,hg,H⟩ := w.route y S h.projection h.projection_f f k u hf
  have : g = h.via f u hf := by ext n; exact hg n
  exact this ▸ H

end BSD.P4.Rope.Impl

end OAI.NumberTheory.BirchSwinnertonDyer
