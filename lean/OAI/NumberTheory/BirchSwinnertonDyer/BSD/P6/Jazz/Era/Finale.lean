module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.GearChord
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz.Era.Applause
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Terza
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz.Era.Breeze

/-!
# Playing the era

Complete Flash on the depth grid. Endpoint comparisons in
the orientations used by Dawn. Supply the adjacent and
motion tests. This yields the Gear Chord.
-/

noncomputable section


namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz.Era

open _root_.CategoryTheory CategoryTheory SharedCat P2 P4 P4.Snake Perf Dawn Epoch Motion Gear

attribute [local irreducible] LegTwist.instPartialOrder

variable {e : Epoch} {T : Theme} {q : ℝ → ℝ}
  (E : Era e T q)

section

variable (c : Clef)
  (y : Lyre (e.plasma (E.X.zone c.voice) q) (c.tuned T) (c.here T))



@[instance_reducible]
def neon : (E.bank.player c.voice).Neon (c.line T) (c.rest T)
    (riff (r := e.region (c.axes T)) y).track.faces where
  star i := E.positive c i
  lit i := E.positive_lit c i
  map f := by
    have h := E.positive_map c f (y.drv.drive f)
    exact h

end


lemma endpointR (i : Faces T.B) :
    Glint.OverRight (E.bank.orchestra.rightStack i)
      (E.positive .b i) (E.airSeal .al) (E.positive .y (subfan T.B_pos i))
      (Terza.right (growB E.zone q) T.split_B (Clef.b.star i)) := by
  have h := Terza.over_right (growB E.zone q) T.split_B (Clef.b.star i) E
    (E.open_post .b i) (E.open_post .y (subfan T.B_pos i))
    (E.post_cuts .b i) (E.post_cuts .y (subfan T.B_pos i))
    (E.pitch .b i) (E.pitch .y (subfan T.B_pos i))
    (E.start .al)
    (E.X.laceL (E.X.lace (.b (apex_in i))) (Line.b.lit i) (forest_rays i))
    (fun _ _ _ => by rfl)
  exact h



lemma endpointL (i : Faces T.L) :
    Glint.OverLeft (E.bank.orchestra.leftStack i)
      (E.airSeal .ba) (E.positive .l i) (E.positive .y (subfan T.L_pos i))
      (Terza.left (growL E.zone q) T.split_L (Clef.l.star i)) := by
  have h := Terza.over_left (growL E.zone q) T.split_L (Clef.l.star i) E
    (E.open_post .l i) (E.open_post .y (subfan T.L_pos i))
    (E.post_cuts .l i) (E.post_cuts .y (subfan T.L_pos i))
    (E.pitch .l i) (E.pitch .y (subfan T.L_pos i))
    (E.start .ba)
    (E.X.laceR (E.X.lace (.l (apex_in i))) (Line.l.lit i) (forest_rays i))
    (fun _ _ _ => by rfl)
  exact h


variable (d : Chord.Deck e T E.zone q) (n : E.Octave)

@[instance_reducible]
def flash : E.bank.orchestra.Flash (arrangement d n.N).track where
  L := E.neon .l d.l
  B := E.neon .b d.b
  Y := E.neon .y d.y
  U := E.airSeal .ba
  W := E.airSeal .al
  left i := by
    rewrite [Combo.bell_r]
    exact E.endpointL i
  right i := by
    rewrite [Combo.bell_s]
    exact E.endpointR i
  A ha eq := (n.low ha eq).sealAt



lemma adj (r) : E.Applause (arrangement d n.N) (E.flash d n) r where
  u := E.air_turn .ba r
  w := E.air_turn .al r
  b i := E.positive_turn .b i r
  l i := E.positive_turn .l i r
  a ha eq := (n.low ha eq).turn r

lemma praise : E.Praise d n.N (E.flash d n) where
  adj := E.adj d n
  motion R j u w hu hw := by
    obtain ⟨y,h⟩ := n.ready (j.mono T.A_all)
    refine ⟨y, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun i => E.positive_rich .b i (j.mono T.B_all)
    · exact fun i => E.positive_rich .l i (j.mono T.L_all)
    · exact E.air_rich .ba (j.mono T.BA_all) hu
    · exact E.air_rich .al (j.mono T.AL_all) hw
    · exact fun ha eq => h ha eq

lemma sound : Chord.Sound e T E.zone q := by
  obtain ⟨n⟩ := E.octave
  exact fun d => E.finale d n.N (E.flash d n) (E.praise d n)

public theorem chordImpl (e : Epoch) : Chord e := by
  intro T b h
  obtain ⟨q₀,c⟩ := Jazz.crescendo T
  refine ⟨q₀, fun q agree => ?_⟩
  obtain ⟨E⟩ := beginEra e T q h b (c.localize agree)
  exact E.sound

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz.Era
