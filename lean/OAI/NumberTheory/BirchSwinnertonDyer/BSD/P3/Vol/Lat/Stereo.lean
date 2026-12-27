module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Pi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SumFrame

/-!
# A two-element product lattice

Used to share a choice between the graph and echo chamber.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.P3.Vol.Lat

variable {P : Probe} [P.Saturated] (X Y : Lat P)

def channels : Bool → Lat P
  | true => X
  | false => Y

def stereo := pi (channels X Y)

def soundstage : SumFrame X Y (stereo X Y) where
  fst := π (channels X Y) true
  snd := π (channels X Y) false
  inl := ι (channels X Y) true
  inr := ι (channels X Y) false
  inl_fst := ι_π_self ..
  inl_snd := ι_π_ne _ (by decide)
  inr_fst := ι_π_ne _ (by decide)
  inr_snd := ι_π_self ..
  total := by simpa using! pi_total (channels X Y)

@[simp] lemma integral_soundstage_inl : (soundstage X Y).inl.Integral := integral_ι _ true
@[simp] lemma integral_soundstage_inr : (soundstage X Y).inr.Integral := integral_ι _ false
@[simp] lemma integral_soundstage_fst : (soundstage X Y).fst.Integral := integral_π _ true
@[simp] lemma integral_soundstage_snd : (soundstage X Y).snd.Integral := integral_π _ false

lemma integral_stereo_map {X Y X' Y' : Lat P} {g : X ⟶ X'} {h : Y ⟶ Y'}
    (hg : g.Integral) (hh : h.Integral) :
    ((soundstage X Y).bin.map (soundstage X' Y').bin g h).Integral := by
  rw [BinSum.map, BinSum.mat, BinSum.desc_left, BinSum.desc_right]
  exact (((integral_soundstage_fst ..).comp hg).comp (integral_soundstage_inl ..)).add
    (((integral_soundstage_snd ..).comp hh).comp (integral_soundstage_inr ..))

end BSD.P3.Vol.Lat

end OAI.NumberTheory.BirchSwinnertonDyer
