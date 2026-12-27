module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Mood
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz.Arrangement
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Perf.Orchestra.Theorem
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz.Theorem
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz.Era.Flame

/-!
# Applause

Supply a Flash over Grid to use Dawn.
The result of Dawn (`Encore`) includes all action tests on
the chain-level coevaluation/evaluation faces.
Here specialize to Grid comparisons:
* Adjacent-depth comparisons using the up reader;
* motion comparisons in each Lens chamber using the lit reader.
Conclude the compatibility statements for Ties.
-/

public noncomputable section

set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz.Era

open _root_.CategoryTheory CategoryTheory SharedCat P2 P4 Dawn P4.Snake Perf Motion Cabinet

variable {e : Epoch} {T : Theme} {q : ℝ → ℝ}
  (E : Era e T q)
  (X : Combo T (stage E.zone))
  (g : E.bank.orchestra.Flash X.track)

section

variable (r : Beat.Turn)

structure Applause : Prop where
  u : E.VacAdvance r .ba X.u g.U
  w : E.VacAdvance r .al X.w g.W
  b (i) : E.PositiveAdvance r .b (X.B.face i) (Line.b.tip i) (rays i) 0 (g.B.star i)
  l (i) : E.PositiveAdvance r .l (X.L.face i) (Line.l.tip i) (rays i) 0 (g.L.star i)
  a {n a} (ha : a ∈ T.A) (eq : note T 1 a = n) :
    E.NegativeAdvance r (X.N.term n) ha (g.A ha eq)


variable {E X g r} {f : X.track.factors} (p : E.Applause X g r)
  (h : Orchestra.Flash.Audible.{1} g f)
include p h

private lemma delta {n} (s : Sounds T (n+1)) (s' : Sounds T n) :
    Grid.StableNeg r (X.N.term (n+1)) (X.N.term n) (f.δ n) := by
  obtain ⟨a,ha,eq⟩ := s
  obtain ⟨b,hb,eq'⟩ := s'
  have z := h.delta (E.upReader r .a) ha eq hb eq'
    (E.hears r .a (by simp) (p.a ha eq))
    (E.hears r .a (by simp) (p.a hb eq'))
  exact z



private lemma stable_co {n} (s : Sounds T n) (i) :
    Grid.StableCo r (X.coFace f n i) := by
  obtain ⟨a,ha,eq⟩ := s
  have k := E.turn_L r (.ba (apex_in i) ha) (Line.b.lit i) (forest_rays i)
    (E.X.link_ba ha i) (p.b i) (p.a ha eq)
  have z := h.co (E.upReader r .ba) ha eq i
    (E.hears r .ba (by simp) p.u)
    (E.sees r .ba (forest_rays i) k)
  exact z



private lemma stable_ev {n} (s : Sounds T n) (i) :
    Grid.StableEv r (X.evFace f n i) := by
  obtain ⟨a,ha,eq⟩ := s
  have k := E.turn_R r (.al ha (apex_in i)) (Line.l.lit i) (forest_rays i)
    (E.X.link_al ha i) (p.a ha eq) (p.l i)
  have l := E.sees r .al (forest_rays i) k
  have w := E.hears r .al (by simp) p.w
  have z := h.ev (E.upReader r .al) ha eq i l w
  exact z

lemma Applause.stays : X.Stays f r where
  delta := delta p h
  co := stable_co p h
  ev := stable_ev p h

end



section

variable {R : Ray e.R.W.arch} (h : e.Covers R.G T.all)
  (b : ∀ i, R.On _ (X.B.face i))
  (l : ∀ i, R.On _ (X.L.face i))
  (u : R.Wire X.u) (w : R.Wire X.w)
  (y : ∀ n, Sounds T n → R.On _ (X.N.term n))


structure Chime : Prop where
  high_b (i) : E.PositiveRich .b (h.mono T.B_all) (X.B.face i)
    (Line.b.tip i) (rays i) 0 (g.B.star i) (b i)
  high_l (i) : E.PositiveRich .l (h.mono T.L_all) (X.L.face i)
    (Line.l.tip i) (rays i) 0 (g.L.star i) (l i)
  low_u : E.VacRich .ba (h.mono T.BA_all) X.u g.U u
  low_w : E.VacRich .al (h.mono T.AL_all) X.w g.W w
  low_y {n a} (ha : a ∈ T.A) (eq : note T 1 a = n) :
    E.NegativeRich (h.mono T.A_all) (X.N.term n) ha (g.A ha eq) (y n ⟨_,ha,eq⟩)


variable {E X g h b l u w y} {f : X.track.factors}
  (p : E.Chime X g h b l u w y)
  (au : Orchestra.Flash.Audible.{1} g f)

include p au

private lemma mobile_ba {n} (s : Sounds T n) (i) :
    Grid.MobileCo R (b i) (y n s) u (X.coFace f n i) := by
  obtain ⟨a,ha,eq⟩ := s
  have hz := h.mono T.BA_all
  have fit : crop T.B 0 + crop T.A (T.eve a) = T.eve a := by
    rw [map_zero,zero_add,T.crop_eve ha]
  have pair := E.color_L (.ba (apex_in i) ha) hz fit (E.X.link_ba ha i)
    (coupled_co hz (Duet.ba.split T) (X.B.face i) (X.N.term n))
    (Line.b.lit i) (forest_rays i) (p.high_b i) (p.low_y ha eq)
  have vac := E.hear_lit .ba hz (by simp) p.low_u
  have prod := E.read_lit .ba hz (forest_rays i) pair
  have g1 := au.co (E.litReader .ba hz) ha eq i vac prod
  have g2 := E.responds .ba hz g1
  have g3 := mobile_co hz (Duet.ba.split T) _ _ _ g2
  exact g3



private lemma mobile_al {n} (s : Sounds T n) (i) :
    Grid.MobileEv R (y n s) (l i) w (X.evFace f n i) := by
  obtain ⟨a,ha,eq⟩ := s
  have hz := h.mono T.AL_all
  have fit : crop T.A (T.eve a) + crop T.L 0 = T.eve a := by
    rw [map_zero,add_zero,T.crop_eve ha]
  have pair := E.color_R (.al ha (apex_in i)) hz fit (E.X.link_al ha i)
    (coupled_ev hz (Duet.al.split T) (X.N.term n) (X.L.face i))
    (Line.l.lit i) (forest_rays i) (p.low_y ha eq) (p.high_l i)
  have vac := E.hear_lit .al hz (by simp) p.low_w
  have prod := E.read_lit .al hz (forest_rays i) pair
  have g1 := au.ev (E.litReader .al hz) ha eq i prod vac
  have g2 := E.responds .al hz g1
  have g3 := mobile_ev hz (Duet.al.split T) _ _ _ g2
  exact g3


lemma Chime.moved : X.Moved f R b l u w y where
  co := mobile_ba p au
  ev := mobile_al p au

end


/-! ## Finale criterion -/

open Gear P3.Stars

variable
  (d : Chord.Deck e T E.zone q)
  (N : Bass (e.region T.A) T)
  (g : E.bank.orchestra.Flash (arrangement d N).track)

structure Praise : Prop where
  adj (r) : E.Applause (arrangement d N) g r
  motion (R : Ray e.R.W.arch) (j : e.Covers R.G T.all) (u w) :
    R.Inside u → R.Inside w →
    ∃ y, E.Chime (arrangement d N) g j
      (Sockets.sample (slots e R (j.mono T.B_all) q)
        (sample (T.good.pos.sub T.B_pos) (Finset.Subset.refl _)))
      (Sockets.sample (slots e R (j.mono T.L_all) q)
        (sample (T.good.pos.sub T.L_pos) (Finset.Subset.refl _)))
      u w y


/-- Played once — a single factorization works for every
adjacent-depth and motion test. -/
theorem finale (p : E.Praise d N g) :
    ∃ a : d.Lacing, d.Plays a ∧ d.Resonant a := by
  obtain ⟨f,turns,h⟩ := Orchestra.Flash.encore.{1} g E.reserve
  refine ties d N f turns (fun r => (p.adj r).stays h) (E.cozy _ g h) ?_
  intro R j u w i k
  obtain ⟨y,z⟩ := p.motion R j u w i k
  exact ⟨y,z.moved h⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz.Era
