module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Capture
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CellPlay

/-!
# Lifting maps to captured representatives
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat

open _root_.CategoryTheory CategoryTheory Log

namespace WX.Box.CapturesG

variable {C : Context} {g : Glass C.R} {W V : WX C}
variable {x y z : W.Box} {X Y Z : W.α → Dress C}
variable (h : x.CapturesG g X) (k : y.CapturesG g Y) (l : z.CapturesG g Z)

/-- Pointwise correspondence between a window morphism and the
indicated family of raw arrows in dressed coordinates. -/
def Lifts (f : x.secG g ⟶ y.secG g)
    (a : ∀ i, (X i).rawG g ⟶ (Y i).rawG g) : Prop :=
  ∀ i, (h.sees i).send (k.sees i) f = a i

lemma lifts_play (p : W.α → PlayG C g)
    (hp : ∀ i, (p i).Works (X i).cell (Y i).cell)
    {f : x.secG g ⟶ y.secG g} (r : ∀ i, (p i).Runs i f) :
    h.Lifts k f (fun i => (p i).arrow (X i) (Y i)) :=
  fun i => (hp i).arrow _ _ (r i)

lemma lifts_id : h.Lifts h (𝟙 _) (fun _ => 𝟙 _) :=
  fun i => (h.sees i).send_id

lemma lifts_zero : h.Lifts k 0 (fun _ => 0) :=
  fun i => (h.sees i).send_zero _

lemma lifts_send (f : x.secG g ⟶ y.secG g) :
    h.Lifts k f (h.rep.send k.rep f).raw :=
  fun i => (h.send_raw k f i).symm


lemma lifts_rel {f b} (r : h.rep.Rel k.rep f b) : h.Lifts k f b.raw :=
  fun i => (h.rel_raw r i).symm

lemma lifts_back (b : h.vp ⟶ k.vp) :
    h.Lifts k (h.rep.back k.rep b) b.raw :=
  h.lifts_rel k (h.rep.rel_back ..)

namespace Lifts
variable {h k l} {f f' : x.secG g ⟶ y.secG g} {a : ∀ i, (X i).rawG g ⟶ (Y i).rawG g}

lemma eq (r : h.Lifts k f a) (i) : (h.rep.send k.rep f).raw i = a i :=
  (h.send_raw k f i).trans (r i)

lemma over (r : h.Lifts k f a) (i) : (a i).over (g.live (W.support i)) := by
  rw [← r.eq]; exact (h.rep.send k.rep f).over i

lemma good (r : h.Lifts k f a) : h.vp.Good k.vp a := by
  rw [← funext r.eq]; exact (h.rep.send k.rep f).good

/-- Lifted arrow in VP. -/
@[instance_reducible] def hom (r : h.Lifts k f a) : h.vp ⟶ k.vp :=
  ⟨a,r.over,r.good⟩

lemma rel (r : h.Lifts k f a) : h.rep.Rel k.rep f r.hom :=
  (RepBy.send_eq ..).mp (VP.Hom.ext r.eq)

lemma strict (r : h.Lifts k f a) (c : h.Strict) (d : k.Strict) :
    g.plot.Good W.b (VP.matrices a) :=
  (VP.good_iff_concrete c d _).mp r.good

lemma inject (r : h.Lifts k f a) (r' : h.Lifts k f' a) : f = f' :=
  r.rel.inject r'.rel


lemma comp (r : h.Lifts k f a) {m b} (r' : k.Lifts l m b) :
    h.Lifts l (f ≫ m) (fun i => a i ≫ b i) :=
  h.lifts_rel l (r.rel.comp r'.rel)

lemma add (r : h.Lifts k f a) {b} (r' : h.Lifts k f' b) :
    h.Lifts k (f + f') (fun i => a i + b i) :=
  h.lifts_rel k (r.rel.add r'.rel)

lemma neg (r : h.Lifts k f a) :
    h.Lifts k (-f) (fun i => -a i) :=
  h.lifts_rel k r.rel.neg

lemma sub (r : h.Lifts k f a) {b} (r' : h.Lifts k f' b) :
    h.Lifts k (f - f') (fun i => a i - b i) :=
  h.lifts_rel k (r.rel.sub r'.rel)

lemma mono (r : h.Lifts k f a) : Mono f ↔ IsSplitMono r.hom :=
  r.rel.mono

lemma epi (r : h.Lifts k f a) : Epi f ↔ IsSplitEpi r.hom :=
  r.rel.epi

lemma splitMono (r : h.Lifts k f a) [Mono f] (i) : IsSplitMono (a i) :=
  have := r.mono.mp inferInstance
  inferInstanceAs (IsSplitMono ((VP.eval i).map r.hom))

lemma splitEpi (r : h.Lifts k f a) [Epi f] (i) : IsSplitEpi (a i) :=
  have := r.epi.mp inferInstance
  inferInstanceAs (IsSplitEpi ((VP.eval i).map r.hom))

open Skip

lemma more (r : h.Lifts k f a) (t : g.Over) {m}
    (sq : here f ≫ₛ y.skip g t = x.skip g t ≫ₛ here m) :
    (h.more t).Lifts (k.more t) m (fun i => t.push.map (a i)) := by
  intro i
  exact ((h.sees i).send_more (k.sees i) t sq).symm.trans (congrArg t.push.map (r i))

lemma step (r : h.Lifts k f a) {s : W.Step V} {x' y' : V.Box}
    {u : s.MatchBox x x'} {v : s.MatchBox y y'}
    {hx' : x'.BlankG g} {hy' : y'.BlankG g} {m}
    (sq : here f ≫ₛ s.skip k.sound.blank hy' v =
      s.skip h.sound.blank hx' u ≫ₛ here m) :
    (h.step u hx').Lifts (k.step v hy') m (fun j => a (s.r j)) :=
  fun j => ((h.sees (s.r j)).send_step s (k.sees _) _ _ u v sq).symm.trans (r _)

end Lifts
end WX.Box.CapturesG
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
