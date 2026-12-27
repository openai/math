module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed.Master
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed.Print.Print
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Credit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed.Splice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed.Turn


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed
open P2 Filter

variable {R : Realization} [R.World]
    {H : Request → Prop} {a b c : Letter} {w z : UW}

/-- All constituent letters seeded. -/
def Leafy (R : Realization) [R.World] (H : Request → Prop) (w : UW) : Prop :=
  w.All (fun a _ => H (Solo R (twig a)))

lemma Leafy.mul (h : Leafy R H w) (k : Leafy R H z) :
    Leafy R H (w*z) := by
  simpa [Leafy] using And.intro h k

lemma leafy_twig (ha : H (Solo R (twig a))) :
    Leafy R H (twig a) := by
  simpa [Leafy,twig]

namespace Honors

variable {L : Model R} (h : Honors H L)
include h

lemma accepts_word (g : Leafy R H w) : L.Accepts w :=
  fun _ _ j => h.accepts (g _ _ j)

lemma word (g : Leafy R H w) : Green L.Allows (Solo R w) :=
  ⟨_, Eventually.of_forall fun _ _ _ _ o => Print.solo_model L w (h.accepts_word g) o⟩

variable {s : Stem a b c}
    (t : H (s.Suite R))
    (sign : s.Serial)
include t sign

lemma tensor (g : Leafy R H w) :
    Green L.Allows ((s.times w).Suite R) ∧ Green L.Allows ((s.times w).Lift R) := by
  have k : Green L.Allows (fun α r =>
      (s.times w).Suite R α r ∧ (s.times w).Lift R α r) :=
    ⟨_, Eventually.of_forall fun _ _ _ _ o =>
      Print.tensor_paid (h.pay s sign t) w (h.accepts_word g)
        (o.mono (le_max_left ..))
        (o.mono ((le_max_left ..).trans (le_max_right ..)))
        (o.mono ((le_max_right ..).trans (le_max_right ..)))⟩
  exact ⟨k.imp (fun _ => And.left), k.imp (fun _ => And.right)⟩

/-- Seeds for the dual, given the two sensor exactnesses used
(original in one tensor background and dual in none).
From sensor exactness we get V exactness in our centered bands,
by concentration and far detection for sufficiently large radius. -/
lemma dual
    (ha : H (Solo R (twig a.dual)))
    (hc : H (Solo R (twig c.dual)))
    (e : (s.times (twig a.dual * twig b.dual)).SensorExact R)
    (f : s.back.SensorExact R) :
    Green L.Allows (s.back.Suite R) := by
  have x := leafy_twig ha
  have y := leafy_twig hc
  have z := (h.tensor t sign (x.mul y)).2
  exact ((h.word x).and ((h.word y).and (z.and (e.fit.and f.fit)))).imp
    fun _ ⟨u,v,l,g,k⟩ => splice k (turn s g l) v u

end Honors

def Bud (R : Realization) [R.World] (a : Letter) : Prop :=
  Evergreen (Solo R (twig a))

namespace Evergreen

lemma word (g : Leafy R Evergreen w) : Evergreen (Solo R w) :=
  fun _ m =>
    let ⟨_,k,h⟩ := grand R m
    (h.word g).restrict (fun _ => k.allows)

lemma base (R : Realization) [R.World] (x : Shape) :
    Evergreen (Solo R (.base x)) :=
  word (by simp [Leafy])

lemma mul (p : Bud R a) (q : Bud R b) :
    Evergreen (Solo R (twig a * twig b)) :=
  word ((leafy_twig p).mul (leafy_twig q))

variable {s : Stem a b c}
    (t : Evergreen (s.Suite R))
    (sign : s.Serial)
include t

lemma middle : Bud R b := t.imp (fun _ ⟨_,x,_⟩ => ⟨x⟩)

include sign

lemma tensor (g : Leafy R Evergreen w) : Evergreen ((s.times w).Suite R) :=
  fun _ m =>
    let ⟨_,k,h⟩ := grand R m
    (h.tensor t sign g).1.restrict (fun _ => k.allows)

lemma dual (g : s.Good) (ha : Bud R a.dual) (hc : Bud R c.dual) :
    Evergreen (s.back.Suite R) :=
  fun _ m =>
    let ⟨_,k,h⟩ := grand R m
    (h.dual t sign ha hc (g.sensor_times R _) (g.dual.sensor R)).restrict (fun _ => k.allows)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed.Evergreen
