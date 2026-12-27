module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Atlantic.Reel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PrismMeasure
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Pinch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Valid.Pure
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Speed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rays.Pressure

/-!
# Reversing a clip by reeling
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.Ribbon


open Wide _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {C : Context} {I : Type} {u : I → ℝ}

open Depth RCat Atlantic G Rays Log


section

variable {X Y Z : Ribbon} {s t : Times} (hx : X.Valid C) (hy : Y.Valid C)
variable {R S : Raw C.R.A}

namespace Valid

def reel (h : X.Shrink Y) : Reel hx.atl hy.atl where
  r := res C X Y
  epic := (h.pinch hx hy).epic
  tame := restrict_tame (.const _ hx) (.const _ hy) (fun _ => h.restrict)
  split := Pinch.tame (.const _ hx) (.const _ hy) (fun _ => h.pinch hx hy)
    (.shrink _ (fun _ => h))

lemma trim_epi (h : X.Shrink Y) : Epi (hx.trim hy h) := (hx.reel hy h).epi

variable {hx}

lemma Pure.grips {f} (p : hx.Pure s f) (q : X.Restores Y s) :
    (hx.reel hy q.toShrink).Grips f := by
  intro R x z
  change act (hx.trim hy q.toShrink) x = 0 at z
  apply hx.detects q.sector
  rintro Z hz k ne (a|a)
  · rw [← act_comp,p.yes _ _ ne a]
    have e := trim_comp hx hy hz q.toShrink (q.further k a ne)
    rw [← e,act_comp,z,map_zero]
  · rw [← act_comp,p.no _ _ ne a,act_zero]

namespace Gloss

variable (e : hx.Gloss) (q : X.Restores Y s)

lemma unwind :
    ∃ t, hx.trim hy q.toShrink ≫ t = e.proj.cut s :=
  (hx.reel hy q.toShrink).lift ((e.pure q.sector).grips hy q)

/-- Clip inverse. -/
def back : hy.atl ⟶ hx.atl := (unwind hy e q).choose

lemma forward :
    hx.trim hy q.toShrink ≫ back hy e q = e.proj.cut s :=
  (unwind hy e q).choose_spec

lemma backed :
    back hy e q ≫ e.proj.cut s = back hy e q := by
  have := hx.trim_epi hy q.toShrink
  rw [← cancel_epi (hx.trim hy q.toShrink), ← Category.assoc,forward]
  exact (e.pure q.sector).idem q.sector

lemma backward (b : hy.Gloss) :
    back hy e q ≫ hx.trim hy q.toShrink = b.proj.cut s := by
  have := hx.trim_epi hy q.toShrink
  rw [← cancel_epi (hx.trim hy q.toShrink), ← Category.assoc,forward]
  exact (e.pure q.sector).trim (b.pure (q.face ▸ q.sector)) q.sector _

lemma back_allows {p : Nat.Primes} {k l} :
    (atFinite (back hy e q) p).Allows k l ↔ (atFinite (e.proj.cut s) p).Allows k l :=
  (hx.reel hy q.toShrink).lift_allows (forward ..) _

end Gloss

end Valid
end

namespace Speed

private lemma beam_id {v c} (e : 0 ≤ c) : Label.basic * beam v c ≤ beam v c := by
  suffices Label.basic * beam v c = beam v c from this.le
  ext <;> simp [rate_one_le v e]

variable {v : I → ℝ} {X Y : I → Ribbon}
  (hx : Speed C u v X) (hy : Speed C u v Y)
  (h : ∀ i, (X i).Shrink (Y i))

lemma reel_rwt {p : I → Place ℚ} (hp : Moderate u (fun i => (p i).sizeR)) :
    RWt C.tame .L u (fun _ => Label.basic)
      (fun i => (((hx.valid i).reel (hy.valid i) (h i)).reel (p i)).section_.mat) := by
  obtain ⟨_,hu,l,x,y⟩ :=
    ((boost_poly u).and ((boost_lin u).and (hx.ctrl_boost.and hy.ctrl_boost))).exists
  have t := (Pinch.tame x y (fun i => (h i).pinch (hx.valid i) (hy.valid i))
    (.shrink _ h)).laurent x.frame_tame y.frame_tame x.frame_tame.coords y.frame_tame.coords
    (restrict_tame x y (fun i => (h i).restrict)) (hp.mono l.poly)
  exact (t.rwt_drop (.const _ 0) (fun _ => Epic.laurent_drop ..)).mono hu

lemma reel_gauge {A : I → Ocean C} {c}
    {f : ∀ i, (hx.valid i).atl ⟶ A i} {g : ∀ i, (hy.valid i).atl ⟶ A i}
    (e : ∀ i, (hx.valid i).trim (hy.valid i) (h i) ≫ g i = f i)
    (p : Rays.Gauge u v 0 c f) : Rays.Gauge u v 0 c g := by
  let q i := (hx.valid i).reel (hy.valid i) (h i)
  refine ⟨p.nonneg, ?_, fun i t n k =>
    ((q i).lift_allows (e i) _).mpr (p.allows ..)⟩
  intro J s w hu t ht
  apply Shift.zero_iff.mpr
  have x := (hx.comp s).mono hu
  have r := x.reel_rwt ((hy.comp s).mono hu) (fun i => h (s i)) ht
  simp only [show ∀ i, (g (s i)).localMap (t i) = _
    from fun i => (q (s i)).lift_local (e _) _, MatSystem.mat_comp]
  exact (r.comp_L (p.shiftTest s hu ht).rwt (.const ..) (beam_regular x.poly c)).weaken
    (fun _ => beam_id p.nonneg)


lemma reel_pressure {A : I → Ocean C}
    {f : ∀ i, (hx.valid i).atl ⟶ A i} {g : ∀ i, (hy.valid i).atl ⟶ A i}
    (e : ∀ i, (hx.valid i).trim (hy.valid i) (h i) ≫ g i = f i)
    (p : Pressure u v 0 f) : Pressure u v 0 g :=
  p.imp (fun _ => hx.reel_gauge hy h e)

end Speed
end BSD.P4.Ribbon

end OAI.NumberTheory.BirchSwinnertonDyer
