module

public import OAI.NumberTheory.EllipticRank.Ambient.Radio.SignalLamp
public import OAI.NumberTheory.EllipticRank.Ambient.Basin.Boat

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

namespace Run
open Filter
variable [PrismAPI] (z : Run)

abbrev Dot := Pixel z.base

variable {p : HPrime} {o : Obs z.G}

abbrev dot (b : z.Session p o) (D : z.specimen p b.load) : z.Dot p o :=
  ⟨_,b.color D,b.color_earth D⟩

/-- Pixel filter, before trimming. -/
def sonar (p o) : Filter (z.Dot p o) :=
  atTop.bind fun b : z.Session p o => b.filter.map (z.dot b)

lemma sonar_iff (P : z.Dot p o → Prop) :
    (∀ᶠ ω in z.sonar p o, P ω) ↔
      ∀ᶠ b : z.Session p o in atTop, ∀ᶠ D in b.filter, P (z.dot b D) := Iff.rfl

variable {R : z.feed.sig.Wire} {r : z.Horn R} {x : z.Pool R} {m : z.H.Pin o R}
    (q : z.Cued x r) (mem : m ∈ₕ z.flood p x)

omit [PrismAPI] in
abbrev session : z.Session p o :=
  ⟨_,_,_,q,_,mem⟩

include q mem

omit [PrismAPI] in
lemma reached :
    ∀ᶠ b in atTop, ∃ g, Session.Access b (z.session q mem) g :=
  Session.reaches _

lemma sonar_reach {P : z.Dot p o → Prop}
    (k : ∀ (b : z.Session p o) g, b.Access (z.session q mem) g →
      ∀ᶠ D in b.filter, P (z.dot b D)) :
    ∀ᶠ ω in z.sonar p o, P ω :=
  (z.sonar_iff _).mpr ((z.reached q mem).mono (by
    rintro b ⟨g,h⟩; exact k b g h))

variable [z.toPlayhouse.OffBook] (hp : z.cfg.Has p)
include hp

lemma sonar_lock {I : NSA.Obj.{0}} [HFinite I]
    (f : z.Lineup I r) {X : z.cfg.Land p I} (h : z.cfg.sea ≤ X)
    {color : ∀ ω : z.Dot p o, z.cfg.vec ω.cell I}
    (spec : ∀ (b : z.Session p o) (g : z.Via b.port R), b.Access (z.session q mem) g →
      ∀ᶠ D in b.filter, Same z.cfg.sea (color (z.dot b D)) (z.pigment D g f)) :
    m ∈ₕ z.lock x f X ↔ ∀ᶠ ω in z.sonar p o, color ω ∈ₗ X := by
  let : Nonempty (z.Session p o) := ⟨z.session q mem⟩
  rw [sonar_iff]
  refine eventually_const.symm.trans (eventually_congr ?_)
  filter_upwards [z.reached q mem] with b hg
  obtain ⟨g,k⟩ := hg
  refine (k.truth hp h f).trans (eventually_congr ?_)
  filter_upwards [spec b g k] with D e
  exact (e.mono h).holds.symm

lemma reading {b : z.Session p o} {g : z.Via b.port R}
    (k : b.Access (z.session q mem) g) {f : z.Wand R} (hf : b.bench.Short (f.comp g)) :
    ∀ᶠ D in b.filter, Same z.cfg.sea (b.color D (z.H.act f m)) (z.wave D (f.comp g)) := by
  have h := b.spec hp (b.bench.mild hf)
  rw [Session.pointsTo,HX.act_comp,show z.H.act g b.pin = m from k.pin] at h
  exact h

end Run

end OAI.NumberTheory.EllipticRank.Casting
