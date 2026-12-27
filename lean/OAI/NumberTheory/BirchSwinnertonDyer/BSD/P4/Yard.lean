module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.DawnGlassDawn
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Arms
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Carpet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fringe
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.EchoBatch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Projective

/-!
# Wide-yard output of insertion

Global choice of representations of all wide inserted wires (any
suitable insertion job). They:
* form projective frames,
* reindex compatibly,
* lift readings for short markers on the insertion axis,
* give split covers on fan expansions.

* `Dawn.Yard`
* For the existence theorem see `Dawn.exists_yard`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open Log P2 _root_.CategoryTheory CategoryTheory

universe u v w h

variable {R : Realization} [R.World]

namespace Factor
open ShelfSpot

variable {M : ModelPlan} {n : ℕ∞} {S : Drapery.{u,v,w,h} R} (C : Catalog R M n)
    {α β I : Type} {b : Budget α} [Finite I] [LinearOrder I]
    (j : Job R M n b I S)

structure Job.Course : Prop where
  slate : Slate j.c (j.margin j.x)
  arms {β : Type} (q : β → α) (L) : Arms C (j.pull q) L

/-- Inserted readings in the horizon. -/
@[instance_reducible]
def Job.web : Trail (ShelfSpot b I) (S.Ent α) :=
  j.p.map (S.scrub b j.B)

abbrev Job.Wides := {D : OTb b I // j.Wide D}

variable {j C}

lemma Job.Course.pull (p : j.Course C) (q : β → α) : (j.pull q).Course C where
  slate := p.slate.reindex q (.refl _)
  arms s := p.arms (q ∘ s)

section

variable (j)
    {P Q : Type*} [Category* P] [Category* Q]
    (F : P ⥤ Q) (T : Trail (ShelfSpot b I) Q)

/-- Wide wires rigged, with lifted splittings for increases. -/
structure Cloth where
  tie {D} (d : j.Wide D) : Rig F (T (wire D))
  rise {D E} (d : j.Wide D) (e : j.Wide E) (h : D ≤ E) :
    (tie d).LSM (tie e) (T.hop (wi h))

namespace Cloth

variable {j F T} (k : Cloth j F T)

@[instance_reducible]
def diagram (hf : F.Faithful) : j.Wides ⥤ P where
  obj D := (k.tie D.property).rep
  map {D E} f := (k.rise _ _ (D := D.val) (E := E.val) f.le).lift.pick
  map_id D := (k.tie _).ap_injective (k.tie _) (by simp)
  map_comp f g := (k.tie _).ap_injective (k.tie _) (by
    rw [Rig.ap_comp _ (k.tie _)]
    simp)

omit [Finite I] [LinearOrder I] in
lemma ap_map (hf : F.Faithful) {D E} (f : D ⟶ E) :
    (k.tie D.property).ap (k.tie E.property) ((k.diagram hf).map f) =
      T.hop (wi f.le) :=
  Rig.Lift.ap_pick _

/-- A short-marker reading. -/
structure Pixel (k : Cloth j F T) {D} (d : j.Wide D) (s)
    (m : Rig F (T (mark j.x D s))) : Prop where
  lift : (k.tie d).Lift m (T.hop (rd ..))
  lsm : D.width j.x + j.margin j.x ≤ s.val → (k.tie d).LSM m (T.hop (rd ..))
  lse : j.Wide (D - (iarch j.x s).val) → (k.tie d).LSE m (T.hop (rd ..))

end Cloth
end
end Factor

namespace Dawn
open Factor ShelfSpot SharedCat

variable {M : ModelPlan} {n : ℕ∞} {S : Drapery.{u,v,w,h} R}
    (X : Dawn S.toHorizon) (C : Catalog R M n)
    {α β I : Type} {b : Budget α} [Finite I] [LinearOrder I]
    (j : Job R M n b I S)

abbrev Patch := Cloth j (X.sense b j.B) j.web

namespace Patch

variable {X C j} (k : X.Patch j)

abbrev canvas : j.Wides ⥤ X.XP b j.B :=
  k.diagram (X.sense_faithful b j.B)

abbrev Frame : Prop :=
  IsProjectiveFrame j.margin j.margin FrameRule k.canvas

structure Samples (C : Catalog R M n) (s : Cut (Ctrl b.u ℝ)) : Prop where
  repr {D} (d : j.Wide D) : (j.pm C D s).Represented
  pixel {D} (d : j.Wide D) : k.Pixel d s (X.tint _ (repr d))

def Matches (q : β → α) (k' : X.Patch (j.pull q)) : Prop :=
  ∀ {D} (d : j.Wide D),
    ((k.tie d).push (X.pullSense b j.B q .rfl)).LIso (k'.tie (d.pull q)) (.refl _)

end Patch

/-- Fan cover at top of batch, with wide base at bottom of batch. -/
def Splays {j : Job R M n b I S} (f : Fringe b) (k : X.Patch (j.pull f.drop)) : Prop :=
  ∀ {y A N D} (h : f.Fan y A N D) (w : j.Wide A),
    Rig.Cover (SensorPi.adj f.fiber) (x := j.web (wire D))
      (k.tie (D := N) (h.wideN w))
      (without_expected_type k.tie (D := f.up D) (Job.Wide.pull (j := j) (h.wideD w) f.drop))
      (without_expected_type (j.pull f.drop).web.hop (wi h.ND))

structure Yard where
  patch {α I : Type} [Finite I] [LinearOrder I] {b : Budget α}
    {j : Job R M n b I S} (p : j.Course C) : X.Patch j
  frame {α I : Type} [Finite I] [LinearOrder I] {b : Budget α}
    {j : Job R M n b I S} (p : j.Course C) : (patch p).Frame
  samples {α I : Type} [Finite I] [LinearOrder I] {b : Budget α}
    {j : Job R M n b I S} (p : j.Course C)
    (s : Cut (Ctrl b.u ℝ)) (h : Slate j.c s.val) : (patch p).Samples C s
  matches_pull {α I : Type} [Finite I] [LinearOrder I] {b : Budget α}
    {j : Job R M n b I S} (p : j.Course C)
    {β : Type} (q : β → α) : (patch p).Matches q (patch (p.pull q))
  splays {α I : Type} [Finite I] [LinearOrder I] {b : Budget α}
    {j : Job R M n b I S} (p : j.Course C)
    (f : Fringe b) : X.Splays f (patch (p.pull f.drop))

end Dawn
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
