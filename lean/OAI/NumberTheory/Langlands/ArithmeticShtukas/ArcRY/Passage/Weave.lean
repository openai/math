module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.ArcRY.Passage
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Host.Loft

/-!
# Corridors: conditions inherited at inner epochs and lofts
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications FieldSetup

namespace ArcRY.Passage

open Supply Nub Filter

variable {p : Nat.Primes} {I J K N : Type}
    {U : UFrame I} {V : UFrame J} {T : UFrame K}

section

variable {y : N} (r : Passage p y U V)

abbrev post (d : V.Branch T) : Passage p y U T :=
  ⟨r.leg.trans d,r.stride ∘ d.base⟩

abbrev inward (W : UFrame I) : Passage p y W (r.leg.after W) :=
  ⟨⟨r.leg.base,r.leg.over,r.leg.back,.rfl⟩, r.stride⟩

variable [Fintype N] [DecidableEq N]

/-- Excluding the pointwise fines and width/ratio asymptotics
(no need to test the latter after resampling an inner epoch). -/
structure Weaves : Prop where
  escape : ∀ᶠ i in U.f, Pulse.PartialEscape (r.leg.over i) r.k y
  mine : ∀ᶠ i in U.f, Tendsto r.mine (r.leg.over i).f atTop

variable {r}

lemma Valid.weaves (h : r.Valid) : r.Weaves := ⟨h.escape,h.mine⟩

lemma Weaves.post (h : r.Weaves) (d : V.Branch T) : (r.post d).Weaves where
  escape := h.escape.mono fun _ hi =>
    ⟨fun j hj => (hi.high j hj).comp (d.tendsto_after _),
      fun j j' hj hj' ne => (hi.sep j j' hj hj' ne).comp (d.tendsto_after _)⟩
  mine := h.mine.mono fun _ hi => hi.comp (d.tendsto_after _)

lemma Weaves.inward (h : r.Weaves) (e : U.Epoch) :
    ∀ᶠ i in U.f, (r.inward (e.inn i)).Weaves :=
  ((e.eventually_iff.mp h.escape).and (e.eventually_iff.mp h.mine)).mono fun _ hi =>
    ⟨hi.1,hi.2⟩

end

variable {F : Type} [Field F] [NumberField F] (g : Config F)
    (l : g.setup.Scope p) {s : Stage g.d.N} {y : s.Packet}
    (X : Col → g.clock.Color) (r : Passage p y U V)
    (C : J → Cabin)

abbrev base := (r.channel g l X).base C
abbrev host := (r.base g l X C).host

abbrev zLoft (i : Host.Loft (r.host g l X C)) := i.2.2
abbrev floorLoft (i : Host.Loft (r.host g l X C)) := (r.stride i.1).t g l X i.2.2
abbrev loftWing : V.Branch (Host.loft V (r.host g l X C)) := .left _ _
abbrev loftLeg := r.leg.trans (r.loftWing g l X C)

variable {f : Face}

lemma loft_stays :
    Host.LoftStays V f (r.host g l X C) (Terrain.venue ∘ r.floorLoft g l X C) :=
  .of_forall fun i => (r.stride i.1).guest g l X _ _

variable {r}

lemma Weaves.corner (h : r.Weaves) (hx : ∀ a ∈ f, g.d.Range g.clock (Real.log p) (X a)) :
    Island.Corner V f (r.isle g l X) :=
  Stride.corner_deep l hx (r.leg.limits h.mine)

lemma Weaves.loft_sound (h : r.Weaves) :
    SoundOver (r.loftLeg g l X C) y (r.k ∘ Sigma.fst) (r.zLoft g l X C) := by
  let x := r.host g l X C
  let d := r.loftWing g l X C
  let t := h.post d
  refine (t.escape.and t.mine).mono fun i hi => ⟨hi.1, fun P a => ?_, ?_⟩
  · exact (r.leg.eventually_trans_iff d).mpr (.of_forall fun j =>
      (UFrame.Branch.eventually_left_iff _).mpr <|
        (UFrame.eventually_prod _).mpr <|
          .of_forall fun _ => chart_residual ((x j).1.a.pos) (a (r.k j)))
  · refine tendsto_atTop_mono' _ ?_ hi.2
    exact (Host.loft_ae (r.leg.over i) x).mono fun _ hj => hj.1.le

end ArcRY.Passage
end OAI.NumberTheory.Langlands.ArithmeticShtukas
