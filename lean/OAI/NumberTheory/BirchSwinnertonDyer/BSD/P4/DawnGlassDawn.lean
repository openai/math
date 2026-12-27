module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Drape
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ModelEcho
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.BaseChange


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open Log P2 _root_.CategoryTheory CategoryTheory

universe u v w h

variable {R : Realization} [R.World]

abbrev Horizon.evalSt (H : Horizon.{u,v} R) (d : H.D) : Raw R.A ⥤ H.C d :=
  Functor.pi' R.eyes.eval ⋙ H.gate d

structure Dawn (H : Horizon.{u,v} R) where
  A : Type
  [ring : Ring A]
  plot : Plot A
  base : Set ℝ → Subring A
  change : PlotHom R.plot plot
  mem {s x} (hx : x ∈ R.live s) : change.f x ∈ base s
  eval (d : H.D) : Raw A ⥤ H.C d
  [additive (d : H.D) : (eval d).Additive]
  changeIso (d : H.D) : Raw.baseChange change.f ⋙ eval d ≅ H.evalSt d
  rank : Rank A
  faithful : H.size.Faithful
  measures : ({ toSizeSystem := H.size, eval := eval } : SensorSystem A H.C).Measures rank
  complete : Complete plot rank
  closed (s) : rank.Closed (base s)

namespace Dawn

attribute [instance] ring additive

variable {H : Horizon.{u,v} R} (X : Dawn H)
    {α β I : Type} (b : Budget α) (B : α → AxBlock ℝ I)

abbrev sys : SensorSystem X.A H.C := { toSizeSystem := H.size, eval := X.eval }

abbrev palette (i : α) := X.base (B i).s

abbrev XP := VP X.plot b (X.palette B)

abbrev alter : House R b B ⥤ X.XP b B :=
  X.change.vp fun _ _ => X.mem

abbrev sense : X.XP b B ⥤ H.Ent α :=
  X.sys.sense

omit [R.World] in
lemma sense_faithful : (X.sense b B).Faithful :=
  X.measures.sense_faithful

/-- Compatibility with ordinary observations after gating. -/
def optics :
    X.alter b B ⋙ X.sense b B ≅ House.observations R b B ⋙ H.narrow α :=
  NatIso.ofComponents
    (fun x => Pi.isoMk fun z => without_expected_type (X.changeIso z.2).app (x.raw z.1))
    (fun f => funext fun z => (X.changeIso z.2).hom.naturality (f.raw z.1))

/-- Compatibility with visible decay through ordinary sensing. -/
def square :
    X.alter b B ⋙ X.sense b B ≅ House.discern R b B ⋙ H.scrub b B :=
  X.optics b B ≪≫ Functor.isoWhiskerRight (House.compare R b B) (H.narrow α)

variable {c : Budget β} (q : β → α) (le : (b.comp q).Le c)

abbrev pull : X.XP b B ⥤ X.XP c (fun i => B (q i)) :=
  VP.reparam q le

def pullSense :
    X.pull b B q le ⋙ X.sense c (fun i => B (q i)) ≅ X.sense b B ⋙ SensorPi.pull q :=
  Iso.refl _

variable {b B} {x y : Seen R b B} {f : x ⟶ y}
    {u : Rig (saw R b B) x} {v : Rig (saw R b B) y}

def tint (u : Rig (saw R b B) x) (hu : u.Represented) :
    Rig (X.sense b B) ((H.scrub b B).obj x) :=
  (u.extract hu).push (X.square b B)

lemma tint_lift (hu : u.Represented) (hv : v.Represented) (h : u.Lift v f) :
    (X.tint u hu).Lift (X.tint v hv) ((H.scrub b B).map f) :=
  ((Rig.lift_extract_iff hu hv).mpr h).push _

lemma tint_lsm (hu : u.Represented) (hv : v.Represented) (h : u.LSM v f) :
    (X.tint u hu).LSM (X.tint v hv) ((H.scrub b B).map f) :=
  ((Rig.lsm_extract_iff hu hv).mpr h).push _

lemma tint_lse (hu : u.Represented) (hv : v.Represented) (h : u.LSE v f) :
    (X.tint u hu).LSE (X.tint v hv) ((H.scrub b B).map f) :=
  ((Rig.lse_extract_iff hu hv).mpr h).push _

private def pullDiscern (p : Rig (House.discern R b B) x) :
    Rig (House.discern R c (fun i => B (q i))) ((Seen.pull c q).obj x) :=
  ⟨(House.pull B q le).obj p.rep, (Seen.pull c q).mapIso p.iso⟩

private lemma pullDiscern_push (p : Rig (House.discern R b B) x) :
    (p.push (X.square b B)).push (X.pullSense b B q le) =
      (pullDiscern q le p).push (X.square c (fun i => B (q i))) := by
  unfold Rig.push
  refine congrArg (fun i => Rig.mk _ i) ?_
  exact Iso.refl_trans _

lemma tint_pull (hu : u.Represented) :
    ((X.tint u hu).push (X.pullSense b B q le)).LIso
      (X.tint (u.pull q le) (hu.pull q le)) (.refl _) := by
  have h := (Rig.lIso_extract hu).pull q le
  rw [Functor.mapIso_refl] at h
  have h := h.trans (Rig.lIso_extract (hu.pull q le)).symm
  have e : (pullDiscern q le (u.extract hu)).LIso
      ((u.pull q le).extract (hu.pull q le)) (.refl _) := by
    apply Rig.lIso_post_iff.mp
    simp at h
    exact h
  have e := e.push (X.square ..)
  rw [Functor.mapIso_refl, ← X.pullDiscern_push] at e
  exact e

section

variable (b) (C : α × ℕ → AxBlock ℝ I)

abbrev blur : X.XP b.bump C ⥤ H.Dias b :=
  X.sense b.bump C ⋙ H.fogQ b

variable {b C}

abbrev muted {x} (u : Rig (saw R b.bump C) x) (hu : u.Represented) :
    Rig (X.blur b C) ((H.haze b C).obj x) :=
  (X.tint u hu).after (H.fogQ b)

end

section

variable {S : Drapery.{u,v,w,h} R}

def Fits (X : Dawn S.toHorizon) : Prop :=
  ∀ {α I} {b : Budget α} {C : α × ℕ → AxBlock ℝ I} {x y}
    {u : Rig (saw R b.bump C) x} {v : Rig (saw R b.bump C) y}
    (hu : u.Represented) (hv : v.Represented)
    {f : (S.haze b C).obj x ⟶ (S.haze b C).obj y},
    (S.hazy u).Lift (S.hazy v) f →
    (X.muted u hu).Lift (X.muted v hv) f

end
end Dawn
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
