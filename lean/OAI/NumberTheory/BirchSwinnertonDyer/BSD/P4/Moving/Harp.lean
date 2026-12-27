module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Active.Beam.Passing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.TestFocus
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.HighOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Sep
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Restr
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PuffDye

/-!
# Bead tuning

We calibrate integral motions of the bead box slots to the sensors.
The positive letter needs cutoff adjustment after moving: ascent to
the later cutoff is an integral isomorphism on this slot, so we can
postcompose with its inverse. This has the expected effect on jets.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Moving

open P2 P3 SharedCat Log _root_.CategoryTheory CategoryTheory
open Mask.Test Bead Active

variable {C : Context} {i : C.model.axes}
  {U : C.R.sat.C} {A : Finset ℝ} {t : Mask.Test C.R A U}
  {s s' : Spec}



variable {w w' : Wrd Unit}

section

variable (C)
abbrev list (s : Spec) := [hubCut C s]
abbrev word (w : Wrd Unit) : Word (hub C) := fun _ => w
abbrev root : (hub C).T := LegTwist.base (hub C).ref

lemma slot (w : Wrd Unit) (s : Spec) :
    (hub C).station.Slot (list C s) (word C w) :=
  tray_solid C s w _

end

section

variable (i)

abbrev watch (b : Power) := sensor (hub C) i b
abbrev keys (b : Power) (s : Spec) := sl (hub C) i b (list C s)
abbrev zero (b : Power) := tw (hub C) i b (root C)

lemma keys_eq (b : Power) (s : Spec) : keys i b s = cuts b.p () s := by
  let d : (s.on C i).Day := ⟨b.p,b.n⟩
  refine (d.cuts_leg 1).trans ?_
  simp [cuts,band,Spec.edge]

lemma moored (b : Power) (s : Spec) :
    (watch i b).Moored (keys i b s) () :=
  let d : (s.on C i).Day := ⟨b.p,b.n⟩
  d.moored 1

variable (U)

abbrev seat (w : Wrd Unit) (s : Spec) :=
  deck i U (word C w) (list C s) (root C)

abbrev tuner (b : Power) (w : Wrd Unit) (s : Spec) :=
  (Fr U (watch i b)).obj ((Γ ((watch i b).slot w (keys i b s))).obj (zero i b))

abbrev chord (b : Power) (w : Wrd Unit) (s : Spec) :
    Link (drop U b) (seat i U w s) (tuner i U b w s) :=
  antenna (W := hub C) i U b (slot C w s) (root C)

end

variable (b : Power)

abbrev tap (f : seat i U w s ⟶ seat i U w' s') :=
  (chord i U b w s).send (chord i U b w' s') f

lemma tap_comp {w'' s''} (f : seat i U w s ⟶ seat i U w' s')
    (g : seat i U w' s' ⟶ seat i U w'' s'') :
    tap b (f ≫ g) = tap b f ≫ tap b g :=
  (Link.reads ..).unique ((Link.reads ..).comp (Link.reads ..))

abbrev icon (L : Letter) (c : ℝ) : Wrd Unit := .ins L () c

/-- Allow the plus cutoff to be increased. -/
structure Wing (s : Spec) (c : ℝ) : Prop where
  lt : s.hi < c
  octave : c ≤ s.lo + Real.log 2

namespace Wing

variable {c : ℝ} (h : Wing s c)

theorem after : Wing s c → After s c :=
  fun a => ⟨a.lt.le,a.octave⟩

def extra : Spec :=
  ⟨s.hi,c,h.lt,h.octave.trans (add_le_add_left s.lt.le _)⟩

open QSlot
variable (C)

/-- Multiplication by the adjoining leg on the leg slot.
Use integral separation within one octave. -/
private lemma leg_iso (w : Wrd Unit) (n : ℕ) (d) :
    IsIso (inc ((hub C).station.slot (word C w) (list C s)) (hubCut C h.extra n) d) := by
  have u := s.lt.le
  have v := h.lt.le
  have e := h.octave
  have f := (hub C).sep_clear (hub_bounded C) (hub_valid C w) ()
    ((hub C).beadFibre (hub_light C) s)
    ((hub C).beadFibre (hub_light C) h.extra n) (by
      intro _ t
      change ((1:ℕ) • Leg.band s.lo s.hi) t = 0 ∨ (n • Leg.band s.hi c) t = 0
      rw [one_smul,Leg.nsmul_apply,Leg.band_apply_of_le u,Leg.band_apply_of_le v]
      grind [smul_zero])
    (fun _ => ⟨s.lo, fun t p => by
      change ((1:ℕ) • Leg.band s.lo s.hi) t = 0 ∧ (n • Leg.band s.hi c) t = 0
      rw [one_smul,Leg.nsmul_apply,Leg.band_apply_of_le u,Leg.band_apply_of_le v]
      rw [Set.mem_Ico] at p
      grind [smul_zero]⟩)
  exact @NatIso.isIso_app_of_isIso _ _ _ _ _ _ _ f d

variable (V : Primary)

private abbrev lever (_h : Wing s c) := WOp.cutoff (.plus V) () s.hi c

private lemma has :
    (hub C).station.Has [] 0
      (x := word C (icon (.plus V) s.hi)) (y := word C (icon (.plus V) c))
      (fun _ => h.lever V) :=
  ((hub C).bead_works_cutoff (hub_light C) () h.extra V).has

private abbrev motor :
    Sat ((hub C).station.slot (word C (icon (.plus V) s.hi)) (list C s))
      ((hub C).station.slot (word C (icon (.plus V) c)) (list C s)) 0 :=
  (hub C).station.eval (list C s) 0 (fun _ => h.lever V)

private lemma motor_iso (d) : IsIso ((h.motor C V).app d d (add_zero _).le) := by
  have k := ((hub C).beadAscSat_inverted_high (hub_light C) () h.extra V).qslot (list C s)
  have e : k.cost = hubCut C h.extra V.height := by
    apply Subtype.ext
    change 0 + V.height • (hubCut C h.extra).val = _
    unfold hubCut
    rw [zero_add,WX.coe_beadCut_one,WX.coe_beadCut,map_nsmul,map_nsmul]
  rw [motor,← (h.has C V).evalX_qslot (slot ..) (slot ..)]
  refine k.iso_app _ (add_zero _).ge ?_ ?_
  · rw [e]
    intro t
    have := h.leg_iso C (icon (.plus V) s.hi) V.height t
    change Mono (inc ((hub C).station.slot (word C (icon (.plus V) s.hi)) (list C s))
      (hubCut C h.extra V.height) t)
    infer_instance
  · rw [e]
    exact h.leg_iso C (icon (.plus V) c) V.height d

variable {C}
variable (i)

private abbrev speed :
    (watch i b).slot (icon (.plus V) s.hi) (keys i b s) ⟶
      (watch i b).slot (icon (.plus V) c) (keys i b s) :=
  (((h.lever V).eval (watch i b) (keys i b s)).relax (by simp [lever]; exact le_of_eq (map_zero _))).nat

private lemma tint : (watch i b).Tints () (h.speed i b V) (Brume.asc b.p V s.hi c) :=
  let k := ((h.has C V).admits (Active.s (hub C) i b)).ready
  ((watch i b).dyed_dew (axes ..) (axes ..) (Brume.dew_asc _ V h.lt.le ())).coeff _ k

variable (U)

private abbrev turn :
    seat i U (icon (.plus V) s.hi) s ⟶ seat i U (icon (.plus V) c) s :=
  (Active.Filter (hub C) U i).map
    ((h.motor C V).Γ.app (root C) (root C) (add_zero _).le)

private lemma turn_iso : IsIso (h.turn i U V) :=
  have := h.motor_iso C V (root C)
  ((sections _ _) ⋙ Active.Filter (hub C) U i).map_isIso
    ((h.motor C V).app _ _ (add_zero _).le)

private lemma tap_turn :
    tap b (h.turn i U V) =
      (Fr U (watch i b)).map ((Γmap (h.speed i b V)).app (zero i b)) :=
  (Link.reads ..).unique <| (radio (hub C) i U b).atSec_rel _ _
    (((h.has C V).qslot (slot ..) (slot ..)).rel (Active.s (hub C) i b))
    _ _ (add_zero _).le

end Wing

section
variable {R : Realization} [R.World] {p : Nat.Primes}
  (S : Sense R p Unit)
  {ps : List (Cut (STw p Unit))}
  (m : S.Moored ps ())

abbrev keyRow (L : Letter) (d : ℝ) (u : L.ι → Brume p) :
    S.slot (icon L d) ps ⟶ S.slot 1 ps :=
  S.waft (icon L d) none (axes ..) m u

private lemma asc_key (V : Primary) {c : ℝ} (h : Wing s c)
    (e : ps = cuts p () s)
    {l : Module.Dual ℚ_[p] (V.dR p)}
    {u} (hu : Vapor.RepRow V s.lo s.hi 1 s.hi l u)
    {f : S.slot (icon (.plus V) s.hi) ps ⟶ S.slot (icon (.plus V) c) ps}
    (tint : S.Tints () f (Brume.asc p V s.hi c)) :
    f ≫ keyRow S m (.plus V) c u = keyRow S m (.plus V) s.hi u := by
  subst ps
  exact asc_waft hu h.after tint

end

abbrev strike (i : C.model.axes) (U : C.R.sat.C) (b : Power)
    (s : Spec) (L : Letter) (d : ℝ) (u : L.ι → Brume b.p) :
    tuner i U b (icon L d) s ⟶ tuner i U b 1 s :=
  (Fr U (watch i b)).map
    ((Γmap (keyRow (watch i b) (moored i b s) L d u)).app (zero i b))

theorem Wing.lower {V : Primary} {d : ℝ} (h : Wing s d)
    (f : seat i U w s' ⟶ seat i U (icon (.plus V) d) s) :
    ∃ g : seat i U w s' ⟶ seat i U (icon (.plus V) s.hi) s,
      ∀ b : Power, ∀ {l u}, Vapor.RepRow (p := b.p) V s.lo s.hi 1 s.hi l u →
        tap b g ≫ strike i U b s (.plus V) s.hi u =
          tap b f ≫ strike i U b s (.plus V) d u := by
  have := h.turn_iso i U V
  obtain ⟨g,rfl⟩ : ∃ g, g ≫ h.turn i U V = f := ⟨f ≫ inv (h.turn i U V), by simp⟩
  refine ⟨g,fun b _ u hu => ?_⟩
  rw [tap_comp,Category.assoc,h.tap_turn]
  congr 1
  have p := asc_key (watch i b) (moored i b s) V h (keys_eq ..) hu (h.tint i b V)
  rw [strike,strike,← p,Γmap_comp,NatTrans.comp_app,Functor.map_comp]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Moving
