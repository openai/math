module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold.Secure
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold.Hover.Floats.Hanging
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Fleets
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.LandTurn
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Visit.OK.Bank
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Coil.Hue
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.ClockBasic

/-!
# Year geometry
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open _root_.Filter _root_.Topology LatticeModifications FieldSetup

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I : Type} {U : UFrame I} {x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I}

namespace Dawnfold.Hover
variable {p : Nat.Primes} {l : g.setup.Scope p} {f : Supply.Face}

structure Navigable (v : Hover l I) (U : UFrame I) (x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I)
    (m : g.setup.Maple Unit) : Prop extends v.Seaworthy U x.shape where
  ok : m.OK
  unit : v.rig.x = 1
  pressure : ∀ᶠ i in U.f, m.Barometer v.rig i x.shape (x.colors i) (v.base i)

private lemma seaworthy {v : Hover l I} (h : v.Glides U f)
    (fit : Terrain.Fitting U f v.base) (div : (v.rig.nest.cue v.mist).Divided) :
    v.Seaworthy U f :=
  ⟨h, fit, fun leg => {
    legal := ⟨fun _ _ => h.legal,fun _ _ => h.standard,leg.chamber⟩
    openQ _ _ := h.legal.orders
    dividedQ _ _ := div
  }⟩

end Dawnfold.Hover

open Dawnfold

namespace LongVisit

variable (v : LongVisit g K I) (x) (l : g.setup.Scope v.d.p)

lemma floats_hover (i) : (v.hover x l).Floats i where
  near _ := rfl
  replay a := by cases a <;> rfl


variable {v x}

lemma Swing.navigable (h : v.Swing U x) (hl : l.theta = g.frob v.d.F) :
    (v.hover x l).Navigable U x (g.maple g.d.hi Unit) := by
  have fit : Terrain.Fitting U x.shape (v.hover x l).base :=
    Config.plainLag_fitting l h.nonneg h.all
  have glide : (v.hover x l).Glides U x.shape := {
    floats := .of_forall fun i => floats_hover ..
    climate := fit.safe.limit
    concord := (g.slot_ordinary l).concord _
    legal := g.slot_legal l _
    standard := g.lids_standard l _
    ready := g.slotNest_ready l
    halo := g.slotNest_halo l
  }
  refine ⟨Hover.seaworthy glide fit (.inl (g.slot_ordinary l)),
    g.maple_ok _ _ g.d.goodHist_hi, rfl, ?_⟩
  have range : ∀ᶠ i in U.f, ∀ c ∈ x.shape,
      g.d.Range g.clock v.d.P (((v.hover x l).base i).colors c) :=
    (eventually_all_finite x.shape.finite_toSet).mpr fun c hc => (h.all _ hc).range
  filter_upwards [fit.fits,range,h.turned l hl] with i fi ri it
  refine ⟨g.drive_reads l _ _ i (congrFun it),fi.legal.chamber,?_,?_⟩
  · intro c hc
    rw [Maple.shear_fold _ _ _ _ rfl (v.fold i) rfl]
    rfl
  · intro c hc
    apply Ledger.trimmed_of_shift _ (-(v.fold i).lag v.d.p)
    · rintro (a|a) ha
      · simp [fold,g.d.lag_highFold]
      · contradiction
    · exact (ri c hc).regular.pos

end LongVisit

lemma Config.Shield.divided {J : g.d.Leg → Bool} {f r : Fold g.d.Leg}
    (h : g.Shield J f r) {p : Nat.Primes} (l : g.setup.Scope p) :
    ((g.nest l J f r).cue (g.mist p J f)).Divided := by
  obtain rfl | ⟨-,w,i,j,s,left,right,ne,hi,hj⟩ := h
  · exact .inl rfl
  refine .inr ⟨i,j,⟨w,s,left,right⟩,?_⟩
  change ‖((g.mist p J f) _).α.coeff 0‖ ≠ ‖((g.mist p J f) _).α.coeff 0‖
  rw [Config.mist,g.tones_inl,g.tones_inl]
  simp only [Fold.limiting,hi,hj]
  exact fun e => ne ((Coil.hue_anti p).injective e)

namespace Visit
variable {v : Visit g K} (l : g.setup.Scope v.d.p) {J : g.d.Leg → Bool}

lemma OK.navigable (ok : v.OK)
    (j : g.d.Ready J) (s : g.Shield J v.l v.r)
    (colors : ∀ c ∈ x.shape, ∃ z, (∀ a, 0 < z a) ∧ v.Fits z ∧
      ∀ᶠ i in U.f, x.colors i c = z) :
    (v.hover x l J).Navigable U x (g.maple J Unit) := by
  choose! z pos fits limits using colors
  have fit : Terrain.Fitting U x.shape (v.hover x l J).base :=
    ok.fitting l rfl fits limits
  have glide : (v.hover x l J).Glides U x.shape := {
    floats := .of_forall fun _ => ⟨fun _ => rfl,fun _ => rfl⟩
    climate := fit.safe.limit
    concord := s.concord
    legal := g.nest_legal l J _ _ s
    standard := g.tones_standard l _ _
    ready := g.nest_ready l J _ _ j.good
    halo := g.nest_halo l J _ _ j ok.left
  }
  refine ⟨Hover.seaworthy glide fit (s.divided l),
    g.maple_ok _ _ j.good,rfl,?_⟩
  filter_upwards [fit.fits,(eventually_all_finite x.shape.finite_toSet).mpr limits]
    with i hi eq
  refine ⟨g.rig_reads l _ _ _ _ i,hi.legal.chamber,?_,?_⟩
  · intro c _
    rw [Maple.shear_fold _ _ _ _ rfl v.l rfl]
    rfl
  · intro c h
    rw [eq c h]
    exact fun a _ => le_trans (by norm_num [shutter]) (pos c h _).le

end Visit
end OAI.NumberTheory.Langlands.ArithmeticShtukas

