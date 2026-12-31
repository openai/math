module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Slipway

/-!
# Yearly soundings for the window
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
open Filter LatticeModifications
open scoped Ac

/-- Put event witnesses together. -/
lemma stitchAE {I : Type*} {α : I → Type*} [∀ i, Nonempty (α i)]
    {u : Filter I} {f : ∀ i, α i → Prop} (h : ∀ᶠ i in u, ∃ a, f i a) :
    ∃ a : ∀ i, α i, ∀ᶠ i in u, f i (a i) :=
  ⟨fun i => Classical.epsilon (f i), h.mono fun _ hi => Classical.epsilon_spec hi⟩

open PIT Supply Place
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {r : x.Forms t} {j : x.Season}
variable {D ι : Type}
variable {hp : m.Polished} {v : t.Valid}
open Timbral Vista

namespace Rise

open High
variable (rd : x.RawD s r) (z : x.Pose v)

namespace Season

/-- A sounding relation proposes individual gear cuts for a packet in one year.
These are raw actual subobjects, at the year lamp width. -/
abbrev Sounding (j : x.Season) (s : g.Shop) (r : x.Forms t) (D : Type) :=
  D → Bool → ∀ i (p : Pkt ((x.engine s r).N i) PIT.Grade),
    Sb ((j.lamp t i).eval (p.val ((x.engine s r).R i))) → Prop

namespace Sounding

abbrev flat : j.Sounding s r D :=
  fun _ b _ _ c => c = if b then ⊥ else ⊤

abbrev paid (T : D → Bool → Plate (M := x.engine s r) (j.lamp t)) :
    j.Sounding s r D :=
  fun y b i p c => ∃ u, (∀ a, (u a : Slip _ _).Valid (word (p.term a))) ∧
    c = (T y b).packet i p u

end Sounding

namespace Vase

variable (a : j.Vase s r U f D ι)

abbrev Drops (p : a.Cargo) :=
  ∀ i, Sb (PIT.glow (M := x.engine s r) (j.lamp t) p.box i)

/-- A choice is possible annually. Every AE choice yields the price. -/
structure Sound (d : j.Sounding s r D) : Prop where
  has {p : a.Cargo} (h : a.value p) (b) :
    ∀ᶠ i in U.f, ∃ c, d p.tag.yaw b i (p.box i) c
  exact {p : a.Cargo} (h : a.value p) {b} (c : a.Drops p) :
    (∀ᶠ i in U.f, d p.tag.yaw b i (p.box i) (c i)) →
    a.ridgeLine p b = (j.dome t U).plan.sub _ c

variable {a}

theorem sound_paid {T : a.office.Docket}
    (ha : a.taut) (e : a.office.Honest a.old.st a.head T) :
    a.Sound (Sounding.paid T) where
  has {p} h b :=
    (ha h).auth.mono fun _ hi => ⟨_,_,hi,rfl⟩
  exact {p} h {b} c hc := by
    have : ∀ i, Nonempty ((p.box i).idx → Slip _ i) :=
      fun i => ⟨Office.forms (x.engine s r) p.box i⟩
    obtain ⟨u, hu⟩ := stitchAE hc
    refine (e h b (r := u) (hu.mono fun _ hi => hi.1)).trans ?_
    exact ((j.dome t U).plan.sub_congr_ae _ (hu.mono fun _ hi => hi.2)).symm

theorem sound_flat
    (hi : ∀ p, a.value p → a.ridgeLine p false = ⊤)
    (lo : ∀ p, a.value p → a.ridgeLine p true = ⊥) :
    a.Sound Sounding.flat where
  has _ _ := .of_forall fun _ => ⟨_,rfl⟩
  exact {p} h {b} _ hc := by
    refine Eq.trans ?_ (((j.dome t U).plan.sub_congr_ae _ hc).symm)
    cases b
    · exact (hi _ h).trans ((j.dome t U).plan.sub_top _).symm
    · exact (lo _ h).trans ((j.dome t U).plan.sub_bot _).symm

end Vase
end Season

abbrev RawD.cost (rd : x.RawD s r) (j : x.Season) {i} (p : rd.pk i) :=
  Sb ((j.lamp t i).eval (p.val ((x.engine s r).R i)))

namespace Pose

abbrev column (z : x.Pose v) (j : x.Season) (rd : x.RawD s r)
    {i} (p : rd.pk i) :=
  ((z.halo i).armor.eye (j.level i)).eval (z.rawF i (rd.pier p))

abbrev stain (z : x.Pose v) (j : x.Season) (rd : x.RawD s r)
    {i} (p : rd.pk i) (c : rd.cost j p) : Sb (z.column j rd p) :=
  ((z.probe i).film (j.level i)).wash _ <|
    (rd.frame v (j.level i) p).pull c

end Pose

namespace Season.Vase

theorem Sound.rim {a : j.Vase s r U f D ι} {d : j.Sounding s r D} (s : a.Sound d)
    {p : a.Cargo} (h : a.value p) {b} (c : a.Drops p)
    (hc : ∀ᶠ i in U.f, d p.tag.yaw b i (p.box i) (c i)) :
    (a.viewSq rd z p).rim b =
      (z.dome j U).plan.sub _ fun i => z.stain j rd (p.box i) (c i) := by
  rw [a.view_rim]
  have e : a.ridgeLine p b = (j.dome t U).plan.sub
      (High.air (rd.quay p.box).wire (j.dome t U)) c :=
    s.exact h c hc
  erw [e, Depot.display, Depot.lift_sub, Bulk.Rinse.down_sub]
  apply ULPlan.sub_congr
  intro i
  exact congrArg (((z.probe i).film (j.level i)).wash _) ((rd.quay_fits v j.level p.box i).pull (c i)).symm

end Season.Vase
end Rise
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
