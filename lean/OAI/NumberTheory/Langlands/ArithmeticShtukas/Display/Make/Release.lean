module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make.Signs
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make.PrepProof

/-!
The saturation license and conclusion of Display.Kit (over the restriction kit API).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make

open scoped Ac
open Cloud Wires

open Filter
open scoped Topology
variable [Serre.Available.{0}] [Brew]
variable {B : Cloud} [B.Central] {D : DiskChart} {P : Pod B D} {a : Band D}
variable {J : Type} {V : UFrame J} {S : Slots B D V}

variable {I : Type} {U : UFrame I}
local notation "bb" => fun _ : I => B
local notation "see" => U.pass bb

variable {X : (U.brew fun _ => B).N} {d : ℝ}

variable [ExtensionKit.{0,0}] [Blend] [U.CI]

variable (P a) in
def license : Slide.License B D :=
  fun X d v ε => ∃ f : Form P X d, f.spot = v ∧ Flat a f ε

def Panel.film (f : Panel P U X d) : Slide.Film D X d :=
  fun i => (f.cell i).spot

omit [Blend] [ExtensionKit] [U.CI] in
lemma Panel.licensed {v : Slide.Film D X d} (hv : Slide.Licensed (license P a) v) :
    ∃ f : Panel P U X d, f.Level a ∧ ∀ᶠ i in U.f, f.film i = v i := by
  obtain ⟨ε,t,h⟩ := hv
  have m (i : I) :
      ∃ f : Form P (see i X) d,
        license P a _ d (v i) (ε i) → f.spot = v i ∧ Flat a f (ε i) := by
    by_cases e : license P a _ d (v i) (ε i)
    · exact ⟨e.choose, fun _ => e.choose_spec⟩
    · exact ⟨Form.full .., fun k => (e k).elim⟩
  choose f hf using m
  exact ⟨⟨f⟩, Panel.level_iff.mpr ⟨_,t,h.mono fun i hi => (hf i hi).2⟩,
    h.mono fun i hi => (hf i hi).1⟩

namespace Aerie
variable (N : Aerie P a S)
local notation "R" => N.slide.rig U

local notation "gg" => fun _ : D.Pt => B
local notation "aa" => fun _ : I => a.g.brew gg

lemma rep {p : Sb ((R).actor.W.eval d X)} {f : Panel P U X d} (h : N.Plate p f)
    {v : Slide.Film D X d} (e : ∀ᶠ i in U.f, f.film i = v i) :
    N.slide.Represents p v where
  ep z := by
    refine (h.ep z).trans ?_
    exact U.bsub_congr_ae bb d X (q := fun i => v i (z i))
      (p := fun i => f.film i (z i)) (e.mono fun i hi => congrFun hi (z i))
  ambient := by
    refine h.ambient.trans ?_
    refine U.bsub_congr_ae aa d ((U.tint B a.g).F X)
      (p := fun i => (f.cell i).val (dew P a))
      (q := fun i => a.g.bsub gg d (a.g.bconst B (see i X)) (v i)) ?_
    filter_upwards [e] with i hi
    rw [← hi]
    exact (bsub_dew a _).symm

theorem saturated : N.slide.Saturated (license P a) where
  of_cut p := by
    obtain ⟨f,h⟩ := N.plate p
    obtain ⟨ε,t,e⟩ := Panel.level_iff.mp h.level
    exact ⟨f.film, N.rep h (.of_forall fun _ => rfl), ε, t,
      e.mono (fun i hi => ⟨f.cell i,rfl,hi⟩)⟩
  of_film v hv := by
    obtain ⟨f,k,e⟩ := Panel.licensed hv
    obtain ⟨p,h⟩ := (N.hall _).lift f
    exact ⟨p, N.rep ⟨k,h.symm⟩ e⟩

theorem slides : N.slide.Valid P where
  slots := N.valid
  holds U := (N.hall U).holds N.valid
  reindex := N.reindex
  cert _ := N.cert
  saturation := ⟨_, N.saturated⟩
  plays p := by
    obtain ⟨f,h⟩ := N.plate p
    refine ⟨fun i K z t ht => (f.cell i).val (Reed.pad N.valid ⟨z,t,ht⟩ K), ?_⟩
    intro _ _ _ r _ s
    exact (h.idx r).slot s

end Aerie

open Wires.Subsystem

theorem release [RestrictionKit.{0}] : Kit where
  exists_slide P S l a sep := by
    have p := prep_of_slots l sep
    let N : Aerie P a S := {
      valid := l
      hall := fun _ _ => (Hall.exists_hall l.law p sep).some
    }
    exact ⟨_, N.slides⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make
