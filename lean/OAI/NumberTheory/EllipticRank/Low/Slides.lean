module
public import OAI.NumberTheory.EllipticRank.Low.Playbill
public import OAI.NumberTheory.RankCircuits.NSA.Select

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

attribute [local instance] topSmall

variable {r : Reel} {h : Hall r} {a b c : r.sig.Wire}
open Obj Cable

variable {t : Tune r.G r.L}

variable {p : Playbill h t}
variable {U : Film h a} {u : Slide p a}

namespace Slide

def bot (p : Playbill h t) (a : r.sig.Wire) : Slide p a := p.cast ⊥ p.bot

@[legal] theorem legal_bot : Legal (Slide.bot p) := by unfold bot; legal

theorem plays_bot : Plays ⊥ (bot p a) := p.plays ..

def image (u : Slide p a) (f : r.sig.Arr a b) : Slide p b :=
  p.cast (u.out.image f) (p.image f u.out_ok)

def ker (u : Slide p a) (f : r.sig.Arr a b) : Slide p a :=
  p.cast (u.out.ker f) (p.ker f u.out_ok)

def prod (u : Slide p a) (v : Slide p b) : Slide p (Knobs.prod a b) :=
  p.cast (u.out.prod v.out) (p.prod u.out_ok v.out_ok)

variable [Sized h t]

theorem plays_image (e : Plays U u) (f : r.sig.Arr a b) :
    Plays (U.image f) (image u f) :=
  (p.plays ..).of_same ((u.play.same e).image f)

theorem plays_ker (e : Plays U u) (f : r.sig.Arr a b) :
    Plays (U.ker f) (ker u f) :=
  (p.plays ..).of_same ((u.play.same e).ker f)

theorem plays_prod (e : Plays U u) {V : Film h b} {v : Slide p b} (k : Plays V v) :
    Plays (U.prod V) (prod u v) :=
  (p.plays ..).of_same ((u.play.same e).prod (v.play.same k))

@[legal] theorem legal_image :
    Legal (fun a b (u : Slide p a) (f : r.sig.Arr a b) => u.image f) := by
  legal_intro P a ha b hb u hu f hf
  obtain ⟨U,hU,e⟩ := Plays.plot.mp hu
  exact Plays.plot.mpr ⟨fun i => (U i).image (f i), by legal, fun i => plays_image (e i) _⟩

@[legal] theorem legal_ker :
    Legal (fun a b (u : Slide p a) (f : r.sig.Arr a b) => u.ker f) := by
  legal_intro P a ha b hb u hu f hf
  obtain ⟨U,hU,e⟩ := Plays.plot.mp hu
  exact Plays.plot.mpr ⟨fun i => (U i).ker (f i), by legal, fun i => plays_ker (e i) _⟩

@[legal] theorem legal_prod :
    Legal (fun a b (u : Slide p a) (v : Slide p b) => u.prod v) := by
  legal_intro P a ha b hb u hu v hv
  obtain ⟨U,hU,e⟩ := Plays.plot.mp hu
  obtain ⟨V,hV,k⟩ := Plays.plot.mp hv
  exact Plays.plot.mpr ⟨fun i => (U i).prod (V i), by legal, fun i => plays_prod (e i) (k i)⟩

section Pi
variable {I : NSA.Obj.{0}} [r.L.Small I] {A : I → r.sig.Wire}

theorem get_pi (u : ∀ i, Slide p (A i)) :
    ∃ v : Slide p (Knobs.pi A), Legal A → ∀ U : ∀ i, Film h (A i),
      Legal U → (∀ i, Plays (U i) (u i)) → Plays (Film.pi U) v := by
  by_cases k : Legal A ∧ Legal u
  · obtain ⟨hA,hu⟩ := k
    obtain ⟨V,hV,f⟩ := Plays.legal.mp hu
    exact ⟨p.cast _ (p.pi hA hV (fun i => (f i).ok)),fun _ U hU e =>
      (p.plays ..).of_same (Film.Same.pi hA hV hU (fun i => (f i).same (e i)))⟩
  · exact ⟨bot .., fun hA U hU e => (k ⟨hA,Plays.legal.mpr ⟨U,hU,e⟩⟩).elim⟩

def pi (u : ∀ i, Slide p (A i)) : Slide p (Knobs.pi A) :=
  (get_pi u).choose

theorem plays_pi {u : ∀ i, Slide p (A i)} {U : ∀ i, Film h (A i)} (hA : Legal A)
    (hU : Legal U) (e : ∀ i, Plays (U i) (u i)) :
    Plays (Film.pi U) (pi u) :=
  (get_pi u).choose_spec hA U hU e

@[legal] theorem legal_pi : Legal (@pi r h t p _) := by
  legal_intro P I hI sm _sm A hA u hu
  obtain ⟨U,hU,e⟩ := select2 hI.asLegal (fun i j U => Plays U (u i j))
    (fun _ _ _ _ _ _ => Plays.legal.mp (by legal))
  have plotU := plot_iff_legal.mpr hU
  exact Plays.plot.mpr ⟨fun i => Film.pi (U i),by legal,
    fun i => plays_pi (hA.legal i) (plotU.legal i) (e i)⟩

end Pi
end Slide
