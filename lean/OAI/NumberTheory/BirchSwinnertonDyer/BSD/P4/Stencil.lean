module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Align
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Virtual

/-!
# Temporary strict gauges

We say a family of cells is *tintable* if gauges can be chosen
(over the prescribed support) so captures by stable boxes are strict,
at this budget and after any budget-raising reindexing.

Enough locally on the family to exhibit a master capture in a window
of the tight axes and support. There, calibrate once. Transport
strictness by address alignment (see [Align](WX/Align.lean)).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open Log _root_.CategoryTheory CategoryTheory P2

variable {C : Context} {I J : Type}

/-- Temporary good gauges. -/
structure Dress.Tint (b : Budget I) (D : I → Dress C) : Prop where
  valid (i) : (D i).Valid
  strict {W : WX C} (r : W.α → I) (le : (b.comp r).LinLe W.b)
    {x : W.Box} (z : x.Holding) (h : x.Captures (D ∘ r)) : h.Strict

namespace Dress.Tint

variable {b : Budget I} {D : I → Dress C}

lemma reindex (h : Tint b D) (r : J → I) {b' : Budget J} (le : (b.comp r).LinLe b') :
    Tint b' (D ∘ r) :=
  ⟨fun _ => h.valid _,fun s e _ z k => h.strict (r ∘ s) (le.then e) z k⟩

lemma comp (h : Tint b D) (r : J → I) : Tint (b.comp r) (D ∘ r) :=
  h.reindex r .rfl

lemma locally (p : Locally (fun r => Tint (b.comp r) (D ∘ r))) : Tint b D where
  valid i := by
    obtain ⟨_, _, _, h⟩ := p.on_fibers
    exact (h _).valid ⟨i,rfl⟩
  strict {W} r le {x} z h := h.strict_locally ((p.reindex r).mono (by
    intro J _ t d
    have le' : ((b.comp (r ∘ t)).comp id).LinLe (W.subwindow t).b := le.comp t
    exact ⟨_,(W.substep t).match_box _,z t,d.strict (W:=W.subwindow t) id le' (z.sub t) (h.step ((W.substep t).match_box _) (z t))⟩))

end Dress.Tint

/-- There exist gauges, over the given support, good at this budget and
after every budget increase. -/
def TCell.Tintable (C : Context) (b : Budget I) (A : I → TCell) (s : I → Set ℝ) : Prop :=
  ∃ g : ∀ i, Gauge ((A i).raw C (s i)), Dress.Tint b (fun i => ⟨A i,s i,g i⟩)

namespace TCell.Tintable

variable {b : Budget I} {A : I → TCell} {s : I → Set ℝ}

lemma locally (p : Locally (fun r => Tintable C (b.comp r) (A ∘ r) (s ∘ r))) :
    Tintable C b A s := by
  obtain ⟨K, _, f, h⟩ := p.on_fibers
  choose g d using h
  refine ⟨fun i => g _ ⟨i,rfl⟩, Dress.Tint.locally ((Locally.cases f).mono ?_)⟩
  rintro J _ r ⟨k,e⟩
  have p := (d k).comp (fun j => ⟨r j,e j⟩)
  apply (congrArg (Dress.Tint (b.comp r)) _).mp p
  funext j
  obtain rfl := e j
  rfl

end TCell.Tintable

private lemma concrete {R : Type*} [Ring R] {L : Plot R} {b : Budget I} {S : I → Subring R}
    {X : Obj (VP L b S)} (h : (reps _).essImage X) :
    ∃ v : VP L b S, Nonempty (RepBy X v) ∧ v.IsConcrete := by
  obtain ⟨v,⟨r⟩⟩ := RepBy.exists_repBy h
  let t := L.trivialization b S
  exact ⟨_,⟨r.post (t.forget.objObjPreimageIso v).symm⟩,t.isConcrete _⟩

namespace WX.Box

variable {W : WX C} {x : W.Box}

lemma Captures.tint {D : W.α → Dress C}
    (h : x.Captures D) (q : h.Strict)
    (range : ∀ i, W.range i = (D i).support)
    (support : ∀ i, W.support i = C.model.spread (D i).support) :
    Dress.Tint W.b D where
  valid i := (h.sees i).valid
  strict {V} _ le _ z k :=
    h.strict_of_enlarge k q z
      (fun i => (range _).le.trans (k.sees i).subset)
      (fun i => (support _).le.trans (V.spread_subset _ (k.sees i).subset))
      le

lemma Recognizes.tintable {A : W.α → TCell} {s : W.α → Set ℝ}
    (h : x.Recognizes A s) (range : ∀ i, W.range i = s i) :
    TCell.Tintable C W.b A s := by
  obtain ⟨_,⟨r⟩,c⟩ := concrete h.sound.repr
  exact ⟨_,(h.captures r).tint
    ((h.captures r).strict_of_calibrated (h.calibrated r) c) range h.support⟩

end WX.Box

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
