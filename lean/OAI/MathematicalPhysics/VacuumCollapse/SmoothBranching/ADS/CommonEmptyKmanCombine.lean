module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanAPI

/-!
# Multi-argument composition conveniences

Reflecting proof. `comp₂` etc. work on curried functions.
In particular this can help performance in using sphere operations:
the conclusions are already free of product projections and uncurrying,
which can make definitional equality checks cheaper.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

public section

open ZoomCalc

variable {X A B C D Y R S T U V W : Type} [Reps X R] [Reps A S] [Reps B T]
  [Reps C U] [Reps D V] [Reps Y W] {s : Set X} {u : Set A} {v : Set B}

namespace ZoomCalc.LiftsOn

theorem comp₂ {f : A → B → Y} {t : Set (A × B)} (hf : LiftsOn (fun p => f p.1 p.2) t)
    {a : X → A} {b : X → B} (ha : LiftsOn a s) (hb : LiftsOn b s)
    (hm : Set.MapsTo (fun x => (a x, b x)) s t) :
    LiftsOn (fun x => f (a x) (b x)) s :=
  hf.comp (ha.pair hb) hm

theorem comp₂_univ {f : A → B → Y} (hf : Lifts (fun p : A × B => f p.1 p.2))
    {a : X → A} {b : X → B} (ha : LiftsOn a s) (hb : LiftsOn b s) :
    LiftsOn (fun x => f (a x) (b x)) s :=
  hf.comp₂ ha hb (Set.mapsTo_univ ..)

theorem comp₃ {f : A → B → C → Y} {t : Set (A × B × C)}
    (hf : LiftsOn (fun p => f p.1 p.2.1 p.2.2) t)
    {a : X → A} {b : X → B} {c : X → C}
    (ha : LiftsOn a s) (hb : LiftsOn b s) (hc : LiftsOn c s)
    (hm : Set.MapsTo (fun x => (a x, b x, c x)) s t) :
    LiftsOn (fun x => f (a x) (b x) (c x)) s :=
  hf.comp (ha.pair (hb.pair hc)) hm

theorem comp₄ {f : A → B → C → D → Y} {t : Set (A × B × C × D)}
    (hf : LiftsOn (fun p => f p.1 p.2.1 p.2.2.1 p.2.2.2) t)
    {a : X → A} {b : X → B} {c : X → C} {d : X → D}
    (ha : LiftsOn a s) (hb : LiftsOn b s) (hc : LiftsOn c s) (hd : LiftsOn d s)
    (hm : Set.MapsTo (fun x => (a x, b x, c x, d x)) s t) :
    LiftsOn (fun x => f (a x) (b x) (c x) (d x)) s :=
  hf.comp (ha.pair (hb.pair (hc.pair hd))) hm

theorem fixLeft {f : A → B → Y} (hf : LiftsOn (fun p => f p.1 p.2) (u ×ˢ v))
    {a} (ha : a ∈ u) : LiftsOn (f a) v :=
  hf.comp₂ (.const _) .id fun _ hb => ⟨ha, hb⟩

theorem fixRight {f : A → B → Y} (hf : LiftsOn (fun p => f p.1 p.2) (u ×ˢ v))
    {b} (hb : b ∈ v) : LiftsOn (fun a => f a b) u :=
  hf.comp₂ .id (.const _) fun _ ha => ⟨ha, hb⟩

theorem left {f : A → Y} (hf : LiftsOn f u) : LiftsOn (fun p => f p.1) (u ×ˢ v) :=
  hf.comp LiftsOn.id.fst fun _ h => h.1

theorem right {f : B → Y} (hf : LiftsOn f v) : LiftsOn (fun p => f p.2) (u ×ˢ v) :=
  hf.comp LiftsOn.id.snd fun _ h => h.2

end ZoomCalc.LiftsOn

namespace TightZ

variable [Zoom] [Arcs X] [Arcs A] [Arcs B] [Arcs Y] [KClose X] [KClose A] [KClose B] [KClose Y]

theorem comp₂ {f : A → B → Y} {t : Set (A × B)} (hf : TightZ (fun p => f p.1 p.2) t)
    {a : X → A} {b : X → B} (ha : TightZ a s) (hb : TightZ b s)
    (hm : Set.MapsTo (fun x => (a x, b x)) s t) :
    TightZ (fun x => f (a x) (b x)) s :=
  hf.comp (ha.pair hb) hm

theorem comp₂_univ {f : A → B → Y} (hf : TightZ (fun p : A × B => f p.1 p.2))
    {a : X → A} {b : X → B} (ha : TightZ a s) (hb : TightZ b s) :
    TightZ (fun x => f (a x) (b x)) s :=
  hf.comp₂ ha hb (Set.mapsTo_univ ..)

end TightZ

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
