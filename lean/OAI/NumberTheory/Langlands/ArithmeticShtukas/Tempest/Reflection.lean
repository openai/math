module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Flare

/-!
# Seeing two paths at once

* On any flare path, an expansion script gives a literal output coordinate.
* Along replay then flare, the same coordinate works given the same
  speakers, using the **earlier** angle of replay. We identify through
  the projection from doubled wires in the expansion.

This is the raw compatibility needed for reader triangles. Works without
assuming a forecast for the composite path; only the second leg needs
forecasts. No ultrafilter reindexing comparisons are needed here.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest
open Filter Diagonal
open scoped Ac

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew]
  {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}} {G H : Stock K S}
  {s : Stage σ S} {g : Sky s G H} {t : Tie G H}
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {A : Cloud} {F : TFun K A.N}

section
variable (g : Sky s G H)
    {d : ℝ} (hd : 0 < d) (U : UFrame I) (ζ : I → s.I)
    (p : I → Speaker G A F) {w : I → ℝ} (hw : ∀ i, 0 < w i)

structure Aglow : Prop where
  valid : (flare g hd U ζ p hw).gust.Valid U
  back {X} {a : Sb (s.D.W.eval d (s.root X))} {x : s.I → Sb (G.F X)} :
    g.exp.ex.Echoes a (fun i => g.w.cut d (x i)) →
    (flare g hd U ζ p hw).Line (X := X) a (fun i => (p i).call (hw i) (x (ζ i)))

end

def blot (g : Sky s G H) (d : ℝ) {X} (p : Sb (G.F (bip X X))) :
    Sb (s.D.W.eval d (s.root X)) :=
  ((s.D.W.eval d).map (s.root.map bip.snd)).push (g.w.cut d p)

section

variable {d : ℝ} {hd : 0 < d} {ζ : I → s.I}
    {p : I → Speaker G A F} {w : I → ℝ} {hw : ∀ i, 0 < w i}

theorem Bulb.aglow
    {q : I → ℝ} {loc} {b : Bulb σ G p q loc}
    {ha : Tendsto ζ U.f s.U.f} {e}
    (on : b.On ha g e) (h : ∀ᶠ i in U.f, w i = q i * d) (hg : g.Laws t) :
    Aglow g hd U ζ p hw :=
  ⟨flare_valid on h hg, flare_back on h hg⟩

variable (good : Aglow g hd U ζ p hw)

theorem flare_rel_iff {X} {a y} :
    (flare g hd U ζ p hw).Line (X := X) a y ↔
      (flare g hd U ζ p hw).gust.rel (X := s.root X) a y := by
  exact iff_of_eq (congrArg ((flare ..).gust.rel a) (funext fun i =>
    (radio A (hw i)).sys.pre_aid _))

include good

theorem Aglow.cut (hg : g.Laws t) {X} (x : Sb (G.F X)) :
    (flare g hd U ζ p hw).Line (X := X) (g.w.cut d x) (fun i => (p i).call (hw i) x) :=
  good.back (x := fun _ => x) (hg.expand_cut d x).symm

theorem Aglow.blot (hg : g.Laws t) {X} (x : Sb (G.F (bip X X))) :
    (flare g hd U ζ p hw).Line (X := X) (blot g d x)
      (fun i => ((A.W.eval (w i)).map (F.map bip.snd)).push ((p i).call (hw i) x)) :=
  flare_rel_iff.mpr (good.valid.map (s.root.map bip.snd)
    (flare_rel_iff.mp (good.cut hg x)))

end

variable {d : ℝ} (hd : 0 < d) {ζ : I → s.I} {w : I → ℝ} (hw : ∀ i, 0 < w i)
    (hg : g.Laws t) (ha : Tendsto ζ U.f s.U.f) (he : ∀ᶠ i in U.f, w i = d)

include hg ha he

theorem replay_script {X} {x : Sb (s.D.W.eval d (s.root X))}
    {c} (hc : g.Desc d _ x c) :
    (replay g hd U ζ hw).Line (X := X) x (fun i => blot g (w i) (c (ζ i))) := by
  refine replay_line ha (q := fun i => blot g d (c i)) (hg.expand hc).symm ?_
  exact he.mono fun i hi => by rw [hi, shiftCut_self]

theorem playthrough
    (o : I → UFrame J)
    (p : J → Speaker G A F) {r : J → ℝ} (hr : ∀ j, 0 < r j)
    (ξ : J → s.I) (η : I → J → s.I)
    (join : ∀ᶠ i in U.f, ∀ᶠ j in (o i).f, ξ j = ζ i)
    (good : ∀ᶠ i in U.f, Aglow g (hw i) (o i) (η i) p hr)
    {X} (x : Sb (s.D.W.eval d (s.root X))) :
    ∃ y z,
      (flare g hd V ξ p hr).Line (X := X) x z ∧
      (replay g hd U ζ hw).Line (X := X) x y ∧
      ∀ᶠ i in U.f, (flare g (hw i) (o i) (η i) p hr).Line (X := X) (y i) z := by
  obtain ⟨c,hc⟩ := hg.coverage _ _ x
  refine ⟨_,_,flare_line _ _ _ _ _ _ hc,replay_script hd hw hg ha he hc,?_⟩
  filter_upwards [good,join] with i hi hξ
  apply flare_rel_iff.mpr
  refine hi.valid.congr (flare_rel_iff.mp (hi.blot hg (X := X) (c (ζ i)))) ?_
  filter_upwards [hξ] with j hj
  change ((A.W.eval (r j)).map (F.map _)).push ((p j).call (hr j) (c (ζ i))) =
    ((A.W.eval (r j)).map (F.map _)).push ((p j).call (hr j) (c (ξ j)))
  rw [hj]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest

open Filter Diagonal
open scoped Ac

/-!
### Raw servo for the horizon

A row-cut varies over the inner (angle) index as well as the
outer index. On the one hand the row is surfable into the ambient
chamber alone; on the other hand it gives calls to the speaker at
the individual angles. These two descriptions match along any
glowing flare, independently of name choices.
-/

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew]
  {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}} {G : Stock K S}
  {s : Stage σ S} {n : Stock K S}
  {g : Sky s G n} {t : Tie G n}
  {A : Cloud} {F : TFun K A.N}
  (hg : g.Laws t)

include hg

theorem Aglow.surf {I : Type} {d : ℝ} {hd : 0 < d} {U : UFrame I} {ζ : I → s.I}
    {p : I → Speaker G A F} {w : I → ℝ} {hw : ∀ i, 0 < w i}
    (good : Aglow g hd U ζ p hw)
    {X : K} {x : s.I → Sb (n.F X)} {y}
    (hy : Surf g hd (X := s.root X) x y) :
    (flare g hd U ζ p hw).Line (X := X) y
      (fun i => (p i).call (hw i) (t.inc.sb (x (ζ i)))) := by
  rw [surf_iff] at hy
  simp_rw [hg.weather.horizontal] at hy
  exact good.back (x := fun i => t.inc.sb (x i)) hy

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest
