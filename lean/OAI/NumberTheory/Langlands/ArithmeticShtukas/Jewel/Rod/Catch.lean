module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Rod.Chord
import OAI.NumberTheory.Langlands.Tiller

/-! Rows and identity give a grip. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

open scoped Ac

open _root_.CategoryTheory LatticeModifications DG Emission Supply PIT

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
  {x : Years K S} {y : Years K T}
  {F : Face} {m : S.Records} {n : T.Records}
open Bench
namespace Rod
variable {v : Net U x F m} {w : Net V y F n}
  {Z : (hall U x F m).Obj} {W : (hall V y F n).Obj}

variable {m' : S.Records} {Z' : (hall U x F m').Obj}
  {a : Aglet I}
  (h : Live U x F m a) (k : Live U x F m' a)
  {X Y : Cord U x}

theorem Chord.self {W : (hall U x F m).Obj}
    {t : Strum (seed h X) Z} {u : Strum (seed h Y) W}
    (g : Chord Self t u) : Grip h h (𝟙 _) t u := by
  obtain ⟨v, w, _, p, q, z, r, b, c, eq⟩ := g
  cases r
  obtain ⟨a', h', B, rfl⟩ := split v
  have e : a' = a := b.moon_eq
  subst a'
  refine ⟨B, p, q, (h.lee .direct).postIso (DMap.hId _), z, b.manifest, c.manifest, eq⟩

variable {θ : hall U x F m ⟶ hall U x F m'}

private def clones (H : (x.stage U).Includes F m F m')
    (e : (gen U x F m).post θ.h ≅ (gen U x F m').pre H.graph)
    (r : x.Windward U F m' .direct) :
    (h.lee .direct).post θ.h ≅ k.lee .direct := by
  refine Graph.Rep.isoMk (fun x => Graph.Rep.isoAt e (seed h x)) ?_
  rintro B C ⟨f, hf⟩
  let g : (net U x F m).edge (seed h B) (seed h C) :=
    ⟨_, (x.portOpen U F m).fromWire (x := (seed h B).val)
      (y := (seed h C).val) (f := f) rfl hf⟩
  refine (e.hom.naturality g).trans (congrArg (_ ≫ ·) ?_)
  exact r.same (H.row_same (x.portOpen ..) (x.portOpen ..) h f hf)

theorem Chord.row {t : Strum (seed h X) Z} {u : Strum (seed k Y) Z'}
    (g : Chord (Row θ) t u) (r : x.Windward U F m' .direct) :
    Grip h k θ t u := by
  obtain ⟨v, w, _, p, q, z, g, b, c, eq⟩ := g
  cases g with
  | clone H e =>
    obtain ⟨a', h', B, rfl⟩ := split v
    have j : a' = a := b.moon_eq
    subst a'
    refine ⟨B, p, q, clones h k H e r, z, b.manifest, ?_, eq⟩
    exact Braid.manifest c

end Rod
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel
