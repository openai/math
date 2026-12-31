module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air.Launch
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Core

/-!
# Daylight in the shutters
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air

open LatticeModifications Pair Illum Emission Supply DG Aero

variable [Serre.Available.{0}] [Db.Law]
    {F : Type} [Field F] [NumberField F]
    {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

variable {A : Air g K} {e : A.Spool} {M : Type} {w : Coord g}
    {Y X : Galaxy g K} {q p : Pole g K}
    {b : Spark g} {a : Pilot q p} {s : Droit}

set_option backward.isDefEq.lazyProjDelta false

abbrev Day (A : Air g K) (x : Swatch g) (i : A.Pad) :=
  Daytime A.f mainU x.shape i.data A.mode g.dimensions

variable {x z : Swatch g} {i j : A.Pad} {v : Vista g K} {n : ℕ}

theorem Drift.day [CoreLaw] (d : A.Drift)
    (paid : Trial A.gov v n x z i j) : A.Day x i := by
  obtain ⟨_,_,h⟩ := d.sky
  obtain ⟨_,ag⟩ := (paid.ground (h paid.paid.ok.vista).breeze).grown paid.apt
  exact CoreLaw.day d.inert ag A.mode

namespace Day

variable (d : A.Day x i)
include d

lemma install (u : x.shape) : ∃ f : Fitment e x i, f.pin = u :=
  let ⟨b⟩ := d.find
  let ⟨k⟩ := (d.movie b).mount e
  ⟨⟨u,b,k⟩,rfl⟩

lemma plays (f : Fitment e x i) (r) : (f.hall r).Plays :=
  (d.movie f.star).plays f.mount (opens f.pin) f.star.lens

lemma emits (dim : s.d = g.clock.totalDim)
    (sl : x.shape.slots = {n}) : A.Emits s x i := by
  have u : Routes (A.obj x i) s.d := by
    have w : s.d = x.shape.light g.dimensions := by
      rw [Face.light,sl,Finset.sum_singleton]; exact dim
    rw [w]; exact d.routes
  intro t hp
  let z := t.ray.width (t.n/2)
  let w := x.shape.extend z
  have k : (A.obj x i).head.live w 0 := by
    apply x.shape.plainHead_valid.live_of_pos (x.shape.supports_extend _)
    intro j
    change (0:ℝ) < ((x.shape.extend z j : ℚ) : ℝ)
    rw [Face.extend_val]
    have h : 0 < (t.n:ℚ)/2 := by positivity
    exact_mod_cast t.ray.positive h j
  obtain ⟨r⟩ := u.tracks (x := w) (a := 0) (x.shape.supports_extend _) k
  exact ⟨r.toBeamlet, Lab.Stencil.ext (r.origin.trans (x.shape.pack_extend z))
    (funext fun _ => r.dir.trans (x.shape.pack_extend z))⟩

lemma heated {Xf : A.Feed X} (ok : Xf.Loaded)
    (paid : Trial A.gov v n x z i j) (full : p.Full X v)
    (f : Fitment e x i) :
    f.Heated s Xf p v z j n := by
  intro c t r m
  have fit := (d.movie f.star).fits _ f.star.lens m.safe (m.eligible r)
  have protect (u) := ok.earns paid full Xf.c u f.star f.mount
    (opens f.pin) f.star.lens r.paid fit
  exact ⟨fun u _ h cap => ⟨(f.setup c).good fit, _, le_rfl, (protect u).pay h cap⟩,
    fun u => (protect u).cap⟩

end Day
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air
