module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Conservatory.PitchLaw

/-!
# Clouds: common strip recipes at the raw samples
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]
open Arith Measurements Filter Patchwork _root_.MeasureTheory
open scoped Ac PF.PrimeCentral _root_.Topology Classical

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central] [Full B.R]
variable {D : Type}

namespace Conservatory

variable (c : Conservatory B) (p : Nat.Primes) (L : LabelCat B.R.Bs (Shelf D)) [L.Law]

@[implicit_reducible] def ceiling (s : ℕ) : Finset (Book c.N) :=
  ({0, (reach s : Plane), -(reach s : Plane)} : Finset Plane).image c.ap.site

variable {p} in
@[implicit_reducible] def counter (s) (u : c.space p s) : Tariff (B.prime p).L :=
  ((c.X s).localD p u).tariff (c.ceiling s)

@[implicit_reducible] def screen (s) : Projection L s where
  D := (B.prime p).L
  F := Harp.atBs (B.prime p)

structure Cloud (A : Row L.cat) where
  chart (i : c.Sky p) : ((c.harp i).film L).charts A
  patch (s) (u : c.space p s) : Patch (c.counter s u).K ((screen p L s).space A)
  covers (i : c.Sky p) : ∀ᶠ s in haze.f, patch s (i.rep s) = (chart i).strip.patch s

namespace Cloud

@[implicit_reducible] def zero (A) : c.Cloud p L A where
  chart i := ((c.harp i).film L).charts.origin A
  patch _ _ := .origin ..
  covers _ := .of_forall fun _ => rfl

variable {c p L} {A A' : Row L.cat}


@[implicit_reducible] def shift (x : c.Cloud p L A) (t : ℝ) : c.Cloud p L A where
  chart i := ((c.harp i).film L).charts.shift (x.chart i) t
  patch s u := (x.patch s u).shift (scale s * t)
  covers i := (x.covers i).mono fun _ h => by rw [h]; rfl

@[implicit_reducible] def act (g : A.Iso A') (x : c.Cloud p L A) : c.Cloud p L A' where
  chart i := ((c.harp i).film L).charts.act g (x.chart i)
  patch s u := (x.patch s u).act ((screen p L s).map _ _ g.hom) ((screen p L s).map _ _ g.inv)
  covers i := (x.covers i).mono fun _ h => by rw [h]; rfl

@[implicit_reducible] def sum (h : A.Same A') (x : c.Cloud p L A) (y : c.Cloud p L A') :
    c.Cloud p L h.sum where
  chart i := ((c.harp i).film L).charts.sum h (x.chart i) (y.chart i)
  patch s u :=
    let g := screen p L s
    (x.patch s u).sum (y.patch s u) (g.map _ _ bip.inl) (g.map _ _ bip.inr)
      (g.map _ _ bip.fst) (g.map _ _ bip.snd)
  covers i := ((x.covers i).and (y.covers i)).mono fun _ b => by rw [b.1,b.2]; rfl


@[implicit_reducible] def mul (x : c.Cloud p L A) (y : c.Cloud p L A') :
    c.Cloud p L (A * A') where
  chart i := ((c.harp i).film L).charts.mul (x.chart i) (y.chart i)
  patch s u :=
    let g := (screen p L s).mul A A'
    ((x.patch s u).tensor (y.patch s u)).act g.hom g.inv
  covers i := ((x.covers i).and (y.covers i)).mono fun _ b => by rw [b.1,b.2]; rfl

set_option backward.isDefEq.respectTransparency.types false in
theorem shelters (i : c.Sky p) (x : ((c.harp i).film L).charts A) :
    ∃ y : c.Cloud p L A, y.chart i = x := by
  let f : c.Cloud p L A := {
    chart := Function.update (zero c p L A).chart i x
    patch := fun s => Function.update ((zero c p L A).patch s) (i.rep s) (x.strip.patch s)
    covers := by
      intro j
      by_cases e : j = i
      · subst j
        exact .of_forall fun _ => by simp
      have h : ∀ᶠ s in haze.f, j.rep s ≠ i.rep s :=
        Ultrafilter.eventually_not.mpr (e <| UFrame.Germ.eq_iff.mpr ·)
      filter_upwards [h,(zero c p L A).covers j] with s hs hu
      simpa only [Function.update_of_ne e,Function.update_of_ne hs] using hu
  }
  exact ⟨f,by simp [f]⟩

end Cloud
end Conservatory
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
