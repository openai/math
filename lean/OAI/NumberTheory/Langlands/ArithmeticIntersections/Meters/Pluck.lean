module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Harp.HarpDuet
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Harp.OldLens
public import OAI.NumberTheory.Langlands.Charts.Witness

/-!
# Preservation of operations for old lattice points
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

section

variable {C : Ac.{0}} [Tensor C] [Rows C] {H : Charts C} {P : H.Price}
variable {A B : Row C}

lemma on_left (k : P.Recovery) (g : P.Good) {x y : H A} (h : P.Left x (aid _) y) :
    k.map x ≤ k.map y := by
  refine k.order _ _ (fun J hJ => (div_le_one A.dim_pos).mpr ?_)
  simpa only [Mor.aid_seq, g.partner y hJ] using P.okLeft.mono .rfl .rfl h (aid _) y hJ

lemma act_on_left (k : P.Recovery) (g : P.Good) {x : H A} {y : H B} (e : A.Iso B)
    (f : P.Left x e.hom y) (b : P.Left y e.inv x) :
    k.S.act e (k.map x) = k.map y := by
  rw [← k.map_act]
  obtain ⟨a,a'⟩ := g.lower.act e x
  exact le_antisymm (on_left k g (g.theoryLeft.seq_eq e.same.symm e.same a' f e.inv_hom))
    (on_left k g (g.theoryLeft.seq_eq e.same.symm e.same b a e.inv_hom))

variable {D : Ac.{0}} [Tensor D] [Rows D]

lemma sum_on_left (k : P.Recovery) (good : P.Good) (F : RowFun D C) {A B : Row D}
    (h : A.Same B) {x : H (F.row A)} {y : H (F.row B)} {z : H (F.row h.sum)}
    (ix : P.Left x (F.map bip.inl) z) (iy : P.Left y (F.map bip.inr) z)
    (px : P.Left z (F.map bip.fst) x) (py : P.Left z (F.map bip.snd) y) :
    k.S.act (F.sumIso h) (k.S.sum (F.same h) (k.map x) (k.map y)) = k.map z := by
  rw [← k.map_sum]
  apply act_on_left k good
  · exact good.theoryLeft.desc (F.same h) (by rfl) ix iy
  · exact good.theoryLeft.lift (F.same h) (by rfl) px py

end

open Arith Measurements Filter
open scoped Ac PF.PrimeCentral Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable {p : Nat.Primes} {N : Type}
open Patchwork

namespace Harp

variable [Full B.R] {D : Type} (h : Harp B p N)
variable (L : LabelCat B.R.Bs (Shelf D)) [L.Law]
variable {A A' : Row B.R.Bs}

variable (k : (h.film L).price.Recovery)

def pluck (c : Chord p A) := k.map (h.strum L c)

lemma Sound.good {h : Harp B p N} {c : Chord p A} (hc : h.Sound c) :
    ∀ᶠ s in haze.f, (c s).Good :=
  let ⟨_,hc⟩ := hc
  hc.mono fun _ hs => hs.1

structure Matches : Prop where
  results : (h.film L).Results
  lens : h.OldLens L k

namespace Matches

variable {h L k} (m : h.Matches L k)
include m

lemma carries {c : Chord p A} {d : Chord p A'}
    (f : Mor A.obj A'.obj) (hc : h.Sound c) (hd : h.Sound d)
    (hint : ∀ᶠ s in haze.f, (c s).x.form.Integral (d s).x.form (A.asB.bdl.map A'.asB.bdl f)) :
    (h.film L).price.Left (h.strum L c) (L.inclR.map f) (h.strum L d) := by
  apply m.results.left
  change (h.strum L c).strip.Move _ (h.strum L d).strip
  rw [m.lens.lyre hc, m.lens.lyre hd]
  exact h.move_map L hc.good hd.good hint

lemma mul {c : Chord p A} {d : Chord p A'} {e : Chord p (A*A')}
    (hc : h.Sound c) (hd : h.Sound d) (he : h.Sound e)
    (eq : ∀ᶠ s in haze.f, (c s).x.tensor (d s).x = (e s).x) :
    k.S.act (L.inclR.mulIso A A') (k.S.mul (h.pluck L k c) (h.pluck L k d)) =
      h.pluck L k e := by
  obtain ⟨f,b⟩ := h.move_tensor L hc.good hd.good he.good eq
  rw [← m.lens.lyre hc, ← m.lens.lyre hd, ← m.lens.lyre he] at f b
  unfold pluck
  rw [← k.map_mul]
  exact act_on_left k m.results.good _ (m.results.left f) (m.results.left b)

lemma le {c d : Chord p A} (hc : h.Sound c) (hd : h.Sound d)
    (hle : ∀ᶠ s in haze.f, (c s).x ≤ (d s).x) :
    h.pluck L k c ≤ h.pluck L k d :=
  on_left k m.results.good (m.lens.left hc hd hle)

lemma act (g : A.Iso A') {c : Chord p A} {d : Chord p A'} (hc : h.Sound c) (hd : h.Sound d)
    (eq : ∀ᶠ s in haze.f,
      Place.Lat.act (B.R.bs.inclR.iso g.toIsoA) (c s).x = (d s).x) :
    k.S.act (L.inclR.rowIso g) (h.pluck L k c) = h.pluck L k d := by
  let e := B.R.gen.iso (B.R.bs.inclR.iso g.toIsoA)
  apply act_on_left k m.results.good
  · apply m.carries g.hom hc hd
    filter_upwards [eq] with s hs
    erw [← hs]
    exact (c s).x.form.integral_reframe_hom e
  · apply m.carries g.inv hd hc
    filter_upwards [eq] with s hs
    erw [← hs]
    exact (c s).x.form.integral_reframe_inv e

omit m in
private lemma legs {R : Arith} {v : R.Place} {X Y : R.Bundle}
    {x : v.Lat X} {y : v.Lat Y} {z : v.Lat (X.bip Y)} (eq : x.bip y = z) :
    x.form.Integral z.form (X.map (X.bip Y) bip.inl) ∧
    y.form.Integral z.form (Y.map (X.bip Y) bip.inr) ∧
    z.form.Integral x.form ((X.bip Y).map X bip.fst) ∧
    z.form.Integral y.form ((X.bip Y).map Y bip.snd) := by
  rw [← eq, Bundle.map_inl, Bundle.map_inr, Bundle.map_fst, Bundle.map_snd]
  exact ⟨Form.integral_inl .., Form.integral_inr .., Form.integral_fst .., Form.integral_snd ..⟩

lemma sum (g : A.Same A') {c : Chord p A} {d : Chord p A'} {e : Chord p g.sum}
    (hc : h.Sound c) (hd : h.Sound d) (he : h.Sound e)
    (eq : ∀ᶠ s in haze.f, (c s).x.bip (d s).x = (e s).x) :
    k.S.act (L.inclR.sumIso g)
      (k.S.sum (L.inclR.same g) (h.pluck L k c) (h.pluck L k d)) = h.pluck L k e := by
  unfold pluck
  refine sum_on_left k m.results.good L.inclR g
    (m.carries (c := c) (d := e) bip.inl hc he ?_)
    (m.carries (c := d) (d := e) bip.inr hd he ?_)
    (m.carries (c := e) (d := c) bip.fst he hc ?_)
    (m.carries (c := e) (d := d) bip.snd he hd ?_)
  · filter_upwards [eq] with s hs
    exact (legs hs).1
  · filter_upwards [eq] with s hs
    exact (legs hs).2.1
  · filter_upwards [eq] with s hs
    exact (legs hs).2.2.1
  · filter_upwards [eq] with s hs
    exact (legs hs).2.2.2

end Matches
end Harp
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
