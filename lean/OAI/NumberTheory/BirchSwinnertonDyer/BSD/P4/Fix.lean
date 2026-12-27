module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Color
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canvas.Kit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.PerformanceStable
import OAI.NumberTheory.BirchSwinnertonDyer.ExactPair

/-!
# Fixing wet ink

Schemes for proving readiness of rationally colored ink from coefficient splittings.

This completes the arithmetic palette. See `Swatch.palette`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Rect

open Canvas Category

section

variable {R : Type*} [Ring R] {s : Subring R}
  {C : Type*} [Category* C]

open Wide

lemma eval_split [Abelian C] (F : Log.RawOver s ⥤ C) [F.Additive]
    {A B D : Log.RawOver s} {i : A ⟶ B} {j : B ⟶ D}
    (w : ∃ z : Splitting i.raw j.raw, z.Over s) :
    IsSES (F.map i) (F.map j) := by
  obtain ⟨z, h⟩ := w
  let k : Splitting i j :=
    ⟨Log.RawOver.liftHom _ h.r, Log.RawOver.liftHom _ h.s,
     Log.Proj.Hom.raw_ext z.zero, Log.Proj.Hom.raw_ext z.i_r,
     Log.Proj.Hom.raw_ext z.s_p, Log.Proj.Hom.raw_ext z.total⟩
  exact (k.map F).ses.isSES

variable {p : Cfg} {M : Type} {X : Inks p M (Log.Raw R)} {r r' : Rate p} {u : Set ℝ} [Abelian C]

lemma Wet.uncut (h : Wet X r) (F : Log.Raw R ⥤ C) [F.Additive]
    (split : ∀ m i, Splits (X.inMark m i) (X.outMark m i))
    (stable : ∀ c, StableOn ((X.pigment c).post F) r u) :
    Ready (X.post F) r u :=
  ⟨⟨h.post F, fun m i => ((split m i).some.map F).ses.isSES⟩, stable⟩

lemma Wet.fix (h : Wet X r)
    (o : X.OverOn (onAxes u) s) (F : Log.RawOver s ⥤ C) [F.Additive]
    (rate : Similar r' r u)
    (split : ∀ m i, (i.face : Set ℝ) ⊆ u →
      ∃ z : Splitting (X.inMark m i) (X.outMark m i), z.Over s)
    (stable : ∀ c, StableOn ((o.pre (Ink.fromFrame c)).within.post F) r' u) :
    Ready (o.within.post F) r' u := by
  refine ⟨⟨(h.within o rate).post F, fun m i => ?_⟩, stable⟩
  change IsSES (F.map (o.within.map (Ink.Edge.inMark m i)))
      (F.map (o.within.map (Ink.Edge.outMark m i)))
  by_cases hi : (i.face : Set ℝ) ⊆ u
  · have k : IsSES (F.map (o.lifted (Ink.Edge.inMark m i) hi hi))
        (F.map (o.lifted (Ink.Edge.outMark m i) hi hi)) :=
      eval_split F (split m i hi)
    have h' (c) : onAxes u (Ink.hue c i : Ink p M) := hi
    refine k.of_iso (F.mapIso (o.enter (h' _))) (F.mapIso (o.enter (h' _)))
      (F.mapIso (o.enter (h' _))) ?_ ?_
    all_goals rw [Functor.mapIso_hom, Functor.mapIso_hom, ← F.map_comp, ← F.map_comp,
      o.enter_nat]
  · have hz (c) := F.map_isZero (o.within_zero (.hue c i) hi)
    exact Splitting.ses ⟨0, 0, (hz _).eq_of_src .., (hz _).eq_of_src ..,
      (hz _).eq_of_src .., (hz _).eq_of_src ..⟩ |>.isSES

end

namespace Backdrop

variable {C : Context} (D : Backdrop C) (hd : D.Standard)
    {p : Site} {M : Type} (W : Swatch p M)
    {A : Type*} [Category* A] [Abelian A]

lemma ready (F : QA C ⥤ A) [F.Additive] :
    Ready ((D.ink hd W).post F) (D.rate p) C.model.axes :=
  (D.wet hd W).uncut F
    (fun m i => D.perform_splits W.main (W.extra m) W.unit (W.mark m).designated i)
    (fun c => D.stable (W.admits c) hd F)

lemma Zoom.similar {E D : Backdrop C} {u z} (e : E.Zoom D u z) :
    Wet.Similar (E.rate p) (D.rate p) u where
  high s d a hs := by unfold Rate.High; rw [e.ceil hs]; exact id
  cost ht h :=
    ⟨h.le, (e.rate_fee h.le ht) ▸ h.left, (e.rate_fee h.le ht) ▸ h.right⟩

lemma ready_within {E : Backdrop C} {u S z} (e : E.Zoom D u z)
    (inf : S.Infinite) (incl : S ⊆ C.model.axes) (live : D.live ⊆ S) (axes : u ⊆ S)
    (F : Log.RawOver (C.inBlockQ (C.halo S)) ⥤ A) [F.Additive] :
    Ready ((D.ink_over hd W live axes).within.post F) (E.rate p) u := by
  have le := C.subset_halo S
  have hi := inf.mono le
  have hin := C.halo_axes_of incl
  have cl := (C.halo_halo S).le
  exact (D.wet hd W).fix _ F e.similar
    (fun m _ h => D.perform_splits_over W.main (W.extra m) W.unit
      (W.mark m).designated hi hin cl ((Set.union_subset (h.trans axes) live).trans le))
    (fun c => D.stable_within_zoom (W.admits c) hd hi hin cl (live.trans le) (axes.trans le) e F)

lemma ready_fit {E : Backdrop C} {u z} (e : E.Zoom D u z) {B} (f : Fits D B u) :
    Ready ((D.ink_over hd W f.live f.axes).within.post (regionMat B ⋙ Env.free _))
      (E.rate p) u :=
  D.ready_within hd W e B.inf B.incl f.live f.axes _

end Backdrop

end BSD.P4.Rect


namespace BSD.P4.Canvas.Swatch

open Rect

variable {p : Site} {M : Type} (W : Swatch p M) (B : Basin)

/-- The arithmetic palette. -/
@[instance_reducible]
def palette : Palette B p.cfg M where
  ink {D} hd := D.ink hd W
  rate D := D.rate p
  over {D} hd _ _ f := D.ink_over hd W f.live f.axes
  ready {D} hd _ _ f :=
    D.ready_fit hd W (hd.zoom hd one_pos fun _ _ => (one_mul _).symm) f
  uniform {D} hd _ _ f g := by
    obtain ⟨k, pos, eq⟩ := g
    exact D.ready_fit hd W
      ((Backdrop.nominal_standard_basin B).zoom hd pos
        fun i hi => (eq i hi).trans (mul_one _).symm) f

abbrev system [Finite M] := (W.palette B).system

end BSD.P4.Canvas.Swatch

end OAI.NumberTheory.BirchSwinnertonDyer
