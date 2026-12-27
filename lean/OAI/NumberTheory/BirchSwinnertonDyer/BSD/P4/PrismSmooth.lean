module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RaysPrism
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Branch.SpinRemoval
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Atlantic.OnePlace

/-!
# Naturality under the smooth star operations

The geometric ingredient is focusing a spoke by multiplication with
a small plateau window. The shrink preserves spokes on a smaller
neighborhood. Comparing two stars by any of the moves, the focusings
can be chosen compatibly on all the retained coordinates.

At the level of wide arrows the relevant squares are already known.
For the locality test we need squares in the Laurent category or
something similar. Here is a useful trick: test *the locality equation*
at one finite place, using the formulas at that place for the square.
This suffices by the one-place test, and this avoids needing quantitative
estimates for the focusings (even avoids lifting the smooth move
between the focused stars).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Time Rays Depth

namespace Rays

private lemma square_test {D D' : Type*} [Category* D] [Category* D']
    (F : D ⥤ D') [F.Faithful]
    {X Y U V : D} {p : X ⟶ X} {q : Y ⟶ Y}
    {a : X ⟶ U} {b : Y ⟶ V} {c : V ⟶ Y}
    (hp : p ≫ a = a) (hq : b ≫ c = q)
    {f : X ⟶ Y} (g : F.obj U ⟶ F.obj V)
    (sq : F.map f ≫ F.map b = F.map a ≫ g) :
    p ≫ f ≫ q = f ≫ q := by
  apply F.map_injective
  rw [← hq, ← Category.assoc f b]
  simp only [F.map_comp, sq]
  rw [Category.assoc _ g, ← Category.assoc, ← F.map_comp, hp]

open Ribbon

variable {C : Context} {X Y : Ribbon}

/-- A wide move is testable if there are focusing squares around any
time coordinates, with the following radii. -/
def Testable (K : Finset ℝ) (f : X.wide C ⟶ Y.wide C) : Prop :=
  ∀ t ε, 0 < ε →
    ∃ r > 0,
      ∃ g : (X.focus K t ε).wide C ⟶ (Y.focus Y.star.face t r).wide C,
        f ≫ res C Y (Y.focus Y.star.face t r) = res C X (X.focus K t ε) ≫ g

theorem Testable.naturality {K : Finset ℝ} {f : X.wide C ⟶ Y.wide C}
    (test : Testable K f)
    (hx : X.Valid C) (hy : Y.Valid C)
    (hxK : K ⊆ X.star.face) (hyK : K ⊆ Y.star.face)
    {s} (hs : IsSector K s) (h : hx.atl.Lifts hy.atl f) :
    hx.prism.cut s ≫ hx.atl.ofSmooth hy.atl f h =
      hx.atl.ofSmooth hy.atl f h ≫ hy.prism.cut s := by
  refine SectorProj.locality _ _ hy.prism_tight (@Valid.prism_free _ _ hy _) hxK hyK ?_ hs
  intro t ε hε
  obtain ⟨r, pos, g, sq⟩ := test t ε hε
  refine ⟨r/4, by positivity, ?_⟩
  let v : Place ℚ := .finite (default : Nat.Primes)
  let F : Ocean C ⥤ _ := Atlantic.finiteFunctor v (by simp [v])
  refine square_test F
    (hx.prism_trim_of_times (hx.focus_stays ..) (X.shrink_focus ..)
      (IsSector.ball.mono hxK) (X.times_focus t hxK hε))
    (hy.trim_unclip (hy.focus_stays ..) (Y.clip_focus ..))
    (g.localMap v) ?_
  exact congrArg (fun f => Wide.Hom.localMap f v) sq

end Rays

namespace Ribbon
open P3.Stars

variable {C : Context} {X Y : Ribbon} {s : Times}

namespace Valid

lemma retag (hx : X.Valid C) (x : Wrd Unit) : (X.tag x).Valid C := hx.tag _

lemma asPrim (hx : X.Valid C) (A q) : (X.prim A q).Valid C := hx.tag _

lemma asBetti (hx : X.Valid C) (A) : (X.betti A).Valid C := hx.tag _

/-- Lift of a smooth move, when given quantitative qualification. -/
abbrev sail (hx : X.Valid C) (hy : Y.Valid C) (f : X.wide C ⟶ Y.wide C)
    (h : hx.atl.Lifts hy.atl f) :=
  hx.atl.ofSmooth hy.atl f h

end Valid

private lemma focus_link (hx : X.Valid C) (K t ε) : Link C X (X.focus K t ε) :=
  (X.shrink_focus ..).restrict.link hx (hx.focus_stays ..)

private lemma testable_res {K : Finset ℝ}
    (w : Link C X Y)
    (h : ∀ t ε, 0 < ε → ∃ r > 0,
      Link C (X.focus K t ε) (Y.focus Y.star.face t r)) :
    Testable K (res C X Y) := by
  intro t ε hε
  obtain ⟨r, pos, v⟩ := h t ε hε
  exact ⟨_, pos, _, w.comm (focus_link w.tgt ..) (focus_link w.src ..) v⟩

lemma Switch.focusing (w : X.Switch Y) (t) {ε} (hε : 0 < ε) :
    (X.focus X.star.face t ε).Switch (Y.focus Y.star.face t (ε/4)) := by
  refine ⟨Aster.focus_le_focus _ w.star hε, w.base, ?_⟩
  by_cases e : X.star.root = Y.star.root
  · rw [Aster.switch_same]
    · exact (Aster.switch_same e).mp w.coeff
    · exact e
  · rw [Aster.switch_move]
    · exact Spoke.Switch.shrink ((Aster.switch_move e).mp w.coeff)
        (Y.star.wind_focus_le _ _ _ _)
    · exact e

lemma Reset.focusing {v} (w : X.Reset Y v) (t ε) :
    (X.focus X.star.face t ε).Reset (Y.focus Y.star.face t ε) v :=
  ⟨by rw [star_focus, star_focus, w.star], w.coeff, w.fixed, w.shift⟩

namespace Valid
variable (hx : X.Valid C) (hy : Y.Valid C)

include hx hy

lemma testable_switch (w : X.Switch Y) :
    Testable X.star.face (res C X Y) := by
  refine testable_res (w.link hx hy) fun t ε pos => ?_
  exact ⟨_, by positivity, (w.focusing t pos).link (hx.focus_stays ..) (hy.focus_stays ..)⟩

lemma testable_reset {v} (w : X.Reset Y v) :
    Testable X.star.face (res C X Y) := by
  exact testable_res (w.link hx hy) fun t ε pos =>
    ⟨_, pos, (w.focusing t ε).link (hx.focus_stays ..) (hy.focus_stays ..)⟩

lemma testable_ktrivial {A : Primary}
    (st : X.star ≤ Y.star) (b : X.base ≤ Y.base) (k : A.obj.KTrivial) (q r) :
    Testable X.star.face (res C (X.prim A q) (Y.prim A r)) := by
  refine testable_res (ktrivial_switch hx hy st b k q r) fun t ε pos => ?_
  exact ⟨ε/4, by positivity,
    ktrivial_switch (hx.focus_stays X.star.face t ε) (hy.focus_stays Y.star.face t (ε/4))
      (Aster.focus_le_focus _ st pos) b k q r⟩


@[reassoc] lemma prism_switch (w : X.Switch Y) (hs : IsSector X.star.face s)
    (h : hx.atl.Lifts hy.atl (res C X Y)) :
    hx.prism.cut s ≫ hx.sail hy _ h = hx.sail hy _ h ≫ hy.prism.cut s := by
  refine Testable.naturality ?_ hx hy (Finset.Subset.refl _) w.star.1 hs _
  exact hx.testable_switch hy w

@[reassoc] lemma prism_restrict (w : X.Restrict Y) (hs : IsSector X.star.face s) :
    hx.prism.cut s ≫ hx.sail hy _ (w.lifts hx hy) =
      hx.sail hy _ (w.lifts hx hy) ≫ hy.prism.cut s :=
  hx.prism_switch hy w.switch hs _

@[reassoc] lemma prism_reset {v} (w : X.Reset Y v) (hs : IsSector X.star.face s)
    (h : hx.atl.Lifts hy.atl (res C X Y)) :
    hx.prism.cut s ≫ hx.sail hy _ h = hx.sail hy _ h ≫ hy.prism.cut s := by
  have we : X.star.face ⊆ Y.star.face := by rw [w.star]
  refine Testable.naturality ?_ hx hy (Finset.Subset.refl _) we hs _
  exact hx.testable_reset hy w

@[reassoc] lemma prism_ktrivial {A : Primary}
    (st : X.star ≤ Y.star) (b : X.base ≤ Y.base) (k : A.obj.KTrivial) (q r)
    (hs : IsSector X.star.face s)
    (h : (hx.asPrim A q).atl.Lifts (hy.asPrim A r).atl
      (res C (X.prim A q) (Y.prim A r))) :
    (hx.asPrim A q).prism.cut s ≫ (hx.asPrim A q).sail (hy.asPrim A r) _ h =
      (hx.asPrim A q).sail (hy.asPrim A r) _ h ≫ (hy.asPrim A r).prism.cut s := by
  refine Testable.naturality ?_ (hx.asPrim ..) (hy.asPrim ..) (Finset.Subset.refl _) st.1 hs h
  exact hx.testable_ktrivial hy st b k q r

end Valid


section Unary
variable {x y : Wrd Unit} {f : Matrix y.ι x.ι ℤ}

lemma testable_paint (hx : X.Valid C) (u : Wrd.Unary x y f) :
    Testable X.star.face (paint C (X.tag x) (X.tag y) f) := by
  intro t ε hε
  let hx' := hx.focus_stays X.star.face t ε
  refine ⟨ε, hε, _, Writes.detect
    ((paints_unary hx u).writes.comp (focus_link (hx.retag y) ..).writes)
    ((focus_link (hx.retag x) ..).writes.comp (paints_unary hx' u).writes) ?_⟩
  intro ℓ _ g _
  let z : Matrix y.ι x.ι ℤ_[ℓ] := color (X.tag x) (X.tag y) f ℓ g
  change (align y.ι y.ι).castInt _ * z = z * (align x.ι x.ι).castInt _
  simp

@[reassoc] lemma Valid.prism_paint (hx : X.Valid C)
    (u : Wrd.Unary x y f) (hs : IsSector X.star.face s)
    (h : (hx.retag x).atl.Lifts (hx.retag y).atl (paint C (X.tag x) (X.tag y) f)) :
    (hx.retag x).prism.cut s ≫ (hx.retag x).sail (hx.retag y) _ h =
      (hx.retag x).sail (hx.retag y) _ h ≫ (hx.retag y).prism.cut s :=
  (testable_paint hx u).naturality _ _ Finset.Subset.rfl Finset.Subset.rfl hs h

@[reassoc] lemma Valid.prism_arrow (hx : X.Valid C)
    (u : Wrd.Unary x y f) (e : x.coeff.IsEquivariant y.coeff f)
    (hs : IsSector X.star.face s)
    (h : (hx.retag x).atl.Lifts (hx.retag y).atl (arrow C (X.tag x) (X.tag y) f)) :
    (hx.retag x).prism.cut s ≫ (hx.retag x).sail (hx.retag y) _ h =
      (hx.retag x).sail (hx.retag y) _ h ≫ (hx.retag y).prism.cut s := by
  refine Testable.naturality ?_ (hx.retag x) (hx.retag y) Finset.Subset.rfl Finset.Subset.rfl hs h
  rw [← paint_eq_arrow (X:=X.tag x) (Y:=X.tag y) rfl e]
  exact testable_paint (X:=X) hx u

@[reassoc] lemma Valid.prism_coeff (hx : X.Valid C)
    {A B : Primary} (m : A.obj ⟶ B.obj) (q)
    (hs : IsSector X.star.face s)
    (h : (hx.asPrim A q).atl.Lifts (hx.asPrim B q).atl
      (arrow C (X.prim A q) (X.prim B q) m.matrix)) :
    (hx.asPrim A q).prism.cut s ≫ (hx.asPrim A q).sail (hx.asPrim B q) _ h =
      (hx.asPrim A q).sail (hx.asPrim B q) _ h ≫ (hx.asPrim B q).prism.cut s :=
  hx.prism_arrow (.primary m q) m.isEquivariant hs h

end Unary

end Ribbon

namespace Branch
open Ribbon P3.Stars

variable {b : Branch} {X Y : Ribbon}

lemma Cover.focusing {X Y : AStar} (w : b.Cover X Y) (t ε) :
    b.Cover (X.focus Y.face t ε) (Y.focus Y.face t ε) := by
  have wl : (X.focus Y.face t ε).spoke b.leaf = X.spoke b.leaf := by
    rw [Aster.spoke, Aster.wind_focus, ite_eq_right w.fresh]
  refine ⟨w.fresh, w.face, w.root, ?_, w.hook_mem, ?_, ?_⟩
  · intro i hi
    rw [Aster.spoke, Aster.spoke, Aster.wind_focus, Aster.wind_focus, w.root]
    have e : X.wind i = Y.wind i := w.spoke i hi
    rw [e]
  · rw [wl]
    exact w.atCenter
  · rw [wl]
    intro ne x y g h pos e
    have l := Y.wind_focus_le Y.face t ε b.hook g x
    exact (add_le_add (mul_le_mul_of_nonneg_left l (Real.exp_pos _).le) le_rfl).trans
      (w.atLeaf ne x y g h (pos.trans_le l) e)

/-- Focus on the retained axes, preserving the branch data. -/
lemma Fits.focusing (w : b.Fits X Y) (t ε) :
    b.Fits (X.focus Y.star.face t ε) (Y.focus Y.star.face t ε) :=
  ⟨w.toCover.focusing .., w.valid, w.width, w.coeff, w.base_away, w.base_le⟩

lemma Run.testable {C : Context} (w : b.Run C X Y) :
    Testable Y.star.face (remove C X Y b) := by
  intro t ε pos
  let r := w.toFits.focusing t ε
  have h : b.Ride C X Y (X.focus Y.star.face t ε) (Y.focus Y.star.face t ε) :=
    ⟨w, r.run (w.src.focus_stays ..) (w.tgt.focus_stays ..), rfl, rfl⟩
  exact ⟨ε, pos, _, h.restrict (X.shrink_focus ..).restrict (Y.shrink_focus ..).restrict⟩

end Branch

namespace Ribbon.Valid
variable {b : Branch} {C : Context} {X Y : Ribbon} {s : Times}

@[reassoc] lemma prism_remove (hx : X.Valid C) (hy : Y.Valid C)
    (w : b.Fits X Y) (hs : IsSector Y.star.face s)
    (h : hx.atl.Lifts hy.atl (remove C X Y b)) :
    hx.prism.cut s ≫ hx.sail hy _ h = hx.sail hy _ h ≫ hy.prism.cut s :=
  (w.run hx hy).testable.naturality hx hy w.le.1 Finset.Subset.rfl hs h

end Ribbon.Valid

namespace Rays
abbrev infinity : Place ℚ := .infinite ()
end Rays

namespace Ribbon
variable {X Y : Ribbon} {s : Times}

lemma Shrink.retag (g : X.Shrink Y) (x) : (X.tag x).Shrink (Y.tag x) :=
  ⟨g.face, g.root, g.base, rfl, g.scale, g.spoke⟩

lemma Clip.retag (g : X.Clip Y s) (x) : (X.tag x).Clip (Y.tag x) s :=
  ⟨g.toShrink.retag x, g.sector, g.plateau⟩

namespace Valid

variable {C : Context} (hx : X.Valid C) (hy : Y.Valid C)
variable (A : Primary) (q : ℝ)

lemma spray_lifts :
    IsRMap C.tame .L
      ((bres C (X.prim A q) (X.betti A.obj)).laurent
        ((hx.asPrim A q).atl.coords.band infinity)
        ((hx.asBetti _).atl.coords.band infinity)).mat :=
  ⟨_, ((Ctrl.const (0 : Unit → ℝ) hx).bettiOut_tame A (.const _ q)).sector_bound
    ((hx.asPrim A q).atl.tame_coords.band (.const ..))
    ((hx.asBetti _).atl.tame_coords.band (.const ..)) (bettiOut_fits hx A q).sector_one⟩

/-- Betti comparison on the Laurent systems at infinity. -/
abbrev spray :
    (hx.asPrim A q).atl.LA infinity ⟶ (hx.asBetti A.obj).atl.LA infinity :=
  (hx.spray_lifts A q).toHom

@[reassoc] lemma trim_spray (g : X.Shrink Y) :
    ((hx.asPrim A q).trim (hy.asPrim A q) (g.retag _)).localMap infinity ≫ hy.spray A q =
    hx.spray A q ≫ ((hx.asBetti A.obj).trim (hy.asBetti A.obj) (g.retag _)).localMap infinity := by
  have sq := bettiOut_naturality
    (X:=X) (Y:=Y) (A:=A) (c:=q) (d:=q)
    ((g.retag _).restrict.link (hx.asPrim A q) (hy.asPrim A q))
    ((g.retag _).restrict.link (hx.asBetti A.obj) (hy.asBetti A.obj))
  exact byLiteral <|
    (Wide.Band.Hom.laurent_comp _ _ ((hy.asPrim A q).atl.coords.band infinity) _ _).trans <|
      (congrArg
        (fun f => Wide.Band.Hom.laurent f ((hx.asPrim A q).atl.coords.band infinity)
          ((hy.asBetti A.obj).atl.coords.band infinity))
        sq).trans (Wide.Band.Hom.laurent_comp _ _ ((hx.asBetti A.obj).atl.coords.band infinity) _ _).symm

@[reassoc] lemma prism_spray (s) :
    ((hx.asPrim A q).prism.cut s).localMap infinity ≫ hx.spray A q =
      hx.spray A q ≫ ((hx.asBetti A.obj).prism.cut s).localMap infinity := by
  by_cases hs : IsSector X.star.face s
  · refine local_prismAt (hx.asPrim A q) (hx.asBetti A.obj) _ _
      (K:=X.star.face) Finset.Subset.rfl Finset.Subset.rfl hs ?_
    intro t ε pos
    exact FocusTest.via _ _ (hx.asPrim A q) (hx.asBetti A.obj) pos Finset.Subset.rfl pos
      ((hx.focus_stays X.star.face t ε).spray A q)
      (hx.trim_spray _ A q (X.shrink_focus X.star.face t ε)).symm
  · rw [(hx.asPrim A q).prism_junk hs, (hx.asBetti A.obj).prism_junk hs]
    simp

@[reassoc] lemma unclip_spray (g : X.Clip Y s) :
    ((hx.asPrim A q).unclip (hy.asPrim A q) (g.retag _)).localMap infinity ≫ hx.spray A q =
      hy.spray A q ≫ ((hx.asBetti A.obj).unclip (hy.asBetti A.obj)
        (g.retag _)).localMap infinity :=
  unclip_square (atPlace C infinity) (atPlace C infinity)
    (hx.asPrim A q) (hx.asBetti A.obj) (hy.asPrim A q) (hy.asBetti A.obj)
    (g.retag _) (g.retag _)
    (hx.prism_spray ..) (hy.prism_spray ..) (hx.trim_spray hy _ _ g.toShrink).symm

end Valid
end Ribbon
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
