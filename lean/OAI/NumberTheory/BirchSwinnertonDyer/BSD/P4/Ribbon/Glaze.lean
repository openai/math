module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.StrictEq
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Pane
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TreeWire.Restriction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.GaugeAccessor

/-!
# Final gauge matching argument

Inputs here:

* Spine: pointwise whenever a restriction comes from a tree-wire
  refinement, it agrees with the latter's cell map.
* Clear: the map on a band from the mirror is an isomorphism
  supported (both ways) on the axes of X.

To justify our gauge choices we compare the mirror and X through
a common raise, using restriction in both cases. At the band the
`X → raise` map is also an isomorphism, by reset, avoiding that
band's place. As this comparison diagram commutes (in restriction
calculus), `Choice.exact_match` applies.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon

open _root_.CategoryTheory CategoryTheory Wide.Band.Hom

variable {X Y Z : Ribbon} {C : Context} {v w : Place ℚ}

/-- No cost at a band off the reset place. -/
lemma Reset.fits_away (h : Reset X Y w) (hx : X.Valid C) (hy : Y.Valid C) (e : v ≠ w) :
    ((res C X Y).localMap v).Fits 1 := by
  have k := h.fits hx hy v
  rwa [resetShift_away X Y e] at k

lemma Reset.strictIso_away (h : Reset X Y w) (hx : X.Valid C) (hy : Y.Valid C) (e : v ≠ w) :
    ((res C X Y).localMap v).StrictIso := by
  have i := h.link hx hy
  have j := h.symm.link hy hx
  exact .of_inv (h.fits_away hx hy e) (h.symm.fits_away hy hx e)
    (congrArg (fun f => f.localMap v) (i.cancel j))
    (congrArg (fun f => f.localMap v) (j.cancel i))

namespace Glaze

@[expose] def Spine (C : Context) :=
  ∀ ⦃X Y : Ribbon⦄, X.Valid C → Y.Valid C → Restrict X Y →
    (X.wireData C).Refines (Y.wireData C) →
    res C X Y = (X.wire C).res (Y.wire C)

lemma app (h : Spine C) (hx : X.Valid C) (hy : Y.Valid C)
    (r : X.Restrict Y) (d : (X.wireData C).Refines (Y.wireData C)) (v k l) :
    ((res C X Y).localMap v).app
      ((r.fits hx hy v).refl k) ((r.fits hx hy v).refl l) =
      ((X.wire C).dressB v k l).res ((Y.wire C).dressB v k l) := by
  have e := congrArg (fun f => f.localMap v) (h hx hy r d)
  rw [congr_app e]
  exact hx.wire.res_app hy.wire d v k l

/-- Convenient name for a band app. -/
abbrev beam (C : Context) {X Y : Ribbon} {v : Place ℚ}
    (f : ((res C X Y).localMap v).Fits 1) (k l : ℝ) :=
  ((res C X Y).localMap v).app (f.refl k) (f.refl l)

lemma beam_comp (i : Link C X Y) (j : Link C Y Z)
    (f : ((res C X Y).localMap v).Fits 1)
    (g : ((res C Y Z).localMap v).Fits 1)
    (p : ((res C X Z).localMap v).Fits 1) (k l : ℝ) :
    beam C f k l ≫ beam C g k l = beam C p k l := by
  unfold beam
  rw [app_app,congr_app (show _ ≫ _ = _ from congrArg (fun f => f.localMap v) (i.comp j))]


lemma refines_pane (X : Ribbon) (C : Context) :
    (X.pane.wireData C).Refines (X.wireData C) := by
  refine ⟨rfl,.of_subset rfl le_rfl ?_⟩
  intro a ha
  obtain ⟨i,m,_⟩ := X.pane.mem_cuts.mp ha
  simp at m

lemma refines_base (r : X.Restrict Y) (e : X.star = Y.star) (C : Context) :
    (X.wireData C).Refines (Y.wireData C) :=
  ⟨r.root,.of_subset r.word ((X.twist_le_twist).mpr r.base) (by
    change X.cuts ⊆ Y.cuts; rw [cuts_of_star e]; exact fun _ h => h)⟩


variable (hx : X.Valid C) (v : Place ℚ)
include hx

lemma mirror_link : Link C (X.mirror v) X :=
  ((Restrict.pane _).link (hx.mirror v) (hx.adjust v.spare)).trans
    ((Reset.adjust _ _).symm.link (hx.adjust v.spare) hx)

lemma mirror_fits : ((res C (X.mirror v) X).localMap v).Fits 1 := by
  have hy := hx.mirror v
  have hz := hx.adjust v.spare
  have i := Restrict.pane (X.adjust v.spare)
  have j := (Reset.adjust X v.spare).symm
  rw [mirror,← (i.link hy hz).comp (j.link hz hx),Wide.Hom.localMap_comp]
  exact (i.fits hy hz v).trans (j.fits_away hz hx (Place.spare_ne v).symm)

abbrev light := beam C (mirror_fits hx v)

open Log

/-- Isomorphism supported in both directions. -/
@[expose] def Clear : Prop :=
  ∀ k l, ∃ _h : IsIso (light hx v k l),
    (light hx v k l).over (C.inBlock (X.axes C)) ∧
    (inv (light hx v k l)).over (C.inBlock (X.axes C))


private lemma basis (k l) :
    ((X.wire C).dressB v k l).basis = Choice.band X C v k l := by
  change (X.basisB C v k l).mask (X.wire C).Valid = _
  rw [Gauge.mask_eq _ hx.wire,basisB_def]


private lemma fixed (sp : Spine C) (hp : X.pane ≠ X) (c : Clear hx v)
    (k l : ℝ) :
    ∃ e, light hx v k l = eqToHom e := by
  have a := Restrict.raise X v.spare
  have b := Restrict.mirror_raise X v hx.pos.le
  have i := refines_base a rfl C
  have j : ((X.mirror v).wireData C).Refines ((X.raise v.spare).wireData C) :=
    (refines_pane _ _).trans
      (refines_base (Restrict.adjust_raise X v.spare hx.pos.le) rfl C)
  have ht : (X.raise v.spare).Valid C := hx.raise _
  have hm : (X.mirror v).Valid C := hx.mirror _
  have ua := app sp hx ht a i v k l
  have ub := app sp hm ht b j v k l
  obtain ⟨hf,h₁,h₂⟩ := c k l
  have turn := (Reset.raise X v.spare).strictIso_away hx ht (Place.spare_ne v).symm
  have := turn.app k l
  rw [ua] at this
  refine Choice.exact_match (hx.dressB v k l) (ht.dressB ..) (hm.dressB ..)
    (i.cellB ..) (j.cellB ..) ?_ (light hx v k l) h₁ h₂ ?_

  · rw [hm.pane_dress (X.pane_mirror v),basis hx]
    exact fun h => (Choice.band_target _ _ hp v k l h).2
  · rw [← ua,← ub]
    exact beam_comp (mirror_link hx v) (a.link hx ht)
      (mirror_fits hx v) (a.fits hx ht v) (b.fits hm ht v) k l

lemma glazed (sp : Spine C) (c : Clear hx v) :
    ((res C (X.mirror v) X).localMap v).StrictEq := by
  by_cases hp : X.pane = X
  · have e : X.mirror v = X := by rw [← hp,mirror_pane]
    rw [e,res_self hx]
    exact StrictEq.id _
  · have g := fixed hx v sp hp c
    exact StrictEq.of_app (mirror_fits hx v) (fun k l => (g k l).choose)
      (fun k l => (g k l).choose_spec)

end Glaze
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon
