module
public import OAI.NumberTheory.BSD.RADCOM.C05.Sat.Line
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Cat.UL

/-!
# Ultralimit of defects
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Sat

open OAI.NumberTheory.HeckeWeil.AR Sheet
open scoped Classical

variable {T : Tower}

open Filter Topology

variable {ι : Type*} [Small.{1} ι] {C : ι → Sheet} [∀ i, (C i).Length]
    [UPTheory] {U : Ultrafilter ι}
    {D : GridDom} {W : ∀ i, Grid T (C i)} {w : Grid T (UP U C)}
    {r : Trial T} {F : Face}

theorem Line.defect_ul {f g : ∀ i, (C i).Arr}
    (hf : UP.FitsArr U f) (hg : UP.FitsArr U g) :
    Tendsto (fun i => (Line.mk (f i) (g i)).defect) U
      (𝓝 (Line.mk (UP.arr U f) (UP.arr U g)).defect) := by
  dsimp only [defect]
  rw [← UP.cut_ker hf, ← UP.cut_ker hg, ← UP.cut_im hf]
  exact (UP.cut_len hf.ker).add ((UP.cut_len hg.ker).sub (UP.cut_len hf.im))

/-- Defect on an ultralimit grid is the ultralimit of defects. -/
theorem Trial.Valid.defect_ul (h : r.Valid D F) (d : D.Closed) (u : Grid.IsUL U W D w) :
    Tendsto (fun i => (r.line (W i) F).defect) U (𝓝 (r.line w F).defect) := by
  apply h.cases_shape d
  · intro _ _ _ _ _ _ _ _ _ x y e
    simp only [e]
    rw [u.arrow x.active, u.arrow y.active]
    exact Line.defect_ul (u.fits_arrow x.active) (u.fits_arrow y.active)
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ x y z v e
    have a := u.fits_arrow x.active
    have b := u.fits_arrow y.active
    have c := u.fits_arrow z.active
    have d := u.fits_arrow v.active
    simp only [e, Line.fork]
    rw [u.arrow x.active, u.arrow y.active, u.arrow z.active, u.arrow v.active,
      ← UP.arr_pair a b, ← UP.arr_neg c, ← UP.arr_copair c.neg d]
    exact Line.defect_ul (a.pair b) (c.neg.copair d)

theorem Smooth.ul [∀ i, (C i).Reg] [∀ i, (C i).Linear KB] [T.BasicLaws]
    (h : ∀ᶠ i in (U : Filter ι), Smooth D (W i)) (d : D.Closed) (u : Grid.IsUL U W D w) :
    Smooth D w where
  toLaws := u.laws d (h.mono fun _ => Smooth.toLaws)
  mem {F A p} hf ha hp hm := by
    have hb := d.wall.step ha hp
    change w.arrow (.wall F p A) = _
    rw [u.arrow (.wall hf ha hp), u.X hf ha, u.X hf hb,
      ← UP.arr_zero (u.fits_X hf ha) (u.fits_X hf hb)]
    exact UP.arr_congr (h.mono fun _ hi => hi.mem hf ha hp hm)
  alt {F A _ q} hf ha hp hm hq he := by
    change (w.arrow (.wall F q A)).Iso
    rw [u.arrow (.wall hf ha hq)]
    exact UP.arr_iso (u.fits_arrow (.wall hf ha hq))
      (h.mono fun _ hi => hi.alt hf ha hp hm hq he)

/-- Pass left exact sequences to ultralimit grids. -/
theorem Left.ul {Y Z : ∀ i, Grid T (C i)} {y z : Grid T (UP U C)}
    (h : ∀ i, Left D (W i) (Y i) (Z i))
    (d : D.Closed)
    (uw : Grid.IsUL U W D w)
    (uy : Grid.IsUL U Y D y)
    (uz : Grid.IsUL U Z D z) :
    Left D w y z := by
  choose f g hf hg e using h
  have f := Eventually.of_forall (f := (U : Filter ι)) hf
  have g := Eventually.of_forall (f := (U : Filter ι)) hg
  refine ⟨_, _, uw.hom uy d f, uy.hom uz d g, ?_⟩
  intro F A hf ha
  have a := uw.fits_hom uy f hf ha
  have b := uy.fits_hom uz g hf ha
  exact ⟨UP.arr_mono a (.of_forall fun i => (e i hf ha).1),
    UP.arr_exact a b (.of_forall fun i => (e i hf ha).2)⟩

end OAI.NumberTheory.BSD.RADCOM.C05.Sat
