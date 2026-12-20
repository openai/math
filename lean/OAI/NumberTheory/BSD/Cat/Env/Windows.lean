module

public import OAI.NumberTheory.BSD.Cat.Env.TensorData
public import OAI.NumberTheory.BSD.Cat.Env.Interval
public import OAI.NumberTheory.BSD.C09.Chart.WindowOps
public import OAI.NumberTheory.BSD.Cat.Sq
import OAI.NumberTheory.BSD.C03.Strict
import OAI.NumberTheory.BSD.Cat.TensorBasic
import OAI.NumberTheory.BSD.Cat.Form.ChartCancel

/-!
# Realizing windows

We can transport strictness between a chart and any realization.
Hence, realizing a window chart, we realize windows as intervals
of the bundles of the original chart.

Also: the full window chart of an essentially small chart is essentially
small.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD

open ShaFiniteness Stage Obj Function Palette

namespace Envelope.Realization

variable {A : AC} {P : Palette A.G} {D : Chart P}

section
variable (R : Realization A D) {x y : P.Expr} (f : R.bundle x ⟶ᵦ R.bundle y)

theorem isStrict_iff :
    f.IsStrict ↔ (D.d x).extd ⊤ = (D.d x).extd f.fiber.ker + (D.d y).extd f.fiber.range := by
  rw [f.isStrict_iff_deg, ← (R.bundle x).deg_top, R.deg, R.deg, R.deg]

theorem isSatMono_iff :
    f.IsSatMono ↔ D.SatMono x y f.fiber := by
  constructor
  · intro h
    refine ⟨R.integral_of_map f, h.injective_fiber, ?_⟩
    rw [(R.isStrict_iff f).mp h.isStrict, Hom.ker_eq_bot.mpr h.injective_fiber,
        Degree.extd_bot, zero_add]
  · intro h
    refine ⟨f.injective_iff.mp h.injective, ?_⟩
    rw [R.isStrict_iff, Hom.ker_eq_bot.mpr h.injective, Degree.extd_bot, zero_add, h.eq]

theorem surjective_iff :
    Surjective f.obj ↔ D.StrictEpi x y f.fiber := by
  rw [f.surjective_iff, R.isStrict_iff]
  constructor
  · rintro ⟨hs, h⟩
    rw [Hom.range_eq_top.mpr h] at hs
    exact ⟨R.integral_of_map f, h, hs⟩
  · rintro ⟨-, h, hs⟩
    rw [Hom.range_eq_top.mpr h]
    exact ⟨hs, h⟩

theorem isSatMono_map {i} (hi : D.SatMono x y i) :
    (R.map hi.integral).IsSatMono :=
  (R.isSatMono_iff _).mpr hi

theorem surjective_map {p} (hp : D.StrictEpi x y p) :
    Surjective (R.map hp.integral).obj :=
  (R.surjective_iff _).mpr hp

end

variable {J : P.Domain} {h : J ≤ D.domain} (R : Realization A (D.windows h))

@[implicit_reducible] def unwin : Realization A D where
  obj x := R.obj (Window.full J x).expr
  link x := R.link _
  free x := R.free _
  degree x := by rw [R.degree, D.windows_d, D.window_full]
  deg' x U := (R.deg (Window.full J x).expr U).trans (by rw [D.windows_d, D.window_full])
  integral_iff' x y f :=
    (R.integral_iff (Window.full J x).expr (Window.full J y).expr f).trans (D.integral_full _)

theorem unwin_bundle (x : P.Expr) :
    R.unwin.bundle x = R.bundle (Window.full J x).expr := rfl

theorem isIntervalOf_win {X : A.G.Obj} (w : J.Win X) :
    (R.bundle w.expr).IsIntervalOf (R.unwin.bundle w.x) :=
  .of_arrows _ _ (R.isSatMono_map (D.satMono_span h w))
    (R.surjective_map (D.strictEpi_span h w))

theorem Generates.unwin {R : Realization A (D.windows h)}
    (hg : R.Generates) : R.unwin.Generates := by
  intro B
  obtain ⟨⟨_, w⟩, hw⟩ := hg B
  exact ⟨_, hw.trans (R.isIntervalOf_win w)⟩

end Envelope.Realization

namespace Chart

variable {G : Stage} [G.Full] {P : Palette G} {D : Chart P}

/-- Choose skeleta for the underlying stage and the category of
expressions. It suffices to consider windows with both expression and output
in those skeleta, because the regularity predicate respects isomorphism. -/
theorem EssSmall.win [G.Bounded] (h : D.EssSmall) : D.win.EssSmall := by
  obtain ⟨I, x, hx⟩ := h
  obtain ⟨J, Y, hY⟩ := Bounded.skeleton (C := G)
  let K := Σ i j, { q : (P.obj (x i)).Subquot (Y j) //
    (D.d (x i)).reg (q.pull ⊥) ∧ (D.d (x i)).reg (q.pull ⊤) }
  let v (k : K) : D.Win (Y k.2.1) := ⟨x k.1, k.2.2.1, k.2.2.2.1, k.2.2.2.2⟩
  refine ⟨K, fun k => (v k).expr, ?_⟩
  rintro ⟨X, w⟩
  obtain ⟨i, e, he⟩ := hx w.x
  obtain ⟨j, ⟨d⟩⟩ := hY X
  let q := (Subquot.iso e).trans (w.q.trans (Subquot.iso d))
  have sq : q.SqIso w.q e d.symm := by
    intro a y
    simp only [q, Subquot.trans_r, Subquot.iso_r, exists_eq_left']
    constructor
    · rintro ⟨b, hb, rfl⟩
      rwa [d.symm_apply_apply]
    · exact fun hy => ⟨_, hy, d.apply_symm_apply y⟩
  have qb : (D.d (x i)).reg (q.pull ⊥) := by
    rw [← he.reg_cut, sq.cut_pull, map_bot]
    exact w.bot
  have qt : (D.d (x i)).reg (q.pull ⊤) := by
    rw [← he.reg_cut, sq.cut_pull, map_top]
    exact w.top
  let k : K := ⟨i, j, q, qb, qt⟩
  exact ⟨k, d.symm, he.window le_rfl (v k) w sq⟩

end Chart

/-! ### Extending coherence to windows

Given a tensor rule on windows, extending the original rule and
preserving saturated monos and strict epis, we check coherence by
passing through a numerator for each window. The generic constraint
isomorphisms from the ambient stage are natural, including across
different palettes. Thus we can use cancellation of integral arrows
against saturated monos (to transfer from originals to numerators), then
against strict epis (from numerators to windows).
-/

namespace Palette.TensorData

variable {G : Stage} [G.Tensor] {P Q : Palette G}

section
variable (T : P.TensorData) (S : Q.TensorData)
  {x y z : P.Expr} {x' y' z' : Q.Expr}
  (f : P.obj x ⟶ₒ Q.obj x') (g : P.obj y ⟶ₒ Q.obj y') (h : P.obj z ⟶ₒ Q.obj z')

/-- Tensoring arrows between two palettes. -/
def mix (f : P.obj x ⟶ₒ Q.obj x') (g : P.obj y ⟶ₒ Q.obj y') :
    P.obj (T.mul.obj x y) ⟶ₒ Q.obj (S.mul.obj x' y') :=
  (S.mul.iso x' y').symm.hom ∘ₒ f ⊗ₕ g ∘ₒ (T.mul.iso x y).hom

theorem mix_sq :
    Sq (T.mul.iso x y).hom (S.mul.iso x' y').hom (T.mix S f g) (f ⊗ₕ g) :=
  Sq.of_apply fun _ => (S.mul.iso x' y').apply_symm_apply _

theorem mix_assoc :
    Sq (T.assocIso x y z).hom (S.assocIso x' y' z').hom
      (T.mix S (T.mix S f g) h) (T.mix S f (T.mix S g h)) :=
  let a := (T.mix_sq S (T.mix S f g) h).vert ((T.mix_sq S f g).tens (Sq.vid h))
  let e := (T.mul.iso x _).trans ((Iso.refl _).tens (T.mul.iso y z))
  let e' := (S.mul.iso x' _).trans ((Iso.refl _).tens (S.mul.iso y' z'))
  have b : Sq e.hom e'.hom (T.mix S f (T.mix S g h)) (f ⊗ₕ g ⊗ₕ h) :=
    (T.mix_sq S f (T.mix S g h)).vert ((Sq.vid f).tens (T.mix_sq S g h))
  a.vert ((assoc_sq f g h).vert b.vinv)

theorem mix_braid :
    Sq (T.braidIso x y).hom (S.braidIso x' y').hom (T.mix S f g) (T.mix S g f) :=
  (T.mix_sq S f g).vert ((braid_sq f g).vert (T.mix_sq S g f).vinv)

variable {i : P.obj T.unit ⟶ₒ Q.obj S.unit}
  (hi : Sq T.unitIso.hom S.unitIso.hom i G.unit.id)

include hi

theorem mix_unitLeft :
    Sq (T.unitLeftIso x).hom (S.unitLeftIso x').hom (T.mix S i f) f :=
  ((T.mix_sq S i f).vert (hi.tens (Sq.vid f))).vert (unitLeft_sq f)

theorem mix_unitRight :
    Sq (T.unitRightIso x).hom (S.unitRightIso x').hom (T.mix S f i) f :=
  ((T.mix_sq S f i).vert ((Sq.vid f).tens hi)).vert (unitRight_sq f)

end

variable [G.Full] {D : Chart P}

abbrev winExpr (D : Chart P) (x : P.Expr) : D.domain.palette.Expr :=
  (Window.full D.domain x).expr

@[implicit_reducible] def win (T : P.TensorData)
    (W : D.domain.palette.Warp D.domain.palette D.domain.palette) :
    D.domain.palette.TensorData where
  unit := winExpr D T.unit
  unitIso := T.unitIso
  mul := W

structure WinTest (T : P.TensorData)
    (W : D.domain.palette.Warp D.domain.palette D.domain.palette) : Prop where
  full (x y) :
    D.win.Isom (W.obj (winExpr D x) (winExpr D y)) (winExpr D (T.mul.obj x y))
      ((W.iso (winExpr D x) (winExpr D y)).trans (T.mul.iso x y).symm)
  mono {x y x' y' f g} : D.win.SatMono x x' f → D.win.SatMono y y' g →
    D.win.SatMono _ _ (W.map x y x' y' f g)
  epi {x y x' y' f g} : D.win.StrictEpi x x' f → D.win.StrictEpi y y' g →
    D.win.StrictEpi _ _ (W.map x y x' y' f g)

end Palette.TensorData

end OAI.NumberTheory.BSD
end -- noncomputable section
end -- public section

noncomputable section
namespace OAI.NumberTheory.BSD.Palette.TensorData

open ShaFiniteness Stage Obj

variable {G : Stage} [G.Full] {P : Palette G} {D : Chart P}

private structure Span (a : D.domain.palette.Expr) where
  x : P.Expr
  n : D.domain.palette.Expr
  i : D.domain.palette.obj n ⟶ₒ P.obj x
  p : D.domain.palette.obj n ⟶ₒ D.domain.palette.obj a
  mono : D.win.SatMono n (winExpr D x) i
  epi : D.win.StrictEpi n a p

private def span (a : D.domain.palette.Expr) : Span a :=
  let w := a.2
  ⟨w.x, w.span.expr, w.q.incl, w.q.proj, D.satMono_span le_rfl w, D.strictEpi_span le_rfl w⟩

variable {a b : D.domain.palette.Expr}

private theorem pass (A : Span a) (B : Span b)
    {f : P.obj A.x ⟶ₒ P.obj B.x} (hf : D.Integral A.x B.x f)
    {g : D.domain.palette.obj A.n ⟶ₒ D.domain.palette.obj B.n}
    {h : D.domain.palette.obj a ⟶ₒ D.domain.palette.obj b}
    (s : Sq g f A.i B.i) (t : Sq g h A.p B.p) : D.win.Integral a b h := by
  have k : D.win.Integral (winExpr D A.x) (winExpr D B.x) f := (D.integral_full _).mpr hf
  have l : D.win.Integral A.n B.n g :=
    B.mono.integral_comp.mp (s.w ▸ k.comp A.mono.integral)
  exact A.epi.integral_comp.mp (t.w.symm ▸ B.epi.integral.comp l)

private theorem pass_iso (A : Span a) (B : Span b)
    {f : P.obj A.x ≅ₒ P.obj B.x} (hf : D.Isom A.x B.x f)
    {g : D.domain.palette.obj A.n ≅ₒ D.domain.palette.obj B.n}
    {h : D.domain.palette.obj a ≅ₒ D.domain.palette.obj b}
    (s : Sq g.hom f.hom A.i B.i) (t : Sq g.hom h.hom A.p B.p) : D.win.Isom a b h :=
  ⟨pass A B hf.hom s t, pass B A hf.symm_hom s.vinv t.vinv⟩

variable [G.Tensor] {T : P.TensorData} {W : D.domain.palette.Warp D.domain.palette D.domain.palette}
  (H : T.WinTest W)

private def one (T : P.TensorData) : Span (winExpr D T.unit) where
  x := T.unit
  n := winExpr D T.unit
  i := (P.obj T.unit).id
  p := (P.obj T.unit).id
  mono := D.win.satMono_id _
  epi := D.win.strictEpi_id _

include H

private def weave (A : Span a) (B : Span b) : Span (W.obj a b) where
  x := T.mul.obj A.x B.x
  n := W.obj A.n B.n
  i := (T.win W).mix T A.i B.i
  p := (T.win W).mix (T.win W) A.p B.p
  mono := by
    have s := (H.full A.x B.x).satMono.comp (H.mono A.mono B.mono)
    rw [Iso.trans_hom, Warp.map, Hom.assoc, ← Hom.assoc (W.iso _ _).hom,
      Iso.hom_symm_comp, Hom.id_comp] at s
    exact s
  epi := H.epi A.epi B.epi

public theorem Coherent.win (h : T.Coherent D) : (T.win W).Coherent D.win where
  assoc a b c :=
    let A := span a
    let B := span b
    let C := span c
    pass_iso (weave H (weave H A B) C) (weave H A (weave H B C)) (h.assoc A.x B.x C.x)
      ((T.win W).mix_assoc T A.i B.i C.i) ((T.win W).mix_assoc (T.win W) A.p B.p C.p)
  braid a b :=
    let A := span a
    let B := span b
    pass_iso (weave H A B) (weave H B A) (h.braid A.x B.x)
      ((T.win W).mix_braid T A.i B.i) ((T.win W).mix_braid (T.win W) A.p B.p)
  unitLeft a :=
    let A := span a
    pass_iso (weave H (one T) A) A (h.unitLeft A.x)
      ((T.win W).mix_unitLeft T A.i (Sq.hid T.unitIso.hom))
      ((T.win W).mix_unitLeft (T.win W) A.p (Sq.hid (T.win W).unitIso.hom))
  unitRight a :=
    let A := span a
    pass_iso (weave H A (one T)) A (h.unitRight A.x)
      ((T.win W).mix_unitRight T A.i (Sq.hid T.unitIso.hom))
      ((T.win W).mix_unitRight (T.win W) A.p (Sq.hid (T.win W).unitIso.hom))

end OAI.NumberTheory.BSD.Palette.TensorData

namespace OAI.NumberTheory.BSD.Envelope.Realization

open ShaFiniteness Stage Obj Palette.TensorData

variable {A : AC} [A.Tensor] {P : Palette A.G} {D : Chart P} {T : P.TensorData}
  {W : D.domain.palette.Warp D.domain.palette D.domain.palette}
  {R : Realization A D.win}

public theorem Tensor.unwin (h : R.Tensor (T.win W)) (H : T.WinTest W) :
    R.unwin.Tensor T where
  unit := h.unit
  tens x y := by
    let f := R.mapIso (H.full x y)
    let b := W.iso (winExpr D x) (winExpr D y)
    let e := b.trans (T.mul.iso x y).symm
    refine ⟨f.symm.trans (h.tensIso _ _), Iso.ext fun z => ?_⟩
    change b (e.symm z) = T.mul.iso x y z
    exact (T.mul.iso x y).symm.injective
      ((e.apply_symm_apply z).trans ((T.mul.iso x y).symm_apply_apply z).symm)

end OAI.NumberTheory.BSD.Envelope.Realization
