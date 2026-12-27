module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.QLength
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Motion.Fuel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Motion.Exhibit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canvas.Kit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.System.Criterion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.IntRectScale
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask.Test.Frac
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask.Packing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Motion.Envelope
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Motion.Transport
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.StockEval


/-! ## Calibrating rational mask gauge

The action of integral mask tests, after taking fractions, is the action on
the rational object after exact slice realization, using the integral matrix
of any mobile presentation. Specialize the packing criterion and
P3 exactness test, using Lens at rank-zero entropy defects.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

noncomputable section

namespace BSD.P4.Motion

open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Probe Log P3 P3.Global P3.Vol

namespace Calibration

variable (R : Realization) (U : R.sat.C)

abbrev smoke :=
  QForm.genericFunctor R.sat ⋙ R.sat.slice U

abbrev read :=
  SliceR.frac none ⋙ SliceR.toAb U

abbrev action (t : Mark R) : Global.Action.{1, 0} R.stock.X where
  D := SliceAb t.U
  F := smoke R t.U
  f := (SliceR.toAb t.U).map t.test.qmap
  slope := t.test.band.slope.lo
  slope_pos := t.test.band.slope.pos
  slope_le := t.test.band.slope.le.trans t.test.band.hi_le

abbrev left := R.gauge U 0 ⋙ read R U

abbrev leftUnit := (read R U).mapIso (R.gaugeUnit U 0)

abbrev emit (r : R.A) := (smoke R U).map ((reduced R.stock).act r)

lemma coherent (r : R.A) :
    (read R U).map ((R.sat.over U).map (R.reduce 0 r)) = emit R U r := by
  unfold read
  rw [R.reduce_zero, Functor.comp_map, SliceR.frac_map_over]
  exact (congrArg (R.sat.slice U).map (Lat.generic_integral _
    (R.W.integral_actA r))).symm

@[reassoc] lemma leftUnit_square (r : R.A) :
    (left R U).map (Raw.scalar _ r) ≫ (leftUnit R U).hom =
      (leftUnit R U).hom ≫ emit R U r := by
  erw [← coherent]
  have h := R.evalUnit_scalar (CoeffMod.cyc 0) r
  have e := congrArg (R.sat.over U ⋙ read R U).map h
  rw [Functor.map_comp, Functor.map_comp] at e
  exact e

section
attribute [local instance] Abelian.hasFiniteBiproducts

abbrev build {E : Type*} [Category* E] [Abelian E]
    (W : RObj R.AQ E) (t : Mark R)
    (a : Global.Action.{1, 0} W.X) (hs : a.slope = t.test.band.slope.lo)
    (f : SliceR t.U ⥤ a.D) [f.Additive]
    (u : (R.gauge t.U 0 ⋙ f).obj (Raw.unit _) ≅ a.F.obj W.X)
    (hu : ∀ r, (R.gauge t.U 0 ⋙ f).map (Raw.scalar _ r) ≫ u.hom =
      u.hom ≫ a.F.map ((reduced W).act r))
    (hw : f.map t.twirl ≫ u.hom = u.hom ≫ a.f) : Drive W t :=
  let G := R.gauge t.U 0 ⋙ f
  let H := Raw.toMatP _ ⋙ (reduced W).evalP ⋙ a.F
  let v : H.obj (Raw.unit _) ≅ a.F.obj W.X := a.F.mapIso (reduced W).evalPUnit
  have hv (r) : v.inv ≫ H.map (Raw.scalar _ r) ≫ v.hom = a.F.map ((reduced W).act r) := by
    have e := congrArg a.F.map ((reduced W).evalP_scalar r)
    rw [Functor.map_comp, Functor.map_comp] at e
    exact e
  have h (r) : G.map (Raw.scalar _ r) ≫ (u ≪≫ v.symm).hom =
      (u ≪≫ v.symm).hom ≫ H.map (Raw.scalar _ r) := by
    rw [Iso.trans_hom, Iso.symm_hom, ← Category.assoc, hu, ← hv]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

  let d := Raw.extendIso _ h
  have e : d.hom.app (Raw.unit _) ≫ v.hom = u.hom := by
    erw [Raw.extend_app_unit _ h, Iso.trans_hom, Iso.symm_hom, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
  { a := a
    slope := hs
    read := f
    dial := d
    wind := by erw [← Category.assoc _ _ a.f, e, hw] }
end

abbrev drive (t : Mark R) : Drive R.stock t :=
  build R _ t (action R t) rfl (read R t.U) (leftUnit R t.U)
    (leftUnit_square R t.U) (by
      change (read R t.U).map t.twirl ≫ (read R t.U).map _ =
        (read R t.U).map _ ≫ (read R t.U).map t.nom
      rw [← Functor.map_comp, ← Functor.map_comp, Mark.twirl,
        Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id])

abbrev M := masks (drive R)

/-- Allowed small digits. -/
abbrev small :=
  (R.W.arch.ball 1).preimage R.W.incl

open RAb Stone.Privacy

lemma generate : (small R).span = ⊤ := by
  apply top_unique
  rw [← Subobject.part_le_iff, Subobject.part_top]
  let i := R.embed .base (.of ℤ ℤ)
  rw [← Part.image_le_image_iff i]
  change ((R.field .base).group R.q.up ℤ).part ≤ _
  rw [part_group, ← iSup_ibox]
  let X := ((small R).span.part.image i)
  have hx : X + X = X := by
    unfold X
    rw [← Part.image_add, Subobject.part_add_self]
  apply iSup_le
  intro n
  induction n with
  | zero => rw [ibox_zero]; exact bot_le
  | succ n ih =>
    rw [ibox_add]
    apply le_trans _ hx.le
    apply add_le_add ih
    calc
      _ = (small R).image i := by simpa using (R.V_ibox .base 1).symm
      _ ≤ X := Part.image_mono _ (Part.le_span _)

section
variable {P : Probe} [P.Saturated] {W : QForm P} (A : Subobject W)

abbrev cut (A : Subobject W) : Subobject W.model.src :=
  (rationalCut A).pull (Frac.ι none _)

lemma mem_cut {V : P.C} {x : W.model.src V} :
    (cut A).part x ↔ (rationalCut A).part (Frac.ι none W.model.src x) := by
  rw [cut, Subobject.part_pull]; rfl

lemma ker_cut {V : P.C} {x : W.model.src V} :
    (cut A).part x ↔
      QForm.genericMap (cokernel.π A.arrow) (Frac.ι none W.model.src x) = 0 := by
  have e : rationalCut A = kernelSubobject (QForm.genericMap (cokernel.π A.arrow)) :=
    (ShortComplex.exact_iff_image_eq_kernel _).mp
      ((ShortComplex.cokernelSequence_exact A.arrow).map (QForm.genericFunctor P))
  rw [mem_cut, e, Subobject.part_kernel]
  rfl

lemma saturated {V : P.C} (x : W.model.src V) (n : ℕ) (hn : 0 < n) :
    (cut A).part (n • x) → (cut A).part x := by
  rw [ker_cut, ker_cut]
  have : IsIso (n • 𝟙 (cokernel A.arrow).generic) :=
    (Frac.isLocal_none_iff _).mp (QForm.local_generic _) _ hn

  intro h
  apply RAb.injective (n • 𝟙 _)
  simpa using h

end

lemma goes {E : Type*} [Category* E] [Abelian E] {W : E}
    (a : Global.Action W) {X Y : Subobject W} (h : a.Sends X Y)
    (G : a.D ⥤ AddCommGrpCat)
    (x : G.obj (a.F.obj W))
    (hx : G.map (a.F.map (cokernel.π X.arrow)) x = 0) :
    G.map (a.F.map (cokernel.π Y.arrow)) (G.map a.f x) = 0 := by
  have he := (ShortComplex.cokernelSequence_exact X.arrow).map a.F
  have : Epi ((ShortComplex.cokernelSequence X.arrow).map a.F).g :=
    inferInstanceAs (Epi (a.F.map (cokernel.π X.arrow)))
  have hg := he.g_desc (a.f ≫ a.F.map (cokernel.π Y.arrow)) h
  erw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← hg,
      Functor.map_comp, ConcreteCategory.comp_apply]
  erw [hx, map_zero]

lemma transports {X Y : Subobject R.stock.X} {t : Mark R}
    (h : (action R t).Sends X Y)
    (x : R.W.disc t.U) (hx : (cut X).part x) :
    (cut Y).part (t.test.nom (𝟙 _) x) := by
  rw [ker_cut] at hx ⊢
  erw [← t.test.qmap_apply_ι (𝟙 _) x]
  exact goes (action R t) h (SliceAb.eval (𝟙 t.U)) (Frac.ι none R.W.disc x) hx

abbrev bin := digitTest R.stock.X (small R)

lemma recovers [R.World] : (M R).Recovers (bin R) := by
  intro A δ hδ B _ X Y h U x small hx i
  rw [← mem_cut] at hx ⊢
  refine Mask.packing R A hδ B (cut X) (cut Y) (fun {_} => saturated Y) ?_ x small hx i
  intro U t thin slope
  exact transports R (t := ⟨A, U, t⟩) (h _ (fun _ => id) thin slope)

variable (C : Context)

abbrev price (R : Realization) (v : MatP R.AQ) :=
  QForm.rank (R.stock.evalP.obj v)

def quoteFuel : Fuel C (price C.R) := Classical.choice <| fuel _ (fun e =>
  QForm.rank.iso' (C.R.stock.evalP.mapIso e)) (by
    let W : RObj C.R.A _ := C.R.stockLat.res (Glass.rat C.R).map.f
    intro v
    have h := QForm.rank.iso' ((Lat.rawEvalIso W (Lat.toQFunctor _)).app v)
    exact h.trans (C.R.rankA_proj v).symm)

def loom : Loom C where
  E := QForm C.R.sat
  W := C.R.stock
  r := QForm.rank
  fuel := quoteFuel C
  drive := drive C.R

end Calibration

open Calibration

public theorem criterion (C : Context) (S : System C.supply)
    (generic : ∃ b, ∀ j, QForm.rank (S.hw C.R.stock b j) = 0)
    (path : S.PathCondition)
    (plan : ∀ L : Loom C, ∀ j, 0 ≤ j → Nonempty (Plan L.W L.M L.r S j)) :
    ∀ b j, IsZero (S.hw C.R.stock b j) := by
  let L := loom C
  have pk : S.Packing.{1, 0} C.R.stock QForm.rank QForm.entropy (bin C.R) :=
    packing (fun _ => (QForm.entropy_ne_top _).mpr) (Calibration.recovers C.R) (plan L)
  exact S.global_exact _ (inferInstanceAs (Mono C.R.W.incl)) C.R.W_dim
    _ (generate C.R) generic pk path

end BSD.P4.Motion

end

/-! ## Ink placements on a focused palette -/

noncomputable section
namespace BSD.P4.Motion

open _root_.CategoryTheory CategoryTheory Limits Canvas Rect P3.Global P3.Vol

variable {B : Basin} {p : Cfg} {M : Type} (T : Palette B p M)
  {d J : Type} [Fintype d] [LinearOrder d]

@[expose] public section

variable {b : B.toContext.AxisRegion} (e : Exhibit B b.axes d J)

omit [LinearOrder d] in
lemma fits (j) : Fits (e.D j) b e.focus :=
  ⟨(e.live_all j).trans e.axes_s, e.focus_s⟩

abbrev printAt (j) := T.panel (e.std j) (fits e j)

/-- Palette lifts through every focused pen. -/
def Aboard : Prop :=
  ∀ {d J : Type} [Fintype d] [LinearOrder d] {b : B.toContext.AxisRegion}
    (e : Exhibit B b.axes d J) (q : Pen e.z),
   ∃ Z : Inks p M q.Cat, ∀ j, Nonempty (Z.post (q.F ⋙ Pi.eval _ j) ≅ (printAt T e j).ink)

end

section
variable {b : B.toContext.AxisRegion}

public lemma print_dyed (h : Aboard T) (e : Exhibit B b.axes d J)
    (q : Pen e.z) :
    Dyed q.F (printAt T e) :=
  ⟨⟨_, fun j => T.panel_ready (e.std j) (fits e j)
      ⟨(e.r j).s, (e.r j).pos, fun _ hi => e.factor j hi⟩⟩,
    h e q⟩

end

end BSD.P4.Motion

end
end OAI.NumberTheory.BirchSwinnertonDyer
