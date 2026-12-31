module
import OAI.NumberTheory.Langlands.AG.MorphismsFpqc
import OAI.NumberTheory.Langlands.AG.QC.IsIsoOf
public import OAI.NumberTheory.Langlands.AG.Grass.API

public import OAI.NumberTheory.Langlands.AG.ProjectiveDefs
public import OAI.NumberTheory.Langlands.AG.SmoothDefs
public import OAI.NumberTheory.Langlands.AG.DimensionRelative
public import OAI.NumberTheory.Langlands.AG.Gr.Ac.Quotient
public import OAI.NumberTheory.Langlands.AG.QC.Unit

import OAI.NumberTheory.Langlands.AG.Invert
import OAI.NumberTheory.Langlands.AG.ProjSpace.Lift
import OAI.NumberTheory.Langlands.AG.ProjSpace.Point
import OAI.NumberTheory.Langlands.AG.Affine
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.Trdeg

/-! # Quotients from systems of semi-invariants

Given tests of the same character on an affine space, each with
a gauge (equivariant map from the principal open to the group),
the union of their nonvanishing opens admits smooth pure-dimensional
QP quotient. Use projective coordinates given by the tests.
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.Gr
open Space

variable {k : Type} [Field k] {A B : CommAlgCat.{0} k}
    {G H : Space k} [Gr G] [Gr H] {X Y Z : Space k}


/-- Smooth QP of some pure dimension. -/
structure Stadium (X : Space k) : Prop where
  qp : QP X
  smooth : Smooth (toPt X)
  pure : ∃ d, PureDim X d

/-- Suitable ambient space for constructing quotients. -/
structure Court (X : Space k) : Prop where
  affine : IsAffine X
  smooth : Smooth (toPt X)
  preirreducible : PreirreducibleSpace X.Pt


/-- Elementary geometric closure assertions. -/
class StadiumAPI (k : Type) [Field k] : Prop where
  court_open {X Y : Space k} {f : X ⟶ Y} :
    Court Y → OpenImm f → CompactSpace X.Pt ∧ PreirreducibleSpace X.Pt
  retract {X Y : Space k} {f : X ⟶ Y} {r : Y ⟶ X} :
    f ≫ r = 𝟙 X → IsAffine Y → Smooth (toPt Y) → IsAffine X ∧ Smooth (toPt X)
  league {X : Space k} [Zariski X] (L : QC.Line X) :
    CompactSpace X.Pt → PreirreducibleSpace X.Pt →
    (∀ x : X.Pt, ∃ s : L.sheaf.Sec, x ∈ s.nonvanishing ∧
      IsAffine s.away.space ∧ Smooth (toPt s.away.space)) → Stadium X
  slice {X Y : Space k} {f : X ⟶ Y} :
    Stadium Y → OpenImm f → Stadium X

structure Controls (a : Ac G X) (ι : Type) where
  test {A : CommAlgCat.{0} k} (i : ι) (x : X A) : A
  map_test {A B : CommAlgCat.{0} k} (φ : A ⟶ B) (i x) : test i (X.map φ x) = φ (test i x)
  semi {A : CommAlgCat.{0} k} (g : G A) (x : X A) : ∃ c : Aˣ, ∀ i, test i (a.act g x) = ↑c * test i x
  gauge {A : CommAlgCat.{0} k} (i : ι) (x : X A) (h : IsUnit (test i x)) : G A
  map_gauge {A B : CommAlgCat.{0} k} (φ : A ⟶ B) (i x h h') :
    G.map φ (gauge i x h) = gauge i (X.map φ x) h'
  equiv {A : CommAlgCat.{0} k} (g : G A) (i x h h') :
    gauge i (a.act g x) h' = g * gauge i x h


namespace Controls

variable {ι : Type} {a : Ac G X} (D : Controls a ι)
open QC

def function (i : ι) : (Line.one X).sheaf.Sec where
  eval := D.test i
  naturality φ e := by subst_vars; exact (D.map_test ..).symm

lemma point_mem (i : ι) (x : X A) (q : PrimeSpectrum A) :
    point x q ∈ (D.function i).nonvanishing ↔ D.test i x ∉ q.asIdeal := by
  rw [Sec.point_mem_nonvanishing _ (Line.one X).isLine.isBundle]
  change (∃ f : A →ₗ[A] A, f (D.test i x) ∉ _) ↔ _
  constructor
  · rintro ⟨f,h⟩ e
    simpa using h (by
      simpa using (show f (D.test i x • (1:A)) ∈ q.asIdeal from
        (f.map_smul ..).symm ▸ q.asIdeal.mul_mem_right _ e))
  · exact fun h => ⟨LinearMap.id,h⟩

def instant : Subsp X := X.onSet (⋃ i, (D.function i).nonvanishing)

lemma instant_open : OpenImm D.instant.ι := openImm_onSet (isOpen_iUnion fun _ =>
  Sec.isOpen_nonvanishing _ (Line.one X).isLine.isBundle)

lemma mem_iff (x : X A) :
    D.instant.mem x ↔ ∀ q : PrimeSpectrum A, ∃ i, D.test i x ∉ q.asIdeal := by
  change (∀ q, point x q ∈ ⋃ i, (D.function i).nonvanishing) ↔ _
  simp only [Set.mem_iUnion,D.point_mem]

lemma of_unit {x : X A} {i} (h : IsUnit (D.test i x)) : D.instant.mem x :=
  (D.mem_iff _).mpr fun q => ⟨i,fun e => q.isPrime.ne_top (q.asIdeal.eq_top_of_isUnit_mem e h)⟩

lemma stable : a.Stable D.instant := by
  intro A g x hx
  obtain ⟨c,e⟩ := D.semi g x
  apply (D.mem_iff _).mpr
  intro q
  obtain ⟨i,h⟩ := (D.mem_iff _).mp hx q
  refine ⟨i,?_⟩
  rw [e]
  intro z; apply h
  simpa using q.asIdeal.mul_mem_left (c⁻¹ : Aˣ) z

def display : Ac G D.instant.space := a.restrict D.stable

lemma covered (x : D.instant.space A) :
    ZLocal A fun φ => ∃ i, IsUnit (D.test i (X.map φ x.val)) := by
  intro q
  obtain ⟨i,h⟩ := (D.mem_iff _).mp x.property q
  apply Near.of_away h
  intro B ψ
  refine ⟨i, ?_⟩; rw [map_test]; exact (isUnit_toAway _).map ψ.hom

lemma free [ZariskiSep G] : D.display.Free := by
  intro A g h x e
  have E : a.act g x.val = a.act h x.val := congrArg Subtype.val e
  apply LocEq.eq
  refine (D.covered x).mono ?_
  rintro B φ ⟨i,t⟩
  have eh := congrArg (X.map φ) E
  rw [a.natural,a.natural] at eh
  obtain ⟨c,r⟩ := D.semi (G.map φ h) (X.map φ x.val)
  have u := (r i).symm ▸ (c.isUnit.mul t)
  apply mul_right_cancel (b := D.gauge i _ t)
  simp only [← D.equiv _ _ _ t u, ← D.equiv _ _ _ t (eh.symm ▸ u),eh]


end Controls
end OAI.NumberTheory.Langlands.AG.Gr
end
end
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.Gr
open Space

variable {k : Type} [Field k] {A B : CommAlgCat.{0} k}
    {G H : Space k} [Gr G] [Gr H] {X Y Z : Space k}

namespace Controls
variable {ι : Type} {a : Ac G X} (D : Controls a ι)
open QC

private def songs (i : ι) : (Line.one D.instant.space).sheaf.Sec :=
  (D.function i).pull D.instant.ι

private lemma sung ⦃A : CommAlgCat.{0} k⦄ (x : D.instant.space A) :
    Submodule.span A (Set.range fun i => (D.songs i).eval x) = ⊤ := by
  change Ideal.span (Set.range fun i => D.test i x.val) = ⊤
  by_contra h
  obtain ⟨m,_,l⟩ := Ideal.exists_le_maximal _ h
  obtain ⟨i,t⟩ := (D.mem_iff _).mp x.property ⟨m,inferInstance⟩
  exact t (l (Ideal.subset_span (Set.mem_range_self i)))

private abbrev stereo : D.instant.space ⟶ ProjSpace (pt k) ι :=
  ProjSpace.lift (toPt _) _ D.songs D.sung

private def sound (x : D.instant.space A) :
    (ProjSpace.O1 _ _).sheaf.obj (D.stereo.app x) ≃ₗ[A] A :=
  appEquiv (ProjSpace.liftIso (toPt _) _ D.songs D.sung) x

private lemma sound_coord (x : D.instant.space A) (i : ι) :
    D.sound x ((ProjSpace.coord _ i).eval (D.stereo.app x)) = D.test i x.val :=
  congrArg (fun s => s.eval x) (ProjSpace.liftIso_hom_coord (toPt _) _ D.songs D.sung i)


private lemma stereo_inv : D.display.Invariant D.stereo := by
  intro A g x
  obtain ⟨c,h⟩ := D.semi g x.val
  refine Eq.symm <| ProjSpace.point_ext (Subsingleton.elim _ _) (((D.sound x).trans
    (LinearEquiv.smulOfUnit c)).trans (D.sound _).symm) ?_
  intro i
  rw [LinearEquiv.trans_apply,LinearEquiv.symm_apply_eq,LinearEquiv.trans_apply,
    sound_coord,sound_coord]
  exact (h i).symm

variable [Grass.API]
local instance : IsScheme (ProjSpace (pt k) ι) := Grass.scheme _ _

private abbrev disc : D.display.quot ⟶ ProjSpace (pt k) ι :=
  D.display.desc D.stereo D.stereo_inv

private abbrev note (i : ι) := (ProjSpace.coord _ i).pull D.disc

private lemma echo (i : ι) :
    ptMap D.display.proj ⁻¹' (D.note i).nonvanishing =
      ptMap D.instant.ι ⁻¹' (D.function i).nonvanishing := by
  have hl := (ProjSpace.O1 (pt k) ι).isLine.isBundle
  rw [note, Sec.nonvanishing_pull _ hl, ← Set.preimage_comp,Function.comp_def,← funext (ptMap_comp D.display.proj D.disc)]
  unfold disc
  rw [Ac.proj_desc, ← Sec.nonvanishing_pull _ hl,
    ← Sec.nonvanishing_map_iso _ (ProjSpace.liftIso (toPt _) _ D.songs D.sung),
    ProjSpace.liftIso_hom_coord]
  exact (D.function i).nonvanishing_pull (Line.one _).isLine.isBundle _

private lemma note_unit (i : ι) (x : D.instant.space A) :
    (D.note i).away.mem (D.display.proj.app x) ↔ IsUnit (D.test i x.val) := by
  change (∀ q, point _ q ∈ _) ↔ _
  have h (q : PrimeSpectrum A) :
      point (D.display.proj.app x) q ∈ (D.note i).nonvanishing ↔ D.test i x.val ∉ q.asIdeal := by
    rw [← ptMap_point, ← Set.mem_preimage,D.echo, Set.mem_preimage,ptMap_point]
    exact D.point_mem i _ q
  simp only [h]
  constructor
  · intro m
    by_contra t
    obtain ⟨M,_,e⟩ := Ideal.exists_le_maximal _ (mt Ideal.span_singleton_eq_top.mp t)
    exact m ⟨M,inferInstance⟩ (e (Ideal.subset_span (Set.mem_singleton _)))
  · exact fun m q e => q.isPrime.ne_top (q.asIdeal.eq_top_of_isUnit_mem e m)


omit [Grass.API] in
private lemma retract {b : Ac G Y} {f : Y ⟶ Z} [Zariski Y] [ZariskiSep Z]
    (t : b.IsTorsor f) {h : Y ⟶ G} (e : b.Equivariant (.regular G) h) :
    ∃ r, r ≫ f = 𝟙 Z := by
  let n : Y ⟶ Y := {
    app y := b.act (h.app y)⁻¹ y
    naturality φ y := by rw [b.natural, Space.Hom.naturality, base_inv] }
  have i : b.Invariant n := by
    intro A g y
    change b.act (h.app _)⁻¹ _ = b.act _ _
    rw [e, Ac.regular_act, mul_inv_rev, Ac.mul_act, Ac.inv_act]
  obtain ⟨r,hr⟩ := t.exists_desc n i
  refine ⟨r, t.surj.hom_ext ?_⟩
  rw [← Category.assoc,hr,Category.comp_id]
  exact Space.hom_ext (fun _ y => t.inv _ y)

private lemma hall [StadiumAPI k] [Zariski G] (c : Court X) (i : ι) :
    IsAffine (D.note i).away.space ∧ Smooth (toPt (D.note i).away.space) := by
  let j := (D.note i).away.ι
  let q := D.display.proj
  have o : OpenImm j := openImm_onSet ((D.note i).isOpen_nonvanishing
    ((ProjSpace.O1 _ _).isLine.isBundle.pull D.disc))
  have op := o.base (pb.isPullback q j).flip
  let w := pb.fst q j ≫ D.instant.ι
  have m := op.comp D.instant_open
  have : Mono w := m.mono

  have u {A : CommAlgCat.{0} k} (x : pb q j A) : IsUnit (D.test i (w.app x)) := by
    apply (D.note_unit i x.val.1).mp
    change (D.note i).away.mem (q.app x.val.1)
    rw [x.property]
    exact x.val.2.property
  have a : IsAffine (pb q j) := by
    refine IsAffine.of_range_units w (fun x (_ : Unit) => D.test i x)
      (fun _ _ _ => D.map_test ..) ?_ c.affine
    intro A x
    exact ⟨by rintro ⟨y,rfl⟩ _; exact u y, fun h =>
      let y : D.instant.space A := ⟨x,D.of_unit (h ())⟩
      ⟨⟨(y,⟨q.app y,(D.note_unit i y).mpr (h ())⟩),rfl⟩,rfl⟩⟩
  let h : pb q j ⟶ G := {
    app x := D.gauge i (w.app x) (u x)
    naturality φ x := by simp only [Space.Hom.naturality]; exact (D.map_gauge ..).symm }
  have := a.scheme
  have := c.affine.scheme
  have := D.instant_open.scheme
  have t : (D.display.pb D.display.inv_proj j).IsTorsor (pb.snd q j) :=
    D.free.quot.of_isPullback (pb.isPullback q j) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  have : ZariskiSep (D.note i).away.space :=
    ⟨fun e => Subtype.ext ((e.app j).eq)⟩
  obtain ⟨r,e⟩ := retract (h := h) t (fun _ _ _ => D.equiv ..)
  exact StadiumAPI.retract e a (m.etale.smooth.comp c.smooth)


public lemma stadium [StadiumAPI k] [Zariski G] (c : Court X) : Stadium D.display.quot := by
  obtain ⟨_,_⟩ := StadiumAPI.court_open c D.instant_open
  have surj := D.display.surj_proj.fpqc.pt
  refine StadiumAPI.league ((ProjSpace.O1 _ _).pull D.disc)
    (surj.compactSpace (continuous_ptMap _))
    (surj.preirreducibleSpace (continuous_ptMap _)) ?_
  intro z
  obtain ⟨x,rfl⟩ := surj z
  have : ptMap D.instant.ι x ∈ ⋃ i, (D.function i).nonvanishing :=
    (range_ptMap_onSet _).le ⟨x,rfl⟩
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp this
  exact ⟨D.note i, show x ∈ ptMap D.display.proj ⁻¹' _ from
    (D.echo i).ge hi, D.hall c i⟩


public lemma certify [StadiumAPI k] [Zariski G] (c : Court X)
    {b : Ac G Y} {f : Y ⟶ X}
    (m : OpenImm f) (e : b.Equivariant a f)
    (cover : ∀ ⦃A⦄ (y : Y A) (q : PrimeSpectrum A), ∃ i, D.test i (f.app y) ∉ q.asIdeal) :
    b.IsTorsor b.proj ∧ Stadium b.quot := by
  let i : Y ⟶ D.instant.space := {
    app y := ⟨f.app y,(D.mem_iff _).mpr (cover y)⟩
    naturality _ _ := Subtype.ext (f.naturality ..) }
  have o : OpenImm i :=
    .of_comp (g := D.instant.ι) m
  have h : b.Equivariant D.display i := fun _ _ _ => Subtype.ext (e _ _)
  have := c.affine.scheme
  have := D.instant_open.scheme
  have := m.scheme
  have t := (D.free.of_equivariant h).quot
  refine ⟨t, StadiumAPI.slice (f := b.quotMap _ i h) (D.stadium c) ?_⟩
  have sq := t.isPullback D.free.quot h (b.proj_quotMap _ i h).symm
  exact TargetLocal.of_surj OpenImm (relZariski _) D.display.surj_proj
    (BaseStable.factor OpenImm sq.flip o (pb.isPullback ..) (𝟙 _) (Category.id_comp _))

end OAI.NumberTheory.Langlands.AG.Gr.Controls
