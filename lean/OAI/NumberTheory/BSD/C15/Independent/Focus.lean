module

public import OAI.NumberTheory.BSD.C15.Independent.Vanishing
public import OAI.NumberTheory.BSD.C15.Independent.Geometry
public import OAI.NumberTheory.BSD.C15.Pencil.Basic
public import OAI.NumberTheory.BSD.C15.PK.Sections
public import OAI.NumberTheory.BSD.AG.Marks.API
public import OAI.NumberTheory.BSD.AG.Unary.MarkDefs
import OAI.NumberTheory.BSD.AG.Unary.MarkLemma
public import OAI.NumberTheory.BSD.AG.Marks.Bridge
public import OAI.NumberTheory.BSD.AG.Metric.PointAPI
import OAI.NumberTheory.BSD.AG.Curve.Coord
import OAI.NumberTheory.BSD.AG.Stage.SubBasic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C15.Independent
open PK Mixed AG FMat RankCircuits.EC
open scoped ComplexOrder

-- Performance: avoid failing Kalg scalar restriction.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem
  IntermediateField.instAlgebraSubtypeMem

variable (X : Case)

theorem color_z (i) : (z X i).color = .E := (slot_valid ..).color_z

theorem ag_z (i) : AGRow false .E (z X i).row := by
  rw [← color_z X i]
  exact (z X i).agRow

variable (v : Fin X.a → ℤ)

theorem relation_ag : AGRow false .E (relation X v) :=
  .sum fun i _ => (ag_z X i).zsmul _

section Stage

private abbrev K := LR.of Kalg

/-- Prescribe marker coordinates, using aligned-color rows to avoid casts. -/
private theorem exists_stage [AG.EncodeAPI] (E : Geo) (J : Scope) (c : Color)
    (hc : ∀ j ∈ J, j.color = c) (P : Axis → Curve (c.geo E) K) :
    ∃ p : MarkPoint, ∀ j ∈ J,
      stage.row E Kalg.I false J c j.row (p.eval E false J) = P j := by
  have per (j : J) : ∃ Q : Curve (j.val.color.geo E) K,
      ∀ x : stage E Kalg false J K, x.2 j = Q →
        stage.row E Kalg.I false J c j.val.row x = P j := by
    have := hc j j.2
    subst c
    exact ⟨P j, by intro x h; rwa [stage.row_axis, stage.coord_false_apply x j.2]⟩
  choose Q hQ using per
  obtain ⟨p,hp⟩ := eval_surj (E := E) (t := false) (J := J) (RingHom.id _, Q) rfl
  exact ⟨p, fun j hj => hQ ⟨j,hj⟩ _ (by rw [hp])⟩

variable (P : Fin X.a → ShaFiniteness.Algebraic X.E)

private abbrev reads (p : MarkPoint) : Prop :=
  ∀ i : Fin X.a,
    stage.row X.E Kalg.I false (markers X) .E (z X i).row
      (p.eval X.E false (markers X)) = Curve.ofDefined X.E ShaFiniteness.alg (P i)

private theorem exists_reads [EncodeAPI] : ∃ p, reads X P p := by
  obtain ⟨p,hp⟩ := exists_stage X.E (markers X) .E (coords_frame X).unif_z.1
    (fun j => Curve.ofDefined X.E ShaFiniteness.alg (P (label X j).1))
  refine ⟨p, fun i => (hp _ (z_mem X i)).trans ?_⟩
  simp [z]

variable [Curve.CoordAPI]

private theorem coords_defined [Curve.PtAPI] (E : Geo)
    {Q : ShaFiniteness.Algebraic E} (h : Q ≠ 0) :
    Curve.Z E (Curve.ofDefined E ShaFiniteness.alg Q) = 1 ∧
    Curve.X E (Curve.ofDefined E ShaFiniteness.alg Q) = Weier.X.value Q ∧
    Curve.Y E (Curve.ofDefined E ShaFiniteness.alg Q) = Weier.Y.value Q := by
  have hc := Curve.coords_map (S := .of ℂ) (Curve.ofDefined E ShaFiniteness.alg Q)
    ShaFiniteness.alg.val.toRingHom
  have hm : (Curve E).map (S := .of ℂ) ShaFiniteness.alg.val.toRingHom
      (Curve.ofDefined E ShaFiniteness.alg Q) = Curve.ofPt E Q :=
    Curve.test_ofDefined ..
  rw [hm] at hc
  obtain ⟨hz,hx,hy⟩ := Curve.coords_ofPt E (show (Q : Pt) ≠ 0 from fun e => h (Subtype.ext e))
  exact ⟨Subtype.ext (hc.1.symm.trans hz),
    Subtype.ext (hc.2.1.symm.trans hx), Subtype.ext (hc.2.2.symm.trans hy)⟩

variable [EncodeAPI] {p : MarkPoint}

private theorem eval_relation (hp : reads X P p)
    (h : ∑ i, v i • P i = 0) :
    rowZ X.E .E (relation X v) p = 0 := by
  obtain ⟨_,hz,-⟩ := row_coords X.E (relation_ag X v) (relation_good X v).2 p
  rw [hz, relation, stage.row_sum (fun i _ => (ag_z X i).zsmul _), Hom.sum_apply]
  simp only [stage.row_zsmul (ag_z X _), Hom.zsmul_apply, hp,
    ← map_zsmul, ← map_sum, h, map_zero, Curve.CoordAPI.Z_zero, mul_zero]

private theorem eval_zero (hp : reads X P p) (i) (h : P i = 0) :
    markZ X.E (z X i) p = 0 ∧ markX X.E (z X i) p ≠ 0 := by
  obtain ⟨u,hz,hx,-⟩ := row_coords X.E (ag_z X i) (z_good X i).2 p
  rw [markZ, markX, color_z, hz, hx, hp, h, map_zero]
  simp

private theorem eval_affine [Curve.PtAPI] (hp : reads X P p) (i) (h : P i ≠ 0) :
    markZ X.E (z X i) p ≠ 0 ∧
    (markX X.E (z X i) - Weier.X.value (P i) • markZ X.E (z X i)^2) p = 0 ∧
    (markY X.E (z X i) - Weier.Y.value (P i) • markZ X.E (z X i)^3) p = 0 := by
  obtain ⟨u,hz,hx,hy⟩ := row_coords X.E (ag_z X i) (z_good X i).2 p
  obtain ⟨z',x',y'⟩ := coords_defined X.E h
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul,
    markZ, markX, markY, color_z, hz, hx, hy, hp]
  erw [z', x', y', mul_one]
  exact ⟨u.ne_zero, sub_eq_zero.mpr (mul_comm ..), sub_eq_zero.mpr (mul_comm ..)⟩

end Stage

variable [SectionsAPI] [MarkAPI]

omit [SectionsAPI] in
theorem rowZ_sec {E : Geo} {J : Scope} {x : MarkRow}
    (hx : AGRow false .E x) (hg : GoodRowIn J .E x) :
    (sectionsPK E J none).Sec (outer x) (rowZ E .E x) :=
  secPK_none hx.outer hg.outer.2 (outer_nonneg _)
    (rowZ_mem E hx hx.toBlockRow.pureRow_E)

abbrev S := sectionsPK X.E (markers X) none

variable {X}
variable (T : Test (S X)) (P : Fin X.a → ShaFiniteness.Algebraic X.E)

/-- Vanishing of each coordinate test. -/
def Supported : Prop :=
  ∀ i (c : Weier), T.Vanishes (c.weight (z X i)) (c.testAt X.E (z X i) (P i))

/-- Cancellation after multiplying by sections of weight twice any
(square of an) integral marker row. -/
def Cancels : Prop :=
  ∀ x, AGRow false .E x → GoodRowIn (markers X) .E x →
    T.Detecting (2 • outer x)

private def reading (X : Case) (p : MarkPoint) : Reading (S X) Kalg where
  read := Pi.evalAlgHom Kalg (fun _ => Kalg) p
  constant c := secPK_const (pkInt_none c)

variable {T P} {p : MarkPoint}

private theorem focused_zero :
    T.Focused (reading X p) 0 := by
  apply Test.Focused.zero
  intro s hs
  have := hs.mem
  rw [sections_zero, Submodule.mem_one] at this
  obtain ⟨c,hc⟩ := this
  exact ⟨c,hc.symm⟩

private theorem focused_add {I J : Scope} {a b : Width}
    (ha : T.Focused (reading X p) a) (hb : T.Focused (reading X p) b)
    (hi : a.In I) (hj : b.In J) (hd : Disjoint I J) :
    T.Focused (reading X p) (a+b) := by
  apply ha.add hb
  intro s hs
  obtain ⟨_,hx,-⟩ := ha
  obtain ⟨_,hy,-⟩ := hb
  have := hs.mem
  rw [sections_add_of_disjoint _ hx.raw hy.raw hi hj hd,
    Submodule.mul_eq_span_mul_set] at this
  exact Submodule.span_mono (Set.image2_subset
    (fun _ => secPK_none hx.raw hx.scope hx.nonneg)
    (fun _ => secPK_none hy.raw hy.scope hy.nonneg)) this

variable [EncodeAPI] [Curve.CoordAPI] [Curve.PtAPI] [ToSAPI]

private theorem focused_axis (hp : reads X P p) (hs : Supported T P) (i n) :
    T.Focused (reading X p) ((2*n : ℕ) • (z X i).sq) := by
  have hz : (S X).Sec (z X i).sq (markZ X.E (z X i)) :=
    secPK_none (z X i).rawWidth (z_good X i).outer.2 (outer_nonneg _) (markZ_mem ..)
  have same (k : ℕ) {f} (hf : f ∈ sections X.E false (k • (z X i).sq)) :=
    secPK_none (hz.pow k).raw (hz.pow k).scope (hz.pow k).nonneg hf
  apply Test.focused_even _ hz (same _ (markX_mem ..)) (same _ (markY_mem ..))
  · exact fun _ hf => mem_span_monomials hf.mem
  · have vx := hs i .X
    have vy := hs i .Y
    by_cases h : P i = 0
    · obtain ⟨z',x'⟩ := eval_zero X P hp i h
      rw [Weier.testAt, h, Weier.coord_zero] at vx
      exact .inl ⟨z',x',vx⟩
    · obtain ⟨z',x',y'⟩ := eval_affine X P hp i h
      rw [Weier.testAt, Weier.coord_some _ h] at vx vy
      exact .inr ⟨z',_,_,⟨x',vx⟩,y',vy⟩

private theorem focused_diag (hp : reads X P p) (hs : Supported T P) (n : ℕ) (J) :
    T.Focused (reading X p) ((2*n) • ∑ j ∈ J, (z X j).sq) := by
  induction J using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, smul_zero]
    exact focused_zero
  | @insert i J hi ih =>
    rw [Finset.sum_insert hi, smul_add]
    apply focused_add (focused_axis hp hs i n) ih
      ((In.sq (Finset.mem_singleton_self _)).smul _)
      ((In.sum fun _ hj => In.sq (Finset.mem_image_of_mem _ hj)).smul _)
    rw [Finset.disjoint_singleton_left]
    intro h
    obtain ⟨j,hj,hij⟩ := Finset.mem_image.mp h
    exact hi (z_inj X hij ▸ hj)

theorem relation_vanishes (hc : Cancels T) (hs : Supported T P)
    (h : ∑ i, v i • P i = 0) :
    T.Vanishes (outer (relation X v)) (rowZ X.E .E (relation X v)) := by
  obtain ⟨p,hp⟩ := exists_reads X P
  have hz : (S X).Sec _ _ := rowZ_sec (relation_ag X v) (relation_good X v)
  have hz0 : (reading X p).read (rowZ X.E .E (relation X v)) = 0 :=
    eval_relation X v P hp h
  apply Test.Vanishes.root (n := 4) _ hz (by decide)
  have hf := focused_diag hp hs (2 * mag v) Finset.univ
  simp only [Axis.sq, mul_smul] at hf
  rw [← lagrange v (fun i => (z X i).row), smul_add,
    ← relation, smul_smul] at hf
  apply hf.cancel _ (hz.pow 4) (by rw [map_pow, hz0]; norm_num)
  simp only [Finset.smul_sum]
  refine Test.Detecting.sum _ _ fun i _ => Test.Detecting.sum _ _ fun j _ => ?_
  apply hc
  · exact ((ag_z X j).zsmul _).sub ((ag_z X i).zsmul _)
  · exact ((z_good X j).zsmul _).sub ((z_good X i).zsmul _)

end OAI.NumberTheory.BSD.C15.Independent
