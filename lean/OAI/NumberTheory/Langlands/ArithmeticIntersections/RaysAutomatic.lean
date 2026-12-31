module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RaysProblem
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TrimAPI
public import OAI.NumberTheory.Langlands.LMS.JAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.SolarMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpecVisible
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Reduce
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.BundleEquiv
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TMap.Iso.IsoOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap.Square.SquareBundle
import OAI.NumberTheory.Langlands.RankHom.RankHomLiftScore
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SolarTitsAPI
import OAI.NumberTheory.Langlands.Degree.LovaszUSC
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.LMS.Centered
import OAI.NumberTheory.Langlands.Dilational
import OAI.NumberTheory.Langlands.LMS.Solar.RayRelation

/-!
# The generic comparison in relative realization is automatic

Supplement to Q:realize's necessity direction, in case one would not
already take R823–4 as part of the realization hypothesis.
In *any* realization, even in an arithmetic without density, the
requested-ray cost bound makes these flags visible. Trim; on visible
flags the limiting specialization distance ratios still recover the generic
distance. Thus the isometric correspondence automatically exists.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Set Filter Function
open scoped Ac _root_.Topology
open LMS Arith

namespace Arith
variable {R S : Arith} [Coherent R] [Coherent S]
  {A B : Row R.B} {x : R.generic A}

/-- All levels visible. -/
def Clear (x : R.generic A) : Prop :=
  ∀ t, A.bdl.Visible ((A.toScore x).toScore.ge t)

lemma Clear.act (hx : Clear x) (e : A.Iso B) : Clear (R.generic.act e x) := by
  intro t
  rw [Row.toScore_act, IsoA.ge_score]
  let f := A.bdl.map B.bdl e.bdlObj.hom
  have hf : MapsTo f.push {U | A.bdl.Rational U} {V | B.bdl.Rational V} := by
    intro U (hu : A.bdl.Rational U)
    have h := hu.subbundle.rational_range B.bdl
      ((A.bdl.sat U).incl ≫ₐ e.bdlObj.hom)
    rw [Bundle.map_seq (B := A.bdl), Mor.range_seq, hu.subbundle_map, Sb.range_incl] at h
    exact h
  exact hf.closure f.continuous_push (hx t)

lemma Map.clear_generic (m : Map R S) [IsDense R] (x : R.generic A) :
    Clear (A := m.bundleR.row A) (m.generic x) := by
  intro t
  rw [m.generic_toScore]
  exact m.visible_subCut _ (A.bdl.visible_of_dense _)

lemma clear_of_cost (hx : R.rowCost x < ⊤) : Clear x := by
  have h : A.bdl.degree.lovasz (A.toScore x) ≠ ⊥ := by
    intro h
    rw [rowCost, Degree.cost, h, EReal.neg_bot,
      EReal.coe_mul_top_of_pos (inv_pos.mpr (show 0 < A.dim from A.dimPos.2))] at hx
    exact lt_irrefl _ hx
  intro t
  refine closure_mono ?_ (A.bdl.degree.ge_mem_closure h t)
  exact fun U hU => of_not_not fun hh => hU (Bundle.d_eq_bot.mpr hh)

lemma clear_zero : Clear (0 : R.generic A) :=
  clear_of_cost (by rw [R.rowCost_zero]; exact EReal.coe_lt_top 0)

lemma Clear.shift (hx : Clear x) (r : ℝ) : Clear (shift x r) := by
  intro t
  rw [Row.toScore_shift, Score2.toScore_addConst, Score.ge_addConst]
  exact hx _

lemma clear_act_iff (e : A.Iso B) : Clear (R.generic.act e x) ↔ Clear x :=
  ⟨fun h => R.generic.act_symm_act e x ▸ h.act e.symm, fun h => h.act e⟩

namespace Map
variable (m : Map R S)

omit [Coherent R] [Coherent S] in
lemma lift_row (hm : m.c.IsEquiv) (C : Row S.B) :
    ∃ A : Row R.B, Nonempty ((m.bundleR.row A).Iso C) := by
  obtain ⟨X, ⟨e⟩⟩ := (m.bundle_equiv hm).essSurj C.obj
  have hp : 0 < Bundle.rank (R := R) X :=
    C.rank_pos_bdl.trans_eq ((S.rank_iso (S.gen.iso e.symm)).trans (m.rank_eq _))
  exact ⟨Bundle.row X hp, ⟨⟨e, rfl⟩⟩⟩

lemma lift_clear' (hm : m.c.IsEquiv) (y : S.generic (m.bundleR.row A)) (hy : Clear y) :
    ∃ x : R.generic A, m.generic x = y := by
  let f := m.genericScale.rankHom A.bdl.gen
  have hp : 0 < f.scale := zero_lt_one
  have hf : Isometry f := Isometry.of_dist_eq (m.dist_subCut A.bdl)
  have h : {U | (m.bundle A.bdl).Rational U} ⊆ range f := by
    intro U hu
    obtain ⟨V, _, hv⟩ := m.rationalSurj hm A.bdl U hu
    exact ⟨V, hv⟩
  let Y := (m.bundleR.row A).toScore y
  obtain ⟨X, e⟩ := (f.exists_mapScore_eq_iff Y.toScore hp).mpr fun t =>
    closure_minimal h hf.isClosedEmbedding.isClosed_range (hy t)
  have hX : X.L2 := (f.l2_mapScore_iff hp X).mp (e.symm ▸ Y.l2)
  refine ⟨A.ofScore ⟨X, hX⟩, (m.bundleR.row A).toScore.injective
    (Score2.ext (congrArg Score.ge ?_))⟩
  rw [m.generic_toScore, A.toScore_ofScore]
  exact e

variable {C D : Row S.B} {y : S.generic C} {z : S.generic D}

lemma lift_clear (hm : m.c.IsEquiv) (e : (m.bundleR.row A).Iso C) (hy : Clear y) :
    ∃ x : R.generic A, S.generic.act e (m.generic x) = y := by
  obtain ⟨x, hx⟩ := m.lift_clear' hm _ (hy.act e.symm)
  refine ⟨x, ?_⟩
  rw [hx, S.generic.act_act_symm]

variable [IsDense R]

lemma clear_sum (hm : m.c.IsEquiv) (hy : Clear y) (hz : Clear z) (h : C.Same D) :
    Clear (S.generic.sum h y z) := by
  obtain ⟨A, ⟨e⟩⟩ := m.lift_row hm C
  obtain ⟨B, ⟨f⟩⟩ := m.lift_row hm D
  obtain ⟨x, rfl⟩ := m.lift_clear hm e hy
  obtain ⟨w, rfl⟩ := m.lift_clear hm f hz
  have hc := m.clear_generic (R.generic.sum (A.bdl_same B) x w)
  rw [m.generic.map_sum, LMS.pull_sum, clear_act_iff] at hc
  rw [← S.generic.act_sum e f (Row.bdl_same ..)]
  exact hc.act _

lemma clear_mul (hm : m.c.IsEquiv) (hy : Clear y) (hz : Clear z) :
    Clear (S.generic.mul y z) := by
  obtain ⟨A, ⟨e⟩⟩ := m.lift_row hm C
  obtain ⟨B, ⟨f⟩⟩ := m.lift_row hm D
  obtain ⟨x, rfl⟩ := m.lift_clear hm e hy
  obtain ⟨w, rfl⟩ := m.lift_clear hm f hz
  have hc := m.clear_generic (R.generic.mul x w)
  rw [m.generic.map_mul, LMS.pull_mul, clear_act_iff] at hc
  rw [← S.generic.act_mul e f]
  exact hc.act _

lemma ratio [CompletionTheory.{0}] [JTheory.{0}] [Complete R] [HaveCanSpec]
    (hm : m.c.IsEquiv) {v : R.Place} {w : S.Place} (hv : m.place v = w)
    (τ : Specialization w) [τ.Good]
    {y z : S.generic C} (hy : Clear y) (hz : Clear z) :
    Tendsto (fun t => dist (τ.solar (dilate t y)) (τ.solar (dilate t z)) / t)
      atTop (𝓝 (dist y z)) := by
  obtain ⟨A, ⟨e⟩⟩ := m.lift_row hm C
  obtain ⟨a, rfl⟩ := m.lift_clear hm e hy
  obtain ⟨b, rfl⟩ := m.lift_clear hm e hz
  have h : dist (S.generic.act e (m.generic a)) (S.generic.act e (m.generic b)) = dist a b :=
    (S.generic.dist_act ..).trans (m.generic.dist_map ..)
  rw [h]
  refine (v.canSpec.tendsto_ratio a b).congr fun t => ?_
  have link (x : R.generic A) :
      τ.solar (dilate t (S.generic.act e (m.generic x))) =
        w.system.act e (m.loc hv (v.canSpec.solar (dilate t x))) := by
    rw [m.loc_solar hv _ τ, m.generic.map_dilate, ← S.generic.act_dilate, τ.solar.map_act]
  rw [link, link, w.system.dist_act]
  exact congrArg (· / t) ((m.loc hv).dist_map ..).symm

end Map
end Arith

private def correspondence {C : Ac} [Tensor C] [Rows C] {V W : LMS C}
    (f : V.Embedding W) : V.Rel W where
  has x y := f x = y
  zero := f.map_zero
  act h e := by rw [f.map_act, h]
  shift h t := by rw [f.map_shift, h]
  sum h h' e := by rw [f.map_sum, h, h']
  mul h h' := by rw [f.map_mul, h, h']

variable {R S D : Arith} [Coherent D] [IsDense D]

private def clearOnly [Coherent S] (k : Map D S) (hk : k.c.IsEquiv)
    {C : Ac} [Tensor C] [Rows C] {F : RowFun C S.B}
    {V : LMS C} (r : V.Rel (S.generic.pull F)) :
    V.Rel (S.generic.pull F) where
  has {A} x y := r.has x y ∧ Clear (A := F.row A) y
  zero A := ⟨r.zero A, clear_zero⟩
  act h e := ⟨r.act h.1 e, h.2.act _⟩
  shift h t := ⟨r.shift h.1 t, h.2.shift _⟩
  sum h h' e := ⟨r.sum h.1 h'.1 e, (k.clear_sum hk h.2 h'.2 _).act _⟩
  mul h h' := ⟨r.mul h.1 h'.1, (k.clear_mul hk h.2 h'.2).act _⟩

private lemma samePlace {m n : Map R S} (i : MapIso m n) (v : R.Place) :
    m.place v = n.place v := by
  have ext {v w : S.Place} (h : v.path = w.path) (h' : v.weight = w.weight) : v = w := by
    cases v; cases w
    cases h; cases h'; rfl
  refine ext (funext fun a => ?_) rfl
  rw [Map.path_place, Map.path_place]
  have e : (m.form (v.path a)).reframe (i.g.app _) = n.form (v.path a) :=
    (Form.reframe_eq_iff ..).mpr
      ⟨(Bundle.integral_form ..).mpr ⟨_, i.square.bundle_map _⟩,
       (Bundle.integral_form ..).mpr ⟨_, i.symm.square.bundle_map _⟩⟩
  have u : m.tg.unit.trans (i.g.app _) = n.tg.unit := IsoA.ext i.g.unit
  rw [← e, ← Form.reframe_trans, ← u]
  congr 1
  apply IsoA.ext
  simp

variable [CompletionTheory.{0}] [HaveCanSpec]
  [Full R] [Trimmed R] [BsClosed R] [TrimAPI] [TrimFactorAPI] [Complete S] [Compatible S]

omit [CompletionTheory.{0}] [HaveCanSpec] [BsClosed R] in
private lemma trimRange (m : Map R S) :
    ∃ (D : Arith) (_ : Coherent D) (_ : IsDense D) (_ : Complete D) (k : Map D S),
      k.c.IsEquiv ∧ ∀ v, ∃ u, k.place u = m.place v := by
  obtain ⟨D, k, hk, _, _, _, _, _⟩ := TrimAPI.trim S
  obtain ⟨n, ⟨e⟩⟩ := TrimFactorAPI.factor m k hk
  refine ⟨D, inferInstance, inferInstance, k.reflect_complete hk, k, hk, fun v =>
    ⟨n.place v, (n.seq_place k v).symm.trans (samePlace e v)⟩⟩

namespace RaysProblem
variable
  {G : SG.{0, 0}} {L : LabelCat R.Bs G} [L.Law]
  {I : Type} {v : I → R.Place}

/-- It suffices for realization to ask for the row functor,
local embeddings, and flags meeting the cost and matching the rays. -/
public lemma automatic [JTheory.{0}] (P : RaysProblem L v) (m : Map R S)
    (τ : ∀ i, Specialization (m.place (v i))) [∀ i, (τ i).Good]
    (F : RowFun L.cat S.B)
    (neutral : ∀ s, (F.row (L.sensorRow s)).bdl.Neutral)
    (over : TI (L.inclR.seq F).toTFun (R.bs.inclR.seq m.bundleR).toTFun)
    (loc : ∀ i, (P.T i).Embedding ((m.place (v i)).system.pull F))
    (old : ∀ i {A} (x : ((v i).system.pull R.bs.inclR) A),
      loc i (P.old i x) = (m.place (v i)).system.act
        ((L.inclR.seq F).bridge _ over (RowFun.grade_unique_bdl ..) A).symm (m.loc rfl x))
    (request : ∀ {s X c}, P.cap s X c →
      ∃ x : S.generic (F.row (L.sensorRow s)), S.rowCost x ≤ c ∧
        ∀ i (t : ℝ), 0 ≤ t →
          loc i (P.sun i (dilate t (X i))) = (τ i).solar (dilate t x)) :
    Nonempty (P.Realization m τ) := by
  obtain ⟨D, _, _, _, k, hk, hplace⟩ := trimRange m
  let r (i) := (P.sun i).rayRel ((τ i).solar.pull F) (correspondence (loc i))
  refine ⟨{
    F := F
    neutral := neutral
    over := over
    loc := loc
    old := old
    gen := fun i => clearOnly k hk (r i)
    isometric := ?_
    rays := fun _ {_ _ _} h t ht => h.1 t ht
    gen_old := ?_
    request := ?_
  }⟩
  · intro i A x y x' y' hx hy
    obtain ⟨u, hu⟩ := hplace (v i)
    refine tendsto_nhds_unique (P.ratio i x y) ((k.ratio hk hu (τ i) hx.2 hy.2).congr' ?_)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    refine congrArg (· / t) (Eq.trans ?_ ((loc i).dist_map ..))
    exact congrArg₂ dist (hx.1 t ht).symm (hy.1 t ht).symm
  · intro i A f
    refine ⟨?_, (m.clear_generic f).act _⟩
    intro t _
    let e := ((L.inclR.seq F).bridge _ over (RowFun.grade_unique_bdl ..) A).symm
    change loc i (P.sun i (dilate t (P.e i f))) =
      (τ i).solar (dilate t (S.generic.act e (m.generic f)))
    rw [← S.generic.act_dilate, (τ i).solar.map_act]
    simpa only [m.loc_solar rfl _ (τ i), m.generic.map_dilate, ← P.agrees,
      (P.e i).map_dilate] using old i ((v i).canSun (dilate t f))
  · intro s X c hx
    obtain ⟨x, hc, h⟩ := request hx
    exact ⟨x, hc, fun i => ⟨h i, clear_of_cost (hc.trans_lt (EReal.coe_lt_top _))⟩⟩

end RaysProblem
end OAI.NumberTheory.Langlands.ArithmeticIntersections
