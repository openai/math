module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DoubleGeo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CurveAPI

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.DoubleTower

/-!
Compactify each level separately and extend all maps. Over U this changes
nothing since level projections are proper there. The doubled level is
the double cover after pullback, hence also smooth since all branching lies
in U (where level projections are étale). This pullback also gives
connectedness, the involution, and the explicit description on open fibers.
-/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Filter Topology

namespace BSD.Common


namespace Sch
open Limits
variable {K : Type} [Field K] {V X U Y : Sch K}

private theorem pb_open_prop (i : V ⟶ X) (j : U ⟶ Y)
    (f : V ⟶ U) (g : X ⟶ Y) (h : i ≫ g = f ≫ j)
    [IsOpenImmersion i.scheme.left] [IsOpenImmersion j.scheme.left]
    [IsProper f.scheme.left] [IsSeparated g.scheme.left]
    [IrreducibleSpace X.scheme.left] [Nonempty V.scheme.left] :
    IsPullback i f g j := by
  apply IsPullback.of_map ((toOver K) ⋙ Over.forget _) h
  have w : i.scheme.left ≫ g.scheme.left = f.scheme.left ≫ j.scheme.left := by
    rw [← Over.comp_left,← Over.comp_left,← scheme_comp,← scheme_comp,h]
  let v := pullback.lift _ _ w
  have : IsOpenImmersion v :=
    have : IsOpenImmersion (v ≫ pullback.fst _ _) := by simpa [v]
    .of_comp v (pullback.fst _ _)
  have : IsDominant v :=
    have : IsDominant (v ≫ pullback.fst _ _) := by
      rw [pullback.lift_fst]
      exact ⟨i.scheme.left.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
    .of_comp_of_isOpenImmersion v (pullback.fst _ _)
  have : IsProper v :=
    have : IsProper (v ≫ pullback.snd _ _) := by simpa [v]
    .of_comp v (pullback.snd _ _)
  have : Surjective v := surjective_of_isDominant_of_isClosed_range v v.isClosedMap.isClosed_range


  have := (isIso_iff_isOpenImmersion_and_surjective v).mpr ⟨inferInstance,inferInstance⟩
  exact IsPullback.of_iso_pullback ⟨w⟩ (asIso v) (pullback.lift_fst ..) (pullback.lift_snd ..)

private theorem ext_open [AlgebraicGeometry.IsIntegral X.scheme.left]
    (i : V ⟶ X) [IsOpenImmersion i.scheme.left] [Nonempty V.scheme.left]
    {f g : X ⟶ Y} [IsSeparated Y.scheme.hom] (h : i ≫ f = i ≫ g) :
    f = g := by
  have : IsDominant i.scheme.left :=
    ⟨i.scheme.left.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  apply (toOver K).map_injective
  ext1
  change f.scheme.left = g.scheme.left
  exact ext_of_isDominant_of_isSeparated Y.scheme.hom (by simp) i.scheme.left (by
    rw [← Over.comp_left,← Over.comp_left,← scheme_comp,← scheme_comp,h])

end Sch
end BSD.Common

namespace BSD.P4.Interp

open Common Sch

attribute [local instance] integral_curve proper_curve smooth_dim_curve Site.j_open
attribute [local instance] System.connected System.finite System.etale

variable {W : Site} (P : Pen W) (D : System W)

namespace DoubleTower

local notation "K" => DoubledBase

local instance : SmoothOfRelativeDimension 1 W.U.scheme.hom := smooth_dim_etale W.j
local instance (n : ℕ+) : SmoothOfRelativeDimension 1 (D.Y n).scheme.hom :=
  smooth_dim_etale (D.map n)

private structure Level (D : System W) (n : ℕ+) where
  B : Curve K
  r : B.toSch ⟶ W.B.toSch
  finite : IsFinite r.scheme.left
  i : D.Y n ⟶ B.toSch
  op : IsOpenImmersion i.scheme.left
  pb : IsPullback i (D.map n) r W.j

attribute [local instance] Level.finite Level.op

private theorem level (n : ℕ+) : Nonempty (Level D n) := by
  have := LocallyOfFiniteType.isLocallyNoetherian W.B.scheme.hom
  have : CompactSpace W.B.scheme.left :=
    (quasiCompact_iff_compactSpace W.B.scheme.hom).mp inferInstance
  have h : (D.Y n).scheme.hom =
      (D.map n).scheme.left ≫ W.j.scheme.left ≫ W.B.scheme.hom := by simp
  have qc : QuasiCompact W.j.scheme.left := by infer_instance
  obtain ⟨B,i,o⟩ := exists_compactification_impl (D.Y n) inferInstance
    (by rw [h]; infer_instance) (by rw [h]; infer_instance) inferInstance
  obtain ⟨r,e⟩ := extend_open_proper_curve _ i (D.map n ≫ W.j)
  have w : i.scheme.left ≫ r.scheme.left = (D.map n).scheme.left ≫ W.j.scheme.left := by
    rw [← Over.comp_left,← Over.comp_left,← scheme_comp,← scheme_comp,e]
  have : IsDominant (i.scheme.left ≫ r.scheme.left) := by
    rw [w]
    exact ⟨(Scheme.Hom.isOpenMap _).isOpen_range.dense (Set.range_nonempty _)⟩
  have : IsFinite r.scheme.left :=
    r.finite_curve_iff_generic.mpr ((dominant_iff_generic _).mp (.of_comp i.scheme.left _))
  exact ⟨B,r,this,i,o,pb_open_prop _ _ _ _ e⟩

variable {D} {n : ℕ+}

private theorem unramified (e : Level D n) (x : e.B.pts K)
    (hx : ∃ y, W.j.onPts K y = e.r.onPts K x) :
    e.r.ramification x = 1 := by
  obtain ⟨y,h⟩ := hx
  obtain ⟨z,rfl,rfl⟩ := (PtPullback.of e.pb).lift x y h.symm
  have a : Etale (e.i ≫ e.r).scheme.left := by
    rw [e.pb.w,scheme_comp,Over.comp_left]; infer_instance
  have := (e.i ≫ e.r).ramification_of_etale z
  rw [NatHom.ramification_comp_smooth,e.i.ramification_of_etale,one_mul] at this
  exact this

open LineBundle.Section

private theorem simple (x : W.B.pts K) : P.RS.order x ≤ 1 := by
  rw [Pen.RS,order_mul]
  by_cases h : P.R.app x = 0
  · rw [order_eq_zero.mpr (P.disjoint x h),add_zero]; exact P.simple_R x
  · rw [order_eq_zero.mpr h,zero_add]; exact P.simple_S x

private theorem zero : ∃ x : W.B.pts K, P.RS.app x = 0 :=
  P.RS.exists_zero (by rw [LineBundle.degree_mul]; exact add_pos P.positive P.positive)


local instance : P.C.IsCurve :=
  let ⟨_,hx⟩ := zero P
  P.L.isCurve_double P.RS (simple P) _ hx

private theorem ram_q (x : P.C.pts K) :
    P.q.ramification x = P.index x := by
  rw [Pen.q,P.L.ramification_double _ x (simple P _),Pen.index]
  split <;> simp

private theorem simple_pull (e : Level D n) (x : e.B.pts K) :
    (P.RS.pull e.r).order x ≤ 1 := by
  rw [order_pull_smooth]
  by_cases hx : P.RS.app (e.r.onPts K x) = 0
  · have h : ∃ y, W.j.onPts K y = e.r.onPts K x :=
      ((LineMod.tmul_eq_zero _ _).mp hx).elim (P.zeros_R _) (P.zeros_S _)
    rw [unramified e x h,mul_one]
    exact simple P _
  rw [order_eq_zero.mpr hx,zero_mul]
  exact bot_le

private abbrev Xc (e : Level D n) : Curve K where
  toSch := P.L.doublePull P.RS e.r
  isCurve := by
    obtain ⟨x,hx⟩ := zero P
    obtain ⟨z,rfl⟩ := (e.r.finite_curve_iff_onto.mp e.finite) x
    exact (P.L.pull e.r).isCurve_double _ (simple_pull P e) z hx

private abbrev pmap (e : Level D n) : (Xc P e).toSch ⟶ P.C :=
  P.L.doubleMap P.RS e.r


private theorem positive_map (e : Level D n) :
    0 < (pmap P e).curveDegree :=
  have := (Xc P e).isCurve
  (pmap P e).curveDegree_pos_iff.mpr
    (MorphismProperty.of_isPullback (pb_scheme (P.L.doublePull_isPullback P.RS e.r)) e.finite)

private abbrev proj (e : Level D n) : (Xc P e).toSch ⟶ e.B.toSch :=
  (P.L.pull e.r).doubleProj (P.RS.pull e.r)

private theorem pram_map (e : Level D n) (o : P.O.pts K) (x : (Xc P e).pts K)
    (h : (pmap P e).onPts K x = P.j.onPts K o) : (pmap P e).ramification x = 1 := by
  have := (Xc P e).isCurve
  have c : ((pmap P e) ≫ P.q).ramification x =
      ((proj P e) ≫ e.r).ramification x := rfl
  rw [NatHom.ramification_comp,NatHom.ramification_comp,ram_q,
      unramified e ((proj P e).onPts K x) ⟨o.point,congrArg (P.q.onPts K) h.symm⟩,mul_one] at c
  have g : (proj P e).ramification x = P.index ((pmap P e).onPts K x) := by
    rw [proj,(P.L.pull e.r).ramification_double _ x (simple_pull P e _), Pen.index]
    split <;> simp <;> rename_i a <;> exact a
  rw [g] at c
  suffices ∀ (a : ℕ∞) (n : ℕ) (_ : 0 < n), a*n = (n:ℕ∞) → a = 1 from
    this _ _ (P.index_pos _) c
  intro a n hn ha
  have b := congrArg ENat.toNat ha
  rw [ENat.toNat_mul,_root_.ENat.toNat_natCast] at b
  have k := Nat.eq_of_mul_eq_mul_right hn (b.trans (one_mul n).symm)
  cases a with
  | top => simp at k
  | coe a => simpa using k


variable {A : Type} [CommRing A] {f : K →+* A}

private def raisePt (e : Level D n)
    (o : P.O.pt f) (y : (D.Y n).pt f) (h : (D.map n).app f y = o.point) :
    (Xc P e).pt f :=
  P.L.doubleLift P.RS e.r (e.i.app f y) (P.j.app f o) (by
    rw [← comp_app,e.pb.w,comp_app,h]; rfl)

private theorem p_raise (e : Level D n)
    (o : P.O.pt f) (y : (D.Y n).pt f) (h : (D.map n).app f y = o.point) :
    (pmap P e).app f (raisePt P e o y h) = P.j.app f o :=
  P.L.doubleMap_doubleLift ..

private theorem xext (e : Level D n) {x z : (Xc P e).pt f}
    (h : (pmap P e).app f x = (pmap P e).app f z)
    (k : x.point = z.point) : x = z :=
  P.L.doublePull_ext P.RS e.r k h

private theorem exists_down {m : ℕ+} (a : Level D m) (b : Level D n)
    (d : (m : ℕ) ∣ n) :
    ∃ g : (Xc P b).Hom (Xc P a),
      g ≫ pmap P a = pmap P b ∧
      ∀ {A : Type} [CommRing A] {f : K →+* A}
        (o : P.O.pt f) (y : (D.Y n).pt f) (h : (D.map n).app f y = o.point),
        g.app f (raisePt P b o y h) =
          raisePt P a o ((D.down d).app f y) (by rw [← comp_app,D.down_map,h]) := by
  obtain ⟨t,c⟩ := extend_open_proper_curve _ b.i (D.down d ≫ a.i)
  have e : t ≫ a.r = b.r := by
    apply ext_open b.i
    rw [← Category.assoc,c, Category.assoc,a.pb.w,← Category.assoc,D.down_map,b.pb.w]
  obtain ⟨g,hg,h⟩ := (P.L.doublePull_isPullback P.RS a.r).exists_lift
    (proj P b ≫ t) (pmap P b) (by rw [Category.assoc,e]; rfl)
  change g ≫ pmap P a = _ at h
  refine ⟨g,h,?_⟩
  intro A _ f o y k
  apply xext P a
  · rw [← comp_app,h,p_raise,p_raise]
  · exact congr($(hg).app f (raisePt P b o y k)).trans (congr($(c).app f y))

private abbrev flipX (e : Level D n) : (Xc P e).Hom (Xc P e) :=
  (P.L.pull e.r).doubleFlip _

private theorem fixed (e : Level D n) (x : (Xc P e).pts K) :
    (flipX P e).onPts K x = x ↔ ((pmap P e).onPts K x).root.val = 0 := by
  obtain ⟨p,r⟩ := x
  change (LineMod.Double.mk p (-r) : (Xc P e).pts K) = ⟨p,r⟩ ↔ r.val = 0
  constructor
  · intro h
    by_contra z
    exact r.ne_neg (mt r.val_eq_zero.mpr z) (eq_of_heq (LineMod.Double.mk.inj h).2).symm
  · exact fun h => congrArg _ (LineMod.Root.ext (by rw [LineMod.Root.val_neg,h,neg_zero]))

variable (D)

theorem exists_impl : Nonempty (DoubleTower P D) := by
  let e (n : ℕ+) := (level D n).some
  have (n : ℕ+) := (Xc P (e n)).isCurve
  choose g h k using fun (m n : ℕ+) => exists_down P (e m) (e n)
  refine ⟨{
    curve := inferInstance
    positive := ?_
    j_open := inferInstance
    order_pull := ?_
    X := fun n => Xc P (e n)
    p := fun n => pmap P (e n)
    pdeg := fun n => positive_map P (e n)
    pfinite := fun n c => (NatHom.finite_fiber (positive_map P (e n)) c).to_subtype
    pram := fun n => pram_map P (e n)
    i := fun n => flipX P (e n)
    i_sq := fun n => LineBundle.doubleFlip_squared ..
    i_over := fun n => rfl
    fixed_iff := fun n => fixed P (e n)
    down := fun d => g _ _ d
    down_p := fun d => h _ _ d
    lift := fun n => raisePt P (e n)
    p_lift := fun n => p_raise P (e n)
    lift_bijective := ?_
    map_lift := ?_
    down_lift := fun d => k _ _ d
    i_lift := ?_
  }⟩
  · have z := P.q.curveDegree_pos_iff.mpr inferInstance
    rw [LineBundle.degree_pull]
    exact mul_pos (by exact_mod_cast z) P.positive
  · intro U c
    rw [LineBundle.Section.order_pull,ram_q]
    rfl
  · intro n A _ f o
    constructor
    · intro y z E
      exact Subtype.ext ((e n).i.app_injective_of_mono f (congr($(E).val.point)))
    · rintro ⟨x,hx⟩
      obtain ⟨y,a,b⟩ := (PtPullback.of (e n).pb).lift x.point o.point (congr($(hx).point))
      exact ⟨⟨y,b⟩,Subtype.ext (xext P (e n) ((p_raise P (e n) o y b).trans hx.symm) a)⟩
  · intro n A B _ _ f g l hl o y hy
    apply xext P (e n)
    · rw [NatHom.naturality,p_raise,p_raise,P.j.naturality]
    · exact ((e n).i.naturality l hl y).symm
  · intro n A _ f o y hy
    apply xext P (e n)
    · rw [p_raise]
      exact congrArg (P.flip.app f) (p_raise P (e n) o y hy)
    · rfl

end DoubleTower
end BSD.P4.Interp

end OAI.NumberTheory.BirchSwinnertonDyer
