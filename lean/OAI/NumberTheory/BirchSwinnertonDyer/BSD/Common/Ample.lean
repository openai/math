module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle.Section.Reduced
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Criterion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Weil

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slicing.Control.ControlEtale

/-!
# Ample bundles and points on curves

Very ample beyond twice genus. Ample iff positive degree. The ample line
bundle of a rational point, and recognition of such bundles.
-/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Filter Topology

namespace BSD.Common


namespace Sch

variable {K : Type} [Field K] [IsAlgClosed K]
variable {S : Type} [CommRing S] [IsLocalRing S] {i : K →+* S}


theorem factor_local_rational {X : Sch K} [LocallyOfFiniteType X.scheme.hom] (x : X.pt i) :
    ∃ (A : Type) (_ : CommRing A) (_ : IsLocalRing A) (a : K →+* A)
      (j : A →+* S) (r : A →+* K)
      (e : j.comp a = i) (_ : r.comp a = .id K) (z : X.pt a),
      IsLocalHom r ∧ X.map j e z = x := by
  have := LocallyOfFiniteType.jacobsonSpace X.scheme.hom
  obtain ⟨p,hp,h⟩ := nonempty_inter_closedPoints
    (Set.singleton_nonempty (X.support x)).closure isClosed_closure.isLocallyClosed
  rw [← range_support] at h
  obtain ⟨y,rfl⟩ := h
  obtain ⟨r,k,-,l⟩ := exists_map_localPt_of_eq (x := y) rfl
  obtain ⟨j,e,f⟩ := exists_map_localPt (specializes_iff_mem_closure.mpr hp)
  exact ⟨_,_,inferInstance,_,j,r,e,k,_,l,f⟩

/-- Detect equality on local points using regular functions: enough to separate
rational points, with an étale coordinate locally at each rational point. -/
theorem local_eq_of_detect {X : Sch K} [LocallyOfFiniteType X.scheme.hom]
    {B : Type*} (g : B → (X ⟶ (GS.Ga K).space))
    (pt : ∀ x y : X.pts K, (∀ b, (g b).onPts K x = (g b).onPts K y) → x = y)
    (et : ∀ x : X.pts K, ∃ b, ∃ U : X.OpenSub, U.contains x ∧
      Etale (U.ι ≫ g b).scheme.left)
    (x y : X.pt i) (h : ∀ b, (g b).app i x = (g b).app i y) :
    x = y := by
  have : LocallyOfFiniteType (X.prod X).scheme.hom := by
    rw [← Over.w (prodSnd X X).scheme]
    have := prodSnd_prop (X := X) (Y := X) @LocallyOfFiniteType inferInstance
    infer_instance
  obtain ⟨A,_,_,a,j,r,e,k,⟨u,v⟩,l,m⟩ :=
    factor_local_rational (X := X.prod X) (i := i) (x,y)
  obtain ⟨rfl,rfl⟩ : X.map j e u = x ∧ X.map j e v = y := Prod.mk.inj m
  have eq : X.map r k u = X.map r k v := by
    apply pt
    intro b
    rw [NatHom.onPts, (g b).naturality, (g b).naturality]
    specialize h b
    rw [(g b).naturality,(g b).naturality] at h
    change r _ = r _
    rw [← sub_eq_zero, ← map_sub, ← not_ne_iff, ← isUnit_iff_ne_zero, isUnit_map_iff]
    intro w
    exact (w.map j).ne_zero (by rw [map_sub]; exact sub_eq_zero.mpr h)
  obtain ⟨b,U,hu,he⟩ := et (X.map r k u)
  let x' : U.obj.pt a := ⟨u,(U.contains_map_local_iff _ r k).mp hu⟩
  let y' : U.obj.pt a := ⟨v,(U.contains_map_local_iff _ r k).mp (eq ▸ hu)⟩
  obtain ⟨W,hw⟩ := P4.Slicing.Control.exists_eq_open (U.ι ≫ g b)
    (prodFst U.obj U.obj) (prodSnd U.obj U.obj)
  have hwxy : W.contains (a := a) (x',y') := by
    apply (W.contains_map_local_iff _ r k).mp
    have e' : U.obj.map r k x' = U.obj.map r k y' := Subtype.ext eq
    exact (hw _ (congrArg _ e')).mpr e'
  exact congrArg Subtype.val ((hw (a := i) (U.obj.map j e x', U.obj.map j e y') (h b)).mp
    (W.contains_map hwxy j e))

end Sch

namespace LineBundle

open Sch

variable {K : Type} [Field K] [IsAlgClosed K]
variable {X : Sch K} {L : LineBundle X}


theorem generated_ac [LocallyOfFiniteType X.scheme.hom] {B : Type*} (s : B → L.Section)
    (h : ∀ x : X.pts K, ∃ b, (s b).app x ≠ 0) : Generated s := by
  apply Generated.of_field
  intro F _ i x
  obtain ⟨A,_,_,a,j,r,e,k,y,l,rfl⟩ := factor_local_rational x
  obtain ⟨b,hb⟩ := h (X.map r k y)
  refine ⟨b, ?_⟩
  rw [← Section.mem_basicOpen_field]
  rw [← Section.mem_basicOpen_field, OpenSub.contains_map_local_iff] at hb
  exact OpenSub.contains_map _ hb j e

attribute [local instance] smooth_ga

variable [SmoothOfRelativeDimension 1 X.scheme.hom]

theorem separates_curve
    (gen : ∀ x : X.pts K, ∃ s : L.Section, s.app x ≠ 0)
    (pt : ∀ x y : X.pts K, x ≠ y → ∃ s : L.Section, s.app x = 0 ∧ s.app y ≠ 0)
    (tan : ∀ x : X.pts K, ∃ s : L.Section, s.order x = 1) :
    Separates (fun s : L.Section => s) := by
  have := SmoothOfRelativeDimension.smooth 1 X.scheme.hom
  have g : Generated (fun s : L.Section => s) := generated_ac (fun s : L.Section => s) gen
  refine ⟨g, ?_⟩
  intro S _ _ i u v h
  obtain ⟨t,ht⟩ := g.exists_spansAt u.point
  have a : IsUnit (u.coord t) := (LineMod.Generates.iff_coord _).mp ht
  have kt : t.SpansAt v.point := (LineMod.Generates.iff_coord v.frame).mpr
    (show IsUnit (v.coord t) from h t ▸ a)
  have := smooth_dim_etale (n := 1) t.basicOpen.ι
  have := SmoothOfRelativeDimension.smooth 1 t.basicOpen.obj.scheme.hom
  refine congrArg Subtype.val (local_eq_of_detect
    (fun s : L.Section => s.ratioHom t) ?_ ?_ (i := i) ⟨_,ht⟩ ⟨_,kt⟩ ?_)
  · intro x y e
    by_contra ne
    obtain ⟨s,hx,hy⟩ := pt x.val y.val (mt Subtype.ext ne)
    have tx : t.SpansAt x.val := x.property
    have ty : t.SpansAt y.val := y.property
    have eq : tx.frame.coord (s.app _) = ty.frame.coord (s.app _) := e s
    rw [hx,map_zero] at eq
    exact hy (ty.frame.coord.map_eq_zero_iff.mp eq.symm)
  · intro x
    obtain ⟨s,hs⟩ := tan x.val
    exact ⟨s,(s.ratioHom t).exists_etale_open x (s.ramification_ratioHom t x hs)⟩
  · intro s
    change ht.total.coord s = kt.total.coord s
    apply a.mul_left_cancel
    rw [u.cross ht.total rfl, h, h, v.cross kt.total rfl t]
    simp

end LineBundle

namespace LineBundle
open Sch

variable {K : Type} [Field K] {X : Sch K} [X.IsCurve] {L : LineBundle X}

attribute [local instance] proper_curve smooth_dim_curve

theorem exists_zero_not_other [IsAlgClosed K] (hd : 2*(X.genus : ℤ) < L.degree)
    {x y : X.pts K} (h : x ≠ y) : ∃ s : L.Section, s.app x = 0 ∧ s.app y ≠ 0 := by
  obtain ⟨M,s,_,e,a,b⟩ := exists_single x
  obtain ⟨N,⟨i⟩⟩ := exists_residual L M
  rw [← i.degree_eq,degree_mul,e] at hd
  obtain ⟨t,ht⟩ := N.exists_order_at y 0 (by omega)
  refine ⟨i.sections (s.mul t), ?_, ?_⟩
  · rw [← Section.one_le_order_iff, Iso.order_sections, Section.order_mul,a]
    exact le_self_add
  · rw [← Section.order_eq_zero, Iso.order_sections, Section.order_mul, ht, Nat.cast_zero,
      add_zero, Section.order_eq_zero]
    exact mt (b y).mp (Ne.symm h)

private theorem very_ac [IsAlgClosed K] (hd : 2*(X.genus : ℤ) < L.degree) :
    L.IsVeryAmpleClosed := by
  refine Separates.veryAmple (separates_curve ?_ (fun _ _ => exists_zero_not_other hd) ?_)
  · intro x
    obtain ⟨s,h⟩ := L.exists_order_at x 0 (by omega)
    exact ⟨s,Section.order_eq_zero.mp (by simpa)⟩
  · intro x
    simpa using L.exists_order_at x 1 (by omega)

theorem veryAmple_of_degree (hd : 2*(X.genus : ℤ) < L.degree) :
    L.IsVeryAmpleClosed := by
  apply IsVeryAmpleClosed.of_bc (algebraMap K (AlgebraicClosure K))
  apply very_ac
  rwa [genus_bc,degree_bc]

theorem ample_of_degree_pos (hd : 0 < L.degree) : L.IsAmpleClosed := by
  refine ⟨2*X.genus+1,by omega,veryAmple_of_degree ?_⟩
  rw [degree_pow]
  push_cast
  exact lt_of_lt_of_le (show _ < 2*(X.genus : ℤ)+1 from by omega)
    (le_mul_of_one_le_right (by positivity) (by omega))

omit [X.IsCurve] in
theorem IsVeryAmpleClosed.exists_sep (h : L.IsVeryAmpleClosed) {x y : X.pts K}
    (hne : x ≠ y) : ∃ s : L.Section, s.app x = 0 ∧ s.app y ≠ 0 := by
  by_contra! k
  obtain ⟨t,hy⟩ := Generated.exists_spansAt h.separates.generated y
  change t.SpansAt y at hy
  have hx : t.SpansAt x := (t.spansAt_field x).mpr
    (mt (k t) ((t.spansAt_field y).mp hy))
  refine hne (h.separates.separate hx.total hy.total fun s => ?_)
  have hz : hx.total.coord (s - (hx.total.coord s) • t) = 0 := by simp
  have e := k _ (hx.frame.coord.map_eq_zero_iff.mp hz)
  have hz' : hy.total.coord _ = 0 := hy.frame.coord.map_eq_zero_iff.mpr e
  rw [Total.coord_sub] at hz'
  simpa using (sub_eq_zero.mp hz').symm

private theorem Section.degree_pos_ac [IsAlgClosed K] {s : L.Section} (hs : s ≠ 0)
    {x : X.pts K} (h : s.app x = 0) : 0 < L.degree := by
  have k := one_le_order_iff.mpr h
  rw [order_eq_zeros hs] at k
  have a : s.zeros x ≠ 0 := by intro e; simp [e] at k
  rw [degree_eq_zeroCount hs, zeroCount,Finsupp.sum,Int.natCast_pos]
  exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨_,Finsupp.mem_support_iff.mpr a,
    Nat.pos_of_ne_zero a⟩

private theorem pos_ac [IsAlgClosed K] (h : L.IsVeryAmpleClosed) : 0 < L.degree := by
  have := infinite_points (X := X)
  obtain ⟨x,y,ne⟩ := exists_pair_ne (X.pts K)
  obtain ⟨s,hx,hy⟩ := h.exists_sep ne
  have hs : s ≠ 0 := fun e => hy (by rw [e]; rfl)
  exact Section.degree_pos_ac hs hx

theorem IsVeryAmpleClosed.degree_pos (h : L.IsVeryAmpleClosed) : 0 < L.degree := by
  simpa [degree_bc] using pos_ac (h.bc (algebraMap K (AlgebraicClosure K)))

theorem IsAmpleClosed.degree_pos (h : L.IsAmpleClosed) : 0 < L.degree := by
  obtain ⟨n,_,a⟩ := h
  have k := a.degree_pos
  rw [degree_pow] at k
  exact pos_of_mul_pos_right k (by positivity)

theorem ample_iff_degree_pos : L.IsAmpleClosed ↔ 0 < L.degree :=
  ⟨IsAmpleClosed.degree_pos,ample_of_degree_pos⟩


open Cartier
attribute [local instance] integral_curve

def pointLine (x : X.pts K) : LineBundle X := (point x).line

def pointSection (x : X.pts K) : (pointLine x).Section :=
  (point x).canonical (point_nonneg x)

theorem pointSection_ne_zero (x : X.pts K) : pointSection x ≠ 0 :=
  (point x).canonical_ne_zero _

theorem pointSection_cDiv (x : X.pts K) :
    (pointSection x).cDiv (pointSection_ne_zero _) = point x :=
  (Section.cDiv_of_eta ((point x).canonical_eta _)).trans (point x).div_ratFrame

theorem pointSection_order (x : X.pts K) : (pointSection x).order x = 1 := by
  obtain ⟨n,e,k⟩ := Section.order_coeff (pointSection_ne_zero x) x
  rw [pointSection_cDiv,coeff_point_same] at k
  simp [e,show n = 1 from by omega]


theorem pointSection_zero {F : Type} [Field F] {i : K →+* F} (x : X.pts K) (y : X.pt i) :
    (pointSection x).app y = 0 ↔ y = X.map i rfl x := by
  rw [← not_ne_iff, ← Section.mem_basicOpen_field,OpenSub.contains_local,
    ← Section.cDiv_apply_zero (pointSection_ne_zero _),pointSection_cDiv]
  constructor
  · intro h
    exact (map_rational_support (not_not.mp (mt point_apply_zero h))).symm
  · rintro rfl
    rw [support_map, ← coeff_eq_zero,coeff_point_same]
    decide

theorem pointLine_degree (x : X.pts K) : (pointLine x).degree = 1 := by
  let f := algebraMap K (AlgebraicClosure K)
  have h : (pointSection x).bc f ≠ 0 := by simpa using pointSection_ne_zero x
  have z : ((pointSection x).bc f).zeros = Finsupp.single (X.bcPoint f x) 1 := by
    ext y
    have e := Section.order_eq_zeros h y
    by_cases k : y = X.bcPoint f x
    · subst y
      rw [Section.order_bc,pointSection_order] at e
      rw [Finsupp.single_eq_same]
      exact_mod_cast e.symm
    · rw [Section.order_eq_zero.mpr (show _ from mt (pointSection_zero x (i := f) y).mp k)] at e
      rw [Finsupp.single_eq_of_ne k]
      exact_mod_cast e.symm
  rw [← degree_bc _ f, Section.degree_eq_zeroCount h,Section.zeroCount,z]
  simp

theorem pointLine_ample (x : X.pts K) : (pointLine x).IsAmpleClosed :=
  ample_of_degree_pos (by rw [pointLine_degree];decide)

theorem Section.degree_pos_vanish {s : L.Section} (hs : s ≠ 0)
    {x : X.pts K} (h : s.app x = 0) : 0 < L.degree := by
  let f := algebraMap K (AlgebraicClosure K)
  rw [← degree_bc _ f]
  refine degree_pos_ac (by simpa using hs : s.bc f ≠ 0) (x := X.bcPoint f x) ?_
  rw [← one_le_order_iff, order_bc]
  exact one_le_order_iff.mpr h

theorem Section.frame_of_degree_zero {s : L.Section} (hs : s ≠ 0) (e : L.degree = 0) :
    s.IsFrame := by
  rw [isFrame_iff]
  change s.Everywhere
  apply Everywhere.of_field
  intro F _ i y hy
  apply (Section.degree_pos_vanish (by simpa using hs : s.bc i ≠ 0) (x := y) hy).ne'
  rw [degree_bc,e]

theorem line_degree_zero {D : X.Cartier} (h : 0 ≤ D) (e : D.line.degree = 0) :
    D = 0 := by
  have k := Section.frame_of_degree_zero (D.canonical_ne_zero h) e
  refine Cartier.ext fun p => (D.canonical_open h p).mp ?_
  change (D.canonical h).basicOpen = ⊤ at k
  rw [k,OpenSub.opens_top]
  trivial

theorem point_le_cDiv {s : L.Section} (hs : s ≠ 0) {x : X.pts K}
    (h : s.app x = 0) : point x ≤ s.cDiv hs := by
  intro p
  by_cases e : p = X.support x
  · subst p
    apply (OrderIsoClass.map_le_map_iff (Equation.ord _)).mp
    change (point x).coeff x ≤ (s.cDiv hs).coeff x
    obtain ⟨n,a,b⟩ := Section.order_coeff hs x
    have k := Section.one_le_order_iff.mpr h
    rw [a] at k
    have k' : 1 ≤ n := by exact_mod_cast k
    rw [coeff_point_same,b];exact_mod_cast k'
  · rw [point_apply_zero e]
    exact Section.cDiv_nonneg hs p

theorem cDiv_eq_point {s : L.Section} (hs : s ≠ 0) {x : X.pts K} (h : s.app x = 0)
    (d : L.degree = 1) : s.cDiv hs = point x := by
  rw [← sub_eq_zero]
  apply line_degree_zero (sub_nonneg.mpr (point_le_cDiv hs h))
  have e := ((s.cDiv hs - point x).line_add (point x)).some.degree_eq
  rw [degree_mul, show (point x).line.degree = 1 from pointLine_degree x,
    sub_add_cancel, ← ((iso_line_iff (s.cDiv hs)).mpr ⟨s.rframe hs,rfl⟩).some.degree_eq, d] at e
  omega

theorem iso_pointLine {s : L.Section} (hs : s ≠ 0) {x : X.pts K} (h : s.app x = 0)
    (d : L.degree = 1) : Nonempty (Iso L (pointLine x)) :=
  (iso_line_iff _).mpr ⟨s.rframe hs,cDiv_eq_point hs h d⟩

theorem trivial_of_bc_curve {F : Type} [Field F] {i : K →+* F} (u : (L.bc i).Iso 1) :
    Nonempty (L.Iso 1) := by
  have d : L.degree = 0 := by rw [← degree_bc _ i,u.degree_eq,degree_one]
  have : Nontrivial L.Section := Module.finrank_pos_iff.mp (by
    rw [← finrank_bc _ i, u.sections.finrank_eq,finrank_one];decide)
  obtain ⟨s,h⟩ := exists_ne (0 : L.Section)
  exact ⟨(Section.frame_of_degree_zero h d).trivialize⟩

theorem iso_of_bc_curve {M : LineBundle X} {F : Type} [Field F] {i : K →+* F}
    (u : (L.bc i).Iso (M.bc i)) : Nonempty (L.Iso M) := by
  have e : (L * M⁻¹).cl = (1 : LineBundle X).cl :=
    cl_eq.mpr (trivial_of_bc_curve (i := i) ((u.tensor (.refl _)).trans (.mulInv _)))
  rw [cl_mul,cl_inv,cl_one,← sub_eq_add_neg,sub_eq_zero] at e
  exact cl_eq.mp e

end LineBundle
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
