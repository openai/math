module
public import OAI.NumberTheory.BSD.AG.Stage.Geo
public import OAI.NumberTheory.BSD.AG.Stage.Reg
public import OAI.NumberTheory.BSD.AG.Rel.Closed
import OAI.NumberTheory.BSD.AG.Rel.ProductDetect
import OAI.NumberTheory.BSD.AG.Rel.CurveDetect
import OAI.NumberTheory.BSD.AG.Stage.FLF
import OAI.NumberTheory.BSD.AG.End.FLFMapMore
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-!
# Detection on tower limits

For towers with affine transition maps and QCS stages we give a local
form of descent of regular functions, also descending a basis of opens.
Consequently vanishing can be detected on samples which are sufficiently
general at each stage, and irreducibility persists under appropriate
density assumptions. We also give a criterion for integrality of
a morphism on an affine open, useful for closed-set detection.

These are applied to elliptic stages.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.AG.Tower

open Filter Topology

variable {X : ℕ+ → Space} {Y : Space} {T : Tower X Y}

/-- Local descent of regularity with the neighborhood. -/
def LocalDescent (T : Tower X Y) : Prop :=
  ∀ {V : Set (Point Y)} (p : Point Y), V ∈ 𝓝 p → ∀ (s : Val Y), RegAt p s →
    ∃ (i : ℕ+) (U : Open (X i)) (t : Val (X i)),
      p ∈ (T.proj i).pre U ∧ ((T.proj i).pre U : Set (Point Y)) ⊆ V ∧
      (∀ q ∈ U, RegAt q t) ∧ ∀ q ∈ (T.proj i).pre U, (T.proj i).val t q.x = s q.x

theorem LocalDescent.basis (h : T.LocalDescent) {p : Point Y}
    {V : Set (Point Y)} (hp : V ∈ 𝓝 p) :
    ∃ i U, p ∈ (T.proj i).pre U ∧ ((T.proj i).pre U : Set (Point Y)) ⊆ V :=
  let ⟨i,U,_,h,k,_⟩ := h p hp _ RegAt.zero
  ⟨i,U,h,k⟩

theorem LocalDescent.detectZero (h : T.LocalDescent) {s : Set (Point Y)}
    (d : ∀ i, DetectZero ((T.proj i).point '' s)) :
    DetectZero s := by
  intro V hV f hf h0 p hp
  obtain ⟨i,U,t,hp',le,reg,e⟩ := h p (hV.mem_nhds hp) f (hf p hp)
  rw [← e _ hp']
  refine d i _ U.isOpen t reg ?_ ((T.proj i).point p) hp'
  rintro _ ⟨hq,q,hqs,rfl⟩
  exact (e _ hq).trans (h0 q ⟨le hq,hqs⟩)

theorem pre_lower (T : Tower X Y) {i j : ℕ+} (e : i ∣ j) (U : Open (X i)) :
    (T.proj j).pre ((T.lower i j e).pre U) = (T.proj i).pre U :=
  congrArg (fun f => f.pre U) (T.lower_comp_proj e)

theorem LocalDescent.preirreducibleSpace (h : T.LocalDescent)
    [∀ i, PreirreducibleSpace (Point (X i))] (d : ∀ i, DenseRange (T.proj i).point) :
    PreirreducibleSpace (Point Y) := by
  constructor
  rintro V W vo wo ⟨p,-,hp⟩ ⟨q,-,hq⟩
  obtain ⟨i,A,ha,leA⟩ := h.basis (vo.mem_nhds hp)
  obtain ⟨j,B,hb,leB⟩ := h.basis (wo.mem_nhds hq)
  rw [← T.pre_lower (dvd_mul_right i j)] at ha leA
  rw [← T.pre_lower (dvd_mul_left j i)] at hb leB
  obtain ⟨x,hx⟩ := nonempty_preirreducible_inter
    ((T.lower _ _ (dvd_mul_right i j)).pre A).isOpen
    ((T.lower _ _ (dvd_mul_left j i)).pre B).isOpen
    ⟨(T.proj _).point p,ha⟩ ⟨(T.proj _).point q,hb⟩
  obtain ⟨_,h',z,rfl⟩ := mem_closure_iff.mp (d _ x) _
    (TopologicalSpace.Opens.isOpen _ |>.inter (TopologicalSpace.Opens.isOpen _)) hx
  exact ⟨z,trivial,leA h'.1,leB h'.2⟩

/-- Descent on the preimage of an affine chart. -/
private def ChartDescent (T : Tower X Y) : Prop :=
  ∀ (i : ℕ+) (U : Open (X i)), Affine U.space → ∀ (s : Val Y),
    (∀ q ∈ (T.proj i).pre U, RegAt q s) →
    ∃ (j : ℕ+) (W : Open (X j)) (t : Val (X j)),
      (T.proj j).pre W = (T.proj i).pre U ∧
      (∀ q ∈ W, RegAt q t) ∧ ∀ q ∈ (T.proj i).pre U, (T.proj j).val t q.x = s q.x

private theorem aff_basis {U : Open Y} [Affine U.space]
    {V : Set (Point Y)} {p : Point Y} (hp : p ∈ U) (h : V ∈ 𝓝 p) :
    ∃ s : Val Y, (∀ q ∈ U, RegAt q s) ∧ IsUnit (s p.x) ∧
      ∀ q ∈ U, IsUnit (s q.x) → q ∈ V := by
  let p' : Point U.space := ⟨p.R,p.x,hp⟩
  have hv : U.incl.point ⁻¹' V ∈ 𝓝 p' :=
    U.incl.continuous_point.continuousAt h
  obtain ⟨⟨t,reg⟩,hp',le⟩ := Affine.mem_nhds_iff.mp hv
  obtain ⟨s,rfl⟩ := U.isOpenImmersion_incl.surjective_val t
  exact ⟨s,reg_open_iff.mp reg,hp',fun q hq u => le (a := ⟨q.R,q.x,hq⟩) u⟩

private theorem ChartDescent.basis (h : T.ChartDescent) [∀ i, QCS (X i)]
    (aff : (T.proj 1).IsAff) {p : Point Y} {V : Set (Point Y)} (hv : V ∈ 𝓝 p) :
    ∃ i U, p ∈ (T.proj i).pre U ∧ ((T.proj i).pre U : Set (Point Y)) ⊆ V ∧ Affine U.space := by
  obtain ⟨U,hp,-,a⟩ := QCS.affine_basis (p := (T.proj 1).point p) Filter.univ_mem
  have := aff.affine_pre U
  obtain ⟨s,reg,u,le⟩ := aff_basis (U := (T.proj 1).pre U) hp hv
  obtain ⟨j,W,t,hw,rt,e⟩ := h 1 U a s reg
  have wp : (T.proj j).point p ∈ W :=
    show p ∈ (T.proj j).pre W by rw [hw]; exact hp
  rw [← e p hp] at u
  obtain ⟨D,hd,leD,ad⟩ := QCS.affine_basis (inter_mem (W.isOpen.mem_nhds wp)
    ((rt _ wp).eventually_unit u))
  refine ⟨j,D,hd,fun q hq => ?_,ad⟩
  obtain ⟨qw,qt⟩ := leD (show (T.proj j).point q ∈ D from hq)
  have hu : q ∈ (T.proj 1).pre U := by rw [← hw]; exact qw
  exact le _ hu (by rw [← e q hu]; exact qt)

private theorem ChartDescent.localDescent (h : T.ChartDescent) [∀ i, QCS (X i)]
    (aff : (T.proj 1).IsAff) : T.LocalDescent := by
  intro V p hp s hs
  obtain ⟨i,U,hp',le,a⟩ := h.basis aff (inter_mem hp hs.eventually)
  obtain ⟨j,W,t,hw,rt,e⟩ := h i U a s (fun _ hq => (le hq).2)
  refine ⟨j,W,t,?_,?_,rt,?_⟩ <;> rw [hw]
  · exact hp'
  · exact fun _ hq => (le hq).1
  · exact e

private theorem chart_desc_aux {B : Space} (b : T.Base B)
    (h : ∀ i, (b.atLevel i).IsAff) {U : Open B} [Affine U.space]
    {s : Val Y} (hs : ∀ q ∈ b.topOpen U, RegAt q s) :
    ∃ (i : ℕ+) (t : Val (X i)), (∀ q ∈ b.levelOpen U i, RegAt q t) ∧
      ∀ q ∈ b.topOpen U, (T.proj i).val t q.x = s q.x := by
  have : ∀ i, Affine (b.levelOpen U i).space :=
    fun i => Hom.IsAff.affine_pre (h i) _
  obtain ⟨i,⟨z,r⟩,he⟩ := (b.preTower U).reg_descend_affine
    ⟨_,reg_open_iff.mpr hs⟩
  obtain ⟨t,rfl⟩ := (b.levelOpen U i).isOpenImmersion_incl.surjective_val z
  have ev :
      ((b.levelOpen U i).incl.comp ((b.preTower U).proj i)).val t =
      (b.topOpen U).incl.val s := congrArg O.val he
  rw [b.preTower_proj] at ev
  exact ⟨i,t,reg_open_iff.mp r,fun q hq =>
    congrArg (fun v => v (show (b.topOpen U).space q.R from ⟨q.x,hq⟩)) ev⟩

private theorem AffineLower.chartDescent (h : T.AffineLower) : T.ChartDescent := by
  intro i U _ s hs
  obtain ⟨k,t,r,e⟩ := chart_desc_aux (T.tailBase i)
    (fun _ => h _ _ _) (U := U) hs
  exact ⟨i*k,_,t,T.pre_lower (dvd_mul_right i k) U,r,e⟩

theorem AffineLower.localDescent (h : T.AffineLower) [∀ i, QCS (X i)] : T.LocalDescent :=
  (AffineLower.chartDescent h).localDescent (AffineLower.proj h 1)

namespace Base

variable {B : Space}

theorem restrict_comp_proj (b : T.Base B) (i : ℕ+) (U : Open B) :
    ((b.atLevel i).restrict U).comp ((b.preTower U).proj i) =
      b.atTop.restrict U := by
  apply U.isOpenImmersion_incl.cancel
  rw [← Hom.comp_assoc, ← ((b.atLevel i).cart_restrict U).comm,
      Hom.comp_assoc, b.preTower_proj, ← Hom.comp_assoc, b.proj]
  rfl

theorem isIntegral_restrict (b : T.Base B) {U : Open B} [Affine U.space]
    (ha : ∀ i, (b.atLevel i).IsAff)
    (hi : ∀ i, ((b.atLevel i).restrict U).reg.IsIntegral) :
    (b.atTop.restrict U).reg.IsIntegral := by
  intro s
  have : ∀ i, Affine (b.levelOpen U i).space :=
    fun i => Hom.IsAff.affine_pre (ha i) _
  obtain ⟨i,t,rfl⟩ := (b.preTower U).reg_descend_affine s
  rw [← b.restrict_comp_proj i]
  exact (hi i t).map ((b.preTower U).proj i).reg

end Base
end OAI.NumberTheory.BSD.AG.Tower

namespace OAI.NumberTheory.BSD.AG.stage

open RankCircuits.EC (Geo)

theorem rational_eq (E : Geo) (K : Type) [Field K] (t : Bool) (J : Scope) :
    rational K (stage E K t J) = Set.range (kPoint E K t J) := by
  ext p
  constructor
  · intro hp
    obtain ⟨⟨x,y⟩,hx,rfl⟩ := mem_rational.mp hp
    change x = _ at hx
    subst x
    exact ⟨y,rfl⟩
  · rintro ⟨_,rfl⟩; rfl

theorem lft [Curve.GeometryAPI] [Curve.ThetaAPI] [Curve.CoordAPI]
    (E : Geo) (A : Type) [CommRing A] [Smooth E A] (J : Scope) :
    LFT A (stage E A false J) :=
  (isPi_coordBase E A J).lft fun i =>
    have := Smooth.color E A i.val.color
    Curve.lft _ _

theorem proj_integral [Curve.IsogenyAPI] (E : Geo) (A : Type)
    [CommRing A] [Smooth E A] (J : Scope) (d : ℕ+)
    (U : Open (stage E A false J)) [Affine U.space] :
    ((proj E A J d).restrict U).reg.IsIntegral := by
  apply ((tower E A J).tailBase d).isIntegral_restrict
    (fun _ => step_isAff E A J _)
  intro i
  exact (Hom.FLF.reg (Cart.flf (Hom.cart_restrict _ U).flip
    (flf_step E A J _))).finite.to_isIntegral

variable [Curve.GeometryAPI]
variable (E : Geo) (K : Type) [Field K] [IsAlgClosed K] [Smooth E K] (J : Scope)

theorem detectZero_false :
    DetectZero (Set.range (kPoint E K false J)) ∧
    IrreducibleSpace (Point (stage E K false J)) := by
  have : ∀ i : ↥J, Smooth (i.val.color.geo E) K := fun _ => Smooth.color ..
  have : ∀ i : ↥J, QCS (Curve.over (i.val.color.geo E) (Spec K)) :=
    fun i => @Curve.GeometryAPI.qcs_spec _ _ _ _ (this i)
  have hr : ∀ i : ↥J, IrreducibleSpace (Point (Curve.over (i.val.color.geo E) (Spec K))) :=
    fun _ => Curve.irreducibleSpace ..
  rw [← rational_eq]
  have h := isPi_coordBase E K J
  exact ⟨h.detect_rational (fun _ => Curve.detect_rational _ _),
    h.irreducibleSpace (fun _ => Curve.detect_rational _ _)⟩

variable [Curve.IsogenyAPI]

theorem detectZero_of_isogeny (t : Bool) :
    DetectZero (Set.range (kPoint E K t J)) ∧
    IrreducibleSpace (Point (stage E K t J)) := by
  obtain ⟨h,_⟩ := detectZero_false E K J
  cases t
  · exact ⟨h,inferInstance⟩
  have hd (d) : DetectZero ((proj E K J d).point '' Set.range (kPoint E K true J)) := by
    apply h.mono
    rintro _ ⟨x,rfl⟩
    obtain ⟨⟨_,y⟩,he⟩ := proj_surjective_of_isogeny E K J d K (RingHom.id K, x)
    exact ⟨_,⟨y,rfl⟩,congrArg (kPoint E K false J) (congrArg (·.2) he)⟩
  have := qcs_false E K J
  have hl : (tower E K J).LocalDescent :=
    Tower.AffineLower.localDescent (tower_affineLower E K J)
  have := hl.preirreducibleSpace fun i =>
    (hd i).dense.mono (Set.image_subset_range _ _)
  exact ⟨hl.detectZero hd, { toNonempty := ⟨kPoint E K true J 0⟩ }⟩

theorem detectClosed_of_isogeny [Curve.ThetaAPI] [Curve.CoordAPI] (t : Bool) :
    DetectClosed (Set.range (kPoint E K t J)) := by
  rw [← rational_eq]
  cases t
  · exact .of_lft (lft _ _ _)
  apply DetectClosed.cover_open
  intro p
  obtain ⟨U,hp,_,h⟩ := lft E K J ((proj E K J 1).point p)
  refine ⟨_, show p ∈ (proj E K J 1).pre U from hp, ?_⟩
  have hi : ((proj E K J 1).pre U).incl.IsOver K := fun _ => rfl
  rw [hi.preimage_rational]
  have := Hom.IsAff.affine_pre (proj_isAff_of_isogeny E K J 1) U
  exact .of_integral ((proj E K J 1).restrict U) (fun _ => rfl) (proj_integral E K J 1 U) h

end OAI.NumberTheory.BSD.AG.stage
