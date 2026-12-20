module
public import OAI.NumberTheory.BSD.AG.Curve.Chart
public import OAI.NumberTheory.BSD.AG.Space.QCS
public import OAI.NumberTheory.BSD.AG.Rel.Detect
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.FiniteType
import OAI.NumberTheory.BSD.AG.Air.Overlap

/-!
# Geometry on the internal model

QCS and chart consequences. Detection of zeros by any infinite
set of rational points.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG.Curve

open RankCircuits.EC (Geo)
open scoped Ring

variable {E : Geo} {A : Type} [CommRing A] {S : Space}

theorem GoodOn.exists_spec (hs : GoodOn E S) :
    ∃ (A : Type) (_ : CommRing A), Smooth E A ∧ Nonempty (Hom S (Spec A)) := by
  let s := Smooth.denom E
  have sm : Smooth E (Localization.Away s) :=
    (Smooth.iff_denom E _).mpr (by simpa using unit_away s)
  let f : ℤ →+* O S := Int.castRingHom _
  have hu : IsUnit (f s) := (O.isUnit_iff _).mpr (by
    rintro ⟨R,x⟩
    dsimp only
    have e : (f s).val x = s := map_intCast (O.eval x) s
    rw [e]
    exact (Smooth.iff_denom E _).mp (hs x))
  exact ⟨_,_,sm,⟨toSpec (IsLocalization.Away.lift s hu)⟩⟩

namespace Model

variable (m : Model E)

private theorem affine_inter (U V : Open S) [Affine U.space]
    (s : O U.space) (h : U.incl.pre V = basicOpen s) :
    Affine (U ⊓ V).space := by
  obtain ⟨_,hi,_⟩ := (Open.cart_inf U V).unique_iso (U.incl.cart_restrict V)
  rw [hi.affine_iff, h]
  infer_instance

theorem affine_chart_of [Affine S] (hs : GoodOn E S) (r : Bool) :
    Affine (m.chart S r).space := by
  obtain ⟨B, _, f, hf⟩ := Affine.witness (X := S)
  have := hs.smooth f
  have hi := ((m.bc f).cart_restrict (m.chart S r)).flip.isIso
    ((m.cart_bc f).flip.isIso hf)
  exact hi.affine_iff.mp (m.affine_chart _ _)

theorem pre_overlap (S : Space) (r : Bool) :
    (m.chart S r).incl.pre (m.chart S (!r)) = basicOpen (m.chartU S r) :=
  TopologicalSpace.Opens.ext (Set.ext fun p => (m.overlap p.x.2).symm)

theorem affine_chartXY [Affine S] (hs : GoodOn E S) :
    Affine (m.chartXY S).space := by
  have := m.affine_chart_of hs true
  let u := m.chartU S true
  let f := 1 + E.a*u^2 + E.b*u^3
  refine affine_inter _ _ f
    (TopologicalSpace.Opens.ext (Set.ext fun p => ?_))
  change IsUnit (m.y p.x.1.2) ↔ IsUnit (O.eval p.x f)
  simp only [f, map_add, map_mul, map_one, map_intCast, map_pow]
  exact (m.factor_unit p.x.2).symm

theorem qcs_spec (A : Type) [CommRing A] [Smooth E A] :
    QCS (m.over (Spec A)) := by
  refine QCS.of_cover _ (fun p => m.cover_chart p) (fun r => m.affine_chart A r) (fun r s => ?_)
  have := m.affine_chart A r
  by_cases h : r = s
  · rw [← h, inf_idem]; exact m.affine_chart _ _
  · obtain rfl : s = !r := by cases r <;> cases s <;> simp_all
    exact affine_inter _ _ _ (m.pre_overlap _ _)

theorem qcs [QCS S] (hs : GoodOn E S) : QCS (m.over S) := by
  obtain ⟨A, _, _, ⟨g⟩⟩ := hs.exists_spec
  have := m.qcs_spec A
  exact (m.cart_bc g).qcs

theorem free_chart (A : Type) [CommRing A] [Smooth E A] (r : Bool) :
    Module.Free A (O (m.chart (Spec A) r).space) :=
  Module.Free.of_equiv (m.chartEquiv A r).toLinearEquiv

theorem finiteType_air (E : Geo) (A : Type) [CommRing A] (r : Bool) :
    Algebra.FiniteType A (Air E A r) := by
  classical
  let s : Finset (Air E A r) := {Air.x, Air.y}
  let T := Algebra.adjoin A (s : Set (Air E A r))
  have hx : Air.x ∈ T := Algebra.subset_adjoin (by simp [s])
  have hy : Air.y ∈ T := Algebra.subset_adjoin (by simp [s])
  refine ⟨s, top_unique ?_⟩
  rintro a -
  induction a using Air.mon_induction with
  | mon => exact T.mul_mem (T.pow_mem hx _) (T.pow_mem hy _)
  | add _ _ ha hb => exact T.add_mem ha hb
  | smul _ _ hb => exact T.smul_mem hb _

theorem finiteType_chart (A : Type) [CommRing A] [Smooth E A] (r : Bool) :
    Algebra.FiniteType A (O (m.chart (Spec A) r).space) :=
  (finiteType_air E A r).equiv (m.chartEquiv A r)

variable {K : Type} [Field K]

theorem finite_fiber (r : Bool) (a : K) :
    {p : m.C (LR.of K) | m.In r p ∧ m.u r p = a}.Finite := by
  let s := {p : m.C (LR.of K) | m.In r p ∧ m.u r p = a}
  change s.Finite
  rcases s.eq_empty_or_nonempty with h|⟨p,hp⟩
  · simp [h]
  let b : K := m.v r p
  have hsq {q} (hq : q ∈ s) : (m.v r q : K)^2 = Air.curve E r a :=
    (m.curve hq.1).trans (by rw [hq.2])
  have sub : (fun q => (m.v r q : K)) '' s ⊆ {b,-b} := by
    rintro _ ⟨q,hq,rfl⟩
    exact sq_eq_sq_iff_eq_or_eq_neg.mp ((hsq hq).trans (hsq hp).symm)
  exact ((Set.toFinite _).subset sub).of_finite_image
    (fun _ hq _ hq' => m.ext_chart hq.1 hq'.1 (hq.2.trans hq'.2.symm))

theorem finite_compl (r : Bool) :
    {p : m.C (LR.of K) | ¬ m.In r p}.Finite := by
  refine (m.finite_fiber (!r) (0 : K)).subset ?_
  intro p hp
  have h : m.In (!r) p := by
    rcases m.cover p with h|h <;> cases r
    · exact (hp h).elim
    · exact h
    · exact h
    · exact (hp h).elim
  refine ⟨h, ?_⟩
  by_contra hu
  have := (m.overlap h).mp (show IsUnit (m.u (!r) p : K) from isUnit_iff_ne_zero.mpr hu)
  exact hp (by simpa using this)

open Polynomial in
private theorem joint {r : Bool} {ι : Type} (i : ι → Air E K r →+* K)
    (hb : ∀ t a, i t (algebraMap K _ a) = a)
    (hi : (Set.range (fun t => i t Air.x)).Infinite)
    (s : Air E K r) (hs : ∀ t, i t s = 0) : s = 0 := by
  let s' : Air E K r := Air.mk s.re (-s.im)
  have im : (s*s').im = 0 := by simp [s', mul_comm]
  have he : algebraMap K[X] _ (s*s').re = s*s' :=
    Air.ext rfl im.symm
  have heval (t : ι) :
      evalRingHom (i t Air.x) = (i t).comp (algebraMap K[X] _) :=
    ringHom_ext (fun a => (eval_C).trans (hb t a).symm) eval_X
  have hz : (s*s').re = 0 := by
    apply eq_zero_of_infinite_isRoot
    refine hi.mono ?_
    rintro _ ⟨t,rfl⟩
    change evalRingHom _ _ = 0
    rw [heval, RingHom.comp_apply, he, map_mul, hs, zero_mul]
  rw [hz, map_zero] at he
  rcases mul_eq_zero.mp he.symm with h|h
  · exact h
  · have : s = Air.mk s'.re (-s'.im) := Air.ext rfl (neg_neg _).symm
    rw [this,h]
    exact Air.ext rfl (neg_zero)

variable [Smooth E K]

def chartSample (K : Type) [Field K] [Smooth E K] (r : Bool) :
    Hom (Spec (Air E K r)) (m.over (Spec K)) :=
  (m.chart _ r).incl.comp (m.chart_iso K r).inv

theorem chartSample_spec (r : Bool) {R : LR} (p : (m.chart (Spec K) r).space R) :
    m.chartSample K r (m.chartSpec K r p) = p.1 := by
  simp [chartSample]

theorem chartSample_cover (p : Point (m.over (Spec K))) :
    ∃ r, p ∈ Set.range (m.chartSample K r).point := by
  rcases p with ⟨R,p⟩
  obtain ⟨r,h⟩ := m.cover_chart ⟨R,p⟩
  exact ⟨r, ⟨R,m.chartSpec K r ⟨p,h⟩⟩,
    congrArg (Point.mk R) (m.chartSample_spec r _)⟩

theorem detectZero {s : Set (m.C (LR.of K))} (hs : s.Infinite) :
    DetectZero (m.totalPt '' s) := by
  refine DetectZero.cover fun p => ?_
  obtain ⟨r,hp⟩ := m.chartSample_cover p
  refine ⟨_,_,hp,?_⟩
  let T := {q : m.C (LR.of K) // q ∈ s ∧ m.In r q}
  let e (q : T) : (m.chart (Spec K) r).space (LR.of K) := ⟨m.atPt q.1, q.2.2⟩
  let i (q : T) : Air E K r →+* K := m.chartSpec K r (e q)
  let U := Set.range fun q => i q Air.x
  have hi : U.Infinite := by
    intro h
    exact hs (((m.finite_compl (K := K) r).union
      (h.biUnion (fun a _ => m.finite_fiber r a))).subset (by
        intro q hq
        by_cases hr : m.In r q
        · let t : T := ⟨q,hq,hr⟩
          exact Or.inr (Set.mem_biUnion (show i t Air.x ∈ U from ⟨t,rfl⟩)
            ⟨hr,(m.chartSpec_x (e t)).symm⟩)
        · exact Or.inl hr))
  refine (DetectZero.spec_range i (joint i (fun q a => m.chartSpec_base (e q) a) hi)).mono ?_
  rintro _ ⟨q,rfl⟩
  exact ⟨q.1, q.2.1, congrArg (Point.mk _) (m.chartSample_spec r (e q)).symm⟩

theorem infinite (K : Type) [Field K] [Smooth E K] [IsAlgClosed K] :
    Infinite (m.C (LR.of K)) := by
  have h : Function.Surjective (fun p : m.C (LR.of K) => (m.x p : K)) := by
    intro a
    obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (Air.curve E false a) (by decide : 0 < 2)
    obtain ⟨p,-,hx,-⟩ := m.spec.surj (R := LR.of K) (IsCoord.affine hb)
    exact ⟨p,hx⟩
  exact Infinite.of_surjective _ h

variable {L M : Line (m.over (Spec K))}
  {s t : Val (m.over (Spec K))}

theorem zeros_finite (hs : L.Section s) (hne : s ≠ 0) :
    {q : m.C (LR.of K) | s (m.atPt q) = 0}.Finite := by
  by_contra h
  have hd := m.detectZero h
  apply hne
  refine Val.ext _ _ (fun {R} p => ?_)
  let t := (L.frame ⟨R,p⟩)⁻¹
  have ht : IsUnit (t.val p) := t.isUnit.map (Val.eval p)
  have hr : RegAt ⟨R,p⟩ (t.val * s) := hs _
  refine ht.mul_right_eq_zero.mp (hd.eq hr RegAt.zero ?_)
  refine Filter.Eventually.of_forall ?_
  rintro _ ⟨q,hq,rfl⟩
  change t.val _ * s (m.atPt q) = 0
  rw [hq,mul_zero]

theorem mul_ne_closed [IsAlgClosed K]
    (hs : L.Section s) (ht : M.Section t) (hs' : s ≠ 0) (ht' : t ≠ 0) :
    s*t ≠ 0 := by
  have := m.infinite K
  intro e
  exact Set.infinite_univ (((m.zeros_finite hs hs').union (m.zeros_finite ht ht')).subset
    (fun q _ => (mul_eq_zero (M₀ := K)).mp (congrArg (Val.eval (m.atPt q)) e)))

end Model
end OAI.NumberTheory.BSD.AG.Curve
