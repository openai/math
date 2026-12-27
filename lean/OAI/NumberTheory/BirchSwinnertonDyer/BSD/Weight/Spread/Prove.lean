module

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Spread.Points
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Spread.Works
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Spread.Model
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.GraphTrace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Scalar.Trace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Fibered
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.WebRep
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.MotionOne
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Homotopy

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Gysin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Spread.Reduce
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Spread.Line.Fill
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ehresmann
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeometryRelative
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BettiPair

/-!
# Trace formula by induction on dimension
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

section

open CategoryTheory AlgebraicGeometry BSD.Common BSD.Plate

namespace BSD.Weight.Spread

open Filter
open scoped Analytic

open Scalar

variable (ℓ : ℕ) [Fact ℓ.Prime]
variable {A : Type} [CommRing A]

/-!
## Punctured-line step
-/

section

variable {R : Type} [CommRing R]
variable {B C : QP A} {Y : QP R}

private abbrev fiberWeb (h : Y.Woven) : Web R :=
  (Dia.of Y).web (.of h) (ZMod ℓ)

private lemma arithmetic_fiberWeb (h : Y.Woven) :
    Arithmetic (fiberWeb ℓ h) := by
  intro S _ r hr i
  exact ((Dia.of Y).bc i).web_rep ((Dia.Woven.of h).bc i) (ZMod ℓ) r hr

private lemma bundle (h : Y.Woven) (p : B.space.PointMap R)
    (a : A →+* ℂ) : IsBundle ((Y.projAlong p).hom.app a) :=
  h.fibered (p.param a)

private lemma maps_fixed {X : Type} [TopologicalSpace X] {F G : X → Type}
    {t : PathSys F} {u : PathSys G} {φ : ∀ x, F x → G x}
    (h : t.Maps u φ) {x} (b : Function.Bijective (φ x))
    (γ : PathQ x x) :
    (∀ a, u.along γ a = a) ↔ ∀ a, t.along γ a = a := by
  constructor
  · exact fun e a => b.1 ((h γ a).trans (e _))
  · intro e c
    obtain ⟨a,rfl⟩ := b.2 c
    rw [← h, e]

private lemma fiberWeb_fixed (h : Y.Woven) (p : B.space.PointMap R)
    {a : A →+* ℂ} {x : B.space.pt a} (γ : Path x x) :
    (∀ z, (fiberWeb ℓ h).tr (γ.map (point_cont p a)) z = z) ↔
      ∀ z, ((bundle h p a).hSys (ZMod ℓ)).along ⟦γ⟧ z = z :=
  maps_fixed ((h.fibered (p.param a)).maps_inclHomeo (ZMod ℓ))
    (Sing.pull_qi_homeomorph (Y.space.inclHomeo _ x) _) ⟦γ⟧

/-- Bundle detected on generic points by a compactifying connected cover. -/
def Shielded {f : Fr} {X B C : QP f.R}
    (u : X ⟶ B) (j : B ⟶ C) : Prop :=
  ∃ hu : IsBundle ((u.bc f.gen).hom.app cx), ∀ x,
    ∃ (D : QP f.R) (d : D ⟶ B) (hd : d.hom.IsEtCover),
      Scalar.Compactifies f.gen f.red j.hom d.hom ∧
      ConnectedSpace ((D.bc f.gen).space.pt cx) ∧
      Detects ℓ hu (d := d.bc f.gen) (hd.bc _) x

/-- After shrinking, generic tests are shielded. -/
theorem eventually_shielded [Ground A] [Ground R] (p : B.space.PointMap R)
    (h : Y.Woven) (j : B ⟶ C) [IsOpenImmersion j.hom.scheme.left]
    (hB : B.Dim 1) (hC : C.Proj) :
    ∀ᶠ t in Test.generic A, Shielded ℓ ((Y.projAlong p).bc t.a) (j.bc t.a) := by
  filter_upwards [eventually_model p (arithmetic_fiberWeb ℓ h) j hB hC] with t ht
  refine ⟨bundle h p (cx.comp t.gen), fun x => ?_⟩
  obtain ⟨D,d,hd,h₁,h₂,y,hy⟩ := ht x
  refine ⟨D,d,hd,h₁,h₂,y, fun γ => ?_⟩
  induction γ using Path.Homotopic.Quotient.ind with
  | mk γ => exact (hy γ).trans (fiberWeb_fixed ℓ h (QP.paramBC p t.a) γ)

theorem trace_along (p : B.space.PointMap R) (j : B ⟶ C)
    [IsOpenImmersion j.hom.scheme.left] (hC : C.Proj)
    {t : Test A} (ne : ℓ ≠ t.f.p)
    [Fintype (B.space.pt t.spec)] (i₀ : B.space.pt t.spec)
    (b : t.Points B)
    (hb : PlaneLike ((B.bc t.gen).space.pt cx))
    (h : Shielded ℓ ((Y.projAlong p).bc t.a) (j.bc t.a)) :
    t.f.q * t.trace ℓ (Y.along p) = ∑ i, (b.test p i).trace ℓ Y := by
  obtain ⟨hu,h⟩ := h
  obtain ⟨D,d,hd,c,conn,det⟩ := h (B.space.map cx rfl (b.gen i₀))
  choose g hg gw using b.exists_fiber p Y
  have := hd.finite
  have := hd.etale
  have := j.prop_bc @IsOpenImmersion inferInstance t.a
  exact graphTrace ℓ _ hb hu (t.symm_over (Y.projAlong p))
    i₀ b.gen b.fix_gen g hg _ gw (hd.bc t.f.gen) det
    (scalar ne (t.base_over j) (hC.bc _) b.point b.fix (fun x hx => by
      obtain ⟨y,-,hy⟩ := b.red_bij.surjOn hx
      exact ⟨y,hy,fun z hz => b.red_bij.injOn trivial trivial (hz.trans hy.symm)⟩) d c conn)

theorem law_along (p : B.space.PointMap R) (j : B ⟶ C)
    [IsOpenImmersion j.hom.scheme.left] (hC : C.Proj)
    {t : Test A} (ne : ℓ ≠ t.f.p)
    (i₀ : B.space.pt t.spec) (b : t.Points B)
    (hb : PlaneLike ((B.bc t.gen).space.pt cx))
    (h : Shielded ℓ ((Y.projAlong p).bc t.a) (j.bc t.a))
    {d : ℕ} (law : ∀ i, (b.test p i).Law ℓ Y d) :
    t.Law ℓ (Y.along p) (d+1) := by
  have := B.finite_pt t.spec
  let := Fintype.ofFinite (B.space.pt t.spec)
  rw [Test.Law, pow_succ, mul_assoc, trace_along ℓ p j hC ne i₀ b hb h, Finset.mul_sum,
    b.count p Y, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => law i

namespace Line

open Polynomial

/-- Uniform trace on fibers implies generic trace for the total over a punctured line. -/
theorem works_ray [Ground A] {P : A[X]} (hP : P ≠ 0) {Y : QP (ring P)}
    (h : Y.Woven) {d : ℕ} (law : ∀ t : Test (ring P), t.Law ℓ Y d) :
    Works ℓ (rayTotal P Y) (d+1) := by
  have := Ground.away hP
  filter_upwards [Test.eventually_ne_p ℓ, eventually_nonempty P hP,
    eventually_shielded ℓ (QP.paramSpec _ _) h (embed P) (dim_ray P) (proj_bar A)]
    with t ne i shield
  obtain ⟨i⟩ := i
  obtain ⟨b⟩ := exists_points P t
  exact law_along ℓ _ _ (proj_bar A) ne i b
    (plane_ray P _ ((ray P).space.map cx rfl (b.gen i))) shield (fun _ => law _)

end Line
end

/-!
## Additivity
-/

private lemma mv {X Y Z W : QP A} {i : Y ⟶ X} {j : Z ⟶ X} {a : W ⟶ Y} {b : W ⟶ Z}
    (h : QP.PB a b i j)
    (hi : IsOpenImmersion i.hom.scheme.left)
    (hj : IsOpenImmersion j.hom.scheme.left)
    (s : A →+* ℂ)
    (cov : ∀ x, x ∈ Set.range (i.hom.app s) ∨ x ∈ Set.range (j.hom.app s)) :
    Sing.MV (a.hom.app s) (b.hom.app s) (i.hom.app s) (j.hom.app s) := by
  have := h.prop _ hi
  have := h.flip.prop _ hj
  have ei := i.hom.isOpenEmbedding_app s
  have ej := j.hom.isOpenEmbedding_app s
  refine .of_cover (a.hom.isOpenEmbedding_app s).isEmbedding
    (b.hom.isOpenEmbedding_app s).isEmbedding ei.isEmbedding ej.isEmbedding
    (fun x => congr($(h.w).app s x)) (fun z hz => (h.range z).mpr hz) ?_
  rw [ei.isOpen_range.interior_eq, ej.isOpen_range.interior_eq]
  exact Set.eq_univ_of_forall cov

private theorem patch (d : ℕ) :
    Patchable (fun X : QP A => Works ℓ X d) := by
  intro X Y Z W i j a b h hi hj cov hy hz hw
  filter_upwards [hy,hz,hw] with t y z w
  have m := mv h hi hj (cx.comp t.gen) (cov _)
  have add : t.trace ℓ X + t.trace ℓ W = t.trace ℓ Y + t.trace ℓ Z :=
    χ_square ℓ (QP.hom_ext (h.bc t.gen).w)
      (t.symm_over a) (t.symm_over b) (t.symm_over i) (t.symm_over j) (m.excision _)
  unfold Test.Law at *
  rw [← add_left_inj (t.count W : ℚ_[ℓ])]
  conv_lhs => rw [← w, ← mul_add, add, mul_add, y, z]
  rw [← Nat.cast_add, ← Nat.cast_add, t.count_mv h hi hj (cov _)]

private theorem add [Ground A] {d : ℕ} {X Y U : QP A}
    {i : Y ⟶ X} {j : U ⟶ X}
    (h : QP.Complement i j) (hx : X.Dim (d+1)) (hy : Y.Dim d)
    (wy : Works ℓ Y d) (wu : Works ℓ U (d+1)) :
    Works ℓ X (d+1) := by
  have := h.closed
  have hi : QP.ClosedCodim i 1 := .of_dim hy hx rfl
  filter_upwards [Test.eventually_ne_p ℓ, wy, wu] with t ne y u
  have add : t.f.q * t.trace ℓ X = t.trace ℓ Y + t.f.q * t.trace ℓ U :=
    χ_complement ne (h.bc _) (hi.bc _) (t.symm_over i) (t.symm_over j)
  unfold Test.Law at *
  rw [pow_succ, mul_assoc, add, mul_add, y, ← mul_assoc, ← pow_succ, u,
    t.count_complement h, Nat.cast_add]

/-!
## Induction
-/

open IsLocalization

private lemma works_uniform [Ground A] {d : ℕ} {Y : QP A} (h : Works ℓ Y d) :
    ∃ x : A, x ≠ 0 ∧
      let Z := Y.bc (algebraMap A (Localization.Away x))
      Z.Woven ∧ ∀ t : Test (Localization.Away x), t.Law ℓ Z d := by
  obtain ⟨x,hx,X,p,D,j,_,hj,-⟩ := QP.exists_snc_away_one Y.toTrivial (QP.trivial_proj _)
  obtain ⟨y,hy,u⟩ := Test.generic_iff.mp h
  let i := algebraMap A (Localization.Away (x*y))
  have hxy : IsUnit (i (x*y)) := Away.algebraMap_isUnit _
  rw [map_mul, Commute.isUnit_mul_iff (Commute.all _ _)] at hxy
  refine ⟨x*y,mul_ne_zero hx hy,?_,fun t => u (t.restrict i) (hxy.2.map t.a)⟩
  change (Y.bc i).Woven
  rw [← Away.lift_comp (S := Localization.Away x) x hxy.1]
  exact (hj.woven p).bc (Away.lift x hxy.1)

end BSD.Weight.Spread

end

public section

open CategoryTheory AlgebraicGeometry Filter
open BSD.Plate

namespace BSD.Weight.Spread

variable {A : Type} [CommRing A]

/-- Uniform arithmetic trace formula after shrinking the base. -/
theorem works (ℓ : ℕ) [Fact ℓ.Prime] [Ground A] (X : QP A) {d : ℕ} (h : X.Dim d) :
    Works ℓ X d := by
  induction d generalizing A with
  | zero => exact works_zero ℓ X h
  | succ d ih =>
    refine reduce (patch ℓ (d+1)) (fun i => (works_iso ℓ i _).mp) ?_ X h
    intro Y hy
    obtain ⟨P,hP,w,u⟩ := works_uniform ℓ (ih Y hy)
    have wr := Line.works_ray ℓ hP w u
    obtain ⟨x,hx,Z,i,hz,c⟩ := Line.fill P hP hy
    have := Ground.away hx
    exact (works_away ℓ _ _ hx).mpr (add ℓ c ((Line.dim_total hy).bc _) hz
      (ih Z hz) ((works_away ℓ _ _ hx).mp wr))

lemma trace_impl (ℓ : ℕ) [Fact ℓ.Prime] [Algebra.FiniteType ℤ A]
    (i : A →+* K) (hi : Function.Injective i) (X : QP A) {d : ℕ} (h : X.Dim d) :
    ∀ᶠ f in Fr.filter, ∃ ha : f.Ready i,
      (f.q : ℚ_[ℓ]) ^ d * χlocal ℓ (X.bc i) f.g = Nat.card (X.space.pt ha.spec) :=
  have := Ground.of_inj i hi
  trace_of_works ℓ i hi X (works ℓ X h)

end BSD.Weight.Spread

end
end OAI.NumberTheory.BirchSwinnertonDyer
