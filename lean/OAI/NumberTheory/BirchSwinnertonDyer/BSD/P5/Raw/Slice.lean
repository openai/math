module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Collect
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SquareZero
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Image
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Raw.Ribbon
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Raw.Primitive
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Ensign

/-!
# Boundary of endpoints

In a smooth quasi-projective over a field, the finite reduced boundary
formed from an arbitrary finite list of marked rational points.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public section

open CategoryTheory AlgebraicGeometry BSD.Common BSD.Plate Filter
open scoped BSD.Common.Analytic

namespace BSD.P5.Raw

variable {K : Type} [Field K]

/-- No nonzero complex tangents. -/
def Dots (Y : QP K) : Prop :=
  ∀ (b : K →+* ℂ) (y : Y.space.pt b), Subsingleton (Y.space.Tangent y)

variable (X : QP K) {ι : Type} (s : ι → X.space.pt (.id K))

structure Edge where
  Y : QP K
  j : Y ⟶ X
  closed : IsClosedImmersion j.hom.scheme.left
  dots : Dots Y
  anchor : ι → Y.space.pt (.id K)
  anchor_spec (i : ι) : j.hom.app (.id K) (anchor i) = s i

theorem edge_exists [Finite ι] : Nonempty (Edge X s) := by
  classical
  let I := Set.range s
  let f (i : I) : QP.trivial K ⟶ X := ⟨⟨fun b _ => X.space.map b rfl i.val, by
    rintro A B _ _ a _ φ rfl _
    symm
    exact X.space.map_map a (g := a) rfl φ rfl i.val⟩⟩
  have hf (i) : IsClosedImmersion (f i).hom.scheme.left := by
    apply QP.closed_of_comp _ X.toTrivial
    rw [show _ ≫ _ = 𝟙 _ from Subsingleton.elim .., QP.id_hom, Sch.scheme_id, Over.id_left]
    infer_instance
  obtain ⟨Y, g, j, hp, hj, hg⟩ := QP.collect_disjoint f hf (by
    intro i k hik
    apply Set.disjoint_left.mpr
    intro p hi hk
    obtain ⟨_, _, b, x, rfl⟩ := Sch.exists_support_field p
    obtain ⟨_, hi⟩ := (Sch.range_app_field (f i).hom x).mpr hi
    obtain ⟨_, hk⟩ := (Sch.range_app_field (f k).hom x).mpr hk
    apply hik
    apply Subtype.ext
    exact X.space.map_injective_ff (ff_field b) (g := b) rfl (hi.trans hk.symm))
  let κ (i : ι) : I := ⟨_, i, rfl⟩
  refine ⟨Y, j, hj, ?_, fun i => (g (κ i)).hom.app _ PUnit.unit, fun i =>
    (congrArg (fun u => (QP.Hom.hom u).app (.id K) PUnit.unit) (hg (κ i))).trans
      (X.space.map_id _)⟩
  · intro b y
    obtain ⟨⟨i, z⟩, rfl⟩ := (hp.bijective_app b).2 y
    have := hp.isOpen i
    have : Subsingleton ((QP.trivial K).space.Tangent z) :=
      ⟨fun _ _ => Sch.Split.ext (by rfl)⟩
    exact ((g i).hom.bijective_tangent z).2.subsingleton

variable {X s} (E : Edge X s) {R : Type} [CommRing R]

def Edge.mark (b : K →+* R) (i : ι) : E.Y.space.pt b :=
  E.Y.space.map b rfl (E.anchor i)

lemma Edge.apply (b : K →+* R) (i : ι) :
    E.j.hom.app b (E.mark b i) = X.space.map b rfl (s i) := by
  rw [Edge.mark, ← E.anchor_spec]
  exact E.j.hom.naturality ..

end BSD.P5.Raw

end

/-!
## The invariant forms in relative smooth periods

Our global algebraic form (`ribbon`) slices to the analytic `ensign`.
It is thus closed; and by the formula for the exponential pullback,
we can evaluate linear forms on logarithms by relative periods.
Here the choice of path is explicit.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry BSD.Common BSD.Plate Filter
open scoped BSD.Common.Analytic

namespace BSD.P5.Raw

namespace GroupQP

variable {K : Type} [Field K] (G : GroupQP K) (ℓ : G.Lie →ₗ[K] K)

theorem deg_ribbon : G.qp.Deg 1 (G.ribbon ℓ) :=
  G.qp.deg_iff.mpr fun _ => Blade.deg_of _

theorem slice_ribbon (b : K →+* ℂ) :
    (G.qp.bc b).slice (.id ℂ) (G.qp.rawBC b (G.ribbon ℓ)) =
      (G.bc b).ensign (G.lieDualBC b ℓ) :=
  funext fun x => ((G.bc b).ensign_apply _ x).symm

theorem d_ribbon : G.qp.d (G.ribbon ℓ) = 0 := by
  funext ⟨b, x⟩
  change (G.qp.bc b).slice (.id ℂ) (G.qp.rawBC b (G.qp.d (G.ribbon ℓ))) x = _
  rw [← G.qp.d_rawBC, QP.slice_d, slice_ribbon]
  exact congrFun ((G.bc b).d_ensign _) x

theorem pull_ribbon {Y : QP K} (h : Dots Y) (j : Y ⟶ G.qp) :
    j.raw (G.ribbon ℓ) = 0 := by
  funext x
  erw [QP.Hom.raw_apply, ribbon, Blade.pull_of]
  have := h _ x.pt
  rw [Pi.zero_apply, ← map_zero Blade.of]
  congr 1
  ext v
  rw [Subsingleton.elim v 0, map_zero, map_zero]

end GroupQP

variable {Y : Type} [TopologicalSpace Y] (M : Stage Y)
  (G : GS ℂ) [G.IsSmooth] [G.Separated] [G.FiniteType]

variable {x y : G.pt (.id ℂ)}

def needle (v : G.Lie) (hx : x = 0) (hy : y = G.exp v) : PathQ x y :=
  ((PathQ.some 0 v).push G.hol_exp.smooth.continuous).cast
    (hx.trans (map_zero _).symm) hy

/-- A relative period reads a value on a logarithm. -/
theorem evalRel_ensign (ℓ : G.Lie →ₗ[ℂ] ℂ)
    {j : Y → G.pt (.id ℂ)} (hj : M.Smooth (G.scene (.id ℂ)).toStage j)
    {s : M.dRRel _ hj} (hs : (M.dRRel _ hj).Cycle s)
    (hs₁ : s.1.val = G.ensign ℓ) (hs₂ : s.2 = 0)
    (v : G.Lie) {a b : Y} (h₀ : j a = 0) (hv : j b = G.exp v) :
    evalRel hj.continuous a b (needle G v h₀ hv)
      (M.perRel _ hj ((M.dRRel _ hj).cl s hs)) = ℓ v := by
  let P := Room G.Lie
  let β : P.dR := ⟨P.fn ℓ, fun x => P.good_fn.mpr ((Scene.hol_linear ℓ).smooth x)⟩
  have e : P.scalar β.val v - P.scalar β.val 0 = ℓ v := by
    rw [show P.scalar β.val = ℓ from P.scalar_fn _, map_zero, sub_zero]
  rw [← e]
  refine evalRel_endpoints hj G.hol_exp.smooth hs hs₂ β ?_ 0 v
    (.some _ _) (h₀.trans (map_zero _).symm) hv
  rw [hs₁]
  exact (P.d_fn _).trans (G.pull_exp_ensign ℓ).symm

section
variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
  {a b c : A} {f : A → B}

private lemma cast_trans (p : PathQ a b) (q : PathQ b c) {a' b' c'}
    (ha : a' = a) (hb : b' = b) (hc : c' = c) :
    (p.trans q).cast ha hc = (p.cast ha hb).trans (q.cast hb hc) := by
  subst a' b' c'; simp

private lemma push_eq {f' : A → B} (hf : Continuous f) (hf' : Continuous f')
    (e : f = f') (p : PathQ a b) {x y}
    (hx : x = f a) (hy : y = f b) (hx' : x = f' a) (hy' : y = f' b) :
    (p.push hf).cast hx hy = (p.push hf').cast hx' hy' := by
  subst f'; rfl

end

theorem needle_trans (u v w : G.Lie) (h : u + v = w)
    (hx : x = 0) (hu : x = G.exp u) (hv : y = G.exp v) (hw : y = G.exp w) :
    (needle G u hx hu).trans (needle G v hx hv) = needle G w hx hw := by
  have ct : Continuous (fun z => u + z) := by fun_prop
  let q := ((PathQ.some 0 v).push ct).cast (add_zero u).symm h.symm
  unfold needle
  rw [Subsingleton.elim (PathQ.some 0 w) ((PathQ.some 0 u).trans q),
    PathQ.push_trans, cast_trans _ _ _ hu]
  unfold q
  rw [PathQ.push_cast, Path.Homotopic.Quotient.cast_cast, ← PathQ.push_comp]
  congr 1
  apply push_eq
  ext z
  simp [← hu, hx]

theorem needle_nsmul (n : ℕ)
    (hc : Continuous (fun z : G.pt (.id ℂ) => n • z)) (v w : G.Lie) (h : n • v = w)
    (hx : x = 0) (hv : y = G.exp v) {a b} (ha : a = n • x) (hb : b = n • y)
    (h₀ : a = 0) (hw : b = G.exp w) :
    ((needle G v hx hv).push hc).cast ha hb = needle G w h₀ hw := by
  have ct : Continuous (fun z : G.Lie => n • z) := by fun_prop
  unfold needle
  rw [Subsingleton.elim (PathQ.some 0 w)
    (((PathQ.some 0 v).push ct).cast (smul_zero _).symm h.symm)]
  rw [PathQ.push_cast, PathQ.push_cast, Path.Homotopic.Quotient.cast_cast,
    Path.Homotopic.Quotient.cast_cast,
    ← PathQ.push_comp, ← PathQ.push_comp]
  apply push_eq
  funext z
  exact (map_nsmul _ _ _).symm

end BSD.P5.Raw

end

end OAI.NumberTheory.BirchSwinnertonDyer
