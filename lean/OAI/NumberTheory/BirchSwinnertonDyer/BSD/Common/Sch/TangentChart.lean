module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SquareZero
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Tangent coordinates on affine charts
-/

@[expose] public section

noncomputable section


set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory

namespace BSD.Common.Sch

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
  {X Y : Sch R} {f : R →+* A} {g : R →+* B}
  {ι : Type}
  {M : Type} [AddCommGroup M] [Module A M] [Module Aᵐᵒᵖ M] [IsCentralScalar A M]
  {N : Type} [AddCommGroup N] [Module A N] [Module Aᵐᵒᵖ N] [IsCentralScalar A N]
  {Q : Type} [AddCommGroup Q] [Module B Q] [Module Bᵐᵒᵖ Q] [IsCentralScalar B Q]

namespace AffineSpace

variable {x : (affineSpace R ι).pt f}

def d (v : (affineSpace R ι).Split x M) (j : ι) : M :=
  (v.val j).snd

lemma d_post (L : M →ₗ[A] N) (v : (affineSpace R ι).Split x M) (j : ι) :
    d (Split.post L v) j = L (d v j) := rfl

/-- Tangents of affine space. -/
def splitEquiv (x : (affineSpace R ι).pt f) (M : Type) [AddCommGroup M]
    [Module A M] [Module Aᵐᵒᵖ M] [IsCentralScalar A M] :
    (affineSpace R ι).Split x M ≃ₗ[A] (ι → M) where
  toFun := d
  invFun t := ⟨fun j => ⟨x j,t j⟩, rfl⟩
  left_inv v := Split.ext (funext fun j =>
    TrivSqZeroExt.ext (congrFun v.reduce.symm j) rfl)
  right_inv _ := rfl
  map_add' u v := by
    obtain ⟨w,rfl,rfl⟩ := Split.exists_pair u v
    rw [← Split.post_add_coeff]
    rfl
  map_smul' _ _ := rfl


abbrev tangentEquiv (x : (affineSpace R ι).pt f) :
    (affineSpace R ι).Tangent x ≃ₗ[A] (ι → A) :=
  splitEquiv x A

lemma splitEquiv_apply (v : (affineSpace R ι).Split x M) (j : ι) :
    splitEquiv x M v j = (v.val j).snd := rfl

end AffineSpace

namespace AffChart

variable (c : X.AffChart) {x : X.pt f} {y : X.pt g}

lemma contains_split (hx : c.contains x) (v : X.Split x M) :
    c.contains v.val :=
  c.contains_of_nilSurj (SplitSq.nilSurj_proj _ _) (a := f) rfl _ (v.reduce.symm ▸ hx)

lemma fst_coord (hx : c.contains x) (s : c.S) (v : X.Split x M) :
    (c.coord s v.val).fst = c.coord s x := by
  have e := c.coord_map (c.contains_split hx v) (SplitSq.proj A M) (g := f) rfl s
  rw [v.reduce] at e
  exact e.symm

lemma snd_post (hx : c.contains x) (s : c.S) (L : M →ₗ[A] N) (v : X.Split x M) :
    (c.coord s (Split.post L v).val).snd = L (c.coord s v.val).snd := by
  rw [Split.post_val, c.coord_map (c.contains_split hx v)]
  rfl

/-- Differential of a coordinate, on tangent vectors with coefficients. -/
def dsplit (hx : c.contains x) (s : c.S) : X.Split x M →ₗ[A] M where
  toFun v := (c.coord s v.val).snd
  map_add' u v := by
    obtain ⟨w,rfl,rfl⟩ := Split.exists_pair u v
    rw [← Split.post_add_coeff, c.snd_post hx, c.snd_post hx, c.snd_post hx]
    rfl
  map_smul' _ _ := by rw [Split.smul_eq_post, c.snd_post hx]; rfl

/-- Differential of a coordinate. -/
abbrev dcoord (hx : c.contains x) (s : c.S) : X.Tangent x →ₗ[A] A :=
  c.dsplit hx s

lemma dsplit_apply (hx : c.contains x) (s : c.S) (v : X.Split x M) :
    c.dsplit hx s v = (c.coord s v.val).snd := rfl

lemma dcoord_apply (hx : c.contains x) (s : c.S) (v : X.Tangent x) :
    c.dcoord hx s v = (c.coord s v.val).snd := rfl

lemma dsplit_post (hx : c.contains x) (s : c.S)
    (L : M →ₗ[A] N) (v : X.Split x M) :
    c.dsplit hx s (Split.post L v) = L (c.dsplit hx s v) :=
  c.snd_post hx s L v

lemma dsplit_map (hx : c.contains x) (hy : c.contains y) (s : c.S)
    (i : A →+* B) (hi : i.comp f = g) (h : X.map i hi x = y)
    (L : M →ₛₗ[i] Q) (v : X.Split x M) :
    c.dsplit hy s (Split.map i hi h L v) = L (c.dsplit hx s v) := by
  rw [dsplit_apply, Split.map_val, c.coord_map (c.contains_split hx v)]
  rfl

lemma dcoord_map (hx : c.contains x) (hy : c.contains y) (s : c.S)
    (i : A →+* B) (hi : i.comp f = g) (h : X.map i hi x = y)
    (v : X.Tangent x) :
    c.dcoord hy s (X.tangentMap i hi h v) = i (c.dcoord hx s v) :=
  c.dsplit_map hx hy s i hi h i.toSemilinearMap v

lemma MapsTo.dsplit_splitTo {c : X.AffChart} {u : X ⟶ Y} {d : Y.AffChart} (h : c.MapsTo u d)
    {z : Y.pt f} (e : u.app f x = z) (hx : c.contains x) (hz : d.contains z)
    (s : d.S) (v : X.Split x M) :
    d.dsplit hz s (u.splitTo e M v) = c.dsplit hx (h.map s) v :=
  congrArg TrivSqZeroExt.snd (h.coord (c.contains_split hx v) s)

lemma dsplit_ext (hx : c.contains x) {u v : X.Split x M}
    (h : ∀ s, c.dsplit hx s u = c.dsplit hx s v) : u = v :=
  Split.ext (c.eq_of_coord_eq (c.contains_split hx u) (c.contains_split hx v)
    (fun s => TrivSqZeroExt.ext ((c.fst_coord hx s u).trans (c.fst_coord hx s v).symm) (h s)))

lemma coord_realize {I : Ideal A} (hI : I^2 = ⊥) (hx : c.contains x) (s : c.S)
    (v : X.Split x I) :
    c.coord s (Split.realize hI v) = c.coord s x + (c.dsplit hx s v).val := by
  rw [Split.realize, c.coord_map (c.contains_split hx v), SplitSq.realize_apply, c.fst_coord hx]
  rfl

lemma dsplit_add (hx : c.contains x) (s t : c.S) :
    c.dsplit hx (s+t) = c.dsplit hx s + c.dsplit (M := M) hx t := by
  refine LinearMap.ext fun v => ?_
  simp [dsplit_apply, c.coord_of_contains (c.contains_split hx v)]

lemma dsplit_mul (hx : c.contains x) (s t : c.S) :
    c.dsplit hx (s*t) = c.coord s x • c.dsplit hx t +
      c.coord t x • c.dsplit (M := M) hx s := by
  refine LinearMap.ext fun v => ?_
  have e : c.coord (s*t) v.val = c.coord s v.val * c.coord t v.val := by
    simp [c.coord_of_contains (c.contains_split hx v)]
  simp [dsplit_apply, e, c.fst_coord hx, op_smul_eq_smul]

lemma coord_const (hx : c.contains x) (r : R) :
    c.coord (c.a r) x = f r := by
  rw [c.coord_of_contains hx]
  exact RingHom.congr_fun (c.lift_a hx) _

lemma dsplit_const (hx : c.contains x) (r : R) :
    c.dsplit (M := M) hx (c.a r) = 0 := by
  refine LinearMap.ext fun v => ?_
  rw [dsplit_apply, c.coord_const (c.contains_split hx v)]
  rfl

lemma dsplit_const_mul (hx : c.contains x) (r : R) (s : c.S) :
    c.dsplit hx (c.a r * s) = f r • c.dsplit (M := M) hx s := by
  rw [dsplit_mul, dsplit_const, c.coord_const hx, smul_zero, add_zero]

/-- Tangent coordinates from a family of regular functions. -/
def dcoords (hx : c.contains x) (t : ι → c.S) : X.Split x M →ₗ[A] (ι → M) :=
  LinearMap.pi fun j => c.dsplit hx (t j)

lemma dcoords_apply (hx : c.contains x) (t : ι → c.S) (v : X.Split x M) (j : ι) :
    c.dcoords hx t v j = c.dsplit hx (t j) v := rfl

lemma bijective_dcoords (hx : c.contains x) (t : ι → c.S)
    (het : Etale (c.toAffine t).scheme.left) :
    Function.Bijective (c.dcoords (M := M) hx t) := by
  obtain ⟨x,rfl⟩ := (c.contains_iff_range x).mp hx
  have e : c.dcoords hx t ∘ c.hom.split x M =
      AffineSpace.splitEquiv _ M ∘ (c.toAffine t).split x M := by
    ext v j
    exact congrArg TrivSqZeroExt.snd (c.coord_app (t j) v.val)
  exact (Function.Bijective.of_comp_iff _ (c.hom.bijective_split M x)).mp
    (e.symm ▸ (AffineSpace.splitEquiv _ M).bijective.comp ((c.toAffine t).bijective_split M x))

/-- Tangent equivalence from étale coordinates. -/
def etaleEquiv (hx : c.contains x) (t : ι → c.S) (het : Etale (c.toAffine t).scheme.left)
    (M : Type) [AddCommGroup M] [Module A M] [Module Aᵐᵒᵖ M] [IsCentralScalar A M] :
    X.Split x M ≃ₗ[A] (ι → M) :=
  LinearEquiv.ofBijective _ (c.bijective_dcoords hx t het)

lemma etaleEquiv_apply (hx : c.contains x) (t : ι → c.S) (het : Etale (c.toAffine t).scheme.left)
    (v : X.Split x M) (j : ι) :
    c.etaleEquiv hx t het M v j = c.dsplit hx (t j) v := rfl

lemma finrank_tangent [Nontrivial A] [Finite ι] (hx : c.contains x) (t : ι → c.S)
    (het : Etale (c.toAffine t).scheme.left) :
    Module.finrank A (X.Tangent x) = Nat.card ι := by
  let := Fintype.ofFinite ι
  exact (c.etaleEquiv hx t het A).finrank_eq.trans (by simp [Nat.card_eq_fintype_card])

end AffChart

variable {n : ℕ}

lemma finrank_tangent (X : Sch R) (n : ℕ)
    [SmoothOfRelativeDimension n X.scheme.hom] [IsLocalRing A] (x : X.pt f) :
    Module.finrank A (X.Tangent x) = n := by
  obtain ⟨c,t,hx,het⟩ := X.exists_etale_chart_dim n x
  exact (c.finrank_tangent hx t het).trans (by simp)

lemma tangent_finite_local (X : Sch R) [Smooth X.scheme.hom]
    [IsLocalRing A] (x : X.pt f) : Module.Finite A (X.Tangent x) := by
  obtain ⟨c,n,t,hx,het⟩ := X.exists_etale_chart x
  exact Module.Finite.equiv (c.etaleEquiv hx t het A).symm

lemma smooth_dim_of_finrank_tangent [Smooth X.scheme.hom]
    (h : ∀ {K} [Field K] {f : R →+* K} (x : X.pt f),
      Module.finrank K (X.Tangent x) = n) :
    SmoothOfRelativeDimension n X.scheme.hom := by
  apply ringProp_of_charts (@SmoothOfRelativeDimension _)
  intro K _ f x
  obtain ⟨c,hx⟩ := X.exists_affChart_contains x
  obtain ⟨c,m,hx,-,hs⟩ := AffChart.exists_standard hx
  obtain ⟨t,het⟩ := exists_eval_etale hs
  have hm := c.finrank_tangent hx t ((c.etale_toAffine_iff t).mpr het)
  have : n = m := (h x).symm.trans (by simpa using hm)
  subst m
  exact ⟨c,hx,RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _ hs⟩

variable {K : Type} [Field K]

lemma AffChart.exists_dcoord {X : Sch K}
    (c : X.AffChart) {x : X.pt (.id K)} (hx : c.contains x)
    [Module.Finite K (X.Tangent x)]
    (L : X.Tangent x →ₗ[K] K) :
    ∃ s, c.coord s x = 0 ∧ c.dcoord hx s = L := by
  let := c.a.toAlgebra
  let d : c.S →ₗ[K] Module.Dual K (X.Tangent x) :=
    { toFun := c.dcoord hx
      map_add' := c.dsplit_add hx
      map_smul' r s := by
        rw [Algebra.smul_def]
        exact c.dsplit_const_mul hx r s }
  have h : d.range.dualCoannihilator = ⊥ := by
    refine le_bot_iff.mp fun v hv => ?_
    change v = 0
    apply c.dsplit_ext hx
    intro s
    rw [map_zero]
    exact (Submodule.mem_dualCoannihilator v).mp hv _ ⟨s,rfl⟩
  have e : d.range = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := d.range),
       h, Submodule.dualAnnihilator_bot]
  obtain ⟨s,rfl⟩ := LinearMap.range_eq_top.mp e L
  refine ⟨s + c.a (-c.coord s x), ?_, ?_⟩
  · rw [c.coord_of_contains hx, map_add, ← c.coord_of_contains hx, ← c.coord_of_contains hx,
      c.coord_const hx, RingHom.id_apply, add_neg_cancel]
  · rw [dcoord, dsplit_add, dsplit_const, add_zero]
    rfl

end BSD.Common.Sch

end OAI.NumberTheory.BirchSwinnertonDyer
