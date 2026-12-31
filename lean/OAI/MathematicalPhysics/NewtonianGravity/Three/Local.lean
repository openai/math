module

public import OAI.MathematicalPhysics.NewtonianGravity.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import OAI.MathematicalPhysics.NewtonianGravity.Three.GermBasic
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Lands

/-!
# Local analytic germs

The families of analytic functions in §§CF–CI are used on normalized domains.
We use the germ filter `⨆ x∈S, l ×ˢ 𝓝 x` on a **fixed** set of centers `S`.
For each center we have a uniform buffer; by compactness the same holds on any
compact subset. Reindexing along a map of filters is ubiquitous when widening
the family by finite indices of varying size (e.g. longer and longer words in
§CG). `aggregate` lets us sum back over these indices without
leaving the germ ring.
-/

@[expose] public section
noncomputable section
open Filter Topology

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

variable {ι κ : Type} {l : Filter ι} {u : Filter κ} {ρ : κ → ι}

/-- Widen the index filter, keeping uniformity in the new index. -/
def widen (l : Filter ι) (J : ι → Type) : Filter (Σ i, J i) :=
  comap Sigma.fst l

variable {J : ι → Type}

theorem tendsto_widen_fst : Tendsto Sigma.fst (widen l J) l :=
  tendsto_comap

theorem tendsto_widen_iff {r : κ → (Σ i, J i)} :
    Tendsto r u (widen l J) ↔ Tendsto (fun x => (r x).1) u l :=
  tendsto_comap_iff

theorem tendsto_widen_map (h : Tendsto ρ u l) :
    Tendsto (fun z => ⟨ρ z.1, z.2⟩) (widen u fun i => J (ρ i)) (widen l J) :=
  tendsto_widen_iff.mpr (h.comp tendsto_widen_fst)

theorem eventually_widen {P : (Σ i, J i) → Prop} :
    (∀ᶠ z in widen l J, P z) ↔ ∀ᶠ i in l, ∀ j : J i, P ⟨i, j⟩ := by
  refine eventually_comap.trans (eventually_congr ?_)
  exact Eventually.of_forall fun i =>
    ⟨fun h j => h _ rfl, by rintro h ⟨_, j⟩ rfl; exact h j⟩

theorem eventually_widen_prod {P : ((Σ i, J i) × κ) → Prop} :
    (∀ᶠ z in widen l J ×ˢ u, P z) ↔
      ∀ᶠ z in l ×ˢ u, ∀ j : J z.1, P (⟨z.1, j⟩, z.2) := by
  rw [eventually_prod_iff, eventually_prod_iff]
  constructor
  · rintro ⟨_, pa, _, pb, h⟩
    exact ⟨_, eventually_widen.mp pa, _, pb, fun hi _ hx j => h (hi j) hx⟩
  · rintro ⟨_, pa, _, pb, h⟩
    refine ⟨_, tendsto_widen_fst.eventually pa, _, pb, ?_⟩
    rintro ⟨_, j⟩ hi _ hx
    exact h hi hx j

namespace ADom

variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F] {S : Set E} {T : Set F}

/-- The normalized germ domain: locally uniform neighborhoods. -/
def «local» (l : Filter ι) (S : Set E) : ADom ι E where
  filter := ⨆ x ∈ S, l ×ˢ 𝓝 x
  thick := by
    intro P h
    simp only [eventually_iSup] at h ⊢
    intro x hx
    obtain ⟨_, ha, _, hb, hab⟩ := eventually_prod_iff.mp (h x hx)
    exact eventually_prod_iff.mpr ⟨_, ha, _, hb.eventually_nhds,
      fun hi _ hy => hy.mono (fun _ => hab hi)⟩

theorem eventually_local {P : ι × E → Prop} :
    (∀ᶠ z in (ADom.local l S).filter, P z) ↔
      ∀ x ∈ S, ∀ᶠ z in l ×ˢ 𝓝 x, P z := by
  simp only [ADom.local, eventually_iSup]

theorem prod_le_local {x : E} (hx : x ∈ S) :
    l ×ˢ 𝓝 x ≤ (ADom.local l S).filter :=
  le_iSup₂_of_le x hx le_rfl

theorem tendsto_local_fst :
    Tendsto Prod.fst (ADom.local l S).filter l :=
  tendsto_iSup.mpr fun _ => tendsto_iSup.mpr fun _ => tendsto_fst

theorem tendsto_local_mk {x : E} (hx : x ∈ S) :
    Tendsto (fun i => (i, x)) l (ADom.local l S).filter :=
  (tendsto_id.prodMk tendsto_const_nhds).mono_right (prod_le_local hx)

theorem tendsto_local_map {g : E → F} (h : Tendsto ρ u l)
    (hg : ∀ x ∈ S, ContinuousAt g x) (hm : Set.MapsTo g S T) :
    Tendsto (Prod.map ρ g) (ADom.local u S).filter (ADom.local l T).filter :=
  tendsto_iSup.mpr fun x => tendsto_iSup.mpr fun hx =>
    (h.prodMap (hg x hx)).mono_right (prod_le_local (hm hx))

theorem tendsto_local_reindex (h : Tendsto ρ u l) :
    Tendsto (fun z => (ρ z.1, z.2)) (ADom.local u S).filter (ADom.local l S).filter :=
  tendsto_local_map (g := id) h (fun _ _ => continuousAt_id) (fun _ => id)

theorem eventually_local_widen {P : (Σ i, J i) × E → Prop} :
    (∀ᶠ z in (ADom.local (widen l J) S).filter, P z) ↔
      ∀ᶠ z in (ADom.local l S).filter, ∀ j : J z.1, P (⟨z.1, j⟩, z.2) := by
  simp only [eventually_local, eventually_widen_prod]

end ADom

open Set Metric Asymptotics in
theorem Lands.of_bound {E α : Type} [NormedAddCommGroup E] [ProperSpace E]
    {l : Filter α} {x : α → E} (h : x =O[l] (fun _ => (1 : ℝ))) :
    Lands x l univ := by
  obtain ⟨M, h⟩ := (isBigO_one_iff ℝ).mp h
  refine (Lands.of_mem (isCompact_closedBall 0 M) ?_).mono (subset_univ _)
  have h' : ∀ᶠ a in l, ‖x a‖ ≤ M := h
  exact h'.mono fun _ => mem_closedBall_zero_iff.mpr

section

variable {E : Type} [TopologicalSpace E] {x : ι → E} {S : Set E} {M : ι → Set E}

theorem Lands.tendsto_local (h : Lands x l S) {j} (hj : Tendsto j l u) :
    Tendsto (fun i => (j i, x i)) l (ADom.local u S).filter := by
  rw [tendsto_iff_ultrafilter]
  intro v hv
  obtain ⟨_, ha, hx⟩ := h v hv
  exact ((hj.mono_left hv).prodMk hx).mono_right (ADom.prod_le_local ha)

/-- A local assertion on centers holds uniformly on the approaching sets. -/
lemma Approaches.local (h : Approaches l S M) {P : ι × E → Prop}
    (hp : ∀ᶠ x in (ADom.local l S).filter, P x) :
    ∀ᶠ i in l, ∀ x ∈ M i, P (i, x) :=
  eventually_wide.mp ((Lands.tendsto_local h wide_fst).eventually hp)

end

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {S : Set E} {T : Set F}
/-- Local analytic germs. -/
abbrev LGerm (l : Filter ι) (S : Set E) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  AGerm (ADom.local l S) F

/-- An analytic estimate on some fixed-size neighborhood of each point of S. -/
def LocEst (l : Filter ι) (S : Set E) (w : ι → ℝ) (f : ι → E → F) : Prop :=
  ∀ x ∈ S, AEst l (fun _ => x) 1 f w

/-- Analytic bound with radius units 1 near every fixed center. -/
def GEst (w : ι → ℝ) (a : LGerm l S F) : Prop :=
  LocEst l S w a.rep

namespace Cal

/-! ## Exponents
In the calibrated algebra we express powers in units of the encounter
exponent `A`; take `Scale.X = L^A`. Then `w p` means $L^{Ap}$.
-/

open Asymptotics
@[ext] structure Scale (l : Filter ι) where
  X : ι → ℝ
  pos : ∀ i, 0 < X i
  tends : Tendsto X l atTop

namespace Scale

variable (s : Scale l)

def reindex {ρ : κ → ι} (h : Tendsto ρ u l) : Scale u where
  X := s.X ∘ ρ
  pos i := s.pos (ρ i)
  tends := s.tends.comp h

def w (p : ℝ) : ι → ℝ := fun i => s.X i ^ p

theorem w_pos (p : ℝ) (i : ι) : 0 < s.w p i :=
  Real.rpow_pos_of_pos (s.pos i) p

@[simp] theorem w_zero : s.w 0 = 1 := funext fun _ => Real.rpow_zero _

theorem w_one : s.w 1 = s.X := funext fun _ => Real.rpow_one _

theorem w_add (p q : ℝ) : s.w (p + q) = s.w p * s.w q :=
  funext fun i => Real.rpow_add (s.pos i) p q

theorem w_neg (p : ℝ) : s.w (-p) = (s.w p)⁻¹ :=
  funext fun i => Real.rpow_neg (s.pos i).le p

theorem w_sub (p q : ℝ) : s.w (p - q) = s.w p / s.w q :=
  funext fun i => Real.rpow_sub (s.pos i) p q

theorem w_mul_nat (p : ℝ) (n : ℕ) : s.w (p * n) = s.w p ^ n :=
  funext fun i => Real.rpow_mul_natCast (s.pos i).le p n

theorem w_reindex {ρ : κ → ι} (h : Tendsto ρ u l) (p : ℝ) :
    (s.reindex h).w p = s.w p ∘ ρ := rfl

variable {p q : ℝ}

theorem tendsto_w_pos (hp : 0 < p) : Tendsto (s.w p) l atTop :=
  (tendsto_rpow_atTop hp).comp s.tends

theorem tendsto_w_neg (hp : p < 0) : Tendsto (s.w p) l (𝓝 0) := by
  rw [← neg_neg p]
  exact (tendsto_rpow_neg_atTop (neg_pos.mpr hp)).comp s.tends

theorem little (h : p < q) : s.w p =o[l] s.w q := by
  refine isLittleO_of_tendsto (fun i hi => ((s.w_pos q i).ne' hi).elim) ?_
  change Tendsto (s.w p / s.w q) _ _
  rw [← s.w_sub]
  exact s.tendsto_w_neg (sub_neg.mpr h)

theorem big (h : p ≤ q) : s.w p =O[l] s.w q :=
  h.eq_or_lt.elim (fun e => e ▸ isBigO_refl _ _) (fun h' => (s.little h').isBigO)

end Scale
/-- `Est s p a` means analytic estimate $O(X^p)$. -/
def Est (s : Scale l) (p : ℝ) (a : LGerm l S F) : Prop :=
  GEst (s.w p) a

end Cal

namespace AGerm

/-! ## Reindexing -/

/-- Convenience form of reindex for local germs. -/
def reidx (h : Tendsto ρ u l) (a : LGerm l S F) : LGerm u S F :=
  a.reindex ρ (ADom.tendsto_local_reindex h)

lemma Rep.reidx (h : Tendsto ρ u l) {a : LGerm l S F} {f} (hf : a.Rep f) :
    (a.reidx h).Rep (fun i => f (ρ i)) :=
  hf.reindex _

lemma reidx_id (a : LGerm l S F) :
    a.reidx tendsto_id = a :=
  (a.rep_ok.reidx tendsto_id).eq' a.rep_ok

lemma reidx_comp {ν : Type} {v : Filter ν} {σ : ν → κ}
    (h : Tendsto ρ u l) (k : Tendsto σ v u) (a : LGerm l S F) :
    (a.reidx h).reidx k = a.reidx (h.comp k) :=
  ((a.rep_ok.reidx h).reidx k).eq' (a.rep_ok.reidx (h.comp k))

section
variable (h : Tendsto ρ u l)

lemma reidx_const (c : ι → F) :
    reidx h (const c : LGerm l S F) = const (c ∘ ρ) :=
  ((const_rep c).reidx h).eq' (const_rep _)

lemma reidx_ident :
    reidx h (ident (ADom.local l S)) = ident (ADom.local u S) :=
  (ident_rep.reidx h).eq' ident_rep

lemma reidx_add (a b : LGerm l S F) :
    (a + b).reidx h = a.reidx h + b.reidx h :=
  ((a.rep_ok.add b.rep_ok).reidx h).eq' ((a.rep_ok.reidx h).add (b.rep_ok.reidx h))

lemma reidx_const_smul (r : ℝ) (a : LGerm l S F) :
    reidx h (r • a) = r • a.reidx h :=
  ((a.rep_ok.const_smul r).reidx h).eq' ((a.rep_ok.reidx h).const_smul r)

def reidxL : LGerm l S F →ₗ[ℝ] LGerm u S F where
  toFun := reidx h
  map_add' := reidx_add h
  map_smul' := reidx_const_smul h

lemma reidx_zero : reidx h (0 : LGerm l S F) = 0 :=
  map_zero (reidxL h)

lemma reidx_neg (a : LGerm l S F) : reidx h (-a) = -a.reidx h :=
  map_neg (reidxL h) _

lemma reidx_sub (a b : LGerm l S F) : reidx h (a - b) = a.reidx h - b.reidx h :=
  map_sub (reidxL h) _ _

lemma reidx_map (a : LGerm l S F) (A : F →L[ℝ] G) :
    (a.map A).reidx h = (a.reidx h).map A :=
  ((a.rep_ok.map A).reidx h).eq' ((a.rep_ok.reidx h).map A)

lemma reidx_app (a : LGerm l S (F →L[ℝ] G)) (b : LGerm l S F) :
    (a.app b).reidx h = (a.reidx h).app (b.reidx h) :=
  ((a.rep_ok.app b.rep_ok).reidx h).eq' ((a.rep_ok.reidx h).app (b.rep_ok.reidx h))

lemma reidx_pair (a : LGerm l S F) (b : LGerm l S G) :
    (a.pair b).reidx h = (a.reidx h).pair (b.reidx h) :=
  ((a.rep_ok.pair b.rep_ok).reidx h).eq' ((a.rep_ok.reidx h).pair (b.rep_ok.reidx h))

lemma reidx_der [CompleteSpace F] (a : LGerm l S F) :
    a.der.reidx h = (a.reidx h).der :=
  (a.rep_ok.der.reidx h).eq' (a.rep_ok.reidx h).der

lemma reidx_dir [CompleteSpace F] (a : LGerm l S F) (b : LGerm l S E) :
    (a.dir b).reidx h = (a.reidx h).dir (b.reidx h) :=
  ((a.rep_ok.dir b.rep_ok).reidx h).eq' ((a.rep_ok.reidx h).dir (b.rep_ok.reidx h))

variable {R : Type} [NormedCommRing R] [NormedAlgebra ℝ R]

lemma reidx_one : reidx h (1 : LGerm l S R) = 1 :=
  (one_rep.reidx h).eq' one_rep

lemma reidx_mul (a b : LGerm l S R) :
    reidx h (a * b) = a.reidx h * b.reidx h :=
  ((a.rep_ok.mul b.rep_ok).reidx h).eq' ((a.rep_ok.reidx h).mul (b.rep_ok.reidx h))

/-- Reindexing as algebra homomorphism. -/
def reidxHom : LGerm l S R →ₐ[ℝ] LGerm u S R :=
  AlgHom.ofLinearMap (reidxL h) (reidx_one h) (reidx_mul h)

lemma reidxHom_apply (a : LGerm l S R) : reidxHom h a = a.reidx h := rfl

lemma reidx_pow (a : LGerm l S R) (n : ℕ) :
    reidx h (a ^ n) = a.reidx h ^ n :=
  map_pow (reidxHom h) _ _

lemma reidx_smul [Module R F] [IsBoundedSMul R F] [IsScalarTower ℝ R F]
    (a : LGerm l S R) (b : LGerm l S F) :
    reidx h (a • b) = a.reidx h • b.reidx h :=
  ((a.rep_ok.smul b.rep_ok).reidx h).eq' ((a.rep_ok.reidx h).smul (b.rep_ok.reidx h))

end

/-! ## Fiber sums -/

variable (J : ι → Type) [∀ i, Fintype (J i)]

/-- Scaled sum over varying fibers, including empty fibers. -/
def aggregate (w : ι → ℝ) (a : LGerm (widen l J) S F) : LGerm l S F :=
  ofFun (fun i x => w i • ∑ j : J i, a.rep ⟨i, j⟩ x) (by
    have hu := ADom.eventually_local_widen.mp a.analytic_rep
    exact hu.mono fun z hz =>
      (Finset.analyticAt_fun_sum _ fun j _ => hz j).const_smul)

theorem Rep.aggregate (w : ι → ℝ) {a : LGerm (widen l J) S F} {f} (hf : a.Rep f) :
    (a.aggregate J w).Rep (fun i x => w i • ∑ j : J i, f ⟨i, j⟩ x) := by
  apply (ofFun_rep ..).congr
  exact (ADom.eventually_local_widen.mp hf.rep_eq).mono fun _ hz =>
    congrArg (_ • ·) (Finset.sum_congr rfl fun j _ => hz j)

variable (w : ι → ℝ)

lemma reidx_aggregate (h : Tendsto ρ u l) (a : LGerm (widen l J) S F) :
    (a.aggregate J w).reidx h =
      (a.reidx (tendsto_widen_map h)).aggregate (fun i => J (ρ i)) (fun i => w (ρ i)) :=
  ((a.rep_ok.aggregate J w).reidx h).eq'
    ((a.rep_ok.reidx (tendsto_widen_map h)).aggregate _ _)

lemma aggregate_const (c : (Σ i, J i) → F) :
    aggregate J w (const c : LGerm (widen l J) S F) =
      const (fun i => w i • ∑ j : J i, c ⟨i, j⟩) :=
  ((const_rep c).aggregate J w).eq' (const_rep _)

lemma aggregate_add (a b : LGerm (widen l J) S F) :
    (a + b).aggregate J w = a.aggregate J w + b.aggregate J w :=
  ((a.rep_ok.add b.rep_ok).aggregate J w).eq
    ((a.rep_ok.aggregate J w).add (b.rep_ok.aggregate J w))
    (.of_forall fun _ => by rw [Finset.sum_add_distrib, smul_add])

lemma aggregate_const_smul (r : ℝ) (a : LGerm (widen l J) S F) :
    (r • a).aggregate J w = r • a.aggregate J w :=
  ((a.rep_ok.const_smul r).aggregate J w).eq ((a.rep_ok.aggregate J w).const_smul r)
    (.of_forall fun _ => by rw [← Finset.smul_sum, smul_comm])

/-- Fiber sum as linear map. -/
def aggregateL : LGerm (widen l J) S F →ₗ[ℝ] LGerm l S F where
  toFun := aggregate J w
  map_add' := aggregate_add J w
  map_smul' := aggregate_const_smul J w

lemma aggregateL_apply (a : LGerm (widen l J) S F) :
    aggregateL J w a = a.aggregate J w := rfl

lemma aggregate_zero : aggregate J w (0 : LGerm (widen l J) S F) = 0 :=
  map_zero (aggregateL J w)

lemma aggregate_neg (a : LGerm (widen l J) S F) :
    aggregate J w (-a) = -a.aggregate J w :=
  map_neg (aggregateL J w) _

lemma aggregate_sub (a b : LGerm (widen l J) S F) :
    aggregate J w (a - b) = a.aggregate J w - b.aggregate J w :=
  map_sub (aggregateL J w) _ _

lemma aggregate_map (a : LGerm (widen l J) S F) (A : F →L[ℝ] G) :
    (a.map A).aggregate J w = (a.aggregate J w).map A :=
  ((a.rep_ok.map A).aggregate J w).eq ((a.rep_ok.aggregate J w).map A)
    (.of_forall fun _ => by rw [map_smul, map_sum])

lemma aggregate_app_right (a : LGerm l S (F →L[ℝ] G)) (b : LGerm (widen l J) S F) :
    ((a.reidx tendsto_widen_fst).app b).aggregate J w = a.app (b.aggregate J w) :=
  (((a.rep_ok.reidx tendsto_widen_fst).app b.rep_ok).aggregate J w).eq
    (a.rep_ok.app (b.rep_ok.aggregate J w))
    (.of_forall fun _ => by rw [map_smul, map_sum])

lemma aggregate_app_left (a : LGerm (widen l J) S (F →L[ℝ] G)) (b : LGerm l S F) :
    (a.app (b.reidx tendsto_widen_fst)).aggregate J w = (a.aggregate J w).app b :=
  ((a.rep_ok.app (b.rep_ok.reidx tendsto_widen_fst)).aggregate J w).eq
    ((a.rep_ok.aggregate J w).app b.rep_ok)
    (.of_forall fun _ => by rw [smul_apply, sum_apply])

lemma aggregate_der [CompleteSpace F] (a : LGerm (widen l J) S F) :
    a.der.aggregate J w = (a.aggregate J w).der := by
  symm
  apply (a.rep_ok.aggregate J w).der.eq (a.rep_ok.der.aggregate J w)
  filter_upwards [ADom.eventually_local_widen.mp a.analytic_rep] with z hz
  have hs := (Finset.analyticAt_fun_sum Finset.univ fun j _ => hz j).differentiableAt
  exact (fderiv_const_smul hs (w z.1)).trans
    (congrArg (_ • ·) (fderiv_fun_sum (fun j _ => (hz j).differentiableAt)))

lemma aggregate_dir_left [CompleteSpace F] (a : LGerm (widen l J) S F) (b : LGerm l S E) :
    (a.dir (b.reidx tendsto_widen_fst)).aggregate J w = (a.aggregate J w).dir b := by
  rw [dir, aggregate_app_left, aggregate_der]
  rfl

lemma aggregate_dir_right [CompleteSpace F] (a : LGerm l S F) (b : LGerm (widen l J) S E) :
    ((a.reidx tendsto_widen_fst).dir b).aggregate J w = a.dir (b.aggregate J w) := by
  rw [dir, ← reidx_der, aggregate_app_right]
  rfl

variable {R : Type} [NormedCommRing R] [NormedAlgebra ℝ R]

lemma aggregate_mul_right (a : LGerm l S R) (b : LGerm (widen l J) S R) :
    aggregate J w (a.reidx tendsto_widen_fst * b) = a * b.aggregate J w :=
  (((a.rep_ok.reidx tendsto_widen_fst).mul b.rep_ok).aggregate J w).eq
    (a.rep_ok.mul (b.rep_ok.aggregate J w))
    (.of_forall fun _ => by rw [mul_smul_comm, Finset.mul_sum])

lemma aggregate_mul_left (a : LGerm (widen l J) S R) (b : LGerm l S R) :
    aggregate J w (a * b.reidx tendsto_widen_fst) = a.aggregate J w * b := by
  rw [mul_comm, aggregate_mul_right, mul_comm]

lemma aggregate_smul_right [Module R F] [IsBoundedSMul R F] [IsScalarTower ℝ R F]
    (a : LGerm l S R) (b : LGerm (widen l J) S F) :
    aggregate J w (a.reidx (tendsto_widen_fst (J := J)) • b) = a • b.aggregate J w :=
  (((a.rep_ok.reidx tendsto_widen_fst).smul b.rep_ok).aggregate J w).eq
    (a.rep_ok.smul (b.rep_ok.aggregate J w))
    (.of_forall fun _ => by dsimp only; rw [← Finset.smul_sum, smul_comm])

lemma aggregate_scale (a : LGerm (widen l J) S F) (v : ι → ℝ) :
    a.aggregate J (v * w) = (const v : LGerm l S ℝ) • a.aggregate J w :=
  (a.rep_ok.aggregate J (v * w)).eq ((const_rep v).smul (a.rep_ok.aggregate J w))
    (.of_forall fun _ => mul_smul ..)

lemma aggregate_reidx (a : LGerm l S F) :
    (a.reidx tendsto_widen_fst).aggregate J w =
      (const (fun i => w i * Fintype.card (J i)) : LGerm l S ℝ) • a := by
  apply ((a.rep_ok.reidx tendsto_widen_fst).aggregate J w).eq ((const_rep _).smul a.rep_ok)
  exact .of_forall fun _ => by
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, mul_smul, Nat.cast_smul_eq_nsmul]

end AGerm

namespace AGerm

lemma reidx_pull (h : Tendsto ρ u l) (φ : LGerm l S F) (a : LGerm l T G)
    (hφ : φ.Into id (ADom.local l T))
    (hφ' : (φ.reidx h).Into id (ADom.local u T)) :
    (a.pull id φ hφ).reidx h = (a.reidx h).pull id _ hφ' :=
  ((a.rep_ok.pull φ.rep_ok hφ).reidx h).eq'
    ((a.rep_ok.reidx h).pull (φ.rep_ok.reidx h) hφ')

lemma aggregate_pull (J : ι → Type) [∀ i, Fintype (J i)] (w : ι → ℝ) (φ : LGerm l S F)
    (a : LGerm (widen l J) T G) (hφ : φ.Into id (ADom.local l T))
    (hφ' : (φ.reidx tendsto_widen_fst).Into id (ADom.local (widen l J) T)) :
    (a.pull id _ hφ').aggregate J w = (a.aggregate J w).pull id φ hφ :=
  ((a.rep_ok.pull (φ.rep_ok.reidx tendsto_widen_fst) hφ').aggregate J w).eq'
    ((a.rep_ok.aggregate J w).pull φ.rep_ok hφ)

end AGerm
end OAI.MathematicalPhysics.NewtonianGravity.Three

end
end

/-! ## Products and compact time for local domains -/

public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.ADom

open Filter Set Topology

variable {ι A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {l : Filter ι} {S : Set A} {T : Set B}

theorem tendsto_left :
    Tendsto (fun z => (z.1, z.2.1)) (ADom.local l (S ×ˢ T)).filter (ADom.local l S).filter :=
  tendsto_local_map (ρ := id) (g := Prod.fst) tendsto_id
    (fun _ _ => continuousAt_fst) (fun _ h => h.1)

theorem tendsto_right :
    Tendsto (fun z => (z.1, z.2.2)) (ADom.local l (S ×ˢ T)).filter (ADom.local l T).filter :=
  tendsto_local_map (ρ := id) (g := Prod.snd) tendsto_id
    (fun _ _ => continuousAt_snd) (fun _ h => h.2)

theorem tendsto_diag :
    Tendsto (fun z => (z.1, z.2, z.2)) (ADom.local l S).filter
      (ADom.local l (S ×ˢ S)).filter :=
  tendsto_local_map (ρ := id) (g := fun x => (x, x)) tendsto_id
    (fun _ _ => continuousAt_id.prodMk continuousAt_id) (fun _ h => ⟨h, h⟩)

theorem eventually_time_of_subset {K : Set B} (hK : IsCompact K) (hs : K ⊆ T)
    {P : ι × B × A → Prop} (h : ∀ᶠ z in (ADom.local l (T ×ˢ S)).filter, P z) :
    ∀ᶠ z in (ADom.local l S).filter, ∀ t ∈ K, P (z.1, t, z.2) := by
  refine eventually_local.mpr fun x hx => ?_
  have hb : ∀ᶠ z in (l ×ˢ 𝓝 x) ×ˢ 𝓝ˢ K, P (z.1.1, z.2, z.1.2) := by
    rw [hK.prod_nhdsSet_eq_biSup]
    refine eventually_iSup.mpr fun t => eventually_iSup.mpr fun ht => ?_
    have ht' : Tendsto (fun z => (z.1.1, z.2, z.1.2)) ((l ×ˢ 𝓝 x) ×ˢ 𝓝 t)
        (l ×ˢ 𝓝 (t, x)) :=
      tendsto_fst.fst.prodMk (tendsto_snd.prodMk_nhds tendsto_fst.snd)
    exact ht'.eventually (eventually_local.mp h _ ⟨hs ht, hx⟩)
  obtain ⟨_, ha, _, hb, he⟩ := eventually_prod_iff.mp hb
  exact ha.mono fun _ hz _ ht => he hz (subset_of_mem_nhdsSet hb ht)

theorem eventually_time {K : Set B} (hK : IsCompact K)
    {P : ι × B × A → Prop} (h : ∀ᶠ z in (ADom.local l (univ ×ˢ S)).filter, P z) :
    ∀ᶠ z in (ADom.local l S).filter, ∀ t ∈ K, P (z.1, t, z.2) :=
  eventually_time_of_subset hK (subset_univ _) h

end OAI.MathematicalPhysics.NewtonianGravity.Three.ADom
