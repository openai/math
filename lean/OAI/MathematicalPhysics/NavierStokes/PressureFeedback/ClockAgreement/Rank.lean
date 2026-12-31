module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ClockAgreement
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.Base
public import OAI.Analysis.AsymptoticField.MatrixJet
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.DepthNormalization
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.Calculus.Deriv.Add


open OAI.Analysis.AsymptoticField.GaugeSpace
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ClockAgreement

open Analysis.AsymptoticField Filter Topology Set Matrix Asymptotics Function
open scoped FastCol FastMatrix Matrix.Norms.Elementwise

/-! ## Tracking (bounded, difference tends to zero)

Like equality through polynomial calculus.
-/

section

variable {I X : Type} [NormedAddCommGroup X]

structure Tracks (l : Filter I) (f g : I → X) : Prop where
  left : f =O[l] (fun _ => (1 : ℝ))
  diff : Tendsto (fun i => f i - g i) l (𝓝 0)

namespace Tracks

variable {l : Filter I} {f g u v : I → X}

lemma symm (h : Tracks l f g) : Tracks l g f where
  left := by simpa using h.left.sub (h.diff.isBigO_one ℝ)
  diff := by simpa using h.diff.neg

lemma trans (h : Tracks l f g) (k : Tracks l g u) : Tracks l f u :=
  ⟨h.left, by simpa using h.diff.add k.diff⟩

lemma refl {r : ℝ} (h : ∀ᶠ i in l, ‖f i‖ ≤ r) : Tracks l f f where
  left := (isBigO_one_iff ℝ).mpr ⟨_, eventually_map.mpr h⟩
  diff := by simp [tendsto_const_nhds]

lemma const (x : X) : Tracks l (fun _ => x) (fun _ => x) :=
  refl (Eventually.of_forall fun _ => le_rfl)

lemma congr_right (h : Tracks l f g) (e : g =ᶠ[l] v) : Tracks l f v :=
  ⟨h.left, h.diff.congr' ((EventuallyEq.refl _ f).sub e)⟩

lemma congr (h : Tracks l f g) (e : f =ᶠ[l] u) (e' : g =ᶠ[l] v) : Tracks l u v :=
  ((h.congr_right e').symm.congr_right e).symm

lemma mono (h : Tracks l f g) {l'} (hl : l' ≤ l) : Tracks l' f g :=
  ⟨h.left.mono hl, h.diff.mono_left hl⟩

lemma add (h : Tracks l f g) (k : Tracks l u v) :
    Tracks l (fun i => f i + u i) (fun i => g i + v i) :=
  ⟨h.left.add k.left, by simpa only [sub_add_sub_comm, add_zero] using h.diff.add k.diff⟩

lemma sub (h : Tracks l f g) (k : Tracks l u v) :
    Tracks l (fun i => f i - u i) (fun i => g i - v i) :=
  ⟨h.left.sub k.left, by
    have a := h.diff.sub k.diff
    rw [sub_self] at a
    exact a.congr fun _ => sub_sub_sub_comm ..⟩

lemma apply {f g : I → Fin 3 → X} (h : Tracks l f g) (j) :
    Tracks l (fun i => f i j) (fun i => g i j) :=
  ⟨isBigO_pi.mp h.left j, tendsto_pi_nhds.mp h.diff j⟩

lemma pi {f g : I → Fin 3 → X}
    (h : ∀ j, Tracks l (fun i => f i j) (fun i => g i j)) :
    Tracks l f g :=
  ⟨isBigO_pi.mpr fun j => (h j).left, tendsto_pi_nhds.mpr fun j => (h j).diff⟩

variable [Scale]

lemma mul {f g u v : I → 𝓡} (h : Tracks l f g) (k : Tracks l u v) :
    Tracks l (fun i => f i * u i) (fun i => g i * v i) where
  left := by simpa using h.left.mul k.left
  diff := by
    have hu := (isBigO_one_iff ℝ).mp k.left
    have hg := (isBigO_one_iff ℝ).mp h.symm.left
    have e := (h.diff.zero_mul_isBoundedUnder_le (g := u) hu).add
      (k.diff.zero_mul_isBoundedUnder_le (g := g) hg)
    rw [add_zero] at e
    exact e.congr fun _ => by ring

variable {a b : I → 𝓡} {x y v w : I → AsymptoticVector3} {A B M N : I → AsymptoticMatrix3}

lemma smul (h : Tracks l a b) (k : Tracks l x y) :
    Tracks l (fun i => a i • x i) (fun i => b i • y i) :=
  pi fun j => h.mul (k.apply j)

lemma dot (h : Tracks l x y) (k : Tracks l v w) :
    Tracks l (fun i => x i ⬝ᵥ v i) (fun i => y i ⬝ᵥ w i) := by
  have m j := (h.apply j).mul (k.apply j)
  simpa [dotProduct, Fin.sum_univ_three] using ((m 0).add (m 1)).add (m 2)

lemma row (h : Tracks l A B) (j) : Tracks l (fun i => A i j) (fun i => B i j) :=
  apply h j

lemma matrix (h : ∀ j, Tracks l (fun i => A i j) (fun i => B i j)) : Tracks l A B :=
  pi h

lemma transpose (h : Tracks l A B) : Tracks l (fun i => (A i)ᵀ) (fun i => (B i)ᵀ) :=
  matrix fun j => pi fun k => (h.row k).apply j

lemma mulVec (h : Tracks l A B) (k : Tracks l x y) :
    Tracks l (fun i => A i *ᵥ x i) (fun i => B i *ᵥ y i) :=
  pi fun j => (h.row j).dot k

lemma matMul (h : Tracks l A B) (k : Tracks l M N) :
    Tracks l (fun i => A i * M i) (fun i => B i * N i) :=
  matrix fun i => pi fun j => (h.row i).dot (k.transpose.row j)

lemma shear (h : Tracks l x y) (k : AsymptoticVector3) :
    Tracks l (fun i => DB.shear (x i) k) (fun i => DB.shear (y i) k) :=
  (const 1).add (matrix fun j => pi fun i => (h.apply j).mul (.const (k i)))

lemma det (h : Tracks l A B) : Tracks l (fun i => (A i).det) (fun i => (B i).det) := by
  simp only [Matrix.det_fin_three]
  have t i j k := (((h.row 0).apply i).mul ((h.row 1).apply j)).mul ((h.row 2).apply k)
  exact (((((t 0 1 2).sub (t 0 2 1)).sub (t 1 0 2)).add (t 1 2 0)).add (t 2 0 1)).sub (t 2 1 0)

lemma of_mulVec (h : ∀ u, Tracks l (fun i => A i *ᵥ u) (fun i => B i *ᵥ u)) :
    Tracks l A B :=
  matrix fun i => pi fun j => by simpa using (h (Pi.single j 1)).apply i

end Tracks

/-! ## Filtering over a time interval -/

lemma tends_iff {l : Filter I} {f : I → X} :
    Tendsto f l (𝓝 0) ↔ ∀ ε > 0, ∀ᶠ i in l, ‖f i‖ ≤ ε := by
  simp [Metric.nhds_basis_closedBall.tendsto_right_iff, Metric.mem_closedBall]

variable [Scale] {U V : Set 𝓡}

/-- Inspect at every time in `U` (uniform asymptotics). -/
def through (U : Set 𝓡) : Filter (ℕ × 𝓡) := atTop ×ˢ 𝓟 U

lemma through_mono (h : U ⊆ V) : through U ≤ through V :=
  prod_mono le_rfl (principal_mono.mpr h)

lemma through_mem (U : Set 𝓡) : ∀ᶠ i in through U, i.2 ∈ U :=
  tendsto_principal.mp tendsto_snd

lemma through_at {t} (ht : t ∈ U) : Tendsto (fun n => (n, t)) atTop (through U) :=
  tendsto_id.prodMk (tendsto_principal.mpr (Eventually.of_forall fun _ => ht))

lemma through_iff {P : ℕ × 𝓡 → Prop} :
    (∀ᶠ i in through U, P i) ↔ ∀ᶠ n in atTop, ∀ t ∈ U, P (n, t) :=
  eventually_prod_principal_iff

/-! ## Differentiating tracks -/

/-- Width certificate for interpolation. -/
structure Width (U : Set 𝓡) (s : 𝓡) : Prop where
  op : IsOpen U
  ne : s ≠ 0
  step : JetStep U {s}

variable [NormedSpace 𝓡 X]

/-- Time rate (used on open intervals). -/
abbrev dotT := dirDerivWithin (X := 𝓡) (Y := X) univ 1

variable {X₀ : ℕ → Type} [Model X X₀] [ModelVectorSpace X X₀] {s : 𝓡}

lemma Width.dot (w : Width U s) {f : 𝓡 → X} (h : JReg U {s} f) {A}
    (ha : ∀ t ∈ U, ‖f t‖ ≤ A) :
    ∀ t ∈ U, ‖dotT f t‖ ≤ A / ‖s‖ := by
  intro t ht
  obtain ⟨_, hf⟩ := h.jetNorm
  rw [le_div_iff₀' (norm_pos_iff.mpr w.ne), ← norm_smul, ← dirDerivWithin_smul_dir]
  exact ((h.reg.interp w.op Subset.rfl w.step hf ha t ht).cd (by simp)).norm

/-- The price in the `JReg` can depend on the sample index. -/
lemma Tracks.differentiate {f g : ℕ → 𝓡 → X}
    (h : Tracks (through U) (uncurry f) (uncurry g)) (w : Width U s)
    (hf : ∀ n, JReg U {s} (f n)) (hg : ∀ n, JReg U {s} (g n)) :
    Tracks (through U) (fun i => dotT (f i.1) i.2) (fun i => dotT (g i.1) i.2) where
  left := by
    obtain ⟨a, ha⟩ := (isBigO_one_iff ℝ).mp h.left
    exact (isBigO_one_iff ℝ).mpr ⟨_, eventually_map.mpr (through_iff.mpr <|
      (through_iff.mp (eventually_map.mp ha)).mono fun n hn => w.dot (hf n) hn)⟩
  diff := by
    refine tends_iff.mpr fun ε hε => through_iff.mpr ?_
    have hs := norm_pos_iff.mpr w.ne
    filter_upwards [through_iff.mp (tends_iff.mp h.diff _ (mul_pos hε hs))]
      with n hn t ht
    have m := w.op.mem_nhds ht
    rw [← ((hf n).reg.regAt m).cdr.dirDerivWithin_sub ((hg n).reg.regAt m).cdr]
    exact (w.dot ((hf n).sub (hg n)) hn t ht).trans (mul_div_cancel_right₀ _ hs.ne').le

end

/-! ## Setup for rank-one updates -/

variable [Scale]

/-- Prices and interpolation width on a piece. -/
structure Season (U : Set 𝓡) where
  width : 𝓡
  wide : Width U width
  depth : ℝ
  fee : ℝ
  fee_pos : 0 < fee
  pays : fee ^ 5 < depth
  span {s t} : s ∈ U → t ∈ U → ‖t - s‖ ≤ 1

/-- A sequence of matrix paths on one piece. -/
abbrev Sample := ℕ → 𝓡 → AsymptoticMatrix3

variable {U : Set 𝓡}

/-- Inputs from Cauchy's invariant and uniform estimates. -/
structure Played (r : Season U) (b : AsymptoticVector3) (A : Sample) : Prop where
  path (n) : PathOK U (A n)
  spin (n) : HasSpin U b (A n) (dotT (A n))
  bar (n) : ∀ t ∈ U, JetBound {r.width} (fun x => Geo.bar r.depth (A n x)) t r.fee
  size : ‖(Geo.scale r.depth)⁻¹ *ᵥ b‖ ≤ r.fee / r.depth

/-- Playing adjacent wave prefixes, new slot (k,g). -/
structure Layer (r : Season U) (b k g : AsymptoticVector3) (A B : Sample) : Prop where
  nz : k ≠ 0
  older : Played r b A
  newer : Played r (b + k ⨯₃ g) B
  tangent {u} : k ⬝ᵥ u = 0 →
    Tendsto (fun i => uncurry B i *ᵥ u - uncurry A i *ᵥ u) (through U) (𝓝 0)

variable {r : Season U} {b k g : AsymptoticVector3} {A B : Sample}

lemma Played.jet (a : Played r b A) (n) {t} (ht : t ∈ U) :
    JetBound {r.width} (A n) t (r.fee * ‖(Geo.scale r.depth)⁻¹‖) :=
  ((a.bar _ _ ht).matMul (.const _)).congr
    (Eventually.of_forall fun _ => (Geo.bar_unscale ..).symm)

lemma Played.cap (a : Played r b A) (n) : JReg U {r.width} (A n) :=
  ⟨(a.path n).reg, _, fun _ ht => a.jet n ht⟩

lemma Played.bounded (a : Played r b A) :
    Tracks (through U) (uncurry A) (uncurry A) :=
  .refl ((through_mem _).mono fun _ ht => (a.jet _ ht).norm)

/-! ## Picking up the shear -/

namespace Layer

/-- Fix a dual vector r with k·r = 1. -/
def dual (k : AsymptoticVector3) := (k ⬝ᵥ k)⁻¹ • k

lemma dot_dual (h : k ≠ 0) : k ⬝ᵥ dual k = 1 := by
  rw [dual, dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ (asymptoticVector_dot_self_pos h).ne']

def project (k u : AsymptoticVector3) := u - (k ⬝ᵥ u) • dual k

lemma dot_project (h : k ≠ 0) (u) : k ⬝ᵥ project k u = 0 := by
  rw [project, dotProduct_sub, dotProduct_smul, dot_dual h, smul_eq_mul, mul_one, sub_self]

def raw (k : AsymptoticVector3) (a c : AsymptoticMatrix3) : AsymptoticVector3 :=
  a.adjugate *ᵥ (c - a) *ᵥ dual k

def pickup (k : AsymptoticVector3) (a c : AsymptoticMatrix3) : AsymptoticVector3 :=
  project k (raw k a c)

lemma pickup_self (k a) : pickup k a a = 0 := by simp [pickup, raw, project]

/-- Shear displacement y: recover the added column, project onto k⊥.
Defined pointwise from A, B, so automatically matches across seams. -/
def slip (k : AsymptoticVector3) (A B : Sample) (n : ℕ) (t : 𝓡) :=
  pickup k (A n t) (B n t)

end Layer

local notation "y" => (Layer.slip k A B)

namespace Layer

variable (h : Layer r b k g A B)
include h

lemma rank_raw :
    Tracks (through U) (uncurry B)
      (fun i => uncurry A i * DB.shear (raw k (uncurry A i) (uncurry B i)) k) := by
  refine Tracks.of_mulVec fun u => ⟨(h.newer.bounded.mulVec (.const u)).left, ?_⟩
  apply (h.tangent (dot_project h.nz u)).congr'
  filter_upwards [through_mem U] with i hi
  -- Equality tested on the dual is exact; remainder on tangents.
  have d : (uncurry A i).det = 1 := (h.older.path _).det _ hi
  rw [← mulVec_mulVec, DB.shear, add_mulVec, one_mulVec, GramTriple.outer_mulVec, mulVec_add,
    mulVec_smul, raw, mulVec_adj_cancel d, sub_mulVec, smul_sub, project,
    mulVec_sub, mulVec_sub, mulVec_smul, mulVec_smul]
  abel

/-- Projection costs o(1) by the determinant formula. -/
lemma pickup_track :
    Tracks (through U) (uncurry y) (fun i => raw k (uncurry A i) (uncurry B i)) := by
  let y₀ := fun i => raw k (uncurry A i) (uncurry B i)
  have adj : Tracks (through U)
      (fun i => (uncurry A i).adjugate) (fun i => (uncurry A i).adjugate) :=
    .refl ((through_mem _).mono fun _ ht => (norm_adjugate_le _).trans
      (pow_le_pow_left₀ (norm_nonneg _) (h.older.jet _ ht).norm _))
  have bound : Tracks (through U) y₀ y₀ :=
    adj.mulVec ((h.newer.bounded.sub h.older.bounded).mulVec (.const _))
  have normal : Tracks (through U) (fun i => k ⬝ᵥ y₀ i) (fun _ => 0) := by
    apply (h.rank_raw.det.symm.sub (.const 1)).congr
    · filter_upwards [through_mem U] with i hi
      have d : (uncurry A i).det = 1 := (h.older.path _).det _ hi
      rw [det_mul, d, one_mul, DB.shear, vecMulVec_eq Unit,
        det_one_add_replicateCol_mul_replicateRow, add_sub_cancel_left]
    · exact (through_mem _).mono fun i hi => sub_eq_zero.mpr ((h.newer.path _).det _ hi)
  exact (bound.sub (normal.smul (.const (dual k)))).congr_right
    (Eventually.of_forall fun _ => by simp [y₀])

/-- The rank-one update up to vanishing error. -/
lemma rank :
    Tracks (through U) (uncurry B) (fun i => uncurry A i * DB.shear (uncurry y i) k) :=
  h.rank_raw.trans (h.older.bounded.matMul (h.pickup_track.symm.shear k))

/-! ## Darboux asymptotics -/

lemma bandwidth (n) : JReg U {r.width} (y n) := by
  have a := h.older.cap n
  have d := (h.newer.cap n).sub a
  refine ⟨?_, ?_⟩
  · have u := a.reg.adjugate.mulVec (d.reg.mulVec (.const (dual k)))
    exact u.sub (((RegularOn.const k).dot u).smul (.const _))
  obtain ⟨_, ja⟩ := a.jetNorm
  obtain ⟨_, jd⟩ := d.jetNorm
  exact ⟨_, fun _ ht =>
    let u := (ja _ ht).adjugate.mulVec ((jd _ ht).mulVec (.const (dual k)))
    u.sub (((JetBound.const k).dot u).smul (.const _))⟩

lemma tangent_slip (n) {t} (ht : t ∈ U) : k ⬝ᵥ dotT (y n) t = 0 := by
  have m := r.wide.op.mem_nhds ht
  have a := (RegularAt.const k).cdr.dirDerivWithin_dot ((h.bandwidth n).reg.regAt m).cdr 1
  have e : (fun t => k ⬝ᵥ y n t) = fun _ => 0 := funext fun _ => dot_project h.nz _
  rwa [e, dirDerivWithin_const, dirDerivWithin_const, zero_dotProduct, zero_add, eq_comm] at a

def approxPair (k) (A B : Sample) (n : ℕ) (t : 𝓡) :=
  DB.child (A n t, dotT (A n) t) k (slip k A B n t) (dotT (slip k A B n) t)

/-- Cauchy matrix after the update. -/
lemma beta :
    Tracks (through U) (fun i => DifferentialLayer.beta (B i.1 i.2, dotT (B i.1) i.2))
      (fun i => DifferentialLayer.beta (approxPair k A B i.1 i.2)) := by
  have cap n : JReg U {r.width} (fun t => A n t * DB.shear (y n t) k) :=
    let a := h.older.cap n
    let v := h.bandwidth n
    let ⟨_, ja⟩ := a.jetNorm
    let ⟨_, jv⟩ := v.jetNorm
    ⟨a.reg.matMul (RegularOn.add (.const _) (v.reg.vecMulVec (.const _))),
      _, fun _ ht => (ja _ ht).matMul (JetBound.add (.const _) ((jv _ ht).vecMulVec (.const _)))⟩
  have rate : Tracks (through U) (fun i => dotT (B i.1) i.2)
      (fun i => (approxPair k A B i.1 i.2).2) := by
    apply (h.rank.differentiate r.wide h.newer.cap cap).congr_right
    filter_upwards [through_mem U] with ⟨n, t⟩ ht
    have m := r.wide.op.mem_nhds (show t ∈ U from ht)
    have a := ((h.older.cap n).reg.regAt m).cdat 1
    have v := ((h.bandwidth n).reg.regAt m).cdat 1
    simpa [dotT, approxPair, DB.child, DB.shear] using
      (a.matMul ((HasRegularDerivAlongAt.const 1).add (v.vecMulVec (.const k)))).eqn
  exact (h.rank.transpose.matMul rate).sub (rate.transpose.matMul h.rank)

/-- Darboux equation up to vanishing error,
tested on arbitrary bounded tangents u. -/
lemma test {l : Filter (ℕ × 𝓡)} (hl : l ≤ through U)
    {u : ℕ × 𝓡 → AsymptoticVector3} (hu : Tracks l u u)
    (tan : ∀ᶠ i in l, k ⬝ᵥ u i = 0) :
    Tracks l (fun i =>
      let M := A i.1 i.2
      u i ⬝ᵥ ((Mᵀ * M) *ᵥ dotT (y i.1) i.2 + b ⨯₃ y i.1 i.2))
      (fun i => u i ⬝ᵥ g) := by
  have probe (i) (hi : k ⬝ᵥ u i = 0) (z) :
      u i ⬝ᵥ ((k ⨯₃ z) ⨯₃ dual k) = u i ⬝ᵥ z := by
    rw [cross_cross_eq_smul_sub_smul, dot_dual h.nz, one_smul, dotProduct_sub,
      dotProduct_smul, dotProduct_comm (u i) k, hi, smul_zero, sub_zero]
  -- Subtract the old spin, tested with u and the dual.
  apply (hu.dot (((h.beta.symm.mono hl).mulVec (.const (dual k))).sub
    (.const (b ⨯₃ dual k)))).congr
  · filter_upwards [tan, (through_mem U).filter_mono hl] with i hi m
    rw [approxPair, DB.beta_child, add_mulVec, (h.older.spin _).eq _ m,
      (h.older.spin _).eq _ m, add_sub_cancel_left, Stroke.wedge_mulVec]
    exact probe i hi _
  · filter_upwards [tan, (through_mem U).filter_mono hl] with i hi m
    rw [(h.newer.spin _).eq _ m, LinearMap.map_add₂, add_sub_cancel_left, probe i hi]

end Layer

/-! ## Energy estimate -/

/-- Discrepancy in energy test: displacement z, velocity u. -/
def residualForm (M : AsymptoticMatrix3) (b u z : AsymptoticVector3) : 𝓡 :=
  (M *ᵥ u) ⬝ᵥ (M *ᵥ u) + u ⬝ᵥ (b ⨯₃ z)

namespace Played

variable (a : Played r b A)
include a

local notation "S" => (Geo.scale r.depth)

lemma inverse (n) {t} (ht : t ∈ U) (u) :
    ‖S⁻¹ *ᵥ u‖ ≤ r.fee ^ 2 * ‖A n t *ᵥ u‖ := by
  have h := norm_le_mulVec (by simp [(a.path _).det _ ht]) (a.bar n t ht).norm (S⁻¹ *ᵥ u)
  rw [mulVec_mulVec, Geo.bar_unscale] at h
  exact h

lemma poison (u z) :
    ‖u ⬝ᵥ (b ⨯₃ z)‖ ≤ ‖S⁻¹ *ᵥ u‖ * ((r.fee / r.depth) * ‖S⁻¹ *ᵥ z‖) := by
  have triple : (S⁻¹ *ᵥ u) ⬝ᵥ ((S⁻¹ *ᵥ b) ⨯₃ (S⁻¹ *ᵥ z)) = u ⬝ᵥ (b ⨯₃ z) := by
    rw [cross_mulVec, dotProduct_comm, ← dotProduct_transpose_mulVec, mulVec_adj_cancel (by simp)]
  rw [← triple]
  exact (norm_dotProduct_le ..).trans (mul_le_mul_of_nonneg_left
    ((norm_crossProduct_le ..).trans (mul_le_mul_of_nonneg_right a.size (norm_nonneg _)))
    (norm_nonneg _))

/-- If normalized displacement is no bigger than normalized velocity,
then the b term cannot cancel the main term. -/
lemma absorb (n) {t} (ht : t ∈ U) {u z} (hz : ‖S⁻¹ *ᵥ z‖ ≤ ‖S⁻¹ *ᵥ u‖) :
    ‖residualForm (A n t) b u z‖ = ‖A n t *ᵥ u‖ ^ 2 := by
  have hf := r.fee_pos
  have hd := (pow_pos hf _).trans r.pays
  have hu := a.inverse n ht u
  rw [← norm_dotProduct_self]
  apply um_eq_rel ((div_lt_one hd).mpr r.pays)
  rw [residualForm, add_sub_cancel_left, norm_dotProduct_self]
  apply (a.poison ..).trans
  let m := r.fee ^ 2 * ‖A n t *ᵥ u‖
  have pm : 0 ≤ m := (norm_nonneg _).trans hu
  have pr := (div_pos hf hd).le
  calc
    _ ≤ m * ((r.fee / r.depth) * m) :=
      mul_le_mul hu (mul_le_mul_of_nonneg_left (hz.trans hu) pr) (mul_nonneg pr (norm_nonneg _)) pm
    _ = _ := by unfold m; ring

/-- On a subinterval, initial displacement and residual tend uniformly
to zero. Hence displacement tends uniformly to zero by contraction.

Normalizing input coordinates by S⁻¹ gives MVT control of displacement
by velocity (time span costs ≤ 1). Conversely, by `absorb` and
`inverse`, velocity must either be small or be strictly smaller than
displacement. Hence the maximum principle. -/
lemma energy {s t} (sub : uIcc s t ⊆ U) {z u : ℕ → 𝓡 → AsymptoticVector3}
    (reg : ∀ n, NearlyInternalOn (z n) (uIcc s t))
    (rate : ∀ n, ∀ x ∈ uIcc s t, HasDerivWithinAt (z n) (u n x) (uIcc s t) x)
    (res : Tendsto (fun i => residualForm (uncurry A i) b (uncurry u i) (uncurry z i))
      (through (uIcc s t)) (𝓝 0))
    (base : Tendsto (fun n => z n s) atTop (𝓝 0)) :
    Tendsto (uncurry z) (through (uIcc s t)) (𝓝 0) := by
  have linear {I : Type} {l : Filter I} {f : I → AsymptoticVector3}
    (M : AsymptoticMatrix3) (h : Tendsto f l (𝓝 0)) :
      Tendsto (fun i => M *ᵥ f i) l (𝓝 0) := by
    have c : Continuous M.mulVec := continuous_const.matrix_mulVec continuous_id
    exact (c.tendsto' _ _ (mulVec_zero _)).comp h
  suffices hz : Tendsto (fun i => S⁻¹ *ᵥ uncurry z i) (through (uIcc s t)) (𝓝 0) from
    (linear S hz).congr fun _ => mulVec_inv _ (by simp) _
  refine tends_iff.mpr fun ε he => through_iff.mpr ?_
  have hf := r.fee_pos
  have span := r.span (sub left_mem_uIcc) (sub right_mem_uIcc)
  filter_upwards [tends_iff.mp (linear S⁻¹ base) _ he,
    through_iff.mp (tends_iff.mp res ((ε / r.fee ^ 2) ^ 2) (by positivity))]
    with n hn low
  refine ((NearlyInternalOn.const S⁻¹).mulVec (reg n)).small_max
    (f' := fun x => S⁻¹ *ᵥ u n x) ?_ ?_ hn
  · intro x hx
    simpa using hasDerivWithinAt_cmulVec (hasDerivWithinAt_const _ _ S⁻¹) (rate n x hx)
  · intro x hx
    have h := mul_le_of_le_one_left (norm_nonneg (S⁻¹ *ᵥ u n x)) span
    rcases lt_or_ge ‖S⁻¹ *ᵥ u n x‖ ‖S⁻¹ *ᵥ z n x‖ with lt | ge
    · exact .inr (h.trans_lt lt)
    refine .inl ((h.trans (a.inverse n (sub hx) _)).trans ?_)
    rw [← le_div_iff₀' (pow_pos hf 2), ← sq_le_sq₀ (norm_nonneg _) (div_pos he (pow_pos hf _)).le,
      ← a.absorb n (sub hx) ge]
    exact low x hx

end Played

/-! ## Comparison -/

namespace Layer

variable {D : Set 𝓡} {a s t : 𝓡} {F : 𝓡 → AsymptoticMatrix3} {v : 𝓡 → AsymptoticVector3}
variable (h : Layer r b k g A B) (turn : Turn D a b F k g v)
variable (sub : uIcc s t ⊆ U) (sub' : uIcc s t ⊆ D)
variable (tr : Tracks (through (uIcc s t)) (uncurry A) (fun i => F i.2))

include h turn sub sub' tr

private lemma residual :
    Tendsto (fun i =>
      residualForm (uncurry A i) b (dotT (y i.1) i.2 - v i.2)
        (uncurry y i - intervalIntegral a i.2 v))
      (through (uIcc s t)) (𝓝 0) := by
  let l := through (uIcc s t)
  -- Test both Darboux equations against velocity discrepancy u.
  let u := fun i : ℕ × 𝓡 => dotT (y i.1) i.2 - v i.2
  have tan : ∀ᶠ i in l, k ⬝ᵥ u i = 0 :=
    (through_mem _).mono fun i hi => by
      unfold u
      rw [dotProduct_sub, h.tangent_slip _ (sub hi),
        turn.tan _ (sub' hi), sub_self]
  have hv : Tracks l (fun i => v i.2) (fun i => v i.2) :=
    let ⟨_, _, m⟩ := kSet_uIcc.exists_max_norm nonempty_uIcc (turn.reg.ni.mono sub')
    .refl ((through_mem _).mono fun _ hi => m _ hi)
  have hu : Tracks l u u :=
    let py := h.pickup_track
    let velocity := (py.trans py.symm).differentiate r.wide h.bandwidth h.bandwidth
    (velocity.mono (through_mono sub)).sub hv
  -- From tested Darboux subtract u · (metric) v.
  apply ((h.test (through_mono sub) hu tan).sub
    (hu.dot ((tr.transpose.matMul tr).mulVec hv))).diff.congr'
  filter_upwards [tan, through_mem (uIcc s t)] with i hi hm
  dsimp only
  rw [← turn.test _ (sub' hm) _ hi, dotProduct_add, dotProduct_add, add_sub_cancel_left]
  conv_rhs =>
    rw [residualForm, ← dotProduct_transpose_mulVec, mulVec_mulVec, mulVec_sub, map_sub,
      dotProduct_sub, dotProduct_sub]
  rw [sub_sub, add_sub_add_comm]
  rfl

/-- On a subinterval of this piece and of the turn's domain, A follows F.
If y displacements match the turn primitive at s (asymptotically),
then at t too, and B follows the child. -/
lemma compare (ord : D.OrdConnected) (ha : a ∈ D)
    (start : Tendsto (fun n => y n s) atTop (𝓝 (intervalIntegral a s v))) :
    Tendsto (fun n => y n t) atTop (𝓝 (intervalIntegral a t v)) ∧
      Tracks (through (uIcc s t)) (uncurry B) (fun i => Stroke.child ⟨F, k, v⟩ a i.2) := by
  have ty : Tracks (through (uIcc s t)) (uncurry y) (fun i => intervalIntegral a i.2 v) := by
    refine ⟨(h.pickup_track.mono (through_mono sub)).left,
      h.older.energy sub
        (z := fun n x => y n x - intervalIntegral a x v) (u := fun n x => dotT (y n) x - v x)
        ?_ ?_ (h.residual turn sub sub' tr) (tendsto_sub_nhds_zero_iff.mpr start)⟩
    · exact fun n => ((h.bandwidth n).reg.ni.mono sub).sub
        ((turn.reg.ni.intervalIntegral_right ord ha).mono sub')
    · intro n x hx
      have p := (h.bandwidth n).reg.regAt (r.wide.op.mem_nhds (sub hx))
      rw [dotT, dirDerivWithin_univ]
      exact p.diff.hasFDerivAt.hasDerivAt.hasDerivWithinAt.sub
        ((hasDerivWithinAt_intervalIntegral ord turn.reg.ni ha (sub' hx)).mono sub')
  constructor
  · apply tendsto_sub_nhds_zero_iff.mp
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using
      ty.diff.comp (through_at (t := t) right_mem_uIcc)
  · exact (h.rank.mono (through_mono sub)).trans (tr.matMul (ty.shear k))

end Layer
end PressureFeedback.ClockAgreement

end

end OAI.MathematicalPhysics.NavierStokes
