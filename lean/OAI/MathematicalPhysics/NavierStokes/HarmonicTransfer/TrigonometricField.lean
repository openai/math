module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Cache
public import OAI.Analysis.AsymptoticField.Taylor
import OAI.Analysis.AsymptoticField.Representatives
import OAI.Analysis.AsymptoticField.JetScale
public import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

/-!
# Function spaces

For the carrier calculus we use spaces with a global upper bound on all
frequencies (derivative rates). Raising this cap gives a bigger space,
with the same sup norm. The norm controls all derivatives by interpolation.
-/

open OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField Set Filter Topology

/-- Named product family, reducing defeq costs when specializing nested products.
The high priority instance here only differs from the default by using this name.
Warning: as a result, one may need to specify constant models manually,
e.g. for using Av calculus in conjunction with this module. -/
abbrev modelProd (A B : ℕ → Type) (i : ℕ) := A i × B i

@[reducible] instance (priority := high) packModelProd
    {X Y : Type} {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀] :
    Model (X × Y) (modelProd X₀ Y₀) := inferInstance

variable [Scale] {X Y : Type} {X₀ Y₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

variable (X) in
/-- A domain and a frequency cap expressed as a neighborhood of testing directions.
The step condition is for interpolation of the derivative bounds on the whole domain.
-/
structure Tile where
  dom : Set X
  cap : Set X
  cap_mem : cap ∈ 𝓝 0
  nonempty : dom.Nonempty
  step : ∀ ⦃x v⦄, x ∈ dom → v ∈ cap → ∀ ⦃t : 𝓡⦄, ‖t‖ ≤ 1 → x + t • v ∈ dom
  model : ModelVectorSpace X X₀ := by infer_instance
  finite : FiniteDimensional 𝓡 X := by infer_instance

namespace Tile
variable (b : Tile X)

theorem isOpen : IsOpen b.dom := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have h : Tendsto (· - x) (𝓝 x) (𝓝 0) := by simpa using (continuous_id.tendsto x).sub_const x
  filter_upwards [h b.cap_mem] with y hy
  simpa using b.step hx (show y - x ∈ _ from hy) (t := 1) (by simp)

theorem uniqueDiffOn : UniqueDiffOn 𝓡 b.dom := b.isOpen.uniqueDiffOn

theorem eventually_cap (v : X) : ∀ᶠ t : 𝓡 in 𝓝 0, t • v ∈ b.cap :=
  (continuous_id.smul continuous_const).tendsto' 0 _ (zero_smul ..) b.cap_mem

theorem exists_cap (v : X) : ∃ t : 𝓡, t ≠ 0 ∧ t • v ∈ b.cap :=
  ((show ∀ᶠ t : 𝓡 in 𝓝[≠] 0, t ≠ 0 from self_mem_nhdsWithin).and
    ((b.eventually_cap v).filter_mono nhdsWithin_le_nhds)).exists

open Classical in
/-- Retraction sending any point outside the domain to a common base point. -/
def clip (x : X) : X := if x ∈ b.dom then x else b.nonempty.choose

theorem clip_mem (x : X) : b.clip x ∈ b.dom := by
  unfold clip
  split
  · assumption
  · exact b.nonempty.choose_spec

theorem clip_eq {x : X} (hx : x ∈ b.dom) : b.clip x = x := ite_eq_left hx

@[simp]
theorem clip_clip (x : X) : b.clip (b.clip x) = b.clip x := b.clip_eq (b.clip_mem x)

/-- This function is admissible in our space. -/
def Fits (f : X → 𝓒) : Prop :=
  RegularOn f b.dom ∧ ∃ A, ∀ x ∈ b.dom, JetBound b.cap f x A

theorem thick : JetThick b.dom b.cap :=
  fun _ hx _ hv _ ht => b.step hx hv ht.le

theorem jetStep : JetStep b.dom b.cap := by
  let := b.model
  exact b.thick.step

end Tile

namespace Tile.Fits

variable {b : Tile X} {f g : X → 𝓒}

theorem const (z : 𝓒) : b.Fits (fun _ => z) :=
  ⟨.const _, ‖z‖, fun _ _ => .const _⟩

theorem congr (hf : b.Fits f) (h : EqOn f g b.dom) : b.Fits g := by
  obtain ⟨hr, A, hA⟩ := hf
  exact ⟨hr.congr h.symm, A, fun _ hx => (hA _ hx).congr (h.symm.eventuallyEq_of_mem
    (b.isOpen.mem_nhds hx))⟩

theorem neg (hf : b.Fits f) : b.Fits (fun x => -f x) := by
  obtain ⟨hr, A, hA⟩ := hf
  exact ⟨hr.neg, A, fun _ hx => (hA _ hx).neg⟩

theorem star (hf : b.Fits f) : b.Fits (fun x => star (f x)) := by
  obtain ⟨hr, A, hA⟩ := hf
  exact ⟨hr.star, A, fun _ hx => (hA _ hx).star⟩

theorem add (hf : b.Fits f) (hg : b.Fits g) : b.Fits (fun x => f x + g x) := by
  obtain ⟨hr, A, hA⟩ := hf
  obtain ⟨hs, B, hB⟩ := hg
  exact ⟨hr.add hs, max A B, fun _ hx => (hA _ hx).add (hB _ hx)⟩

theorem sub (hf : b.Fits f) (hg : b.Fits g) : b.Fits (fun x => f x - g x) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

theorem mul (hf : b.Fits f) (hg : b.Fits g) : b.Fits (fun x => f x * g x) := by
  obtain ⟨hr, A, hA⟩ := hf
  obtain ⟨hs, B, hB⟩ := hg
  exact ⟨hr.mul hs, A * B, fun _ hx => (hA _ hx).mul (hB _ hx)⟩

theorem smul {R : Type} [CommSemiring R] [Algebra R 𝓒] (hf : b.Fits f) (r : R) :
    b.Fits (fun x => r • f x) := by
  simp only [Algebra.smul_def]
  exact (const _).mul hf

end Tile.Fits

/-- The function space of a tile. To simplify equality and evaluation, fields are
defined also outside the domain (constant there, via a retraction). -/
structure TrigonometricField (b : Tile X) where
  toFun : X → 𝓒
  valid : b.Fits toFun
  clipped : ∀ x, toFun (b.clip x) = toFun x

namespace TrigonometricField

variable {b : Tile X} {R S : Type}

instance : FunLike (TrigonometricField b) X 𝓒 where
  coe := toFun
  coe_injective := by rintro ⟨⟩ ⟨⟩ rfl; rfl

@[simp]
lemma toFun_eq_coe (f : TrigonometricField b) : f.toFun = f := rfl

@[simp]
lemma clip_apply (f : TrigonometricField b) (x : X) : f (b.clip x) = f x := f.clipped x

@[ext]
theorem ext {f g : TrigonometricField b} (h : ∀ x ∈ b.dom, f x = g x) : f = g :=
  DFunLike.ext f g fun x => by simpa using h _ (b.clip_mem x)

theorem fits (f : TrigonometricField b) : b.Fits f := f.valid
theorem reg (f : TrigonometricField b) : RegularOn f b.dom := f.valid.1

/-- Extending from an admissible function. -/
def of (f : X → 𝓒) (hf : b.Fits f) : TrigonometricField b where
  toFun x := f (b.clip x)
  valid := hf.congr fun _ hx => by rw [b.clip_eq hx]
  clipped _ := by rw [Tile.clip_clip]

theorem of_apply (f : X → 𝓒) (hf : b.Fits f) {x : X} (hx : x ∈ b.dom) :
    of f hf x = f x := congrArg f (b.clip_eq hx)

def const (z : 𝓒) : TrigonometricField b :=
  ⟨fun _ => z, .const z, fun _ => rfl⟩

instance : Zero (TrigonometricField b) := ⟨const 0⟩
instance : One (TrigonometricField b) := ⟨const 1⟩
instance : NatCast (TrigonometricField b) := ⟨fun n => const n⟩
instance : IntCast (TrigonometricField b) := ⟨fun z => const z⟩

-- Factor through regular definitions, as for Pack, to speed up defeq checks.
@[implicit_reducible] def negImpl : TrigonometricField b → TrigonometricField b :=
  fun f => ⟨fun x => -f x, f.fits.neg, by simp⟩

instance : Neg (TrigonometricField b) := ⟨negImpl⟩

@[implicit_reducible] def starImpl : TrigonometricField b → TrigonometricField b :=
  fun f => ⟨fun x => star (f x), f.fits.star, fun x => congrArg star (clip_apply f x)⟩

instance : Star (TrigonometricField b) := ⟨starImpl⟩

@[implicit_reducible] def addImpl : TrigonometricField b →
    TrigonometricField b → TrigonometricField b :=
  fun f g => ⟨fun x => f x + g x, f.fits.add g.fits, by simp⟩

instance : Add (TrigonometricField b) := ⟨addImpl⟩

@[implicit_reducible] def subImpl : TrigonometricField b →
    TrigonometricField b → TrigonometricField b :=
  fun f g => ⟨fun x => f x - g x, f.fits.sub g.fits, by simp⟩

instance : Sub (TrigonometricField b) := ⟨subImpl⟩

@[implicit_reducible] def mulImpl : TrigonometricField b →
    TrigonometricField b → TrigonometricField b :=
  fun f g => ⟨fun x => f x * g x, f.fits.mul g.fits, by simp⟩

instance : Mul (TrigonometricField b) := ⟨mulImpl⟩

@[implicit_reducible] def smulImpl [CommSemiring R] [Algebra R 𝓒] :
    R → TrigonometricField b → TrigonometricField b :=
  fun r f => ⟨fun x => r • f x, f.fits.smul r, by simp⟩

instance [CommSemiring R] [Algebra R 𝓒] : SMul R (TrigonometricField b) := ⟨smulImpl⟩

@[implicit_reducible] def powImpl : TrigonometricField b → ℕ → TrigonometricField b :=
  fun f n => ⟨fun x => f x ^ n, by
    induction n with
    | zero => simpa using (Tile.Fits.const (b := b) 1)
    | succ n ih =>
      simp only [pow_succ]
      exact ih.mul f.fits, by simp⟩

instance : Pow (TrigonometricField b) ℕ := ⟨powImpl⟩

instance : CommRing (TrigonometricField b) := by
  apply DFunLike.coe_injective.commRing
  all_goals intros; rfl

@[simp] lemma const_apply (z : 𝓒) (x) : (const z : TrigonometricField b) x = z := rfl
@[simp] lemma zero_apply (x) : (0 : TrigonometricField b) x = 0 := rfl
@[simp] lemma one_apply (x) : (1 : TrigonometricField b) x = 1 := rfl
@[simp] lemma natCast_apply (n : ℕ) (x) : (n : TrigonometricField b) x = n := rfl
@[simp] lemma intCast_apply (n : ℤ) (x) : (n : TrigonometricField b) x = n := rfl
@[simp] lemma ofNat_apply (n : ℕ) [n.AtLeastTwo] (x) :
    (ofNat(n) : TrigonometricField b) x = ofNat(n) := rfl
@[simp] lemma neg_apply (f : TrigonometricField b) (x) : (-f) x = -f x := rfl
@[simp] lemma star_apply (f : TrigonometricField b) (x) : star f x = star (f x) := rfl
@[simp] lemma add_apply (f g : TrigonometricField b) (x) : (f + g) x = f x + g x := rfl
@[simp] lemma sub_apply (f g : TrigonometricField b) (x) : (f - g) x = f x - g x := rfl
@[simp] lemma mul_apply (f g : TrigonometricField b) (x) : (f * g) x = f x * g x := rfl
@[simp] lemma pow_apply (f : TrigonometricField b) (n : ℕ) (x) : (f ^ n) x = f x ^ n := rfl

instance : StarRing (TrigonometricField b) :=
  DFunLike.coe_injective.starRing _ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

def ev (x : X) : TrigonometricField b →+* 𝓒 where
  toFun f := f x
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

@[simp] lemma ev_apply (x : X) (f : TrigonometricField b) : ev x f = f x := rfl

@[simp]
lemma sum_apply {ι : Type*} (s : Finset ι) (f : ι → TrigonometricField b) (x) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x :=
  map_sum (ev x) f s

section

variable [CommSemiring R] [Algebra R 𝓒]

@[simp] lemma smul_apply (r : R) (f : TrigonometricField b) (x) : (r • f) x = r • f x := rfl

instance : Algebra R (TrigonometricField b) where
  algebraMap := {
    toFun r := const ((algebraMap R 𝓒) r)
    map_one' := ext fun _ _ => map_one (algebraMap R 𝓒)
    map_zero' := ext fun _ _ => map_zero (algebraMap R 𝓒)
    map_add' r s := ext fun _ _ => map_add (algebraMap R 𝓒) r s
    map_mul' r s := ext fun _ _ => map_mul (algebraMap R 𝓒) r s
  }
  smul_def' r f := ext fun x _ => Algebra.smul_def r (f x)
  commutes' _ _ := mul_comm _ _

@[simp] lemma algebraMap_apply (r : R) (x) :
    (algebraMap R (TrigonometricField b) r) x = algebraMap R 𝓒 r := rfl

instance [Star R] [StarModule R 𝓒] : StarModule R (TrigonometricField b) :=
  ⟨fun r f => ext fun x _ => star_smul r (f x)⟩

instance : IsScalarTower R (TrigonometricField b) (TrigonometricField b) :=
  ⟨fun r f g => Algebra.smul_mul_assoc r f g⟩

instance : SMulCommClass R (TrigonometricField b) (TrigonometricField b) :=
  @Algebra.to_smulCommClass R (TrigonometricField b) _ _ inferInstance

instance : SMulCommClass (TrigonometricField b) R (TrigonometricField b) :=
  SMulCommClass.symm _ _ _

instance [CommSemiring S] [Algebra S 𝓒] :
    SMulCommClass R S (TrigonometricField b) := by infer_instance

instance [CommSemiring S] [Algebra S 𝓒] [SMul R S] [IsScalarTower R S 𝓒] :
    IsScalarTower R S (TrigonometricField b) :=
  ⟨fun r s f => ext fun x _ => smul_assoc r s (f x)⟩

end

/-! ### Sup norm, interpolation and completeness -/

@[implicit_reducible] def normImpl : TrigonometricField b → ℝ :=
  fun f => ⨆ x, ‖f x‖

instance : Norm (TrigonometricField b) := ⟨normImpl⟩

theorem norm_apply_le (f : TrigonometricField b) (x : X) : ‖f x‖ ≤ ‖f‖ := by
  obtain ⟨A, hA⟩ := f.fits.2
  refine le_ciSup (f := fun x => ‖f x‖) ⟨A, ?_⟩ x
  rintro _ ⟨y, rfl⟩
  simpa using (hA _ (b.clip_mem y)).norm

theorem norm_le {f : TrigonometricField b} {C : ℝ} (h : ∀ x ∈ b.dom, ‖f x‖ ≤ C) : ‖f‖ ≤ C :=
  ciSup_le fun x => by simpa using h _ (b.clip_mem x)

theorem norm_le_iff {f : TrigonometricField b} {C : ℝ} : ‖f‖ ≤ C ↔ ∀ x ∈ b.dom, ‖f x‖ ≤ C :=
  ⟨fun h x _ => (norm_apply_le f x).trans h, norm_le⟩

instance : NormedAddCommGroup (TrigonometricField b) :=
  let n : AddGroupNorm (TrigonometricField b) := {
    toFun := norm
    map_zero' := by change ⨆ x, ‖(0 : TrigonometricField b) x‖ = _; simp
    add_le' f g := norm_le fun x _ =>
      (norm_add_le (f x) (g x)).trans (add_le_add (norm_apply_le _ _) (norm_apply_le _ _))
    neg' f := iSup_congr fun x => norm_neg (f x)
    eq_zero_of_map_eq_zero' f h :=
      ext fun x _ => norm_le_zero_iff.mp ((norm_apply_le f x).trans h.le)
  }
  n.toNormedAddCommGroup

@[simp]
lemma norm_const (z : 𝓒) : ‖(const z : TrigonometricField b)‖ = ‖z‖ := by
  change ⨆ _ : X, ‖z‖ = _
  simp

instance : IsUltrametricDist (TrigonometricField b) :=
  .isUltrametricDist_of_isNonarchimedean_norm fun f g => norm_le fun x _ =>
    (IsUltrametricDist.norm_add_le_max (f x) (g x)).trans
      (max_le_max (norm_apply_le _ _) (norm_apply_le _ _))

instance : NormedCommRing (TrigonometricField b) where
  __ := (inferInstance : CommRing (TrigonometricField b))
  __ := (inferInstance : NormedAddCommGroup (TrigonometricField b))
  norm_mul_le f g := norm_le fun x _ =>
    norm_mul_le_of_le (norm_apply_le f x) (norm_apply_le g x)

instance : NormOneClass (TrigonometricField b) :=
  ⟨(norm_const 1).trans (norm_one)⟩

instance : NormedStarGroup (TrigonometricField b) :=
  ⟨fun f => norm_le fun x _ => (norm_star (f x)).le.trans (norm_apply_le f x)⟩

instance [NormedField R] [NormedAlgebra R 𝓒] : NormedAlgebra R (TrigonometricField b) where
  norm_smul_le _ f := norm_le fun x _ =>
    norm_smul_le_of_le le_rfl (norm_apply_le f x)

theorem dist_apply_le (f g : TrigonometricField b) (x : X) : dist (f x) (g x) ≤ dist f g := by
  rw [dist_eq_norm, dist_eq_norm]
  exact norm_apply_le (f - g) x

@[fun_prop]
theorem continuous_apply (x : X) : Continuous fun f : TrigonometricField b => f x :=
  (show LipschitzWith 1 _ from lipschitzWith_iff_dist_le_mul.mpr fun f g => by
    simpa using dist_apply_le f g x).continuous

theorem tsum_apply {ι : Type*} {f : ι → TrigonometricField b} (hf : Summable f) (x : X) :
    (∑' i, f i) x = ∑' i, f i x :=
  hf.map_tsum (ev x) (continuous_apply x)

theorem jet (f : TrigonometricField b) {x : X} (hx : x ∈ b.dom) : JetBound b.cap f x ‖f‖ := by
  let := b.model
  obtain ⟨A, hA⟩ := f.fits.2
  exact f.reg.interp b.isOpen (subset_refl _) b.jetStep hA
    (fun y _ => f.norm_apply_le y) x hx

instance : CompleteSpace (TrigonometricField b) := by
  let := b.model
  let := b.finite
  refine Metric.complete_of_cauchySeq_tendsto (fun u hu => ?_)
  have hc : UniformCauchySeqOn (fun n x => u n x) atTop b.dom := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε he
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε he
    exact ⟨N, fun m hm n hn _ _ => (dist_apply_le ..).trans_lt (hN m hm n hn)⟩
  let f (x : X) := limUnder atTop (fun n => u n x)
  have ht : TendstoUniformlyOn (fun n x => u n x) f atTop b.dom :=
    hc.tendstoUniformlyOn_of_tendsto (fun _ hx => (hc.cauchySeq hx).tendsto_limUnder)
  obtain ⟨A, hA⟩ := hu.isBounded_range.exists_norm_le
  obtain ⟨hr, hj, _⟩ := regularOn_limit_cjet b.isOpen b.cap_mem b.jetStep
    (fun n => (u n).reg)
    (fun n _ hx => ((u n).jet hx).mono (hA _ (mem_range_self n))) ht
  refine ⟨of f ⟨hr, A, hj⟩, Metric.tendsto_nhds.mpr (fun ε he => ?_)⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht _ (half_pos he)] with n hn
  rw [dist_comm, dist_eq_norm]
  refine lt_of_le_of_lt (norm_le (fun x hx => ?_)) (half_lt_self he)
  erw [sub_apply, of_apply _ _ hx, ← dist_eq_norm]
  exact (hn x hx).le

theorem diff (f : TrigonometricField b) {x : X} (hx : x ∈ b.dom) : DifferentiableAt 𝓡 f x :=
  (f.jet hx).reg.diff

end TrigonometricField

namespace FastPack
variable {b : Tile X}
fast_pack (TrigonometricField b)
end FastPack

open scoped FastPack

namespace TrigonometricField

variable {b : Tile X}

def evL (x : X) : TrigonometricField b →L[𝓒] 𝓒 where
  toFun f := f x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_apply x

@[simp] lemma evL_apply (x : X) (f : TrigonometricField b) : evL x f = f x := rfl

/-! ### Differential algebra -/

open scoped FastNormed FastCol

private theorem bounded_dirDerivWithin (v : X) :
    ∃ C : ℝ, ∀ f : TrigonometricField b, ∀ x ∈ b.dom,
      JetBound b.cap (dirDerivWithin univ v f) x (C * ‖f‖) := by
  obtain ⟨t, ht0, ht⟩ := b.exists_cap v
  exact ⟨‖t‖⁻¹, fun f x hx => by rw [← div_eq_inv_mul]; exact
    (f.jet hx).dirDerivWithin_of_smul_mem ht0 ht⟩

theorem fits_dirDerivWithin (v : X) (f : TrigonometricField b) :
    b.Fits (dirDerivWithin univ v f) := by
  obtain ⟨C, hC⟩ := bounded_dirDerivWithin (b := b) v
  exact ⟨f.reg.cds_univ b.isOpen [v], _, hC f⟩

def pdₗ (v : X) : TrigonometricField b →ₗ[𝓒] TrigonometricField b where
  toFun f := of _ (f.fits_dirDerivWithin v)
  map_add' f g := by
    ext x hx
    simp only [add_apply, of_apply _ _ hx]
    exact (f.jet hx).reg.cdr.dirDerivWithin_add (g.jet hx).reg.cdr v
  map_smul' z f := by
    ext x hx
    simp only [smul_apply, of_apply _ _ hx]
    exact (f.jet hx).reg.cdr.dirDerivWithin_const_mul z v

theorem bounded_pdₗ (v : X) : ∃ C : ℝ, ∀ f : TrigonometricField b, ‖pdₗ v f‖ ≤ C * ‖f‖ := by
  obtain ⟨C, hC⟩ := bounded_dirDerivWithin (b := b) v
  exact ⟨C, fun f => norm_le (fun x _ => (hC f _ (b.clip_mem x)).norm)⟩

/-- Directional derivative. -/
def pd (v : X) : TrigonometricField b →L[𝓒] TrigonometricField b :=
  (pdₗ v).mkContinuousOfExistsBound (bounded_pdₗ v)

theorem pd_apply (v : X) (f : TrigonometricField b) {x : X} (hx : x ∈ b.dom) :
    pd v f x = dirDerivWithin univ v f x := by
  exact congrArg (dirDerivWithin univ v f) (b.clip_eq hx)

theorem pd_bound {v : X} (hv : v ∈ b.cap) (f : TrigonometricField b) : ‖pd v f‖ ≤ ‖f‖ := by
  refine norm_le fun x hx => ?_
  rw [pd_apply _ _ hx]
  exact (f.jet hx).bound [v] (by simp [hv])

theorem pd_mul (v : X) (f g : TrigonometricField b) : pd v (f * g) = pd v f * g + f * pd v g := by
  ext x hx
  simp only [add_apply, mul_apply, pd_apply _ _ hx]
  exact (f.jet hx).reg.cdr.dirDerivWithin_mul (g.jet hx).reg.cdr v

theorem pd_star (v : X) (f : TrigonometricField b) : pd v (star f) = star (pd v f) := by
  ext x hx
  simp only [star_apply, pd_apply _ _ hx]
  exact (f.jet hx).reg.cdr.dirDerivWithin_star v

/-- Positive or zero order derivative operators; evaluate on the tile to get `cds`. -/
def pds : List X → TrigonometricField b →L[𝓒] TrigonometricField b
  | [] => ContinuousLinearMap.id _ _
  | v :: vs => (pd v).comp (pds vs)

theorem pds_apply (vs : List X) (f : TrigonometricField b) {x : X} (hx : x ∈ b.dom) :
    pds vs f x = cds univ vs f x := by
  induction vs generalizing x with
  | nil => rfl
  | cons v vs ih =>
    rw [pds, ContinuousLinearMap.comp_apply, pd_apply _ _ hx, cds]
    exact cds_congr_nhds (Eventually.mono (b.isOpen.mem_nhds hx) (fun _ => ih)) [v]

theorem hasSum_cds {ι : Type*} {f : ι → TrigonometricField b} {g} (h : HasSum f g)
    {x} (hx : x ∈ b.dom) (vs) :
    HasSum (fun i => cds univ vs (f i) x) (cds univ vs g x) := by
  rw [← pds_apply _ _ hx]
  exact ((evL x).hasSum ((pds vs).hasSum h)).congr_fun fun _ => (pds_apply _ _ hx).symm

theorem pds_perm {vs ws : List X} (f : TrigonometricField b) (h : vs.Perm ws) :
    pds vs f = pds ws f := by
  let := b.model
  ext x hx
  rw [pds_apply _ _ hx, pds_apply _ _ hx]
  exact (f.jet hx).reg.cds_perm h

theorem pd_comm (v w : X) (f : TrigonometricField b) : pd v (pd w f) = pd w (pd v f) :=
  pds_perm f (.swap w v [])

@[simp]
theorem pd_const (v : X) (z : 𝓒) : pd v (const z : TrigonometricField b) = 0 := by
  ext x hx
  rw [pd_apply _ _ hx, zero_apply]
  exact dirDerivWithin_const ..

theorem pd_add_dir (v w : X) (f : TrigonometricField b) : pd (v + w) f = pd v f + pd w f := by
  ext x hx
  simp only [add_apply, pd_apply _ _ hx, dirDerivWithin_add_dir]

theorem pd_smul_dir (t : 𝓡) (v : X) (f : TrigonometricField b) : pd (t • v) f = t • pd v f := by
  ext x hx
  simp only [smul_apply, pd_apply _ _ hx, dirDerivWithin_smul_dir]

theorem pd_zero_dir (f : TrigonometricField b) : pd 0 f = 0 := by
  simpa using pd_smul_dir 0 0 f

/-! ### Iterated derivatives and Taylor expansion -/

/-- Iterated directional derivative. -/
def pdn (v : X) (n : ℕ) : TrigonometricField b →L[𝓒] TrigonometricField b := pd v ^ n

@[simp]
theorem pdn_zero (v : X) (f : TrigonometricField b) : pdn v 0 f = f := rfl

@[simp]
theorem pdn_one (v : X) (f : TrigonometricField b) : pdn v 1 f = pd v f := by
  rw [pdn, pow_one]

theorem pdn_add (v : X) (n m : ℕ) (f : TrigonometricField b) :
    pdn v (n + m) f = pdn v n (pdn v m f) := by
  simp only [pdn, pow_add]
  rfl

theorem pdn_succ (v : X) (n : ℕ) (f : TrigonometricField b) :
    pdn v (n + 1) f = pdn v n (pd v f) := by
  rw [pdn_add, pdn_one]

theorem pdn_succ' (v : X) (n : ℕ) (f : TrigonometricField b) :
    pdn v (n + 1) f = pd v (pdn v n f) := by
  rw [Nat.add_comm, pdn_add, pdn_one]

theorem pdn_map {a : Tile X} {c : Tile Y}
    {L : TrigonometricField a → TrigonometricField c} {v : X} {w : Y}
    (h : ∀ g, pd w (L g) = L (pd v g)) (n : ℕ) (f) :
    pdn w n (L f) = L (pdn v n f) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pdn_succ', pdn_succ', ih, h]

theorem pdn_pd (v : X) (n : ℕ) (w : X) (f : TrigonometricField b) :
    pdn v n (pd w f) = pd w (pdn v n f) :=
  pdn_map (pd_comm v w) n f

theorem pdn_comm (v : X) (n : ℕ) (w : X) (m : ℕ) (f : TrigonometricField b) :
    pdn v n (pdn w m f) = pdn w m (pdn v n f) :=
  pdn_map (fun g => (pdn_pd w m v g).symm) n f

theorem pdn_star (v : X) (n : ℕ) (f : TrigonometricField b) :
    pdn v n (star f) = star (pdn v n f) :=
  pdn_map (pd_star v) n f

theorem pdn_smul_dir (a : 𝓡) (v : X) (n : ℕ) (f : TrigonometricField b) :
    pdn (a • v) n f = a ^ n • pdn v n f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pdn_succ', ih, pd_smul_dir, LinearMapClass.map_smul_of_tower, pow_succ', pdn_succ']
    exact smul_smul a (a ^ n) (pd v (pdn v n f))

theorem pdn_bound {v : X} (hv : v ∈ b.cap) (n : ℕ) (f : TrigonometricField b) :
    ‖pdn v n f‖ ≤ ‖f‖ := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [pdn_succ']
    exact (pd_bound hv _).trans ih

theorem pds_replicate (v : X) (n : ℕ) (f : TrigonometricField b) :
    pds (List.replicate n v) f = pdn v n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, pds, ContinuousLinearMap.comp_apply, ih, pdn_succ']

theorem pdn_apply (v : X) (n : ℕ) (f : TrigonometricField b) {x : X} (hx : x ∈ b.dom) :
    pdn v n f x = cds univ (List.replicate n v) f x := by
  rw [← pds_replicate, pds_apply _ _ hx]

theorem taylor_le (f : TrigonometricField b) {x v : X} {t : 𝓡}
    (hx : x ∈ b.dom) (hv : v ∈ b.cap) (ht : ‖t‖ ≤ 1) (n : ℕ) :
    ‖f (x + t • v) - ∑ k ∈ Finset.range n, (t ^ k / k.factorial) • pdn v k f x‖ ≤
      ‖t‖ ^ n * ‖f‖ := by
  let := b.model
  have hm : ∀ s ∈ uIcc 0 t, x + s • v ∈ b.dom := by
    intro s hs
    refine b.step hx hv (le_trans ?_ ht)
    simpa using col_step hs
  simp only [pdn_apply _ _ _ hx]
  exact f.reg.taylor_le_open b.isOpen n hm (fun s hs => (f.jet (hm s hs)).bound _
    (fun _ h => (List.mem_replicate.mp h).2.symm ▸ hv))

private theorem hasSum_of_limit {u : ℕ → 𝓒} {l : 𝓒}
    (h : Tendsto (fun n => ∑ k ∈ Finset.range n, u k) atTop (𝓝 l)) : HasSum u l := by
  have hs : Summable u := by
    rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop]
    simpa [Function.comp_def, Finset.sum_range_succ] using (h.comp (tendsto_add_atTop_nat 1)).sub h
  exact hs.hasSum_iff_tendsto_nat.mpr h

theorem hasSum_taylor (f : TrigonometricField b) {x v : X} {t : 𝓡}
    (hx : x ∈ b.dom) (hv : v ∈ b.cap) (ht : ‖t‖ < 1) :
    HasSum (fun k => (t ^ k / k.factorial) • pdn v k f x) (f (x + t • v)) := by
  refine hasSum_of_limit (tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _)
      (fun n => (norm_sub_rev ..).trans_le (f.taylor_le hx hv ht.le n)) ?_))
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) ht).mul_const ‖f‖

theorem hasSum_step (f : TrigonometricField b) {x v : X} {t : 𝓡} {R : ℝ} (hx : x ∈ b.dom)
    (hv : ∀ s : 𝓡, ‖s‖ < R → s • v ∈ b.cap) (ht : ‖t‖ < R) :
    HasSum (fun n => (algebraMap 𝓡 𝓒 t) ^ n * ((n.factorial : 𝓒)⁻¹ * pdn v n f x))
      (f (x + t • v)) := by
  obtain ⟨r, hr, hr'⟩ := exists_between ht
  obtain ⟨s, rfl⟩ := exists_norm_col_eq ((norm_nonneg _).trans_lt hr)
  have hs : 0 < ‖s‖ := (norm_nonneg _).trans_lt hr
  have small : ‖t / s‖ < 1 := by rwa [norm_div, div_lt_one hs]
  have h := f.hasSum_taylor hx (hv s hr') small
  have cancel := div_mul_cancel₀ t (norm_pos_iff.mp hs)
  rw [smul_smul, cancel] at h
  refine h.congr_fun fun n => ?_
  rw [pdn_smul_dir, smul_apply, smul_smul, div_mul_eq_mul_div, ← mul_pow, cancel,
    Algebra.smul_def, map_div₀, map_pow, map_natCast, div_eq_mul_inv, mul_assoc]

end TrigonometricField

/-! ### Tile constructors -/

namespace Tile

def prod (a : Tile X) (b : Tile Y) : Tile (X × Y) where
  dom := a.dom ×ˢ b.dom
  cap := a.cap ×ˢ b.cap
  cap_mem := prod_mem_nhds a.cap_mem b.cap_mem
  nonempty := a.nonempty.prod b.nonempty
  step _ _ hx hv _ ht := ⟨a.step hx.1 hv.1 ht, b.step hx.2 hv.2 ht⟩
  model := by let := a.model; let := b.model; infer_instance
  finite := by let := a.finite; let := b.finite; infer_instance

@[simp] theorem prod_dom (a : Tile X) (b : Tile Y) : (a.prod b).dom = a.dom ×ˢ b.dom := rfl
@[simp] theorem prod_cap (a : Tile X) (b : Tile Y) : (a.prod b).cap = a.cap ×ˢ b.cap := rfl

def full (r : ℝ) (hr : 0 < r) : Tile 𝓡 where
  dom := univ
  cap := {v | ‖v‖ ≤ r}
  cap_mem := um_box_mem_nhds hr
  nonempty := univ_nonempty
  step _ _ _ _ _ _ := trivial

def ball (R r : ℝ) (hr : 0 < r) (hR : r ≤ R) : Tile 𝓡 where
  dom := {x | ‖x‖ ≤ R}
  cap := {v | ‖v‖ ≤ r}
  cap_mem := um_box_mem_nhds hr
  nonempty := ⟨0, (norm_zero.trans_le (hr.le.trans hR))⟩
  step _ _ hx hv _ ht := step_box hx (le_trans hv hR) ht

/-- Margin around the interval of integration. -/
def loosened (a b : 𝓡) (r : ℝ) : Set 𝓡 := {x | ∃ y ∈ Icc a b, ‖x - y‖ ≤ r}

namespace loosened

variable {a b x y : 𝓡} {r : ℝ}

theorem sub (hr : 0 ≤ r) : Icc a b ⊆ loosened a b r :=
  fun x hx => ⟨x, hx, by simpa using hr⟩

theorem shift (hx : x ∈ loosened a b r) (h : ‖y - x‖ ≤ r) : y ∈ loosened a b r :=
  let ⟨z, hz, e⟩ := hx; ⟨z, hz, um_trans h e⟩

theorem norm_le {R : ℝ} (hx : x ∈ loosened a b r) (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R)
    (hr : r ≤ R) : ‖x‖ ≤ R := by
  obtain ⟨z, hz, e⟩ := hx
  exact um_transfer ((col_between_max (Icc_subset_uIcc hz)).trans (max_le ha hb)) e hr

theorem left (hx : x ∈ loosened a b r) (xy : x ≤ y) (h : y ≤ a) : ‖y - a‖ ≤ r := by
  obtain ⟨z, hz, e⟩ := hx
  exact um_symm ((norm_mono (sub_nonneg.mpr h) (sub_le_sub hz.1 xy)).trans (um_symm e))

theorem right (hy : y ∈ loosened a b r) (xy : x ≤ y) (h : b ≤ x) : ‖x - b‖ ≤ r := by
  obtain ⟨z, hz, e⟩ := hy
  exact (norm_mono (sub_nonneg.mpr h) (sub_le_sub xy hz.2)).trans e

theorem ordConnected : (loosened a b r).OrdConnected := by
  constructor
  rintro x hx y hy z ⟨xz, zy⟩
  obtain ⟨w, ⟨aw, wb⟩, e⟩ := id hx
  have h := aw.trans wb
  rcases le_total z a with l | l
  · exact ⟨a, ⟨le_rfl, h⟩, left hx xz l⟩
  rcases le_total b z with k | k
  · exact ⟨b, ⟨h, le_rfl⟩, right hy zy k⟩
  exact sub ((norm_nonneg _).trans e) ⟨l, k⟩

end loosened

/-- Extend the integration interval on both sides. -/
def onIcc (a b : 𝓡) (R r : ℝ) (ab : a ≤ b) (hr : 0 < r) (hR : r ≤ R) : Tile 𝓡 where
  dom := loosened a b R
  cap := {v | ‖v‖ ≤ r}
  cap_mem := um_box_mem_nhds hr
  nonempty := (nonempty_Icc.mpr ab).mono (loosened.sub (hr.le.trans hR))
  step x v hx hv t ht := by
    apply loosened.shift hx
    rw [add_sub_cancel_left]
    exact um_smul_left ht ((show ‖v‖ ≤ r from hv).trans hR)

end Tile

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
