module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ProfileDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.DecayBasic


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open scoped ContDiff

namespace Profile

/-- Curried balanced signal (absolute group). -/
def signal (p : Profile) (g : GQ) (t : ℝ) : ℝ := p.bal ⟨t, g⟩

/-- Smoothness and decay are measured in balanced units. -/
def HasDecay (p : Profile) (a : ℝ) : Prop := P1.HasDecay a p.signal

def decayNorm (p : Profile) (a : ℝ) (k : ℕ) : ℝ := P1.decayNorm a k p.signal

def Smooth (p : Profile) : Prop := ∃ a > 1 / 2, p.HasDecay a

lemma decayNorm_nonneg (p : Profile) (a : ℝ) (k : ℕ) : 0 ≤ p.decayNorm a k :=
  P1.decayNorm_nonneg ..

variable (p q : Profile)

def signalLinear : Profile →ₗ[ℝ] (GQ → ℝ → ℝ) where
  toFun := signal
  map_add' p q := by ext; exact mul_add ..
  map_smul' c p := by ext; exact mul_left_comm ..

@[simp] lemma signalLinear_apply : signalLinear p = p.signal := rfl

@[simp] lemma signal_zero : signal 0 = 0 := map_zero signalLinear
@[simp] lemma signal_add : (p + q).signal = p.signal + q.signal := map_add signalLinear p q
@[simp] lemma signal_sub : (p - q).signal = p.signal - q.signal := map_sub signalLinear p q
@[simp] lemma signal_neg : (-p).signal = -p.signal := map_neg signalLinear p
@[simp] lemma signal_smul (c : ℝ) : (c • p).signal = c • p.signal := map_smul signalLinear c p

@[simp] lemma signal_sum {ι : Type*} (s : Finset ι) (p : ι → Profile) :
    (∑ i ∈ s, p i).signal = ∑ i ∈ s, (p i).signal := map_sum signalLinear p s

lemma signal_transpose : p.transpose.signal = fun g t => p.signal g⁻¹ (-t) :=
  funext fun _ => funext fun _ => p.bal_transpose _

lemma signal_U (z : TimeAxis) :
    (p.U z).signal = fun g t => p.signal (g * z.g⁻¹) (t - z.t) :=
  funext fun _ => funext fun _ => p.bal_U ..

lemma signal_left (z : TimeAxis) :
    (p.left z).signal = Real.exp (z.t / 2) • (fun g t => p.signal (z.g⁻¹ * g) (t - z.t)) := by
  ext g t
  have e : z⁻¹ * (⟨t, g⟩ : TimeAxis) = ⟨t - z.t, z.g⁻¹ * g⟩ :=
    TimeType.ext (add_comm ..) rfl
  simp only [signal, bal, left_apply, e, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← Real.exp_add]
  rw [show z.t / 2 + (t - z.t) / 2 = t / 2 by ring]

lemma signal_right (z : TimeAxis) :
    (p.right z).signal = Real.exp (z.t / 2) • (fun g t => p.signal (g * z.g⁻¹) (t - z.t)) := by
  rw [← signal_U, U, signal_smul, smul_smul, neg_div, ← Real.exp_add, add_neg_cancel,
    Real.exp_zero, one_smul]

@[simp] lemma decayNorm_zero (a : ℝ) (k : ℕ) : decayNorm 0 a k = 0 := by simp [decayNorm]

variable {p q} {a b : ℝ}

namespace HasDecay

lemma decay (hp : p.HasDecay a) : P1.HasDecay a p.signal := hp

lemma mono (hp : p.HasDecay a) (h : b ≤ a) : p.HasDecay b := hp.decay.mono h

lemma norm_mono (hp : p.HasDecay a) (h : b ≤ a) (k : ℕ) :
    p.decayNorm b k ≤ p.decayNorm a k := hp.decay.norm_mono h k

@[simp] lemma zero : HasDecay 0 a := by rw [HasDecay, signal_zero]; exact .zero

lemma add (hp : p.HasDecay a) (hq : q.HasDecay a) : (p + q).HasDecay a := by
  rw [HasDecay, signal_add]
  exact hp.decay.add hq.decay

lemma norm_add (hp : p.HasDecay a) (hq : q.HasDecay a) (k : ℕ) :
    (p + q).decayNorm a k ≤ p.decayNorm a k + q.decayNorm a k := by
  rw [decayNorm, signal_add]
  exact hp.decay.norm_add hq.decay k

lemma sub (hp : p.HasDecay a) (hq : q.HasDecay a) : (p - q).HasDecay a := by
  rw [HasDecay, signal_sub]
  exact hp.decay.sub hq.decay

lemma norm_sub (hp : p.HasDecay a) (hq : q.HasDecay a) (k : ℕ) :
    (p - q).decayNorm a k ≤ p.decayNorm a k + q.decayNorm a k := by
  rw [decayNorm, signal_sub]
  exact hp.decay.norm_sub hq.decay k

lemma neg (hp : p.HasDecay a) : (-p).HasDecay a := by
  rw [HasDecay, signal_neg]
  exact hp.decay.neg

lemma norm_neg (hp : p.HasDecay a) (k : ℕ) :
    (-p).decayNorm a k ≤ p.decayNorm a k := by
  rw [decayNorm, signal_neg]
  exact hp.decay.norm_neg k

lemma smul (hp : p.HasDecay a) (c : ℝ) : (c • p).HasDecay a := by
  rw [HasDecay, signal_smul]
  exact hp.decay.const_smul _

lemma norm_smul (hp : p.HasDecay a) (c : ℝ) (k : ℕ) :
    (c • p).decayNorm a k ≤ |c| * p.decayNorm a k := by
  rw [decayNorm, signal_smul]
  exact hp.decay.norm_const_smul c k

lemma transpose (hp : p.HasDecay a) : p.transpose.HasDecay a := by
  rw [HasDecay, signal_transpose]
  exact (hp.decay.reflect.reindex fun g => g⁻¹)

lemma norm_transpose (hp : p.HasDecay a) (k : ℕ) :
    p.transpose.decayNorm a k ≤ p.decayNorm a k := by
  rw [decayNorm, signal_transpose]
  exact (hp.decay.reflect.norm_reindex (fun g => g⁻¹) k).trans (hp.decay.norm_reflect k)

lemma U (hp : p.HasDecay a) (z : TimeAxis) : (p.U z).HasDecay a := by
  rw [HasDecay, signal_U]
  exact (hp.decay.shift _).reindex (fun g => g * z.g⁻¹)

lemma norm_U (hp : p.HasDecay a) (z : TimeAxis) (k : ℕ) :
    (p.U z).decayNorm a k ≤ Real.exp (|a| * |z.t|) * p.decayNorm a k := by
  rw [decayNorm, signal_U]
  exact ((hp.decay.shift z.t).norm_reindex (fun g => g * z.g⁻¹) k).trans
    (hp.decay.norm_shift z.t k)

lemma left (hp : p.HasDecay a) (z : TimeAxis) : (p.left z).HasDecay a := by
  rw [HasDecay, signal_left]
  exact ((hp.decay.shift _).reindex (fun g => z.g⁻¹ * g)).const_smul _

lemma norm_left (hp : p.HasDecay a) (z : TimeAxis) (k : ℕ) :
    (p.left z).decayNorm a k ≤ Real.exp (z.t / 2) * (Real.exp (|a| * |z.t|) * p.decayNorm a k) := by
  rw [decayNorm, signal_left]
  let φ (g : GQ) := z.g⁻¹ * g
  refine (((hp.decay.shift z.t).reindex φ).norm_const_smul (Real.exp (z.t / 2)) k).trans ?_
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact mul_le_mul_of_nonneg_left
    (((hp.decay.shift z.t).norm_reindex φ k).trans (hp.decay.norm_shift z.t k))
    (Real.exp_nonneg _)

lemma right (hp : p.HasDecay a) (z : TimeAxis) : (p.right z).HasDecay a := by
  rw [HasDecay, signal_right]
  exact ((hp.decay.shift _).reindex (fun g => g * z.g⁻¹)).const_smul _

lemma norm_right (hp : p.HasDecay a) (z : TimeAxis) (k : ℕ) :
    (p.right z).decayNorm a k ≤ Real.exp (z.t / 2) * (Real.exp (|a| * |z.t|) * p.decayNorm a k) := by
  rw [decayNorm, signal_right]
  let φ (g : GQ) := g * z.g⁻¹
  refine (((hp.decay.shift z.t).reindex φ).norm_const_smul (Real.exp (z.t / 2)) k).trans ?_
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact mul_le_mul_of_nonneg_left
    (((hp.decay.shift z.t).norm_reindex φ k).trans (hp.decay.norm_shift z.t k))
    (Real.exp_nonneg _)

variable {ι : Type*} {s : Finset ι} {f : ι → Profile}

lemma sum (hf : ∀ i ∈ s, (f i).HasDecay a) : (∑ i ∈ s, f i).HasDecay a := by
  rw [HasDecay, signal_sum]
  exact P1.HasDecay.sum (fun i hi => (hf i hi).decay)

lemma norm_sum (hf : ∀ i ∈ s, (f i).HasDecay a) (k : ℕ) :
    (∑ i ∈ s, f i).decayNorm a k ≤ ∑ i ∈ s, (f i).decayNorm a k := by
  rw [decayNorm, signal_sum]
  exact P1.HasDecay.norm_sum (fun i hi => (hf i hi).decay) k

lemma bound (hp : p.HasDecay a) : Bound a (p.decayNorm a 0) p :=
  fun z => hp.decay.le_norm_zero z.g z.t

end HasDecay

namespace Smooth

@[simp] lemma zero : Smooth 0 := ⟨1, by norm_num, .zero⟩

lemma add (hp : p.Smooth) (hq : q.Smooth) : (p + q).Smooth := by
  obtain ⟨a, ha, hp⟩ := hp
  obtain ⟨b, hb, hq⟩ := hq
  exact ⟨_, lt_min ha hb, (hp.mono (min_le_left ..)).add (hq.mono (min_le_right ..))⟩

lemma sub (hp : p.Smooth) (hq : q.Smooth) : (p - q).Smooth := by
  obtain ⟨a, ha, hp⟩ := hp
  obtain ⟨b, hb, hq⟩ := hq
  exact ⟨_, lt_min ha hb, (hp.mono (min_le_left ..)).sub (hq.mono (min_le_right ..))⟩

lemma neg (hp : p.Smooth) : (-p).Smooth := by
  obtain ⟨a, ha, hp⟩ := hp
  exact ⟨_, ha, hp.neg⟩

lemma smul (hp : p.Smooth) (c : ℝ) : (c • p).Smooth := by
  obtain ⟨a, ha, hp⟩ := hp
  exact ⟨_, ha, hp.smul c⟩

lemma transpose (hp : p.Smooth) : p.transpose.Smooth := by
  obtain ⟨a, ha, hp⟩ := hp
  exact ⟨_, ha, hp.transpose⟩

lemma U (hp : p.Smooth) (z : TimeAxis) : (p.U z).Smooth := by
  obtain ⟨a, ha, hp⟩ := hp
  exact ⟨_, ha, hp.U z⟩

lemma left (hp : p.Smooth) (z : TimeAxis) : (p.left z).Smooth := by
  obtain ⟨a, ha, hp⟩ := hp
  exact ⟨_, ha, hp.left z⟩

lemma right (hp : p.Smooth) (z : TimeAxis) : (p.right z).Smooth := by
  obtain ⟨a, ha, hp⟩ := hp
  exact ⟨_, ha, hp.right z⟩

lemma hasDecay (hp : p.Smooth) (ha : a ≤ 1 / 2) : p.HasDecay a := by
  obtain ⟨_, hb, hp⟩ := hp
  exact hp.mono (ha.trans hb.le)

end Smooth

def smoothModule : Submodule ℝ Profile where
  carrier := {p | p.Smooth}
  zero_mem' := Smooth.zero
  add_mem' := Smooth.add
  smul_mem' := fun c _ hp => Smooth.smul hp c

@[simp] lemma mem_smoothModule : p ∈ smoothModule ↔ p.Smooth := .rfl

end Profile

/-- A smooth seam (finite level, allowed to vary with the seam). -/
structure Seam extends Profile where
  smooth : toProfile.Smooth

namespace Seam

instance : Coe Seam Profile := ⟨toProfile⟩
instance : CoeFun Seam (fun _ => TimeAxis → ℝ) := ⟨fun p => p.toProfile⟩

lemma toProfile_injective : Function.Injective toProfile := by
  rintro ⟨⟩ ⟨⟩ rfl
  rfl

@[ext] lemma ext {p q : Seam} (h : ∀ z, p z = q z) : p = q :=
  toProfile_injective (Profile.ext h)

instance : Zero Seam := ⟨⟨_, .zero⟩⟩
instance : Add Seam := ⟨fun p q => ⟨_, p.smooth.add q.smooth⟩⟩
instance : Neg Seam := ⟨fun p => ⟨_, p.smooth.neg⟩⟩
instance : Sub Seam := ⟨fun p q => ⟨_, p.smooth.sub q.smooth⟩⟩
instance : SMul ℝ Seam := ⟨fun c p => ⟨_, p.smooth.smul c⟩⟩
instance : SMul ℕ Seam :=
  ⟨fun n p => ⟨_, Profile.smoothModule.nsmul_mem p.smooth n⟩⟩
instance : SMul ℤ Seam :=
  ⟨fun n p => ⟨n • p.toProfile, by rw [← Int.cast_smul_eq_zsmul ℝ]; exact p.smooth.smul _⟩⟩

instance : AddCommGroup Seam :=
  toProfile_injective.addCommGroup toProfile rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance : Module ℝ Seam :=
  Function.Injective.module ℝ ⟨⟨toProfile, rfl⟩, fun _ _ => rfl⟩ toProfile_injective
    (fun _ _ => rfl)

instance : PartialOrder Seam := PartialOrder.lift toProfile toProfile_injective

instance : IsOrderedAddMonoid Seam where
  add_le_add_left _ _ h _ z := add_le_add_left (h z) _

instance : PosSMulMono ℝ Seam where
  smul_le_smul_of_nonneg_left _ hr _ _ h z := mul_le_mul_of_nonneg_left (h z) hr

instance : IsOrderedModule ℝ Seam := ⟨⟩

instance : Inhabited Seam := ⟨0⟩

def inclusion : Seam →ₗ[ℝ] Profile where
  toFun := toProfile
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (p q : Seam)

lemma le_def : p ≤ q ↔ ∀ z, p z ≤ q z := .rfl
lemma nonneg_def : 0 ≤ p ↔ ∀ z, 0 ≤ p z := .rfl
lemma toProfile_le : p.toProfile ≤ q.toProfile ↔ p ≤ q := .rfl
lemma toProfile_nonneg : 0 ≤ p.toProfile ↔ 0 ≤ p := .rfl

@[simp] lemma inclusion_apply : inclusion p = p.toProfile := rfl

@[simp] lemma toProfile_zero : toProfile 0 = 0 := rfl
@[simp] lemma toProfile_add : (p + q).toProfile = p.toProfile + q.toProfile := rfl
@[simp] lemma toProfile_sub : (p - q).toProfile = p.toProfile - q.toProfile := rfl
@[simp] lemma toProfile_neg : (-p).toProfile = -p.toProfile := rfl
@[simp] lemma toProfile_smul (c : ℝ) : (c • p).toProfile = c • p.toProfile := rfl
@[simp] lemma toProfile_nsmul (c : ℕ) : (c • p).toProfile = c • p.toProfile := rfl
@[simp] lemma toProfile_zsmul (c : ℤ) : (c • p).toProfile = c • p.toProfile := rfl
@[simp] lemma toProfile_sum {ι : Type*} (s : Finset ι) (p : ι → Seam) :
    (∑ i ∈ s, p i).toProfile = ∑ i ∈ s, (p i).toProfile := map_sum inclusion p s

def atLevelModule (F : Level) : Submodule ℝ Seam :=
  (Profile.atLevelModule F).comap inclusion

@[simp] lemma mem_atLevelModule {F : Level} : p ∈ atLevelModule F ↔ p.AtLevel F := .rfl

def transpose : Seam := ⟨_, p.smooth.transpose⟩

@[simp] lemma toProfile_transpose : p.transpose.toProfile = p.toProfile.transpose := rfl

@[simp] lemma transpose_transpose : p.transpose.transpose = p :=
  toProfile_injective p.toProfile.transpose_transpose

variable (z : TimeAxis)

def left : Seam := ⟨_, p.smooth.left z⟩
def right : Seam := ⟨_, p.smooth.right z⟩
def U : Seam := ⟨_, p.smooth.U z⟩

@[simp] lemma toProfile_left : (p.left z).toProfile = p.toProfile.left z := rfl
@[simp] lemma toProfile_right : (p.right z).toProfile = p.toProfile.right z := rfl
@[simp] lemma toProfile_U : (p.U z).toProfile = p.toProfile.U z := rfl

end Seam
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
