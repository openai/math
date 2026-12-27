module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.PinPlace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.StageBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pulse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Face
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Cut
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Saturation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull

/-!
# A short master-slot box for a tape

A cubby is a slot choice at a stage and a field pair `K₀ ≤ K`.
Its only parameter is a positive real thermal scale `t`.

The cubby prescribes a frequency box (at one color on `K₀`);
take the corresponding face of the tape at width `w`.
Also take its restrictions to individual branch colors on `K`,
and partial heights along these branches.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
open P2 P2.H _root_.CategoryTheory CategoryTheory Limits
open Classical

structure Cubby {k : Knob} (s : Stage k) {K₀ K : Level} (h : K₀ ≤ K) where
  t : ℝ
  pos : 0 < t

namespace Stage

variable {k : Knob} (s : Stage k)

def β : ℝ := s.P ^ (-1.5 : ℝ)

lemma β_pos : 0 < s.β := by unfold β; positivity

lemma β_le_half : s.β ≤ 1/2 := by
  have hh : 2 ≤ s.P := by
    rw [← s.cast_base]
    exact_mod_cast (show 2 ≤ s.base from s.one_lt_base)
  calc
    s.β ≤ s.P ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le s.one_lt_P.le (by norm_num)
    _ ≤ 1 / 2 := by rw [Real.rpow_neg_one, ← one_div]; gcongr

end Stage

namespace Cubby

variable {k : Knob} {s : Stage k} {K₀ K : Level} {h : K₀ ≤ K} (c : Cubby s h)

def w : ℝ := 10 * c.t * s.P ^ (1.5 : ℝ)

lemma w_pos : 0 < c.w := by
  have := c.pos
  unfold w
  positivity

def box : FreqBox where
  x := -Real.log c.t
  y := -Real.log c.t + s.β
  h := c.t / s.P
  xy := by linarith only [s.β_pos]
  len_le := by linarith only [s.β_le_half]
  pos := div_pos c.pos s.P_pos

variable (i : Set.Ioc (0:ℝ) 1)

def trim : FreqBox :=
  { c.box with
    h := i.val * c.box.h
    pos := mul_pos i.property.1 c.box.pos }

def μ : ℝ := c.box.μ / K₀.degree

def m : ℝ := c.box.μ / K.degree

lemma μ_pos : 0 < c.μ := div_pos c.box.μ_pos (Nat.cast_pos.mpr K₀.degree_pos)
lemma m_pos : 0 < c.m := div_pos c.box.μ_pos (Nat.cast_pos.mpr K.degree_pos)

lemma box_x : c.box.x = -Real.log c.t := rfl
lemma box_y : c.box.y = -Real.log c.t + s.β := rfl
lemma box_h : c.box.h = c.t / s.P := rfl
lemma box_len : c.box.len = s.β := by simp [FreqBox.len, box_x, box_y]

lemma exp_x : Real.exp c.box.x = c.t⁻¹ := by
  rw [box_x,Real.exp_neg,Real.exp_log c.pos]

lemma exp_y : Real.exp c.box.y = Real.exp s.β / c.t := by
  rw [box_y,Real.exp_add,← box_x c,exp_x]
  ring

lemma contact : 2*c.box.h * Real.exp c.box.y ≤ 4 / s.P := by
  rw [box_h]
  apply (mul_le_mul_of_nonneg_left c.box.exp_lt.le
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (div_nonneg c.pos.le s.P_pos.le))).trans
  rw [exp_x]
  apply le_of_eq
  have := c.pos
  field_simp
  ring

lemma box_μ : c.box.μ = c.t / s.P * s.β := by rw [FreqBox.μ, box_h, box_len]

lemma μ_le : c.μ ≤ c.box.μ :=
  div_le_self c.box.μ_pos.le (by exact_mod_cast K₀.degree_pos)

lemma box_μ_lt : c.box.μ < c.w := by
  rw [box_μ,w]
  calc
    _ ≤ c.t * 1 := by
      gcongr
      · exact s.β_pos.le
      · exact c.pos.le
      · exact div_le_self c.pos.le s.one_lt_P.le
      · linarith only [s.β_le_half]
    _ < _ := mul_lt_mul (by linarith only [c.pos])
      (Real.one_le_rpow s.one_lt_P.le (by norm_num)) zero_lt_one
      (by linarith only [c.pos])

lemma trim_h : (c.trim i).h = i.val * c.box.h := rfl
lemma trim_x : (c.trim i).x = c.box.x := rfl
lemma trim_y : (c.trim i).y = c.box.y := rfl

lemma trim_μ : (c.trim i).μ = i.val * c.box.μ := mul_assoc ..
lemma trim_μ_le : (c.trim i).μ ≤ c.box.μ := by
  rw [trim_μ]
  exact mul_le_of_le_one_left c.box.μ_pos.le i.property.2

lemma m_mul_card : c.m * Nat.card (Branch h) = c.μ := by
  rw [m, μ, ← Branch.card_mul_degree h, Nat.cast_mul]
  have : 0 < (Nat.card (Branch h) : ℝ) := by exact_mod_cast Nat.card_pos
  field_simp

variable (F : Level) (g : F.G)

lemma trim_pulse :
    (c.trim i).pulse F g = i.val • c.box.pulse F g := by
  ext z
  simp [FreqBox.pulse_apply, trim_x, trim_y, trim_h, Profile.smul_apply, mul_ite]

lemma μ_pulse_le :
    (c.box.pulse F g).mu ≤ c.box.μ := by
  rw [FreqBox.mu_pulse]
  exact div_le_self c.box.μ_pos.le (by exact_mod_cast F.degree_pos)

lemma branch_le (σ : Branch h) : c.box.pulse K σ.color ≤ c.box.pulse K₀ 1 := by
  intro z
  simp only [FreqBox.pulse_apply]
  split_ifs with hs ht ht
  · exact le_rfl
  · exact False.elim (ht ⟨hs.1, by rw [← Level.restr_res h, hs.2, σ.restr_color]⟩)
  · exact c.box.pos.le
  · exact le_rfl

variable {F} {A : Arith} (T : Tape A)

def S : A.C := face (T.kernel c.w (c.box.pulse K₀ 1))
def branch (σ : Branch h) : A.C := face (T.kernel c.w (c.box.pulse K σ.color))

def π : T.obj c.w ⟶ c.S T := faceπ _
def fork (σ : Branch h) : T.obj c.w ⟶ c.branch T σ := faceπ _
def proj (σ : Branch h) : c.S T ⟶ c.branch T σ := faceMap (𝟙 _) _ _

instance : Epi (c.π T) := by unfold π S; infer_instance
instance (σ : Branch h) : Epi (c.fork T σ) := by unfold fork branch; infer_instance

variable [T.Base] (σ : Branch h)

instance : Bundle (c.S T) := (T.rational_kernel_pulse ..).bundle_face
instance : Bundle (c.branch T σ) := (T.rational_kernel_pulse ..).bundle_face

@[reassoc]
lemma π_proj : c.π T ≫ c.proj T σ = c.fork T σ := by
  unfold π proj fork S branch
  rw [faceπ_faceMap (T.rational_kernel_pulse ..), Category.id_comp]
  simpa [pushCut] using T.kernel_antitone c.w (c.box.pulse_nonneg _ _) (c.branch_le σ)

instance : Epi (c.proj T σ) := by
  have : Epi (c.π T ≫ c.proj T σ) := by rw [π_proj]; infer_instance
  exact epi_of_epi (c.π T) _

lemma pull_π_bot :
    pullCut (c.π T) ⊥ = T.kernel c.w (c.box.pulse K₀ 1) :=
  (T.rational_kernel_pulse ..).pull_faceπ_bot

lemma pull_fork_bot :
    pullCut (c.fork T σ) ⊥ = T.kernel c.w (c.box.pulse K σ.color) :=
  (T.rational_kernel_pulse ..).pull_faceπ_bot

private lemma mass_face (g : F.G) :
    mass (face (T.kernel c.w (c.box.pulse F g))) = c.box.μ / F.degree := by
  rw [(T.rational_kernel_pulse ..).mass_face, T.mass_obj, T.size_kernel _ (c.box.pulse_nonneg _ _)]
  have le := (c.μ_pulse_le F g).trans c.box_μ_lt.le
  rw [posPart_of_nonneg c.w_pos.le, posPart_of_nonneg (sub_nonneg.mpr le),
    FreqBox.mu_pulse, sub_sub_cancel]

lemma mass_S : mass (c.S T) = c.μ := c.mass_face T _
lemma mass_branch : mass (c.branch T σ) = c.m := c.mass_face T _

omit [T.Base] in
def age (i : unitInterval) : Cut (c.S T) :=
  pushCut (c.π T) (T.kernel c.w (i.val • c.box.pulse K₀ 1))

omit [T.Base] in
def ageB (i : unitInterval) : Cut (c.branch T σ) :=
  pushCut (c.fork T σ) (T.kernel c.w (i.val • c.box.pulse K σ.color))

lemma kernel_ratio (i : unitInterval) (g : F.G) :
    Rational (T.kernel c.w (i.val • c.box.pulse F g)) := by
  rcases i.property.1.eq_or_lt with he | hi
  · rw [← he, zero_smul, T.kernel_zero]
    exact rational_top _
  · let j : Set.Ioc (0:ℝ) 1 := ⟨_,hi,i.property.2⟩
    simpa only [trim_pulse] using T.rational_kernel_pulse c.w (c.trim j) F g

lemma rational_age (i : unitInterval) : Rational (c.age T i) :=
  (c.kernel_ratio T i _).push _

lemma rational_ageB (i : unitInterval) : Rational (c.ageB T σ i) :=
  (c.kernel_ratio T i _).push _

lemma anti_ratio (g : F.G) :
    Antitone fun i : unitInterval => T.kernel c.w (i.val • c.box.pulse F g) := by
  intro i j he
  exact T.kernel_antitone _ (smul_nonneg i.property.1 (c.box.pulse_nonneg _ _))
    (smul_le_smul_of_nonneg_right (show i.val ≤ j.val from he) (c.box.pulse_nonneg _ _))

lemma le_ratio (i : unitInterval) (g : F.G) :
    T.kernel c.w (c.box.pulse F g) ≤ T.kernel c.w (i.val • c.box.pulse F g) := by
  simpa using c.anti_ratio T g (show i ≤ 1 from i.property.2)

lemma anti_age : Antitone (c.age T) :=
  fun _ _ he => pushCut_mono _ (c.anti_ratio T _ he)

lemma anti_ageB : Antitone (c.ageB T σ) :=
  fun _ _ he => pushCut_mono _ (c.anti_ratio T _ he)

lemma pull_age (i : unitInterval) :
    pullCut (c.π T) (c.age T i) = T.kernel c.w (i.val • c.box.pulse K₀ 1) := by
  apply Subobject.pull_push_of_le
  rw [← Subobject.pull_bot, ← pullCut, pull_π_bot]
  exact c.le_ratio T i _

lemma pull_ageB (i : unitInterval) :
    pullCut (c.fork T σ) (c.ageB T σ i) = T.kernel c.w (i.val • c.box.pulse K σ.color) := by
  apply Subobject.pull_push_of_le
  rw [← Subobject.pull_bot, ← pullCut, pull_fork_bot]
  exact c.le_ratio T i _

open SharedCat

lemma size_kernel_ratio (i : unitInterval) (g : F.G) :
    size (T.kernel c.w (i.val • c.box.pulse F g)) =
      c.w - i.val * (c.box.μ / F.degree) := by
  rw [T.size_kernel _ (smul_nonneg i.property.1 (c.box.pulse_nonneg _ _)),
    Profile.mu_smul, ← FreqBox.mu_pulse _ _ g]
  have hpos : 0 ≤ (c.box.pulse F g).mu := by
    rw [FreqBox.mu_pulse]
    exact div_nonneg c.box.μ_pos.le (Nat.cast_nonneg _)
  exact posPart_of_nonneg <| sub_nonneg.mpr <| (mul_le_of_le_one_left hpos i.property.2).trans
    ((c.μ_pulse_le F g).trans c.box_μ_lt.le)

lemma size_kernel (g : F.G) :
    size (T.kernel c.w (c.box.pulse F g)) = c.w - c.box.μ / F.degree := by
  simpa using c.size_kernel_ratio T 1 g

lemma size_age (i : unitInterval) : size (c.age T i) = (1 - i.val) * c.μ := by
  rw [age,size_pushCut,pull_π_bot,inf_eq_right.mpr (c.le_ratio T i _),
    size_kernel_ratio,size_kernel,μ]
  ring

lemma size_ageB (i : unitInterval) : size (c.ageB T σ i) = (1 - i.val) * c.m := by
  rw [ageB,size_pushCut,pull_fork_bot,inf_eq_right.mpr (c.le_ratio T i _),
    size_kernel_ratio,size_kernel,m]
  ring

lemma age_zero : c.age T 0 = ⊤ := by
  simp [age,pushCut_top_of_epi]

lemma ageB_zero : c.ageB T σ 0 = ⊤ := by
  simp [ageB,pushCut_top_of_epi]

lemma age_one : c.age T 1 = ⊥ := by rw [← size_eq_zero,size_age]; simp
lemma ageB_one : c.ageB T σ 1 = ⊥ := by rw [← size_eq_zero,size_ageB]; simp

lemma proj_age_le (i : unitInterval) :
    pushCut (c.proj T σ) (c.age T i) ≤ c.ageB T σ i := by
  rw [age,ageB,← pushCut_comp,π_proj]
  exact pushCut_mono _ (T.kernel_antitone _
    (smul_nonneg i.property.1 (c.box.pulse_nonneg _ _))
    (smul_le_smul_of_nonneg_left (c.branch_le σ) i.property.1))

end Cubby
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
