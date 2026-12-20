module
public import OAI.NumberTheory.EllipticRank.Bisq.Dust
public import OAI.NumberTheory.EllipticRank.XTR.Stage

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally
set_option synthInstance.maxSize 4096

variable {z : Archive}

/-- A chopping radius index. -/
abbrev Tooth := {i : ℕ // i ≤ 1240000}

def fine : Tooth := ⟨980,by decide⟩
def big : Tooth := ⟨1240000,le_rfl⟩

namespace Tooth

variable (b : Tooth) (X Y : z.rawDeck.Flag)

def radius := Q b.val

theorem pos : 0 < b.radius := Q_pos _

theorem mod : topS.Mod b.radius := by
  unfold radius
  trop [Q_strictMono.monotone b.property]

theorem mod' (z : Archive) : z.main.G.Mod b.radius := by trop [b.mod]

def lower := ((X.clip b.radius (b.mod' z)).scale δ⁻¹).zfloor

theorem fits : (b.lower X).ZOn (-(steps b.val)) (steps b.val) := by
  apply Flag.zOn_zfloor
  rw [show ((-steps b.val : ℤˢ) : ℝˢ) = -(steps b.val : ℝˢ) by standardize; simp,
    steps_eq,mul_comm, ← show max δ⁻¹ 0 = Q 2000000 by rw [max_eq_left (by trop), δ, inv_inv]]
  exact Flag.box.scale (Flag.clip_box b.pos.le) _

def chop : Dust z :=
  let a : steps b.val ≤ jumbo := by
    exact_mod_cast show (steps b.val : ℝˢ) ≤ jumbo from by
      rw [steps_eq, jumbo,steps_eq]
      exact mul_le_mul_of_nonneg_right (Q_strictMono.monotone b.property) (Q_pos _).le
  ⟨_, (b.fits X).mono (neg_le_neg a) a⟩

@[legal] theorem legal_chop : Legal (@chop z b) := by unfold chop lower; legal

theorem pure [z.Ukulele] [z.Paver] [z.PaverOK]
    (h : ∀ t, z.PureCut (X.cut t)) (t) : z.PureCut ((b.chop X).val.cut t) := by
  simp only [chop,lower,Flag.cut_zfloor,Flag.cut_scale (by trop : 0 < δ⁻¹),Flag.cut_clip]
  split_ifs
  · exact PaverOK.pure_bot
  · exact PaverOK.pure_top
  · exact h _

@[simp] theorem chop_zero : b.chop (0 : z.rawDeck.Flag) = Dust.null z := by
  apply Subtype.ext
  simp only [chop,lower,Flag.zfloor,Dust.val_null]
  let X : z.rawDeck.Flag := 0
  stage (X + X) (X + X)
  intros
  simp [b.pos.le]; standardize; simp

private theorem dust (u : ℝˢ) :
    |δ * hfloor (δ⁻¹ * u) - u| ≤ δ := by
  have e (v : ℝˢ) : |(hfloor v : ℝˢ) - v| ≤ 1 := by
    standardize; rw [abs_le]
    constructor <;> linarith [Int.floor_le v,Int.lt_floor_add_one v]
  nth_rw 2 [← show δ * (δ⁻¹ * u) = u by rw [← mul_assoc,mul_inv_cancel₀ (by trop),one_mul]]
  rw [← mul_sub,abs_mul,abs_of_pos (by trop : 0 < δ)]
  exact mul_le_of_le_one_right (by trop) (e _)

private theorem thirds {w a c d : ℝˢ} (h : |w| ≤ |a| + |c| + |d|) :
    w^2 ≤ 3 * (a^2 + c^2 + d^2) := by
  rw [← sq_abs w, ← sq_abs a, ← sq_abs c, ← sq_abs d]
  apply le_trans (pow_le_pow_left₀ (abs_nonneg _) h 2)
  linarith only [sq_nonneg (|a|-|c|),sq_nonneg (|a|-|d|),sq_nonneg (|c|-|d|)]

theorem change : (b.chop X).toRaw.d (b.chop Y).toRaw ^ 2 ≤
    16 * (X.d Y ^ 2 + z.main.G.res' δ (by trop) ^ 2 * z.rawDeck.dim) := by
  simp only [Dust.toRaw,chop,lower,Flag.zfloor]
  stage X Y
  intro x y _ _

  simp only [max_eq_left (by trop : 0 ≤ δ),max_eq_left (by trop : 0 ≤ δ⁻¹)]
  refine le_trans (thirds (a := x-y) (c := δ) (d := δ) ?_) (by
    linarith only [sq_nonneg (x-y),sq_nonneg δ])
  trop only [dust (min (max x (-b.radius)) b.radius), dust (min (max y (-b.radius)) b.radius)]

theorem error :
    let u := z.main.G.res' (-b.radius) (b.mod' z).neg
    (b.chop X).toRaw.d X ^ 2 ≤ 3 * (X.tail 0 u ^ 2 + Flag.tail 0 X u ^ 2 +
      z.main.G.res' δ (by trop) ^ 2 * z.rawDeck.dim) := by
  simp only [Dust.toRaw,chop,lower,Flag.zfloor]
  stage X X
  intro x y _ _
  rw [max_eq_left (by trop : 0 ≤ δ),max_eq_left (by trop : 0 ≤ δ⁻¹), mul_one]
  apply thirds
  trop only [dust (min (max x (-b.radius)) b.radius)]
