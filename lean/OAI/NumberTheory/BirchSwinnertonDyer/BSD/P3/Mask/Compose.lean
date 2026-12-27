module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask.Test
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesBasic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-!
# Composing bands

For the new center we don't take the exact hull, using a simple
outer estimate instead. Thus thickness can grow by a constant-factor
loss at each composition, as for the hull; still allows arbitrary refinements.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Mask.Band
open BSD.P2

/-! Center estimate -/

structure Weights where
  x : ℝ
  y : ℝ
  d : ℝ
  x_nonneg : 0 ≤ x
  y_nonneg : 0 ≤ y
  sum_le : x + y ≤ d

namespace Weights

variable (w : Weights) (I K : Arc)

theorem nonneg : 0 ≤ w.d := (add_nonneg w.x_nonneg w.y_nonneg).trans w.sum_le

def corner : ℝ := (w.x * I.l + w.y * K.l) / w.d

theorem corner_nonneg : 0 ≤ w.corner I K :=
  div_nonneg (add_nonneg (mul_nonneg w.x_nonneg I.nonneg)
    (mul_nonneg w.y_nonneg K.nonneg)) w.nonneg

theorem zeros (h : w.d = 0) : w.x = 0 ∧ w.y = 0 := by
  constructor <;> linarith only [h, w.sum_le, w.x_nonneg, w.y_nonneg]

theorem corner_eq :
    w.d * w.corner I K = w.x * I.l + w.y * K.l := by
  rcases w.nonneg.eq_or_lt with h | h
  · obtain ⟨a,b⟩ := w.zeros h.symm
    simp [← h, a, b]
  · exact mul_div_cancel₀ _ h.ne'

theorem corners_lt :
    w.corner I K + w.corner I.rev K.rev < 1 := by
  rcases w.nonneg.eq_or_lt with h | h
  · simp [corner, ← h]
  · rw [← mul_lt_mul_iff_right₀ h, mul_add, corner_eq, corner_eq, mul_one]
    simp only [Arc.rev_l]
    have a := mul_le_mul_of_nonneg_left I.lt.le w.x_nonneg
    have b := mul_le_mul_of_nonneg_left K.lt.le w.y_nonneg
    rcases w.x_nonneg.eq_or_lt with e | p
    · rcases w.y_nonneg.eq_or_lt with g | p
      · simpa [← e, ← g] using h
      · linarith only [a, mul_lt_mul_of_pos_left K.lt p, w.sum_le]
    · linarith only [b, mul_lt_mul_of_pos_left I.lt p, w.sum_le]

def blend : Arc where
  l := w.corner I K
  r := 1 - w.corner I.rev K.rev
  nonneg := w.corner_nonneg _ _
  lt := lt_sub_iff_add_lt.mpr (w.corners_lt I K)
  le_one := sub_le_self _ (w.corner_nonneg _ _)

@[simp] theorem blend_rev : w.blend I.rev K.rev = (w.blend I K).rev := by
  ext <;> simp [blend]

theorem length :
    w.d * (w.blend I K).length =
      w.d - w.x - w.y + w.x * I.length + w.y * K.length := by
  simp only [Arc.length, blend]
  rw [mul_sub, mul_sub, mul_one, corner_eq, corner_eq]
  simp only [Arc.rev_l]
  ring

theorem mono {w w' : Weights} (x : w.x ≤ w'.x) (y : w.y ≤ w'.y) (d : w'.d ≤ w.d)
    {I K I' K' : Arc} (h : I' ≤ I) (k : K' ≤ K) : w'.blend I' K' ≤ w.blend I K := by
  have key {I K I' K' : Arc} (h : I' ≤ I) (k : K' ≤ K) : w.corner I K ≤ w'.corner I' K' := by
    rcases w.nonneg.eq_or_lt with e | g
    · rw [corner, ← e, div_zero]; exact w'.corner_nonneg ..
    rw [← mul_le_mul_iff_right₀ g]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right d (w'.corner_nonneg ..))
    rw [corner_eq,corner_eq]
    exact add_le_add (mul_le_mul x h.1 I.nonneg w'.x_nonneg)
      (mul_le_mul y k.1 K.nonneg w'.y_nonneg)
  exact ⟨key h k, sub_le_sub_left (key ((I'.rev_le_rev I).mpr h)
    ((K'.rev_le_rev K).mpr k)) _⟩

end Weights

variable (A B : Band)

def weights : Weights where
  x := B.slope.lo * (1 - A.slope.hi)
  y := 1 - B.slope.hi
  d := 1 - A.slope.lo * B.slope.lo
  x_nonneg := mul_nonneg B.slope.pos.le (sub_nonneg.mpr A.hi_le)
  y_nonneg := sub_nonneg.mpr B.hi_le
  sum_le := by
    linarith only [mul_le_mul_of_nonneg_left A.slope.le B.slope.pos.le, B.slope.le]

def mix (I K : Arc) : Arc := (A.weights B).blend I K

@[simp] theorem mix_rev (I K : Arc) : A.mix B I.rev K.rev = (A.mix B I K).rev :=
  Weights.blend_rev ..

variable {a b : ℝ}

theorem mix_left (I K : Arc) (ha : a ∈ A.slope) (hb : b ∈ B.slope) :
    (1 - a*b) * (A.mix B I K).l ≤ b * (1 - a) * I.l + (1 - b) * K.l := by
  let w := A.weights B
  have h : 1 - a*b ≤ w.d :=
    sub_le_sub_left (A.slope.mul_mem ha hb).1 _
  refine (mul_le_mul_of_nonneg_right h (A.mix B I K).nonneg).trans ?_
  refine (w.corner_eq I K).le.trans ?_
  have hx : w.x ≤ b * (1 - a) :=
    mul_le_mul hb.1 (sub_le_sub_left ha.2 _) (sub_nonneg.mpr A.hi_le)
      (B.slope.pos_of_mem hb).le
  have hy : w.y ≤ 1 - b := sub_le_sub_left hb.2 _
  exact add_le_add (mul_le_mul_of_nonneg_right hx I.nonneg)
    (mul_le_mul_of_nonneg_right hy K.nonneg)

theorem mix_right (I K : Arc) (ha : a ∈ A.slope) (hb : b ∈ B.slope) :
    b * (1 - a) * I.r + (1 - b) * K.r ≤ (1 - a*b) * (A.mix B I K).r := by
  have h := A.mix_left B I.rev K.rev ha hb
  simp only [mix_rev, Arc.rev_l] at h
  linarith only [h]

theorem mix_pole (I K : Arc) {m : ℝ} (hm : 0 ≤ m)
    (ha : a ∈ A.slope) (hb : b ∈ B.slope) :
    (b * (1 - a)) • I.pole m + (1 - b) • K.pole m ≤
      (1 - a*b) • (A.mix B I K).pole m := by
  let f (r l : ℝ) : Pole := (m*r) • Pole.H - (m*l) • dy
  have mono {r l r' l'} (hr : r ≤ r') (hl : l' ≤ l) : f r l ≤ f r' l' :=
    sub_le_sub (smul_le_smul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hm) Pole.H_nonneg)
      (smul_le_smul_of_nonneg_right (mul_le_mul_of_nonneg_left hl hm) dy_nonneg)
  refine le_trans ?_ (le_trans (mono (A.mix_right B I K ha hb)
    (A.mix_left B I K ha hb)) ?_) <;>
    exact le_of_eq (by unfold Arc.pole f; module)

theorem mul_length :
    (A.slope * B.slope).length ≤ A.slope.length + B.slope.length := by
  have ha := mul_le_of_le_one_left B.slope.length_nonneg A.lo_le
  have hb := mul_le_of_le_one_left A.slope.length_nonneg B.hi_le
  simp only [Slope.length, Slope.mul_hi, Slope.mul_lo] at ha hb ⊢
  linarith only [ha,hb]

theorem mix_length (I K : Arc) :
    (1 - (A.slope * B.slope).lo) * (A.mix B I K).length ≤
    A.slope.length + B.slope.length +
      (1 - A.slope.lo) * I.length + (1 - B.slope.lo) * K.length := by
  refine (Weights.length (A.weights B) I K).le.trans ?_
  refine add_le_add (add_le_add ?_ (mul_le_mul_of_nonneg_right ?_ I.length_pos.le))
    (mul_le_mul_of_nonneg_right (sub_le_sub_left B.slope.le _) K.length_pos.le)
  · have hb := mul_le_of_le_one_left A.slope.length_nonneg B.lo_le
    simp only [weights,Slope.length] at hb ⊢
    linarith only [hb]
  · exact (mul_le_of_le_one_left (sub_nonneg.mpr A.hi_le) B.lo_le).trans
      (sub_le_sub_left A.slope.le _)

theorem mix_thin {I K : Arc} {δ : ℝ} (ha : A.slope.length ≤ δ) (hb : B.slope.length ≤ δ)
    (hi : (1 - A.slope.lo) * I.length ≤ δ)
    (hk : (1 - B.slope.lo) * K.length ≤ δ) :
    (1 - (A.slope * B.slope).lo) * (A.mix B I K).length ≤ 4 * δ :=
  (A.mix_length B I K).trans (by linarith only [ha,hb,hi,hk])

def comp : Band where
  slope := A.slope * B.slope
  hi_le := _root_.le_trans (_root_.mul_le_of_le_one_left B.slope.hi_pos.le A.hi_le) B.hi_le
  center i := A.mix B (A.center i) (B.center i)

@[simp] theorem comp_slope : (A.comp B).slope = A.slope * B.slope := rfl

variable {A B} {A' B' : Band}

theorem Thin.comp {δ : ℝ} (h : A.Thin δ) (k : B.Thin δ) :
    (A.comp B).Thin (4 * δ) :=
  ⟨(A.mul_length B).trans (by linarith only [h.1, k.1, h.nonneg]),
   fun i => A.mix_thin B h.1 k.1 (h.2 i) (k.2 i)⟩

theorem Sub.comp (ha : A'.Sub A) (hb : B'.Sub B) :
    (A'.comp B').Sub (A.comp B) where
  center i := Weights.mono (w := A.weights B) (w' := A'.weights B')
    (mul_le_mul hb.slope.1 (sub_le_sub_left ha.slope.2 _) (sub_nonneg.mpr A.hi_le)
      B'.slope.pos.le)
    (sub_le_sub_left hb.slope.2 _)
    (sub_le_sub_left (mul_le_mul ha.slope.1 hb.slope.1 B.slope.pos.le A'.slope.pos.le) _)
    (ha.center i) (hb.center i)
  slope := ⟨mul_le_mul ha.slope.1 hb.slope.1 B.slope.pos.le A'.slope.pos.le,
    mul_le_mul ha.slope.2 hb.slope.2 B'.slope.hi_pos.le A.slope.hi_pos.le⟩

theorem via_target
    {m i : ℝ} (hm : 0 ≤ m) {x z : Pole} (h : let C := A.comp B
      C.slope.Match (C.baseline m i) (C.baseline m i) x z) :
    B.slope.Match (B.baseline m i) (B.baseline m i)
      (A.slope.target (A.baseline m i) (A.baseline m i) x) z := by
  rw [Slope.match_iff_sub]
  intro b kb
  rw [← le_inv_smul_iff_of_pos (B.slope.pos_of_mem kb)]
  rw [sub_le_iff_le_add', ← Slope.match_iff_target_le]
  intro a ka
  rw [← sub_le_iff_le_add', le_inv_smul_iff_of_pos (B.slope.pos_of_mem kb),
    le_sub_iff_add_le']
  let U := A.baseline m i
  let V := B.baseline m i
  let W := (A.comp B).baseline m i
  have mix : (b * (1-a)) • U + (1-b) • V ≤ (1 - a*b) • W :=
    A.mix_pole B _ _ hm ka kb
  change V + b • (U + a • (x - U) - V) ≤ _
  calc _ = (b * (1-a)) • U + (1-b) • V + (a*b) • x := by module
       _ ≤ (1 - a*b) • W + (a*b) • x := add_le_add_left mix _
       _ = W + (a*b) • (x-W) := by module
       _ ≤ _ := h _ (A.slope.mul_mem ka kb)

variable {m : ℝ} {S : Finset ℝ} {X Z D E : BoxAt m}

theorem Match.factor_comp (h : (A.comp B).Match S X Z D E)
    (hm : 0 ≤ m) (Y : BoxAt m) :
    ∃ F, A.Match S X Y D F ∧ B.Match S Y Z F E := by
  have t := A.match_target h.src Y
  refine ⟨_, t, t.tgt, h.tgt, fun i hi => ?_⟩
  rw [target_in _ hi]
  exact via_target hm (h.matchesAxis i hi)

end BSD.P3.Mask.Band

namespace BSD.P3.Mask
open _root_.CategoryTheory CategoryTheory BSD.P2 Probe

variable {B C B' C' : Band}

variable {R : Realization} {A : Finset ℝ} {U V : R.sat.C} {X Y W : R.Rect}
  {f : Op R A U X Y} {g : Op R A U Y W}

theorem Carries.comp
    (h : Carries B f) (k : Carries C g) :
    Carries (B.comp C) (f ≫ g) := by
  intro D E m
  obtain ⟨_,p,q⟩ := m.factor_comp R.b_pos.le Y
  exact (h p).comp (k q)

theorem Good.comp (h : Good B f) (k : Good C g) :
    Good (B.comp C) (f ≫ g) := by
  refine ⟨fun D l => ∃ B' C', ∃ (f : Op R A U X Y) (g : Op R A U Y W),
      Good B' f ∧ Good C' g ∧
      D = B'.comp C' ∧ l = f ≫ g,
    ?_,_,_,_,_,h,k,rfl,rfl⟩
  rintro _ _ ⟨_,_,f,g,h,k,rfl,rfl⟩
  refine ⟨h.carries.comp k.carries,fun δ hδ => ?_⟩
  have hp : 0 < δ/4 := by positivity
  obtain ⟨ι,_,S,F,e,p⟩ := h.step.refine hp
  obtain ⟨κ,_,T,G,a,q⟩ := k.step.refine hp
  refine ⟨ι × κ,inferInstance,fun i => (S i.1).comp (T i.2),fun i => F i.1 ≫ G i.2,?_,
    fun i => ⟨⟨_,_,_,_,(p i.1).1,(q i.2).1,rfl,rfl⟩,
      (p i.1).2.1.comp (q i.2).2.1, ((p i.1).2.2.comp (q i.2).2.2).mono (by linarith)⟩⟩
  rw [e,a,Preadditive.sum_comp,Fintype.sum_prod_type]
  simp_rw [Preadditive.comp_sum]

theorem good_one (h : Carries 1 f) :
    Good 1 f := by
  refine ⟨fun C g => C = 1 ∧ g = f,?_,rfl,rfl⟩
  rintro _ a ⟨rfl,e⟩; subst a
  refine ⟨h,fun δ hp =>
    ⟨Unit,inferInstance,fun _ => 1,fun _ => f,by simp, fun _ =>
      ⟨⟨rfl,rfl⟩,.refl _,Band.thin_one hp.le⟩⟩⟩

end BSD.P3.Mask

end OAI.NumberTheory.BirchSwinnertonDyer
