module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Precision.Approx
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Dilate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.VolScalar
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Capacity

/-!
# Bodies and their log volumes; padding and switch
-/

@[expose] public noncomputable section

set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Apex
open Filter _root_.CategoryTheory CategoryTheory P3.Vol Ban Probe RAb P3.Precision
open scoped ENNReal Topology

variable {P : Probe} {W : Ban ℝ P}

lemma dn (W : Ban ℝ P) : 0 ≤ W.dim := dim_nonneg W.obj

@[ext] structure Body (W : Ban ℝ P) where
  part : W.obj.Part
  disk : W.IsDisk part
  upper : ∃ r > 0, part ≤ W.ball r
  lower : ∃ r > 0, W.ball r ≤ part

namespace Body

def ball (W : Ban ℝ P) (z : ℝ) : Body W where
  part := W.ball (Real.exp z)
  disk := W.isDisk_ball _
  upper := ⟨_, Real.exp_pos z, le_rfl⟩
  lower := ⟨_, Real.exp_pos z, le_rfl⟩

instance : Add (Body W) where
  add A B := ⟨A.part + B.part, A.disk.add B.disk, by
    obtain ⟨a,ha,hA⟩ := A.upper
    obtain ⟨b,hb,hB⟩ := B.upper
    exact ⟨a+b, add_pos ha hb, (add_le_add hA hB).trans (W.gauge.add_ball ha.le hb.le)⟩, by
    obtain ⟨a,ha,hA⟩ := A.lower
    exact ⟨a, ha, hA.trans (Part.le_add_l ..)⟩⟩

instance : Min (Body W) where
  min A B := ⟨A.part ⊓ B.part, A.disk.inf B.disk, by
    obtain ⟨a,ha,hA⟩ := A.upper
    exact ⟨a, ha, inf_le_left.trans hA⟩, by
    obtain ⟨a,ha,hA⟩ := A.lower
    obtain ⟨b,hb,hB⟩ := B.lower
    exact ⟨min a b, lt_min ha hb, le_inf
      ((W.gauge.ball_mono (min_le_left ..)).trans hA)
      ((W.gauge.ball_mono (min_le_right ..)).trans hB)⟩⟩

variable (A B : Body W)

def swell (z : ℝ) : Body W where
  part := W.dilate (Real.exp z) A.part
  disk := A.disk.dilate _
  upper := by
    obtain ⟨a,ha,hA⟩ := A.upper
    refine ⟨_, mul_pos (Real.exp_pos z) ha, (W.dilate_mono _ hA).trans ?_⟩
    rw [W.dilate_ball (Real.exp_pos _).le]
  lower := by
    obtain ⟨a,ha,hA⟩ := A.lower
    refine ⟨_, mul_pos (Real.exp_pos z) ha, le_trans ?_ (W.dilate_mono _ hA)⟩
    rw [W.dilate_ball (Real.exp_pos _).le]

/-- Ball-normalized log volume. -/
def v : ℝ := volR A.part + W.ballOrigin

/-- Real capacity. -/
def tax : ℝ := (h A.part B.part).toReal

lemma add_part : (A+B).part = A.part + B.part := rfl
lemma inf_part : (A ⊓ B).part = A.part ⊓ B.part := rfl
lemma ball_part (z) : (ball W z).part = W.ball (Real.exp z) := rfl
lemma swell_part (z) : (A.swell z).part = W.dilate (Real.exp z) A.part := rfl

lemma tax_nn : 0 ≤ A.tax B := ENNReal.toReal_nonneg

lemma swell_log {r} (hr : 0 < r) :
    (A.swell (Real.log r)).part = W.dilate r A.part := by
  rw [swell_part,Real.exp_log hr]

lemma swell_mono : Monotone (fun z => (A.swell z).part) :=
  fun _ _ h => A.disk.dilate_mono (Real.exp_pos _).le (Real.exp_le_exp.mpr h)

lemma swell_le {z} (hz : 0 ≤ z) : A.part ≤ (A.swell z).part := by
  simpa [swell_part] using A.swell_mono hz

section Padding
variable [P.Saturated] (fw : W.Finite)
include fw

lemma fvol : FiniteVol A.part := by
  obtain ⟨a,ha,h⟩ := A.lower
  obtain ⟨b,hb,h'⟩ := A.upper
  exact ⟨vol_ne_bot_mono h (fw.finiteVol ha).ne_bot,
    vol_ne_top_mono h' (fw.finiteVol hb).ne_top⟩

lemma coe_v : (A.v : EReal) = volAt W.ballOrigin A.part :=
  ((A.fvol fw).volAt_eq _).symm

lemma fcost : h A.part B.part ≠ ∞ := by
  apply fw.lc.h_ne_top (B.fvol fw).ne_bot
  rw [sub_eq_add_neg,B.disk.neg]
  exact ((A+B).fvol fw).ne_top

lemma of_tax : ENNReal.ofReal (A.tax B) = h A.part B.part :=
  ENNReal.ofReal_toReal (A.fcost B fw)

lemma coe_tax : (A.tax B : EReal) = (h A.part B.part : EReal) :=
  EReal.coe_ennreal_toReal (A.fcost B fw)

lemma tri (C : Body W) : A.tax C ≤ A.tax B + B.tax C := by
  rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg (tax_nn ..) (tax_nn ..)),
    ENNReal.ofReal_add (tax_nn ..) (tax_nn ..), of_tax _ _ fw, of_tax _ _ fw, of_tax _ _ fw]
  exact h_triangle ..

lemma padding_left : A.v ≤ A.tax B + B.v := by
  rw [← EReal.coe_le_coe_iff, EReal.coe_add, coe_v _ fw, coe_v _ fw, coe_tax _ _ fw]
  exact volAt_le _ (.inl (B.fvol fw).ne_bot)

lemma padding_right : A.tax B + B.v ≤ (A+B).v := by
  rw [← EReal.coe_le_coe_iff, EReal.coe_add, coe_v _ fw, coe_v _ fw, coe_tax _ _ fw]
  have h := fw.lc.pad_sub_volAt W.ballOrigin A.part B.part
  rwa [sub_eq_add_neg,B.disk.neg] at h

lemma v_le (h : A.part ≤ B.part) : A.v ≤ B.v := by
  rw [← EReal.coe_le_coe_iff,coe_v _ fw,coe_v _ fw]
  exact volAt_mono _ h

lemma ball_v (z) : (ball W z).v = W.dim * z := by
  rw [← EReal.coe_eq_coe_iff, coe_v _ fw, ball_part, fw.volAt_ball (Real.exp_pos _), Real.log_exp]

lemma swell_v (z) : (A.swell z).v = A.v + W.dim * z := by
  rw [← EReal.coe_eq_coe_iff,EReal.coe_add,coe_v _ fw,coe_v _ fw]
  have h := fw.volAt_scalar (Real.exp_pos z).ne' W.ballOrigin A.part
  rwa [Real.norm_of_nonneg (Real.exp_pos _).le,Real.log_exp] at h

omit fw [P.Saturated] in
private lemma tax_inf : A.tax (A ⊓ B) = A.tax B := by
  unfold tax
  rw [inf_part,h_inf_of_le le_rfl]

lemma switch_low : A.v + B.v ≤ (A+B).v + (A ⊓ B).v := by
  have h := A.padding_left (A ⊓ B) fw
  rw [A.tax_inf B] at h
  linarith only [h, A.padding_right B fw]

lemma double : (A+A).v = A.v + W.dim * Real.log 2 := by
  have eq : A+A = A.swell (Real.log 2) :=
    Body.ext (by rw [add_part,swell_log _ (by norm_num),A.disk.dilate_two])
  rw [eq,swell_v _ fw]

lemma switch_high :
    (A+B).v + (A ⊓ B).v ≤ A.v + B.v + 2 * (W.dim * Real.log 2) := by
  have le₁ : (A+B).tax (B+B) ≤ A.tax B :=
    ENNReal.toReal_mono (A.fcost B fw)
      (by rw [add_part,add_part]; simpa using h_add_add_le A.part B.part B.part B.part)
  have le₂ := A.padding_right (A ⊓ B) fw
  rw [tax_inf] at le₂
  linarith only [le₁, le₂, (A+B).padding_left (B+B) fw, B.double fw,
    v_le (A+(A ⊓ B)) (A+A) fw (add_le_add le_rfl inf_le_left), A.double fw]

lemma tax_swell {z : ℝ} (hz : 0 ≤ z) :
    (A.swell z).tax A ≤ W.dim * (z + Real.log 2) := by
  linarith only [(A.swell z).padding_right A fw,
    v_le (A.swell z + A) (A.swell z + A.swell z) fw (add_le_add le_rfl (A.swell_le hz)),
    (A.swell z).double fw, A.swell_v fw z]
end Padding

/-- Typical single summand bounds. -/
structure Size (A : Body W) (n : ℕ) : Prop where
  low : W.ball (Real.exp (-n:ℝ)) ≤ A.part
  hi : A.part ≤ W.ball 2

def padded (S : W.Space) (n : ℕ) : Body W where
  part := pad S n
  disk := (S.isDisk.inf (W.isDisk_ball _)).add (W.isDisk_ball _)
  lower := ⟨_, Real.exp_pos _, ball_le_pad ..⟩
  upper := ⟨2, by norm_num, pad_le_ball ..⟩

lemma padded_size (S : W.Space) (n) : (padded S n).Size n :=
  ⟨ball_le_pad .., pad_le_ball ..⟩

def tiny (W : Ban ℝ P) (n : ℕ) := ball W (-n : ℝ)

lemma tiny_size (n) : (tiny W n).Size n :=
  ⟨le_rfl, W.gauge.ball_mono
    ((Real.exp_le_one_iff.mpr (by linarith)).trans (by norm_num))⟩

/-! ## Nonempty tuple sums -/

def heap : {l : ℕ} → (Fin (l+1) → Body W) → Body W
| 0, f => f 0
| _+1, f => f 0 + heap (fun i => f i.succ)

variable {l : ℕ} (f : Fin (l+1) → Body W)

lemma heap_part : (heap f).part = ∑ i, (f i).part := by
  induction l with
  | zero => simp [heap]
  | succ l ih => rw [heap,add_part,ih,Fin.sum_univ_succ (n := l+1)]

lemma heap_low (A : W.obj.Part) (h : ∀ i, A ≤ (f i).part) : A ≤ (heap f).part := by
  cases l with
  | zero => exact h 0
  | succ l => exact (h 0).trans (Part.le_add_l ..)

lemma heap_hi {r : ℝ} (hr : 0 ≤ r) (h : ∀ i, (f i).part ≤ W.ball r) :
    (heap f).part ≤ W.ball ((l+1) * r) := by
  induction l with
  | zero => simpa [heap] using h 0
  | succ l ih =>
    rw [heap,add_part,add_mul,Nat.cast_succ,one_mul,add_comm _ r]
    exact (add_le_add (h _) (ih _ (fun _ => h _))).trans
      (W.gauge.add_ball hr (by positivity))

lemma tax_add [P.Saturated] (fw : W.Finite) (C D : Body W) :
    (A+B).tax (C+D) ≤ A.tax C + B.tax D := by
  unfold tax
  rw [← ENNReal.toReal_add (A.fcost C fw) (B.fcost D fw)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨A.fcost C fw, B.fcost D fw⟩)
    (h_add_add_le ..)

lemma heap_tax [P.Saturated] (fw : W.Finite) (g : Fin (l+1) → Body W) :
    (heap f).tax (heap g) ≤ ∑ i, (f i).tax (g i) := by
  induction l with
  | zero => simp [heap]
  | succ l ih =>
    rw [heap,heap,Fin.sum_univ_succ]
    exact (tax_add _ _ fw _ _).trans (add_le_add le_rfl (ih _ _))

/-! ## Bounded normalized score -/

/-- Log volume per step, relative to the tiny ball (for n positive). -/
def score (n : ℕ) := W.dim + A.v / n

/-- Width bounds for a tuple, allowing a factor e at the lower end. -/
structure Frame (A : Body W) (n l : ℕ) : Prop where
  low : W.ball (Real.exp (-n-1 : ℝ)) ≤ A.part
  hi : A.part ≤ W.ball (Real.exp (2*l+2 : ℝ))

lemma heap_frame {n : ℕ} (lo : ∀ i, W.ball (Real.exp (-n-1 : ℝ)) ≤ (f i).part)
    (hi : ∀ i, (f i).part ≤ W.ball 2) : (heap f).Frame n l :=
  ⟨heap_low f _ lo, (heap_hi f (by norm_num) hi).trans
    (W.gauge.ball_mono (by linarith [Real.add_one_le_exp (2*l+2 : ℝ)]))⟩

lemma Size.low' {A : Body W} {n : ℕ} (h : A.Size n) :
    W.ball (Real.exp (-n-1 : ℝ)) ≤ A.part :=
  (W.gauge.ball_mono (Real.exp_le_exp.mpr (by linarith))).trans h.low

lemma heap_frame_of_size {n : ℕ} (h : ∀ i, (f i).Size n) : (heap f).Frame n l :=
  heap_frame f (fun i => (h i).low') (fun i => (h i).hi)

variable [P.Saturated]

lemma score_le (fw : W.Finite) (n) :
    A.score n ≤ B.score n + A.tax B / n := by
  unfold score
  rw [add_assoc,← add_div]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    ((A.padding_left B fw).trans (add_comm ..).le) (by positivity))

lemma score_heap_le (fw : W.Finite) (g : Fin (l+1) → Body W) {n : ℕ} {r : ℝ}
    (h : ∀ i, (f i).tax (g i) / n ≤ r) :
    (heap f).score n ≤ (heap g).score n + (l+1) * r := by
  refine (score_le _ _ fw _).trans (add_le_add le_rfl ?_)
  refine (div_le_div_of_nonneg_right (heap_tax f fw g) (by positivity)).trans ?_
  simp only [div_eq_mul_inv, Finset.sum_mul] at h ⊢
  exact (Finset.sum_le_sum (fun i _ => h i)).trans (by simp)

lemma Frame.score_bound (fw : W.Finite) {A : Body W} {n : ℕ}
    (h : A.Frame n l) :
    |A.score n| ≤ W.dim * (2*l+3) := by
  have c : W.dim ≤ W.dim * (2*l+3) := le_mul_of_one_le_right (dn W) (by linarith)
  rcases n with _ | n
  · simpa [score,abs_of_nonneg (dn W)] using c
  have hn : (1:ℝ) ≤ n.succ := by simp
  have l' := v_le (ball W _) A fw h.low
  have r' := v_le A (ball W _) fw h.hi
  rw [ball_v fw] at l' r'
  have b : 0 ≤ W.dim * (2*l+2) := mul_nonneg (dn W) (by positivity)
  unfold score
  rw [abs_le]
  constructor
  · rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    linarith only [l', c, le_mul_of_one_le_right ((dn W).trans c) hn]
  · rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
    linarith only [r', le_mul_of_one_le_right b hn]

end Body

variable {X : Ban ℝ P}

abbrev orb (X : Ban ℝ P) (z : ℝ) := X.ball (Real.exp z)

lemma orb_le {x y} (h : x ≤ y) : orb X x ≤ orb X y :=
  X.gauge.ball_mono (Real.exp_le_exp.mpr h)

lemma orb_zero : orb X 0 = X.ball 1 := by rw [orb,Real.exp_zero]

lemma orb_swell (x y) :
    X.dilate (Real.exp y) (orb X x) = orb X (y+x) := by
  rw [orb,orb,X.dilate_ball (Real.exp_pos _).le,Real.exp_add]

lemma orb_add {x y z} (hx : x+1 ≤ z) (hy : y+1 ≤ z) :
    orb X x + orb X y ≤ orb X z := by
  apply (X.gauge.add_ball (Real.exp_pos _).le (Real.exp_pos _).le).trans
  apply X.gauge.ball_mono
  have t (a) (ha : a+1 ≤ z) :=
    (mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos a).le).trans
      (show Real.exp a * Real.exp 1 ≤ Real.exp z from
        (Real.exp_add ..).ge.trans (Real.exp_le_exp.mpr ha))
  linarith only [t x hx,t y hy]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Apex
