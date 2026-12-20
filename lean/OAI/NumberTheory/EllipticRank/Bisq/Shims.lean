module
public import OAI.NumberTheory.EllipticRank.XTR.Whole
public import OAI.NumberTheory.RankCircuits.Flags.Flash

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

namespace Shim

@[internal] def width (n : ℕˢ) : ℤˢ := ★((2:ℤ)^n)

@[internal] def atLevel (n : ℕˢ) (a : ℤˢ) (t : ℝˢ) :=
  min (max ((t - a)/width n) 0) 1

private theorem bt (n a t) : 0 ≤ atLevel n a t ∧ atLevel n a t ≤ 1 := by
  unfold atLevel
  trop

theorem mon (n a) : Monotone (atLevel n a) := by
  unfold Monotone; standardize
  intros; gcongr

theorem mod (n a) {t} (_ : G.Mod t) : G.Mod (atLevel n a t) := by
  trop [bt n a t]

def part (X : V.Flag) (n : ℕˢ) (a : ℤˢ) :=
  X.rescore (atLevel n a) (mon ..) (fun _ h => mod _ _ h)

@[legal] theorem legal_part : Legal (part (V := V)) := by unfold part; legal

private def code {X : V.Flag} {F : V.Frame} (x : F.Code X) (n a) :
    F.Code (part X n a) := x.rescore ..

variable (X : V.Flag)

theorem bounds (n a) : (part X n a).Within 0 1 := by
  obtain ⟨F,x,_⟩ := X.ordered_frame
  exact ((code x n a).within_iff ..).mpr fun _ _ => bt ..

private theorem fold (t : ℝ) :
    min (max (t/2) 0) 1 =
      (1-1/2) * min (max t 0) 1 + 1/2 * min (max (t-1) 0) 1 := by
  cases le_total t 1 with
  | inl h =>
    rw [max_eq_right (sub_nonpos.mpr h), min_eq_left zero_le_one,
      min_eq_left (max_le (by linarith) zero_le_one),min_eq_left (max_le h zero_le_one)]
    cases le_total t 0 <;> simp only [max_def] <;> split_ifs <;> linarith
  | inr h =>
    rw [max_eq_left (by linarith),max_eq_left (by linarith),min_eq_right h,
        max_eq_left (by linarith)]
    simp only [min_def]; split_ifs <;> linarith

theorem step (n a) :
    part X (n+1) a = (part X n a).seg (part X n (a+width n)) (1/2) := by
  obtain ⟨F,x,_⟩ := X.ordered_frame
  refine ((code x ..).eq_iff ((code x ..).seg (code x ..) _)).mpr fun i _ => ?_
  simp only [Frame.Code.val_seg, max_eq_left (by trop : (0 : ℝˢ) ≤ 1/2),
    min_eq_left (by trop : (1:ℝˢ)/2 ≤ 1),code,Frame.Code.val_rescore]
  generalize x.val i = t
  standardize
  push_cast
  rw [pow_succ, ← div_div,fold,
    show (t-(a+2^n))/2^n = (t-a)/2^n-1 by field_simp; ring]

theorem leaf (h : X.Integral) (a) :
    part X 0 a = (X.cut (a+1)).flag := by
  ext1 t
  rw [Sub.cut_flag]
  split
  · exact (bounds ..).high ‹_›
  rename_i hh
  split
  · exact (bounds ..).low ‹_›
  rename_i hl
  have e : (part X 0 a).cut t = X.cut (t+a) := by
    apply Flag.cut_rescore_of
    intro v
    standardize with hh hl
    simp only [pow_zero, Int.cast_one, div_one, le_min_iff, le_max_iff]
    constructor
    · exact fun l => ⟨Or.inl (by linarith),by linarith⟩
    · rintro ⟨l|l,_⟩ <;> linarith
  rw [e, ← h, show (hceil (t + a) : ℝˢ) = a+1 by
    standardize with hh hl
    have p : ⌈t+a⌉ = a+1 := by
      rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
    rw [p]; push_cast; rfl]

theorem openPart (n : ℕˢ) (a : ℤˢ) (b : X.Within a (a + (width n : ℝˢ)))
    (δ) (d : 0 ≤ δ) (m : G.Mod δ) (mw : G.Mod (δ * width n)) (ma : G.Mod (δ * a)) :
    ((part X n a).scale _ mw).shift _ ma = X.scale δ m := by
  obtain ⟨F,x,_⟩ := X.ordered_frame
  refine ((((code x n a).scale _ mw).shift _ ma).eq_iff (x.scale δ m)).mpr fun i h => ?_
  have t := (x.within_iff ..).mp b i h
  simp only [Frame.Code.val_shift,Frame.Code.val_scale,max_eq_left d,
    code,Frame.Code.val_rescore]
  generalize x.val i = y at *
  standardize with t d
  push_cast at *
  rw [max_eq_left (by positivity), max_eq_left (div_nonneg (sub_nonneg.mpr t.1)
    (by positivity)),min_eq_left ((div_le_one (by positivity)).mpr (by linarith [t.2]))]
  field_simp
  ring
