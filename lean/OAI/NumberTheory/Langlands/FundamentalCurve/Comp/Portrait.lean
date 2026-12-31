module

public import OAI.NumberTheory.Langlands.RankedBasic
import Mathlib.Tactic.Linarith

/-!
# Testing a specialization against a synthetic lattice flag

Finite-window estimate in ranked lattices. `Portrait` specializes
at scale H in a window of duration T H. Along a decreasing flag E
form a synthetic lattice as the join of specialized flag members
through their corresponding durations.

For u arbitrary, estimate increments of the length of the
intersection of the specialization of u with this lattice against
the flag intersections before specialization. The estimate allows
specialization excess.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp

variable {A B : Type*} [Lattice A] [Ranked A] [CompleteLattice B] [Ranked B]

structure Portrait (A B : Type*) [Lattice A] [Ranked A] [CompleteLattice B] [Ranked B]
    (T H : ℝ) where
  sp : A → B
  mono : Monotone sp
  pre : ℝ → B
  ord {x y} : 0 ≤ x → x ≤ y → y ≤ T → pre x ≤ pre y
  vol {x} : 0 ≤ x → x ≤ T → ∀ u, rk (pre x ⊓ sp u) = H * (x * rk u)
  length (u) : rk (sp u) = H * (T * rk u)
  bot : rk (⊥ : B) = 0

namespace Portrait
variable {T H : ℝ} (p : Portrait A B T H)

def excess (u v : A) :=
  rk (p.sp u ⊓ p.sp v) - rk (p.sp (u ⊓ v))

lemma excess_nn (u v : A) : 0 ≤ p.excess u v :=
  sub_nonneg.mpr (rk_mono (le_inf (p.mono inf_le_left) (p.mono inf_le_right)))

lemma excess_join (u v) :
    p.excess u v = rk (p.sp (u ⊔ v)) - rk (p.sp u ⊔ p.sp v) := by

  rw [excess, sub_eq_sub_iff_add_eq_add, add_comm, rk_sup_add_rk_inf]
  simp only [length, ← mul_add, rk_sup_add_rk_inf]

lemma excess_gap (u v) :
    p.excess u v = H * (T * gap u v) - gap (p.sp u) (p.sp v) := by
  simp only [gap,excess,length]
  ring

variable (E : ℝ → A)

def lit := ⨆ t, ⨆ (_ : 0 ≤ t), ⨆ (_ : t ≤ T), p.pre t ⊓ p.sp (E t)

lemma pre_lit {t} (a : 0 ≤ t) (b : t ≤ T) : p.pre t ⊓ p.sp (E t) ≤ p.lit E :=
  le_iSup_of_le t (le_iSup_of_le a (le_iSup_of_le b le_rfl))

lemma lit_le (he : Antitone E) {t} (b : t ≤ T) :
    p.lit E ≤ p.pre t ⊔ p.sp (E t) := by
  refine iSup_le fun x => iSup_le fun a => iSup_le fun _ => ?_
  rcases le_total x t with h|h
  · exact inf_le_left.trans ((p.ord a h b).trans le_sup_left)
  · exact inf_le_right.trans ((p.mono (he h)).trans le_sup_right)

def see (u t) := rk ((p.pre t ⊓ p.sp u) ⊓ p.lit E)

lemma see_nn (u t) : 0 ≤ p.see E u t :=
  p.bot.ge.trans (rk_mono bot_le)

lemma see_high (u) {x} (a : 0 ≤ x) (b : x ≤ T) :
    p.see E u x ≤ H * (x * rk u) :=
  (rk_mono inf_le_left).trans (p.vol a b u).le

lemma see_eq (u) {x} (a : 0 ≤ x) (b : x ≤ T) (h : p.pre x ⊓ p.sp u ≤ p.lit E) :

    p.see E u x = H * (x * rk u) := by rw [see,inf_eq_left.mpr h,p.vol a b u]

private lemma gap_cut {x z : B} (h : x ≤ z) (y : B) :
    gap x (y ⊓ z) = gap x y := by
  rw [gap,← inf_assoc,inf_eq_left.mpr (inf_le_left.trans h)]
  rfl

private lemma gap_diff {x y : B} (h : y ≤ x) : gap x y = rk x - rk y := by
  rw [gap, inf_eq_right.mpr h]

lemma see_lip {u v} (h : u ≤ v) {t} (a : 0 ≤ t) (b : t ≤ T) :
    p.see E v t - p.see E u t ≤ H * (t * (rk v - rk u)) := by
  have k : p.pre t ⊓ p.sp u ≤ p.pre t ⊓ p.sp v := inf_le_inf_left _ (p.mono h)
  rw [see,see, ← gap_diff (inf_le_inf_right _ k),gap_cut inf_le_right,mul_sub,mul_sub,
    ← p.vol a b v,← p.vol a b u,← gap_diff k]
  exact gap_mono_left inf_le_left _

lemma see_super (u v t) :
    p.see E u t + p.see E v t ≤ p.see E (u ⊓ v) t + p.see E (u ⊔ v) t + p.excess u v := by
  let z := p.pre t ⊓ p.lit E
  have eq w : p.see E w t = rk (p.sp w ⊓ z) := by
    rw [see,inf_comm (p.pre t),inf_assoc]
  simp only [eq]
  rw [←rk_sup_add_rk_inf, add_right_comm, add_comm]

  apply add_le_add
  · have h := le_inf (p.mono (inf_le_left (a:=u) (b:=v))) (p.mono inf_le_right)
    rw [inf_inf_inf_comm,inf_idem,←sub_le_iff_le_add', ←gap_diff (inf_le_inf_right _ h),
      gap_cut inf_le_right, excess, ←gap_diff h]
    exact gap_mono_left inf_le_left _
  · exact rk_mono (sup_le (inf_le_inf_right _ (p.mono le_sup_left))
      (inf_le_inf_right _ (p.mono le_sup_right)))

variable {x y : ℝ} (a : 0 ≤ x) (b : x ≤ y) (c : y ≤ T)
include a b c

private lemma see_diff (u) :
    p.see E u y - p.see E u x =
    gap ((p.pre y ⊓ p.sp u) ⊓ p.lit E) (p.pre x) := by
  rw [gap,inf_comm _ (p.pre x), ← inf_assoc, ← inf_assoc, inf_eq_left.mpr (p.ord a b c)]
  rfl

lemma see_incr {u v} (h : u ≤ v) :
    p.see E u y - p.see E u x ≤ p.see E v y - p.see E v x := by
  rw [p.see_diff E a b c, p.see_diff E a b c]
  exact gap_mono_left (inf_le_inf_right _ (inf_le_inf_left _ (p.mono h))) _

private lemma gap_pre (u) :
    gap (p.pre y ⊓ p.sp u) (p.pre x) = H * ((y-x) * rk u) := by
  rw [gap,inf_comm _ (p.pre x), ← inf_assoc, inf_eq_left.mpr (p.ord a b c),
    p.vol (a.trans b) c,p.vol a (b.trans c)]
  ring


lemma see_lower (u) :
    H * ((y-x) * rk (E y ⊓ u)) ≤ p.see E u y - p.see E u x := by
  rw [p.see_diff E a b c, ←p.gap_pre a b c]
  exact gap_mono_left (le_inf (inf_le_inf_left _ (p.mono inf_le_right))
    ((inf_le_inf_left _ (p.mono inf_le_left)).trans (p.pre_lit E (a.trans b) c))) _

omit a b c in
private lemma excess_mod {t} (l : 0 ≤ t) (h : t ≤ T) (u v) :
    gap ((p.pre t ⊔ p.sp u) ⊓ (p.pre t ⊔ p.sp v))
      (p.pre t ⊔ p.sp (u ⊓ v)) ≤ p.excess u v := by
  let q w := p.pre t ⊔ p.sp w
  have total w : rk (q w) = rk (p.pre t) + H * ((T-t) * rk w) := by
    rw [sub_mul,mul_sub,←p.length,←p.vol l h,←add_sub_assoc,←rk_sup_add_rk_inf,
      add_sub_cancel_right]
  have eq : rk (q u) + rk (q v) = rk (q (u ⊔ v)) + rk (q (u ⊓ v)) := by
    simp only [total]
    rw [add_add_add_comm, ←mul_add, ←mul_add, ←rk_sup_add_rk_inf u v]
    ring
  change gap (q u ⊓ q v) (q (u ⊓ v)) ≤ _

  have mono : Monotone q := fun _ _ k => sup_le_sup le_rfl (p.mono k)
  rw [gap_diff (le_inf (mono inf_le_left) (mono inf_le_right))]
  have : rk (q u ⊓ q v) - rk (q (u ⊓ v)) = gap (q (u ⊔ v)) (q u ⊔ q v) := by
    rw [gap_diff (sup_le (mono le_sup_left) (mono le_sup_right))]
    linarith only [eq,rk_sup_add_rk_inf (q u) (q v)]
  rw [this,p.excess_join,← gap_diff (sup_le (p.mono le_sup_left) (p.mono le_sup_right))]
  have e : gap (q (u ⊔ v)) (q u ⊔ q v) = gap (p.sp (u ⊔ v)) (q u ⊔ q v) := by
    rw [gap_eq,gap_eq]
    simp only [q]
    rw [sup_comm (p.pre t),sup_assoc,←sup_assoc (p.pre t),sup_left_idem]
  rw [e]
  exact gap_anti_right (sup_le_sup le_sup_right le_sup_right) _

lemma see_upper (he : Antitone E) (u) :
    p.see E u y - p.see E u x ≤ p.excess (E x) u + H * ((y-x) * rk (E x ⊓ u)) := by
  rw [p.see_diff E a b c, ←p.gap_pre a b c]
  refine (gap_triangle _ ((p.pre x ⊔ p.sp (E x ⊓ u)) ⊓ p.pre y) _).trans (add_le_add ?_ ?_)

  · rw [gap_cut (inf_le_left.trans inf_le_left)]
    exact le_trans (gap_mono_left (le_inf (inf_le_right.trans (p.lit_le E he (b.trans c)))
      (inf_le_left.trans (inf_le_right.trans le_sup_right))) _) (p.excess_mod a (b.trans c) ..)
  · rw [sup_inf_assoc_of_le _ (p.ord a b c), inf_comm, gap_eq,gap_eq,sup_comm (p.pre x),
      sup_right_idem]

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Portrait
