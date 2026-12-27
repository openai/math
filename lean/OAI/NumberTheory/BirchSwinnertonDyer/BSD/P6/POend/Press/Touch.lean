module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Press.Mask
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Press.Rest
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Wire

/-!
# Accessing the plate

Use wire calculus to turn metric and flag tests into arrows.
A metric test gets access at a shifted corner. If there's
also a flag test at i, we also get access at the shifted
diagonal node (i,i), but dilated by an additional amount
derived from the object's digit shift. We can effectively
join (for columns; meet for rows) these two sources of access.

Also: plate and sign turns are in a retained interval,
so the masking construction applies.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Press

open Ad Macro Roll _root_.Filter Filter Asymptotics

variable {p : Press} {σ : Side}
variable {q : ℝ} {i j k l : ℤ}
variable {N : ℤ} {C : ℝ} {W : p.Board}
variable {z : ℕ → ℂ}

section

variable {X Y : p.Sheet}

def orient {R : Type} [Neg R] (σ : Side) (a : R) : R :=
  match σ with
  | .lower => a
  | .upper => -a

lemma wind_orient (p : Press) (σ : Side) (q : ℝ) :
    p.wind (orient σ q) = orient σ (p.wind q) := by
  cases σ
  · rfl
  · exact wind_neg ..

lemma entry_dilate (t : ℕ → ℝ) :
    Entry σ X z (Y.dilate (orient σ t)) ↔
      Entry σ X (fun n => Real.exp (-t n) • z n) Y := by
  cases σ
  · rw [Entry,Entry]
    conv_lhs => rw [← dilate_zero X]
    rw [lead_dilate]
    simp [orient]
  · rw [Entry,Entry]
    conv_lhs => rw [← dilate_zero X]
    rw [lead_dilate]
    simp [orient]

def Reaches (σ : Side) (Y : p.Sheet) (s : ℕ → ℝ) (X : p.Sheet) : Prop :=
  match σ with
  | .lower => (Y.dilate s).full ≤ X.full
  | .upper => (X.dilate s).full ≤ Y.full

lemma entry_of_reaches (hx : X.Node) (hy : Y.Node)
    {s t} (h : Reaches σ Y s X)
    (hz : z =O[p.e.filter] fun n => Real.exp (t n - s n)) :
    Entry σ X z (Y.dilate (orient σ t)) := by
  rw [entry_dilate]
  obtain ⟨c,hc,b⟩ := hz.exists_pos
  have k : ∀ᶠ n in p.e.filter, ‖Real.exp (-t n) • z n‖ ≤ c * Real.exp (-s n) := by
    filter_upwards [b.bound] with n hn
    rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,mul_comm]
    rw [Real.norm_of_nonneg (Real.exp_pos _).le] at hn
    refine (mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le).trans_eq ?_
    rw [mul_assoc,← Real.exp_add]
    ring_nf
  cases σ
  · exact lead_of_dilate hx h k
  · exact lead_of_dilate hy h k

end

abbrev Lane (N : ℤ) := Set.Icc (-N) N

/-- Corner address: lower corner for lower bounds. -/
def toe (σ : Side) (N : ℤ) : ℤ :=
  match σ with
  | .lower => -N
  | .upper => N

def corner (σ : Side) (N : ℤ) (W : p.Board) : p.Sheet :=
  W (toe σ N) (toe σ N)

lemma toe_good (σ : Side) (hi : i ∈ Lane N) : ¬ σ.Bad (toe σ N) i := by
  cases σ
  · exact not_lt.mpr hi.1
  · exact not_lt.mpr hi.2

/-- The large dyadic dilation. -/
def burst (p : Press) (h : p.s.Shift) (n : ℕ) : ℝ :=
  h.d n * Real.log 2

lemma burst_nonneg (p : Press) (h : p.s.Shift) (n) : 0 ≤ p.burst h n :=
  mul_nonneg (Nat.cast_nonneg _) (Real.log_pos (by norm_num)).le

lemma burst_exp (p : Press) (h : p.s.Shift) (n) :
    Real.exp (p.burst h n) = h.width n := by
  rw [burst,← Real.log_pow,Real.exp_log (by positivity)]
  rfl

section

variable (G : Grid N C W)
include G

lemma toe_mem (σ : Side) : toe σ N ∈ Lane N := by
  cases σ
  · exact G.bottom
  · exact G.top

lemma reaches_tiny (σ : Side) (hi : i ∈ Lane N) (hj : j ∈ Lane N)
    (hk : k ∈ Lane N) (hl : l ∈ Lane N) :
    Reaches σ (W i j) (fun n => C * (p.e.s n).k) (W k l) := by
  cases σ
  · exact G.tiny hi hj hk hl
  · exact G.tiny hk hl hi hj

lemma reaches_good (hi : i ∈ Lane N) (hj : j ∈ Lane N) (hk : k ∈ Lane N) (hl : l ∈ Lane N)
    (good : ¬ (σ.Bad i k ∨ σ.Bad j l)) :
    Reaches σ (W i j) 0 (W k l) := by
  cases σ <;> simp [Side.Bad] at good <;> rw [Reaches,dilate_zero]
  · exact G.mono hi.1 hj.1 hk.2 hl.2 good.1 good.2
  · exact G.mono hk.1 hl.1 hi.2 hj.2 good.1 good.2

lemma entry_corner (σ : Side) (hk : k ∈ Lane N) (hl : l ∈ Lane N)
    (hz : p.s.Grade q z) :
    Entry σ (W k l) z (slide (orient σ q) (corner σ N W)) := by
  have t := toe_mem G σ
  rw [slide,wind_orient,corner]
  refine entry_of_reaches (G.nodes hk hl) (G.nodes t t)
    (reaches_good G t t hk hl (not_or.mpr ⟨toe_good _ hk,toe_good _ hl⟩)) ?_
  exact hz.big.congr_right fun n => by rw [Pi.zero_apply,sub_zero,wind_exp]

lemma entry_signal (q : ℝ) (hi : i ∈ Lane N) (hj : j ∈ Lane N)
    (hk : k ∈ Lane N) (hl : l ∈ Lane N)
    {h : p.s.Shift}
    (hz : p.s.Mist h.width z)
    (tz : σ.Bad i k ∨ σ.Bad j l → p.s.Mist (h.tiny C) z) :
    Entry σ (W k l) z ((W i j).dilate (orient σ (p.wind q + p.burst h))) := by
  by_cases bad : σ.Bad i k ∨ σ.Bad j l
  · refine entry_of_reaches (G.nodes hk hl) (G.nodes hi hj)
      (reaches_tiny G σ hi hj hk hl) ?_
    refine (tz bad q).congr_right fun n => ?_
    rw [Schedule.Shift.tiny,Schedule.fine,sub_eq_add_neg,Real.exp_add,
      Pi.add_apply,Real.exp_add,wind_exp,burst_exp,mul_assoc,rate,neg_mul]
  · refine entry_of_reaches (G.nodes hk hl) (G.nodes hi hj)
      (reaches_good G hi hj hk hl bad) ?_
    refine (hz q).congr_right fun n => ?_
    rw [Pi.zero_apply,sub_zero,Pi.add_apply,Real.exp_add,wind_exp,burst_exp]

lemma toe_diag (σ : Side) (hi : i ∈ Lane N) :
    (merge σ (W i (toe σ N)) (W (toe σ N) i)).full = (W i i).full := by
  cases σ
  · rw [merge,toe,full_high,G.sup hi G.bottom G.bottom hi,
      max_eq_left hi.1,max_eq_right hi.1]
  · rw [merge,toe,full_low,G.inf hi G.top G.top hi,min_eq_left hi.2,min_eq_right hi.2]

end

lemma merge_dilate (σ : Side) (x y : p.Sheet) (t) :
    merge σ (x.dilate t) (y.dilate t) = (merge σ x y).dilate t := by
  cases σ <;> simp only [merge,dilate_high,dilate_low]

/-- Join the two sources of access. -/
def badge (σ : Side) (N : ℤ) (W : p.Board) (h : p.s.Shift) (i : ℤ) : p.Sheet :=
  merge σ (corner σ N W) ((W i i).dilate (orient σ (p.burst h)))

variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Fit

variable {w : ι → ℤ} {g : ℕ → Matrix ι ι ℂ} {H : ℕ}
variable (F : Fit N C W w g H)
include F

lemma neg_weight (a : ι) : -w a ∈ Lane N :=
  ⟨neg_le_neg (F.weights a).2,neg_le.mp (F.weights a).1⟩

variable {A : Finset ι} {x : ℕ → ι → ℂ}

lemma measured (hx : ∀ n, Split.Off A (x n))
    (hm : p.s.Meter g σ A x q) :
    Access σ (mask σ A (plate W w g)) x (slide (orient σ q) (corner σ N W)) := by
  obtain ⟨y,hy,hg⟩ := hm
  refine Access.fix ((Access.plate_iff F.unit).mpr fun a => ?_) hy hx
  exact entry_corner F.grid σ (F.weights a) (F.neg_weight a) (hg.coord a)

variable {h : p.s.Shift}

lemma signal (hx : ∀ n, Split.Off A (x n))
    (q : ℝ) (hi : i ∈ Lane N) (hj : j ∈ Lane N)
    {r v} (ht : h.Test C g σ A x r v)
    (bad : ∀ a, σ.Bad i (w a) ∨ σ.Bad j (-w a) → σ.Bad r (v a)) :
    Access σ (mask σ A (plate W w g)) x ((W i j).dilate (orient σ (p.wind q + p.burst h))) := by
  obtain ⟨y,hy,hg,hb⟩ := ht
  refine Access.fix ((Access.plate_iff F.unit).mpr fun a => ?_) hy hx
  exact entry_signal F.grid q hi hj (F.weights a) (F.neg_weight a)
    (hg.coord a) (fun b => hb a (bad a b))

lemma crossed (hx : ∀ n, Split.Off A (x n))
    (q : ℝ) (hi : i ∈ Lane N) (ht : h.Sees C g σ A x i w) :
    Access σ (mask σ A (plate W w g)) x ((W i i).dilate (orient σ (p.wind q + p.burst h))) := by
  have t := toe_mem F.grid σ
  have l := F.signal hx q hi t ht.1
    (fun a b => b.resolve_right (toe_good _ (F.neg_weight a)))
  have r := F.signal hx q t hi ht.2
    (fun a b => b.resolve_left (toe_good _ (F.weights a)))
  refine (l.join r).change ?_
  rw [merge_dilate,dilate_full_eq]
  exact toe_diag F.grid σ hi

lemma access (hx : ∀ n, Split.Off A (x n))
    (hi : i ∈ Lane N) (hm : p.s.Meter g σ A x q) (ht : h.Sees C g σ A x i w) :
    Access σ (mask σ A (plate W w g)) x (slide (orient σ q) (badge σ N W h i)) := by
  rw [slide,badge,← merge_dilate,dilate_dilate]
  refine (F.measured hx hm).join ?_
  rw [wind_orient,
    show orient σ (p.burst h) + orient σ (p.wind q) = orient σ (p.wind q + p.burst h) by
      cases σ <;> simp [orient,add_comm]]
  exact F.crossed hx q hi ht

end Fit

/-! ## Held and masking -/

def copies (ι : Type) [Fintype ι] [DecidableEq ι] (x : p.Sheet) : p.Book ι :=
  multi (fun _ => x)

lemma held_copies {x y : p.Sheet} (h : Held x y) : Held (copies ι x) (copies ι y) := by
  rw [held_iff,copies,copies,multi_full_le]
  refine ⟨fun _ => h.le, ?_⟩
  unfold banded
  rw [← (full_multi _).len, ← (full_multi _).len,
    ← (restrict_multi _ _).len, ← (restrict_multi _ _).len]
  simp only [Obj.len_multi,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun _ _ => ((held_iff ..).mp h).2)

namespace Fit

variable {w : ι → ℤ} {g : ℕ → Matrix ι ι ℂ} {H : ℕ}
variable (F : Fit N C W w g H)
include F

lemma mem_plate : (plate W w g).full ∈
    Set.Icc (copies ι (slide H (W (-N) (-N)))).full (copies ι (slide (-H) (W N N))).full := by
  constructor
  · rw [plate,copies,le_turn_iff_leads F.unit,leads_multi]
    intro a b
    exact entry_corner F.grid .lower (F.weights b) (F.neg_weight b)
      (F.growth.2.entry b a)
  · rw [plate,copies,← leads_one,leads_turn_source F.unit,leads_multi]
    simp only [Pi.one_apply,one_mul]
    intro a b
    exact entry_corner F.grid .upper (F.weights a) (F.neg_weight a)
      (F.growth.1.entry b a)

lemma reframe (f : Matrix ι ι ℂ) (hf : IsUnit f) :
    Fit N C W w ((fun _ => f) * g) H where
  unit := F.unit.mono fun _ => hf.mul
  growth := ((Schedule.Bifit.const f).mul F.growth).mono (zero_add _).le
  toFrame := F.toFrame
  weights := F.weights
  left := F.left
  right := F.right

lemma maskable : Maskable (plate W w g) := by
  refine Maskable.of_interval
    (held_copies (held_wide F.toFrame H F.left F.right)) F.mem_plate fun A => ?_
  rw [reflect, full_turn_plate W w F.unit (Eventually.of_forall fun _ => signs_unit A ℂ)]
  exact (F.reframe _ (signs_unit A ℂ)).mem_plate

end Fit
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Press
