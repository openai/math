module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Slide.Choir
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Balancing costs between two children
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

namespace Slide.Mass

variable {Ω : Type} [Fintype Ω] (μ : Mass Ω)

def mean : (Ω → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ ω, μ.wt ω * f ω
  map_add' f g := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by simp [Finset.mul_sum, mul_left_comm]

lemma mean_eq (f) : μ.mean f = ∑ ω, μ.wt ω * f ω := rfl

lemma mean_const (c : ℝ) : μ.mean (fun _ => c) = c := by
  rw [mean_eq, ← Finset.sum_mul, μ.total, one_mul]

lemma mean_mono_on {f g} (h : ∀ ω, 0 < μ.wt ω → f ω ≤ g ω) : μ.mean f ≤ μ.mean g :=
  Finset.sum_le_sum fun ω _ => by
    rcases (μ.nn ω).eq_or_lt with e|e
    · simp [← e]
    · exact mul_le_mul_of_nonneg_left (h ω e) e.le

lemma mean_mono : Monotone μ.mean :=
  fun _ _ h => μ.mean_mono_on (fun ω _ => h ω)

lemma mean_affine (f) (a b : ℝ) :
    μ.mean (fun ω => a * f ω + b) = a * μ.mean f + b := by
  change μ.mean (a • f + fun _ => b) = _
  rw [map_add, map_smul, μ.mean_const, smul_eq_mul]

variable (p : Ω → Bool)

lemma hit_nn : 0 ≤ μ.hit p :=
  Finset.sum_nonneg fun ω _ => by split <;> simp [μ.nn]

lemma hit_compl : μ.hit (fun ω => !p ω) = 1 - μ.hit p := by
  rw [eq_sub_iff_add_eq, hit, hit, ← Finset.sum_add_distrib, ← μ.total]
  exact Finset.sum_congr rfl fun ω _ => by cases p ω <;> simp

lemma miss_nn : 0 ≤ 1 - μ.hit p := μ.hit_compl p ▸ μ.hit_nn _

lemma hit_pos {ω} (hw : 0 < μ.wt ω) (hp : p ω = true) : 0 < μ.hit p := by
  have h : (if p ω then μ.wt ω else 0) ≤ μ.hit p :=
    Finset.single_le_sum (f := fun i => if p i then μ.wt i else 0)
      (fun i _ => by split <;> simp [μ.nn]) (Finset.mem_univ ω)
  rw [ite_eq_left hp] at h
  exact hw.trans_le h

private lemma replace {f : Ω → ℝ} (base dest : Ω → ℝ) (c : ℝ)
    (hb : f ≤ base) (hd : ∀ ω, p ω = true → f ω ≤ dest ω + c) :
    μ.mean f ≤ μ.mean (fun ω => if p ω then dest ω else base ω) + μ.hit p * c := by
  rw [hit, mean_eq, mean_eq, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases h : p ω
  · rw [ite_eq_left h, ite_eq_left h, ← mul_add]
    exact mul_le_mul_of_nonneg_left (hd ω h) (μ.nn _)
  · rw [ite_eq_right h, ite_eq_right h, zero_mul, add_zero]
    exact mul_le_mul_of_nonneg_left (hb ω) (μ.nn _)

/-- Choose slope c. A child inherits old costs at all placements, and absorbs
final costs either where p or where not p (with stated surcharge).
Either way its expected cost is at most halfway to final expected cost.
Bounds include affine rescaling. -/
lemma balance (hp : 0 < μ.hit p) (hq : 0 < 1 - μ.hit p)
    (base dest : Ω → ℝ) :
    ∃ c : ℝ, ∀ (a b : ℝ) (f : Ω → ℝ),
      (∀ ω, f ω ≤ a * base ω + b) →
      ((∀ ω, p ω = true → f ω ≤ a * dest ω + b + (1-μ.hit p)*(a*c)) ∨
       (∀ ω, p ω = false → f ω ≤ a * dest ω + b + μ.hit p*(-(a*c)))) →
      μ.mean f ≤ a * ((μ.mean base + μ.mean dest) / 2) + b := by
  let half := (μ.mean base + μ.mean dest)/2
  let r ω := if p ω then dest ω else base ω
  let l ω := if !p ω then dest ω else base ω
  let c := (half - μ.mean r) / (μ.hit p * (1-μ.hit p))
  have hr : half = μ.mean r + μ.hit p * (1-μ.hit p) * c := by
    unfold c
    rw [mul_div_cancel₀ _ (mul_pos hp hq).ne']
    ring
  have hl : half = μ.mean l - μ.hit p * (1-μ.hit p) * c := by
    have h : r+l = base+dest := by ext ω; cases h : p ω <;> simp [l,r,h,add_comm]
    have t := congrArg μ.mean h
    rw [map_add, map_add] at t
    unfold half at *
    linarith only [hr,t]
  refine ⟨c, fun a b f hb h => ?_⟩
  change μ.mean f ≤ a * half + b
  let s ω := a * base ω + b
  let t ω := a * dest ω + b
  rcases h with h|h
  · refine (μ.replace p s t _ hb h).trans_eq ?_
    rw [show (fun ω => if p ω then t ω else s ω) = (fun ω => a * r ω + b) by
      ext ω; unfold s t r; split <;> rfl]
    rw [μ.mean_affine, hr]
    ring
  · refine (μ.replace (fun ω => !p ω) s t (μ.hit p * (-(a*c))) hb
      (fun ω hω => h ω (by simpa using hω))).trans_eq ?_
    rw [show (fun ω => if !p ω then t ω else s ω) = (fun ω => a * l ω + b) by
      ext ω; unfold s t l; split <;> rfl]
    rw [μ.mean_affine, μ.hit_compl, hl]
    ring

end Slide.Mass


namespace Slide

variable {O K I : Type} [CommRing O] [CommRing K] [Algebra O K] {s : Set I}
  [DecidableEq I] {P : Pre O K s} (q : Charge P)

def Moves : Prop :=
  ∀ {Ω} {B : Choir P Ω} (l : Lot B) (w x y), 0 < l.cost q w x →
    0 < l.cost q w y ∧
    (dist q x y = 0 ∨ dist q y x = 0 → l.log q w x ≤ l.log q w y)

variable {q} {Ω : Type} [Fintype Ω] {B : Choir P Ω} {μ : Mass Ω}

def Lot.via (l : Lot B) (A : Leg q μ) (ω) := l.log q (some ω) A.z

def Lot.dest (l : Lot B) (A : Leg q μ) (ω) := l.log q (some ω) (A.corner ω)

lemma Moves.positive (move : Moves q) (h : B.Fair q μ)
    (l : Lot B) (z) (hp : 0 < l.cost q none z) (w v) : 0 < l.cost q w v := by
  apply (move l w z v ?_).1
  cases w
  · exact hp
  · exact (l.fixed q h z hp).1 _

variable (q)

def Forks : Prop :=
  ∀ {Ω : Type} [Fintype Ω] (μ : Mass Ω) (A : Leg q μ) (B : Choir P Ω),
    B.Fair q μ →
    ∀ {p}, Active s p → A.x.val ∈ p → A.y.val ∈ p → A.z.val ∈ p →

    ∀ (l : Lot B), l.Here p → 0 < l.cost q none A.z →
    ∀ c : ℝ, ∃ (k : Lot B) (b : ℝ),
      0 < k.cost q none A.z ∧
      l.log q none A.z + b ≤ k.log q none A.z + q.width p * Real.log 2 ∧
      (∀ ω, k.via A ω ≤ l.via A ω + b) ∧
      (∀ ω, k.dest A ω ≤ l.dest A ω + b) ∧
      ((∀ ω, A.right ω = true →
          k.via A ω ≤ l.dest A ω + b + (1-μ.hit A.right)*c) ∨
       (∀ ω, A.right ω = false →
          k.via A ω ≤ l.dest A ω + b + μ.hit A.right*(-c)))

variable {q} (move : Moves q) (fork : Forks q) (A : Leg q μ)

private def Pays (B : Choir P Ω) (r : ℝ) : Prop :=
  ∀ l : Lot B, 0 < l.cost q none A.z →
    l.log q none A.z ≤ r * μ.mean (l.via A) + (1-r) * μ.mean (l.dest A)

private lemma step (f : Forks q) (μr : 0 < μ.hit A.right) (μl : 0 < 1 - μ.hit A.right)
    (h : B.Fair q μ) {r} (hr : 0 ≤ r) (hr' : r ≤ 1) (pay : Pays A B r) :
    Pays A B (r/2) := by
  intro l hl
  obtain ⟨c,balance⟩ := μ.balance A.right μr μl (l.via A) (l.dest A)
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨p,hp,x,y,z,hp'⟩ := l.here_some A.x A.y A.z

  obtain ⟨m,a,ha,e,here,hm,eq⟩ := l.amplify q hp' A.z hl he (q.width p * Real.log 2)
  obtain ⟨k,b,hk,low,via,dest,forked⟩ := f μ A B h hp x y z m here hm (a*c)
  have v ω : m.via A ω = a * l.via A ω := eq _ _
  have d ω : m.dest A ω = a * l.dest A ω := eq _ _
  simp only [v] at via
  simp only [d] at dest forked
  have end_cost := μ.mean_mono dest
  rw [μ.mean_affine] at end_cost
  rw [eq] at low
  apply le_of_mul_le_mul_left _ ha
  linarith only [pay k hk, low, e,
    mul_le_mul_of_nonneg_left end_cost (sub_nonneg.mpr hr'),
    mul_le_mul_of_nonneg_left (balance _ _ _ via forked) hr]

include fork in
private lemma pays (μr : 0 < μ.hit A.right) (μl : 0 < 1 - μ.hit A.right)
    (h : B.Fair q μ) : Pays A B 0 := by
  have pn (n : ℕ) : Pays A B ((1/2)^n) := by
    induction n with
    | zero =>
      intro l hl
      rw [pow_zero, one_mul, sub_self, zero_mul, add_zero]
      exact (l.fixed q h A.z hl).2
    | succ n ih =>
      rw [pow_succ, mul_one_div]
      exact step A fork μr μl h (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) ih
  intro l hl
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1/2 : ℝ) by norm_num) (by norm_num)
  exact ge_of_tendsto' ((t.mul_const _).add ((t.const_sub 1).mul_const _))
    (fun n => pn n l hl)

include move fork in
private lemma finish (h : B.Fair q μ) (l : Lot B) (hl : 0 < l.cost q none A.z) :
    l.log q none A.z ≤ μ.mean (l.dest A) := by
  by_cases hit : 0 < μ.hit A.right ∧ 0 < 1 - μ.hit A.right
  · simpa using pays fork A hit.1 hit.2 h l hl
  have hz := l.fixed q h A.z hl
  refine le_trans (b := μ.mean (l.via A)) hz.2 (μ.mean_mono_on ?_)
  intro ω hw
  apply (move l (some ω) A.z (A.corner ω) (hz.1 ω)).2
  unfold Leg.corner
  split

  · rename_i e
    have h0 : 1 - μ.hit A.right = 0 :=
      (μ.miss_nn A.right).eq_or_lt.elim Eq.symm (fun h => False.elim (hit ⟨μ.hit_pos _ hw e,h⟩))
    exact Or.inl (by rw [A.zy, h0, zero_mul])
  · rename_i e
    have h1 : 0 < 1 - μ.hit A.right := by
      rw [← μ.hit_compl]
      exact μ.hit_pos _ hw (by simp [e])
    have h0 : μ.hit A.right = 0 :=
      (μ.hit_nn A.right).eq_or_lt.elim Eq.symm (fun h => False.elim (hit ⟨h,h1⟩))
    exact Or.inr (by rw [A.xz, h0, zero_mul])

theorem Forks.coupling (m : Moves q) (f : Forks q) : Coupling q := by
  apply Step.coupling
  intro Ω _ μ A B h
  apply Lot.fair_extra
  intro l hl
  exact ⟨fun _ => m.positive h l _ hl _ _, finish m f A h l hl⟩

end Slide
end OAI.NumberTheory.Langlands.BlochKato.Price
