module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Affine

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII

open BSDSpec.P8.VII Polynomial
open Classical

variable {K L : Type} [Field K] [Field L]

@[simp] theorem branch_flip (θ : Branch K) : θ.point.flip = θ.point := by ext <;> simp

theorem branch_of {p : Cpt K} (h : p.y = 0) : ∃ θ : Branch K, θ.point = p :=
  ⟨⟨p.x, by rw [← p.eqn, h]; simp⟩, Cpt.ext rfl h.symm⟩

theorem flip_ne [Healthy K] {p : Cpt K} (h : p.y ≠ 0) : p.flip ≠ p := by
  intro e
  have h' : -p.y = p.y := congrArg Cpt.y e
  exact mul_ne_zero (Healthy.two_ne K) h (by linear_combination -h')

namespace Coord

section

variable (p : Cpt K)

/-- Local parameter. -/
def param : Coord K := if p.y = 0 then Y else vert p.x

@[simp] theorem param_ne : param p ≠ 0 := by unfold param; split <;> simp

@[simp] theorem atPt_param : atPt p (param p) = 0 := by
  by_cases h : p.y = 0 <;> simp [param, h]

theorem param_base (i : K →+* L) : base i (param p) = param (p.map i) := by
  by_cases h : p.y = 0 <;> simp [param, h]

theorem branch_factor (h : p.y = 0) :
    ∃ q : Coord K, vert p.x * q = Y ^ 2 ∧
      atPt p q = (derivative (quintic K)).eval p.x := by
  have hd : X - C p.x ∣ quintic K :=
    dvd_iff_isRoot.mpr (by unfold IsRoot; rw [← p.eqn, h]; simp)
  obtain ⟨u, hu⟩ := hd
  refine ⟨emb u, ?_, ?_⟩
  · rw [Y_sq, vert, ← map_mul, ← hu]
  · simp [hu, derivative_mul]

theorem slope_ne [Healthy K] (h : p.y = 0) :
    (derivative (quintic K)).eval p.x ≠ 0 :=
  (Healthy.slope (by rw [← p.eqn, h]; simp)).ne_zero

theorem divide_param [Healthy K] {g : Coord K} (hg : atPt p g = 0) :
    ∃ b, atPt p b ≠ 0 ∧ param p ∣ g * b := by
  unfold param
  split
  · rename_i h
    obtain ⟨q, hq, hq'⟩ := branch_factor p h
    have e := vert_dvd_mul p hg
    rw [h, map_zero, map_zero, add_zero] at e
    obtain ⟨u, hu⟩ := e
    refine ⟨q, by rw [hq']; exact slope_ne p h, u, ?_⟩
    apply mul_right_cancel₀ Y_ne
    linear_combination q * hu + u * hq
  · rename_i h
    refine ⟨_, ?_, vert_dvd_mul p hg⟩
    simp [← two_mul, Healthy.two_ne, h]

end

/-- The function g is regular after division by the n-th power of
the parameter, with value c there (possibly zero). -/
def Has (p : Cpt K) (g : Coord K) (n : ℕ) (c : K) : Prop :=
  ∃ a b : Coord K, atPt p b ≠ 0 ∧ g * b = param p ^ n * a ∧ atPt p a = c * atPt p b

variable {p : Cpt K} {g h : Coord K} {n m : ℕ} {c d : K}

theorem has_eval (p : Cpt K) (g : Coord K) : Has p g 0 (atPt p g) :=
  ⟨g, 1, by simp⟩

theorem has_param (p : Cpt K) : Has p (param p) 1 1 :=
  ⟨1, 1, by simp⟩

namespace Has

theorem mul (hg : Has p g n c) (hh : Has p h m d) :
    Has p (g * h) (n + m) (c * d) := by
  obtain ⟨a, b, hb, e, ha⟩ := hg
  obtain ⟨a', b', hb', e', ha'⟩ := hh
  refine ⟨a * a', b * b', by simp [hb, hb'], ?_, ?_⟩
  · rw [mul_mul_mul_comm, e, e', pow_add, mul_mul_mul_comm]
  · rw [map_mul, ha, ha', map_mul, mul_mul_mul_comm]

theorem sub (hg : Has p g n c) (hh : Has p h n d) :
    Has p (g - h) n (c - d) := by
  obtain ⟨a, b, hb, e, ha⟩ := hg
  obtain ⟨a', b', hb', e', ha'⟩ := hh
  refine ⟨a * b' - a' * b, b * b', by simp [hb, hb'], ?_, ?_⟩
  · linear_combination b' * e - b * e'
  · simp only [map_sub, map_mul, ha, ha']; ring

theorem lower (hg : Has p g n c) (hm : m < n) : Has p g m 0 := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨a, b, hb, e, _⟩ := hg
  refine ⟨param p * param p ^ l * a, b, hb, ?_, by simp⟩
  rw [e, pow_add, pow_succ]
  ring

theorem raise [Healthy K] (hg : Has p g n 0) : ∃ d, Has p g (n + 1) d := by
  obtain ⟨a, b, hb, e, ha⟩ := hg
  rw [zero_mul] at ha
  obtain ⟨b', hb', a', ha'⟩ := divide_param p ha
  have h : atPt p (b * b') ≠ 0 := by simp [hb, hb']
  refine ⟨_, a', b * b', h, ?_, (div_mul_cancel₀ _ h).symm⟩
  rw [← mul_assoc, e, pow_succ, mul_assoc, ha', mul_assoc]

theorem unique (hg : Has p g n c) (hg' : Has p g n d) : c = d := by
  obtain ⟨a, b, hb, e, ha⟩ := hg.sub hg'
  have ha' : a = 0 := by simpa using e.symm
  simpa [ha', hb, sub_eq_zero] using ha.symm

theorem bound (hg : Has p g n c) (hc : c ≠ 0) (h : Has p g m d) : m ≤ n :=
  le_of_not_gt fun hm => hc (hg.unique (h.lower hm))

theorem change (hg : Has p g n c) (i : K →+* L) :
    Has (p.map i) (base i g) n (i c) := by
  obtain ⟨a, b, hb, e, ha⟩ := hg
  refine ⟨base i a, base i b, by simp [atPt_base, hb], ?_, by simp [atPt_base, ha]⟩
  simpa [param_base] using congrArg (base i) e

theorem flip (hg : Has p g n c) :
    Has p.flip (star g) n (if p.y = 0 then (-1) ^ n * c else c) := by
  obtain ⟨a, b, hb, e, ha⟩ := hg
  have v : star g * star b = (star (param p)) ^ n * star a := by
    simpa [star_mul'] using congrArg star e
  split
  · rename_i h
    refine ⟨(-1) ^ n * star a, star b, by simpa, ?_, by simp [ha, mul_assoc]⟩
    rw [v, show star (param p) = param p.flip * (-1) by simp [param, h], mul_pow, mul_assoc]
  · rename_i h
    exact ⟨star a, star b, by simpa, by simpa [param, h] using v, by simpa⟩

end Has

variable [Healthy K]

theorem has_vert_branch (h : p.y = 0) :
    Has p (vert p.x) 2 (((derivative (quintic K)).eval p.x)⁻¹) := by
  obtain ⟨q, hq, hq'⟩ := branch_factor p h
  have hn := slope_ne p h
  exact ⟨1, q, by rwa [hq'], by simp [hq, param, h], by simp [hq', hn]⟩

theorem has_emb (p : Cpt K) (u : K[X]) (hu : u ≠ 0) :
    ∃ n c, Has p (emb u) n c ∧ c ≠ 0 := by
  induction h : u.natDegree using Nat.strong_induction_on generalizing u with
  | h n ih =>
    by_cases he : u.eval p.x = 0
    · obtain ⟨v, rfl⟩ := dvd_iff_isRoot.mpr he
      obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp hu
      rw [natDegree_mul h₁ h₂, natDegree_X_sub_C] at h
      obtain ⟨k, c, hv, hc⟩ := ih v.natDegree (by omega) v h₂ rfl
      rw [map_mul]
      by_cases hp : p.y = 0
      · exact ⟨_, _, (has_vert_branch hp).mul hv,
          mul_ne_zero (inv_ne_zero (slope_ne p hp)) hc⟩
      · have e := has_param p
        rw [param, _root_.ite_eq_right hp] at e
        exact ⟨_, _, e.mul hv, mul_ne_zero one_ne_zero hc⟩
    · exact ⟨_, _, has_eval p _, by simpa⟩

theorem has_exists (p : Cpt K) (hg : g ≠ 0) :
    ∃ n c, Has p g n c ∧ c ≠ 0 := by
  obtain ⟨m, c, h, hc⟩ := has_emb p _ (norm_ne hg)
  rw [emb_norm] at h
  by_contra! hh
  have allN (n : ℕ) : ∃ d, Has p g n d := by
    induction n with
    | zero => exact ⟨_, has_eval p _⟩
    | succ n ih =>
      obtain ⟨d, hd⟩ := ih
      rw [hh n d hd] at hd
      exact hd.raise
  obtain ⟨d, hd⟩ := allN (m + 1)
  exact (Nat.not_succ_le_self m) (h.bound hc (hd.mul (has_eval p _)))

/-- Order at a point. Used only for nonzero functions. -/
def ord (p : Cpt K) (g : Coord K) : ℕ :=
  Classical.epsilon fun n => ∃ c, Has p g n c ∧ c ≠ 0

/-- Local leading coefficient for our parameter choice. -/
def initial (p : Cpt K) (g : Coord K) : K :=
  Classical.epsilon fun c => Has p g (ord p g) c ∧ c ≠ 0

theorem ord_spec (p : Cpt K) (hg : g ≠ 0) :
    Has p g (ord p g) (initial p g) ∧ initial p g ≠ 0 :=
  Classical.epsilon_spec (Classical.epsilon_spec (has_exists p hg))

theorem has_ord (p : Cpt K) (hg : g ≠ 0) : Has p g (ord p g) (initial p g) :=
  (ord_spec p hg).1

theorem initial_ne (p : Cpt K) (hg : g ≠ 0) : initial p g ≠ 0 :=
  (ord_spec p hg).2

theorem Has.le (h : Has p g n c) (hg : g ≠ 0) : n ≤ ord p g :=
  (has_ord p hg).bound (initial_ne p hg) h

theorem has_of_le (hg : g ≠ 0) (hn : n ≤ ord p g) : ∃ c, Has p g n c := by
  rcases hn.eq_or_lt with rfl | h
  · exact ⟨_, has_ord p hg⟩
  · exact ⟨_, (has_ord p hg).lower h⟩

theorem Has.exactly (h : Has p g n c) (hc : c ≠ 0) :
    ord p g = n ∧ initial p g = c := by
  have hg : g ≠ 0 := by
    rintro rfl
    exact hc (h.unique ⟨0, 1, by simp⟩)
  have e := has_ord p hg
  have ho := le_antisymm (h.bound hc e) (h.le hg)
  subst n
  exact ⟨rfl, e.unique h⟩

theorem ord_pos (hg : g ≠ 0) : 0 < ord p g ↔ atPt p g = 0 := by
  constructor
  · intro h
    exact (has_eval p g).unique ((has_ord p hg).lower h)
  · intro h
    have e := has_eval p g
    rw [h] at e
    obtain ⟨_, hd⟩ := e.raise
    exact hd.le hg

theorem ord_mul (p : Cpt K) (hg : g ≠ 0) (hh : h ≠ 0) :
    ord p (g * h) = ord p g + ord p h :=
  (((has_ord p hg).mul (has_ord p hh)).exactly
    (mul_ne_zero (initial_ne p hg) (initial_ne p hh))).1

theorem initial_mul (p : Cpt K) (hg : g ≠ 0) (hh : h ≠ 0) :
    initial p (g * h) = initial p g * initial p h :=
  (((has_ord p hg).mul (has_ord p hh)).exactly
    (mul_ne_zero (initial_ne p hg) (initial_ne p hh))).2

theorem ord_sub (hg : g ≠ 0) (hh : h ≠ 0) (hne : g - h ≠ 0)
    (ng : n ≤ ord p g) (nh : n ≤ ord p h) :
    n ≤ ord p (g - h) := by
  obtain ⟨_, e⟩ := has_of_le hg ng
  obtain ⟨_, e'⟩ := has_of_le hh nh
  exact (e.sub e').le hne

theorem ord_base [Healthy L] (i : K →+* L) (p : Cpt K) (hg : g ≠ 0) :
    ord (p.map i) (base i g) = ord p g :=
  (((has_ord p hg).change i).exactly (by simp [initial_ne p hg])).1

theorem initial_base [Healthy L] (i : K →+* L) (p : Cpt K) (hg : g ≠ 0) :
    initial (p.map i) (base i g) = i (initial p g) :=
  (((has_ord p hg).change i).exactly (by simp [initial_ne p hg])).2

theorem ord_star (p : Cpt K) (hg : g ≠ 0) :
    ord p (star g) = ord p.flip g := by
  have e := (has_ord p.flip hg).flip
  rw [Cpt.flip_flip] at e
  exact (e.exactly (by split <;> simp [initial_ne p.flip hg])).1

theorem initial_star (θ : Branch K) (hg : g ≠ 0) :
    initial θ.point (star g) = (-1) ^ ord θ.point g * initial θ.point g := by
  have e := (has_ord θ.point hg).flip
  rw [branch_flip, _root_.ite_eq_left (show θ.point.y = 0 from rfl)] at e
  exact (e.exactly (mul_ne_zero (by simp) (initial_ne _ hg))).2

theorem initial_const (p : Cpt K) (hc : c ≠ 0) :
    initial p (emb (C c)) = c := by
  have e := has_eval p (emb (C c))
  rw [atPt_emb, eval_C] at e
  exact (e.exactly hc).2

theorem ord_vert (p : Cpt K) :
    ord p (vert p.x) = if p.y = 0 then 2 else 1 := by
  split
  · rename_i h
    exact ((has_vert_branch h).exactly (inv_ne_zero (slope_ne p h))).1
  · rename_i h
    simpa [param, h] using ((has_param p).exactly one_ne_zero).1

theorem initial_vert (θ : Branch K) (x : K) :
    initial θ.point (vert x) = if x = θ.x then symbol θ x else -symbol θ x := by
  by_cases h : x = θ.x
  · rw [_root_.ite_eq_left h, symbol, _root_.ite_eq_left h, h]
    exact ((has_vert_branch (show θ.point.y = 0 from rfl)).exactly
      (inv_ne_zero (slope_ne _ rfl))).2
  · rw [_root_.ite_eq_right h, symbol, _root_.ite_eq_right h, neg_sub]
    have e := has_eval θ.point (vert x)
    rw [atPt_vert, Branch.point_x] at e
    exact (e.exactly (sub_ne_zero.mpr (Ne.symm h))).2

theorem vert_divides (hg : g ≠ 0) (p : Cpt K)
    (h : ord p (vert p.x) ≤ ord p g)
    (h' : ord p.flip (vert p.x) ≤ ord p.flip g) : vert p.x ∣ g := by
  rw [ord_vert] at h
  rw [vert_dvd]
  have e : atPt p g = 0 := (ord_pos hg).mp (by split at h <;> omega)
  rw [atPt_eq] at e
  split at h
  · rename_i hp
    simp [hp] at e
    obtain ⟨_, a, b, hb, he, _⟩ := has_of_le hg h
    simp [atPt_eq, hp] at hb
    rw [param, _root_.ite_eq_left hp, Y_sq] at he
    refine ⟨e, ?_⟩
    simpa [e, ← p.eqn, hp, hb] using congrArg (fun u => u.im.eval p.x) he
  · rename_i hp
    have lo : 0 < ord p.flip (vert p.x) :=
      (ord_pos (vert_ne _)).mpr (by simp)
    have e' := (ord_pos hg).mp (lo.trans_le h')
    rw [atPt_eq, Cpt.flip_x, Cpt.flip_y] at e'
    have hi : g.im.eval p.x = 0 := by
      apply (mul_eq_zero.mp (show (2 * p.y) * _ = 0 from ?_)).resolve_left
        (mul_ne_zero (Healthy.two_ne K) hp)
      linear_combination e - e'
    exact ⟨by simpa [hi] using e, hi⟩

end Coord
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII
