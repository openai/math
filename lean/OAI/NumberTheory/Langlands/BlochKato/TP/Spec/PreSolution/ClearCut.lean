module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.PreSolution.Clear

/-!
# Cutting in the localized ring

Membership and cutting test on the representative sequence eventually.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.PreSolution

open Filter

variable {R C T σ : Type} [CommRing R] (s : PreSolution R C T σ)

/-- Lift pointwise subgroup predicates. -/
def lift (P : ℕ → AddSubgroup R) : AddSubgroup s.Loc where
  carrier := {x | ∀ᶠ n in atTop, s.rep x n ∈ P n}
  zero_mem' := s.rep_zero.mono fun n h => h.symm ▸ (P n).zero_mem
  add_mem' := by
    intro x y hx hy
    filter_upwards [hx,hy,s.rep_add x y] with n x y e
    rw [e]; exact (P n).add_mem x y
  neg_mem' := by
    intro x hx
    rw [← zero_sub]
    filter_upwards [hx,s.rep_sub 0 x,s.rep_zero] with n h e z
    rw [e,z,zero_sub]
    exact (P n).neg_mem h

theorem mem_lift {x : s.Loc} {P} :
    x ∈ s.lift P ↔ ∀ᶠ n in atTop, s.rep x n ∈ P n := Iff.rfl

theorem lift_mul {P Q S : ℕ → AddSubgroup R}
    (h : ∀ n x y, x ∈ P n → y ∈ Q n → x * y ∈ S (n+1))
    {x y} (hx : x ∈ s.lift P) (hy : y ∈ s.lift Q) : x*y ∈ s.lift S := by
  rw [mem_lift] at *
  apply (succ_iff _).mp
  filter_upwards [hx,hy,s.rep_mul x y] with n x y e
  rw [e]; exact h _ _ _ x y

@[expose]
def locVar (i : σ) : s.Loc := s.ofTerm (.var i)

variable [AddCommGroup C] [Lattice C] {s} {B : T → C} {E : Set (Word T)}
variable (hs : s.Valid B E)

include hs

theorem Valid.sq_loc (x : s.Loc) (h : x*x = 0) : x = 0 := by
  apply s.ext
  filter_upwards [s.rep_mul x x,(succ_iff _).mpr s.rep_zero,s.rep_zero] with n e z' z
  rw [h,z'] at e
  rw [z]
  exact hs.sq _ e.symm

theorem Valid.nz_var {i} (h : s.d * s.var i ≠ 0) : s.locVar i ≠ 0 := by
  intro e
  apply h
  obtain ⟨n,v,z⟩ := ((s.rep_term (.var i)).and s.rep_zero).exists
  rw [show s.ofTerm (.var i) = _ from e,z] at v
  have v' : s.d ^ (2^n - 1) * s.var i = 0 := v.symm
  generalize (2^n-1) = k at v'
  induction k with
  | zero => simp at v'; rw [v',mul_zero]
  | succ k ih =>
    cases k with
    | zero => simpa using v'
    | succ k =>
      apply ih
      apply hs.sq
      rw [mul_mul_mul_comm, ← pow_add,
        show k+1+(k+1) = k+(k+1+1) by omega, pow_add _ k,
        mul_assoc, ← mul_assoc (_ ^ (k+1+1)), v', zero_mul, mul_zero]

private theorem cut_term (b : ℝ) (t) :
    ∀ᶠ n in atTop, s.rep (s.ofTerm (.cut b t)) n = s.cut b (s.rep (s.ofTerm t) n) := by
  filter_upwards [s.rep_term (.cut b t), s.rep_term t] with n h1 h2
  rw [h1,h2]
  change _ * s.cut b (s.numer t) = _
  rcases lt_or_ge 0 b with hb|hb
  · exact (hs.clear_cut hb t _).symm
  · rw [hs.cut_nonpos hb, hs.cut_nonpos hb, mul_zero]

private theorem ex_cut (b : ℝ) (x : s.Loc) :
    ∃ y : s.Loc, ∀ᶠ n in atTop, s.rep y n = s.cut b (s.rep x n) := by
  obtain ⟨t,rfl⟩ := s.surj x
  exact ⟨_, cut_term hs b t⟩

def Valid.knife (hs : s.Valid B E) (b : ℝ) : s.Loc →+ s.Loc where
  toFun x := (ex_cut hs b x).choose
  map_zero' := by
    apply s.ext
    filter_upwards [(ex_cut hs b 0).choose_spec, s.rep_zero] with n h z
    rw [h,z,map_zero]
  map_add' x y := by
    apply s.ext
    filter_upwards [s.rep_add x y, (ex_cut hs b (x+y)).choose_spec,
      s.rep_add (ex_cut hs b x).choose (ex_cut hs b y).choose,
      (ex_cut hs b x).choose_spec, (ex_cut hs b y).choose_spec] with n a h e f g
    rw [h,a,map_add,e,f,g]

theorem Valid.rep_knife (b : ℝ) (x : s.Loc) :
    ∀ᶠ n in atTop, s.rep (hs.knife b x) n = s.cut b (s.rep x n) :=
  (ex_cut hs b x).choose_spec

theorem Valid.eval (t : Term T σ) :
    t.eval (fun b => hs.knife b) s.locAtom s.locVar = s.ofTerm t := by
  induction t with
  | atom => rfl
  | int => exact (s.ofTerm_int _).symm
  | var => rfl
  | add _ _ ih jh => rw [Term.eval,ih,jh,ofTerm_add]
  | mul _ _ ih jh => rw [Term.eval,ih,jh,ofTerm_mul]
  | cut b t ih =>
    rw [Term.eval,ih]
    apply s.ext
    filter_upwards [hs.rep_knife b (s.ofTerm t), cut_term hs b t] with n h g
    rw [h,g]

theorem Valid.above_iff {b : ℝ} (hb : 0 ≤ b) (x : s.Loc) :
    hs.knife b x = 0 ↔ ∀ᶠ n in atTop, s.rep x n ∈ s.above b := by
  constructor
  · intro h
    rcases hb.eq_or_lt with rfl|hb
    · exact Eventually.of_forall (fun _ => hs.above_zero _)
    filter_upwards [hs.rep_knife b x, s.rep_zero] with n e z
    rw [h,z] at e
    simpa [← e] using hs.cut_hi hb (s.rep x n)
  · intro h
    obtain ⟨t,rfl⟩ := s.surj x
    apply s.ext
    filter_upwards [hs.rep_knife b (s.ofTerm t), s.rep_zero, h, s.rep_term t] with n e z h v
    rw [e,z,v]
    rcases hb.eq_or_lt with rfl|hb
    · exact hs.cut_nonpos le_rfl _
    · exact hs.on_hi hb _ _ (v ▸ h)

theorem Valid.below_iff {b : ℝ} (hb : 0 < b) (x : s.Loc) :
    hs.knife b x = x ↔ ∀ᶠ n in atTop, s.rep x n ∈ s.below b := by
  constructor
  · intro h
    filter_upwards [hs.rep_knife b x] with n e
    rw [h] at e
    rw [e]; exact hs.cut_lo hb _
  · intro h
    obtain ⟨t,rfl⟩ := s.surj x
    apply s.ext
    filter_upwards [hs.rep_knife b (s.ofTerm t), h, s.rep_term t] with n e h v
    rw [e,v]
    exact hs.on_lo hb _ _ (v ▸ h)

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.PreSolution
