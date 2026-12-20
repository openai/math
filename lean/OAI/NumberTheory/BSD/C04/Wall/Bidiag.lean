module

public import OAI.NumberTheory.BSD.C04.Wall.GOp
public import OAI.NumberTheory.BSD.Cat.FunDefs
import Mathlib.Algebra.BigOperators.Fin

@[expose] public noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj

variable {C : Stage}

namespace OAI.NumberTheory.BSD.GOp

variable {I : Type*} [AddCommGroup I] {i j k l : I}

variable {X Y Z : I → C.Obj}

theorem Joint.eq_zero {a : GOp X Y} {b : GOp X Z} (h : Joint a b)
    (ha : i + a.deg = j) (hb : i + b.deg = k)
    {x : X i} (xa : a.run i j x = 0) (xb : b.run i k x = 0) : x = 0 := by
  suffices x ∈ a.ker i ⊓ b.ker i from by
    rw [h] at this; exact this
  rw [a.ker_eq ha, b.ker_eq hb]
  exact ⟨xa, xb⟩

theorem joint_of_eq_zero {a : GOp X Y} {b : GOp X Z}
    (h : ∀ i (x : X i), a.run i (i+a.deg) x = 0 → b.run i (i+b.deg) x = 0 → x = 0) :
    Joint a b :=
  fun i => le_bot_iff.mp (fun x hx => h i x hx.1 hx.2)

variable {a b c : GOp X X}

/-- Evaluating commuting operators (first step indices aligned, output arbitrary). -/
theorem swap_apply (h : Commute a b) (ha : i + a.deg = j) (hb : i + b.deg = k)
    (l) (x : X i) :
    a.run k l (b.run i k x) = b.run j l (a.run i j x) := by
  rw [← Hom.comp_apply, ← Hom.comp_apply, ← run_mul_right a b hb, ← run_mul_right b a ha,
    h.eq]

theorem joint_one_right (a : GOp X X) : Joint a (1 : GOp X X) := by
  apply joint_of_eq_zero
  intro i x _ h
  rw [deg_one, add_zero, run_one] at h
  exact h

theorem lex_one_right (a : GOp X X) : Lex a 1 where
  commute := .one_right _
  joint := joint_one_right _
  lift := by
    intro i j k l ha hb hl x y h
    rw [deg_one, add_zero] at hb hl
    subst k; subst l
    rw [run_one] at h
    exact ⟨y, h.symm, by rw [run_one]; rfl⟩

theorem Joint.mul_right (hab : Joint a b) (hac : Joint a c) (hc : Commute a c) :
    Joint a (b*c) := by
  apply joint_of_eq_zero
  intro i x h₁ h₂
  rw [deg_mul, ← add_assoc, run_mul_right b c rfl, Hom.comp_apply] at h₂
  refine hac.eq_zero rfl rfl h₁ (hab.eq_zero rfl rfl ?_ h₂)
  rw [swap_apply hc rfl rfl, h₁, map_zero]

theorem Lex.mul_right (hab : Lex a b) (hac : Lex a c) : Lex a (b*c) where
  commute := hab.commute.mul_right hac.commute
  joint := hab.joint.mul_right hac.joint hac.commute
  lift := by
    intro i j k l ha hb hl x y h
    rw [deg_mul, ← add_assoc] at hb hl
    rw [run_mul_right b c rfl, Hom.comp_apply] at h
    obtain ⟨z, za, zb⟩ := hab.lift (by rw [add_right_comm, ha]) hb hl h
    obtain ⟨t, ta, tc⟩ := hac.lift ha rfl rfl za.symm
    exact ⟨t, ta, by rw [run_mul_right b c rfl, Hom.comp_apply, tc, zb]⟩

theorem Joint.mul_left (hac : Joint a c) (hbc : Joint b c) (hc : Commute b c) :
    Joint (a*b) c :=
  (hac.symm.mul_right hbc.symm hc.symm).symm

theorem Lex.mul_left (hac : Lex a c) (hbc : Lex b c) : Lex (a*b) c :=
  (hac.symm.mul_right hbc.symm).symm

theorem Joint.pow_right (h : Joint a b) (hc : Commute a b) (n : ℕ) : Joint a (b ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact joint_one_right a
  | succ _ ih => rw [pow_succ]; exact ih.mul_right h hc

theorem Joint.pow_left (h : Joint a b) (hc : Commute a b) (n : ℕ) : Joint (a ^ n) b :=
  (h.symm.pow_right hc.symm n).symm

theorem Lex.pow_right (h : Lex a b) (n : ℕ) : Lex a (b ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact lex_one_right a
  | succ _ ih => rw [pow_succ]; exact ih.mul_right h

theorem Lex.pow_left (h : Lex a b) (n : ℕ) : Lex (a ^ n) b :=
  (h.symm.pow_right n).symm

end OAI.NumberTheory.BSD.GOp

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj.Hom

variable {X Y X' Y' : C.Obj} {n : ℕ}

/-- Bidiagonal map: adjacent output coordinates `b,-a` in each column. -/
def bidiag (a b : X ⟶ₒ Y) (n : ℕ) :
    C.pi (fun _ : Fin n => X) ⟶ₒ C.pi (fun _ : Fin (n+1) => Y) :=
  Hom.pi fun r =>
    (b ∘ₒ Fin.snoc (α := fun _ => C.pi (fun _ : Fin n => X) ⟶ₒ X) (eval (fun _ : Fin n => X)) 0 r) -
    (a ∘ₒ Fin.cons (α := fun _ => C.pi (fun _ : Fin n => X) ⟶ₒ X) 0 (eval (fun _ : Fin n => X)) r)

variable (a b : X ⟶ₒ Y)

theorem bidiag_apply (x : C.pi (fun _ : Fin n => X)) (r : Fin (n+1)) :
    a.bidiag b n x r = b (Fin.snoc (α := fun _ => X) x 0 r) - a (Fin.cons (α := fun _ => X) 0 x r) := by
  rw [bidiag, pi_apply, Hom.sub_apply, Hom.comp_apply, Hom.comp_apply]
  refine congrArg₂ (· - ·) (congrArg b ?_) (congrArg a ?_)
  · cases r using Fin.lastCases <;> simp
  · cases r using Fin.cases <;> simp

theorem bidiag_snoc (x : C.pi (fun _ : Fin n => X)) :
    a.bidiag b (n+1) (Fin.snoc x 0) = Fin.snoc (a.bidiag b n x) 0 := by
  funext r
  rw [bidiag_apply, Fin.cons_snoc_eq_snoc_cons]
  cases r using Fin.lastCases <;> simp [bidiag_apply]

theorem bidiag_single (k : Fin n) (x : X) :
    a.bidiag b n (single _ k x) =
      single _ k.castSucc (b x) - single _ k.succ (a x) := by
  funext r
  rw [bidiag_apply]
  apply congrArg₂ (· - ·)
  · cases r using Fin.lastCases
    · simp [Ne.symm (Fin.castSucc_ne_last k)]
    · rename_i r; rcases eq_or_ne r k with rfl | h
      · simp
      · rw [single_apply_of_ne (by simpa using h), Fin.snoc_castSucc]
        simp [h]
  · cases r using Fin.cases
    · simp [Ne.symm (Fin.succ_ne_zero k)]
    · rename_i r; rcases eq_or_ne r k with rfl | h
      · simp
      · rw [single_apply_of_ne (by simpa using h), Fin.cons_succ]
        simp [h]

theorem bidiag_natural (a' b' : X' ⟶ₒ Y') (p : X ⟶ₒ X') (q : Y ⟶ₒ Y')
    (ha : ∀ x, q (a x) = a' (p x)) (hb : ∀ x, q (b x) = b' (p x))
    (x : C.pi (fun _ : Fin n => X)) :
    a'.bidiag b' n (fun r => p (x r)) = fun r => q (a.bidiag b n x r) := by
  funext r
  rw [bidiag_apply, bidiag_apply, map_sub, ha, hb]
  refine congrArg₂ (· - ·) (congrArg b' ?_) (congrArg a' ?_)
  · cases r using Fin.lastCases <;> simp
  · cases r using Fin.cases <;> simp

end OAI.NumberTheory.ShaFiniteness.Stage.Obj.Hom

namespace OAI.NumberTheory.BSD.GOp

variable {I : Type*} [AddCommGroup I] {X : I → C.Obj}
variable {i j : I} {a b : GOp X X}

/-- Bidiagonal injectivity. -/
theorem Joint.bidiag_injective (h : Joint a b) (hc : Commute a b)
    (ha : i + a.deg = j) (hb : i + b.deg = j) (n : ℕ) :
    Function.Injective ((a.run i j).bidiag (b.run i j) n) := by
  induction n generalizing i j with
  | zero =>
    intro x y _
    funext r; exact Fin.elim0 r
  | succ n ih =>
    let k := j + a.deg
    have ha' : j + a.deg = k := rfl
    have hb' : j + b.deg = k := by rw [add_left_cancel (hb.trans ha.symm)]
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have row (r) := congrFun hx r
    simp -index only [Hom.bidiag_apply, Pi.zero_apply, sub_eq_zero] at row
    have last := (row (Fin.last (n+1))).symm
    rw [Fin.snoc_last, map_zero, Fin.cons_last] at last
    -- Shorter relation after applying a.
    let y : C.pi (fun _ : Fin n => X j) := fun r => a.run i j (x r.castSucc)
    have step : (fun r => a.run i j (x r)) = Fin.snoc y 0 := by
      funext r
      cases r using Fin.lastCases <;> simp [last, y]
    have hy := Hom.bidiag_natural (a.run i j) (b.run i j) (a.run j k) (b.run j k)
      (a.run i j) (a.run j k) (fun _ => rfl) (swap_apply hc ha hb k) x
    rw [hx, step, Hom.bidiag_snoc] at hy
    have zero : y = 0 := by
      apply ih ha' hb'
      rw [map_zero]
      funext r
      simpa -index only [Pi.zero_apply, Fin.snoc_castSucc, map_zero] using congrFun hy r.castSucc
    have ax (r) : a.run i j (x r) = 0 := by
      cases r using Fin.lastCases
      · exact last
      · exact congrFun zero _
    have zero' (r) : a.run i j (Fin.cons (α := fun _ => X i) 0 x r) = 0 := by
      cases r using Fin.cases <;> simp [ax]
    funext r
    apply h.eq_zero ha hb (ax r)
    simpa using (row r.castSucc).trans (zero' _)

open HeckeWeil.AR

/-- Length monotonicity along a pencil, including for subobjects preserved by the two
operators (at just the relevant step). -/
theorem Joint.len_mono (h : Joint a b) (hc : Commute a b)
    (ha : i + a.deg = j) (hb : i + b.deg = j)
    {U : (X i).Cut} {V : (X j).Cut}
    (h₁ : (a.run i j).map U ≤ V) (h₂ : (b.run i j).map U ≤ V) :
    len U ≤ len V := by
  by_contra! ult
  obtain ⟨n, hn⟩ := exists_lt_nsmul (sub_pos.mpr ult) (len V)
  have le : ((a.run i j).bidiag (b.run i j) n).map (Cut.pi (fun _ => U)) ≤
      Cut.pi (fun _ => V) := by
    apply Hom.map_le.mpr
    intro x hx r
    rw [eval_apply, Hom.bidiag_apply]
    apply V.sub_mem
    · apply Hom.map_le.mp h₂
      cases r using Fin.lastCases <;> simp
      exact hx _
    · apply Hom.map_le.mp h₁
      cases r using Fin.cases <;> simp
      exact hx _
  have hle := HeckeWeil.AR.len_mono le
  rw [Hom.len_map_of_injective (h.bidiag_injective hc ha hb n), Cut.len_pi, Cut.len_pi] at hle
  simp at hle
  rw [nsmul_eq_mul] at hn
  linarith

theorem Joint.vol_mono (h : Joint a b) (hc : Commute a b)
    (ha : i + a.deg = j) (hb : i + b.deg = j) :
    (X i).vol ≤ (X j).vol :=
  h.len_mono hc ha hb (U := ⊤) (V := ⊤) le_top le_top

end OAI.NumberTheory.BSD.GOp

namespace OAI.NumberTheory.BSD.GOp

variable {I : Type*} [AddCommGroup I] {X : I → C.Obj}
variable {i i' j k : I} {a b c d : GOp X X}

section Monomial

variable (a b) {n : ℕ}

/-- The r-th monomial in total degree n. -/
def monom (r : Fin (n+1)) : GOp X X := a^(n-r.val) * b^r.val

theorem deg_monom (e : a.deg = b.deg) (r : Fin (n+1)) :
    (monom a b r).deg = n • a.deg := by
  rw [monom, deg_mul, deg_pow, deg_pow, ← e, ← add_nsmul, Nat.add_sub_of_le]
  exact Nat.le_of_lt_succ r.isLt

theorem monom_last : monom a b (Fin.last n) = b^n := by simp [monom]
theorem monom_castSucc (r : Fin (n+1)) :
    monom a b r.castSucc = a * monom a b r := by
  rw [monom, monom, Fin.val_castSucc, Nat.succ_sub (Nat.le_of_lt_succ r.isLt),
    pow_succ', mul_assoc]

theorem monom_commute (ha : Commute c a) (hb : Commute c b) (r : Fin (n+1)) :
    Commute c (monom a b r) :=
  (ha.pow_right _).mul_right (hb.pow_right _)

theorem monomials_apply' (x : C.pi (fun _ : Fin (n+1) => X i)) :
    monomials a b n i j x = ∑ r, (monom a b r).run i j (x r) :=
  monomials_apply ..

theorem monomials_single (r : Fin (n+1)) (x : X i) :
    monomials a b n i j (single _ r x) = (monom a b r).run i j x := by
  rw [monomials_apply', Finset.sum_eq_single r]
  · simp
  · intro s _ h; simp [h]
  · simp

theorem monomials_succ (ha : k + a.deg = j) (x : C.pi (fun _ : Fin (n+2) => X i)) :
    monomials a b (n+1) i j x =
      a.run k j (monomials a b n i k (Fin.init x)) +
      (b^(n+1)).run i j (x (Fin.last (n+1))) := by
  rw [monomials_apply', monomials_apply', Fin.sum_univ_castSucc, monom_last, map_sum]
  simp_rw [monom_castSucc, run_mul_left a _ _ ha]
  rfl

theorem monom_adjacent (hc : Commute a b) (r : Fin n) :
    monom a b r.castSucc * b = monom a b r.succ * a := by
  rw [← (monom_commute a b (Commute.refl _) hc _).eq]
  have : n - r.val = (n - (r.val + 1)) + 1 := by omega
  rw [monom, monom, Fin.val_castSucc, Fin.val_succ, this, pow_succ' a, pow_succ b]
  simp [mul_assoc]

theorem monomials_bidiag (hc : Commute a b) (ha : i + a.deg = j) (hb : i + b.deg = j)
    (x : C.pi (fun _ : Fin n => X i)) :
    monomials a b n j k ((a.run i j).bidiag (b.run i j) n x) = 0 := by
  rw [← sum_single x, map_sum, map_sum]
  apply Finset.sum_eq_zero
  intro r _
  rw [Hom.bidiag_single, map_sub, monomials_single, monomials_single,
    ← Hom.comp_apply, ← run_mul_right _ b hb, monom_adjacent a b hc,
    run_mul_right _ a ha, Hom.comp_apply, sub_self]

end Monomial

private theorem reassemble {Y : C.Obj} {n : ℕ} (x : C.pi (fun _ : Fin (n+2) => Y))
    (u : Y) :
    let r := Fin.last n
    (show C.pi (fun _ : Fin (n+2) => Y) from Fin.snoc
      ((show C.pi (fun _ : Fin (n+1) => Y) from Fin.init x) - single (fun _ => Y) r u) 0) +
      (single (fun _ => Y) r.castSucc u - single (fun _ => Y) r.succ (-x (Fin.last (n+1)))) = x := by
  intro r
  rw [map_neg, show r.succ = Fin.last (n+1) from rfl]
  funext k
  simp -index only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
  cases k using Fin.lastCases
  · simp [Ne.symm (Fin.castSucc_ne_last r)]
  · rename_i k
    rw [Fin.snoc_castSucc, Pi.sub_apply, Fin.init]
    rcases eq_or_ne k r with rfl | h
    · simp [Fin.castSucc_ne_last]
    · simp [h, Fin.castSucc_ne_last]

theorem Lex.exists_bidiag (h : Lex a b) (ha : i + a.deg = j) (hb : i + b.deg = j)
    {n : ℕ} (hk : j + n • a.deg = k)
    {x : C.pi (fun _ : Fin (n+1) => X j)} (hx : monomials a b n j k x = 0) :
    ∃ y, (a.run i j).bidiag (b.run i j) n y = x := by
  induction n generalizing k with
  | zero =>
    rw [zero_nsmul, add_zero] at hk
    subst k
    rw [monomials_apply', Fin.sum_univ_one] at hx
    refine ⟨0, ?_⟩
    rw [map_zero]
    funext r
    rw [show r = 0 by omega]
    change 0 = x _
    simpa [monom] using hx.symm
  | succ n ih =>
    let k' := j + n • a.deg
    have ha' : k' + a.deg = k := by rw [← hk, succ_nsmul, ← add_assoc]
    have e : b.deg = a.deg := add_left_cancel (hb.trans ha.symm)
    -- Peel off last syzygy: the relation reads
    -- a * (shorter monomial row applied to init x) + b^(n+1) * x_last = 0.
    rw [monomials_succ a b ha'] at hx
    obtain ⟨z, za, zb⟩ := (h.pow_right (n+1)).lift ha
      (show i + (b^(n+1)).deg = k' by rw [deg_pow, e, succ_nsmul', ← add_assoc, ha])
      (show j + (b^(n+1)).deg = k by rw [deg_pow, e, hk])
      (show (b^(n+1)).run j k (-x (Fin.last (n+1))) =
          a.run k' k (monomials a b n j k' (Fin.init x)) by
        rw [map_neg, ← eq_neg_iff_add_eq_zero.mpr hx])
    -- So x_last = -a z, and subtracting the last syzygy leaves
    -- a relation on the shorter row (no cancellation hypothesis).
    have hsmall :
        monomials a b n j k' (
          (show C.pi (fun _ : Fin (n+1) => X j) from Fin.init x) - single (fun _ => X j) (Fin.last n) (b.run i j z)) = 0 := by
      rw [map_sub, monomials_single, monom_last, ← Hom.comp_apply, ← run_mul_right _ b hb,
        ← pow_succ, zb, sub_self]
    obtain ⟨y, hy⟩ := ih rfl hsmall
    refine ⟨(show C.pi (fun _ : Fin (n+1) => X i) from Fin.snoc y 0) +
      single (fun _ => X i) (Fin.last n) z, ?_⟩
    rw [map_add, Hom.bidiag_snoc, Hom.bidiag_single, hy, za]
    exact reassemble x _

/-- All pencil monomial syzygies generated uniquely by adjacent relations.
No monicity hypothesis on an individual pencil member. -/
theorem Lex.lexact_monomials (h : Lex a b) (ha : i + a.deg = j) (hb : i + b.deg = j)
    {n : ℕ} (hk : j + n • a.deg = k) :
    ((a.run i j).bidiag (b.run i j) n).LExact (monomials a b n j k) := by
  refine ⟨h.joint.bidiag_injective h.commute ha hb n, ?_⟩
  apply Cut.ext
  intro x
  rw [Hom.mem_range, Hom.mem_ker]
  refine ⟨?_, h.exists_bidiag ha hb hk⟩
  rintro ⟨y, rfl⟩
  exact monomials_bidiag a b h.commute ha hb y

open HeckeWeil.AR

theorem Lex.len_ker_monomials (h : Lex a b) (ha : i + a.deg = j) (hb : i + b.deg = j)
    {n : ℕ} (hk : j + n • a.deg = k) :
    len (monomials a b n j k).ker = n * (X i).vol := by
  obtain ⟨inj, ex⟩ := h.lexact_monomials ha hb hk
  unfold Hom.Exact at ex
  rw [← ex, ← Hom.map_top, Hom.len_map_of_injective inj, len_top, vol_pi]
  simp

theorem Lex.len_range_monomials (h : Lex a b) (ha : i + a.deg = j) (hb : i + b.deg = j)
    {n : ℕ} (hk : j + n • a.deg = k) :
    len (monomials a b n j k).range = ((n : ℝ)+1) * (X j).vol - n * (X i).vol := by
  have H := (monomials a b n j k).rank ⊤
  rw [top_inf_eq, Hom.map_top, h.len_ker_monomials ha hb hk, len_top, vol_pi] at H
  rw [eq_sub_iff_add_eq, H]
  simp

theorem Lex.monomials_injective [C.Strict] (h : Lex a b)
    (ha : i + a.deg = j) (hb : i + b.deg = j)
    {n : ℕ} (hk : j + n • a.deg = k) (hz : (X i).vol = 0) :
    Function.Injective (monomials a b n j k) := by
  apply Hom.ker_eq_bot.mp
  by_contra hne
  have H := HeckeWeil.AR.Strict.strictMono_len (bot_lt_iff_ne_bot.mpr hne)
  rw [Cut.len_bot, h.len_ker_monomials ha hb hk, hz, mul_zero] at H
  exact (lt_irrefl _ H)

theorem Lex.monomials_surjective [C.Strict] (h : Lex a b)
    (ha : i + a.deg = j) (hb : i + b.deg = j)
    {n : ℕ} (hk : j + n • a.deg = k)
    (hv : (X k).vol ≤ ((n : ℝ)+1) * (X j).vol - n * (X i).vol) :
    Function.Surjective (monomials a b n j k) := by
  apply Hom.range_eq_top.mp
  by_contra hne
  have H := HeckeWeil.AR.Strict.strictMono_len (lt_top_iff_ne_top.mpr hne)
  rw [len_top, h.len_range_monomials ha hb hk] at H
  exact H.not_ge hv

theorem monomials_commute (ha : Commute c a) (hb : Commute c b)
    (e : a.deg = b.deg)
    {n : ℕ} (hj : i + n • a.deg = j) (hi' : i + c.deg = i') (k)
    (x : C.pi (fun _ : Fin (n+1) => X i)) :
    c.run j k (monomials a b n i j x) =
      monomials a b n i' k (fun r => c.run i i' (x r)) := by
  rw [monomials_apply', monomials_apply', map_sum]
  exact Finset.sum_congr rfl fun r _ =>
    swap_apply (monom_commute a b ha hb r) hi' (by rwa [deg_monom a b e]) k _

theorem monomials_commute_range (ha : Commute c a) (hb : Commute c b)
    (e : a.deg = b.deg)
    {n : ℕ} (hj : i + n • a.deg = j) (hi' : i + c.deg = i') (k) :
    (c.run j k).map (monomials a b n i j).range ≤ (monomials a b n i' k).range := by
  apply Hom.map_le.mpr
  intro x hx
  obtain ⟨y, rfl⟩ := Hom.mem_range.mp hx
  exact Hom.mem_range.mpr ⟨_, (monomials_commute ha hb e hj hi' k y).symm⟩

/-- Mixed difference inequality for two commuting pencils. -/
theorem Lex.mixed (h : Lex a b) (h' : Lex c d)
    (hac : Commute a c) (had : Commute a d) (hbc : Commute b c) (hbd : Commute b d)
    (hab : a.deg = b.deg) (hcd : c.deg = d.deg) (i) :
    (X (i+a.deg)).vol + (X (i+c.deg)).vol ≤
      (X i).vol + (X (i+a.deg+c.deg)).vol := by
  let j := i+a.deg
  let i' := i+c.deg
  let j' := j+c.deg
  change (X j).vol + (X i').vol ≤ (X i).vol + (X j').vol
  by_contra! hlt
  obtain ⟨n, hn⟩ := exists_lt_nsmul (sub_pos.mpr hlt) ((X j').vol - (X j).vol)
  let k := j + n • a.deg
  have H := h'.joint.len_mono h'.commute (i := k) rfl (by rw [hcd])
    (monomials_commute_range hac.symm hbc.symm hab (i := j) (i' := j') (n := n) rfl rfl _)
    (monomials_commute_range had.symm hbd.symm hab rfl (by rw [← hcd]) _)
  rw [h.len_range_monomials (i := i) rfl (by rw [← hab]) rfl,
      h.len_range_monomials (i := i') (add_right_comm ..)
        (by rw [← hab]; exact add_right_comm ..) (add_right_comm ..)] at H
  rw [nsmul_eq_mul] at hn
  linarith

end OAI.NumberTheory.BSD.GOp
