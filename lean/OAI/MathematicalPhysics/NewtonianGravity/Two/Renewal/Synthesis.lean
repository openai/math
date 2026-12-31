module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Toolkit
public import OAI.MathematicalPhysics.NewtonianGravity.Bound
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Ops
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Calculus

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal

local infixr:65 " ⋆ " => Equiv.trans

namespace Synth

variable {d : ℕ}

section Identities

variable (i j : Fin d)

-- Abbreviations for elementary phase space maps.
abbrev L (t : ℝ) := (Gen.qs i).equiv t
abbrev M (t : ℝ) := (Gen.mix i j).equiv t
abbrev T (t : ℝ) := (Gen.q i).equiv t
abbrev C (t : ℝ) := (Gen.qc i).equiv t

abbrev R (t : ℝ) := (Word.turn i t).equiv
abbrev U (t : ℝ) := (Word.mixQP i j t).equiv

/-! ## Quarter turns -/

theorem R_eq (a : ℝ) : R i a =
    (Gen.ps i).equiv a ⋆ L i a⁻¹ ⋆ (Gen.ps i).equiv a := Equiv.ext fun _ => rfl

theorem R_symm : (R i 1).symm = R i (-1) := by
  rw [R_eq, R_eq, inv_neg, inv_one]
  exact Equiv.ext fun _ => rfl

theorem U_eq (a : ℝ) : U i j a = R j 1 ⋆ M i j a ⋆ R j (-1) := by
  rw [← R_symm, U, Word.mixQP, Word.conjugate, Word.equiv_append, Word.equiv_append,
    Word.equiv_rev, Equiv.trans_assoc]
  rfl

private lemma turn_conj {w v : Word d} {s : ℝ → ℝ} {k k' : ℝ × ℝ → ℝ}
    (hw : Word.OnPair i w (fun z => (z.1, z.2 - s z.1)) k)
    (hv : Word.OnPair i v (fun z => (z.1 + s z.2, z.2)) k') :
    v.equiv = R i 1 ⋆ w.equiv ⋆ R i (-1) := by
  have hh := (Word.onPair_turn i one_ne_zero).append
    (hw.append (Word.onPair_turn i (neg_ne_zero.mpr one_ne_zero)))
  rw [R, R, ← Word.equiv_append, ← Word.equiv_append]
  refine Equiv.ext fun z => pcPair_ext fun j => ?_
  simp only [Word.coe_equiv]
  by_cases he : j = i
  · rw [he, hh.here, hv.here]
    simp only [inv_neg, inv_one, one_mul, neg_one_mul, sub_eq_add_neg, neg_add, neg_neg]
  · rw [hh.there he, hv.there he]

theorem ps_eq (t : ℝ) : (Gen.ps i).equiv t = R i 1 ⋆ L i t ⋆ R i (-1) :=
  turn_conj i (s := fun x => t * x) (Word.onPair_qs i t) (Word.onPair_ps i t)

theorem p_eq (t : ℝ) : (Gen.p i).equiv t = R i 1 ⋆ T i t ⋆ R i (-1) :=
  turn_conj i (s := fun _ => t) (Word.onPair_q i t) (Word.onPair_p i t)

theorem pc_eq (t : ℝ) : (Gen.pc i).equiv t = R i 1 ⋆ C i t ⋆ R i (-1) :=
  turn_conj i (s := fun x => t * x ^ 2) (Word.onPair_qc i t) (Word.onPair_pc i t)

theorem M_diag (t : ℝ) : M i i t = L i t ⋆ L i t := by
  rw [L, ← Gen.equiv_add]
  refine Equiv.ext fun z => ?_
  simp only [M, Gen.coe_equiv, Gen.step, Gen.X, neg_add, smul_add, add_smul]

/-! ## Polarization -/

private def Pair (f : PC d ≃ PC d) (F G : ℝ → ℝ → ℝ) : Prop :=
  ∀ z, f z = (z.1, z.2 - (Pi.single i (F (z.1 i) (z.1 j)) + Pi.single j (G (z.1 i) (z.1 j))))

variable {i j}
variable {f g : PC d ≃ PC d} {F G F' G' : ℝ → ℝ → ℝ}

private lemma Pair.eq (h : Pair i j f F G) (h' : Pair i j g F' G')
    (hF : ∀ x y, F x y = F' x y) (hG : ∀ x y, G x y = G' x y) : f = g :=
  Equiv.ext fun z => by rw [h, h', hF, hG]

private lemma Pair.trans (h : Pair i j f F G) (h' : Pair i j g F' G') :
    Pair i j (f ⋆ g) (fun x y => F x y + F' x y) (fun x y => G x y + G' x y) := by
  intro z
  rw [Equiv.trans_apply, h', h]
  simp only [sub_sub, Pi.single_add]
  rw [add_add_add_comm]

private lemma Pair.swap (h : Pair i j f F G) :
    Pair j i f (fun x y => G y x) (fun x y => F y x) := by
  intro z
  rw [h, add_comm]

private lemma Pair.conj (h : Pair i j f F G) (ne : i ≠ j) (a : ℝ) :
    Pair i j (U i j a ⋆ f ⋆ U i j (-a))
      (fun x y => F x (y + a * x) + a * G x (y + a * x))
      (fun x y => G x (y + a * x)) := by
  intro z
  simp only [Equiv.trans_apply, U, Word.coe_equiv, Word.act_mixQP ne]
  rw [h]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne ne,
    Pi.single_eq_of_ne ne.symm, add_zero, sub_zero, neg_mul, Pi.single_neg,
    add_neg_cancel_right]
  rw [zero_add, mul_sub, Pi.single_sub, Pi.single_add]
  congr 1
  abel

private lemma pair_M (i j : Fin d) (t : ℝ) :
    Pair i j (M i j t) (fun _ y => t * y) (fun x _ => t * x) :=
  Gen.step_mix i j t

private lemma pair_axis (g : Gen d) (s : ℝ → ℝ)
    (hg : ∀ z, g.X z = -(s (z.1 i) • eP i)) (j : Fin d) (t : ℝ) :
    Pair i j (g.equiv t) (fun x _ => t * s x) (fun _ _ => 0) := by
  rintro ⟨q, p⟩
  simp only [Gen.coe_equiv, Gen.step, hg, smul_neg, eP, Prod.smul_mk,
    ← Pi.single_smul, smul_eq_mul, mul_one, smul_zero, Prod.neg_mk, neg_zero,
    Prod.mk_add_mk, add_zero, Pi.single_zero, sub_eq_add_neg]

private lemma pair_L (i j : Fin d) (t : ℝ) :
    Pair i j (L i t) (fun x _ => t * x) (fun _ _ => 0) :=
  pair_axis (.qs i) id (fun _ => rfl) j t

private lemma pair_T (i j : Fin d) (t : ℝ) :
    Pair i j (T i t) (fun _ _ => t) (fun _ _ => 0) := by
  simpa only [mul_one] using
    pair_axis (i := i) (.q i) (fun _ => 1) (fun _ => by rw [one_smul]; rfl) j t

private lemma pair_C (i j : Fin d) (t : ℝ) :
    Pair i j (C i t) (fun x _ => t * x ^ 2) (fun _ _ => 0) :=
  pair_axis (.qc i) (· ^ 2) (fun _ => rfl) j t

variable (ne : i ≠ j)
include ne

/-- Bracket-type formulas in the linear subsystem.
From scale a and scale b we get the smaller scale 2ab. -/
theorem L_double (a b : ℝ) :
    L i (2 * a * b) = (U i j a ⋆ M i j b ⋆ U i j (-a)) ⋆ M i j (-b) :=
  (pair_L i j _).eq
    (((pair_M i j b).conj ne a).trans (pair_M i j (-b)))
    (fun _ _ => by ring) (fun _ _ => by ring)

theorem M_double (a b : ℝ) :
    M i j (2 * a * b) =
      (U i j a ⋆ L j b ⋆ U i j (-a)) ⋆ (U i j (-a) ⋆ L j (-b) ⋆ U i j a) := by
  have h := (pair_M i j (2 * a * b)).eq
    (((pair_L j i b).swap.conj ne a).trans ((pair_L j i (-b)).swap.conj ne (-a)))
    (fun _ _ => by ring) (fun _ _ => by ring)
  rwa [neg_neg] at h

theorem T_eq (a : ℝ) :
    T i a = (U i j a ⋆ T j 1 ⋆ U i j (-a)) ⋆ T j (-1) :=
  (pair_T i j _).eq
    (((pair_T j i 1).swap.conj ne a).trans (pair_T j i (-1)).swap)
    (fun _ _ => by ring) (fun _ _ => by ring)

/-- Second difference giving a mixed cubic. -/
def mixed (i j : Fin d) (t : ℝ) : PC d ≃ PC d :=
  (U i j 1 ⋆ C j t ⋆ U i j (-1)) ⋆
  (U i j (-1) ⋆ C j t ⋆ U i j (- -1)) ⋆
  C j (-2 * t)

omit ne in
private lemma Pair.congr (h : Pair i j f F G) (hF : ∀ x y, F x y = F' x y)
    (hG : ∀ x y, G x y = G' x y) : Pair i j f F' G' := by
  intro z
  rw [h, hF, hG]

private lemma pair_mixed (t : ℝ) :
    Pair i j (mixed i j t) (fun x y => 4 * t * (x * y)) (fun x _ => 2 * t * x ^ 2) :=
  (((pair_C j i t).swap.conj ne 1).trans
    (((pair_C j i t).swap.conj ne (-1)).trans (pair_C j i (-2 * t)).swap)).congr
    (fun _ _ => by ring) (fun _ _ => by ring)

theorem C_three (a : ℝ) :
    C i (3 * a) = (U i j a ⋆ mixed i j (1 / 2) ⋆ U i j (-a)) ⋆ mixed i j (-(1 / 2)) :=
  (pair_C i j _).eq
    (((pair_mixed ne (1 / 2)).conj ne a).trans (pair_mixed ne (-(1 / 2))))
    (fun _ _ => by ring) (fun _ _ => by ring)

end Identities

/-! ## Budgeting for recursive linear synthesis

`Amplifies f a` permits amplification by a factor of `exp a`, for any input jet.
We budget the cost of a word, the peak amplification (over all prefixes)
and the endpoint amplification.
-/

private def Amplifies (f : PC d ≃ PC d) (a : ℝ) : Prop :=
  ∀ ⦃k z g B⦄, CBound k g (z : PC d) B →
    CBound k (fun x => f (g x)) z (Real.exp a * B)

variable {f g : PC d ≃ PC d} {a b p q c e : ℝ}

private lemma Amplifies.id : Amplifies (.refl (PC d)) 0 := by
  intro _ _ _ _ h; rw [Real.exp_zero, one_mul]; exact h

private lemma Amplifies.mono (h : Amplifies f a) (hab : a ≤ b) : Amplifies f b :=
  fun _ _ _ _ h₀ => (h h₀).mono
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hab) h₀.nonneg)

private lemma Amplifies.trans (h : Amplifies f a) (h' : Amplifies g b) :
    Amplifies (f ⋆ g) (a + b) := by
  intro _ _ _ _ h₀
  rw [add_comm, Real.exp_add, mul_assoc]
  exact h' (h h₀)

private def Can (f : PC d ≃ PC d) (cost peak amp : ℝ) : Prop :=
  Amplifies f amp ∧ ∃ l : List (Tick d),
    (l.length : ℝ) ≤ cost ∧ run Tick.equiv l = f ∧
      ∀ l' : List (Tick d), l' <+: l → Amplifies (run Tick.equiv l') peak

private lemma Can.mono {a' : ℝ} (h : Can f c p a) (hc : c ≤ e) (hp : p ≤ q)
    (ha : a ≤ a') : Can f e q a' := by
  rcases h with ⟨ha₀, l, hc₀, hf, hp₀⟩
  exact ⟨ha₀.mono ha, l, hc₀.trans hc, hf, fun _ hv => (hp₀ _ hv).mono hp⟩

private lemma Can.setAmp (h : Can f c p a) (ha : Amplifies f b) :
    Can f c p b := ⟨ha, h.2⟩

lemma split_prefix {α : Type*} {l m s : List α} (h : s <+: l ++ m) :
    s <+: l ∨ ∃ r, r <+: m ∧ s = l ++ r := by
  obtain ⟨_, h⟩ := h
  rcases List.append_eq_append_iff.mp h with ⟨_, rfl, -⟩ | ⟨r, rfl, rfl⟩
  · exact .inl (List.prefix_append ..)
  · exact .inr ⟨r, List.prefix_append .., rfl⟩

private lemma Can.trans (h : Can f c p a) (h' : Can g e q b) :
    Can (f ⋆ g) (c + e) (max p (a + q)) (a + b) := by
  rcases h with ⟨ha, l, hc, hf, hp⟩
  rcases h' with ⟨hb, m, he, hg, hq⟩
  refine ⟨ha.trans hb, l ++ m, ?_, by rw [run_append, hf, hg], ?_⟩
  · rw [List.length_append, Nat.cast_add]
    exact add_le_add hc he
  · intro s hs
    rcases split_prefix hs with hs | ⟨r, hr, rfl⟩
    · exact (hp s hs).mono (le_max_left ..)
    · rw [run_append, hf]
      exact (ha.trans (hq r hr)).mono (le_max_right ..)

private lemma Can.id : Can (.refl (PC d)) 0 0 0 := by
  refine ⟨.id, [], by simp, rfl, fun l hl => ?_⟩
  rw [List.prefix_nil.mp hl]
  exact .id

private lemma Can.tick (x : Tick d) (ha : Amplifies x.equiv a) (h0 : 0 ≤ a) :
    Can x.equiv 1 a a := by
  refine ⟨ha, [x], by simp, Equiv.ext fun _ => rfl, fun l hl => ?_⟩
  cases l with
  | nil => exact Amplifies.id.mono h0
  | cons =>
    rw [List.cons_prefix_cons, List.prefix_nil] at hl
    rcases hl with ⟨rfl, rfl⟩
    rw [run_cons, run_nil, Equiv.trans_refl]
    exact ha

/-! ### Elementary amplifications -/

section Axis

variable {k : ℕ} {z : PC d} {s : PC d → ℝ} {B : ℝ}

private lemma singleAxis (i : Fin d) (h : CBound k s z B) :
    CBound k (fun x => s x • (Pi.single i 1 : Rn d)) z B := by
  apply CBound.pi h.nonneg
  intro j
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases he : j = i
  · simp only [he, Pi.single_eq_same, mul_one]
    exact h
  · simp only [Pi.single_eq_of_ne he, mul_zero]
    exact CBound.zero.mono h.nonneg

private lemma singleQ (i : Fin d) (h : CBound k s z B) :
    CBound k (fun x => s x • eQ i) z B := by
  simp only [eQ, Prod.smul_mk, smul_zero]
  exact ((singleAxis i h).prodMk CBound.zero).mono (max_le le_rfl h.nonneg)

private lemma singleP (i : Fin d) (h : CBound k s z B) :
    CBound k (fun x => s x • eP i) z B := by
  simp only [eP, Prod.smul_mk, smul_zero]
  exact (CBound.zero.prodMk (singleAxis i h)).mono (max_le h.nonneg le_rfl)

end Axis

private inductive Linear : Gen d → Prop
  | qs (i) : Linear (.qs i)
  | ps (i) : Linear (.ps i)
  | mix (i j) : Linear (.mix i j)

private lemma Linear.amp {g : Gen d} (hg : Linear g) (t : ℝ) :
    Amplifies (g.equiv t) (2 * |t|) := by
  intro k z f B h
  have hX : CBound k (fun x => g.X (f x)) z (B + B) := by
    have hb : B ≤ B + B := le_add_of_nonneg_right h.nonneg
    cases hg with
    | qs i => exact (singleP i (h.fst.apply i)).neg.mono hb
    | ps i => exact (singleQ i (h.snd.apply i)).mono hb
    | mix i j =>
      exact ((singleP j (h.fst.apply i)).add (singleP i (h.fst.apply j))).neg
  refine (h.add (hX.const_smul t)).mono ?_
  rw [← two_mul, ← mul_assoc, mul_comm |t|, ← one_add_mul, add_comm (1 : ℝ)]
  exact mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) h.nonneg

private lemma Linear.bit {g : Gen d} (hg : Linear g) {t : ℝ} (ht : |t| = 1 / 4) :
    Can (g.equiv t) 1 (1 / 2) (1 / 2) := by
  have ha := hg.amp t
  rw [ht, show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num] at ha
  rcases (abs_eq (show (0 : ℝ) ≤ 1 / 4 by norm_num)).mp ht with rfl | rfl
  · exact Can.tick ⟨g, true⟩ ha (by norm_num)
  · exact Can.tick ⟨g, false⟩ ha (by norm_num)

private lemma Linear.half {g : Gen d} (hg : Linear g) {t : ℝ} (ht : |t| = 1 / 2) :
    Can (g.equiv t) 2 1 1 := by
  rw [← add_halves t, Gen.equiv_add]
  have h := hg.bit (show |t / 2| = 1 / 4 by rw [abs_div, ht]; norm_num)
  exact (h.trans h).mono (by norm_num) (by norm_num) (by norm_num)

private lemma Linear.unit {g : Gen d} (hg : Linear g) {t : ℝ} (ht : |t| = 1) :
    Can (g.equiv t) 4 2 2 := by
  rw [← add_halves t, Gen.equiv_add]
  have h := hg.half (show |t / 2| = 1 / 2 by rw [abs_div, ht]; norm_num)
  exact (h.trans h).mono (by norm_num) (by norm_num) (by norm_num)

private lemma R_amp (i : Fin d) {t : ℝ} (ht : |t| = 1) :
    Amplifies (R i t) 0 := by
  intro k z g B h
  rw [Real.exp_zero, one_mul]
  let f := fun x => (R i t) (g x)
  have pair (j : Fin d) :
      CBound k (fun x => pcPair j (f x)) z B := by
    have hrot := Word.onPair_turn i (a := t) (fun h => by rw [h, abs_zero] at ht; exact zero_ne_one ht)
    simp only [f, R, Word.coe_equiv]
    by_cases e : j = i
    · subst j
      simp only [hrot.here]
      exact (((h.snd.apply i).const_smul t).prodMk ((h.fst.apply i).const_smul t⁻¹).neg).mono (by
        rw [abs_inv, ht, inv_one, one_mul, max_self])
    · simp only [hrot.there e]
      exact ((h.fst.apply j).prodMk (h.snd.apply j)).mono (max_le le_rfl le_rfl)
  have hf : CBound k (fun x => (f x).1) z B :=
    CBound.pi h.nonneg (fun j => (pair j).fst)
  have hg : CBound k (fun x => (f x).2) z B :=
    CBound.pi h.nonneg (fun j => (pair j).snd)
  exact (hf.prodMk hg).mono (max_le le_rfl le_rfl)

private lemma R_can (i : Fin d) {t : ℝ} (ht : |t| = 1) :
    Can (R i t) 12 6 0 := by
  suffices h : Can (R i t) 12 6 6 from h.setAmp (R_amp i ht)
  rw [R_eq]
  have h := (Linear.ps i).unit ht
  have h' := (Linear.qs i).unit (show |t⁻¹| = 1 by rw [abs_inv, ht, inv_one])
  exact (h.trans (h'.trans h)).mono (by norm_num) (by norm_num) (by norm_num)

private lemma Can.triple {h : PC d ≃ PC d} (ha : 0 ≤ a)
    (hf : Can f c p a) (hg : Can g c p a) (hh : Can h c p a) :
    Can (f ⋆ g ⋆ h) (3 * c) (2 * a + p) (3 * a) := by
  have k := hf.trans (hg.trans hh)
  rw [max_eq_right (le_add_of_nonneg_left (a := p) ha),
      ← add_assoc a a, max_eq_right (le_add_of_nonneg_left (add_nonneg ha ha))] at k
  have three_mul (x : ℝ) : 3 * x = x + x + x := by ring
  simpa only [three_mul, two_mul, ← add_assoc] using k

private lemma Can.blocks (ha : 0 ≤ a)
    (hf : Can f (3 * c) (2 * a + p) (3 * a)) (hg : Can g (3 * c) (2 * a + p) (3 * a)) :
    Can (f ⋆ g) (6 * c) (5 * a + p) (6 * a) := by
  have k := hf.trans hg
  rw [max_eq_right (le_add_of_nonneg_left (by positivity))] at k
  exact k.mono (le_of_eq (by ring)) (le_of_eq (by ring)) (le_of_eq (by ring))

private inductive Root : Gen d → Prop
  | L (i) : Root (.qs i)
  | M {i j} (ne : i ≠ j) : Root (.mix i j)

private lemma Root.linear {g : Gen d} (h : Root g) : Linear g := by
  cases h <;> constructor

private lemma Can.turn {i j : Fin d} {t : ℝ}
    (h : Can (M i j t) c p a) (hp : 6 ≤ p) (hap : a + 6 ≤ p) :
    Can (U i j t) (c + 24) p a := by
  have k := (R_can j abs_one).trans (h.trans (R_can j (t := -1) (by norm_num)))
  rw [← U_eq, max_eq_left hap, zero_add, max_eq_right hp, add_zero, zero_add] at k
  exact k.mono (le_of_eq (by ring)) le_rfl le_rfl

private def Both (d : ℕ) (r c p a : ℝ) : Prop :=
  ∀ ⦃g : Gen d⦄, Root g → ∀ ⦃t⦄, |t| = r → Can (g.equiv t) c p a

private lemma Both.mono {r : ℝ} (h : Both d r c p a)
    (hc : c ≤ e) (hp : p ≤ q) (ha : a ≤ b) : Both d r e q b :=
  fun _ hg _ ht => (h hg ht).mono hc hp ha

/-- Implement the scale multiplication, accounting also for conjugating quarter turns. -/
private lemma double (hd : 2 ≤ d) {r s : ℝ}
    (ha : 0 ≤ a) (hp : a + 6 ≤ p) (hc : 0 ≤ c)
    (hr : 0 < r)
    (h₁ : Both d r c p a) (h₂ : Both d s c p a) :
    Both d (2 * r * s) (6 * (c + 24)) (5 * a + p) (6 * a) := by
  intro g hg t ht
  let u := t / (2 * r)
  have hr' : 0 < 2 * r := by positivity
  have hu : |u| = s := by rw [abs_div, abs_of_pos hr', ht, mul_div_cancel_left₀ _ hr'.ne']
  rw [← show 2 * r * u = t from mul_div_cancel₀ _ hr'.ne']
  have hU {i j : Fin d} (ne : i ≠ j) (v : ℝ) (hv : |v| = r) :=
    (h₁ (.M ne) hv).turn ((le_add_of_nonneg_left ha).trans hp) hp
  replace h₂ := h₂.mono (show c ≤ c + 24 from le_add_of_nonneg_right (by norm_num))
    le_rfl le_rfl
  have rp := abs_of_pos hr
  have rn : |-r| = r := (abs_neg _).trans rp
  have un : |-u| = s := (abs_neg _).trans hu
  cases hg with
  | L i =>
    have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
    obtain ⟨j, ne⟩ := exists_ne i
    change Can (L _ _) _ _ _
    rw [L_double ne.symm]
    refine Can.blocks ha (Can.triple ha (hU ne.symm r rp) (h₂ (.M ne.symm) hu)
      (hU ne.symm (-r) rn)) ?_
    exact (h₂ (.M ne.symm) un).mono
      (le_mul_of_one_le_left (by positivity) (by norm_num))
      (le_add_of_nonneg_left (by positivity))
      (le_mul_of_one_le_left ha (by norm_num))
  | @M i j ne =>
    change Can (M _ _ _) _ _ _
    rw [M_double ne]
    exact Can.blocks ha
      (Can.triple ha (hU ne r rp) (h₂ (.L j) hu) (hU ne (-r) rn))
      (Can.triple ha (hU ne (-r) rn) (h₂ (.L j) un) (hU ne r rp))

/-! ## Balanced recursion -/

private def δ (n : ℕ) : ℝ := (2 ^ (n + 1))⁻¹

private lemma δ_pos (n : ℕ) : 0 < δ n := by unfold δ; positivity

private lemma δ_anti : Antitone δ := fun _ _ h =>
  (inv_le_inv₀ (by positivity) (by positivity)).mpr
    (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ h))

private lemma twice_δ (n : ℕ) : 2 * δ (n + 1) = δ n := by
  unfold δ
  rw [pow_succ, mul_inv_rev, mul_inv_cancel_left₀ (by norm_num : (2 : ℝ) ≠ 0)]

private lemma δ_add (m n : ℕ) : 2 * δ m * δ n = δ (m + n) := by
  unfold δ
  rw [pow_succ, mul_inv_rev, mul_inv_cancel_left₀ (by norm_num : (2 : ℝ) ≠ 0),
    ← mul_inv, ← pow_add, add_assoc]

private def cost (n : ℕ) : ℝ := 100 * (n : ℝ) ^ 6

private lemma cost_pos (n : ℕ) : 0 ≤ cost n := by unfold cost; positivity

private lemma cost_mono : Monotone cost := fun _ _ h =>
  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr h) _)
    (by norm_num)

private lemma cost_rec {m n : ℕ} (hm : 1 ≤ m) (h : 3 * m ≤ 2 * n) :
    6 * (cost m + 24) ≤ cost n := by
  have h₁ : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have h₂ : 3 * (m : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast h
  have hpow := pow_le_pow_left₀ (by positivity) h₂ 6
  rw [mul_pow, mul_pow] at hpow
  unfold cost
  linarith only [hpow, one_le_pow₀ (n := 6) h₁]

/-- All prefixes cost a fixed peak. In fact reserve headroom proportional
to the scale of the current bit: in the next recursion level we can spend this
on the completed factors, whose endpoints cost only their bit scale (or zero
for quarter turns). -/
private lemma bit_can (hd : 2 ≤ d) (n : ℕ) (hn : 1 ≤ n) :
    Both d (δ n) (cost n) (64 - 64 * δ n) (2 * δ n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : n = 1
    · subst n
      rw [show δ 1 = 1 / 4 by norm_num [δ]]
      intro g hg t ht
      exact (hg.linear.bit ht).mono (by norm_num [cost]) (by norm_num) (by norm_num)
    obtain ⟨m, l, hm, hml, hl, rfl⟩ : ∃ m l, 1 ≤ m ∧ m ≤ l ∧ l ≤ m + 1 ∧ n = m + l :=
      ⟨n / 2, n - n / 2, by omega⟩
    have hml' := δ_anti hml
    have hwidth : δ l ≤ 1 / 4 :=
      (δ_anti (hm.trans hml)).trans (by norm_num [δ])
    have hdbl : 2 * δ m ≤ 4 * δ l := by
      linarith only [δ_anti hl, twice_δ m]
    have ha : 0 ≤ 4 * δ l := mul_nonneg (by norm_num) (δ_pos _).le
    have hp : 4 * δ l + 6 ≤ 64 - 64 * δ l := by linarith only [hwidth]
    have b := double hd ha hp (cost_pos l) (δ_pos m)
      ((ih m (by omega) hm).mono (cost_mono hml) (by linarith only [hml']) hdbl)
      ((ih l (by omega) (hm.trans hml)).mono le_rfl le_rfl
        (mul_le_mul_of_nonneg_right (by norm_num) (δ_pos _).le))
    rw [δ_add] at b
    intro g hg t ht
    have a := hg.linear.amp t
    rw [ht] at a
    refine ((b hg ht).setAmp a).mono (cost_rec (hm.trans hml) (by omega)) ?_ le_rfl
    have h : 2 * δ (m + l) ≤ δ l :=
      (show _ ≤ 2 * δ (l + 1) from mul_le_mul_of_nonneg_left (δ_anti (by omega)) (by norm_num)).trans
        (twice_δ _).le
    linarith only [h, δ_pos l]

private lemma digit {n : ℕ} {t : ℝ} (hd : DyadAt (n + 1) t) (ht : |t| ≤ 1) :
    DyadAt n t ∨ ∃ s, |s| = δ n ∧ DyadAt n (t - s) ∧ |t - s| ≤ 1 := by
  have aux {u : ℝ} (h : 0 ≤ u) (h' : |u| ≤ 1) : |u - δ n| ≤ 1 :=
    abs_le.mpr ⟨neg_le_sub_iff_le_add.mpr (by
      have hδ := (δ_anti (Nat.zero_le n)).trans (show δ 0 ≤ 1 by norm_num [δ])
      linarith only [h, hδ]), (sub_le_self _ (δ_pos _).le).trans (le_of_abs_le h')⟩
  have e := abs_of_pos (δ_pos n)
  rcases le_total 0 t with h | h
  · exact hd.lastBit.imp_right fun hh => ⟨δ n, e, hh, aux h ht⟩
  · rcases hd.neg.lastBit with ht | hh
    · left; exact neg_neg t ▸ ht.neg
    · right
      have ha := aux (neg_nonneg.mpr h) ((abs_neg _).trans_le ht)
      refine ⟨-δ n, (abs_neg _).trans e, ?_⟩
      rw [show t - -δ n = -(-t - δ n) by abel, abs_neg]
      exact ⟨hh.neg, ha⟩

/- Once the individual bits are available, go from coarse to fine. -/

private def total (n : ℕ) : ℝ := (n + 1 : ℝ) * cost (n + 1)

private lemma total_succ (n : ℕ) : total n + cost (n + 1) ≤ total (n + 1) := by
  unfold total
  rw [Nat.cast_add, Nat.cast_one, ← add_one_mul]
  exact mul_le_mul_of_nonneg_left (cost_mono (Nat.le_succ _)) (by positivity)

private lemma total_eq (n : ℕ) : total n = 100 * (n + 1 : ℝ) ^ 7 := by
  rw [total, cost, Nat.cast_add, Nat.cast_one, ← mul_assoc, mul_comm _ (100 : ℝ),
    mul_assoc, ← pow_succ']

private lemma root_can (hd : 2 ≤ d) {g : Gen d} (hg : Root g) {n : ℕ} {t : ℝ}
    (dt : DyadAt n t) (ht : |t| ≤ 1) :
    Can (g.equiv t) (total n) 66 2 := by
  induction n generalizing t with
  | zero =>
    rcases dt with ⟨z, hz⟩
    rw [pow_zero, mul_one] at hz
    rcases eq_or_ne z 0 with he | he
    · rw [hz, he, Int.cast_zero, Gen.equiv_zero]
      exact Can.id.mono (by norm_num [total_eq]) (by norm_num) (by norm_num)
    · have hi : (1 : ℤ) ≤ |z| := Int.add_one_le_iff.mpr (abs_pos.mpr he)
      exact (hg.linear.unit (le_antisymm ht (by rw [hz]; exact_mod_cast hi))).mono
        (by norm_num [total_eq]) (by norm_num) le_rfl
  | succ n ih =>
    rcases digit dt ht with dt | ⟨s, hs, ds, ht'⟩
    · exact (ih dt ht).mono
        ((le_add_of_nonneg_right (cost_pos _)).trans (total_succ n)) le_rfl le_rfl
    have bit : Can (g.equiv s) (cost (n + 1)) 64 (2 * δ n) := by
      cases n with
      | zero =>
        exact (hg.linear.half (hs.trans (by norm_num [δ]))).mono
          (by norm_num [cost]) (by norm_num) (by norm_num [δ])
      | succ n =>
        exact (bit_can hd _ (Nat.succ_pos n) hg hs).mono
          (cost_mono (Nat.le_succ _))
          (sub_le_self _ (mul_nonneg (by norm_num) (δ_pos _).le)) le_rfl
    have h := (ih ds ht').trans bit
    rw [← Gen.equiv_add, sub_add_cancel] at h
    exact (h.setAmp (hg.linear.amp t)).mono (total_succ n) (by norm_num)
      (mul_le_of_le_one_right (by norm_num) ht)

end Synth

/-! ## Full alphabet -/

namespace Tick

variable {d : ℕ} {k : ℕ} {r B B' : ℝ} {l m : List (Tick d)}

/-- Peak bound on output jets at a specified order, for all data jets up to a
specified norm, after any prefix. -/
def Peak (k : ℕ) (r B : ℝ) (l : List (Tick d)) : Prop :=
  ∀ ⦃m⦄, m <+: l → ∀ ⦃g : PC d → PC d⦄ ⦃z⦄, CBound k g z r →
    CBound k (fun x => run equiv m (g x)) z B

lemma Peak.mono (h : Peak k r B l) (hb : B ≤ B') : Peak k r B' l :=
  fun _ hm _ _ hg => (h hm hg).mono hb

lemma Peak.nil (hr : r ≤ B) : Peak (d := d) k r B [] := by
  intro _ hm _ _ hg
  rw [List.prefix_nil.mp hm]
  exact hg.mono hr

lemma Peak.append (hl : Peak k r B l) (hm : Peak k B B' m) :
    Peak k r (max B B') (l ++ m) := by
  intro n hn _ _ hg
  rcases Synth.split_prefix hn with hn | ⟨_, hp, rfl⟩
  · exact (hl hn hg).mono (le_max_left ..)
  · rw [run_append]
    exact (hm hp (hl (List.prefix_refl _) hg)).mono (le_max_right ..)

lemma Peak.join (hl : Peak k r B l) (hm : Peak k r B m)
    (he : run equiv l = .refl _) :
    Peak k r B (l ++ m) := by
  intro n hn _ _ hg
  rcases Synth.split_prefix hn with hn | ⟨_, hp, rfl⟩
  · exact hl hn hg
  · rw [run_append, he]
    exact hm hp hg

end Tick

private lemma finite_pick_bound {I : Type*} [Finite I] {P : I → ℝ → Prop}
    (h : ∀ i, ∃ b, P i b) (up : ∀ i b B, P i b → b ≤ B → P i B) :
    ∃ B, ∀ i, P i B := by
  choose b hb using h
  obtain ⟨B, hB⟩ := (Set.finite_range b).exists_le
  exact ⟨B, fun i => up i _ B (hb i) (hB _ ⟨i, rfl⟩)⟩

open Filter in
lemma family_bound {d : ℕ} {I : Type*} [Finite I] {f : I → PC d → PC d}
    {k : ℕ} (hf : ∀ i, ContDiff ℝ k (f i)) (r : ℝ) :
    ∃ B, ∀ i x, ‖x‖ ≤ r → CBound k (f i) x B := by
  simp only [← mem_closedBall_zero_iff]
  exact (eventually_all.mpr (fun i => eventually_cBound_compact
    (isCompact_closedBall ..) (fun _ _ => (hf i).contDiffAt))).exists

lemma Tick.exists_peak {d : ℕ} (k : ℕ) (r : ℝ) (l : List (Tick d)) : ∃ B, Tick.Peak k r B l := by
  have h (m : {x // x ∈ l.inits}) : ContDiff ℝ k (run Tick.equiv m.1) := by
    rw [Tick.run_eq_word]
    exact (Word.contDiff_act _).of_le le_top
  obtain ⟨B, hB⟩ := family_bound h r
  exact ⟨_, fun m hm _ _ hg =>
    (hB ⟨m, (List.mem_inits ..).mpr hm⟩ _ hg.norm_le).comp hg⟩

namespace Synth

variable {d : ℕ} {I : Type*}

private def Built (k : ℕ) (r : ℝ) (n : ℕ) (f : PC d ≃ PC d) (B : ℝ) : Prop :=
  ∃ l, run Tick.equiv l = f ∧ (l.length : ℝ) ≤ B * (n + 1 : ℝ) ^ 7 ∧ Tick.Peak k r B l

private lemma Built.mono {k n r} {f : PC d ≃ PC d} {B B'} (h : Built k r n f B)
    (hb : B ≤ B') : Built k r n f B' := by
  obtain ⟨_, he, hl, hp⟩ := h
  exact ⟨_, he, hl.trans (mul_le_mul_of_nonneg_right hb (by positivity)), hp.mono hb⟩

/-- Uniform synthesis of a family of maps. Closed under composition. We switch
to this mode of accounting after the linear recursion; the remaining recipes
compose a fixed number of such families, with no need for explicit bounds. -/
private def Cheap (n : I → ℕ) (f : I → PC d ≃ PC d) : Prop :=
  ∀ k r, ∃ B, ∀ i, Built k r (n i) (f i) B

variable {n : I → ℕ} {f f' : I → PC d ≃ PC d} {t : I → ℝ}

private lemma Cheap.congr (h : Cheap n f) (he : ∀ i, f' i = f i) : Cheap n f' :=
  (funext he).symm ▸ h

private lemma Cheap.trans (h : Cheap n f) (h' : Cheap n f') :
    Cheap n (fun i => f i ⋆ f' i) := by
  intro k r
  obtain ⟨B, h⟩ := h k r
  obtain ⟨B', h'⟩ := h' k B
  refine ⟨max (B + B') (max B B'), fun i => ?_⟩
  obtain ⟨l, el, cl, pl⟩ := h i
  obtain ⟨m, em, cm, pm⟩ := h' i
  refine ⟨l ++ m, by rw [run_append, el, em], ?_, (pl.append pm).mono (le_max_right ..)⟩
  rw [List.length_append, Nat.cast_add]
  exact (add_le_add cl cm).trans (by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))

private lemma cheap_can (a b p : ℝ)
    (h : ∀ i, Can (f i) (a * (n i + 1 : ℝ) ^ 7) p b) :
    Cheap n f := by
  intro k r
  refine ⟨max a (Real.exp p * r), fun i => ?_⟩
  obtain ⟨-, l, cl, el, pl⟩ := h i
  exact ⟨l, el, cl.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)),
    fun _ hs _ _ hg => (pl _ hs hg).mono (le_max_right ..)⟩

private def Small (n : I → ℕ) (t : I → ℝ) : Prop :=
  ∀ i, DyadAt (n i) (t i) ∧ |t i| ≤ 1

private lemma Small.neg (h : Small n t) : Small n (fun i => -t i) :=
  fun i => ⟨(h i).1.neg, (abs_neg _).trans_le (h i).2⟩

private lemma Small.one : Small n (fun _ => 1) :=
  fun _ => ⟨DyadAt.one, abs_one.le⟩

private lemma cheap_root (hd : 2 ≤ d) {g : Gen d} (hg : Root g) (ht : Small n t) :
    Cheap n (fun i => g.equiv (t i)) := by
  apply cheap_can 100 2 66
  intro i
  rw [← total_eq]
  exact root_can hd hg (ht i).1 (ht i).2

private lemma pow_ge (m : ℕ) : 1 ≤ (m + 1 : ℝ) ^ 7 :=
  one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))

private lemma cheap_R (j : Fin d) {a : ℝ} (ha : |a| = 1) :
    Cheap n (fun _ => R j a) :=
  cheap_can 12 0 6 fun i =>
    (R_can j ha).mono (le_mul_of_one_le_right (by norm_num) (pow_ge _)) le_rfl le_rfl

private lemma cheap_quarter (g : Gen d) (ht : ∀ i, t i = 0 ∨ |t i| = 1 / 4) :
    Cheap n (fun i => g.equiv (t i)) := by
  intro k r
  obtain ⟨B, hB⟩ := finite_pick_bound
    (fun x : Tick d => Tick.exists_peak k r [x]) (fun _ _ _ => Tick.Peak.mono)
  refine ⟨max (max 1 r) B, fun i => ?_⟩
  have c := one_le_mul_of_one_le_of_one_le (le_max_of_le_left (le_max_left 1 r)
    (c := B)) (pow_ge (n i))
  beta_reduce
  rcases ht i with ht | ht
  · rw [ht, Gen.equiv_zero]
    exact ⟨[], rfl, by simpa using zero_le_one.trans c,
      .nil (le_max_of_le_left (le_max_right ..))⟩
  · suffices ∃ x : Tick d, g.equiv (t i) = x.equiv by
      obtain ⟨x, e⟩ := this
      rw [e]
      exact ⟨[x], Equiv.ext fun _ => rfl, by simpa using c, (hB x).mono (le_max_right ..)⟩
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 4)).mp ht with h | h
    · rw [h]
      exact ⟨⟨g, true⟩, rfl⟩
    · rw [h]
      exact ⟨⟨g, false⟩, rfl⟩

private lemma cheap_twice (g : Gen d)
    (h : Cheap n (fun i => g.equiv (t i / 2))) :
    Cheap n (fun i => g.equiv (t i)) :=
  (h.trans h).congr fun i => by rw [← Gen.equiv_add, add_halves]

private lemma div_discrete {a b s : ℝ} (h : s = 0 ∨ |s| = a) (e : a / 2 = b) :
    s / 2 = 0 ∨ |s / 2| = b :=
  h.imp (fun h => by rw [h, zero_div])
    (fun h => by rw [abs_div, h, abs_of_pos (by norm_num : (0 : ℝ) < 2), e])

private lemma cheap_half (g : Gen d) (ht : ∀ i, t i = 0 ∨ |t i| = 1 / 2) :
    Cheap n (fun i => g.equiv (t i)) :=
  cheap_twice g (cheap_quarter g (fun i => div_discrete (ht i) (by norm_num)))

private lemma cheap_unit (g : Gen d) (ht : ∀ i, t i = 0 ∨ |t i| = 1) :
    Cheap n (fun i => g.equiv (t i)) :=
  cheap_twice g (cheap_half g (fun i => div_discrete (ht i) rfl))

variable (hd : 2 ≤ d)
include hd

private lemma cheap_U {i j : Fin d} (ne : i ≠ j) (ht : Small n t) :
    Cheap n (fun s => U i j (t s)) :=
  ((cheap_R j abs_one).trans
    ((cheap_root hd (.M ne) ht).trans (cheap_R j (by norm_num)))).congr fun _ => U_eq ..

private lemma cheap_T (ht : Small n t) (i : Fin d) :
    Cheap n (fun s => T i (t s)) := by
  have := Fin.nontrivial_iff_two_le.mpr hd
  obtain ⟨j, h⟩ := exists_ne i
  refine Cheap.congr ?_ (fun s => T_eq h.symm (t s))
  exact ((cheap_U hd h.symm ht).trans
    ((cheap_unit (.q j) (fun _ => .inr abs_one)).trans (cheap_U hd h.symm ht.neg))).trans
    (cheap_unit (.q j) (fun _ => .inr (by norm_num)))

private lemma cheap_mixed {i j : Fin d} (ne : i ≠ j) {a : ℝ} (ha : |a| = 1 / 2) :
    Cheap n (fun _ => mixed i j a) := by
  have ha' : |-2 * a| = 1 := by rw [abs_mul, ha]; norm_num
  have c := cheap_half (n := n) (.qc j) (fun _ => .inr ha)
  exact ((cheap_U hd ne .one).trans (c.trans (cheap_U hd ne Small.one.neg))).trans
    (((cheap_U hd ne Small.one.neg).trans (c.trans (cheap_U hd ne Small.one.neg.neg))).trans
      (cheap_unit _ (fun _ => .inr ha')))

/-- Cubic shears with triple coefficients by third differences. -/
private lemma cheap_three (ht : Small n t) (i : Fin d) :
    Cheap n (fun s => C i (3 * t s)) := by
  have := Fin.nontrivial_iff_two_le.mpr hd
  obtain ⟨j, h⟩ := exists_ne i
  refine Cheap.congr ?_ (fun s => C_three h.symm (t s))
  exact ((cheap_U hd h.symm ht).trans
    ((cheap_mixed hd h.symm (by norm_num)).trans (cheap_U hd h.symm ht.neg))).trans
    (cheap_mixed hd h.symm (by norm_num))

omit hd in
private lemma mod_three (n : ℕ) (z : ℤ) :
    ∃ b a : ℤ, (b = 0 ∨ |b| = 1) ∧ z = 3 * a + b * 2 ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    refine ⟨(z + 1) % 3 - 1, (z + 1) / 3, ?_⟩
    rw [abs_eq (show (0 : ℤ) ≤ 1 by decide)]
    omega
  | succ n ih =>
    obtain ⟨b, a, h, hz⟩ := ih
    refine ⟨-b, a + b * 2 ^ n, by rwa [abs_neg, neg_eq_zero], ?_⟩
    rw [pow_succ, hz]
    ring

omit hd in
/-- Thus one trivial residue correction (zero or unit) suffices for the cubic shear. -/
private lemma split_cube {n : ℕ} {t : ℝ} (h : DyadAt n t) (ht : |t| ≤ 1) :
    ∃ a b : ℝ, (DyadAt n a ∧ |a| ≤ 1) ∧ (b = 0 ∨ |b| = 1) ∧ t = 3 * a + b := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨b, a, hb, rfl⟩ := mod_three n z
  push_cast at hz
  have h : (b : ℝ) = 0 ∨ |(b : ℝ)| = 1 := by exact_mod_cast hb
  refine ⟨(t - b) / 3, b, ⟨⟨a, ?_⟩, ?_⟩, h, by ring⟩
  · rw [div_mul_eq_mul_div, sub_mul, hz, add_sub_cancel_right,
      mul_div_cancel_left₀ _ (by norm_num : (3 : ℝ) ≠ 0)]
  · rw [abs_div]
    have hb : |(b : ℝ)| ≤ 1 := h.elim (fun he => by rw [he, abs_zero]; exact zero_le_one) le_of_eq
    exact (div_le_one (by norm_num)).mpr
      ((abs_sub _ _).trans ((add_le_add ht hb).trans (by norm_num)))

private lemma cheap_C (ht : Small n t) (i : Fin d) :
    Cheap n (fun s => C i (t s)) := by
  choose a b ha hb he using fun s => split_cube (ht s).1 (ht s).2
  exact ((cheap_three hd ha i).trans (cheap_unit (.qc i) hb)).congr fun s =>
    (congrArg (C i) (he s)).trans (Gen.equiv_add ..)

omit hd in
private lemma Cheap.turn (i : Fin d) (h : Cheap n f) :
    Cheap n (fun s => R i 1 ⋆ f s ⋆ R i (-1)) :=
  (cheap_R i abs_one).trans (h.trans (cheap_R i (by norm_num)))

private lemma cheap_step (ht : Small n t) (g : Gen d) :
    Cheap n (fun s => g.equiv (t s)) := by
  cases g with
  | ct =>
    refine (cheap_unit (n := n) (.ct (d := d)) (fun _ => .inr abs_one)).congr ?_
    exact fun _ => Equiv.ext fun z => by
      simp only [Gen.coe_equiv, Gen.step, Gen.X, smul_zero]
  | q i => exact cheap_T hd ht i
  | p i => exact ((cheap_T hd ht i).turn i).congr fun _ => p_eq ..
  | qs i => exact cheap_root hd (.L i) ht
  | ps i => exact ((cheap_root hd (.L i) ht).turn i).congr fun _ => ps_eq ..
  | qc i => exact cheap_C hd ht i
  | pc i => exact ((cheap_C hd ht i).turn i).congr fun _ => pc_eq ..
  | mix i j =>
    by_cases h : i = j
    · subst j
      have c := cheap_root hd (.L i) ht
      exact (c.trans c).congr fun _ => M_diag ..
    · exact cheap_root hd (.M h) ht

/-- Implement any bounded dyadic step by fixed ticks. Peak bounds and polynomial
length cost are uniform over steps. -/
theorem raw_step (k : ℕ) (r : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧
    ∀ {n : ℕ} {t : ℝ}, DyadAt n t → |t| ≤ 1 →
    ∀ g : Gen d, ∃ l, run Tick.equiv l = g.equiv t ∧
      (l.length : ℝ) ≤ B * (n + 1 : ℝ) ^ 7 ∧ Tick.Peak k r B l := by
  let S := {x : ℕ × ℝ // DyadAt x.1 x.2 ∧ |x.2| ≤ 1}
  have h : Small (fun x : S => x.1.1) (fun x => x.1.2) := fun x => x.2
  obtain ⟨B, hB⟩ := finite_pick_bound (fun g : Gen d => cheap_step hd h g k r)
    (fun _ _ _ h₁ h₂ x => (h₁ x).mono h₂)
  exact ⟨max B 1, le_max_right .., fun {n t} dt ht g =>
    (hB g ⟨(n, t), dt, ht⟩).mono (le_max_left ..)⟩

end Synth
end OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal
