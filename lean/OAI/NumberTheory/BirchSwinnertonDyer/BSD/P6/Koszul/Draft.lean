module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.JetWeight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Germs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Solutions
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Eventually
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Finite

/-!
# Precision triangular compression for jets

We write the square cutoff H and polynomial cutoff N⁴. Our triangular
argument works at both (degenerate elimination at the latter). After
dropping entries of tiny weight at precision N we have triangularity on
the nose, with logarithmic nilpotence on discarded diagonal blocks,
hence geometric series inversion tame at jet level. The triangularity
and inversion pass through precision.
Here everything is done directly with sequences of Banach spaces,
abstracting away the depth geometry.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Koszul

open _root_.CategoryTheory CategoryTheory P3 P3.Vol P3.Germ Precision Filter _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
open scoped Topology

variable {P : Probe} [P.Saturated]


section

variable {𝕜 : Type} [RCLike 𝕜] {X Y Z : ℕ → Ban 𝕜 P} (i : Precision.Index)

/-- Relation between ordinary arrows and asymptotic ones. -/
structure Writes (f : ∀ n, X n ⟶ Y n) (a : asObj i X ⟶ asObj i Y) : Prop where
  good : IsGood f
  eqn : a = asMap i good

namespace Writes

theorem id : Writes i (fun n => 𝟙 (X n)) (𝟙 _) :=
  ⟨HasRate.id, by simp⟩

theorem zero : Writes i (fun n => (0 : X n ⟶ Y n)) 0 :=
  ⟨HasRate.zero, by simp⟩

theorem const {A B : Ban 𝕜 P} (f : A ⟶ B) :
    Writes i (fun _ => f) ((asFunctor i).map f) :=
  ⟨HasRate.const _, rfl⟩

variable {i} {f f' : ∀ n, X n ⟶ Y n} {a a' : asObj i X ⟶ asObj i Y}

theorem congr (h : Writes i f a) (e : ∀ n, f n = f' n) :
    Writes i f' a := funext e ▸ h

theorem same (h : Writes i f a) (h' : Writes i f' a') (e : ∀ n, f n = f' n) :
    a = a' := by rw [(h.congr e).eqn, h'.eqn]

theorem add (h : Writes i f a) (h' : Writes i f' a') :
    Writes i (fun n => f n + f' n) (a + a') := by
  rw [h.eqn, h'.eqn, ← asMap_add]
  exact ⟨_, rfl⟩

theorem sub (h : Writes i f a) (h' : Writes i f' a') :
    Writes i (fun n => f n - f' n) (a - a') := by
  rw [h.eqn, h'.eqn, ← asMap_sub]
  exact ⟨_, rfl⟩

theorem comp {g : ∀ n, Y n ⟶ Z n} {b} (h : Writes i f a) (k : Writes i g b) :
    Writes i (fun n => f n ≫ g n) (a ≫ b) := by
  rw [h.eqn, k.eqn, ← asMap_comp]
  exact ⟨_, rfl⟩

theorem real (h : Writes i f a) :
    Writes i (fun n => (f n).real) a :=
  ⟨h.good.real, h.eqn⟩
end Writes
end

variable {X Y Z : ℕ → Entire (Ban ℂ P)} {A W : Entire (Ban ℂ P)}

/-- Family entire estimate. -/
abbrev Family (w : ℕ → ℝ) (f : ∀ n, X n ⟶ Y n) :=
  EWeight size w (fun n => (f n).series)

def Soft (f : ∀ n, X n ⟶ Y n) : Prop :=
  ∃ w, Family w f ∧ ∀ t : ℝ, 0 < t → ∀ᶠ n in atTop, w n ≤ t * n

def Fleck (f : ∀ n, X n ⟶ Y n) : Prop :=
  ∃ w, Family w f ∧ ∀ᶠ n in atTop, w n ≤ -(n : ℝ)

variable (u : Precision.Index) (Q : Idx)

abbrev paper (X : ℕ → Entire (Ban ℂ P)) :=
  asObj u (fun n => JetObj (Q.n n) (X n).base)

/-- Square at precision for a family of entire arrows. -/
def Ink (f : ∀ n, X n ⟶ Y n) (a : paper u Q X ⟶ paper u Q Y) :=
  Writes u (fun n => jAt Q (Q.n n) (f n)) a

namespace Ink

theorem const (f : A ⟶ W) :
    Ink u Q (fun _ => f) ((asJet u Q).map f) :=
  ⟨jet_good Q f, rfl⟩

theorem id : Ink u Q (fun n => 𝟙 (X n)) (𝟙 _) :=
  (Writes.id u).congr fun _ => (jAt_id ..).symm

variable {f f' : ∀ n, X n ⟶ Y n}

theorem exists_of_soft (hf : Soft f) :
    ∃ a, Ink u Q f a := by
  obtain ⟨_, h, hw⟩ := hf
  exact ⟨_, rate_of_weight (jet_weight Q f h) hw, rfl⟩

theorem fleck (hf : Fleck f) : Ink u Q f 0 := by
  obtain ⟨_, h, hw⟩ := hf
  have ht : IsTiny (fun n => jAt Q (Q.n n) (f n)) := by
    apply rate_of_weight (jet_weight Q f h)
    intro t ht
    filter_upwards [hw] with n hn
    exact hn.trans (by nlinarith)
  exact ⟨ht.mono (by norm_num), (asMap_eq_zero ht).symm⟩

variable {u Q} {a a' : paper u Q X ⟶ paper u Q Y}

theorem same (h : Ink u Q f a) (h' : Ink u Q f' a') (e : ∀ n, f n = f' n) : a = a' :=
  Writes.same h h' (fun n => congrArg _ (e n))

theorem congr (h : Ink u Q f a) (e : ∀ n, f n = f' n) : Ink u Q f' a :=
  funext e ▸ h

theorem add (h : Ink u Q f a) (h' : Ink u Q f' a') :
    Ink u Q (fun n => f n + f' n) (a + a') :=
  (Writes.add h h').congr fun _ => (jAt_add ..).symm

theorem comp {g : ∀ n, Y n ⟶ Z n} {b} (h : Ink u Q f a) (k : Ink u Q g b) :
    Ink u Q (fun n => f n ≫ g n) (a ≫ b) :=
  (Writes.comp h k).congr fun _ => (jAt_comp ..).symm

theorem nudge (h : Ink u Q f a) (k : Fleck (fun n => f' n - f n)) :
    Ink u Q f' a := by
  have h' := (fleck u Q k).add h
  rw [zero_add] at h'
  exact h'.congr fun n => sub_add_cancel ..

theorem eq_zero (h : Ink u Q f a) (e : ∀ n, f n = 0) : a = 0 := by
  have ha := h.same (h.add h) (fun n => by rw [e, add_zero])
  exact (add_left_cancel (ha.symm.trans (add_zero _).symm))
end Ink


/-! ### Choice of depth cutoff -/

abbrev cutoff (n : ℕ) : ℕ := n * n.sqrt

theorem moderate_cutoff : Moderate size (fun n => cutoff n) := by
  apply (moderate_cast.mul moderate_cast).of_le'
  intro n
  rw [abs_of_nonneg (by positivity)]
  exact_mod_cast Nat.mul_le_mul_left n (Nat.sqrt_le_self _)

theorem fleck_cutoff {f : ∀ n, X n ⟶ Y n} {c : ℝ} (hc : 0 < c)
    (h : Family (fun n => -c * cutoff n) f) : Fleck f := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1/c)
  refine ⟨_, h, ?_⟩
  filter_upwards [eventually_ge_atTop (N*N)] with n hn
  have : 1 ≤ (n.sqrt : ℝ) * c :=
    (div_le_iff₀ hc).mp (hN.le.trans (by exact_mod_cast Nat.le_sqrt.mpr hn))
  rw [cutoff, Nat.cast_mul]
  nlinarith [show (0 : ℝ) ≤ n by positivity]

theorem soft_zero {f : ∀ n, X n ⟶ Y n}
    (h : Family (fun _ => 0) f) : Soft f :=
  ⟨_, h, fun _ ht => Eventually.of_forall (fun _ => by positivity)⟩

theorem soft_cutoff {f : ∀ n, X n ⟶ Y n} {C : ℝ}
    (h : Family (fun n => C * (cutoff n).sqrt) f) : Soft f := by
  refine ⟨_, h, ?_⟩
  intro t ht
  obtain ⟨N, hN⟩ := exists_nat_gt (C^2 / t^2)
  filter_upwards [eventually_ge_atTop (N*N)] with n hn
  have hC : C^2 ≤ (n.sqrt : ℝ) * t^2 :=
    (div_le_iff₀ (by positivity)).mp (hN.le.trans (by exact_mod_cast Nat.le_sqrt.mpr hn))
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ = C^2 * _ := mul_pow ..
    _ ≤ (n.sqrt * t^2) * (n * n.sqrt) := by
      gcongr
      rw [sq]; exact_mod_cast Nat.sqrt_le (cutoff n)
    _ = (t^2*n) * (n.sqrt * (n.sqrt : ℝ)) := by ring
    _ ≤ (t^2*n) * n := by
      gcongr; exact_mod_cast Nat.sqrt_le n
    _ = _ := by ring

abbrev big (n : ℕ) : ℕ := (n*n) * (n*n)
def height : Bool → ℕ → ℕ
  | true => big
  | false => cutoff

lemma heights (mode : Bool) (n) :
    cutoff n ≤ height mode n ∧ height mode n ≤ big n := by
  have h : cutoff n ≤ big n := Nat.mul_le_mul (Nat.le_mul_self n)
    ((Nat.sqrt_le_self n).trans (Nat.le_mul_self n))
  cases mode
  · exact ⟨le_rfl,h⟩
  · exact ⟨h,le_rfl⟩

lemma moderate_height (mode : Bool) : Moderate size (fun n => height mode n) := by
  cases mode
  · exact moderate_cutoff
  · simp only [height,big,Nat.cast_mul]
    have h := moderate_cast.mul moderate_cast
    exact h.mul h

def span (n : ℕ) : ℕ := Nat.log 2 (big n) + 1

lemma span_ge (n) : big n < 2 ^ span n :=
  Nat.lt_pow_succ_log_self (by decide) _

lemma span_poly : Poly size (fun n => span n) := by
  unfold span
  push_cast
  refine Poly.add ?_ (Poly.const _ _)
  refine (((moderate_height true).ell).div_const (Real.log 2)).of_le' ?_
  intro n
  rw [abs_of_nonneg (by positivity), le_div_iff₀ (Real.log_pos (by norm_num)),
    ← Real.log_pow, ell, height, abs_of_nonneg (by positivity)]
  apply Real.log_le_log (by positivity)
  by_cases h : big n = 0
  · simp [h]
  · exact le_trans (show _ ≤ (big n : ℝ) by exact_mod_cast Nat.pow_log_le_self 2 h)
      (le_add_of_nonneg_left zero_le_one)

/-- Geometric series for logarithmically nilpotent jet matrices.
The nilpotence holds at each finite stage; products/payments
remain controlled since the order is polynomial in the size parameter. -/
theorem Ink.iso {u Q} {g : ∀ n, End (X n)} {a : paper u Q X ⟶ paper u Q X}
    (h : Ink u Q g a) (hf : Family 0 g) (hn : ∀ n, g n ^ span n = 0) :
    IsIso (𝟙 _ - a) := by
  let F n : End (X n) →+* End (JetObj (Q.n n) (X n).base) :=
    { toFun := jAt Q (Q.n n)
      map_add' := jAt_add Q _
      map_one' := jAt_id ..
      map_mul' := fun f g => jAt_comp Q _ g f
      map_zero' := by
        have e := jAt_add Q (Q.n n) (0 : X n ⟶ X n) 0
        rw [add_zero] at e
        change jAt _ _ (0 : X n ⟶ X n) = 0
        exact add_left_cancel (e.symm.trans (add_zero _).symm) }
  let z n := F n (g n)
  have hz n : z n ^ span n = 0 := by rw [← map_pow, hn, map_zero]
  let y n := ∑ k ∈ Finset.range (span n), z n ^ k
  have hy : Weight size 0 y := by
    apply ScaledWeight.finset_sum
    · simpa using span_poly.moderate
    · let I := Σ n, (Finset.range (span n) : Type)
      have hk : Poly (fun e : I => size e.1) (fun e => e.2.val) := by
        refine (span_poly.comp Sigma.fst).of_le' (fun e => ?_)
        rw [abs_of_nonneg (by positivity)]
        exact_mod_cast (Finset.mem_range.mp e.2.property).le
      simpa only [Pi.zero_apply,mul_zero] using
        (ScaledWeight.pow (F := fun e : I => z e.1)
          ((jet_weight Q g hf).reindex Sigma.fst) hk)
  have good : IsGood y :=
    rate_of_weight hy (fun t ht => .of_forall fun _ => mul_nonneg ht.le (by positivity))
  have w := (Writes.id u).sub (show Writes u z a from h)
  have wy : Writes u y (asMap u good) := ⟨_,rfl⟩
  refine ⟨_, (w.comp wy).same (Writes.id u) (fun n => ?_),
    (wy.comp w).same (Writes.id u) (fun n => ?_)⟩
  · change y n * (1 - z n) = 1
    unfold y
    rw [geom_sum_mul_neg, hz, sub_zero]
  · change (1 - z n) * y n = 1
    unfold y
    rw [mul_neg_geom_sum,hz,sub_zero]

variable {u Q}

def Short (f : ℕ → End A) := ∀ n, f n ^ span n = 0

/-- Triangularity witnessed on operators before passing to precision.
After two trims, the first to a polynomial cutoff. -/
def Triangle (T : A ⟶ A) (h : W ⟶ A) (m l : ℕ → (A ⟶ A)) : Prop :=
  ∃ (F G : ℕ → (A ⟶ A)) (f g : ℕ → (W ⟶ A)),
    Fleck (fun n => T - F n) ∧ Fleck (fun n => F n - G n) ∧
    Fleck (fun n => h - f n) ∧ Fleck (fun n => f n - g n) ∧
    (∀ n, G n ≫ m n = m n ≫ G n ≫ m n) ∧
    (∀ n, l n ≫ G n = l n ≫ G n ≫ l n) ∧
    (∀ n, g n ≫ m n = 0) ∧
    Family 0 (fun n => G n ≫ m n) ∧
    Family 0 (fun n => l n ≫ G n) ∧
    Short (fun n => G n ≫ m n) ∧
    Short (fun n => l n ≫ G n)

private theorem Ink.trim {f g : ∀ n, X n ⟶ Y n} {a : paper u Q X ⟶ paper u Q Y}
    (h : Ink u Q f a) (k : Fleck (fun n => f n - g n)) :
    Ink u Q g a := by
  apply h.nudge
  obtain ⟨_,b,c⟩ := k
  exact ⟨_, b.neg.congr (fun n => by simp), c⟩

/-- Draft comparison. `i,p` are inclusion/projection of the retained part
(possibly in scaled coordinates). `m,l` are masks on the tower for the two
discarded parts. -/
structure Draft (A : Entire (Ban ℂ P)) (W : Entire (Ban ℂ P))
    (Y : ℕ → Entire (Ban ℂ P)) (T : A ⟶ A) (h : W ⟶ A) where
  i : ∀ n, Y n ⟶ A
  p : ∀ n, A ⟶ Y n
  m : ℕ → (A ⟶ A)
  l : ℕ → (A ⟶ A)
  soft_i : Soft i
  soft_p : Soft p
  soft_m : Soft m
  soft_l : Soft l
  ip (n) : i n ≫ p n = 𝟙 _
  im (n) : i n ≫ m n = 0
  lp (n) : l n ≫ p n = 0
  total (n) : (p n ≫ i n) + m n + l n = 𝟙 _
  shape : Triangle T h m l

variable (u Q)

namespace Draft

variable {T : A ⟶ A} {h : W ⟶ A}

theorem solutions_eq (d : Draft A W Y T h)
    (Tc : ∀ n, Y n ⟶ Y n) (hc : ∀ n, W ⟶ Y n)
    (r : Fleck (fun n => Tc n - (d.i n ≫ T ≫ d.p n)))
    (s : Fleck (fun n => hc n - (h ≫ d.p n))) :
    ∃ t b, Ink u Q Tc t ∧ Ink u Q hc b ∧
      solutions ((asJet u Q).map (𝟙 _ - T)) ((asJet u Q).map h) =
        solutions (𝟙 _ - t) b := by
  obtain ⟨i', hi⟩ := Ink.exists_of_soft u Q d.soft_i
  obtain ⟨p', hp⟩ := Ink.exists_of_soft u Q d.soft_p
  obtain ⟨m', hm⟩ := Ink.exists_of_soft u Q d.soft_m
  obtain ⟨l', hl⟩ := Ink.exists_of_soft u Q d.soft_l
  have hT := Ink.const u Q T
  have hh := Ink.const u Q h
  refine ⟨_, _, (hi.comp (hT.comp hp)).nudge r, (hh.comp hp).nudge s, ?_⟩
  obtain ⟨F,G,f,g,EF,EG,ef,eg,row,col,zero,wtM,wtL,nilM,nilL⟩ := d.shape
  have tk := (hT.trim EF).trim EG
  have hk := (hh.trim ef).trim eg
  have hM := (tk.comp hm).iso wtM nilM
  have hL := (hl.comp tk).iso wtL nilL
  rw [Functor.map_sub, (asJet u Q).map_id]
  exact Solutions.compress m' l'
    ((hi.comp hp).same (Ink.id u Q) d.ip)
    ((hi.comp hm).eq_zero d.im)
    ((hl.comp hp).eq_zero d.lp)
    ((((hp.comp hi).add hm).add hl).same (Ink.id u Q) d.total)
    ((tk.comp hm).same (hm.comp (tk.comp hm)) row)
    ((hl.comp tk).same (hl.comp (tk.comp hl)) col)
    ((hk.comp hm).eq_zero zero)
    inferInstance inferInstance

end Draft

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Koszul
