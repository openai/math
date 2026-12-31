module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal.API
import OAI.NumberTheory.Langlands.RankBand
import OAI.NumberTheory.Langlands.Price.D
import OAI.NumberTheory.Langlands.MassBasic

/-!
# Localizing a rank bound

Estimates on very narrow bands give estimates on moderately narrow ones;
likewise for adjacent rungs of the price ladder. Subdivision can be done
without increasing total image rank.
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal
open CategoryTheory

variable {C : TriCat.{0}}
variable {P Q : Price C} {a : Bow C} {f : C → ℝ}
variable {l l' b b' e e' : ℝ}

lemma Estimate.mono (h : Estimate P a f l b e)
    (hl : l ≤ l') (hb : b ≤ b') (he : e ≤ e') : Estimate P a f l' b' e' := by
  intro p X hx
  refine (h (p := p) (hx.widen (by linarith) (by linarith))).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_right hb (P.rk_nonneg ..))
    (mul_le_mul_of_nonneg_right he (P.mass_nonneg ..))

lemma Tight.split_rank {X Y Z : C} {p : ℝ} (t : Tight P a)
    (e : C.ext X Y Z) (hz : P.Low (p+1-1/128) Z)
    (hx' : P.Ge (p+1/16) X) :
    P.rk p (a.β.app X) + P.rk p (a.β.app Z) ≤ P.rk p (a.β.app Y) := by
  obtain ⟨i,q,tr⟩ := e
  have h : P.High p (a.A.obj X) := t.src.ge hx' (by linarith)
  have k : P.Low (p+1) (a.T.obj Z) := P.low_mono (t.dst.low hz) (by linarith)
  have z : a.A.map i ≫ a.β.app Y ≫ a.T.map q = 0 := by
    rw [← a.β.naturality, ← Category.assoc, (a.exactA tr).comp, Limits.zero_comp]
  have e1 := P.rk_frob_zero p z
  rw [a.β.naturality, ← a.β.naturality q,
    P.rk_comp_mono (P.rk_mono_of_low (a.exactT tr) k),
    P.rk_comp_of_high (a.exactA tr) h] at e1
  exact e1

lemma by_narrow (t : Tight P a) (hf : IsCharge f)
    (hb : 0 ≤ b) {δ : ℝ} (hd : 0 < δ)
    (h : ∀ (p q : ℝ), p+3/32 ≤ q → q ≤ p+1-3/32 →
      ∀ X, P.Ge (p+3/32) X → P.Icc (q-δ) q X →
      |f X| ≤ b * P.rk p (a.β.app X) + e * P.mass X) :
    Estimate P a f (1/8) b e := by
  intro p X hx
  let R (_ _ : ℝ) (Y : C) := |f Y| ≤ b * P.rk p (a.β.app Y) + e * P.mass Y
  have band : P.Ioc (p+3/32) (p+1-3/32) X :=
    ⟨hx.1 (by linarith), P.low_mono hx.2 (by linarith)⟩
  refine P.induction_band (R := R) (by linarith) hd ?_ ?_ X band
  · intro x y Y a1 a2 a3 a4 hy
    have ge := P.high_ge hy.1
    exact h p y (by linarith) a3 Y (ge.weaken a1) ⟨ge.weaken (by linarith),hy.2⟩
  · intro x p' y A Y B a1 a2 a3 a4 _ tr ih jh
    have r := t.split_rank tr.ext
      (P.low_mono tr.low (by linarith : p' ≤ p+1-1/128))
      ((P.high_ge tr.high).weaken (by linarith))
    unfold R at *
    rw [P.mass_split tr, hf tr.ext]
    linarith only [ih,jh,abs_add_le (f A) (f B), mul_le_mul_of_nonneg_left r hb]

lemma Adjacent.refl (P : Price C) : Adjacent P P where
  sends := ⟨fun _ _ h => h.weaken (by linarith), fun _ _ h => P.low_mono h (by linarith)⟩
  mass_le X := by linarith [P.mass_nonneg X]
  mass_ge X := by linarith [P.mass_nonneg X]

lemma Adjacent.pull (s : Adjacent P Q) (t : Tight P a) (hf : IsCharge f)
    (hb : 0 ≤ b) (he : 0 ≤ e) (h : Estimate Q a f (7/16) b e) :
    Estimate P a f (1/8) (32*b) (2*e) := by
  refine by_narrow t hf (by positivity) (by norm_num : (0:ℝ) < 1/32) ?_
  intro p q hq kq X ge hw
  have narrow : Q.Icc (q-1/2+7/16) (q-1/2+1-7/16) X :=
    ⟨(s.sends.ge hw.1).weaken (by linarith), Q.low_mono (s.sends.low hw.2) (by linarith)⟩
  have r := P.change_rk16 (a.β.app X)
    ((t.src.ge ge).weaken (by linarith : p+1/16 ≤ _))
    (P.low_mono (t.dst.low hw.2) (by linarith)) Q (by norm_num) s.mass_le (q-1/2)
  linarith only [h narrow, mul_le_mul_of_nonneg_left r hb,
    mul_le_mul_of_nonneg_left (s.mass_le X) he]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal
end

/-!
# Doubling, in reverse (P5 detec:double, variant)

Impose condition after condition, trimming each time to stay
in the band. Cheap on average *on first-path image*: every
double-path rank was paid by a drop in first-path rank,
after normalization. No interchange is needed here.

Numerics in `coefficient`: F is reading net of penalty,
r is passive scale. Two costs in the averaged bound:
double-path rank costs, controlled through rank drops;
and reading losses in imposing the conditions.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal

lemma coefficient {r K b D : ℝ} (hr : 0 < r) (hk : 0 < K) (hb : 0 < b)
    (hd : 0 ≤ D) (hds : 4*b*K ≤ D^2)
    {C : Type*} (P : C → Prop) (F ρ σ : C → ℝ)
    (hp : ∀ X, 0 ≤ ρ X) (hs : ∀ X, 0 ≤ σ X)
    (h : ∀ X, P X → F X ≤ b * σ X)
    (step : ∀ X, P X → ∃ Y, P Y ∧ r * F X ≤ F Y + K * ρ X ∧ ρ Y + σ X ≤ r * ρ X) :
    ∀ X, P X → F X ≤ D * ρ X := by
  -- Sum over n candidate steps.
  have avg (n : ℕ) :
      ∀ X, P X → n*r*F X ≤ b*r^2*ρ X + K*n*(n-1)*ρ X / 2 := by
    induction n with
    | zero => intro X _; have := hp X; simp only [Nat.cast_zero, zero_mul, mul_zero]; positivity
    | succ n ih =>
      intro X p
      obtain ⟨Y,q,e,w⟩ := step X p
      have drop : ρ Y ≤ r * ρ X := (le_add_of_nonneg_right (hs X)).trans w
      have rate : 0 ≤ K*(n:ℝ)*(n-1) / 2 := by
        cases n <;> push_cast <;> ring_nf <;> positivity
      push_cast
      apply le_of_mul_le_mul_left _ hr
      linear_combination (ih Y q) + (r*n) * e + r^2 * (h X p) + (b*r^2) * w +
        (K*n*(n-1) / 2) * drop
  -- Budget n+1 steps so both average costs are low.
  intro X p
  let n := ⌊D*r/(2*K)⌋₊
  have lo : (n:ℝ)*(2*K) ≤ D*r :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have hi : D*r ≤ (n+1)*(2*K) :=
    (div_le_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _).le
  have count : 2*b*r ≤ (n+1)*D := by
    apply le_of_mul_le_mul_right _ hk
    linarith only [mul_le_mul_of_nonneg_right hi hd,
      mul_le_mul_of_nonneg_right hds hr.le]
  have xp := hp X
  have budget : (n:ℝ)*K ≤ D*r := by linarith only [lo, mul_nonneg hd hr.le]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((n:ℝ)+1)*r)
  have av := avg (n+1) X p
  push_cast at av
  linear_combination av + (r*ρ X / 2) * count + ((n+1)*ρ X / 2) * budget

open CategoryTheory Limits

variable {C : TriCat.{0}} {P : Price C} {a : Bow C} {f : C → ℝ}
  {X H U I L : C} {r b e M p D : ℝ}

/-- Rank drops from X to H. The condition is β(X); H lies inside
its kernel via two inclusions with narrow cokernel on top. -/
lemma rank_drop (t : Tight P a) {u : H ⟶ U} {v : U ⟶ a.A.obj X} {w : a.A.obj X ⟶ I} {z : U ⟶ L}
    (tu : C.tri u z) (tv : C.tri v w)
    (hl : P.Low (p+1-1/128) L) (hi : P.Low (p+1-1/128) I)
    (kill : v ≫ a.β.app X = 0) :
    P.rk p (a.β.app H) + P.rk p ((a*a).β.app X) ≤ P.rk p (a.β.app (a.A.obj X)) := by
  have h0 : a.A.map (u ≫ v) ≫ a.β.app (a.A.obj X) ≫ a.T.map (a.β.app X) = 0 := by
    rw [← a.β.naturality, ← Category.assoc, ← a.A.map_comp, Category.assoc,
      kill, comp_zero, a.exactA.map_zero, zero_comp]
  have hu := P.rk_mono_of_low (p := p) (a.exactT tu) (P.low_mono (t.dst.low hl) (by linarith))
  have hv := P.rk_mono_of_low (p := p) (a.exactT tv) (P.low_mono (t.dst.low hi) (by linarith))
  have h := P.rk_frob_zero p h0
  rw [a.β.naturality, a.T.map_comp, ← Category.assoc, P.rk_comp_mono hv, P.rk_comp_mono hu] at h
  rwa [Bow.mul_beta']

noncomputable def net (P : Price C) (f : C → ℝ) (M e p : ℝ) (X : C) : ℝ :=
  |f X| - M*16 * turnIm (p+1/2-1) (P.Z X) - e*16 * turnIm (p-1/8) (P.Z X)

lemma net_ext (hf : IsCharge f) {X Y Z : C} (t : C.ext X Y Z) :
    net P f M e p Y ≤ net P f M e p X + net P f M e p Z := by
  unfold net
  rw [hf t, P.add t, turnIm_add, turnIm_add]
  linarith only [abs_add_le (f X) (f Z)]

lemma net_scales (s : Scales P a f r) (X : C) :
    net P f M e p (a.A.obj X) = r * net P f M e p X := by
  unfold net
  rw [s.reading, s.z, turnIm_smul, turnIm_smul, abs_mul, abs_of_pos s.pos]
  ring

lemma net_step (t : Tight P a) (s : Scales P a f r)
    (he : 0 ≤ e) (hm : 0 ≤ M) (hf : IsCharge f) (h : ∀ X, |f X| ≤ M * P.mass X)
    (hx : P.Icc (p+7/16) (p+1/2) X) :
    ∃ H, P.Icc (p+7/16) (p+1/2) H ∧
      r * net P f M e p X ≤ net P f M e p H + (17*4*16*M) * P.rk p (a.β.app X) ∧
      P.rk p (a.β.app H) + P.rk p ((a*a).β.app X) ≤ r * P.rk p (a.β.app X) := by
  have ge := t.src.ge hx.1
  have low := t.dst.low hx.2
  obtain ⟨U,I,_,v,w,_,_,eq,tr,_,hu,_,eri,hi⟩ :=
    P.factor_band (a.β.app X) ge low (by linarith : _ ≤ p-1/8+1) (by linarith)
  have bandu : P.Ioc (p-1/8) (p+1/2) U :=
    ⟨hu, P.low_left tr.ext (by simpa using t.src.low hx.2) hi.2 (by linarith)⟩
  let H := P.upper (p+7/16) U
  let L := P.lower (p+7/16) U
  have cut : P.IsCut (p+7/16) H U L := P.cut ..
  refine ⟨H,⟨P.high_ge cut.high, (cut.ioc bandu).1.2⟩, ?_, ?_⟩
  · have l := (cut.ioc bandu).2
    have loss : net P f M e p L ≤ 0 := by
      have w : P.Icc (p+1/2-1 + 1/16) (p+1/2-1 + 1 - 1/16) L :=
        ⟨(P.high_ge l.1).weaken (by linarith), P.low_mono cut.low (by linarith)⟩
      have z := P.turnIm_nonneg (l.mono le_rfl (by linarith : _ ≤ p-1/8+1))
      unfold net
      linarith only [h L, mul_nonneg he z, mul_le_mul_of_nonneg_left
        (P.margin_mass_le (by norm_num) (by norm_num) w) hm]
    rw [← net_scales s X]
    refine (net_ext hf tr.ext).trans (add_le_add ?_ ?_)
    · exact (net_ext hf cut.ext).trans (add_le_of_nonpos_right loss)
    · calc
        _ ≤ M*17 * P.mass I := by
          have z := P.turnIm_nonneg_closed (hi.widen (by linarith : p-1/8 ≤ _) (by linarith))
          have b := (abs_le.mp (P.turnIm_le_mass_abs (p+1/2-1) I)).1
          unfold net
          linarith only [h I, mul_nonneg he z, mul_le_mul_of_nonneg_left b hm]
        _ ≤ M*17 * (4 * P.rk (p-1/8) (a.β.app X)) :=
          mul_le_mul_of_nonneg_left (by
            rw [← eri]
            simpa using P.mass_le_r_margin (δ := 1/4) (p := p-1/8) (by norm_num) (by norm_num)
              (hi.widen (by linarith) (by linarith))) (by positivity)
        _ ≤ _ := by
          have w := P.change_rk16 (a.β.app X) (ge.weaken (by linarith : p+1/16 ≤ _))
            (P.low_mono low (by linarith)) P zero_le_one (by simp) (p-1/8)
          linarith only [mul_le_mul_of_nonneg_left w hm]
  · obtain ⟨_,_,d⟩ := cut.ext
    rw [← s.rank _ _ hx]
    exact rank_drop t d tr (P.low_mono cut.low (by linarith)) (P.low_mono hi.2 (by linarith))
      (by rw [← eq, ← Category.assoc, tr.comp, zero_comp])

/-- The reverse doubling lemma. -/
public lemma double (t : Tight P a) (s : Scales P a f r)
    (hm : 0 < M) (hf : IsCharge f) (h : ∀ X, |f X| ≤ M * P.mass X)
    (hb : 0 < b) (he : 0 < e) (hd : 0 ≤ D)
    (hds : 2*10^6*M*b ≤ D^2)
    (prev : Estimate P (a*a) f (7/16) b e) :
    Estimate P a f (1/8) D (17*e) := by
  have aux (p : ℝ) : ∀ X, P.Icc (p+7/16) (p+1/2) X →
      net P f M e p X ≤ (D/16) * P.rk p (a.β.app X) := by
    refine coefficient s.pos (by positivity : 0 < 17*4*16*M) hb (by positivity)
      (by linarith only [hds, mul_pos hm hb]) _ _ _ (fun X => P.rk p ((a*a).β.app X))
      (fun _ => P.rk_nonneg ..) (fun _ => P.rk_nonneg ..) ?_ (fun X => net_step t s he.le hm.le hf h)
    intro X hx
    have u := P.turnIm_nonneg_closed (hx.widen (by linarith : p+1/2-1 ≤ _) (by linarith))
    have v := P.margin_mass_le (δ := 1/16) (p := p-1/8) (by norm_num) (by norm_num)
      (hx.widen (by linarith) (by linarith))
    unfold net
    linarith only [prev (hx.widen le_rfl (by linarith)), mul_nonneg hm.le u,
      mul_le_mul_of_nonneg_left v he.le]
  let δ := min (1/16) (e / (64*M))
  refine by_narrow t hf hd (by unfold δ; positivity : 0 < δ) ?_
  intro p q _ kq X ge hx
  have small : δ ≤ 1/16 := min_le_left ..
  have est := aux (q-1/2) X (hx.widen (by linarith) (by linarith))
  have k := P.change_rk16 (a.β.app X) ((t.src.ge ge).weaken (by linarith : p+1/16 ≤ _))
    (P.low_mono (t.dst.low hx.2) (by linarith)) P zero_le_one (by simp) (q-1/2)
  have slim := (abs_le.mp (P.turnIm_end_le hx (by linarith))).1
  have fee := (le_div_iff₀ (by positivity : 0 < 64*M)).mp (show δ ≤ e / (64*M) from min_le_right ..)
  have opp : turnIm (q-1/2+1/2-1) (P.Z X) = - turnIm q (P.Z X) := by
    have := turnIm_add_one (q-1) (P.Z X)
    rw [sub_add_cancel] at this
    rw [this, neg_neg, sub_add_cancel]
  unfold net at est
  rw [opp] at est
  linarith only [est, mul_le_mul_of_nonneg_right fee (P.mass_nonneg X),
    mul_le_mul_of_nonneg_left slim hm.le, mul_le_mul_of_nonneg_left k hd,
    mul_le_mul_of_nonneg_left ((abs_le.mp (P.turnIm_le_mass_abs (q-1/2-1/8) X)).2) he.le]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal

/-!
# Full-path bootstrap

To back-propagate to a fixed rung n, target bounds at successive rungs n+k.
The allowed mass error shrinks geometrically and the allowed rank coefficient
grows doubly exponentially. Eventually even a very bad power-type estimate
suffices.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal

open CategoryTheory Filter

variable {C : TriCat.{0}}
variable {P : ℕ → Price C} {s : ℕ} {a : Bow C} {f : C → ℝ}
variable {M b e : ℝ}

lemma Ladder.pull (t : Ladder P s a) (hf : IsCharge f)
    (hb : 0 < b) (he : 0 < e) (n : ℕ)
    (h : Estimate (P (s*(n+1))) (a ^ (2^(n+1) : ℕ)) f (7/16) b e) :
    Estimate (P (s*n)) (a ^ (2^(n+1) : ℕ)) f (7/16) (32^s*b) (2^s*e) := by
  suffices ∀ k i, s*n ≤ i → i+k = s*(n+1) →
      Estimate (P i) (a ^ (2^(n+1) : ℕ)) f (7/16) (32^k*b) (2^k*e) from
    this s _ le_rfl (by ring)
  intro k
  induction k with
  | zero =>
    intro i _ eq
    rw [Nat.add_zero] at eq
    simpa [eq]
  | succ k ih =>
    intro i hi eq
    rw [pow_succ' _ k, pow_succ' _ k, mul_assoc, mul_assoc]
    exact ((t.adj i).pull (t.next n i hi) hf (by positivity) (by positivity)
      (ih (i+1) (by omega) (by omega))).mono (by norm_num) le_rfl le_rfl

lemma Ladder.mass (t : Ladder P s a) (hm : 0 < M) (h : ∀ X, |f X| ≤ M * (P 0).mass X)
    (m : ℕ) (X : C) : |f X| ≤ M * 2^m * (P m).mass X := by
  induction m with
  | zero => simpa using h X
  | succ m ih =>
    rw [pow_succ]
    linarith only [ih, mul_le_mul_of_nonneg_left ((t.adj m).mass_ge X)
      (by positivity : 0 ≤ M*2^m)]

lemma grows (b : ℝ) (hb : 0 < b) (n : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ᶠ k in atTop, b^(n+k) ≤ c * 2^(2^k : ℕ) := by
  let x k := c * 2^(2^k : ℕ) / b^(n+k)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (2*b) (by norm_num : (1:ℝ) < 2)
  have step i (hi : k ≤ i) : x i * 2 ≤ x (i+1) := by
    have hki := hk.le.trans (pow_le_pow_right₀ (by norm_num) (le_trans hi
      (Nat.lt_two_pow_self.le : i ≤ 2^i)))
    dsimp [x]
    rw [← Nat.add_assoc, pow_succ, pow_mul, pow_succ b]
    have : 0 < b^(n+i) := by positivity
    field_simp
    linarith
  apply frequently_atTop.mpr
  intro i
  let j := max i k
  have xp : 0 < x j := by unfold x; positivity
  have lower d : x j * 2^d ≤ x (j+d) := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [pow_succ, ← mul_assoc, ← Nat.add_assoc]
      exact (mul_le_mul_of_nonneg_right ih (by norm_num)).trans (step _ (by unfold j; omega))
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt (1 / x j) (by norm_num : (1:ℝ) < 2)
  have u : 1 ≤ x (j+d) :=
    ((div_le_iff₀' xp).mp hd.le).trans (lower d)
  exact ⟨j+d, by unfold j; omega, (one_le_div (by positivity)).mp u⟩

public theorem bootstrap : Bootstrap := by
  intro C P s a f M t hf scale hm h rough n p X hx
  suffices ∀ ε : ℝ, 0 < ε →
      Estimate (P (s*n)) (a ^ (2^n : ℕ)) f (1/8) (cost s * M * 2^(s*n)) ε by
    rw [zero_mul, add_zero]
    refine le_of_forall_pos_le_add fun ε he => ?_
    have hp : 0 ≤ (P (s*n)).mass X := (P _).mass_nonneg X
    let d := 1 + (P (s*n)).mass X
    have dp : 0 < d := by unfold d; positivity
    refine (this (ε/d) (by positivity) hx).trans (add_le_add le_rfl ?_)
    rw [div_mul_eq_mul_div, div_le_iff₀ dp]
    exact mul_le_mul_of_nonneg_left (by unfold d; linarith) he.le
  clear p X hx
  intro ε he
  let z := cost s / 2
  let H : ℝ := 17 * 2^s
  let b k := z * M * 2^(s*(n+k)) * 2^(2^k : ℕ)
  let w (l : ℝ) (k : ℕ) := Estimate (P (s*(n+k))) (a ^ (2^(n+k) : ℕ)) f l (b k) (ε / H^k)
  have zp : 0 < z := by unfold z cost; positivity
  have H1 : 1 ≤ H := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))
  have Hp : 0 < H := by linarith
  have step k (prev : w (7/16) (k+1)) : w (1/8) k := by
    obtain ⟨r,hr⟩ := scale (n+k)
    have bp (i) : 0 < b i := by unfold b; positivity
    have u := t.pull hf (bp (k+1)) (by positivity : 0 < ε / H^(k+1)) (n+k) prev
    rw [pow_succ, pow_mul, sq] at u
    have ec : ε / H^k = 17 * (2^s * (ε / H^(k+1))) := by
      rw [← mul_assoc]
      change _ = H * _
      rw [pow_succ]
      field_simp
    unfold w
    rw [ec]
    refine double (t.tight _) hr (by positivity) hf (t.mass hm h _) (by
      have := bp (k+1); positivity) (by positivity) (bp k).le ?_ u
    have zlo : 2*10^6 * 32^s * 2^s ≤ z := by
      unfold z cost
      rw [mul_assoc, ← mul_pow, mul_div_right_comm]
      gcongr <;> norm_num
    unfold b
    rw [← Nat.add_assoc, show s*(n+k+1) = s*(n+k)+s by ring, pow_add, pow_succ _ k,
      pow_mul (2:ℝ) (2^k : ℕ)]
    convert mul_le_mul_of_nonneg_right zlo
      (by positivity : 0 ≤ z * (M * 2^(s*(n+k)) * 2^(2^k : ℕ))^2) using 1 <;> first | rfl | ring
  let d := min ε 1 / H
  have dp : 0 < d := by unfold d; positivity
  obtain ⟨q,qp,hq⟩ := rough d dp
  have tnd : Tendsto (fun k => n+k) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_add_left k n) tendsto_id
  obtain ⟨k,g,ks,hk⟩ := ((grows q qp n (by positivity : 0 < z*M)).and_eventually
    ((eventually_ge_atTop 1).and (tnd.eventually hq))).exists
  have terminal : w (7/16) k := by
    refine hk.mono le_rfl (g.trans ?_) ?_
    · exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity)
        (one_le_pow₀ (by norm_num))) (by positivity)
    · dsimp only [d]; rw [div_pow]
      gcongr
      · exact (pow_le_of_le_one (by positivity) (min_le_right ..) (by omega)).trans (min_le_left ..)
      · omega
  have bridge : ∀ j, 1 ≤ j → w (7/16) j → w (1/8) 0 := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact step 0
    | succ j h ih =>
      intro p
      exact ih ((step j p).mono (by norm_num) le_rfl le_rfl)
  have eq : b 0 = cost s * M * 2^(s*n) := by unfold b z; ring
  simpa [w,eq] using bridge k ks terminal

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal
