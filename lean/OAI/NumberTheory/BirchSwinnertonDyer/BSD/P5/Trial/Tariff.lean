module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial.Radius.Radius

/-!
# Two-rate tariffs

For size `v ≥ 1`, parameter `1 ≤ r ≤ v`, budget `B ≥ v`:
* at all precisions `t ≥ B`, log radius polynomial in `t`;
* for fixed `M ≥ 1` and `r` sufficiently large (depending only
  on `M`), log radius at precision `Mv` is `O_M(B)`.

We use `B = v² / (1+log r)` plus an extra charge as needed.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial
open _root_.CategoryTheory CategoryTheory Real _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.Real.Bound

variable {C : Type*} [Category* C] [Preadditive C] [Price C]
variable {X Y Z : C} {f : X ⟶ Y}

structure Quote (f : X ⟶ Y) (a t : ℝ) : Prop where
  nn : 0 ≤ a
  price : price f a (exp (-t))

namespace Quote

variable {a b t u : ℝ}

lemma mono (h : Quote f a t) (ab : a ≤ b) (tu : u ≤ t) : Quote f b u :=
  ⟨h.nn.trans ab,price_mono h.price ab (exp_le_exp.mpr (by linarith))⟩

lemma neg (h : Quote f a t) : Quote (-f) a t :=
  ⟨h.nn,price_neg h.price⟩

lemma zero (ha : 0 ≤ a) : Quote (0 : X ⟶ Y) a t :=
  ⟨ha,price_mono (price_zero _) le_rfl (exp_pos _).le⟩
lemma id (ha : 0 ≤ a) : Quote (𝟙 X) a t :=
  ⟨ha,price_mono (price_id _) ha (exp_pos _).le⟩

lemma double (t : ℝ) : exp t + exp t ≤ exp (t+1) := by
  rw [exp_add,← mul_two]
  gcongr
  linarith [add_one_le_exp 1]

lemma comp (h : Quote f a t) {g : Y ⟶ Z} (k : Quote g b t) :
    Quote (f ≫ g) (a+b) (t-1) :=
  ⟨add_nonneg h.nn k.nn,price_mono (price_comp h.price k.price) le_rfl
    ((double _).trans (exp_le_exp.mpr (by linarith)))⟩

lemma add (h : Quote f a t) {g : X ⟶ Y} (k : Quote g b t) :
    Quote (f+g) (a+b+1) (t-1) :=
  ⟨add_nonneg (add_nonneg h.nn k.nn) zero_le_one,price_mono (price_add h.price k.price
    (le_trans (by gcongr <;> linarith [h.nn,k.nn]) (double _))) le_rfl
    ((double _).trans (exp_le_exp.mpr (by linarith)))⟩

lemma nsmul (h : Quote f a t) {n : ℕ} (hn : 0 < n) (hb : log n ≤ b) :
    Quote (n • f) (a+b) t := by
  have p : BSD.P5.Price.price (n • 𝟙 Y) b 0 := by
    simpa using price_sum (F := fun _ => 𝟙 Y) (S := Finset.range n)
      (t := b) (s := fun _ => 0) (b := fun _ => 0)
      (fun _ _ => price_id _) (by simpa using (log_le_iff_le_exp (by positivity)).mp hb)
  exact ⟨add_nonneg h.nn ((log_nonneg (by exact_mod_cast hn)).trans hb),
    by simpa using price_comp h.price p⟩

end Quote

structure Dial where
  v : ℝ
  r : ℝ
  one : 1 ≤ r
  rv : r ≤ v

namespace Dial
variable (d : Dial)

def reward := d.v ^ 2 / (1 + log d.r)
lemma size : 1 ≤ d.v := d.one.trans d.rv
lemma pos : 0 < d.v := zero_lt_one.trans_le d.size
lemma rp : 0 < d.r := zero_lt_one.trans_le d.one
lemma den_one : 1 ≤ 1 + log d.r := le_add_of_nonneg_right (log_nonneg d.one)
lemma den_pos : 0 < 1 + log d.r := zero_lt_one.trans_le d.den_one
lemma earns : d.v ≤ d.reward := by
  rw [reward,sq,le_div_iff₀ d.den_pos]
  have := d.pos
  gcongr
  linarith [log_le_sub_one_of_pos d.rp, d.rv]
lemma enough : 1 ≤ d.reward := d.size.trans d.earns
lemma upper : d.reward ≤ d.v ^ 2 := div_le_self (sq_nonneg _) d.den_one

lemma weight {δ : ℝ} (small : δ ≤ 1/2) :
    d.v * d.r ^ δ ≤ 2*d.reward := by
  have vp := d.pos
  have ds : d.r ^ δ ≤ √d.r := by
    rw [sqrt_eq_rpow]; exact rpow_le_rpow_of_exponent_le d.one small
  have den : 1 + log d.r ≤ 2 * √d.r := by
    have h := log_le_sub_one_of_pos (sqrt_pos.mpr d.rp)
    rw [log_sqrt d.rp.le] at h
    linarith
  rw [reward, ← mul_div_assoc, le_div_iff₀ d.den_pos]
  have p := d.den_pos
  calc
    _ ≤ (d.v * √d.r) * (2 * √d.r) := by gcongr
    _ = 2*d.v*(√d.r)^2 := by ring
    _ ≤ _ := by rw [sq_sqrt d.rp.le]; nlinarith [d.rv]

end Dial

structure Tariff where
  cap : Growth
  fee : ℝ → ℝ
  nn (M) : 0 ≤ fee M
  bar : ℝ → ℝ

namespace Tariff

/-- Tariff cover. Budget lower bound included for convenience. -/
structure For (T : Tariff) (d : Dial) (B : ℝ) (f : X ⟶ Y) : Prop where
  base : 1 ≤ B
  high (t) : B ≤ t → Quote f (T.cap t) t
  ray (M) : 1 ≤ M → T.bar M ≤ d.r → Quote f (T.fee M * B) (M*d.v)

def merge (T S : Tariff) : Tariff where
  cap := (T.cap + S.cap + Growth.const 1).comp (Growth.id + Growth.const 1)
  fee M := T.fee (M+1) + S.fee (M+1) + 1
  nn _ := add_nonneg (add_nonneg (T.nn _) (S.nn _)) zero_le_one
  bar M := max (T.bar (M+1)) (S.bar (M+1))

namespace For

variable {T S : Tariff} {d : Dial} {B : ℝ}

lemma mono (h : T.For d B f) {B'} (le : B ≤ B') : T.For d B' f :=
  ⟨h.base.trans le,fun _ ht => h.high _ (le.trans ht), fun _ hM ok =>
    (h.ray _ hM ok).mono (mul_le_mul_of_nonneg_left le (T.nn _)) le_rfl⟩

lemma zero (b : 1 ≤ B) : T.For d B (0 : X ⟶ Y) :=
  ⟨b,fun _ _ => .zero (T.cap.nonneg _),fun _ _ _ =>
    .zero (mul_nonneg (T.nn _) (zero_le_one.trans b))⟩

lemma neg (h : T.For d B f) : T.For d B (-f) :=
  ⟨h.base,fun t e => (h.high t e).neg, fun M m r => (h.ray M m r).neg⟩

lemma via (h : T.For d B f) {U V : C} {g : U ⟶ V} (k : S.For d B g)
    {W : C} {j : W ⟶ Z}
    (pay : ∀ {a b t}, Quote f a t → Quote g b t → Quote j (a+b+1) (t-1)) :
    (T.merge S).For d B j := by
  refine ⟨h.base,fun t ht => ?_, fun M m r => ?_⟩
  · have le : B ≤ t+1 := by linarith
    simpa [merge,max_eq_right (zero_le_one.trans (h.base.trans ht))] using
      pay (h.high _ le) (k.high _ le)
  · rw [merge] at r
    obtain ⟨r₁,r₂⟩ := max_le_iff.mp r
    have m' : 1 ≤ M+1 := by linarith
    refine (pay (h.ray _ m' r₁) (k.ray _ m' r₂)).mono ?_ (by linarith [d.size])
    simp only [merge]; linarith [h.base]

lemma comp (h : T.For d B f) {g : Y ⟶ Z} (k : S.For d B g) :
    (T.merge S).For d B (f ≫ g) :=
  h.via k (fun p q => (p.comp q).mono (by linarith) le_rfl)

lemma add (h : T.For d B f) {g : X ⟶ Y} (k : S.For d B g) :
    (T.merge S).For d B (f + g) :=
  h.via k (fun p q => p.add q)

lemma sub (h : T.For d B f) {g : X ⟶ Y} (k : S.For d B g) :
    (T.merge S).For d B (f - g) := by rw [sub_eq_add_neg]; exact h.add k.neg

lemma left (h : T.For d B f) : (T.merge S).For d B f := by
  simpa using h.add (zero (T := S) h.base)
lemma right (h : T.For d B f) : (S.merge T).For d B f := by
  simpa using (zero (T := S) h.base).add h

end For

def scalar (c : ℝ) : Tariff where
  cap := Growth.const c * Growth.id
  fee _ := |c|
  nn _ := abs_nonneg _
  bar _ := 0

lemma scalar_for {c B : ℝ} (X : C) (d : Dial) (b : 1 ≤ B)
    {n : ℕ} (hn : 0 < n) (h : log n ≤ c * B) :
    (scalar c).For d B (n • 𝟙 X) := by
  have bp := zero_le_one.trans b
  have low (t) : Quote (n • 𝟙 X) (|c| * B) t := by
    rw [← zero_add (|c| * B)]
    exact (Quote.id le_rfl).nsmul hn (h.trans (by gcongr; apply le_abs_self))
  refine ⟨b,fun t ht => (low t).mono ?_ le_rfl, fun _ _ _ => low _⟩
  simp [scalar,max_eq_right (bp.trans ht)]; gcongr

end Tariff

namespace Radius

lemma slope (R : Radius .lin) (M) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ v, 1 ≤ v → R.fee v (M*v) ≤ c*v := by
  obtain ⟨c,hc,h⟩ := R.rate_fee (Lin.refl _) ((Lin.refl _).const_mul M)
  refine ⟨2*c,by positivity,fun v hv => (le_abs_self _).trans ((h v).trans ?_)⟩
  rw [abs_of_pos (zero_lt_one.trans_le hv)]
  nlinarith

lemma tariff (R : Radius .lin) :
    ∃ T : Tariff, ∀ {X Y : C} {d : Dial} {B}, d.v ≤ B →
      ∀ {f : X ⟶ Y}, R.For B f → T.For d B f := by
  choose c hc h using R.slope
  obtain ⟨P,hP⟩ := R.poly
  let Q := P.comp (Growth.id + Growth.id)
  refine ⟨⟨Q,c,hc,fun _ => 0⟩,
    fun {X Y d B} ge {f} p => ⟨d.size.trans ge, fun t ht => ?_, fun M m _ => ?_⟩⟩
  · have b := (d.pos.trans_le ge).le
    refine ⟨Q.nonneg _,price_mono (p t) ((hP _ _).trans ?_) le_rfl⟩
    simp [Q,max_eq_right (b.trans ht),abs_of_nonneg b,abs_of_nonneg (b.trans ht)]
    exact P.mono (by linarith)
  · exact ⟨mul_nonneg (hc _) (d.pos.trans_le ge).le,price_mono (p (M*B))
      (h _ _ (d.size.trans ge)) (exp_le_exp.mpr (by nlinarith))⟩

end Radius
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial
