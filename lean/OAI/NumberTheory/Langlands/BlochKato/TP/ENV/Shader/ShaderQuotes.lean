module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Shader
import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Moves
import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Scalar

/-!
# Quotes from local BKF data

The congruence law `Moves` gives `Quotes` directly at the center
(a common cutoff, shifted by the alignment index). Then multiply
by leg maps on the left and right (`via`) for the general recipe.
This includes an explicit left multiplier useful when leaf cutoffs
coincide (`quotes_of_moves`).

`plus` and `minus`: get central quotes by powering the
(potentially inverse) Tate transportation unit. Proof reduces to
specializing to a ring of one mask color.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Shader

open ArithmeticGeometry.Langlands

open BKF

variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
  {R : Type} [CommRing R] {T : Test p R} {S : Shader p I}
  {i k : ℤ} {ax cx ay cy : Cut} {c : R} {F : Matrix I I R}

/-- Movement between cutoffs. -/
def legMap (S : Shader p I) (a b a' b' : Cut) : Matrix I I (AinfC p) :=
  jump p b' b ^ S.n • S.up a a'

def LegCompat (S : Shader p I) : Prop :=
  ∀ {a a'}, (¬S.idle → a ≤ a') → S.up a a' * S.pm a = S.pm a'

theorem Good.legCompat (s : S.Good) : S.LegCompat := by
  intro a a' h
  by_cases e : S.idle
  · simp [pm, s.up_idle e]
  · exact s.up_comp bot_le (h e)

private theorem leg_neg {b b'} (h : S.n ≠ 0 → b' ≤ b) :
    S.qm b' * jump p b' b ^ S.n = S.qm b := by
  unfold qm
  by_cases e : S.n = 0
  · simp [e]
  · rw [← mul_pow, δ_mul_jump p (h e)]

theorem Quotes.root (q : S.Quotes T i ax cx ay cy c F) (s : S.LegCompat)
    {a b} (ha : ¬S.idle → ax ≤ a) (hb : S.n ≠ 0 → b ≤ cx) :
    S.Quotes T i a b ay cy c ((S.legMap ax cx a b).map T.x * F) := by
  intro m U L hL
  dsimp only
  have e := (CongMat.refl (A := (S.up ax a).map T.xl)).mul (q m U L hL)
  simp only [Matrix.mul_smul, ← Matrix.mul_assoc] at e
  rw [← Matrix.map_mul, s ha] at e
  rw [Matrix.map_mul, mmap_comp, legMap, mmap_smul, Matrix.smul_mul, Matrix.smul_mul]
  rw [smul_smul (T.xl _)]
  change CongMat _ (_ • (T.xl (S.qm b) * T.xl _) • _) _
  rw [← map_mul, leg_neg hb]
  exact e

theorem Quotes.leaf (q : S.Quotes T i ax cx ay cy c F) (s : S.LegCompat)
    {a b} (ha : ¬S.idle → a ≤ ay) (hb : S.n ≠ 0 → cy ≤ b) :
    S.Quotes T i ax cx a b c
      (F * (S.legMap a b ay cy).map (T.y.comp (phi p (-i)).toRingHom)) := by
  intro m U L hL
  dsimp only
  let y := T.yl.comp (phi p (-i)).toRingHom
  change CongMat _ (_ • _ • (_ * (S.pm a).map y)) (_ • _ • y (S.qm b) • _)
  rw [Matrix.map_mul, mmap_comp, Matrix.mul_assoc]
  change CongMat _ (_ • _ • (_ * ((S.legMap _ _ _ _).map y * _))) _
  let z := y (jump p cy b ^ S.n)
  rw [← Matrix.map_mul, legMap, Matrix.smul_mul, s ha, mmap_smul, Matrix.mul_smul,
    ← leg_neg hb, map_mul, mul_comm (y (S.qm cy)), mul_smul]
  rw [smul_comm (T.xl _) z, smul_comm (T.mask _) z, smul_comm (T.loc c) z,
    smul_comm (T.mask _) z]
  exact (q m U L hL).smul z

theorem Quotes.via (q : S.Quotes T i k k ↑(k + i : ℤ) ↑(k + i : ℤ) c F)
    (s : S.LegCompat) (v : S.Via i ax cx ay cy k) :
    S.Quotes T i ax cx ay cy c
      ((S.legMap k k ax cx).map T.x * F *
        (S.legMap ay cy ↑(k + i : ℤ) ↑(k + i : ℤ)).map (T.y.comp (phi p (-i)).toRingHom)) :=
  (q.root s (fun h => (v.pos h).1) (fun h => (v.neg h).1)).leaf s
    (fun h => (v.pos h).2) (fun h => (v.neg h).2)

private theorem shift (k i : ℤ) : phi p (-i) (δ p ↑(k + i : ℤ)) = δ p ↑k := by
  rw [phi_δ, ← WithBot.coe_add, add_neg_cancel_right]

section

variable {K : Kit p I} {M : Matrix I I T.S}

theorem legCompat_ofKit (b : K.Basic) : (ofKit K).LegCompat :=
  fun h => b.up_comp bot_le (h id)

theorem quotes_of_moves_center (b : K.Basic)
    (m : K.Moves T k M) (e : F.map T.loc = T.loc c • M) :
    (ofKit K).Quotes T i k k ↑(k + i : ℤ) ↑(k + i : ℤ) c F := by
  have a : (K.up ⊥ ↑(k + i : ℤ)).map (phi p (-i)).toRingHom = K.up ⊥ k := by
    change Matrix.map _ (phi p (-i)) = _
    rw [b.phi_up _ bot_le, ← WithBot.coe_add, add_neg_cancel_right]
    rfl
  intro n U L hL
  dsimp only [pm, qm, ofKit]
  rw [e, ← mmap_comp, a, map_pow, map_pow, shift, map_pow,
    Matrix.smul_mul, smul_comm (_ ^ K.n) (T.loc c), smul_comm (T.mask U) (T.loc c),
    smul_comm (T.mask U) (T.loc c)]
  exact (m n U L hL).smul _

theorem quotes_of_moves (b : K.Basic) (hx : ↑k ≤ ax) (hc : cx ≤ ↑k)
    {L : Matrix I I R} (m : K.Moves T k M) (e : L.map T.loc = T.loc c • M) :
    (ofKit K).Quotes T i ax cx ↑(k + i : ℤ) ↑(k + i : ℤ) c
      ((jump p cx k ^ K.n • K.up k ax).map T.x * L) :=
  (quotes_of_moves_center b m e).root (legCompat_ofKit b) (fun _ => hx) (fun _ => hc)

theorem good_ofKit (h : K.Sound.{0}) : (ofKit K).Good where
  continuous := h.continuous
  up_self := h.up_self
  up_comp := h.up_comp
  up_dn := h.up_dn
  dn_up := h.dn_up
  w_idle h := False.elim h
  up_idle h := False.elim h
  quotes := by
    intro R _ T s i ax cx ay cy k v hk _ _ c hr hg hc
    obtain ⟨_, tr⟩ := h.transport T s hk
    obtain ⟨_, e⟩ := tr.clear (.inr ⟨_, _, hr, hg, hc⟩)
    exact ⟨_, (quotes_of_moves_center h.toBasic tr.moves e).via (legCompat_ofKit h.toBasic) v⟩

end

section Tate

private theorem quoteScalar (s : T.Sound) {Q : Shader p Unit} {u : R}
    (e : ∀ {B : Type} [CommRing B], IsNilpotent (p : B) →
      ∀ (f : T.S →+* B) g, T.Color f g →
        f (T.xl (Q.qm cx)) * f (T.loc u) * f (T.yl (phi p (-i) (Q.pm ay () ()))) =
        f (T.yl (phi p (-i) (Q.qm cy))) * f (T.xl (Q.pm ax () ())) *
          f (T.coeff (Q.ρ g () ()))) :
    Q.Quotes T i ax cx ay cy c ((c * u) • 1) := by
  intro n U L hL
  dsimp only
  apply CongMat.check
  intro B _ φ hφ
  apply s.checkMat φ
  intro C _ l g hc
  let f := l.comp φ
  rw [mmap_comp, mmap_comp]
  ext ⟨⟩ ⟨⟩
  change f _ = f _
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fintype.sum_unique,
    Matrix.map_apply, Matrix.one_apply_eq, mul_one, map_mul]
  change f _ * (f _ * (f _ * f _ * f (T.yl (phi p (-i) (Q.pm ay () ()))))) = _
  by_cases hg : g ∈ U
  · have hp : (p : C) ^ n = 0 := by simpa using congrArg l hφ
    have er := (hL g hg).spec (f.comp T.coeff) (by simpa using hp)
    have eq := e ⟨n, hp⟩ f g hc
    rw [← show f (T.coeff (Q.ρ g () ())) = f (T.coeff (L () ())) from Matrix.ext_iff.mpr er _ _]
    linear_combination f (T.mask U) * f (T.loc c) * eq
  · rw [show f (T.mask U) = 0 from s.color_zero hc hg, zero_mul, zero_mul]

variable {K : Kit p Unit} {a : Rˣ}

private theorem scalarRelation (b : K.Basic) (t : K.Tate)
    (m : K.Moves T k (T.loc a.val • 1))
    {B : Type} [CommRing B] (hp : IsNilpotent (p : B)) (f : T.S →+* B)
    (g : Gp p) (hc : T.Color f g) :
    f (T.loc a.val) * f (T.yl (δ p k)) = f (T.xl (δ p k)) *
      f (T.coeff (cyclo ℚ_[p] p g).val) := by
  have e := m.eval b hp f hc
  simp only [t.n, pow_zero, t.up bot_le, jump_bot, t.ρ, mmap_smul, mmap_one,
    Matrix.smul_mul, Matrix.one_mul, smul_smul] at e
  simpa only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, one_mul, RingHom.comp_apply]
    using Matrix.ext_iff.mpr e () ()

theorem quotes_plus_center (b : K.Basic) (t : K.Tate) (s : T.Sound) (n : ℕ)
    (m : K.Moves T k (T.loc a.val • 1)) :
    (plus p n).Quotes T i k k ↑(k + i : ℤ) ↑(k + i : ℤ) c ((c * a.val ^ n) • 1) := by
  apply quoteScalar s
  intro B _ hp f g hc
  simp only [plus, square_apply, qm, pm, jump_bot, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
    mul_one, pow_zero, map_pow, map_one, one_mul, zpow_natCast, Units.val_pow_eq_pow_val, shift]
  rw [← mul_pow, ← mul_pow, scalarRelation b t m hp f g hc]

private theorem dual {B : Type} [CommRing B] {x y u v w z : B}
    (e : u * y = x * w) (p : u * v = 1) (q : w * z = 1) : x * v = y * z := by
  linear_combination -v * z * e + y * z * p - x * v * q

theorem quotes_minus_center (b : K.Basic) (t : K.Tate) (s : T.Sound) (n : ℕ)
    (m : K.Moves T k (T.loc a.val • 1)) :
    (minus p n).Quotes T i k k ↑(k + i : ℤ) ↑(k + i : ℤ) c ((c * (a⁻¹).val ^ n) • 1) := by
  apply quoteScalar s
  intro B _ hp f g hc
  simp only [minus, square_apply, qm, pm, Matrix.one_apply_eq,
    mul_one, map_pow, map_one, zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, shift]
  rw [← mul_pow, ← mul_pow]
  congr 1
  apply dual (scalarRelation b t m hp f g hc)
  all_goals rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]

private theorem plus_comp (n : ℕ) {l u v : Cut} (h : l ≤ u) (g : u ≤ v) :
    (plus p n).up u v * (plus p n).up l u = (plus p n).up l v := by
  simp only [plus]
  rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_comm (_ ^ n), ← mul_pow,
    jump_mul_jump p h g]

theorem legCompat_plus (n : ℕ) : (plus p n).LegCompat :=
  fun h => plus_comp n bot_le (h id)

theorem legCompat_minus (n : ℕ) : (minus p n).LegCompat :=
  fun _ => one_mul 1

theorem good_plus (h : K.Sound.{0}) (t : K.Tate) (n : ℕ) : (plus p n).Good where
  continuous := continuous_square ..
  up_self _ := by simp [plus]
  up_comp := plus_comp n
  up_dn _ := mul_one _
  dn_up _ := one_mul _
  w_idle h := False.elim h
  up_idle h := False.elim h
  quotes := by
    intro R _ T s i ax cx ay cy k v hk _ _ c _ _ _
    obtain ⟨_, tr⟩ := t.transport h s hk
    exact ⟨_, (quotes_plus_center h.toBasic t s n tr.moves).via (legCompat_plus n) v⟩

theorem good_minus (h : K.Sound.{0}) (t : K.Tate) (n : ℕ) : (minus p n).Good where
  continuous := continuous_square ..
  up_self _ := rfl
  up_comp _ _ := one_mul _
  up_dn _ := by simp [minus]
  dn_up _ := by simp [minus]
  w_idle _ := rfl
  up_idle _ _ _ := rfl
  quotes := by
    intro R _ T s i ax cx ay cy k v hk _ _ c _ _ _
    obtain ⟨_, tr⟩ := t.transport h s hk
    exact ⟨_, (quotes_minus_center h.toBasic t s n tr.moves).via (legCompat_minus n) v⟩

end Tate
end OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Shader
