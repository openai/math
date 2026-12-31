module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital.Band.ReadPair
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital.Stationary
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital.Branch
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Screen.Valid.ScreenBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Physical

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital.Tone.Shot
import OAI.NumberTheory.Langlands.PlacesRational
import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-! # Horizontal cyclotomic row -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital

open ArithmeticIntersections Meters EN _root_.NumberField TimeGroup _root_.Filter Topology

variable {B : Base} {N : Sky finiteKit B.R} {T : PlaceTower}
variable (Q : Sky.Screen B N (Physical.script T))

namespace Band

variable {q : Nat.Primes} (β : Band q)
variable (m : ℕ) {i : ℕ}

/-- Row shot varying on motion group. -/
def lyric (x : 𝓞 (T.K i)) (s : ℝ) (z : TimeGroup Gal(T.K i/ℚ)) :
    State N.gen (leaf q m) :=
  Q.shot (β.riff m (z.2⁻¹ • x) (s + z.1.toAdd))

/-- Playing physical shots on sectors at level i. -/
def Lacuna (i : ℕ) (w : ℝ) : Prop :=
  ∀ (p : Nat.Primes) (v : AbovePrime (T.K i) p),
    let σ := B.place (T.K i) (.finite v.val)
    ∃ M : PhysicalModel p (N.loc σ), M.Valid w ∧ ∀ x s t, 0 < t →
      M.IsReading (β.riff m x s) (branchEmb T le_rfl v) t
        (N.sun σ (dilate t (Q.shot (β.riff m x s))))
variable {Q β m} {w : ℝ}

lemma lyric_fixed {n : ℕ} [NeZero n] (x : 𝓞 (T.K i)) (hx : IsPrimitiveRoot (x : T.K i) n)
    (s : ℝ) (z) (g : Gal(T.K i/ℚ)) (hg : g (x:T.K i) = x) :
    β.lyric Q m x s (z * (1,g)) = β.lyric Q m x s z := by
  rw [lyric, lyric, Prod.snd_mul, fixes_coeff hx _ g hg]
  rw [Prod.fst_mul, mul_one]

lemma lyric_cheap (k : Q.Valid Set.univ Physical.rate w)
    (x : 𝓞 (T.K i)) (s : ℝ) (z) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in atTop, N.height (β.lyric Q m x s (z * tauBack t)) ≤ ↑ε := by
  obtain ⟨b,hb⟩ := β.cheap m (z.2⁻¹ • x)
  have he : Tendsto (fun t => Real.exp (s + (z.1.toAdd + -t))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_atBot_add_const_left _ _ (tendsto_atBot_add_const_left _ _ tendsto_neg_atTop_atBot))
  have ht := (he.mul_const b).const_mul w
  rw [zero_mul, mul_zero] at ht
  filter_upwards [ht.eventually_le_const hε] with t ht'
  rw [lyric, Prod.snd_mul, tauBack_snd, mul_one]
  exact (k.height _ _ (hb _)).trans (EReal.coe_le_coe ht')

variable [∀ p : Nat.Primes, Fr.ShapeAPI p] [Digit.CatalystAPI]

lemma lyric_lag (k : β.Lacuna Q m i w) {n : ℕ} (x : 𝓞 (T.K i)) (hx : x ^ (q.val ^ n) = 1)
    (s : ℝ) (z) {p : Nat.Primes} (h : p ≠ q) (v : AbovePrime (T.K i) p) :
    let σ := N.sun (B.place (T.K i) (.finite v.val))
    let t := Real.exp (β.a + s) * scale z * deltaPrime p
    σ (dilate t (β.lyric Q m x s z)) =
      σ (dilate t (β.lyric Q m x s (Horizontal.lag (T.K i) z v (logPrime p)))) := by
  have hp' : 1 < (p.val : ℝ) := by exact_mod_cast p.prop.one_lt
  have hp : 0 < (p.val : ℝ) := zero_lt_one.trans hp'
  obtain ⟨M,hm,r⟩ := k p v
  intro σ t
  have ht : 0 < t := mul_pos (mul_pos (Real.exp_pos _) (scale_pos _))
    (div_pos (Real.log_pos hp') hp)
  let y := Horizontal.lag (T.K i) z v (logPrime p)
  refine β.riff_lag (s:=s + z.1.toAdd) (s':=s + y.1.toAdd) (c:=z.2⁻¹ • x)
    (c':=y.2⁻¹ • x) hm ht.le (r _ _ _ ht) (r _ _ _ ht) ?_ ?_ ?_
  · unfold y
    rw [Horizontal.lag, Prod.snd_mul, mul_inv_rev, mul_smul, inv_inv,
      frob_coeff v h (n:=n), map_pow]
    rw [← smul_pow', hx, smul_one]
  · exact (add_assoc s z.1.toAdd _).symm
  · change Real.exp (-(β.a + (s + (z.1.toAdd + -Real.log p.val)))) *
      (Real.exp _ * Real.exp _ * (Real.log p.val / p.val)) ≤ Real.log p.val
    rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add]
    ring_nf
    rw [Real.exp_log hp, mul_assoc, mul_inv_cancel₀ hp.ne', mul_one]

theorem lyric_wave [N.Good]
    (hQ : Q.Valid Set.univ Physical.rate w) (k : β.Lacuna Q m i w)
    {n : ℕ} (x : 𝓞 (T.K i)) (hx : x ^ (q.val ^ n) = 1)
    (s : ℝ)
    (recess : ∀ (v : B.R.Place) {A} (x y : State N.gen A),
      N.height x < ⊤ → N.height y < ⊤ →
      Tendsto (fun t => dist (N.sun v (dilate t x)) (N.sun v (dilate t y)) / t)
        atTop (𝓝 (dist x y))) :
    Horizontal.Wave B N (T.K i) (β.lyric Q m x s) := by
  refine stationary ?_ (lyric_cheap hQ x s) (Real.exp_pos (β.a + s)) (logPrime q)
    (fun z p hp => lyric_lag k x hx s z (fun h => hp.ne (congrArg _ h.symm)))
  let p : Nat.Primes := ⟨3, by decide⟩
  have hd : 0 < Digit.logP p - Real.log 2 :=
    sub_pos.mpr (Real.log_lt_log (by norm_num) (by norm_num [p]))
  obtain ⟨v⟩ : Nonempty (AbovePrime (T.K i) p) := by
    obtain ⟨u,hu⟩ := FinPlace.p_surjective (K:=T.K i) p
    exact ⟨u,hu⟩
  obtain ⟨M,hm,r⟩ := k p v
  have hw := hQ.pos
  intro ε hε
  refine ⟨min _ (ε^2/(4*w)), lt_min hd (by positivity), fun z h hh => ?_⟩
  rw [lyric, lyric, Prod.snd_mul, tauBack_snd, mul_one]
  let a := s + z.1.toAdd
  let b := s + (z.1.toAdd + -h)
  have he : |b-a| = |h| := by
    rw [show b-a = -h by unfold b a; ring, abs_neg]
  refine le_of_tendsto (recess (B.place (T.K i) (.finite v.val)) _ _
    (hQ.shot_finite _) (hQ.shot_finite _)) ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [div_le_iff₀ ht, ← sq_le_sq₀ dist_nonneg (by positivity)]
  refine (β.riff_dist (s:=a) (s':=b) (c:=z.2⁻¹ • x) hm ht.le
    (r _ _ _ ht) (r _ _ _ ht) (he.le.trans (le_min_iff.mp hh.le).1)).trans ?_
  rw [he, mul_pow]
  have k := (le_div_iff₀ (by positivity : 0 < 4*w)).mp (le_min_iff.mp hh.le).2
  calc
    _ = |h| * (4*w) * t^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right k (sq_nonneg _)

end Band

namespace Tone

open Digit

variable {Q} {w : ℝ}
variable {p : Nat.Primes} [Fr.Observation] [Fr.API p] [CatalystAPI]
variable {m : ℕ} (r : Tone p m)
variable {e : (B.prime p).Eval}

theorem lyric_sample (hQ : Q.Valid Set.univ Physical.rate w)
    (hp : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Player (Physical.model (Q.eval e)) w)
    {i j : ℕ} (hj : r.I = {j})
    {v : AbovePrime (T.K i) p} (hv : B.sector p e (T.K i) = v.val)
    (x : 𝓞 (T.K i)) (hx : branchEmb T le_rfl v x = root p (r.n+j))
    (a : ℤ_[p.val]ˣ) (k : ℤ) (g : Gal(T.K i/ℚ))
    (hg : g⁻¹ x = (x : T.K i) ^ (PadicInt.toZModPow (r.n+j+1) a.val).val)
    {t : ℝ} (ht : 0 < t) :
    N.fiberSun e (dilate t (r.β.lyric Q m x (j * logPrime p)
        (Multiplicative.ofAdd (k * logPrime p), g))) =
      r.Z (Physical.model (Q.eval e)) (sample a k) t := by
  symm
  have he : branchEmb T le_rfl v (g⁻¹ • x : 𝓞 (T.K i)) = character (r.n+j) a := by
    change branchEmb T le_rfl v (g⁻¹ x) = _
    rw [hg, map_pow, hx]
    rfl
  apply r.sample_Z hp hj _ _ _ he (j * logPrime p + k * logPrime p) _ ht.le
  · exact Physical.isReading _ (t:=⟨t,ht.le⟩) ht le_rfl v
      (hQ.goodAt_eval trivial e hv) hp.model.hasRate
  · rw [← add_mul, zsmul_eq_mul, Int.cast_add, Int.cast_natCast]
    rfl

end Tone
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital
