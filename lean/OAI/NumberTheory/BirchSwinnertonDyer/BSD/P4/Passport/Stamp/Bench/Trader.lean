module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Stamp.Bench.Production
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.TameAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.BitSum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.IntRectRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Sound

/-! # Trading the stamp

Joint cheapness of arch stamps.

* `trade_pitch`: cheap if cut off at precision q with 2^q cheap.
  Binary-expand the eligible mask weights (`clip`); mask transport
  theorem per bit. Combine via `tune_factor`.
* `faint_pitch_step`: rank estimate on consecutive approximations.
  Binary-expand the weights on the stride; coupled difference rank
  estimate per bit (`glint`). Summing bits gives the bound on
  `contrast`. Put this between two clips using the slide formula.
  Enough to have paid — no cost condition at all on these clips!
* `trade`: now the final value is cheap by completeness.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Stamp

open Columns Interp Common P2 Filter
open scoped Topology

namespace Bench

open Proxy P3 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {ι : Shape} {F : Height ι}
variable {S : Span} {t : Trial} (R : Realization) [R.World]

def pitch (s : Roll S F t) (q : ℕ) : Scores S F t :=
  (atPlace s).map fun v => v.run q

lemma pitch_final (s : Roll S F t) :
    ∀ᶠ q in atTop, pitch s q = final s := by
  let := s.range_finite.fintype
  filter_upwards [eventually_all.mpr fun v : Set.range s => v.val.done] with q h
  exact LocallyConstant.ext fun y => h ⟨_, sector y, rfl⟩

/-! ## Bits -/

-- As in Columns.Bits.
def flagN (k y : ℕ) := decide (y / 2^k % 2 = 1)

lemma flagN_sum (y n : ℕ) (h : y < 2 ^ n) :
    ∑ k : Fin n, 2^(k : ℕ) * (flagN k y).toNat = y := by
  induction n generalizing y with
  | zero =>
    rw [pow_zero] at h
    rw [Fintype.sum_empty]
    omega
  | succ n ih =>
    have hy : y / 2 < 2^n := by rwa [Nat.div_lt_iff_lt_mul (by decide), ← pow_succ]
    have shift k : flagN (k+1) y = flagN k (y/2) := by
      unfold flagN; rw [pow_succ', Nat.div_div_eq_div_mul]
    rw [Fin.sum_univ_succ]
    simp_rw [Fin.val_succ, shift, pow_succ', mul_assoc, ← Finset.mul_sum, ih _ hy]
    by_cases he : y % 2 = 1 <;> simp [flagN, he] <;> omega

def hi (k : ℕ) (z : ℤ) := flagN k z.toNat
def lo (k : ℕ) (z : ℤ) := flagN k (-z).toNat

lemma flags_sum (z : ℤ) (n : ℕ) (h : |z| < 2 ^ n) :
    ∑ k : Fin n, (2^(k : ℕ) : ℕ) • ((hi k z).toNat - ((lo k z).toNat : ℤ)) = z := by
  have key (y : ℤ) (hy : y < 2^n) :
      ∑ k : Fin n, (2^(k : ℕ) : ℕ) • ((hi k y).toNat : ℤ) = (y.toNat : ℤ) := by
    have : y.toNat < 2^n := by
      have : y < ((2^n : ℕ) : ℤ) := by exact_mod_cast hy
      have : 0 < 2^n := by positivity
      omega
    simp only [nsmul_eq_mul, hi]
    exact_mod_cast flagN_sum _ _ this
  simp_rw [smul_sub, Finset.sum_sub_distrib]
  change _ - ∑ k : Fin n, (2^(k : ℕ) : ℕ) • ((hi k (-z)).toNat : ℤ) = _
  rw [key z ((le_abs_self _).trans_lt h), key _ ((neg_le_abs _).trans_lt h)]
  omega

variable {w i : Bool}

def split (f : Bands S t w i) (p : ℤ → Bool) : Bands S t w i :=
  f.map fun v k => (p (v k)).toNat

def flick (f : Bands S t w i) (p : ℤ → Bool) : Notes R t :=
  mix R S t w i (split f p)

lemma flick_mask (f : Bands S t w i) (p : ℤ → Bool) (y) :
    flick R f p y = bits R S t w i (fun k => p (f y k)) :=
  bit_full ..

def Slim (n : ℕ) (f : Bands S t w i) : Prop :=
  ∀ y k, |f y k| < 2^n

lemma strokes (f : Bands S t w i) (n) (h : Slim n f) :
    ∑ k : Fin n, (2^(k : ℕ) : ℕ) • (flick R f (hi k) - flick R f (lo k)) =
      mix R S t w i f := by
  refine LocallyConstant.ext fun y => ?_
  rw [sum_eval]
  change ∑ k : Fin n, (2^(k : ℕ) : ℕ) • (full R S t w i (split f (hi k) y) -
    full R S t w i (split f (lo k) y)) = full R S t w i (f y)
  simp_rw [← map_sub, ← map_nsmul, ← map_sum]
  refine congrArg _ (funext fun j => ?_)
  rw [Finset.sum_apply]
  exact flags_sum _ _ (h y j)

lemma slim_trim {n : ℕ} {f : Bands S t w i} (h : Slim n f) :
    Slim n (f.map (trim S w i)) := by
  classical
  intro y k
  change |trim S w i (f y) k| < _
  rw [trim]
  split
  · exact h y k
  · rw [abs_zero]; positivity

variable {C : ℝ} {K : ℕ}

lemma slim_track (q : ℕ) (L : Scores S F t) (hk : Real.exp C < 2^K)
    (h : ∀ y, Seal.Small C q (L y)) (w i a b) :
    Slim (K*(q+1)) (track S t w i L a b) := by
  intro y k
  have e : Real.exp (C*(q+1 : ℝ)) < 2^(K*(q+1)) := by
    rw [mul_comm, ← Nat.cast_add_one, Real.exp_nat_mul, pow_mul]
    exact pow_lt_pow_left₀ hk (Real.exp_pos _).le (Nat.succ_ne_zero _)
  exact_mod_cast (h y w i k a b).trans_lt e

/-! ## Trading bits and finite approximations -/

def MonoMask (S : Span) (t : Trial) (z : Notes R t) : Prop :=
  ∃ w e, ∀ y, ∃ A, z y = R.mask t.x (player R S t w).slot
    (((S.wing w).blades.table e).table S.s.S t.N t.w) A

lemma mono_rim (w i) : MonoMask R S t (rim R S t w i) :=
  ⟨w, .middle, fun _ => ⟨{k | (S.wing w).blades.select k.base = i}, rfl⟩⟩

lemma mono_flick (f : Bands S t w i) (p) : MonoMask R S t (flick R f p) :=
  ⟨w, .first i, fun y => ⟨_, flick_mask R f p y⟩⟩

-- Family over all spans.
variable {I : Type} {b : Budget I} {T : I → Trial} {U : I → Span} {B : Pole}

lemma trade_nsmul {x : I → ℝ} {k : I → Pole}
    {z : ∀ r, Tone (R.sWire (x r)) arch} (h : Trade b k z)
    {n : I → ℕ} (hn : ScaledModerate b.v b.T (fun i => (n i : ℝ))) :
    Trade b k (fun r => n r • z r) where
  paid r := (h.paid r).nsmul _
  good hs ht hm := ((h.good hs ht hm).nsmul hn).congr fun r =>
    (Pane.transport_nsmul (R.binary_sWire _) ((h.paid r).allows (hm r)) _).symm

variable (hw : ScaledModerate b.v b.T (fun r => ((T r).w : ℝ)))
variable (hc : ∀ r, Charged (U r).s C B)
include hw hc

lemma trade_mono {z : ∀ r, Notes R (T r)} (hm : ∀ r, MonoMask R (U r) (T r) (z r)) :
    Trade b (fun r => (T r).α C) z where
  paid r y := by
    obtain ⟨w,e,h⟩ := hm r
    obtain ⟨A,hA⟩ := h y
    rw [hA]
    have had := ((U r).wing w).blades.admissible (T r).N _ (T r).pos e
    exact ((R.mask_admits _ _ (player R (U r) (T r) w).fit had A).atFee _).mono ((hc r).arch _ y)
  good hs ht move := by
    refine (R.good_transport_mask _ (hs.width.add ((ScaledModerate.const _ _ C).mul hw))
      (.of_sm hs.width) (.of_sm ht.width) ?_).2
    intro r
    obtain ⟨w,e,h⟩ := hm r
    have had := ((U r).wing w).blades.admissible (T r).N _ (T r).pos e
    have le := (hc r).arch (T r)
    refine ⟨_, _, _, _, _, (player R (U r) (T r) w).fit, had, canMove_local (move r) le,
      fun y _ => ⟨add_le_add (hs.eq r y).le ?_, h y⟩⟩
    exact (le y).trans ((Trial.α_apply ..).le)

lemma trade_mix {n : I → ℕ} (hn : ScaledModerate b.v b.T (fun r => (2:ℝ)^n r))
    (f : ∀ r, Bands (U r) (T r) w i) (h : ∀ r, Slim (n r) (f r)) :
    Trade (x := fun r => (T r).x) b (fun r => (T r).α C) (fun r => mix R _ _ _ _ (f r)) := by
  let J := Σ r, Fin (n r)
  have hlen : ScaledModerate b.v b.T (fun r => (n r : ℝ)) :=
    hn.of_le' fun r => by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast Nat.lt_two_pow_self.le
  have hk : ScaledModerate (b.comp Sigma.fst).v (b.comp Sigma.fst).T
      (fun j : J => ((2 ^ (j.2 : ℕ) : ℕ) : ℝ)) :=
    (hn.comp Sigma.fst).of_le' fun j => by
      rw [abs_of_nonneg (Nat.cast_nonneg _), Nat.cast_pow, Nat.cast_ofNat]
      exact pow_le_pow_right₀ (by norm_num) j.2.isLt.le
  have bits (p : ℕ → ℤ → Bool) :
      Trade (x := fun j : J => (T j.1).x) (b.comp Sigma.fst) (fun j : J => (T j.1).α C)
        (fun j => flick R (f j.1) (p j.2)) :=
    trade_mono R (I := J) (b := b.comp Sigma.fst)
      (U := fun j => U j.1) (T := fun j => T j.1) (hw.comp Sigma.fst)
      (fun _ => hc _) (fun j => mono_flick R (f j.1) (p j.2))
  exact (Trade.many (x := fun r => (T r).x) (k := fun r => (T r).α C) hlen
    (fun r k => (2^(k : ℕ) : ℕ) • (flick R (f r) (hi k) - flick R (f r) (lo k)))
    (trade_nsmul R ((bits hi).sub (bits lo)) hk)).congr (fun r => strokes R _ _ (h r))

variable {q : I → ℕ} (hq : ScaledModerate b.v b.T (fun r => (2:ℝ)^q r))
include hq

lemma trade_clip (L : ∀ r, Scores (U r) F (T r))
    (h : ∀ r y, Seal.Small C (q r) (L r y))
    (w i) (a k : I → ι) :
    Trade (x := fun r => (T r).x) b (fun r => (T r).α C)
      (fun r => clip R _ _ w i (L r) (a r) (k r)) := by
  obtain ⟨K,hk⟩ := pow_unbounded_of_one_lt (Real.exp C) (by norm_num : (1:ℝ) < 2)
  have hn : ScaledModerate b.v b.T (fun r => (2:ℝ) ^ (K*(q r+1))) :=
    ((hq.mul (.const _ _ 2)).pow K).congr fun r => by rw [mul_comm K, pow_mul, pow_succ]
  exact trade_mix R (T := T) (U := U) (b := b) hw hc hn _
    (fun r => slim_trim (slim_track (q r) (L r) hk (h r) w i (a r) (k r)))

lemma trade_pitch (s : ∀ r, Roll (U r) F (T r)) (hs : ∀ r γ, (s r γ).Clear C γ)
    (a k : I → ι) :
    Trade (x := fun r => (T r).x) b (fun r => (T r).α (5*C))
      (fun r => tune R (pitch (s r) (q r)) (a r) (k r)) := by
  have hr w i := trade_mono R (b := b) (T := T) (U := U) hw hc
    (fun r => mono_rim R (S := U r) (t := T r) w i)
  have hL := trade_clip R (b := b) (T := T) (U := U) hw hc hq
    (fun r => (pitch (s r) (q r))⁻¹) (fun r y => (hs r (sector y)).rev _)
  have hR := trade_clip R (b := b) (T := T) (U := U) hw hc hq
    (fun r => pitch (s r) (q r)) (fun r y => (hs r (sector y)).fwd _)
  have le r : four ((T r).α C) ≤ (T r).α (5*C) := by
    rw [five_α]
    exact four_le ((T r).α_nonneg (zero_le_one.trans (hc r).one))
  exact (Trade.sum fun i => Trade.sum fun j => Trade.sum fun u =>
    ((((hL false i a (fun _ => u)).mul (hR true j (fun _ => u) k)).mul
      (hr true j)).mul (hr false i)).mono le).congr (fun r => (tune_factor ..).symm)

end Bench

namespace Bench
open P3 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {ι : Shape} {F : Height ι}
variable {S : Span} {t : Trial}
variable {R : Realization} [R.World]

/-! ## Rank-small (`Faint`) tones -/

/-- Ideal estimate on tones, fixing a maximal source depth `d`. -/
structure Faint (d : ℝ) (k : Pole) (a : Notes R t) (r : ℝ) : Prop where
  paid : Paid k a
  le {P Q : Pane arch} (hd : ∀ y : PlaceOver arch, P.depth y.lab ≤ d)
    (hm : P.CanMove k Q) : R.rankA.raw (P.transport Q a).raw ≤ r

namespace Faint
variable {d r s : ℝ} {k l : Pole} {a b : Notes R t}

lemma relax (ha : Faint d k a r) (h : r ≤ s) : Faint d k a s :=
  ⟨ha.paid, fun hd hm => (ha.le hd hm).trans h⟩

lemma zero : Faint d k (0 : Notes R t) 0 where
  paid := .zero
  le _ hm := by
    rw [Pane.transport_zero (R.binary_sWire _) hm.sub]
    exact (R.rankA.raw_zero ..).le

lemma add (ha : Faint d k a r) (hb : Faint d k b s) :
    Faint d k (a+b) (r+s) where
  paid := ha.paid.add hb.paid
  le hd hm := by
    rw [Pane.transport_add (R.binary_sWire _) (ha.paid.allows hm) (hb.paid.allows hm)]
    exact (R.rankA.raw_add_le ..).trans (add_le_add (ha.le hd hm) (hb.le hd hm))

lemma sub (ha : Faint d k a r) (hb : Faint d k b s) :
    Faint d k (a-b) (r+s) where
  paid := ha.paid.sub hb.paid
  le hd hm := by
    rw [Pane.transport_sub (R.binary_sWire _) (ha.paid.allows hm) (hb.paid.allows hm)]
    exact (R.rankA.raw_sub_le ..).trans (add_le_add (ha.le hd hm) (hb.le hd hm))

lemma nsmul (ha : Faint d k a r) (n : ℕ) : Faint d k (n • a) r where
  paid := ha.paid.nsmul _
  le {P Q} hd hm := by
    rw [Pane.transport_nsmul (R.binary_sWire _) (ha.paid.allows hm)]
    change R.rankA.raw ((RawOver.forget _).map (n • P.transport Q a)) ≤ r
    rw [CategoryTheory.Functor.map_nsmul]
    exact (R.rankA.raw_nsmul ..).trans (ha.le hd hm)

lemma mul (ha : Faint d k a r) (hb : Paid l b) :
    Faint d (k+l) (a*b) r where
  paid := ha.paid.mul hb
  le hd hm := by
    rw [Pane.transport_mul (R.binary_sWire _) (ha.paid.allows (canMove_after hm))
      (hb.allows (canMove_translate ..)), Proj.Hom.raw_comp]
    exact (R.rankA.raw_comp_le_right ..).trans
      (ha.le (by rwa [translate_depth]) (canMove_after hm))

lemma left (hb : Faint d l b r) (ha : Paid k a) :
    Faint d (k+l) (a*b) r where
  paid := ha.mul hb.paid
  le hd hm := by
    rw [Pane.transport_mul (R.binary_sWire _) (ha.allows (canMove_after hm))
      (hb.paid.allows (canMove_translate ..)), Proj.Hom.raw_comp]
    exact (R.rankA.raw_comp_le_left ..).trans
      (hb.le hd (canMove_translate ..))

lemma pool {I : Type} [Fintype I] {f : I → Notes R t} (h : ∀ i, Faint d k (f i) r) :
    Faint d k (∑ i, f i) (Fintype.card I * r) := by
  classical
  suffices ∀ s : Finset I, Faint d k (∑ i ∈ s, f i) (s.card * r) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (zero (t := t) (R := R) (d := d) (k := k))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add_one,
      add_mul, one_mul, add_comm _ r]
    exact (h a).add ih

end Faint

variable (R)
variable {C d : ℝ} {B : Pole}

/-! ## Rank loss on a step -/

def swing (s : Roll S F t) (q : ℕ) : Scores S F t :=
  pitch s (q+1) * (pitch s q)⁻¹

/-- Loss before normalization and coupling gain, per bit. -/
def loss (t : Trial) (C d : ℝ) : ℝ :=
  C * (1 + (d + C*t.w)/t.w) * (d + C*t.w)

lemma loss_nonneg (t : Trial) (hc : 0 ≤ C) (hd : 0 ≤ d) : 0 ≤ loss t C d := by
  have := t.real_pos
  unfold loss
  positivity

variable (hc : Charged S.s C B) (hd : 0 ≤ d)
variable (s : Roll S F t) (hs : ∀ γ, (s γ).Clear C γ)
include hc hd hs

lemma glint (q i j a b) (p : ℤ → Bool) :
    Faint d (t.α C)
      (flick R (track S t false i (swing s q) a b) p -
        flick R (track S t true j (swing s q) a b) p)
      (loss t C d / R.b / 4^q) where
  paid := (mix_paid R hc _ _ _).sub (mix_paid R hc _ _ _)
  le {P Q} dp hm := by
    have hC : 0 ≤ C := zero_le_one.trans hc.one
    let E := (loss t C d / 4^q) • Pole.atBase arch
    have hE : 0 ≤ E :=
      smul_nonneg (div_nonneg (loss_nonneg t hC hd) (by positivity)) (Pole.atBase_nonneg _)
    rw [div_right_comm, ← show E.width = loss t C d / 4^q by simp [E]]
    let p₀ := player R S t false
    have move := canMove_local hm (hc.arch t)
    refine (R.mask_coupled _ p₀.slot p₀.fit ((stage S t false).admA i)
      ((stage S t true).admA j) move hE ?_).2
    intro y _
    have := t.real_pos
    have le := hc.arch t y
    rw [Trial.α_apply] at le
    have coup := (hs (sector y)).coupled q (fun x => p (x.mat a b))
      i j d (C*t.w) hd (by positivity)
    rw [Homeomorph.symm_apply_apply] at coup
    refine ⟨_, _, _, ?_, coup.mono (dp y) le le_rfl, ?_⟩
    · rw [LocallyConstant.sub_apply, flick_mask, flick_mask]
      rfl
    · simp only [E, Pole.smul_apply, PlaceOver.atBase_lab, mul_one, loss, div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left (add_le_add (dp y) le) (by positivity)

omit hc hd hs in
private lemma absorb (K q : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    ((K*(q+1) : ℕ) : ℝ) * (x/4^q + x/4^q) ≤ (2*K*x) / 2^q := by
  have le : (q:ℝ)+1 ≤ 2^q := by exact_mod_cast Nat.lt_two_pow_self
  push_cast
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left le
    (Nat.cast_nonneg K)) (by positivity : 0 ≤ x/4^q + x/4^q))
  apply le_of_eq
  rw [show (4:ℝ)=2*2 by norm_num, mul_pow]
  field_simp
  ring

variable {K : ℕ} (hk : Real.exp C < 2^K)
include hk

lemma faint_contrast (q i j a b) :
    Faint d (t.α C) (contrast R S t i j (swing s q) a b)
      (2*K*(loss t C d/R.b) / 2^q) := by
  have slim := slim_track q (swing s q) hk (fun y => (hs (sector y)).step q)
  rw [contrast, ← strokes R _ _ (slim false i a b),
    ← strokes R _ _ (slim true j a b), ← Finset.sum_sub_distrib]
  have hx : 0 ≤ loss t C d/R.b :=
    div_nonneg (loss_nonneg _ (zero_le_one.trans hc.one) hd) R.b_pos.le
  have le := absorb K q _ hx
  rw [← Fintype.card_fin (K*(q+1))] at le
  refine (Faint.pool ?_).relax le
  intro k
  rw [← smul_sub, sub_sub_sub_comm]
  have h := glint R hc hd s hs q i j a b
  exact ((h _).sub (h _)).nsmul _

def purse (ι : Shape) (K : ℕ) : ℝ :=
  Fintype.card Bool * (Fintype.card Bool * (Fintype.card ι * (Fintype.card ι * (2*(K:ℝ)))))

omit hc hd hs hk in
lemma purse_nonneg (ι : Shape) (K : ℕ) : 0 ≤ purse ι K := by
  unfold purse; positivity

lemma faint_pitch_step (q a b) :
    Faint d (t.α (5*C)) (tune R (pitch s q) a b - tune R (pitch s (q+1)) a b)
      (purse ι K * (loss t C d/R.b) / 2^q) := by
  rw [five_α, tune_slide, purse]
  -- Reassociate the bound, paying four times for finite summation.
  let u : ℝ := 2 * K * (loss t C d/R.b) / 2^q
  let j : ℝ := Fintype.card Bool
  let n : ℝ := Fintype.card ι
  apply Faint.relax (r := j * (j * (n * (n * u))))
  · refine .pool fun i => .pool fun j => .pool fun v => .pool fun u => ?_
    exact ((((faint_contrast R hc hd s hs hk q i j u v).left (clip_paid R hc _ _ _ _ _)).mul
      (clip_paid R hc _ _ _ _ _)).mul (rim_paid R hc _ _)).mul (rim_paid R hc _ _)
  · unfold u j n
    exact le_of_eq (by ring)

lemma faint_tail (q a b) :
    Faint d (t.α (5*C)) (tune R (pitch s q) a b - print R s a b)
      (2 * (purse ι K * (loss t C d/R.b)) / 2^q) := by
  obtain ⟨n, hn, eq⟩ := (eventually_ge_atTop q |>.and (pitch_final s)).exists
  induction hn using Nat.decreasingInduction with
  | self =>
    rw [eq, print, sub_self]
    have := purse_nonneg ι K
    have := loss_nonneg t (zero_le_one.trans hc.one) hd
    have := R.b_pos
    exact Faint.zero.relax (by positivity)
  | @of_succ q _ ih =>
    have h := (faint_pitch_step R hc hd s hs hk q a b).add ih
    rw [sub_add_sub_cancel] at h
    apply h.relax
    rw [pow_succ]
    exact le_of_eq (by ring)

end Bench

namespace Bench
open P3 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

/-! ## To all precisions -/

variable {I : Type} {b : Budget I}

private lemma bump {f : I → ℝ} (h : ScaledModerate b.v b.T f) :
    ScaledModerate b.bump.v b.bump.T (fun i => f i.1) :=
  (h.comp Prod.fst).mono b.le_bump.rel b.le_bump.scaleRatio

private lemma level {P : I → Pane arch} (h : Proxy.Level b P) :
    Proxy.Level b.bump (fun i => P i.1) :=
  h.elim fun _ ⟨g,e⟩ => ⟨_, bump g, fun _ => e _⟩

-- As in Log.BitSum.
private lemma cut {f : I → ℝ} (h : ScaledModerate b.v b.T f) (hf : ∀ i, 0 ≤ f i) :
    ∃ q : I × ℕ → ℕ,
      ScaledModerate b.bump.v b.bump.T (fun j => (2:ℝ)^q j) ∧
      ∀ i n, f i / 2^q (i,n) ≤ Real.exp (-scale (b.T i)*n) / 2 := by
  let g (j : I × ℕ) := f j.1 * 2 * Real.exp (scale (b.T j.1)*j.2)
  have hg : ScaledModerate b.bump.v b.bump.T g :=
    ((bump h).mul (.const ..)).mul (.scaled_exp b.bump_bound.poly)
  have one j : 1 ≤ 1 + g j :=
    le_add_of_nonneg_right (mul_nonneg (mul_nonneg (hf _) (by norm_num)) (Real.exp_pos _).le)
  choose m lo hi using fun j => exists_nat_pow_near (one j) (by norm_num : (1:ℝ) < 2)
  refine ⟨fun j => m j + 1, ?_, ?_⟩
  · refine (((ScaledModerate.const _ _ 1).add hg).mul (.const _ _ 2)).of_le' fun j => ?_
    rw [abs_of_pos (by positivity : (0:ℝ) < 2 ^ (m j + 1)), pow_succ]
    exact mul_le_mul_of_nonneg_right (lo j) (by norm_num)
  · intro i n
    have e : g (i,n) ≤ 2^(m (i,n) + 1) :=
      le_trans (le_add_of_nonneg_left zero_le_one) (hi (i,n)).le
    rw [neg_mul, Real.exp_neg]
    rw [div_le_div_iff₀ (by positivity) (by norm_num), mul_comm _ (2^_),
      ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    exact e

variable {ι : Shape} {F : Height ι}
variable (R : Realization) [R.World]

private lemma loss_cost {t : I → Trial} (ht : Budgeted b t) (C : ℝ)
    {d : I → ℝ} (hd : ScaledModerate b.v b.T d) :
    ScaledModerate b.v b.T (fun i => loss (t i) C (d i)) := by
  have hc := ScaledModerate.const b.v b.T C
  have hz := hd.add (hc.mul ht.w)
  simp only [loss, div_eq_mul_inv]
  exact (hc.mul ((ScaledModerate.const ..).add (hz.mul ht.inv))).mul hz

theorem trade {t : I → Trial} {S : I → Span} {C B}
    (s : ∀ i, Roll (S i) F (t i)) (hC : 1 ≤ C)
    (ht : Budgeted b t) (hc : ∀ i, Charged (S i).s C B)
    (hs : ∀ i γ, (s i γ).Clear C γ) (a k : I → ι) :
    Proxy.Trade b (fun i => (t i).α (5*C)) (fun i => print R (s i) (a i) (k i)) where
  paid i := tune_paid R _ (hc i) _ _
  good {P Q} hp hq move := by
    obtain ⟨K,hk⟩ := pow_unbounded_of_one_lt (Real.exp C) (by norm_num : (1:ℝ) < 2)
    let d i := (P i).depth.width
    have hd i : 0 ≤ d i := Pole.width_nonneg (P i).depth_nonneg
    have costs : ScaledModerate b.v b.T (fun i => 2 * (purse ι K *
        (loss (t i) C (d i) / R.b))) :=
      .mul (.const ..) (.mul (.const ..) ((loss_cost ht C hp.width).div_const _))
    obtain ⟨q,hq',err⟩ := cut (b := b) costs (fun i => mul_nonneg (by norm_num)
      (mul_nonneg (purse_nonneg ..) (div_nonneg
        (loss_nonneg _ (zero_le_one.trans hC) (hd i)) R.b_pos.le)))
    have cheap := trade_pitch R (b := b.bump) (T := fun j => t j.1) (U := fun j => S j.1)
      (bump ht.w) (fun j => hc j.1) hq' (fun j => s j.1) (fun j => hs j.1)
      (fun j => a j.1) (fun j => k j.1)
    refine Complete.goodOver R.complete_plot _ _
      (cheap.good (level hp) (level hq) (fun j => move j.1)) ?_
    intro i n
    have he := ((faint_tail R (hc i) (hd i) (s i) (hs i) hk (q (i,n)) (a i) (k i)).le
      (fun y => (hp.eq i y).le) (move i)).trans (err i n)
    rw [print, Pane.transport_sub (R.binary_sWire _) ((cheap.paid (i,n)).allows (move i))
      ((tune_paid R (final (s i)) (hc i) (a i) (k i)).allows (move i)), Proj.Hom.raw_sub] at he
    exact he

def anvil (F : Height ι) : Anvil R F where
  ink := ink R
  print := print R
  ink_unitri M m h := unitri R (M.lower m h)
  print_unitri s := tune_unitri R (final s)
  files := files R
  ink_paid := ink_paid R _ _
  print_paid s := tune_paid R (final s)
  echo := echo R
  print_trade := trade R

end Bench
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Stamp
