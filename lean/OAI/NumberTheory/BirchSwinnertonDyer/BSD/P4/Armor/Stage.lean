module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Spec
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Armor.Compare
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Armor.Transfer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Armor.Heat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Armor.Pin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Armor.Vanish
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Armor.Literal

/-!
# Interleaving two calibrated integral models

First criterion at given log-cutoffs: comparison preserves
depth at prime 2 (`Pass`).

* Stage one: `gap` — criterion succeeds as soon as
  target log-cutoff exceeds source by enough.
* Stage two: `realize` — where criterion succeeds, we obtain
  literal bridges, even jointly tame.

For strong shields, `realize` gives a cost bound at fixed `X` and `a`.
Every bridge implies `Pass`, so uniqueness extends this bound to every
bridge at those parameters. This proves tameness in
`OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Armor.interleave`.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Armor

open _root_.CategoryTheory CategoryTheory BSDSpec Laurent Ports
open Trial _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P3.Vol
open scoped Weights

namespace Stage

variable {P : Plaza} {L : Alphabet P} {C : Chamber L} {D : Dock C.Z}
    {K : Sky L} {M : Menu} {S : Finset Nat.Primes} {s : Scene M S}
    (A B : Shield D K s) (X : M.Entries S) (a : Test)
    {I : Type} (T : Trial I)

/-- A depth-preservation criterion, at all precisions for 2. -/
def Pass (r t : ℝ) : Prop :=
  ∀ v n k, Sends (lc A B X a r t v two n) k k

section Depth

variable {r t : ℝ}

lemma sends_off (r t v p n k) (h : ¬ s.range v p) : Sends (lc A B X a r t v p n) k k :=
  sends_lc A B X a r t v p n le_rfl fun h' => (h h').elim

lemma sends_literal (v) (f : Roll (A.i.L X a r v) (B.i.L X a t v))
    (h : ∀ p n, p ∈ S → f.map p n = lc A B X a r t v p n)
    (p n k) : Sends (f.map p n) k k := by
  obtain ⟨q, hq, hv⟩ : ∃ q ∈ S, ¬ s.range v q := by
    by_cases hv : s.range v two
    · exact ⟨_, three_mem A.guarded, fun hv' => two_ne_three (prime_unique hv hv')⟩
    · exact ⟨_, two_mem A.guarded, hv⟩
  refine f.sends p n ?_
  intro j i hi hj
  have : f.entry j i = 0 := Grain.Map.red_ext q fun m => by
    rw [Grain.Map.red_zero, ← f.cell, h q m hq]
    exact (sends_off A B X a r t v q m k hv).cell_eq_zero hi hj
  rw [this, Grain.Map.arch_zero]

lemma sends_rise (v) (h : r ≤ t) (p n k) :
    Sends ((A.i.lrise X a h v).map p n) k k :=
  sends_literal A A X a _ _ (fun _ _ _ => (lc_self_rise A X a h ..).symm) p n k

lemma pass_of_bridge (f : A.Bridge B X a r t) : Pass A B X a r t := by
  intro v n k
  rw [← bridge_l f v two n (two_mem A.guarded)]
  exact sends_literal A B X a v _ (bridge_l f v) _ _ _

end Depth

/-! A trial has integer fuel at least 1. We see some tapes, and allow
a depth loss of at most the fuel for Laurent comparison on those tapes.
-/

def Paid (r t : ℝ) (f : ℤ) (p : Nat.Primes) (n : ℕ) : Prop :=
  p ∈ S ∧ ∀ v k, Sends (lc A B X a r t v p n) k (k - f)

lemma paid_by_reserve (r t : ℝ) (f : ℤ) (p : Nat.Primes) (n : ℕ) (hp : p ∈ S)
    (hf : Real.exp r * (n * (reserve A X p : ℝ)) ≤ f) :
    Paid A B X a r t f p n := by
  have : (0 : ℝ) ≤ f := le_trans (by positivity) hf
  have : 0 ≤ f := by exact_mod_cast this
  refine ⟨hp, fun v k => sends_lc A B X a r t v p n (sub_le_self _ this) fun _ => ?_⟩
  rw [Int.cast_sub]
  exact (add_le_add le_rfl hf).trans (sub_add_cancel ..).le

lemma Pass.paid {A B : Shield D K s} {X a} {r t : ℝ} {f : ℤ}
    (h : Pass A B X a r t) (hf : 1 ≤ f) (n) :
    Paid A B X a r t f two n :=
  ⟨two_mem A.guarded, fun v k => (h v n k).mono le_rfl (sub_le_self _ (by omega))⟩

lemma paid_y {r t : ℝ} {f : ℤ} (hf : 0 ≤ f) {p n}
    (h : ∀ v k, Sends (lc A B X a r t v p n) k (k - f)) (k) :
    Sends (yc A B X a r t p n)
      k (k - (threshold A X a r + threshold B X a t + f)) := by
  obtain h0 | h0 := le_total k (threshold A X a r + threshold B X a t + f)
  · intro U y hy j hj
    have := B.rules.nonneg X a t j
    omega
  · have := threshold_pos A X a r
    have := threshold_pos B X a t
    exact (sends_yc A B X a r t p n
      (fun v => sends_sigma _ _ _ _ v _ _ (by omega))
      (fun v => sends_pi _ _ _ _ v _ _ (by omega)) (fun v => h v k)).mono le_rfl (by omega)

structure Run (r t : I → ℝ) : Prop where
  source (i) : Real.exp |r i| ≤ T.f i
  target (i) : Real.exp |t i| ≤ T.f i
  paid (i p n) : T.see i p n → Paid A B X a (r i) (t i) (T.f i) p n

/-- Readability: sends bounded faceted beams to faceted beams. -/
def Reads {U V : I → Reel C D}
    (f : ∀ i p n, (U i).tape p n ⟶ (V i).tape p n) : Prop :=
  ∀ {G : I → Grain C.R} (x : Beam G U), T.Bounded x → T.Faceted x → T.Faceted (x.post f)

def ReadsL (r t : I → ℝ) (v : s.W.V) : Prop :=
  Reads T (fun i => lc A B X a (r i) (t i) v)
def ReadsY (r t : I → ℝ) : Prop :=
  Reads T (fun i => yc A B X a (r i) (t i))

section Steps

variable {A B X a T} {r t : I → ℝ} {G : I → Grain C.R}
    (h : Run A B X a T r t)

lemma faceted_of_eq {U : I → Reel C D} {x y : Beam G U} (h : T.Faceted x)
    (e : ∀ i p n, T.see i p n → x i p n = y i p n) : T.Faceted y := by
  intro d hd J q j hj
  obtain ⟨F, hF, he⟩ := h d hd J q j hj
  exact ⟨F, hF, fun i p n hn => by rw [← e _ _ _ hn]; exact he _ _ _ hn⟩

include h

lemma Run.le (i) : t i ≤ Real.log (T.f i) :=
  (le_abs_self _).trans <| (Real.le_log_iff_exp_le <|
    lt_of_lt_of_le zero_lt_one (T.one_real i)).mpr (h.target i)

lemma Run.rise : Run A B X a T r (fun i => Real.log (T.f i)) where
  source := h.source
  target i := by
    have := T.one_real i
    rw [abs_of_nonneg (Real.log_nonneg this), Real.exp_log (by positivity)]
  paid i p n hn := by
    obtain ⟨hp, hf⟩ := h.paid i p n hn
    refine ⟨hp, fun v k => ?_⟩
    rw [← lc_rise A B X a _ (h.le i)]
    exact (hf v k).comp (sends_rise B X a v (h.le i) _ _ _)

lemma Run.bounded {v} {x : Beam G (fun i => A.i.L X a (r i) v)}
    (hx : T.Bounded x) :
    T.Bounded (x.post (fun i => lc A B X a (r i) (t i) v)) := by
  obtain ⟨k, hk, hx⟩ := hx
  exact ⟨_, hk.sub T.lin_f, fun i p n hn => (h.paid i p n hn).2 _ _ (hx i p n hn)⟩

/-- Readability is equivalent for Laurent comparison (one place) and for
Y comparison. Forward direction uses `fill` at v and the propagation
bound for Y, reverse uses detection via π at v. -/
lemma Run.l_iff_y (v) : ReadsL A B X a T r t v ↔ ReadsY A B X a T r t := by
  constructor
  · intro hl G y _ hy
    apply Faceted.of_approx
    intro d hd
    let k (i) := d i + (threshold A X a (r i) + threshold B X a (t i) + T.f i)
    have hk : T.lin k := hd.add (((lin_threshold A X a T h.source).add
      (lin_threshold B X a T h.target)).add T.lin_f)
    obtain ⟨x, hx, hf, he⟩ := fill A X a v T h.source hy hk
    refine ⟨_, (faceted_pi B X a v T h.target (h.bounded hx)).mp (hl x hx hf), ?_⟩
    intro i p n hn
    obtain ⟨hp, hp'⟩ := h.paid i p n hn
    dsimp only [Beam.post]
    rw [Category.assoc, ← π_yc A B X a _ _ v p n hp, ← Category.assoc,
      ← Preadditive.sub_comp]
    exact (paid_y A B X a (zero_le_one.trans (T.one i)) hp' (k i)
      (he i p n hn)).mono (add_sub_cancel_right ..).ge
  · intro hy G x hx hf
    apply (faceted_pi B X a v T h.target (h.bounded hx)).mpr
    apply faceted_of_eq (hy _ ?_ ((faceted_pi A X a v T h.source hx).mp hf))
    · intro i p n hn
      dsimp only [Beam.post]
      rw [Category.assoc, Category.assoc,
        π_yc A B X a _ _ v p n (h.paid i p n hn).1]
    · exact ⟨_, T.lin_const 0, fun i _ _ _ j hj =>
        ((A.rules.nonneg X a (r i) j).not_gt hj).elim⟩

lemma Run.heat (ha : A.Strong) (hb : B.Strong) (v) :
    ReadsL A B X a T r (fun i => Real.log (T.f i)) v := by
  apply (h.rise.l_iff_y v).mpr
  apply (h.rise.l_iff_y s.arch).mp
  intro G x hx hf
  exact seasoned A B ha.seasoned hb.seasoned X a T h.source hx hf (sparseL ..)

/-- Laurent comparison followed by cutoff rise is readable, by heating. -/
lemma Run.hot (ha : A.Strong) (hb : B.Strong)
    (v) (x : Beam G (fun i => A.i.L X a (r i) v))
    (hx : T.Bounded x) (hf : T.Faceted x) :
    T.Faceted ((x.post (fun i => lc A B X a (r i) (t i) v)).post
      (fun i p n => (B.i.lrise X a (h.le i) v).map p n)) :=
  faceted_of_eq (h.heat ha hb v x hx hf) fun i p n _ => by
    dsimp only [Beam.post]
    rw [Category.assoc, lc_rise]

end Steps

def request (r t : ℝ) (i j : ℤ) : ℝ :=
  abs (|r| + |t|) + ell i + ell j

lemma launch (r t : I → ℝ) (x y : I → ℤ) (w : I → ℝ)
    (hw : ∀ i, Real.exp (request (r i) (t i) (x i) (y i)) ≤ w i) :
    ∃ T : Trial I, Run A B X a T r t ∧
      (∀ i, |x i| ≤ T.f i ∧ |y i| ≤ T.f i) ∧
      (∀ i, w i ≤ T.f i ∧ (T.f i : ℝ) ≤ 2 * w i) ∧
      ∀ i p n, Paid A B X a (r i) (t i) (T.f i) p n → T.see i p n := by
  let f (i) := ⌈w i⌉
  have hx (i) :
      1 ≤ f i ∧ Real.exp |r i| ≤ f i ∧ Real.exp |t i| ≤ f i ∧
      (|x i| ≤ f i ∧ |y i| ≤ f i) ∧ w i ≤ f i ∧ (f i : ℝ) ≤ 2 * w i := by
    have hf : w i ≤ f i := Int.le_ceil _
    have hf' : (f i : ℝ) < w i + 1 := Int.ceil_lt_add_one _
    have le : ∀ z ≤ request (r i) (t i) (x i) (y i), Real.exp z ≤ w i :=
      fun _ h => (Real.exp_le_exp.mpr h).trans (hw i)
    rw [request, abs_of_nonneg (show 0 ≤ |r i| + |t i| by positivity)] at le
    have hr := abs_nonneg (r i)
    have ht := abs_nonneg (t i)
    have hx := ell_nonneg (x i)
    have hy := ell_nonneg (y i)
    have h0 : (1 : ℝ) ≤ w i := by rw [← Real.exp_zero]; exact le _ (by positivity)
    have claim (z : ℤ) (h : Real.exp (ell z) ≤ w i) : |z| ≤ f i := by
      rw [exp_ell] at h
      exact_mod_cast show |(z : ℝ)| ≤ f i by linarith
    exact ⟨by exact_mod_cast h0.trans hf,
      (le _ (by linarith)).trans hf, (le _ (by linarith)).trans hf,
      ⟨claim _ (le _ (by linarith)), claim _ (le _ (by linarith))⟩, hf, by linarith⟩
  exact ⟨⟨f, fun i => (hx i).1, fun i => Paid A B X a (r i) (t i) (f i)⟩,
    ⟨fun i => (hx i).2.1, fun i => (hx i).2.2.1, fun _ _ _ h => h⟩,
    fun i => (hx i).2.2.2.1, fun i => (hx i).2.2.2.2, fun _ _ _ h => h⟩

lemma bounded_one (U : I → Reel C D) (j : ∀ i, (U i).ι)
    (h : ∀ i, |(U i).d (j i)| ≤ T.f i) :
    T.Bounded (G := fun i => (U i).slot (j i))
      (fun i p n => Armor.one (U i) p n (j i)) :=
  ⟨_, T.lin_f.of_le' h, fun _ _ _ _ => deep_one _⟩

/-! ## Stage one -/

/-- Use 2 and 3 at arbitrarily high precisions. The denominator
exponent will be at most c * fuel / exp t; arrange this is at most
half the precision, as long as the log-cutoffs are far enough apart.
Depths can be arbitrary: we can start precision arbitrarily high. -/
lemma burn (c : ℝ) (hc : 1 ≤ c) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (a : Test) (r t : ℝ), r + ρ ≤ t →
    ∀ x y : ℤ, ∃ (T : Trial ℕ) (N : ℕ),
      Run A B X a T (fun _ => r) (fun _ => t) ∧
      (∀ i, |x| ≤ T.f i ∧ |y| ≤ T.f i) ∧
      (∀ i, T.see i two (i + N) ∧ T.see i three (i + N)) ∧
      (∀ i, 2 * (c * T.f i / Real.exp t) ≤ (i : ℝ) + N) ∧
      Poly (fun i : ℕ => lg i) T.u := by
  let H : ℝ := max 1 (max (reserve A X two : ℝ) (reserve A X three : ℝ))
  have hH : 1 ≤ H := le_max_left ..
  refine ⟨4 * c * H, by positivity, ?_⟩
  intro a r t h x y
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (request r t x y) / (Real.exp r * H))
  let w (i : ℕ) := ((i : ℝ) + N) * (Real.exp r * H)
  have hw (i) : Real.exp (request r t x y) ≤ w i :=
    (div_le_iff₀ (by positivity)).mp (hN.le.trans (le_add_of_nonneg_left (by positivity)))
  obtain ⟨T, hT, hxy, hf, hs⟩ := launch A B X a
    (fun _ => r) (fun _ => t) (fun _ => x) (fun _ => y) w hw
  refine ⟨T, N, hT, hxy, ?_, ?_, ?_⟩
  · intro i
    have see (p) (hp : p ∈ S) (hle : (reserve A X p : ℝ) ≤ H) :
        T.see i p (i + N) := by
      apply hs
      apply paid_by_reserve _ _ _ _ _ _ _ _ _ hp
      push_cast
      rw [mul_left_comm]
      apply le_trans _ (hf i).1
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity))
        (by positivity)
    exact ⟨see _ (two_mem A.guarded) (le_max_of_le_right (le_max_left ..)),
      see _ (three_mem A.guarded) (le_max_of_le_right (le_max_right ..))⟩
  · intro i
    rw [← mul_div_assoc, div_le_iff₀ (Real.exp_pos _)]
    calc
      _ ≤ 2 * (c * (2 * w i)) := by gcongr; exact (hf i).2
      _ = ((i : ℝ) + N) * (Real.exp r * (4 * c * H)) := by unfold w; ring
      _ ≤ _ := by
        gcongr
        apply le_trans _ (Real.exp_le_exp.mpr h)
        rw [Real.exp_add]
        gcongr
        exact (lt_add_one _).le.trans (Real.add_one_le_exp _)
  · have h1 : Moderate (fun i : ℕ => lg i) (fun i => (i : ℝ)) := Poly.refl _
    have h2 : Moderate (fun i : ℕ => lg i) w :=
      (h1.add (.const _ _)).mul (.const _ _)
    have h3 : Moderate (fun i : ℕ => lg i) (fun i => (T.f i : ℝ)) :=
      ((Moderate.const _ 2).mul h2).of_le' fun i => by
        rw [abs_of_pos (zero_lt_one.trans_le (T.one_real i))]
        exact (hf i).2
    exact h3.ell

/-- Unwanted cell. Pinning + readability at higher cutoff provide
an integral multiple (2-power multiplier, varying with precision).
Also test at 3, where this cell must vanish. -/
lemma gap (ha : A.Strong) (hb : B.Strong) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ a r t, r + ρ ≤ t → Pass A B X a r t := by
  obtain ⟨c, hc, pin⟩ := pin_stage1 B hb.bandwise X
  obtain ⟨ρ, hρ, run⟩ := burn A B X c hc
  refine ⟨ρ, hρ, ?_⟩
  intro a r t h v n k
  by_cases hv : s.range v two
  swap; · exact sends_off A B X a r t v two n k hv
  apply (tidy_lc A B X a r t v two n).sends_iff.mpr
  intro i j hi hj
  let U := A.i.L X a r v
  let V := B.i.L X a t v
  obtain ⟨T, N, hT, hxy, hs, hfee, hpoly⟩ := run a r t h (U.d i) (V.d j)
  let x : Beam (fun _ : ℕ => U.slot i) (fun _ => U) := fun _ p m => Armor.one U p m i
  let y : Beam (fun _ : ℕ => U.slot i) (fun _ => V) :=
    x.post (fun _ => lc A B X a r t v)
  have hy (l p m) (hn : T.see l p m) : Deep (-(2 * T.f l)) (y l p m) :=
    ((hT.paid l p m hn).2 v (U.d i) (deep_one _)).mono (by
      have := abs_le.mp (hxy l).1
      omega)
  obtain ⟨e, F, he, hw, hF⟩ := pin a v hv T hT.target hT.le y
    (fun _ => j) (fun l => (hxy l).2) hy
    (hT.hot ha hb v x (bounded_one T _ _ (fun l => (hxy l).1)) (faceted_one T _ _))
  let z := fun p m => cell (lc A B X a r t v p m) i j
  have red (l p m) (hn : T.see l p m) :
      (F l).red p m = ((2 : ℕ) ^ (e l)) • z p m := by
    dsimp only [z, cell]
    rw [← Category.assoc]
    exact hF l p m hn
  have ht := tight (B.rules.niceL X a t v).split B.reference j
  refine vanish ht (z two) ?_ N e F ?_ (weigh_iff.mpr (hw.mono hpoly))
    (fun l => red l _ _ (hs l).1) ?_ n
  · intro m n h
    simp only [z, cell, Category.assoc]
    rw [← Reel.reduce_read, lc_reduce_assoc, one_reduce_assoc]
  · intro l
    have : 2 * (e l : ℝ) ≤ (l : ℝ) + N :=
      (mul_le_mul_of_nonneg_left (he l) (by norm_num)).trans (hfee l)
    exact_mod_cast this
  · intro l
    have hz : z three (l + N) = 0 :=
      (sends_off A B X a r t v three (l + N) k
        (fun hv' => two_ne_three (prime_unique hv hv'))).cell_eq_zero hi hj
    rw [red l _ _ (hs l).2, hz, smul_zero]

/-! ## Stage two -/

variable {A B X a T}

/-- With *all* precisions at 2 we can rely on pinning without
incurring denominators. Read first at the place above 2. -/
lemma Run.full {r t : I → ℝ} (h : Run A B X a T r t)
    (ha : A.Strong) (hb : B.Strong)
    (hs : ∀ i n, T.see i two n) :
    ReadsY A B X a T r t ∧ ∀ v, ReadsL A B X a T r t v := by
  obtain ⟨v, hv⟩ := exists_place s (two_mem A.guarded)
  suffices hy : ReadsY A B X a T r t from ⟨hy, fun v => (h.l_iff_y v).mpr hy⟩
  apply (h.l_iff_y v).mp
  intro G x hx hf
  refine pin_stage2 B hb.bandwise X a v hv T h.target h.le _
    (h.bounded hx) hs ?_ (h.hot ha hb v x hx hf)
  intro i m n hmn
  dsimp only [Beam.post]
  rw [Category.assoc, lc_reduce, ← Category.assoc,
    hf.reduce hmn (hs _ _) (hs _ _), Category.assoc]

variable (A B X a) (U V : ℝ → Reel C D)

structure Demand where
  r : ℝ
  t : ℝ
  pass : Pass A B X a r t
  src : (U r).ι
  tgt : (V t).ι

/-- Readability for runs with the full 2 tower implies literally
realizing each cell over *all* S reductions, wherever Pass holds.
Jointly tame across cutoffs and cells. -/
lemma promote (f : ∀ r t p n, (U r).tape p n ⟶ (V t).tape p n)
    (h : ∀ (I : Type) (T : Trial I) (r t : I → ℝ), Run A B X a T r t →
      (∀ i n, T.see i two n) → Reads T (fun i => f (r i) (t i))) :
    ∃ N, ∀ r t, Pass A B X a r t → ∀ i j,
      ∃ g : ((U r).slot i).Map ((V t).slot j),
        Overflow.Cost N (|r| + |t|) ((U r).d i) ((V t).d j) g ∧
        ∀ p n, p ∈ S → cell (f r t p n) i j = g.red p n := by
  -- Ask for every cell; allow an independent increment of fuel.
  let J := Demand A B X a U V
  let I := J × ℕ
  let r (i : I) := i.1.r
  let t (i : I) := i.1.t
  let k (i : I) := i.1.src
  let j (i : I) := i.1.tgt
  let q (d : J) := request d.r d.t ((U d.r).d d.src) ((V d.t).d d.tgt)
  obtain ⟨T, hT, hd, hf, hs⟩ := launch A B X a r t
    (fun i => (U (r i)).d (k i)) (fun i => (V (t i)).d (j i))
    (fun i => Real.exp (q i.1) + i.2)
    (fun _ => le_add_of_nonneg_right (by positivity))
  have hs₂ (i n) : T.see i two n := hs i two n (i.1.pass.paid (T.one i) n)
  obtain ⟨F, hw, hF⟩ := (h I T r t hT hs₂ _
    (bounded_one T (fun i => U (r i)) k (fun i => (hd i).1))
    (faceted_one T _ _)).lift j
    (T.lin_f.of_le' fun i => (hd i).2)
  have red (d : J) (m p n) (hn : T.see (d, m) p n) :
      cell (f d.r d.t p n) d.src d.tgt = (F (d, m)).red p n := by
    rw [cell, ← Category.assoc]
    exact hF (d, m) p n hn
  -- Lift doesn't depend on increment, by comparison at 2.
  have same (d : J) (m : ℕ) : F (d, m) = F (d, 0) :=
    Grain.Map.red_ext two fun n =>
      (red d m two n (hs₂ _ _)).symm.trans (red d 0 two n (hs₂ _ _))
  -- Cost at zero increment.
  have hpoly : Poly q (fun d => T.u (d, 0)) := by
    have h : Moderate q (fun d => (T.f (d, 0) : ℝ)) :=
      ((Moderate.const q 2).mul (Poly.refl q).exp).of_le' fun d => by
        rw [abs_of_pos (zero_lt_one.trans_le (T.one_real _))]
        simpa only [Nat.cast_zero, add_zero] using (hf (d, 0)).2
    exact h.ell
  obtain ⟨N, hN⟩ : ∃ N, ∀ d : J,
      Overflow.Cost N (|d.r| + |d.t|) ((U d.r).d d.src) ((V d.t).d d.tgt) (F (d, 0)) :=
    cost_iff.mpr ((hw.reindex (fun d => (d, 0))).mono hpoly)
  -- Comparison everywhere by going to higher fuel.
  refine ⟨N, ?_⟩
  intro r t hp i j
  let d : J := ⟨r, t, hp, i, j⟩
  refine ⟨F (d, 0), hN d, ?_⟩
  intro p n hp
  obtain ⟨m, hm⟩ := exists_nat_gt (Real.exp d.r * (n * (reserve A X p : ℝ)))
  rw [← same d m]
  exact red d m p n (hs (d, m) p n (paid_by_reserve _ _ _ _ _ _ _ _ _ hp
    (hm.le.trans (le_trans (le_add_of_nonneg_left (Real.exp_pos _).le) (hf (d, m)).1))))

lemma cost_mono {A B : Grain C.R} {f : A.Map B} {r : ℝ} {x y : ℤ} {n N : ℕ}
    (h : Overflow.Cost n r x y f) (hle : n ≤ N) : Overflow.Cost N r x y f := by
  intro t ht
  apply le_trans _ (h t ht)
  rw [← ocost_eq_cost, lg_eq_ell]
  exact ocost_mono _ (pow_le_pow_right₀
    (by linarith [abs_nonneg r, ell_nonneg x, ell_nonneg y]) hle)

lemma sends_y {r t : ℝ} (hp : Pass A B X a r t) :
    ∃ H, ∀ k n, Sends (yc A B X a r t two n) k (k - H) := by
  refine ⟨_, fun k n => paid_y A B X a (le_refl 0) (fun v l => ?_) k⟩
  rw [sub_zero]
  exact hp v n l

lemma realize (ha : A.Strong) (hb : B.Strong) :
    ∃ n, ∀ r t, Pass A B X a r t → ∃ f : A.Bridge B X a r t, Shield.Quiet n f := by
  choose N hN using fun v =>
    promote A B X a (fun r => A.i.L X a r v) (fun t => B.i.L X a t v)
      (fun r t => lc A B X a r t v) (fun _ _ _ _ h hs => (h.full ha hb hs).2 v)
  obtain ⟨n, hn⟩ := promote A B X a (A.i.Y X a) (B.i.Y X a)
    (yc A B X a) (fun _ _ _ _ h hs => (h.full ha hb hs).1)
  refine ⟨max n (Finset.univ.sup N), ?_⟩
  intro r t hp
  obtain ⟨H, hH⟩ := sends_y A B X a hp
  obtain ⟨y, hy, -, cy⟩ := literal (two_mem A.guarded) (yc A B X a r t)
    (fun p n _ => tidy_yc A B X a r t p n) hH (hn r t hp)
  choose l hl low cl using fun v =>
    literal (K := 0) (two_mem A.guarded) (lc A B X a r t v)
      (fun p n _ => tidy_lc A B X a r t v p n) (fun k n => by rw [sub_zero]; exact hp v n k)
      (hN v r t hp)
  let f : A.Bridge B X a r t := {
    l := l
    y := y
    sync I h f hf ha v p n hp := by
      rw [cmp_unique A B I h f hf, hl v p n hp, enter_lc]
    projects v p n hp := by
      rw [hy p n hp, hl v p n hp, π_yc A B X a r t v p n hp] }
  exact ⟨f, ⟨fun v i j h => low v i j (by rw [sub_zero]; exact h),
    fun v i j => cost_mono (cl v i j)
      (le_max_of_le_right (Finset.le_sup (Finset.mem_univ v))),
    fun i j => cost_mono (cy i j) (le_max_left ..)⟩⟩

end Stage

/-- Exact bridging for strong shields at a given geometry. -/
public theorem interleave {P : Plaza} {L : Alphabet P} {C : Chamber L} {D : Dock C.Z}
    {K : Sky L} {M : Menu} {S : Finset Nat.Primes} {s : Scene M S}
    (A B : Shield D K s) (ha : A.Strong) (hb : B.Strong) :
    A.Exact B where
  crosses X := by
    obtain ⟨ρ, hρ, h⟩ := Stage.gap A B X ha hb
    refine ⟨ρ, hρ, fun a r t hrt => ?_⟩
    obtain ⟨_, hn⟩ := Stage.realize A B X a ha hb
    obtain ⟨f, _⟩ := hn r t (h a r t hrt)
    exact ⟨f⟩
  unique := bridge_unique A B
  tame X a := by
    obtain ⟨n, hn⟩ := Stage.realize A B X a ha hb
    refine ⟨n, fun r t f => ?_⟩
    obtain ⟨g, hg⟩ := hn r t (Stage.pass_of_bridge A B X a f)
    rwa [(bridge_unique A B X a r t).allEq f g]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Armor
