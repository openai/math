module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Ticket
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Plot.Tidy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Tariff
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TidyDial
import Mathlib.Data.Nat.Prime.Factorial

/-!
# The p-step ruler

We use m=p-1; p is fixed throughout local interpolation. The toll then
misses p and the band reaches nearly an entire period.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed
open _root_.CategoryTheory CategoryTheory Category P2 P3 P3.Odd SharedCat Log BSD.Bound

structure Pan (p : Nat.Primes) where
  r : Ruler
  m : r.m = p.val-1
  I : NonemptyInterval ℝ
  le : I ≤ r.band

variable {R : Realization} {p : Nat.Primes}

namespace Pan

variable (d : Pan p)


lemma m_add : (d.r.m : ℝ) + 1 = p.val := by
  rw [d.m,Nat.cast_sub p.prop.one_lt.le,Nat.cast_one,sub_add_cancel]

lemma on {J : NonemptyInterval ℝ} (hj : J ≤ d.r.band) {s : Skin p} {k : ℕ}
    (h : ∀ θ ∈ s.1, Real.exp (freqVal θ k) ∈ Set.Ico J.fst J.snd) :
    On s k J := by
  obtain ⟨a,b⟩ := d.r.le_band.mp hj
  rw [d.m_add] at b
  exact ⟨d.r.s_pos.trans_le a,b.trans ((sub_le_self _ d.r.e_pos.le).trans
    (mul_le_mul_of_nonneg_left a (by positivity))),h⟩

lemma toll_free (x : AbsPlace) (hx : x.base = .finite p) :
    toll d.r.m (.inl x) = 0 := by
  rw [toll_nonarch _ (by rw [AbsPlace.IsArch,hx]; exact nofun),Pole.growth_inl]
  let v : PhasePlace p := ⟨x,hx⟩
  rw [← PhasePlace.norm_read v, map_natCast, ← map_natCast (algebraMap (Padic p) (Common.Hodge.Cp p)),
    norm_algebraMap', Padic.norm_natCast_eq_one_iff.mpr,Real.log_one,mul_zero,neg_zero]
  rw [p.prop.coprime_iff_not_dvd,d.m,p.prop.dvd_factorial,not_le]
  exact Nat.sub_lt p.prop.pos Nat.one_pos


def rent : Pole := d.r.s • toll d.r.m

lemma rent_nonneg : 0 ≤ d.rent :=
  smul_nonneg d.r.s_pos.le (toll_nonneg _)

lemma rent_free (s) : Allows p d.rent s s := by
  intro x hx
  rw [rent,Pole.smul_apply,d.toll_free x hx,mul_zero,sub_self]


structure Can (a : Pole) (z : Qbar) : Prop where
  good : PGood p z
  tariff : d.r.tariff d.I z ≤ a

lemma can_one : d.Can d.rent 1 := by
  refine ⟨by simp, (d.r.tariff_bound d.le (le_refl 0) (by simp)).trans ?_⟩
  simp [rent]


variable [R.World] (w : Loom R p)

open Classical in
def op (z : Qbar) : R.Operator w.dir :=
  if z = 0 then 0 else d.r.dial (R.ops w.dir) d.I z

variable {a : Pole}

lemma admits {z} (h : d.Can a z) : (d.op w z).Admits a := by
  unfold op
  split
  · exact .zero
  · rename_i hz
    exact (d.r.dial_admits (R.costs _) d.le hz).mono h.tariff

def hang (z) (h : d.Can a z) : R.OSat w.dir a :=
  (d.op w z).repr (d.admits w h)


lemma plays (z) (h : d.Can a z) :
    (R.ops w.dir).Plays (PGood p) (d.hang w z h).motion d.I z := by
  rw [hang,Motion.repr_motion,op]
  split
  · subst z; exact .zero
  · rename_i hz
    exact d.r.plays (R.costs _).laws (R.costs _).full _ d.le _ hz h.good

lemma away (z) (h : d.Can a z) {J} (le : J ≤ d.r.band) (away : d.r.Away d.I J) :
    (R.ops w.dir).Plays (PGood p) (d.hang w z h).motion J 0 := by
  rw [hang,Motion.repr_motion,op]
  split
  · exact .zero
  · exact d.r.plays_away (R.costs _).laws (R.costs _).full _ le away _


variable {I₀ : Type} {B : Budget I₀}

structure OK (B : Budget I₀) (D : I₀ → Pan p) : Prop where
  step : ScaledModerate B.v B.T (fun i => (D i).r.s)
  ratio : ScaledModerate B.v B.T (fun i => (D i).r.s / (D i).r.e)

variable {D : I₀ → Pan p}

lemma OK.pull (h : OK B D) {J : Type} (r : J → I₀) :
    OK (B.comp r) (D ∘ r) :=
  ⟨h.step.comp _,h.ratio.comp _⟩

lemma ok_m : ScaledModerate B.v B.T (fun i => (D i).r.m) := by
  simp only [m]
  exact .const ..

lemma OK.rent (h : OK B D) : WidthOK B (fun i => (D i).rent) :=
  (toll_ok ok_m h.step).of_le (fun _ => le_posPart _)


lemma OK.hang (h : OK B D) (W : I₀ → Loom R p)
    {A : I₀ → Pole} (hA : ∀ i, 0 ≤ A i) (width : WidthOK B A)
    (Z : I₀ → Qbar) (hz : ∀ i, (D i).Can (A i) (Z i)) :
    TidySat R.plot B (fun i => (D i).hang (W i) (Z i) (hz i)) := by
  apply TidyMotion.repr _ (R.tidy_sWire ..) width
  have tw : WidthOK B (fun i => ((D i).r.tariff (D i).I (Z i))⁺) :=
    width.of_le (fun i => sup_le (hz i).tariff (hA i))
  apply TidyMotion.cases (R.tidy_sWire ..) (R.tidy_sWire ..) (fun i => Z i = 0)
  · exact (TidyMotion.zero (R.tidy_sWire ..) (R.tidy_sWire ..)).congr
      (fun i => (ite_eq_left i.prop).symm)
  · exact (R.tidy_dial' _ (fun _ => (D _).le) (fun i => i.prop)
      ok_m (h.step.comp Subtype.val) (h.ratio.comp Subtype.val) (tw.pull _)).congr
      (fun i => (ite_eq_right i.prop).symm)


end Pan

section

variable {I : Type} {B : Budget I} [R.World] {W : I → Loom R p}

abbrev Tight (R : Realization) (B : Budget I) (S : I → Set ℝ) {X Y : I → Raw R.A}
    (f : ∀ i, X i ⟶ Y i) :=
  R.plot.Tidy B (fun i => R.live (S i)) f


namespace Tight

variable {S : I → Set ℝ} {X : I → Raw R.A}
    (hx : Tight R B S (fun i => 𝟙 (X i)))
    {n : I → ℕ} (hn : Poly B.v (fun i => n i))
    {f : ∀ i, X i ⟶ X i} (hf : Tight R B S f)
include hx hn hf
omit [R.World]

lemma pow : Tight R B S (fun i => Spindle.pow (f i) (n i)) := by
  let l (i) : List (End (X i)) := List.replicate (n i) (f i)
  refine (hx.list_prod l (by simpa [l]) ?_).congr (fun i => by simp [l,Spindle.pow])
  exact (hf.pull Sigma.fst).congr (fun j => by simp [l])

lemma sieve : Tight R B S (fun i => Loom.sieve (n i) (f i)) := by
  let K (i : I) := Loom.topVotes (n i)
  let m i := 2*n i-1
  have card : ScaledModerate B.v B.T (fun i => Fintype.card (K i)) :=
    (hn.moderate.scaled _).congr (fun i => by simp [K,Loom.topVotes]; omega)
  refine (Plot.Tidy.sum hx.src hx.src card
    (fun i j => Loom.vote (A := End _) (m i) (f i) j.val) ?_).congr (fun i =>
      Finset.sum_attach (K i) (Loom.vote (A := End _) _ _))
  let J := Σ i, (K i)
  let v := (B.comp (Sigma.fst (β := fun i => ↥(K i)))).v
  have both : Poly v (fun j : J => (2*n j.1 : ℕ)) := by
    push_cast
    exact (Poly.const ..).mul (hn.comp _)
  have a : Poly v (fun j : J => (j.2.val:ℝ)) :=
    both.of_le' (fun j => by
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast (Finset.mem_Ico.mp j.2.property).2.le)
  have b : Poly v (fun j : J => ((m j.1 - j.2.val : ℕ):ℝ)) :=
    both.of_le' (fun j => by
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast (show m j.1 - j.2.val ≤ 2*n j.1 by unfold m; omega))
  refine ((pow (hx.pull _) b ((hx.sub hf).pull _)).comp
    (pow (hx.pull _) a (hf.pull _))).nsmul (n := fun j => (m j.1).choose j.2.val) ?_
  refine (((both.mul (Poly.const _ (Real.log 2))).exp.of_le' (fun j => ?_)).scaled _)
  rw [abs_of_nonneg (by positivity),Real.exp_nat_mul, Real.exp_log (by norm_num)]
  exact_mod_cast (Nat.choose_le_two_pow _ _).trans
    (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..))

end Tight

namespace Loom

structure Nice (B : Budget I) (S : I → Set ℝ) (W : I → Loom R p) : Prop where
  ok : OK B W
  mem : ∀ i, (W i).x ∈ S i

namespace Nice

variable {S : I → Set ℝ} (h : Nice B S W)
include h

omit [R.World] in
lemma pull {J : Type} (r : J → I) :
    Nice (B.comp r) (S ∘ r) (W ∘ r) :=
  ⟨ScaledModerate.comp h.ok _,fun _ => h.mem _⟩

lemma pipe (s t : I → ℝ) : Tight R B S (fun i => (W i).pipe (s i) (t i)) :=
  ⟨h.ok.pipe s t,fun i => (W i).pipe_over (h.mem i)⟩


lemma clean (s : I → ℝ) : Tight R B S (fun i => 𝟙 ((W i).win (s i))) :=
  (h.pipe s s).congr (fun i => (W i).pipe_self _)

lemma run {s t : I → ℝ} {a : I → Pole} {f : ∀ i, R.OSat (W i).dir (a i)}
    (hf : TidySat R.plot B f) (ha : ∀ i, Allows p (a i) (s i) (t i)) :
    Tight R B S (fun i => (W i).run (s i) (t i) (f i)) :=
  ⟨h.ok.run hf ha,fun i => (W i).run_over _ (h.mem i)⟩

end Nice
end Loom
end


/-! ## Choice of frequency -/

namespace Ping

variable (p)

/-- Nominal exponential frequency. -/
def freq (k : ℕ) : ℝ := p.val^k

lemma one_le (k) : 1 ≤ freq p k :=
  one_le_pow₀ (by exact_mod_cast p.prop.one_lt.le)

lemma pos (k) : 0 < freq p k := zero_lt_one.trans_le (one_le p k)

lemma exp_val (k : ℕ) (θ : Phase p) :
    Real.exp (freqVal θ k) = freq p k * Real.exp (-θ.time) := by
  rw [exp_freqVal,zpow_natCast,Real.exp_neg,div_eq_mul_inv]
  rfl


lemma exp_low {t : ℝ} (h : t ≤ Phase.period p) :
    (p.val : ℝ)⁻¹ ≤ Real.exp (-t) := by
  have : (0 : ℝ) < p.val := by exact_mod_cast p.prop.pos
  rw [← Real.exp_log this, ← Real.exp_neg, Real.exp_le_exp]
  exact neg_le_neg h

variable {p} (w : Loom R p) (a : ℝ)

def minFreq := max (max 1 a) (w.d * (p.val / Phase.period p))

lemma exists_pick : ∃ k, w.Large k ∧ a < freq p k ∧
    freq p k ≤ minFreq w a * p.val := by
  have hp : (1 : ℝ) < p.val := by exact_mod_cast p.prop.one_lt
  obtain ⟨k,b,c⟩ := exists_nat_pow_near
    (show 1 ≤ minFreq w a from le_max_of_le_left (le_max_left ..)) hp
  refine ⟨k+1,?_,(le_max_of_le_left (le_max_right ..)).trans_lt c, ?_⟩
  · rw [Loom.Large,le_div_iff₀ (zero_lt_one.trans hp),mul_comm (Phase.period p),
      ← div_le_iff₀ (Phase.period_pos p), mul_div_assoc]
    exact (le_max_right ..).trans c.le
  · rw [freq,pow_succ]
    gcongr

def pick := (exists_pick w a).choose

lemma large : w.Large (pick w a) := (exists_pick w a).choose_spec.1

lemma lt : a < freq p (pick w a) := (exists_pick w a).choose_spec.2.1


lemma cheap {I : Type} {B : Budget I} {W : I → Loom R p} (h : Loom.OK B W)
    {A : I → ℝ} (ha : ScaledModerate B.v B.T A) :
    ScaledModerate B.v B.T (fun i => freq p (pick (W i) (A i))) := by
  have m : ScaledModerate B.v B.T (fun i => minFreq (W i) (A i)) :=
    ((ScaledModerate.const _ _ 1).max ha).max (ScaledModerate.mul h (.const ..))
  apply (m.mul (ScaledModerate.const _ _ p.val)).of_le'
  intro i; rw [abs_of_pos (pos ..)]
  exact (exists_pick ..).choose_spec.2.2

end Ping
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed
