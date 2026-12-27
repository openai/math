module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.Tower.RAM
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Level.Discrim

/-!
# Field construction

Assemble tower with the two different degree bounds. Three eventual
inequalities: slow log-degree budget controls ramification at S,
large log-degree budget controls depth at ℓ and discriminant, and
the Sha order dominates costs at the first tower level.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.FieldEnd

open Common P2 Tower Filter
variable {k : Knob}

/-- Cost factors: slow (including fixed costs), fast ℓ-part for F,
and individual fields over F. -/
def slow (X : Surface) (J : Level) (ℓ : Nat.Primes) (w : ℕ) (s : Stage k) :=
  fixed X J ℓ * (2^w * s.D) ^ rate X 2

def fast (X : Surface) (ℓ : Nat.Primes) (s : Stage k) :=
  (ℓ.val ^ s.pow 102) ^ slope X ℓ

def extra (X : Surface) (B : ℕ) (s : Stage k) :=
  s.pow B * s.D ^ (2*X.g)

def total (S : Finset Nat.Primes) (ℓ : Nat.Primes) : ℝ :=
  ∑ q ∈ insert ℓ S, Real.log q

variable (X : Surface) (J : Level) (S : Finset Nat.Primes) (ℓ : Nat.Primes) (w B : ℕ)

structure Budget (s : Stage k) : Prop where
  small : 2 * (Real.log (slow X J ℓ w s) + Real.log (extra X B s) + total S ℓ) ≤ s.P
  big : 2 * (Real.log (slow X J ℓ w s) + Real.log (fast X ℓ s)
    + Real.log (extra X B s) + total S ℓ) ≤ s.P ^ 110
  period : s.P + Real.log (slow X J ℓ w s) + s.m * Real.log 2
    ≤ s.pow 102 * Real.log ℓ

lemma slow_pos (s : Stage k) : 0 < slow X J ℓ w s :=
  mul_pos (fixed_pos X J ℓ.prop.ne_zero) (by positivity)

lemma fast_pos (s : Stage k) : 0 < fast X ℓ s :=
  pow_pos (pow_pos ℓ.prop.pos _) _

lemma extra_pos (s : Stage k) : 0 < extra X B s := by unfold extra; positivity

lemma total_ge {q} (h : q ∈ insert ℓ S) : Real.log q ≤ total S ℓ :=
  Finset.single_le_sum (f := fun q : Nat.Primes => Real.log q)
    (fun q _ => (Real.log_pos (Nat.one_lt_cast.mpr q.prop.one_lt)).le) h

lemma total_pos : 0 < total S ℓ :=
  (Real.log_pos (Nat.one_lt_cast.mpr ℓ.prop.one_lt)).trans_le
    (total_ge S ℓ (Finset.mem_insert_self ..))

lemma log_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    Real.log (a*b : ℕ) = Real.log a + Real.log b := by
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]

open Asymptotics

lemma log_pow (a b : ℕ) :
    Real.log (a^b : ℕ) = b * Real.log a := by rw [Nat.cast_pow, Real.log_pow]

lemma cast_pow (s : Stage k) (n : ℕ) : (s.pow n : ℝ) = s.P ^ n := by
  rw [Stage.pow_eq, Nat.cast_pow, Stage.cast_base]

lemma slower {i j : ℕ} (h : i < j) :
    (fun s => s.P ^ i) =o[k.life] (fun s => s.P ^ j) :=
  (isLittleO_pow_pow_atTop_of_lt h).comp_tendsto k.tendsto_P

lemma const (c : ℝ) : (fun _ => c) =o[k.life] Stage.P :=
  isLittleO_const_left.mpr (.inr (tendsto_atTop_mono
    (fun _ => le_abs_self _) k.tendsto_P))

lemma log_slow (i : ℕ) : (fun s => Real.log (s.pow i)) =o[k.life] Stage.P := by
  simp only [cast_pow, Real.log_pow]
  exact (Real.isLittleO_log_id_atTop.comp_tendsto k.tendsto_P).const_mul_left _

lemma slow_small :
    (fun s => Real.log (slow X J ℓ w s)) =o[k.life] Stage.P := by
  have hfix := fixed_pos X J ℓ.prop.ne_zero
  simp (disch := positivity) only [slow, log_mul, log_pow]
  exact (const _).add (((const _).add (log_slow _)).const_mul_left _)

lemma extra_small :
    (fun s => Real.log (extra X B s)) =o[k.life] Stage.P := by
  simp (disch := positivity) only [extra, log_mul, log_pow]
  exact (log_slow B).add ((log_slow _).const_mul_left _)

lemma fast_small :
    (fun s => Real.log (fast X ℓ s)) =o[k.life] (fun s => s.P ^ 110) := by
  simp only [fast, log_pow, cast_pow, mul_comm _ (Real.log _)]
  exact ((slower (by decide)).const_mul_left _).const_mul_left _

lemma estimate {f g : Stage k → ℝ} (h : f =o[k.life] g)
    (hg : ∀ s, 0 ≤ g s) :
    ∀ᶠ s in k.life, f s ≤ g s :=
  (h.bound zero_lt_one).mono fun s hs =>
    (le_abs_self _).trans (by rwa [one_mul, Real.norm_of_nonneg (hg s)] at hs)

lemma budgets (k : Knob) : ∀ᶠ s in k.life, Budget X J S ℓ w B s := by
  have ha := slow_small (k := k) X J ℓ w
  have hb := fast_small (k := k) X ℓ
  have hc := extra_small (k := k) X B
  have ht := const (k := k) (total S ℓ)
  have sp (n : ℕ) (hn : 1 < n) : Stage.P =o[k.life] (fun s => s.P ^ n) := by
    simpa only [pow_one] using slower (k := k) hn
  have e₁ := estimate (((ha.add hc).add ht).const_mul_left 2) (fun s => s.P_pos.le)
  have hp := sp 110 (by decide)
  have e₂ := estimate (((((ha.trans hp).add hb).add (hc.trans hp)).add
    (ht.trans hp)).const_mul_left 2) (fun _ => by positivity)
  have hp' := sp 102 (by decide)
  have e₃ := ((hp'.add (ha.trans hp')).add
    ((slower (show 100 < 102 by decide)).const_mul_left (Real.log 2))).bound
      (Real.log_pos (Nat.one_lt_cast.mpr ℓ.prop.one_lt))
  filter_upwards [e₁,e₂,e₃] with s h₁ h₂ h₃
  refine ⟨h₁,h₂,?_⟩
  rw [Stage.m, cast_pow, cast_pow, mul_comm _ (Real.log 2), mul_comm _ (Real.log ℓ)]
  exact (le_abs_self _).trans (by rwa [Real.norm_of_nonneg (pow_nonneg s.P_pos.le _)] at h₃)

variable {X J S ℓ w B}
variable {s : Stage k} (b : Budget X J S ℓ w B s)

include b

lemma Budget.card {E : Level} (he : E.degree ∣ slow X J ℓ w s)
    {a t : ℕ} (ha : a ≤ 2 ^ s.m)
    (ht : ℓ.val ^ s.pow 102 ≤ E.degree * t * a) :
    Real.exp s.P ≤ t := by
  have ht' : ℓ.val ^ s.pow 102 ≤ slow X J ℓ w s * t * 2^s.m :=
    ht.trans (Nat.mul_le_mul (Nat.mul_le_mul_right _
      (Nat.le_of_dvd (slow_pos ..) he)) ha)
  have hpos := lt_of_lt_of_le (pow_pos ℓ.prop.pos _) ht'
  have post := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right hpos)
  have hlog := Real.log_le_log (Nat.cast_pos.mpr (pow_pos ℓ.prop.pos _))
    (Nat.cast_le.mpr ht')
  rw [log_pow, log_mul (by apply mul_pos (slow_pos ..) post) (by positivity),
    log_mul (slow_pos ..) post, log_pow, Nat.cast_ofNat] at hlog
  apply (Real.le_log_iff_exp_le (Nat.cast_pos.mpr post)).mp
  linarith only [hlog,b.period]

lemma Budget.field {F : Level}
    (hu : ∀ q ∉ S, q ≠ ℓ → ∀ u : Above q, u.inertia ≤ Gal F)
    (hf : F.degree ∣ slow X J ℓ w s * fast X ℓ s) :
    Real.log F.degree ≤ s.P ^ 110 ∧ F.logRootDisc ≤ s.P ^ 110 := by
  have hur (q : Nat.Primes) (hq : q ∉ insert ℓ S) : F.Unram q :=
    ((Above.root q).inertia_le_iff F).mp (hu _ (by aesop) (by aesop) _)
  have hdisc : F.logRootDisc ≤ total S ℓ + Real.log F.degree :=
    F.logRootDisc_le _ hur
  have hlog := Real.log_le_log (Nat.cast_pos.mpr F.degree_pos)
    (Nat.cast_le.mpr (Nat.le_of_dvd (mul_pos (slow_pos ..) (fast_pos ..)) hf))
  rw [log_mul (slow_pos ..) (fast_pos ..)] at hlog
  have hx := Real.log_nonneg (Nat.one_le_cast.mpr (extra_pos X B s))
  have ht := total_pos S ℓ
  have hb := b.big
  have hp := pow_pos s.P_pos 110
  constructor
  · linarith
  · linarith

omit b in
lemma prime_ne {p q : Nat.Primes} (h : p ≠ q) : ¬ p.val ∣ q.val :=
  fun hh => h (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.prop q.prop).mp hh))

lemma Budget.ram {F : Level} (hf : F.degree ∣ slow X J ℓ w s * fast X ℓ s)
    (hℓ : ℓ ∉ S)
    (L : Level) (hc : Cover F L (extra X B s)) :
    (∀ q ∈ S, logDiff L q ≤ s.P) ∧ logDiff L ℓ ≤ s.P ^ 120 := by
  constructor
  · intro q hq
    refine (hc.diff (extra_pos ..) q (slow_pos ..) hf ?_).trans
      (le_trans ?_ b.small)
    · intro h
      exact prime_ne (ne_of_mem_of_not_mem hq hℓ)
        (q.prop.dvd_of_dvd_pow (q.prop.dvd_of_dvd_pow h))
    · gcongr
      exact total_ge S ℓ (Finset.mem_insert_of_mem hq)
  · refine (hc.diff (extra_pos ..) ℓ (mul_pos (slow_pos ..) (fast_pos ..))
      (hf.trans (dvd_mul_right _ 1)) ℓ.prop.not_dvd_one).trans ?_
    rw [log_mul (slow_pos ..) (fast_pos ..)]
    refine le_trans ?_ (b.big.trans (pow_le_pow_right₀ s.one_lt_P.le (by decide)))
    gcongr
    exact total_ge S ℓ (Finset.mem_insert_self ..)

lemma Budget.finish {p : Nat.Primes} (h : Params X S s p ℓ)
    (N : ℕ) (hj : X.K ≤ J)
    (hu : ∀ q ∉ S, ∀ u : Above q, u.inertia ≤ Gal J)
    (hr : ∀ x : Qbar, x ^ N = 1 → x ∈ J.toIntermediateField)
    (n : Net X (ℓ.val ^ s.pow 102)) (C : ℕ) :
    ∃ d : Atlas X p ℓ, ∃ r : Core d S s w N,
      Ordinary d S s r.F B → Toggle d s C → Nonempty (Raw X S C (B+1) s p ℓ) := by
  let T := {q | q ∉ S ∧ q ≠ ℓ}
  have hc : Clear X T J := ⟨hj,fun _ hq => h.good hq.1,fun _ hq => hu _ hq.1⟩
  obtain ⟨a,ha⟩ : ∃ a, (2 : ℕ)^a = 2^w * s.D := by
    rw [Stage.D, Stage.pow_two_eq]; exact ⟨_, pow_add ..⟩
  have hp := Tower.pair hc a
    (fun _ hq => Nat.not_dvd_of_pos_of_lt (by decide) (h.odd hq.1))
    ℓ.prop.ne_zero (fun _ hq => prime_ne hq.2) _ n
  rw [ha] at hp
  obtain ⟨E,F,je,ef,hf,ts,tr,ov,de,df⟩ := hp
  obtain ⟨cp,hcp⟩ := n.equiv_center p
  obtain ⟨cl,hcl⟩ := n.equiv_center ℓ
  let d : Atlas X p ℓ := ⟨n.c, cp, cl, n.mul,
    fun σ => ⟨_,pow_ne_zero _ ℓ.prop.ne_zero,n.tors σ⟩, hcp, hcl⟩
  have u (q) (h₁ : q ∉ S) (h₂ : q ≠ ℓ) := hf.unram _ ⟨h₁,h₂⟩
  obtain ⟨deg,disc⟩ := b.field u df
  let r : Core d S s w N :=
    { E := E, F := F, KE := hj.trans je, EF := ef
      tors hx σ hs := ts σ hs _ hx
      roots hx := (Level.le_iff.mp (je.trans ef)) (hr _ hx)
      over := ov
      trivial hs := tr _ hs
      unram := u _
      degree := deg
      discr := disc
      period ha ha' U hf hn hh := b.card de ha'.le (n.period E _ ha U hf hn hh) }
  exact ⟨d,r,fun ord tog => Tower.raw h r ord tog (b.ram df h.out_ℓ)⟩

omit b

public theorem fields (X : Surface) (w N : ℕ) (hN : N ≠ 0) :
    ∀ᶠ S in atTop, ∀ ℓ ∉ S, ∀ C B : ℕ, ∃ E : ℕ,
      ∀ k : Knob, ∀ᶠ s in k.life, ∀ p, Params X S s p ℓ →
        (∃ x : X.A.Sha, addOrderOf x = ℓ.val ^ s.pow 102) →
          ∃ d : Atlas X p ℓ, ∃ r : Core d S s w N,
            Ordinary d S s r.F B → Toggle d s C → Nonempty (Raw X S C E s p ℓ) := by
  obtain ⟨J,hj,hr⟩ := roots_level X.K hN
  have hfin : Set.Finite {q | ¬ ∀ u : Above q, u.inertia ≤ Gal J} :=
    Above.eventually_inertia J
  filter_upwards [eventually_ge_atTop hfin.toFinset] with S hS
  have hu (q) (hq : q ∉ S) : ∀ u : Above q, u.inertia ≤ Gal J := by
    by_contra hh
    exact hq (hS (hfin.mem_toFinset.mpr hh))
  intro ℓ _ C B
  refine ⟨B+1,fun k => ?_⟩
  filter_upwards [budgets X J S ℓ w B k] with s b
  intro p h hsha
  obtain ⟨n⟩ := exists_net X (pow_ne_zero _ ℓ.prop.ne_zero) hsha
  exact b.finish h N hj hu hr n C

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.FieldEnd
