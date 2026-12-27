module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Pack.Evaluation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass

/-!
# Adding a list of short pieces

Cokernel fees (`Evaluation`) pay for all the new pieces (`Book`)
and their mixed score with the old piece at any subset P of unramified
primes where that piece is deck-free.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory OrderDual Filter

namespace BSD.P2.Tape.Pack
open H SharedCat Amplification

variable {ι : Type} [Fintype ι]
variable {F : Level} {J : Profile} {M : ι → Profile} {s : Set ℝ} {t : ι → Set ℝ}
variable {A : Arith} [Shifts A] [H.Good A] {T : Tape A} [T.Good] {E : Profile → ℝ}
variable {l : Nat.Primes}

namespace Adds

variable (a : Adds F J M s t)
include a

omit [Fintype ι] in
private lemma deck (i) : DeckFree (logPeriod l) (t i) := by
  intro x hx y hy n e
  obtain ⟨b,hb⟩ := a.narrow i
  obtain ⟨hx,hx'⟩ := hb hx
  obtain ⟨hy,hy'⟩ := hb hy
  by_cases hn : n = 0
  · simpa [hn,sub_eq_zero] using e
  have h : (1:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast (Int.add_one_le_iff.mpr (abs_pos.mpr hn))
  have := mul_le_mul_of_nonneg_right h (logPeriod_pos l).le
  have : 0.54 < |x-y| := by
    rw [e, abs_mul, abs_of_pos (logPeriod_pos l)]
    linarith only [lt_logPeriod l,this]
  exact False.elim ((abs_le.mpr (show -0.54 ≤ x-y ∧ x-y ≤ 0.54 by constructor <;> linarith)).not_gt this)

private lemma claims (h : Agreement T F E) (w) (hu : F.Unram l)
    {K : Profile} {u : Set ℝ} (fk : K.Phase F) (le : K ≤ J)
    (ku : On K u) (df : DeckFree (logPeriod l) u) :
    Claims A F l (fee T J M w)
      (primeSum F l Set.univ (K + ∑ i, M i) (K + ∑ i, M i) / 2) := by
  let p (i : Option ι) := i.elim K M
  have hp : ∀ i, (p i).Phase F := by
    rintro (_|i)
    · exact fk
    · exact a.phase i
  have sp : Spaced p (logPeriod l) (fun i => i.elim u t) := by
    constructor
    · rintro (_|i)
      · exact ku
      · exact a.piece i
    · rintro (_|i)
      · exact df
      · exact a.deck i
  obtain ⟨D,b⟩ := h.book hp hu sp
  obtain ⟨x,⟨b,hx⟩,wx⟩ := ((b.and (eventually_all.mpr (fun i => eventually_ge_atTop (M i).mu))).and
    (eventually_ge_atTop w)).exists
  rw [← show ∑ i, p i = K + ∑ i, M i from Fintype.sum_option _]
  refine ⟨D,b.1.trans (Finset.sum_le_sum fun v _ => le_trans ?_ (a.fee_anti h wx ..))⟩
  let d := A.shiftAt F (.finite v.1) (D v)
  let y i := atom T x d (p i)
  let sup := Finset.univ.sup y
  let new := toDual (Finset.univ.inf (fun i => T.muted d x (M i)))
  have sub i : y i ≤ sup := Finset.le_sup (Finset.mem_univ i)
  have : new ≤ sup := by
    change ofDual sup ≤ Finset.univ.inf _
    refine Finset.le_inf (fun i _ => ?_)
    exact le_trans (show ofDual sup ≤ ofDual (y (some i)) from sub (some i)) (T.spec_le_muted ..)
  have dist : dirDist new (atom T x d J) ≤ dirDist sup (y none) :=
    dirDist_mono this (h.atom_mono fk a.old le ..)
  change saving y ≤ fee _ _ _ _ d
  rw [fee, ← dirDist_toDual,saving,Fintype.sum_option]
  have eq : (∑ i, M i).mu * d.cost = ∑ i, size (y (some i)) := by
    rw [Profile.mu_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (h.size_atom (a.phase i) (hx i) d).symm
  refine le_trans ?_ (sub_le_sub_left dist _)
  rw [eq,dirDist_eq_size_sup_sub, sup_eq_left.mpr (sub none)]
  exact le_of_eq (by unfold sup; abel)

variable {P Q : Set Nat.Primes}

/-- Width inequality: retain self-score on any Q, mixed score on those
primes P where the old packet is deck-free. -/
public theorem width_bound (h : Agreement T F E)
    (pq : P ⊆ Q) (qu : Q ⊆ Retained F) (df : ∀ l ∈ P, DeckFree (logPeriod l) s)
    {w} (hw : (J + ∑ i, M i).mu ≤ w) :
    let Y := ∑ i, M i
    (∑' l : Q, primeSum F l Set.univ Y Y) / 2 + ∑' l : P, primeSum F l Set.univ J Y ≤
      (∑ i, (w * (M i).nu + ξ E (M i))) -
        (cutDeg (T.kernel w J) - cutDeg (T.kernel w (J+Y))) := by
  intro Y
  let g l := primeSum F l Set.univ J Y
  have eq : ∑' l : P, g l = ∑' l : Q, P.indicator g l := by
    rw [tsum_subtype,tsum_subtype,Set.indicator_indicator,Set.inter_eq_self_of_subset_right pq]
  have s1 : Summable (fun l : Q => primeSum F l Set.univ Y Y / 2) :=
    ((summable_primeSum F _ a.tail.compact a.tail.compact).subtype Q).div_const 2
  have s2 : Summable (fun l : Q => P.indicator g l) :=
    ((summable_primeSum F _ a.old.compact a.tail.compact).indicator P).subtype Q
  rw [eq,← tsum_div_const,← s1.tsum_add s2]
  refine sumClaims (F := F) (fun _ => fee T J M w)
    (Eventually.of_forall fun _ => a.allowed h hw) ?_
  rintro ⟨l,hl⟩
  apply Eventually.of_forall
  intro _
  dsimp only
  by_cases hp : l ∈ P
  · rw [Set.indicator_of_mem hp]
    refine (a.claims h w (qu hl) a.old le_rfl a.oldOn (df l hp)).mono ?_
    change _ ≤ primeSum F l _ (J+Y) (J+Y) / 2
    rw [score_add a.old (show Y.Phase F from a.tail)]
    unfold g
    linarith only [primeSum_nonneg F l Set.univ a.old.nonneg a.old.nonneg]
  · rw [Set.indicator_of_notMem hp, add_zero]
    have ku : On 0 ∅ := fun _ hz => absurd rfl hz
    have b := a.claims h w (qu hl) .zero a.old.nonneg ku
      (fun _ hx => hx.elim)
    rwa [zero_add] at b

public theorem extra (h : Agreement T F E)
    (pq : P ⊆ Q) (qu : Q ⊆ Retained F) (df : ∀ l ∈ P, DeckFree (logPeriod l) s) :
    let Y := ∑ i, M i
    E (J+Y) ≤ E J + primePair F P Set.univ J Y +
      primePair F Q Set.univ Y Y / 2 + ∑ i, ξ E (M i) := by
  intro Y
  have hy : Y.Phase F := a.tail
  obtain ⟨w,hw⟩ := exists_gt (J+Y).mu
  have wJ : J.mu < w := lt_of_le_of_lt (by
    rw [Profile.mu_add]; simpa using hy.mu_nonneg) hw
  have b := a.width_bound h pq qu df hw.le
  change (∑' l : Q, primeSum F l _ Y Y) / 2 + (∑' l : P, primeSum F l _ J Y) ≤
    _ - (_ - cutDeg (T.kernel w (J+Y))) at b
  rw [Finset.sum_add_distrib,← Finset.mul_sum,
    ← show Y.nu = ∑ i, (M i).nu from Profile.nu_sum ..] at b
  have eq := (h (a.old.add hy)).affine hw
  rw [Profile.mu_add,Profile.nu_add] at eq
  rw [primePair,primePair]
  linear_combination b - eq + (h a.old).affine wJ

end Adds

end BSD.P2.Tape.Pack

end OAI.NumberTheory.BirchSwinnertonDyer
