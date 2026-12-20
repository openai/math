module
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Simple
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Mist
import OAI.NumberTheory.RankCircuits.Cash
import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Buy

/-! # Completing the simple demand construction -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Dusk


open Filter OAI.NumberTheory.RankCircuits Spectrum Momentum MeasureTheory
open scoped RealInnerProductSpace Pointwise

open Topology

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Scene} {p : Nat.Primes} {α : Type}


section
variable [MeasurableSpace E] [FiniteDimensional ℝ E]

def gap (h g : E → ℝ) := ∫ q, ((h q)⁺ - (g q)⁺)⁺ ∂Λ _
def error (h g : E → ℝ) := ∫ q, |(h q)⁺ - (g q)⁺| ∂Λ _

lemma gap_nonneg (h g : E → ℝ) : 0 ≤ gap h g :=
  integral_nonneg fun _ => posPart_nonneg _

lemma error_nonneg (h g : E → ℝ) : 0 ≤ error h g :=
  integral_nonneg fun _ => abs_nonneg _

@[simp] lemma gap_self (h : E → ℝ) : gap h h = 0 := by simp [gap]

@[simp] lemma error_self (h : E → ℝ) : error h h = 0 := by simp [error]

lemma gap_eq_zero {h g : E → ℝ}
    (he : ∀ᵐ q ∂Λ E, h q ≤ (g q)⁺) :
    gap h g = 0 :=
  integral_eq_zero_of_ae (he.mono fun _ e =>
    posPart_eq_zero.mpr (sub_nonpos.mpr (sup_le e (posPart_nonneg _))))

lemma error_comm (h g : E → ℝ) : error h g = error g h :=
  integral_congr_ae (.of_forall fun _ => abs_sub_comm _ _)

lemma error_profile (h : E → ℝ) (l : List (Block E)) :
    error h (profile l) = ∫ q, |(h q)⁺ - profile l q| ∂Λ _ := by
  simp only [error,posPart_eq_self.mpr (profile_nonneg ..)]


variable {h g t : E → ℝ}

lemma Licit.gap_int (i : Licit h) (j : Licit g) :
    Integrable (fun q => ((h q)⁺ - (g q)⁺)⁺) (Λ E) :=
  (Integrable.sub i j).pos_part

lemma Licit.err_int (i : Licit h) (j : Licit g) :
    Integrable (fun q => |(h q)⁺ - (g q)⁺|) (Λ E) :=
  (Integrable.sub i j).abs

lemma gap_le_error (i : Licit h) (j : Licit g) :
    gap h g ≤ error h g :=
  integral_mono (i.gap_int j) (i.err_int j)
    (fun _ => sup_le (le_abs_self _) (abs_nonneg _))

lemma rev_gap_le_error (i : Licit h) (j : Licit g) :
    gap g h ≤ error h g :=
  (gap_le_error j i).trans_eq (error_comm g h)

theorem rcash_posPart (x : ℝ) : x⁺ = max x 0 := rfl

attribute [local cash_rule] rcash_posPart

lemma gap_triangle (i : Licit h) (j : Licit g) (k : Licit t) :
    gap h t ≤ gap h g + gap g t := by
  rw [gap,gap,gap,← integral_add (i.gap_int j) (j.gap_int k)]
  refine integral_mono (i.gap_int k) ((i.gap_int j).add (j.gap_int k)) ?_
  intro q
  cash only

lemma error_triangle (i : Licit h) (j : Licit g) (k : Licit t) :
    error h t ≤ error h g + error g t := by
  rw [error,error,error,← integral_add (i.err_int j) (j.err_int k)]
  exact integral_mono (i.err_int k) ((i.err_int j).add (j.err_int k))
    (fun _ => abs_sub_le ..)


/-- Approximation by simple profiles in L¹ on positive parts. -/
def ProfileFits (l : ℕ → List (Block E)) (h : E → ℝ) :=
  Tendsto (fun n => error h (profile (l n))) atTop (𝓝 0)

lemma ProfileFits.self (l : List (Block E)) : ProfileFits (fun _ => l) (profile l) := by
  simp [ProfileFits]

lemma Licit.fits [BorelSpace E] (i : Licit h) : ∃ l, ProfileFits l h := by
  choose l g using fun n : ℕ => profile_dense i (show 0 < 1 / ((n:ℝ)+1) by positivity)
  use l
  exact squeeze_zero (fun _ => error_nonneg ..)
    (fun n => (error_profile h (l n)).le.trans (g n).le)
    tendsto_one_div_add_atTop_nhds_zero_nat

end


variable {F : Frame S} {x : F.M} {f : α → Ainf p} {k : ℕ}
variable {h g : F.M → ℝ}

lemma Extends.profile (F : Frame S) (x : F.M) (f : α → Ainf p) (k)
    (l : List (Block F.M)) :
    Extends F x f k (profile l) (simple F x f k l) := by
  intro ε hε
  refine ⟨l, ?_, (Close.refl ..).mono hε.le⟩
  rwa [← error_profile,error_self]


variable [Finite α] [Nonempty α] [CellAPI]

lemma Extends.le {a b : Ledger S p α}
    (ha : Extends F x f k h a) (hb : Extends F x f k g b)
    (i : Licit h) (j : Licit g) :
    a ≤ b + cash (k * gap h g) := by
  refine cash_close fun c hc => ?_
  let ε := (c - k * gap h g) / (2*k+2)
  have p : (0:ℝ) < 2*k+2 := by positivity
  have hε := show 0 < ε from div_pos (sub_pos.mpr hc) p
  obtain ⟨l,el,_,a_le⟩ := ha ε hε
  obtain ⟨m,em,b_le,_⟩ := hb ε hε
  have le : simple F x f k l ≤ simple F x f k m +
      cash (k * gap (Dusk.profile l) (Dusk.profile m)) := by
    simp only [gap,posPart_eq_self.mpr (profile_nonneg ..)]
    exact simple_pay ..
  rw [← error_profile] at el em
  have ll := profile_licit l
  have lm := profile_licit m
  have d : gap (Dusk.profile l) (Dusk.profile m) ≤ ε + (gap h g + ε) := by

    exact (gap_triangle ll i lm).trans (add_le_add
      ((rev_gap_le_error i ll).trans el.le)
      ((gap_triangle i j lm).trans (add_le_add_right ((gap_le_error j lm).trans em.le) _)))
  buy [b_le,le,a_le]
  cash only [mul_le_mul_of_nonneg_left d (Nat.cast_nonneg (α:=ℝ) k),
    show ε * (2*k+2) = _ from div_mul_cancel₀ _ p.ne']


lemma Extends.close {a b : Ledger S p α}
    (ha : Extends F x f k h a) (hb : Extends F x f k g b)
    (i : Licit h) (j : Licit g) :
    Close (k * error h g) a b :=
  ⟨(ha.le hb i j).trans (by gcongr; exact gap_le_error i j),
    (hb.le ha j i).trans (by gcongr; exact rev_gap_le_error i j)⟩


variable (F x f k)

lemma Licit.digit_extends (i : Licit h) :
    Extends F x f k h (digit F x f k h) := by
  obtain ⟨l,fit⟩ := i.fits
  unfold ProfileFits at fit
  have kfit : Tendsto (fun n => k * error h (profile (l n))) atTop (𝓝 (0:ℝ)) := by
    simpa using fit.const_mul (k:ℝ)
  have c : CauchySeq (fun n => simple F x f k (l n)) := by
    refine cauchy_fog.mpr fun ε hε => ?_
    obtain ⟨N,r⟩ := eventually_atTop.mp (kfit.eventually_le_const (half_pos hε))
    use N
    intro m hm n hn
    have j := profile_licit (l m)
    have j' := profile_licit (l n)
    refine ((Extends.profile F x f k _).close (Extends.profile F x f k _) j j').mono ?_
    calc
      _ ≤ k * (error (profile (l m)) h + error h (profile (l n))) := by
        gcongr; exact error_triangle j i j'
      _ ≤ ε := by
        rw [mul_add,error_comm _ h]
        exact (add_le_add (r m hm) (r n hn)).trans_eq (add_halves _)
  obtain ⟨d,td⟩ := cauchySeq_tendsto_of_complete c
  refine chooseToken_spec ⟨d,?_,token_of_tendsto td (.of_forall fun _ => inferInstance)⟩
  intro ε hε
  obtain ⟨n,en,cn⟩ := ((fit.eventually_lt_const hε).and (tendsto_fog.mp td ε hε)).exists
  rw [error_profile] at en
  exact ⟨_,en,cn⟩


lemma digit_gap (i : Licit h) (j : Licit g) :
    digit F x f k h ≤ digit F x f k g + cash (k * gap h g) :=
  (i.digit_extends F x f k).le (j.digit_extends F x f k) i j


lemma ProfileFits.lim_digit {l} (fit : ProfileFits l h) (i : Licit h) :
    Tendsto (fun n => simple F x f k (l n)) atTop (𝓝 (digit F x f k h)) := by
  unfold ProfileFits at fit
  have kfit : Tendsto (fun n => k * error h (profile (l n))) atTop (𝓝 (0:ℝ)) := by
    simpa using fit.const_mul (k:ℝ)
  exact tendsto_fog.mpr fun _ hε => (kfit.eventually_le_const hε).mono fun _ he =>
    ((i.digit_extends F x f k).close (.profile F x f k _) i (profile_licit _)).symm.mono he


lemma digit_profile (l) :
    digit F x f k (profile l) = simple F x f k l :=
  tendsto_nhds_unique ((ProfileFits.self l).lim_digit _ _ _ _ (profile_licit _)) tendsto_const_nhds


lemma digit_mono_gap (i : Licit h) (j : Licit g)
    (he : ∀ᵐ q ∂Λ F.M, h q ≤ (g q)⁺) :
    digit F x f k h ≤ digit F x f k g := by
  simpa [gap_eq_zero he] using digit_gap F x f k i j


lemma digit_on (U : Set F.M) (a : Away U) (b : ℝ) :
    digit F x f k (U.indicator (fun _ => b)) = cell F x f k U b := by
  let r : Block F.M := ⟨U,a.cell,a.not_zero,b⟩
  have e : simple F x f k [r] = cell F x f k U b := by
    rw [simple_cons,simple_nil]
    exact (free_iff.mpr (a.laws.stamp x f k b)).eq
  rw [← e, ← digit_profile]
  have i := a.licit b
  have j := profile_licit [r]
  exact le_antisymm
    (digit_mono_gap F x f k i j (.of_forall fun _ =>
      (le_max_left ..).trans (le_posPart _)))
    (digit_mono_gap F x f k j i (.of_forall fun _ => le_rfl))


theorem identify : IdentifyAPI where
  eq F _ _ _ _ x f k _ a b := digit_on F x f k _ a b


omit [CellAPI] in
lemma spend_small {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    ∃ d : ℝ, 0 < d ∧ (n:ℝ)*d ≤ ε := by
  use ε / (n+1), by positivity
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith


/-- Finite local acquisition principle. -/
lemma digit_exhaust (i : Licit h) (P : Block F.M → Prop)
    (avail : ∀ᵐ q ∂Λ F.M, ∀ c : ℝ, 0 < c → c < h q →
      ∃ b, P b ∧ q ∈ b.U ∧ c ≤ b.a)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ l, (∀ b ∈ l, P b) ∧ digit F x f k h ≤ simple F x f k l + cash ε := by
  obtain ⟨d,hd,kd⟩ := spend_small hε k
  obtain ⟨l,lp,ld⟩ := exhaust P i avail hd
  refine ⟨l,lp,(digit_gap F x f k i (profile_licit l)).trans ?_⟩
  rw [digit_profile]
  gcongr
  apply le_trans _ kd
  simp only [gap,posPart_eq_self.mpr (profile_nonneg ..)]
  gcongr



lemma digit_local (i : Licit h) {r : Ledger S p α} [Token r]
    (s : stamp S p (F.site x) f ≤ r)
    (avail : ∀ᵐ q ∂Λ F.M, ∀ c : ℝ, 0 < c → c < h q →
      ∃ U, Away U ∧ q ∈ U ∧ cell F x f k U c ≤ r) :
    digit F x f k h ≤ r := by
  refine Purse.closed fun ε hε => ?_
  obtain ⟨l,lp,b⟩ := digit_exhaust F x f k i (fun b => cell F x f k b.U b.a ≤ r) (by
    filter_upwards [avail] with q hq c hc e
    obtain ⟨U,a,u,m⟩ := hq c hc e
    exact ⟨⟨U,a.cell,a.not_zero,c⟩,m,u,le_rfl⟩) hε
  refine b.trans (add_le_add_left ?_ _)
  clear b
  induction l with
  | nil => simpa
  | cons b l ih =>
    obtain ⟨m,g⟩ := List.forall_mem_cons.mp lp
    rw [simple_cons]
    exact add_le_token m (ih g)
