module
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Extend
import OAI.NumberTheory.RankCircuits.Cash
import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Buy

/-! # Moving and joining digit demands -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Dusk


open Filter OAI.NumberTheory.RankCircuits Spectrum Momentum MeasureTheory
open scoped RealInnerProductSpace Pointwise

open Topology

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Scene} {p : Nat.Primes} {α : Type}


attribute [local cash_rule] rcash_posPart


lemma profile_append (l m : List (Block E)) (q) :
    profile (l ++ m) q = max (profile l q) (profile m q) := by
  induction l with
  | nil => simp [profile,profile_nonneg]
  | cons b l ih =>
    simp only [List.cons_append,profile,ih,max_assoc]


lemma profile_locally (l : List (Block E)) (q : E) :
    ∀ᶠ r in 𝓝 q, profile l q ≤ profile l r := by
  induction l with
  | nil => exact .of_forall fun _ => le_rfl
  | cons b l ih =>
    by_cases h : q ∈ b.U
    · filter_upwards [b.region.isOpen.mem_nhds h, ih] with r hr e
      simpa only [profile,Set.indicator_of_mem h,Set.indicator_of_mem hr]
        using max_le_max (le_refl b.a) e
    · filter_upwards [ih] with r e
      simp only [profile, Set.indicator_of_notMem h]
      exact (max_le (profile_nonneg ..) e).trans (le_max_right ..)


section
variable [MeasurableSpace E] [FiniteDimensional ℝ E]


lemma error_max {h g h' g' : E → ℝ}
    (i : Licit h) (j : Licit g) (i' : Licit h') (j' : Licit g') :
    error (fun q => max (h q) (g q)) (fun q => max (h' q) (g' q)) ≤
      error h h' + error g g' := by
  rw [error,error,error,← integral_add (i.err_int i') (j.err_int j')]
  refine integral_mono ((i.max j).err_int (i'.max j'))
    ((i.err_int i').add (j.err_int j')) (fun q => ?_)
  simp only [posPart_max]
  cash


lemma ProfileFits.append [BorelSpace E] {h g : E → ℝ}
    {l m} (lfit : ProfileFits l h) (mfit : ProfileFits m g)
    (i : Licit h) (j : Licit g) :
    ProfileFits (fun n => l n ++ m n) (fun q => max (h q) (g q)) := by
  unfold ProfileFits at *
  have lim := lfit.add mfit
  rw [add_zero] at lim
  refine squeeze_zero (fun _ => error_nonneg ..) ?_ lim
  intro n
  rw [show profile (l n ++ m n) = _ from funext (profile_append _ _)]
  exact error_max i j (profile_licit _) (profile_licit _)
end


variable [CellAPI] [Finite α] [Nonempty α]
variable (F : Frame S) (x y : F.M) (f : α → Ainf p) (k : ℕ) {h g : F.M → ℝ}

lemma digit_join_ext (i : Licit h) (j : Licit g) :
    digit F x f k h + digit F x f k g =
      digit F x f k (fun q => max (h q) (g q)) := by

  obtain ⟨l,a⟩ := i.fits
  obtain ⟨m,b⟩ := j.fits
  refine tendsto_nhds_unique ((a.lim_digit F x f k i).add (b.lim_digit F x f k j)) ?_
  simpa only [simple_append] using (a.append b i j).lim_digit F x f k (i.max j)


lemma digit_move_simple (l : List (Block F.M))
    (j : Licit g)
    (he : ∀ᵐ q ∂Λ F.M, g q ≤ (profile l q - ⟪y-x,q⟫)⁺) :
    digit F y f k g ≤ simple F x f k l + stamp S p (F.site y) f := by
  refine digit_local _ _ _ _ j (by buy) ?_
  filter_upwards [ae_ne_zero, he] with q hq ge c hc cg
  have b : ⟪y-x,q⟫ < profile l q - c := by cash
  have loc := (show Continuous (inner ℝ (y-x)) by fun_prop).continuousAt.eventually_lt_const b
  obtain ⟨U,a,qU,sub⟩ := exists_away_nhds hq (show {r | _} ∈ _ from
    (profile_locally l q).and loc)
  refine ⟨U,a,qU,(a.laws.move x y f k (a:=profile l q) (by
    intro r hr
    have hr' := (sub hr).2
    cash)).trans ?_⟩
  rw [← digit_on _ _ _ _ _ a, ← digit_profile]
  refine add_le_add_left (digit_mono_gap _ _ _ _ (a.licit _) (profile_licit _) ?_) _
  refine .of_forall fun r => ?_
  by_cases hr : r ∈ U
  · rw [Set.indicator_of_mem hr]
    exact (sub hr).1.trans (le_posPart _)
  · rw [Set.indicator_of_notMem hr]
    exact posPart_nonneg _


lemma digit_move_ext (i : Licit h) (j : Licit g)
    (he : ∀ᵐ q ∂Λ F.M, g q ≤ ((h q)⁺ - ⟪y-x,q⟫)⁺) :
    digit F y f k g ≤ digit F x f k h + stamp S p (F.site y) f := by
  refine Purse.closed fun ε hε => ?_
  obtain ⟨d,hd,kd⟩ := spend_small (half_pos hε) k
  obtain ⟨l,dl⟩ := profile_dense i hd
  rw [← error_profile] at dl
  have ll := profile_licit l
  let t (q : F.M) := (g q)⁺ - |(h q)⁺ - (profile l q)⁺|
  have lt : Licit t := .of_int (Integrable.sub j (i.err_int ll))
  have move := digit_move_simple F x y f k l lt (he.mono fun q hq => by
    dsimp only [t]; cash only [hq, profile_nonneg l q])
  have err : gap g t ≤ error h (profile l) :=
    integral_mono (j.gap_int lt) (i.err_int ll) (fun q => by dsimp [t]; cash)
  rw [← digit_profile] at move
  buy [digit_gap F x f k ll i, move, digit_gap F y f k j lt]
  apply le_trans _ (add_halves ε).le
  exact add_le_add
    ((mul_le_mul_of_nonneg_left ((rev_gap_le_error i ll).trans dl.le)
      (Nat.cast_nonneg k)).trans kd)
    ((mul_le_mul_of_nonneg_left (err.trans dl.le) (Nat.cast_nonneg k)).trans kd)
