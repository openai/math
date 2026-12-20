module
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.ExtendOps
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Swing
import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Buy

/-! # Digit API from cell laws -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Dusk


open Filter OAI.NumberTheory.RankCircuits Spectrum Momentum MeasureTheory
open scoped RealInnerProductSpace Pointwise

open Topology

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Scene} {p : Nat.Primes} {α : Type}


section
variable (p) (j : ℤ)

def Block.dilate (b : Block E) : Block E where
  U := scale p j • b.U
  region := b.region.smul (scale_pos ..)
  away := (b.sane.smul (scale_pos ..)).not_zero
  a := scale p j * b.a

lemma profile_dilate (l : List (Block E)) :
    profile (l.map (Block.dilate p j)) = swing p j (profile l) := by
  funext q
  unfold swing
  induction l with
  | nil => simp [profile]
  | cons b l ih =>
    simp only [List.map_cons,profile,Block.dilate,ih]
    rw [mul_max_of_nonneg _ _ (scale_pos ..).le]
    rw [scale_neg]
    congr 1
    by_cases h : q ∈ scale p j • b.U
    · rw [Set.indicator_of_mem h]
      rw [Set.mem_smul_set_iff_inv_smul_mem₀ (scale_ne p j)] at h
      rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h]
      rw [Set.mem_smul_set_iff_inv_smul_mem₀ (scale_ne p j)] at h
      rw [Set.indicator_of_notMem h,mul_zero]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma error_swing (h g : E → ℝ) :
    error (swing p j h) (swing p j g) = error h g := by
  simp only [error,swing_pos,← mul_sub,abs_mul,abs_of_pos (scale_pos ..)]
  exact swing_integral p j (fun q => |(h q)⁺ - (g q)⁺|)

lemma ProfileFits.dilate {l} {h : E → ℝ} (fit : ProfileFits l h) :
    ProfileFits (fun n => (l n).map (Block.dilate p j)) (swing p j h) := by
  simpa only [ProfileFits,profile_dilate,error_swing] using fit

end


variable [CellAPI] [Finite α] [Nonempty α]
variable (F : Frame S) (x : F.M) (f g : α → Ainf p) (k : ℕ)

section
variable (l : List (Block F.M))


lemma simple_pre {β : Type} [Finite β] [Nonempty β] (j : β → α) :
    pre j (simple F x f k l) = simple F x (f ∘ j) k l := by
  induction l with
  | nil => simp
  | cons b l ih => rw [simple_cons,map_add,ih,b.sane.laws.pre,simple_cons]


lemma simple_const (c : Ainf p) : simple F x (fun _ : α => c) k l = 0 := by
  induction l with
  | nil => simp
  | cons b l ih => rw [simple_cons,b.sane.laws.const,ih,add_zero]


lemma simple_none : simple F x f 0 l = stamp S p (F.site x) f := by
  induction l with
  | nil => simp
  | cons b l ih => rw [simple_cons,b.sane.laws.none,ih,token_sq]


lemma simple_step {k k' : ℕ} (h : k ≤ k') :
    simple F x f k l ≤ simple F x f k' l := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [simple_cons,simple_cons]
    exact add_le_add (b.sane.laws.step x f h _) ih


lemma simple_add :
    simple F x (f+g) k l ≤ simple F x f k l + simple F x g k l := by
  induction l with
  | nil => simpa using (Away.empty.laws (F:=F)).add x f g k 0
  | cons b l ih =>
    rw [simple_cons,simple_cons,simple_cons,add_add_add_comm (cell ..)]
    exact add_le_add (b.sane.laws.add ..) ih


lemma simple_neg : simple F x (-f) k l = simple F x f k l := by
  induction l with
  | nil => simpa using (Away.empty.laws (F:=F)).neg x f k 0
  | cons b l ih => rw [simple_cons,simple_cons,ih,b.sane.laws.neg]


lemma simple_congr (he : ∀ a, (p.val : Ainf p)^k ∣ g a - f a) :
    simple F x g k l ≤ simple F x f k l + stamp S p (F.site x) g := by
  induction l with
  | nil => simp only [simple_nil]; buy
  | cons b l ih =>
    rw [simple_cons,simple_cons]
    buy [ih,(b.sane.laws (F:=F)).congr x f g k b.a he]


lemma simple_frob (j : ℤ) :
    simple F x (fun a => W.phi j (f a)) k (l.map (Block.dilate p j)) =
      simple F x f k l := by
  induction l with
  | nil => simpa using (Away.empty.laws (F:=F)).frob x f k 0 j
  | cons b l ih =>
    rw [List.map_cons,simple_cons,simple_cons,ih]
    exact congrArg (· + _) (b.sane.laws.frob ..)

end


lemma digit_from_cell : DigitLaws F p α where
  pre j x f k _ i := by
    obtain ⟨l,t⟩ := i.fits
    exact tendsto_nhds_unique_of_eventuallyEq
      (((continuous_pre j).tendsto _).comp (t.lim_digit F x f k i))
      (t.lim_digit F x _ k i)
      (.of_forall fun _ => simple_pre ..)
  const x a k _ i := by
    obtain ⟨l,t⟩ := i.fits
    exact tendsto_nhds_unique_of_eventuallyEq (t.lim_digit F x _ k i) tendsto_const_nhds
      (.of_forall fun _ => simple_const ..)
  zero x f k := by
    exact (digit_profile F x f k []).trans (simple_nil ..)
  none x f _ i := by
    obtain ⟨l,t⟩ := i.fits
    exact tendsto_nhds_unique_of_eventuallyEq (t.lim_digit F x f 0 i) tendsto_const_nhds
      (.of_forall fun _ => simple_none ..)
  stamp x f k _ i := by
    obtain ⟨l,t⟩ := i.fits
    exact ge_of_tendsto (t.lim_digit F x f k i)
      (.of_forall fun _ => stamp_le_simple ..)
  step x f k k' h _ i := by
    obtain ⟨l,t⟩ := i.fits
    exact le_of_tendsto_of_tendsto' (t.lim_digit F x f k i) (t.lim_digit F x f k' i)
      (fun _ => simple_step _ _ _ _ h)
  mono x f k := digit_mono_gap F x f k
  join x f k := digit_join_ext F x f k
  pay x f k h g i j := by
    change _ ≤ _ + cash (_ * gap g h)
    buy [digit_gap F x f k j i]
  add x f g k _ i := by
    obtain ⟨l,t⟩ := i.fits
    exact le_of_tendsto_of_tendsto' (t.lim_digit F x _ k i)
      ((t.lim_digit F x f k i).add (t.lim_digit F x g k i))
      (fun _ => simple_add ..)
  neg x f k _ i := by
    obtain ⟨l,t⟩ := i.fits
    exact tendsto_nhds_unique_of_eventuallyEq
      (t.lim_digit F x (-f) k i) (t.lim_digit F x f k i)
      (.of_forall fun _ => simple_neg ..)
  move x y f k := digit_move_ext F x y f k
  frob x f k _ i j := by
    obtain ⟨l,t⟩ := i.fits
    exact tendsto_nhds_unique_of_eventuallyEq
      ((t.dilate p j).lim_digit F x _ k (i.swing p j)) (t.lim_digit F x f k i)
      (.of_forall fun _ => simple_frob ..)
  congr x f g k _ i he := by
    obtain ⟨l,t⟩ := i.fits
    exact le_of_tendsto_of_tendsto' (t.lim_digit F x g k i)
      ((t.lim_digit F x f k i).add tendsto_const_nhds)
      (fun _ => simple_congr _ _ _ _ _ _ he)


theorem digit_api : DigitAPI where
  digitLaw F := by intros; exact digit_from_cell F
