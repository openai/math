module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Samples.Comparison
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Machine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Pantry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Compass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Service
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Anchors
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Lie
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage.Regula
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.High
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.HighOn.Activation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSpec.Core
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Missing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.RealizesAll
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.Westerly
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.Dictionary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Thaw
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Symbol.WholeLoop
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Symbol.Backed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split.Arithmetic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Vane
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.Gross
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RegImage.Span.Span
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.Upper
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.Entry
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.Dirichlet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.Gaussian
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.Raw
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SectionFormula
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Translate.Potential
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Entire

/-!
# The volume formula at positive samples

We use one argument for all three seeds (two tori and elliptic).
Pass from the positive-sample theorem and interpolation results
to the explicit arithmetic volume statement. The chosen Basin
drives both arithmetic and comparison.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSpec

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
section

set_option autoImplicit false

open Common P4 _root_.CategoryTheory CategoryTheory BSDSpec Abelian Ports Samples SampleSeed Interpolation _root_.Matrix Matrix

/-! ## Seed profiles and Euler data -/

/-- Twists are recognized by profile matrices. -/
lemma shift_iff (V W : Coeff) (n : ℕ) :
    (profile V).Shift (profile W) n ↔ Nonempty (W ≅ V.shift n) := by
  simp only [Ports.Profile.Shift, cyclo_eq, ← V.shift_act]
  constructor
  · rintro ⟨f,r,h₁,h₂,h⟩
    let g : V.shift n ⟶ W := ⟨f,h⟩
    exact ⟨(g.iso r h₁ h₂).symm⟩
  · rintro ⟨e⟩
    exact ⟨_,_, congrArg Coeff.Hom.matrix e.inv_hom_id,
      congrArg Coeff.Hom.matrix e.hom_inv_id, e.inv.isEquivariant⟩

variable (Y : SampleSeed)

abbrev Dbase : EulerProduct ℚ := ofCovariant Y.euler

def size : SampleSeed → ℕ
  | .tate => 1
  | .ell _ => 2
  | .rose => 1

def parity : SampleSeed → ℕ → Prop
  | .tate => Even
  | .ell _ => fun _ => True
  | .rose => Odd

lemma card : Fintype.card Y.coeff.ι = size Y := by
  cases Y with
  | tate => exact Fintype.card_unit
  | ell E => exact E.card_cof
  | rose => exact Fintype.card_unit

open Polynomial in
lemma degree (p : Nat.Primes) :
    (Dbase Y (FPlace.toPrime p)).natDegree = (Y.euler p).natDegree := by
  rw [Dbase, ofCovariant_apply, natDegree_comp, natDegree_C_mul_X, mul_one]
  · exact (reverse_natDegree_le _).antisymm (le_natDegree_of_ne_zero (by
      rw [coeff_reverse, revAt_le le_rfl, Nat.sub_self]
      exact Y.euler_coeff_zero p))
  · exact Nat.cast_ne_zero.mpr p.prop.ne_zero

lemma supports (S : Finset Nat.Primes) :
    Samples.Supports (size Y) (Dbase Y) S ↔ Y.Supports S := by
  rw [Y.supports_iff, card]
  simp only [Samples.Supports, Spec.prime_unique, forall_eq, degree]

variable (n : ℕ)

lemma wt : Samples.weight (size Y) n = Y.w n := by
  cases Y <;> simp [weight, size, w]

lemma period_eq (ms : Y.coeff.ι → Symbol (Y.obj n)) :
    Samples.period (weight (size Y) n) (markEquiv (Y.obj n) ∘ ms) = Y.period n ms := by
  rw [wt, SampleSeed.period, Samples.period, norm_mul, norm_pow,
    norm_mul, Complex.norm_I, mul_one, norm_mul, Complex.norm_ofNat,
    Complex.norm_of_nonneg Real.pi_pos.le, mul_comm]
  rfl

/-! ## The desired range and global inputs -/

structure Pos : Prop where
  gt : 0 < n
  par : parity Y (n+1)

variable {Y n}

lemma Pos.major (h : Pos Y n) (hc : size Y = 1 ∨ 2 ≤ n) : Y.major n := by
  cases Y with
  | ell => exact hc.resolve_left (by simp [size])
  | _ => exact h.gt

lemma Pos.tested (d) (h : Pos (Split.Y d) n) : Split.tested d n := by
  cases d
  · exact (Split.tested_false n).mpr h.par
  · exact ⟨h.gt, h.par⟩

lemma Pos.ready_split (d) (h : Pos (Split.Y d) n) : ∃ p, (Split.Y d).ready n p :=
  ⟨⟨2,Nat.prime_two⟩,((Split.Y d).ready_iff_full n (h.tested d).major _).mpr
    (Split.full d n (h.tested d) _)⟩

lemma Pos.ready_small (h : Pos Y n) (hc : size Y = 1) : ∃ p, Y.ready n p := by
  cases Y with
  | tate => exact Pos.ready_split false h
  | rose => exact Pos.ready_split true h
  | ell => cases hc

lemma Pos.ready (h : Pos Y n) {S : Finset Nat.Primes} {B : Basin}
    (r : Y.Recovers B S) : ∃ p, Y.ready n p := by
  cases Y with
  | tate => exact Pos.ready_split false h
  | rose => exact Pos.ready_split true h
  | ell E =>
    by_cases hn : 2 ≤ n
    · exact r.expected E rfl _ hn
    -- n = 1
    exact ⟨⟨2,Nat.prime_two⟩,ell_frost E n h.gt _⟩

lemma Pos.seed (h : Pos Y n) :
    ∃ ms : Y.coeff.ι → Symbol (Y.obj n),
      (∀ i, (ms i).Backed) ∧ (∀ i, (ms i).BK) ∧ Y.period n ms ≠ 0 := by
  have aux (d) (h' : Pos (Split.Y d) n) :
      ∃ ms : (Split.Y d).coeff.ι → Symbol ((Split.Y d).obj n),
        (∀ i, (ms i).Backed) ∧ (∀ i, (ms i).BK) ∧ (Split.Y d).period n ms ≠ 0 := by
    obtain ⟨ms,hb,hd⟩ := Split.exists_frame d n (h'.tested d)
    exact ⟨ms,hb,fun i => (Split.Y d).bk n (h'.tested d).major (hb i),hd⟩
  cases Y with
  | tate => exact aux false h
  | rose => exact aux true h
  | ell E => exact ell_exists_bk E n h.gt

/-! ## Integral frame containing a plus loop -/

def Tight {V : Coeff} (s : Symbol V) : Prop :=
  Nonempty s.Whole ∧ s.BK

lemma Pos.cleared (h : Pos Y n) :
    ∃ ms : Y.coeff.ι → Symbol (Y.obj n),
      (∀ i, Tight (ms i)) ∧ Y.period n ms ≠ 0 := by
  obtain ⟨ms,hb,hk0,hd⟩ := h.seed
  choose k hk h using fun i => (hb i).clear
  refine ⟨fun i => (k i : ℚ) • ms i, fun i => ⟨h i, (hk0 i).smul _⟩, ?_⟩
  rw [period_smul]
  exact mul_ne_zero hd (abs_ne_zero.mpr (Rat.cast_ne_zero.mpr
    (Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (hk i).ne')))

lemma Pos.one (h : Pos Y n) (hc : size Y = 1) : (Y.obj n).conj = 1 := by
  rw [obj, Coeff.shift_conj]
  cases Y with
  | ell => cases hc
  | tate =>
    rw [show SampleSeed.tate.coeff.conj = -1 from rfl,
      smul_neg, ← neg_smul, ← neg_one_mul, ← pow_succ',
      Even.neg_one_pow h.par, one_smul]
  | rose =>
    have he : Even n := Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp h.par)
    rw [he.neg_one_pow, one_smul]
    change - -1 = _
    rw [neg_neg]

lemma Pos.plus (hp : Pos Y n) :
    ∃ y : Y.coeff.ι → ℤ, y ≠ 0 ∧
      ∀ x : Y.coeff.ι → ℤ, (Y.obj n).conj *ᵥ x = x ↔ ∃ k : ℤ, x = k • y := by
  by_cases hc : size Y = 1
  · have := Classical.choice (Fintype.card_eq_one_iff_nonempty_unique.mp ((card Y).trans hc))
    refine ⟨fun _ => 1, fun h => one_ne_zero (congrFun h default), fun x => ?_⟩
    rw [hp.one hc, one_mulVec]
    refine iff_of_true rfl ⟨x default, funext fun i => by simp [Unique.eq_default i]⟩
  cases Y with
  | tate => exact (hc rfl).elim
  | rose => exact (hc rfl).elim
  | ell E =>
    have he : (-1 : ℤ)^n = 1 ∨ (-1 : ℤ)^n = -1 := neg_one_pow_eq_or _ _
    obtain ⟨y,h⟩ := E.exists_vane he
    refine ⟨y,h.ne_zero,fun x => ?_⟩
    change ((E.cof.shift n).conj *ᵥ x = x) ↔ _
    rw [Coeff.shift_conj, smul_mulVec]
    trans E.cof.conj *ᵥ x = (-1 : ℤ)^n • x
    · rcases he with k|k <;> simp [k, neg_eq_iff_eq_neg]
    constructor
    · intro hx
      have he' := show E.cof.conj.castInt ℤ = E.cof.conj by ext; simp
      have hh := h.spans (R := ℤ) (IsRegular.of_ne_zero (by decide)) (x := x)
      rw [he', Int.cast_id] at hh
      simpa using hh hx
    · rintro ⟨k,rfl⟩
      rw [mulVec_smul, h.conj, smul_comm]

lemma tightLoop {V : Coeff} (y : V.ι → ℤ) (hne : y ≠ 0) (hy : V.conj *ᵥ y = y) :
    let s := Symbol.loop V (fun i => y i)
    s.arch ≠ 0 ∧ Tight s := by
  have hb : (Symbol.loop V (fun i => y i)).Backed := by
    apply Symbol.backed_loop
    funext i
    simpa only [hy] using! ((Int.castRingHom ℚ).map_mulVec V.conj y i).symm
  have hw : Nonempty (Symbol.loop V (fun i => y i)).Whole := by
    exact hb.whole_loop ⟨y,rfl⟩
  clear hb
  refine ⟨fun h => hne (funext fun i => ?_), hw, Symbol.BK.loop _ _⟩
  simpa [Symbol.arch_loop] using congrFun h i

lemma Pos.frame (hp : Pos Y n) :
    ∃ (y : Y.coeff.ι → ℤ) (ms : Y.coeff.ι → Symbol (Y.obj n)),
      (∀ x : Y.coeff.ι → ℤ, (Y.obj n).conj *ᵥ x = x ↔ ∃ k : ℤ, x = k • y) ∧
      (∃ i, ms i = Symbol.loop (Y.obj n) (fun j => y j)) ∧
      (∀ i, Tight (ms i)) ∧
      Y.period n ms ≠ 0 := by
  obtain ⟨y,hy,hplus⟩ := hp.plus
  let s := Symbol.loop (Y.obj n) (fun j => y j)
  obtain ⟨hs,h⟩ := tightLoop (V := Y.obj n) y hy ((hplus _).mpr ⟨1,(one_smul ..).symm⟩)
  obtain ⟨ms,hb,hd⟩ := hp.cleared
  rw [period_ne_zero_iff] at hd
  let A := Y.archMatrix n ms
  obtain ⟨i,hi⟩ : ∃ i, A.cramer s.arch i ≠ 0 := by
    by_contra! hc
    have ha := A.mulVec_cramer s.arch
    rw [show A.cramer s.arch = 0 from funext hc, mulVec_zero] at ha
    exact smul_ne_zero hd hs ha.symm
  refine ⟨y, Function.update ms i s, hplus, ⟨i, Function.update_self ..⟩, ?_, ?_⟩
  · intro j; by_cases e : j = i
    · rw [e, Function.update_self]; exact h
    rw [Function.update_of_ne e]; exact hb j
  · rw [period_ne_zero_iff]
    rw [cramer_apply] at hi
    convert hi using 2
    ext j k
    by_cases e : k = i <;> simp [archMatrix, e, A]

/-! ## Classifying admitted marks -/

lemma Pos.only (hp : Pos Y n) (hc : size Y = 1)
    (x : Symbol (Y.obj n)) (hb : x.Backed) (hk : x.BK) :
    ∃ w, (profile (Y.obj n)).Plus w ∧ x = Symbol.loop (Y.obj n) w := by
  obtain ⟨_,ms,_,⟨i,hi⟩,h,hd⟩ := hp.frame
  obtain ⟨t,rfl⟩ := Y.generate n ms hp.gt (fun j => (h j).1.some.backed) (fun j => (h j).2)
    hd (hp.ready_small hc) hb hk
  have := Classical.choice (Fintype.card_eq_one_iff_nonempty_unique.mp ((card Y).trans hc))
  rw [Fintype.sum_eq_single i (fun j hj => (hj (Subsingleton.elim ..)).elim),
    hi, ← Symbol.loop_smul]
  refine ⟨_, ?_, rfl⟩
  change (Y.obj n).conj.castInt ℚ *ᵥ _ = _
  rw [hp.one hc, castInt_one, one_mulVec]

open BSD.P6.RegImage.Span in
lemma line (E : EC ℚ) (hn : 0 < n) (R : Mark (profile ((ell E).obj n)))
    (ha : Admitted atlas R) (hne : star R.arch ≠ R.arch) :
    CommonLine atlas R := by
  obtain ⟨R,rfl⟩ := (markEquiv _).surjective R
  obtain ⟨hb,hk⟩ := (admitted_iff R).mp ha
  constructor
  · intro s
    constructor
    · obtain ⟨s,rfl⟩ := (markEquiv _).surjective s
      rw [admitted_iff]
      rintro ⟨hs,hs'⟩
      obtain ⟨c,w,h,rfl⟩ := proportional hn hb hk hne hs hs'
      exact ⟨c,w,h,rfl⟩
    · rintro ⟨c,w,h,rfl⟩
      exact (admitted_iff _).mpr
        ⟨(hb.smul c).add_loop w h, (hk.smul c).add (Symbol.BK.loop _ _)⟩
  · exact arch hb hne
  · intro p x hx hl
    simpa only [funext_iff] using!
      finite hn hb hk hne p x hx.1 hx.2 ((locally_iff ..).mp hl)

/-! ## Conclusion -/
open scoped ComplexOrder

lemma Pos.value (h : Pos Y n) {B : Basin} (r : Y.Recovery B) (ms : Y.coeff.ι → Symbol (Y.obj n))
    (hb : ∀ i, (ms i).Backed) (hk : ∀ i, (ms i).BK) (hd : Y.period n ms ≠ 0)
    (S : Finset Nat.Primes) (hS : Y.Supports S) :
    (∀ p, Y.ready n p ∧ LinearIndependent ℚ_[p] (fun i => (ms i).z p)) ∧
    (Function.support (Y.bill n ms S)).Finite ∧
    Y.euler.L n * Y.euler.DS S n =
      Y.period n ms * ∏ᶠ p, (p.val : ℂ) ^ Y.bill n ms S p := by
  apply Y.fallback hS
  intro T ht
  specialize r _ ht
  obtain ⟨all,pay⟩ := Y.computes_bk_given n ms h.gt hb hk hd (h.ready r) ht B r.peer
  refine ⟨all,?_⟩
  have hc := pay S hS
  rw [Y.q_of_realizes B ht r.degree r.realizes h.gt] at hc
  have hf := hc.hasFiniteSupport
  refine ⟨hf, ?_⟩
  have hn' : Y.exponent + 1 < n := by
    have hn'' : (1 : ℝ) ≤ n := by exact_mod_cast h.gt
    cases Y <;> unfold exponent <;> linarith only [hn'']
  have hp := (Y.good.without S).L_pos (Y.real.without S) hn'
  rw [Complex.ofReal_natCast] at hp
  rw [mul_comm, ← Y.good.L_without (by simpa), ← Complex.norm_of_nonneg' hp.le,
    ← hc.eq, one_mul, factor_eq hf, finprod_eq_prod_of_mulSupport_subset _ (s := hf.toFinset)]
  · push_cast; rfl
  · intro p hp
    exact (Set.Finite.mem_toFinset hf).mpr (fun h => hp (by dsimp; rw [h, zpow_zero]))

lemma Pos.volume (hp : Pos Y n) {B : Basin} (r : Y.Recovery B) :
    Volume atlas (profile (Y.obj n)) (size Y) n (Dbase Y) where
  cocycles s := by
    obtain ⟨s,rfl⟩ := (markEquiv _).surjective s
    rw [backed_iff]
    exact fun hs p => (hs.strict p).1
  clear s := by
    obtain ⟨s,rfl⟩ := (markEquiv _).surjective s
    rw [backed_iff]
    intro hs
    obtain ⟨k, hk, ⟨W⟩⟩ := hs.clear
    exact ⟨k, hk, W.integral.norm_le⟩
  smul s := by
    obtain ⟨s,rfl⟩ := (markEquiv _).surjective s
    intro h c
    rw [← mark_smul, backed_iff]
    exact ((backed_iff s).mp h).smul c
  automatic hc p q x hx := by
    rw [local_iff]
    let z : ((Y.obj n).atPrime q p).V.Z1 :=
      .mk x hx.1 hx.2
    refine ((Y.obj n).mem_sponge p q z).mpr ?_
    rw [(Y.clean n (hp.major hc)).sheet_eq]
    trivial
  split w h := (admitted_iff _).mpr ⟨Symbol.backed_loop _ w h, Symbol.BK.loop _ _⟩
  frame := by
    obtain ⟨y,ms,hy,⟨i,hi⟩,h,hd⟩ := hp.frame
    refine ⟨y, markEquiv _ ∘ ms, hy, ⟨i,congrArg _ hi⟩, fun j => (h j).1.some.integral.norm_le,
      fun j => (admitted_iff _).mpr ⟨(h j).1.some.backed,(h j).2⟩, ?_⟩
    rwa [period_eq]
  only hc x := by
    obtain ⟨x,rfl⟩ := (markEquiv _).surjective x
    rw [admitted_iff]
    rintro ⟨hb,hk⟩
    obtain ⟨w,h,rfl⟩ := hp.only hc x hb hk
    exact ⟨w,h,rfl⟩
  nonsplit h := by
    cases Y with
    | tate => cases h
    | rose => cases h
    | ell E =>
      obtain ⟨s,hb,hk,hne⟩ := ell_mark E n hp.gt
      exact ⟨markEquiv _ s, (admitted_iff _).mpr ⟨hb,hk⟩, hne⟩
  line h := by cases Y with
    | tate => cases h
    | rose => cases h
    | ell E => exact line E hp.gt
  exponentials p := by rw [wt]; exact Y.exponentials n p
  computes ms ha hd S hS := by
    obtain ⟨ms,rfl⟩ := (markEquiv _).surjective.comp_left (β := _) ms
    have hb := fun i => (admitted_iff (ms i)).mp (ha i) |>.1
    have hk := fun i => (admitted_iff (ms i)).mp (ha i) |>.2
    rw [supports] at hS
    rw [period_eq] at hd ⊢
    obtain ⟨full,v⟩ := hp.value r ms hb hk hd S hS
    refine ⟨Y.bill n ms S, fun p => ⟨Y.δ n p, Y.δ_pos n p, ?_, ?_, ?_⟩, ?_⟩
    · rw [cast_δ, Dbase, Spec.drop_ofCovariant]
    · exact fun hp => Y.crisDet_of_good n p ((Y.supports_iff S).mp hS p hp)
    · rw [wt]
      exact Y.tally hp.gt p (full p).1 ms hb hk (full p).2 S hS
    · rw [Dbase, L_ofCovariant, add_sub_cancel_right, Spec.gap_ofCovariant]
      exact v

lemma formula {B : Basin} (Y : SampleSeed) (r : Y.Recovery B) (V : Coeff) (e : V ≅ Y.coeff) :
    Formula atlas (size Y) (parity Y) (Dbase Y)
      (profile V) (fun n => profile (Y.obj n)) where
  converges :=
    converges_ofCovariant _ (Y.good.mono (by cases Y <;> norm_num [exponent]))
  supports := by simp only [supports]; exact Y.exists_supports
  aligned := aligned _
  shifted n := ⟨aligned _, (shift_iff ..).mpr ⟨(Coeff.shiftFunctor n).mapIso e.symm⟩⟩
  card _ := card Y
  volume _ h h' := Pos.volume ⟨h,h'⟩ r

end

/-! ## The comparison -/

open Common P4 Spec BSDSpec Abelian Ports Samples _root_.CategoryTheory CategoryTheory SampleSeed
open Interpolation Filter

set_option autoImplicit false
open MeasureTheory

private lemma continuation (Y : SampleSeed) {B : Basin} (r : Y.Recovery B) :
    ∃ f : ℂ → ℂ, Meromorphic f ∧
      (∀ s : ℂ, 3/2 < s.re → AnalyticAt ℂ f s ∧ f s ≠ 0 ∧ f s = Y.euler.L (s - 1)) ∧
      ∀ S, Y.Here S → Y.pot B S =ᵐ[volume] fun z => Real.log ‖f (z+1)‖ := by
  have ex : ∃ f : ℂ → ℂ, Meromorphic f ∧
      ∀ s : ℂ, Y.exponent + 1 < (s - 1).re →
        AnalyticAt ℂ f s ∧ f s = Y.euler.L (s - 1) := by
    cases Y with
    | tate =>
      refine ⟨riemannZeta, riemann_meromorphic, fun s hs => ?_⟩
      norm_num [exponent] at hs
      refine ⟨analyticOn_riemannZeta _ (fun e => by subst s; simp at hs), ?_⟩
      rw [tate_L (by simpa), add_sub_cancel]
    | ell E =>
      refine ⟨E.entireL, fun s => (E.entireL_differentiable.analyticAt s).meromorphicAt,
        fun s hs => ⟨E.entireL_differentiable.analyticAt s,
          E.entireL_eq_L (by simp [exponent] at hs; linarith)⟩⟩
    | rose =>
      have hd := DirichletCharacter.differentiable_LFunction chi_nontrivial
      refine ⟨_, fun s => (hd.analyticAt s).meromorphicAt, fun s hs => ⟨hd.analyticAt s, ?_⟩⟩
      have h : 0 < (s-1).re := by simpa [exponent] using hs
      simpa only [add_sub_cancel] using! (gaussian_L gaussian_reverse h).symm
  obtain ⟨f,hm,h⟩ := ex
  refine ⟨f,hm, fun s hs => ?_, ?_⟩
  · have t : Y.exponent + 1 < (s - 1).re := by
      cases Y <;> simp [exponent] <;> linarith
    exact ⟨(h s t).1, by rw [(h s t).2]; exact Y.good.L_ne_zero t, (h s t).2⟩
  · intro S hs
    apply realizes_meromorphic (r S hs).realizes
      (fun _ _ => (hm _).comp_analyticAt (analyticAt_id.fun_add analyticAt_const))
    intro z hz
    change _ = f (z+1)
    rw [(h (z+1) (by rwa [add_sub_cancel_right])).2, add_sub_cancel_right]

variable (B : Basin)

private lemma phi_eval (H : Primary) (S : Finset Nat.Primes) (hs : Guard S) (he : Entry S H) :
    phi (machine B) H S =
      Relative.potential ((OpenPort.analytic B S hs).obj ⟨H,he⟩) :=
  machine_potential_eye B H S hs he

private lemma step : Step (machine B) := by
  intro S hs H J h
  obtain ⟨e⟩ := (shift_iff H.obj.obj J.obj.obj 1).mp h
  rw [phi_eval _ _ _ hs H.property, phi_eval _ _ _ hs J.property]
  exact Translate.step_all B S hs H J (e ≪≫ (Coeff.tensorTateIso _).symm)

private lemma suite (Y : SampleSeed) (H : Primary) (e : H.obj ≅ Y.coeff)
    (Extra) (bonus : Extra (profile H.obj) (fun n => profile (Y.obj n))) :
    Suite (machine B) atlas (size Y) (parity Y) (Dbase Y) H Extra := by
  have r := Y.recovers_all B
  have on := HighOn.enabled
  have entry (S : Finset Nat.Primes) :
      Entry S H ↔ Samples.Supports (size Y) (Dbase Y) S :=
    (Y.entry_shift_iff 0 S H e).trans (supports Y S).symm
  refine ⟨⟨Y.primary, formula Y r _ e, bonus⟩, entry, ?_, ?_⟩
  · intro n J h S
    obtain ⟨f⟩ := (shift_iff H.obj J.obj n).mp h
    have hj := (Y.entry_shift_iff n S J (f ≪≫ (Coeff.shiftFunctor n).mapIso e)).trans
      (supports Y S).symm
    refine ⟨hj, fun hs hS => ?_⟩
    have h₁ := (entry S).mpr hS
    have h₂ := hj.mpr hS
    rw [phi_eval _ _ _ hs h₂, phi_eval _ _ _ hs h₁]
    exact Translate.shift_all on B S hs ⟨H,h₁⟩ ⟨J,h₂⟩ (Y.low.of_iso e.symm) n f
  · obtain ⟨f,hm,hf,h⟩ := continuation Y r
    refine ⟨f,hm,fun s hs => ?_, fun S hs hS => ?_⟩
    · rw [Dbase, L_ofCovariant]; exact hf s hs
    · have he := (entry S).mpr hS
      rw [phi_eval _ _ _ hs he, Dbase, restore_ofCovariant,
        ← sectionPotential_eq_def]
      constructor
      · rw [← raw_eq]
        exact (raw_plots B hs he).normalized.locallyIntegrable
      · have here : Y.Here S := ⟨hs, (supports Y S).mp hS⟩
        exact (Y.restore_coeff B here H e he).trans (h S here)

public theorem comparison_impl : Samples.Comparison (machine B) pantry compass := by
  refine ⟨step B, atlas, rfl, rfl, fun A h => ⟨h.1.eulerOk, fun D hD => ?_⟩, ?_, ?_⟩
  · let E : EC ℚ := ⟨h.1.av, (lieBasis_iff h.1.av 1).mp h.2⟩
    rw [(isEuler_iff E.toAV D).mp hD]
    exact suite B (ell E) E.toGS.primary (Iso.refl _) (EllipticData atlas A)
      ⟨pins_betti E.toGS, Comparator.RegImage.regula E⟩
  · rw [tateEuler_eq]
    exact suite B .tate (GS.Gm ℚ).primary SampleSeed.tate.cofIso.symm
      (fun V _ => PinsBetti V atlas.j gm) (pins_betti _)
  · have hc : circleEuler = Dbase .rose := circleEuler_eq gaussian_reverse
    rw [hc]
    refine suite B .rose compass.circle (Iso.refl _) (fun V _ => PinsCircle atlas V) ?_
    exact ⟨_, compass.point, _, compass.unique, compass.act⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSpec
