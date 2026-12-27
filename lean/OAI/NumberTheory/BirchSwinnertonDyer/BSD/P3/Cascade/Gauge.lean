module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cascade.Wrap
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Amplitude
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTCard
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTEuler.Defect
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Lengths


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cascade

open _root_.CategoryTheory CategoryTheory Limits Opposite
open BSD.Common BSD.SharedCat _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex
open Replay

variable {K : Type} [Field K] [NumberField K] [Places K]
  {S : Finset Nat.Primes}
  {R : Type} [CommRing R]
  {p : Nat.Primes}

/-! ## Euler balance -/

section Balance
variable {a b : ℤ}

/-- Supported in [a,b], with alternating sum zero -- expressed
as a telescoping relation. -/
def Balanced (a b : ℤ) (v : ℤ → ℝ) : Prop :=
  ∃ w : ℤ → ℝ, (∀ i, v i = w i + w (i+1)) ∧ (∀ i, i ≤ a ∨ b < i → w i = 0)

/-- Log card. -/
def volume (M : Type) := Real.log (Nat.card M)

structure Consistent (a b : ℤ) (X : CochainComplex (Modules R) ℤ) : Prop where
  finite (i : ℤ) : Finite (X.homology i)
  sub (i : ℤ) (hi : i < a ∨ b < i) : Subsingleton (X.homology i)
  euler : Balanced a b (fun i ↦ volume (X.homology i))

namespace Consistent

open BSD.Common.PTEuler

variable {X Y Z : CochainComplex (Modules R) ℤ}

private lemma tiny (h : IsZero X) : Consistent a b X := by
  have sub (i : ℤ) : Subsingleton (X.homology i) :=
    ModuleCat.isZero_iff_subsingleton.mp ((homologyFunctor _ _ i).map_isZero h)
  refine ⟨fun _ ↦ inferInstance, fun i _ ↦ sub i, fun _ ↦ 0, fun i ↦ ?_, fun _ _ ↦ rfl⟩
  rw [add_zero]
  exact lc_zero _

private lemma vol_exact {A B C : Modules R} {f : A ⟶ B} {g : B ⟶ C}
    (s : ExactPair f g) (h : Finite B) :
    volume B = lr ((forgetAb R).map f) + lr ((forgetAb R).map g) :=
  lc_exact (f := (forgetAb R).map f) (g := (forgetAb R).map g) (s.map (forgetAb R)) h

private lemma step {f : X ⟶ Y} {g : Y ⟶ Z} (s : IsSES f g)
    (x : Consistent a b X) (z : Consistent a b Z) :
    Consistent a b Y := by
  let t := s.les
  have fin (i : ℤ) : Finite (Y.homology i) :=
    finite_of_exactPair (t.exact₂ i) (x.finite i) (z.finite i)
  refine ⟨fin, ?_, ?_⟩
  · intro i hi
    exact ModuleCat.isZero_iff_subsingleton.mp <| t.isZero₂ i
      (ModuleCat.isZero_iff_subsingleton.mpr (x.sub i hi))
      (ModuleCat.isZero_iff_subsingleton.mpr (z.sub i hi))
  · obtain ⟨u,ue,u0⟩ := x.euler
    obtain ⟨v,ve,v0⟩ := z.euler
    let d (i : ℤ) := lr ((forgetAb R).map (t.δ i))
    refine ⟨fun i ↦ u i + v i - d (i-1), ?_, ?_⟩
    · intro i
      obtain ⟨j,rfl⟩ : ∃ j, i = j + 1 := ⟨i-1,by omega⟩
      dsimp only
      rw [vol_exact (t.exact₂ _) (fin _), add_sub_cancel_right, add_sub_cancel_right]
      unfold d
      linear_combination ue (j+1) + ve (j+1) - vol_exact (t.exact₁ j) (x.finite _) -
        vol_exact (t.exact₃ (j+1)) (z.finite _)
    · intro i hi
      dsimp only
      rw [u0 i hi,v0 i hi]
      suffices d (i-1) = 0 by rw [this]; ring
      cases hi with
      | inl h => exact lr_left _ (z.sub _ (by omega))
      | inr h => exact lr_right _ (x.sub _ (by omega))

private lemma triple (v : ℤ → ℝ) (j : ℤ) (ha : a ≤ j) (hb : j ≤ b)
    (supp : ∀ i, i < j+1 ∨ j+3 < i → v i = 0)
    (mid : v (j+2) = v (j+1) + v (j+3)) :
    Balanced (a+1) (b+3) v := by
  refine ⟨(fun i ↦ if i = j+2 then v (j+1) else if i = j+3 then v (j+3) else 0), ?_, ?_⟩
  · intro i
    dsimp only
    have tri : i = j+1 ∨ i = j+2 ∨ i = j+3 ∨ i < j+1 ∨ j+3 < i := by omega
    rcases tri with rfl | rfl | rfl | h
    · rw [_root_.ite_eq_right (by omega), _root_.ite_eq_right (by omega), _root_.ite_eq_left (by omega), zero_add]
    · rw [_root_.ite_eq_left rfl, _root_.ite_eq_right (by omega), _root_.ite_eq_left (by omega), mid]
    · rw [_root_.ite_eq_right (by omega), _root_.ite_eq_left rfl, _root_.ite_eq_right (by omega), _root_.ite_eq_right (by omega), add_zero]
    · rw [_root_.ite_eq_right (by omega), _root_.ite_eq_right (by omega), _root_.ite_eq_right (by omega), _root_.ite_eq_right (by omega),
        supp _ h, zero_add]
  · intro i hi
    dsimp only
    split_ifs <;> first | omega | rfl

private lemma column (r : Ref K) (M : EFin K S R) (j : ℤ) (ha : a ≤ j) (hb : j ≤ b) :
    Consistent (a+1) (b+3) ((M.obj.compact r)⟦-j⟧) := by
  let X := (M.obj.compact r)⟦-j⟧
  let e (i) : X.homology i ≃ M.obj.Hc r (i-j) :=
    (columnH (M.obj.compact r) j i).toLinearEquiv.toEquiv
  have := M.obj.finite_Hc r (EFin.adm M)
  have sub (i : ℤ) (hi : i < j+1 ∨ j+3 < i) : Subsingleton (X.homology i) :=
    have := M.obj.subsingleton_Hc r (EFin.adm M) (i-j) (by rw [Set.mem_Icc]; omega)
    (e i).injective.subsingleton
  refine ⟨fun i ↦ Finite.of_equiv _ (e i).symm, fun i hi ↦ sub i (by omega),
    triple _ j ha hb (fun i hi ↦ ?_) ?_⟩
  · have := sub i hi
    exact lc_zero (X.homology i)
  · have c (k) : volume (X.homology (j+k)) = lc (M.obj.Hc r k) := by
      unfold volume
      rw [Nat.card_congr (e _), add_sub_cancel_left]
      rfl
    rw [c,c,c]
    exact lc_add (M.obj.euler_compact r (EFin.adm M)).symm

private lemma total (A : Engine (Domain K S R) (Modules R))
    {B : FiniteBd K S R} (h : Scope B a b)
    (col : ∀ (M : EFin K S R) (i : ℤ), a ≤ i → i ≤ b →
      Consistent (a+1) (b+3) ((A.F.obj M.obj)⟦-i⟧)) :
    Consistent (a+1) (b+3) ((runFin A).obj B) :=
  of_columns (fun {_} ↦ tiny) (fun {_ _ _ _ _} ↦ step)
    ((h.map (EFin.incl K S R)).hull A) (fun i ↦ col (B.obj.X i) i)

end Consistent

theorem balance (r : Ref K) {X : FiniteBd K S R} (h : Scope X a b) :
    Consistent (a+1) (b+3) ((runFin (compact S R r)).obj X) :=
  Consistent.total _ h (Consistent.column r)

section Integral

/-- Length normalized by log p is alog. -/
lemma normalized (M : Modules ℤ_[p]) (h : Finite M) :
    volume M / Real.log p.val = alog p M := by
  have pos : (1 : ℝ) < p.val := by exact_mod_cast p.prop.one_lt
  rw [volume, FGP.card_eq p M, Nat.cast_pow, Real.log_pow,
    mul_div_cancel_right₀ _ (Real.log_pos pos).ne']

abbrev rank (X : CochainComplex (Modules ℤ_[p]) ℤ) (i : ℤ) :=
  Module.finrank ℤ_[p] (X.homology i)

/-- Support in (a,b], with balanced ranks. -/
structure Profile (a b : ℤ) (X : CochainComplex (Modules ℤ_[p]) ℤ) : Prop where
  sub (i : ℤ) (hi : i ≤ a ∨ b < i) : Subsingleton (X.homology i)
  euler : Balanced a b (fun i ↦ rank X i)

lemma Stable.profile
    {A : CochainComplex (Modules ℤ_[p]) ℤ}
    {X : ℕᵒᵖ ⥤ CochainComplex (Modules ℤ_[p]) ℤ}
    {f : ∀ n, A ⟶ X.obj (op n)} (s : Stable A X f)
    (h : ∀ n, Consistent (a+1) b (X.obj (op n))) : Profile a b A := by
  have sub (i) (hi : i ≤ a ∨ b < i) : Subsingleton (A.homology i) :=
    s.sub _ (fun n ↦ (h n).sub _ (by omega))
  refine ⟨sub, ?_⟩
  obtain ⟨w,e,z⟩ := (h 1).euler
  have := s.fg
  refine ⟨fun i ↦ w i / Real.log p.val - alog p (FGP.tors p 1 (A.homology i)), ?_, ?_⟩
  · intro i
    have q := normalized _ (s.finite 1 i)
    dsimp only at e ⊢
    rw [e,(s.tower.reduction 1).alog i, one_mul, add_div] at q
    push_cast at q
    unfold rank
    linear_combination -q
  · intro i hi
    have := sub i hi
    dsimp only
    rw [z _ (by omega), alog_unique]
    simp

/-- Compact support and balanced ranks. -/
theorem compact_profile (hp : p ∈ S) (r : Ref K) {X : LatticeBd K S p} (h : Scope X a b) :
    Profile a (b+3) ((runLat (compact S ℤ_[p] r)).obj X) :=
  (compact_settled hp r X).profile fun n ↦ balance r (h.map (red K hp n))

end Integral
end Balance

/-! ## Lengths -/

open Filter

/-- Gauge: observed lengths in units log p (precision 0 intended
as zero). -/
abbrev Gauge := ℤ → ℕ → ℝ

namespace Gauge

/-- Alternating sum over [a,j), via recurrence. -/
def alternating (w : ℤ → ℝ) (a j : ℤ) : ℝ :=
  if a < j then w (j-1) - alternating w a (j-1) else 0
termination_by (j-a).toNat

lemma alternating_eq {w u : ℤ → ℝ} {a j : ℤ}
    (base : ∀ i, i ≤ a → u i = 0)
    (step : ∀ i, a ≤ i → i < j → w i = u i + u (i+1)) :
    alternating w a j = u j := by
  unfold alternating
  split
  · rw [step _ (by omega) (by omega), sub_add_cancel,
      alternating_eq base (fun i ha hi ↦ step i ha (by omega))]
    ring
  · rw [base _ (by omega)]
termination_by (j-a).toNat

variable (h : Gauge)

/-- Detected rank. -/
def slope (i : ℤ) : ℕ := by
  classical
  exact if H : ∃ s : ℕ, ∀ᶠ n in atTop, h i (n+1) = h i n + s then H.choose else 0

/-- Drop (negative second difference). -/
def drop (i : ℤ) : ℕ → ℝ
  | 0 => 0
  | t+1 => 2 * h i (t+1) - h i t - h i (t+2)

/-- Reconstruct multiplicity in degree j. -/
def multiplicity (a j : ℤ) (t : ℕ) : ℝ :=
  alternating (fun i ↦ drop h i t) a j

/-- Reconstruct rank via Euler balance in the top degree. -/
def topRank (a b : ℤ) : ℝ := alternating (fun i ↦ slope h i) a b

end Gauge

abbrev ComplexZ (p : Nat.Primes) := CochainComplex (Modules ℤ_[p]) ℤ

abbrev mult (A : ComplexZ p) (i : ℤ) :=
  FGP.mult p (A.homology i)

/-- Reading property in the seen degrees. -/
structure Reports (h : Gauge) (seen : ℤ → Prop) (A : ComplexZ p) : Prop where
  fg (i : ℤ) : Module.Finite ℤ_[p] (A.homology i)
  formula (i : ℤ) (hi : seen i) (n : ℕ) : ∀ᶠ N in atTop,
    h i n = (n * rank A i + ∑ t ∈ Finset.range N,
      min n t * (mult A i t + mult A (i+1) t) : ℕ)
  slope (i : ℤ) (hi : seen i) :
    ∀ᶠ n in atTop, h i (n+1) = h i n + rank A i
  drop (i : ℤ) (hi : seen i) (t : ℕ) :
    Gauge.drop h i t = mult A i t + (mult A (i+1) t : ℝ)

/-- Reconstruct from elementary divisors (all but finitely many
multiplicities zero in applications; exponent zero unused). -/
def Normal (M : Modules ℤ_[p]) (e : ℕ → ℕ) (r : ℕ) : Prop :=
  Nonempty (M ≃ₗ[ℤ_[p]] ((∀ t, Fin (e t) → FGP.cyc p t) × (Fin r → ℤ_[p])))

namespace Reports
open Gauge

variable {h : Gauge} {seen : ℤ → Prop} {A : ComplexZ p}
    (g : Reports h seen A) {a b : ℤ}

include g

lemma readRank (i : ℤ) (hi : seen i) : h.slope i = rank A i := by
  have H : ∃ s : ℕ, ∀ᶠ n in atTop, h i (n+1) = h i n + s := ⟨_, g.slope _ hi⟩
  rw [Gauge.slope, _root_.dite_eq_left H]
  obtain ⟨_,h₁,h₂⟩ := (H.choose_spec.and (g.slope _ hi)).exists
  exact_mod_cast add_left_cancel (h₁.symm.trans h₂)

lemma readMult (low : ∀ i, i ≤ a → Subsingleton (A.homology i))
    (j : ℤ) (hj : ∀ i, a ≤ i → i < j → seen i) (t : ℕ) :
    h.multiplicity a j t = mult A j t := by
  refine alternating_eq (u := fun i ↦ mult A i t) ?_
    (fun i hi hj' ↦ g.drop _ (hj i hi hj') t)
  intro i hi
  have := low i hi
  rw [mult, FGP.mult_of_tf, Nat.cast_zero]

lemma readTop (u : Profile a b A) (hb : ∀ i, a ≤ i → i < b → seen i) :
    h.topRank a b = rank A b := by
  obtain ⟨w,e,z⟩ := u.euler
  dsimp only at e
  rw [e, z (b+1) (.inr (by omega)), add_zero]
  refine alternating_eq (fun i hi ↦ z _ (.inl hi)) (fun i hi hi' ↦ ?_)
  rw [g.readRank _ (hb _ hi hi'), e]

lemma normal (low : ∀ i, i ≤ a → Subsingleton (A.homology i))
    (j : ℤ) (hj : ∀ i, a ≤ i → i < j → seen i)
    (r : ℕ) (hr : r = rank A j) :
    Normal (A.homology j) (fun t ↦ ⌊h.multiplicity a j t⌋₊) r := by
  have m (t) : ⌊h.multiplicity a j t⌋₊ = mult A j t := by
    rw [g.readMult low j hj, Nat.floor_natCast]
  rw [funext m, hr]
  have := g.fg j
  exact FGP.reconstruction p _

/-- Group reconstructed in each degree in the support. Need not
see the cohomology in the top degree. -/
lemma reconstruct (u : Profile a b A) (hb : ∀ i, a ≤ i → i < b → seen i)
    (j : ℤ) (ha : a < j) (hj : j ≤ b) :
    Normal (A.homology j) (fun t ↦ ⌊h.multiplicity a j t⌋₊)
      (if j=b then ⌊h.topRank a b⌋₊ else h.slope j) := by
  have rank_eq : (if j=b then ⌊h.topRank a b⌋₊ else h.slope j) = rank A j := by
    split
    · subst j
      rw [g.readTop u hb, Nat.floor_natCast]
    · exact g.readRank _ (hb _ ha.le (by omega))
  exact g.normal (fun i hi ↦ u.sub _ (.inl hi)) j
    (fun i hi hij ↦ hb _ hi (lt_of_lt_of_le hij hj)) _ rank_eq

end Reports

private lemma sum_tors (M : Modules ℤ_[p]) [Module.Finite ℤ_[p] M] (n : ℕ) :
    ∀ᶠ N in atTop, ∑ t ∈ Finset.range N, min n t * FGP.mult p M t =
      alog p (FGP.tors p n M) := by
  obtain ⟨ι,_,d,⟨e⟩⟩ := FGP.decomposition p (Submodule.torsion ℤ_[p] M) Submodule.torsion_isTorsion
  obtain ⟨B,hB⟩ := (Set.finite_range d).bddAbove
  have hi (t : ℕ) :
      min n t * FGP.mult p M t = ∑ i, if d i = t then min n t else 0 := by
    cases t with
    | zero => simp
    | succ t =>
      rw [FGP.mult_eq p _ d e, Fintype.card_subtype, Finset.card_filter, Finset.mul_sum]
      simp
  filter_upwards [eventually_gt_atTop B] with N hN
  simp_rw [hi]
  rw [Finset.sum_comm, FGP.alog_tors_formula p _ d e]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  have := Finset.mem_range.mpr ((hB (show d i ∈ Set.range d from ⟨i,rfl⟩)).trans_lt hN)
  simp [this]

variable {h : Gauge} {seen : ℤ → Prop}

/-- Reading theorem from the observed lengths. -/
theorem Stable.reports
    {A : ComplexZ p} {X : ℕᵒᵖ ⥤ ComplexZ p} {f : ∀ n, A ⟶ X.obj (op n)}
    (s : Stable A X f)
    (obs : ∀ i, seen i → ∀ n, h i n = volume ((X.obj (op n)).homology i) / Real.log p.val) :
    Reports h seen A := by
  have := s.fg
  have eq (i) (hi : seen i) (n) := (obs i hi n).trans (normalized _ (s.finite n i))
  refine ⟨s.fg, ?_, ?_, ?_⟩
  · intro i hi n
    filter_upwards [sum_tors (A.homology i) n, sum_tors (A.homology (i+1)) n] with N e e'
    simp only [eq i hi, mult, rank, mul_add, Finset.sum_add_distrib, e, e',
      (s.tower.reduction n).alog, add_assoc]
  · intro i hi
    filter_upwards [IsReduction.slope s.tower.reduction i] with n hn
    rw [eq i hi, eq i hi, hn, Nat.cast_add, rank]
  · intro i hi t
    cases t with
    | zero => simp [mult, FGP.mult, Gauge.drop]
    | succ t =>
      rw [Gauge.drop, eq i hi, eq i hi, eq i hi]
      have d := congrArg (Nat.cast : ℕ → ℝ) (IsReduction.second_difference s.tower.reduction i t)
      push_cast at d
      rw [d,mult,mult]
      ring



/-- Cohomology via stable reductions, vanishing below a. -/
structure Capsule (a : ℤ) (A : ComplexZ p) (X : ℕᵒᵖ ⥤ ComplexZ p)
    (f : ∀ n, A ⟶ X.obj (op n)) : Prop extends Stable A X f where
  low (i : ℤ) (hi : i < a) : Subsingleton (A.homology i)

variable {a b : ℤ}

/-- Reconstruct from lengths in all degrees. We use vanishing at a−1. -/
theorem Capsule.read
    {A : ComplexZ p} {X : ℕᵒᵖ ⥤ ComplexZ p} {f : ∀ n, A ⟶ X.obj (op n)}
    (s : Capsule a A X f)
    (obs : ∀ i n, h i n = volume ((X.obj (op n)).homology i) / Real.log p.val)
    (i : ℤ) :
    Normal (A.homology i) (fun t ↦ ⌊h.multiplicity (a-1) i t⌋₊) (h.slope i) :=
  have g : Reports h (fun _ ↦ True) A := s.reports (fun _ _ ↦ obs _)
  g.normal (fun _ _ ↦ s.low _ (by omega)) _ (fun _ _ _ ↦ trivial) _ (g.readRank i trivial)


def systemPi {I : Type} (X : I → (ℕᵒᵖ ⥤ ComplexZ p)) : ℕᵒᵖ ⥤ ComplexZ p where
  obj n := piComplex fun i ↦ (X i).obj n
  map k := piComplex.map fun i ↦ (X i).map k
  map_id n := (congrArg piComplex.map (funext fun i ↦ (X i).map_id n)).trans piComplex.map_id
  map_comp k l := (congrArg piComplex.map (funext fun i ↦ (X i).map_comp k l)).trans
    (piComplex.map_comp ..)

lemma Capsule.pi {I : Type} [Finite I] {A : I → ComplexZ p} {X : I → (ℕᵒᵖ ⥤ ComplexZ p)}
    {f : ∀ i n, A i ⟶ (X i).obj (op n)} (s : ∀ i, Capsule a _ _ (f i)) :
    Capsule a (piComplex A) (systemPi X) (fun n ↦ piComplex.map (fun i ↦ f i n)) where
  tower := IsReductionTower.pi (W := fun i n ↦ (X i).obj (op n))
    (t := fun i n ↦ (X i).map (lower n)) (fun i ↦ (s i).tower)
  finite n j :=
    have (i : I) := (s i).finite n j
    piComplex.finite_homology _ j
  low j hj :=
    have (i : I) := (s i).low _ hj
    (piComplex.homologyEquiv A j).injective.subsingleton

lemma Settled.capsule
    {hp : p ∈ S} {A : Engine (Domain K S ℤ_[p]) (Modules ℤ_[p])}
    (s : Settled hp A)
    {X : LatticeBd K S p} (u : Scope X a b) :
    Capsule a _ _ (runQ hp A X) where
  toStable := s X
  low i hi :=
    have : ((runLat A).obj X).IsStrictlyGE a :=
      A.ge_play _ _ (u.map (LRep.forget p (GalS K S))).ge
    ModuleCat.isZero_iff_subsingleton.mp
      (((runLat A).obj X).exactAt_of_isGE a i hi).isZero_homology

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cascade
