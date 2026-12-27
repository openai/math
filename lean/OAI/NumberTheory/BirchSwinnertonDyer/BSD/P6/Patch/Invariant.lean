module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Plucker
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-! Fitting ideal invariance of accepted problems, and block operations. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.Patch
open Matrix
open scoped Classical

variable {R : Type} [CommRing R] {I J K U V : Type} [Fintype I] [Fintype J]
  {M : Type} [AddCommGroup M] [Module R M]

theorem issue_ext (D : Matrix I J R) (x : J → M) (hx : act D x = 0)
    (F G : Matrix U J R)
    (h : act F (issue D) = act G (issue D)) :
    act F x = act G x := by
  obtain ⟨A,h⟩ := issue_factor D (F-G) (by rw [sub_act,h,sub_self])
  rw [← sub_eq_zero, ← sub_act, h, mul_act, hx, act_zero]

section Detect
variable [Fintype K] {D : Matrix I J R} {F : Matrix K J R}

theorem Detects.factor [DecidableEq J] (p : Detects D F) :
    ∃ (Y : Matrix J K R) (A : Matrix J I R), 1 - Y * F = A * D := by
  obtain ⟨B,h⟩ := issue_factor (fromRows F D) (1 : Matrix J J R)
    (funext fun _ => (issue_zero _ _).mpr (p.span _))
  rw [← B.fromCols_toCols, fromCols_mul_fromRows] at h
  exact ⟨_, _, sub_eq_iff_eq_add'.mpr h⟩

theorem minorIdeal_of_detect (p : Detects D F) (E : Matrix U K R)
    (h : act E (act F (issue D)) = 0) :
    minorIdeal E ≤ minorIdeal D := by
  obtain ⟨Y,k⟩ := p.factor
  exact minorIdeal_of_factor D E F Y (issue_factor _ _ (by rwa [mul_act])) k

end Detect

namespace Screen

variable (S : Screen R U)

/-- A screen solution may be lifted (not necessarily uniquely) to an E-solution
through the sightings G. Then Fitting divisibility follows. -/
theorem minorIdeal_le_fitt (E : Matrix K J R) (G : Matrix U J R)
    (lift : ∀ {M : Type} [AddCommGroup M] [Module R M] (z : U → M), S.Accepts z →
      ∃ y, act E y = 0 ∧ act G y = z) :
    minorIdeal E ≤ S.fitt := by
  obtain ⟨y,k,e⟩ := lift _ (S.accepts_read (issue_law S.D))
  obtain ⟨F,rfl⟩ := issue_surjective _ y
  refine minorIdeal_of_detect ?_ E k
  intro _ _ _ x hx g
  rw [← mul_act] at e
  apply S.detect _ hx
  rw [← issue_ext S.D x hx _ _ e, mul_act, g, act_zero]

theorem fitt_le_of_project (T : Screen R V) (f : U → V)
    (lift : ∀ {M : Type} [AddCommGroup M] [Module R M] (z : U → M), S.Accepts z →
      ∃ y, T.Accepts y ∧ y ∘ f = z) :
    T.fitt ≤ S.fitt := by
  apply S.minorIdeal_le_fitt T.D (T.read.submatrix f id)
  intro _ _ _ z h
  obtain ⟨_,⟨x,k,rfl⟩,rfl⟩ := lift z h
  exact ⟨x,k,rfl⟩

theorem fitt_le (T : Screen R U)
    (h : ∀ {M : Type} [AddCommGroup M] [Module R M] (z : U → M), S.Accepts z → T.Accepts z) :
    T.fitt ≤ S.fitt :=
  S.fitt_le_of_project T id fun z hz => ⟨_,h z hz,rfl⟩

theorem fitt_eq (T : Screen R U)
    (h : ∀ {M : Type} [AddCommGroup M] [Module R M] (z : U → M), S.Accepts z ↔ T.Accepts z) :
    S.fitt = T.fitt :=
  le_antisymm (T.fitt_le S fun z => (h z).mpr) (S.fitt_le T fun z => (h z).mp)

theorem fitt_eq_of_project (T : Screen R V) (f : U → V) (sharp : T.Sharp f)
    (h : ∀ {M : Type} [AddCommGroup M] [Module R M] (z : U → M),
      S.Accepts z ↔ ∃ y, T.Accepts y ∧ y ∘ f = z) :
    S.fitt = T.fitt :=
  S.fitt_eq (T.restrict f sharp) fun z => by rw [h, accepts_restrict]

theorem det_mem_fitt [DecidableEq J] (E : Matrix J J R) (w : J → U)
    (h : ∀ {M : Type} [AddCommGroup M] [Module R M] (z : U → M), S.Accepts z →
      act E (z ∘ w) = 0 ∧ (z ∘ w = 0 → z = 0)) :
    E.det ∈ S.fitt := by
  have p : S.Sharp w := by intro _ _ _ z hz; exact (h z hz).2
  exact minorIdeal_of_detect ((S.sharp_iff w).mp p) E (h _ (S.accepts_read (issue_law _))).1
    (det_mem_minor E)

end Screen

/-! ## Imposing equations -/

theorem minorIdeal_one [DecidableEq J] :
    minorIdeal (1 : Matrix J J R) = ⊤ := by
  apply (Ideal.eq_top_iff_one _).mpr
  simpa using det_mem_minor (1 : Matrix J J R)

theorem minorIdeal_square [DecidableEq J] (T : Matrix J J R) :
    minorIdeal T = Ideal.span {T.det} := by
  have h := minorIdeal_right_mul (1 : Matrix J J R) T
  rwa [Matrix.one_mul, minorIdeal_one, Ideal.top_mul] at h

theorem minorIdeal_turn (D : Matrix I J R) (e : Fintype.card I = Fintype.card J) :
    minorIdeal D = Ideal.span {turn D} := by
  rw [← minorIdeal_submatrix D (turnEquiv e).symm (.refl J), turn_def _ e]
  exact minorIdeal_square _

namespace Screen
variable (S : Screen R U)

/-- Impose arbitrary extra equations. -/
@[instance_reducible]
def impose (F : Matrix I S.Col R) : Screen R U where
  Row := I ⊕ S.Row
  Col := S.Col
  D := fromRows F S.D
  read := S.read
  detect := by
    intro _ _ _ x hx
    exact S.detect _ (funext fun a => congrFun hx (.inr a))

theorem fitt_impose (s : S.Size (Fintype.card I)) (F : Matrix I S.Col R) :
    (S.impose F).fitt = Ideal.span {S.mark F} :=
  minorIdeal_turn _ s.square

/-- Constrain some reads to zero. -/
@[instance_reducible]
def mute (u : I → U) : Screen R U :=
  S.impose (S.read.submatrix u id)

theorem fitt_mute (s : S.Size (Fintype.card I)) (u : I → U) :
    (S.mute u).fitt = Ideal.span {S.psi u} :=
  S.fitt_impose s _

theorem accepts_mute (u : I → U) (z : U → M) :
    (S.mute u).Accepts z ↔ S.Accepts z ∧ z ∘ u = 0 := by
  constructor
  · rintro ⟨x,h,rfl⟩
    exact ⟨⟨x,funext (fun a => congrFun h (.inr a)), rfl⟩,
      funext fun i => congrFun h (.inl i)⟩
  · rintro ⟨⟨x,h,rfl⟩,k⟩
    refine ⟨x, funext ?_, rfl⟩
    exact Sum.rec (congrFun k) (congrFun h)

variable (T : Screen R U) {d : ℕ}

theorem psi_dvd (s : S.Size (Fintype.card I)) (t : T.Size (Fintype.card I))
    (h : ∀ {M : Type} [AddCommGroup M] [Module R M] (z : U → M), S.Accepts z → T.Accepts z)
    (u : I → U) :
    S.psi u ∣ T.psi u := by
  rw [← Ideal.span_singleton_le_span_singleton, ← S.fitt_mute s, ← T.fitt_mute t]
  exact fitt_le _ _ fun z => by
    rw [accepts_mute, accepts_mute]
    exact And.imp_left (h z)

theorem volume_le_of_accepts (s : S.Size d) (t : T.Size d)
    (h : ∀ {M : Type} [AddCommGroup M] [Module R M] (z : U → M), S.Accepts z → T.Accepts z) :
    T.volume ≤ S.volume := by
  rw [← Fintype.card_fin d] at s t
  exact (T.volume_le t _).mpr fun u =>
    Ideal.mem_of_dvd _ (S.psi_dvd T s t (fun z => h z) u) (S.psi_mem u)

theorem volume_eq_of_accepts (s : S.Size d) (t : T.Size d)
    (h : ∀ {M : Type} [AddCommGroup M] [Module R M] (z : U → M), S.Accepts z ↔ T.Accepts z) :
    S.volume = T.volume :=
  le_antisymm (T.volume_le_of_accepts S t s fun z => (h z).mpr)
    (S.volume_le_of_accepts T s t fun z => (h z).mp)

end Screen

/-! ## Adjoining equations and variables -/

section Blocks

theorem fromRows_act (A : Matrix U J R) (B : Matrix V J R) (x : J → M) :
    act (fromRows A B) x = Sum.elim (act A x) (act B x) :=
  funext (Sum.rec (fun _ => rfl) (fun _ => rfl))

theorem fromCols_act (A : Matrix U I R) (B : Matrix U J R) (x : I ⊕ J → M) :
    act (fromCols A B) x = act A (x ∘ Sum.inl) + act B (x ∘ Sum.inr) := by
  ext; simp [act, bill, Fintype.sum_sum_type]

theorem fromBlocks_act (A : Matrix U I R) (B : Matrix U J R)
    (C : Matrix V I R) (D : Matrix V J R) (x : I ⊕ J → M) :
    act (fromBlocks A B C D) x =
      Sum.elim (act A (x ∘ Sum.inl) + act B (x ∘ Sum.inr))
        (act C (x ∘ Sum.inl) + act D (x ∘ Sum.inr)) := by
  rw [← fromRows_fromCols_eq_fromBlocks, fromRows_act, fromCols_act, fromCols_act]

theorem fromBlocks_act_iff (A : Matrix U I R) (B : Matrix U J R)
    (C : Matrix V I R) (D : Matrix V J R) (x : I ⊕ J → M) (y : U ⊕ V → M) :
    act (fromBlocks A B C D) x = y ↔
      act A (x ∘ Sum.inl) + act B (x ∘ Sum.inr) = y ∘ Sum.inl ∧
      act C (x ∘ Sum.inl) + act D (x ∘ Sum.inr) = y ∘ Sum.inr := by
  rw [fromBlocks_act]
  constructor
  · rintro rfl; exact ⟨rfl,rfl⟩
  · rintro ⟨h,k⟩
    rw [h,k]
    funext a; cases a <;> rfl

variable [DecidableEq J]

theorem Detects.blocks {A : Matrix U I R} {F : Matrix V I R} (h : Detects A F)
    (C : Matrix K I R) (D : Matrix K J R) :
    Detects (fromBlocks A 0 C D) (fromBlocks F 0 0 (1 : Matrix J J R)) := by
  intro M _ _ x a b
  rw [fromBlocks_act_iff, zero_act, add_zero] at a b
  rw [zero_act, zero_add, one_act] at b
  exact funext (Sum.rec (congrFun (h _ a.1 b.1)) (congrFun b.2))

end Blocks

namespace Screen
variable (S : Screen R U)

/-- Adjoin witness variables y with equations F x + B y = 0. -/
@[instance_reducible]
def extend (F : Matrix I S.Col R) (B : Matrix I J R) : Screen R (U ⊕ J) where
  Row := S.Row ⊕ I
  Col := S.Col ⊕ J
  D := fromBlocks S.D 0 F B
  read := fromBlocks S.read 0 0 1
  detect := S.detect.blocks F B

theorem accepts_extend (F : Matrix I S.Col R) (B : Matrix I J R) (z : U ⊕ J → M) :
    (S.extend F B).Accepts z ↔ ∃ x : S.Col → M, act S.D x = 0 ∧
      act S.read x = z ∘ Sum.inl ∧ act F x + act B (z ∘ Sum.inr) = 0 := by
  change (∃ x, act (fromBlocks S.D 0 F B) x = 0 ∧
    act (fromBlocks S.read 0 0 (1 : Matrix J J R)) x = z) ↔ _
  simp only [fromBlocks_act_iff, zero_act, add_zero, zero_add, one_act]
  constructor
  · rintro ⟨x,⟨a,b⟩,c,d⟩
    exact ⟨_, a,c,by rw [← d]; exact b⟩
  · rintro ⟨x,a,c,b⟩
    exact ⟨Sum.elim x (z ∘ Sum.inr), ⟨a,b⟩, c,rfl⟩

theorem fitt_extend [DecidableEq I] (F : Matrix I S.Col R) (B : Matrix I I R) :
    (S.extend F B).fitt = S.fitt * Ideal.span {B.det} :=
  minorIdeal_blocks S.D F B

/-- Adjoin witnesses solving B y = sightings. -/
@[instance_reducible]
def addendum (w : I → U) (B : Matrix I J R) : Screen R (U ⊕ J) :=
  S.extend (-(S.read.submatrix w id)) B

theorem accepts_addendum (w : I → U) (B : Matrix I J R) (z : U ⊕ J → M) :
    (S.addendum w B).Accepts z ↔
      S.Accepts (z ∘ Sum.inl) ∧ act B (z ∘ Sum.inr) = z ∘ Sum.inl ∘ w := by
  rw [addendum, accepts_extend]
  simp only [neg_act, neg_add_eq_zero]
  change (∃ x, _ ∧ act S.read x = z ∘ Sum.inl ∧ act S.read x ∘ w = act B (z ∘ Sum.inr)) ↔ _
  constructor
  · rintro ⟨x,a,b,c⟩
    rw [b] at c
    exact ⟨⟨x,a,b⟩, c.symm⟩
  · rintro ⟨⟨x,a,b⟩,c⟩
    exact ⟨x,a,b,by rw [b,c]; rfl⟩

theorem fitt_addendum [DecidableEq I] (w : I → U) (B : Matrix I I R) :
    (S.addendum w B).fitt = S.fitt * Ideal.span {B.det} :=
  S.fitt_extend _ B

end Screen
end BSD.P6.Patch

/-! ## Comparing Plücker tuples -/

namespace BSD.P6.Patch
variable {R : Type} [CommRing R] [IsDomain R] {L U : Type}

private theorem tuple_dvd [UniqueFactorizationMonoid R] (f g : U → R)
    (cross : ∀ i j, f i * g j = g i * f j)
    (le : Ideal.span (Set.range g) ≤ Ideal.span (Set.range f))
    (i : U) (hi : f i ≠ 0) :
    f i ∣ g i := by
  obtain ⟨a,b,c,coprime,ha,hb⟩ := UniqueFactorizationMonoid.exists_reduced_factors _ hi (g i)
  rw [← ha] at hi
  have step (n : ℕ) : ∀ j, a^n ∣ f j := by
    induction n with
    | zero => simp
    | succ n ih =>
      have next : Ideal.span (Set.range g) ≤ Ideal.span {a^n} := by
        refine le.trans ?_
        rw [Ideal.span_le, Set.range_subset_iff]
        exact fun j => Ideal.mem_span_singleton.mpr (ih j)
      intro j
      have h := cross i j
      rw [← ha, ← hb, mul_assoc, mul_assoc] at h
      apply coprime.pow_left.dvd_of_dvd_mul_left
      rw [← mul_left_cancel₀ (left_ne_zero_of_mul hi) h, pow_succ']
      exact mul_dvd_mul_left _ (Ideal.mem_span_singleton.mp (next (Ideal.subset_span ⟨_,rfl⟩)))
  rw [ha] at hi
  have : IsUnit a := by
    by_contra hn
    obtain ⟨n,h⟩ := FiniteMultiplicity.of_not_isUnit hn hi
    exact h (step _ i)
  rw [← ha, ← hb]
  exact mul_dvd_mul_left _ (this.dvd)

/-- In a UFD, tuple ideal containment plus rank-one condition implies
scalar divisibility of the entire tuple. -/
theorem tuple_ratio [UniqueFactorizationMonoid R] (f g : U → R)
    (cross : ∀ i j, f i * g j = g i * f j)
    (le : Ideal.span (Set.range g) ≤ Ideal.span (Set.range f)) :
    ∃ r, ∀ j, g j = r * f j := by
  by_cases h : ∃ i, f i ≠ 0
  · obtain ⟨i,h⟩ := h
    obtain ⟨r,hr⟩ := tuple_dvd f g cross le i h
    exact ⟨r, fun j => mul_left_cancel₀ h (by rw [cross, hr, mul_assoc])⟩
  push Not at h
  have b : Ideal.span (Set.range f) ≤ ⊥ := by
    rw [Ideal.span_le, Set.range_subset_iff]; exact h
  exact ⟨0, fun j => by rw [zero_mul]; exact b (le (Ideal.subset_span ⟨j,rfl⟩))⟩

theorem tuple_unit [UniqueFactorizationMonoid R] (f g : U → R)
    (cross : ∀ i j, f i * g j = g i * f j)
    (eq : Ideal.span (Set.range g) = Ideal.span (Set.range f)) :
    ∃ r : Rˣ, ∀ j, g j = r * f j := by
  obtain ⟨r,hr⟩ := tuple_ratio f g cross eq.le
  obtain ⟨s,hs⟩ := tuple_ratio g f (fun i j => (cross i j).symm) eq.ge
  by_cases h : ∃ i, g i ≠ 0
  · obtain ⟨i,h⟩ := h
    have : r*s = 1 := mul_right_cancel₀ h (by rw [mul_assoc, ← hs, ← hr, one_mul])
    exact ⟨Units.mkOfMulEqOne r s this, hr⟩
  push Not at h
  exact ⟨1, fun j => by rw [hs, h, mul_zero, mul_zero]⟩

namespace Screen

variable [Fintype L] (S T : Screen R U)

/-- Inclusion of solutions over a domain implies generic cross identities. -/
theorem psi_cross (h : ∀ z : U → R, T.Accepts z → S.Accepts z) (u v : L → U) :
    T.psi u * S.psi v = S.psi u * T.psi v := by
  suffices g : ∀ (a b : L → U), T.psi a ≠ 0 →
      T.psi a * S.psi b = S.psi a * T.psi b by
    by_cases hu : T.psi u ≠ 0
    · exact g _ _ hu
    by_cases hv : T.psi v ≠ 0
    · rw [mul_comm, ← g _ _ hv, mul_comm]
    simp [not_ne_iff.mp hu, not_ne_iff.mp hv]
  intro a b ha
  obtain ⟨z,k,e⟩ := T.exists_test a
  apply mul_right_cancel₀ (show wedge z a ≠ 0 by rw [e]; exact pow_ne_zero _ ha)
  rw [mul_assoc, S.exchange (fun i => h _ (k i)), mul_left_comm, T.exchange k, ← mul_assoc]

omit [IsDomain R] in
theorem volume_scale (s : S.Size (Fintype.card L)) (x : R) :
    Ideal.span (Set.range fun u : L → U => x * S.psi u) = Ideal.span {x} * S.volume := by
  rw [S.volume_eq s, Ideal.span_mul_span]
  congr 1
  ext a
  constructor
  · rintro ⟨u,rfl⟩; exact ⟨_,rfl,_,⟨u,rfl⟩,rfl⟩
  · rintro ⟨_,rfl,_,⟨u,rfl⟩,rfl⟩; exact ⟨u,rfl⟩

variable [UniqueFactorizationMonoid R]

theorem compare_le (s : S.Size (Fintype.card L)) (t : T.Size (Fintype.card L))
    (h : ∀ z : U → R, T.Accepts z → S.Accepts z) {x : R}
    (le : S.volume ≤ Ideal.span {x} * T.volume) :
    ∃ r, ∀ u : L → U, S.psi u = r * (x * T.psi u) := by
  refine tuple_ratio _ _ ?_ ?_
  · intro i j; rw [mul_assoc, S.psi_cross T h, mul_left_comm]
  · rwa [← S.volume_eq s, T.volume_scale t]

/-- If volumes match up to a factor, so do Plücker coordinates. -/
theorem compare (s : S.Size (Fintype.card L)) (t : T.Size (Fintype.card L))
    (h : ∀ z : U → R, T.Accepts z → S.Accepts z) {x : R}
    (eq : S.volume = Ideal.span {x} * T.volume) :
    ∃ r : Rˣ, ∀ u : L → U, S.psi u = r * (x * T.psi u) := by
  refine tuple_unit _ _ ?_ ?_
  · intro i j; rw [mul_assoc, S.psi_cross T h, mul_left_comm]
  · rwa [← S.volume_eq s, T.volume_scale t]

omit [UniqueFactorizationMonoid R] in
/-- Inclusion of problems already implies tuple divisibility, without UFD. -/
theorem compare_accepts (s : S.Size (Fintype.card L)) (t : T.Size (Fintype.card L))
    (h : ∀ {M : Type} [AddCommGroup M] [Module R M] (z : U → M), T.Accepts z → S.Accepts z) :
    ∃ r, ∀ u : L → U, S.psi u = r * T.psi u := by
  have d (u : L → U) := T.psi_dvd S t s (fun z => h z) u
  by_cases p : ∃ u : L → U, T.psi u ≠ 0
  · obtain ⟨u,p⟩ := p
    obtain ⟨r,g⟩ := d u
    exact ⟨r, fun v => mul_left_cancel₀ p (by rw [S.psi_cross T (fun z => h z), g, mul_assoc])⟩
  push Not at p
  exact ⟨0, fun u => by rw [zero_mul]; simpa [p] using d u⟩

omit [UniqueFactorizationMonoid R] in
theorem credit_accepts (s : S.Size (Fintype.card L)) (t : T.Size (Fintype.card L))
    (h : ∀ {M : Type} [AddCommGroup M] [Module R M] (z : U → M), T.Accepts z → S.Accepts z)
    {z : L → U → R} {a : R} (c : S.Credit z a) :
    ∃ b, T.Credit z b := by
  obtain ⟨r,g⟩ := S.compare_accepts T s t (fun z => h z)
  exact ⟨a*r, fun u => by rw [c,g,mul_assoc]⟩

end Screen
end BSD.P6.Patch

end OAI.NumberTheory.BirchSwinnertonDyer
