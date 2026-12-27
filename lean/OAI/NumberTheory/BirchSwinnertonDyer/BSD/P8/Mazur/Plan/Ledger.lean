module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Plan.Wave

/-!
# Sprung coordinates over the full Iwasawa algebra

The integral values satisfying the trace relations determine a unique pair of Iwasawa coordinates.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Plan

open BSDSpec.Mazur BSDSpec.Kato
open Nat (Primes)
open Common P6
open scoped PowerSeries.WithPiTopology

variable {p : Primes}
variable (s : Plan p)

/-- A would-be set of values on all conjugates of the generators. -/
abbrev Ledger (p : Primes) := ∀ n, Deck p n → Z p

structure Coheres (f : Ledger p) : Prop where
  first : ∑ c, f 1 c = (s.a - 2) * f 0 1
  next (n : ℕ) (b : Deck p (n+1)) :
    ∑ c with drop (n+1) c = b, f (n+1+1) c = s.a * f (n+1) b - f n (drop n b)

def Good (f : Ledger p) (n : ℕ) (u : Lines p) : Prop :=
  (∀ b, mass (n+1) b (s.v (lab s.g) n u) = f (n+1) b) ∧
  (∀ b, mass (n+1) b (s.w (lab s.g) n u) = f n (drop n b))

def Prints (f : Ledger p) (u : Lines p) : Prop :=
  ∀ n, s.Good f n u

lemma unique {f : Ledger p} {u y : Lines p} (hu : s.Prints f u) (hy : s.Prints f y) :
    u = y := by
  exact s.lines_ext fun n b => by rw [(hu n).1, (hy n).1]

lemma deck_zero (b : Deck p 0) : b = 1 := by
  have : Subsingleton (Deck p 0) := by
    unfold Deck; rw [pow_zero]; infer_instance
  exact Subsingleton.elim ..

lemma closed_good (f : Ledger p) (n : ℕ) : IsClosed {u | s.Good f n u} := by
  simp only [Good, _root_.Set.ofPred_and, _root_.Set.ofPred_forall]
  exact (isClosed_iInter fun b =>
    isClosed_eq ((continuous_mass _ b).comp (s.vw_cont _ n).1) continuous_const).inter
    (isClosed_iInter fun b =>
      isClosed_eq ((continuous_mass _ b).comp (s.vw_cont _ n).2) continuous_const)

lemma mass_v_next (n : ℕ) (u : Lines p) (b : Deck p (n+1)) :
    mass _ b (s.v (lab s.g) (n+1) u) =
      s.a * mass _ b (s.v (lab s.g) n u) - mass _ b (s.w (lab s.g) n u) := by
  rw [v_step, map_sub, ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]

lemma mass_w_next (n : ℕ) (u : Lines p) (c : Deck p (n+1+1)) :
    mass _ c (s.w (lab s.g) (n+1) u) =
      mass _ (drop (n+1) c) (s.v (lab s.g) n u) := by
  rw [w_step, mass_phi]

variable {f : Ledger p}

lemma good_zero : ∃ u, s.Good f 0 u := by
  obtain ⟨x, hx⟩ := mass_onto 1 (f 1)
  obtain ⟨y, hy⟩ := mass_onto 1 (fun b => f 0 (drop 0 b))
  obtain ⟨u, vu, wu⟩ := s.begin_pair (lab s.g) x y
  refine ⟨u, ?_⟩
  rw [Good, vu, wu]
  exact ⟨hx, hy⟩

lemma good_down (hf : s.Coheres f) (n : ℕ) (u : Lines p)
    (hu : s.Good f (n+1) u) : s.Good f n u := by
  have hh (b) : mass (n+1) b (s.v (lab s.g) n u) = f (n+1) b := by
    let c := reduce p (n+1+1) (up _ b)
    have eq : drop (n+1) c = b := by rw [drop, down_reduce, reduce_up]
    rw [← eq, ← mass_w_next, hu.2]
  refine ⟨hh, fun b => ?_⟩
  have eq := mass_drop (n+1) b (s.v (lab s.g) (n+1) u)
  simp only [hu.1] at eq
  rwa [hf.next, mass_v_next, hh, sub_right_inj, eq_comm] at eq

/-- To lift the precision n→n+1, second column (w) is already
correct and first column has discrepancy dying under reduction
to the lower conductor; use divisibility and the lifting property
of the logarithm matrix. -/
lemma good_up (hf : s.Coheres f) (n : ℕ) (u : Lines p)
    (hu : s.Good f n u) : ∃ y, s.Good f (n+1) y := by
  obtain ⟨x, hx⟩ := mass_onto (n+1+1) (f (n+1+1))
  have d : idealPoly p (lab s.g) n ∣ s.v (lab s.g) (n+1) u - x := by
    rw [mass_ker]
    intro b
    rw [map_sub, mass_v_next, hu.1, hu.2, ← hf.next, ← mass_drop (n+1) b x]
    simp only [hx, sub_self]
  obtain ⟨r, hr⟩ := d
  obtain ⟨z, zv, zw⟩ := s.place (lab s.g) n 0 r
  rw [mul_zero] at zv
  refine ⟨u+z, ?_, ?_⟩
  · have e : s.v (lab s.g) (n+1) (u+z) = x := by
      rw [map_add, s.v_step _ _ z, zv, zw, mul_zero, ← hr]
      abel
    exact fun b => by rw [e, hx]
  · exact fun b => by rw [mass_w_next, map_add, zv, add_zero, hu.1]

lemma exists_prints (hf : s.Coheres f) : ∃ u, s.Prints f u := by
  let C (n) := {u | s.Good f n u}
  have cl (n) : IsClosed (C n) := s.closed_good ..
  have succ (n) : C (n+1) ⊆ C n := fun _ => s.good_down hf n _
  have ne (n) : (C n).Nonempty := by
    induction n with
    | zero => exact s.good_zero
    | succ n ih => exact ih.elim (s.good_up hf n)
  obtain ⟨u, hu⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    C succ ne (cl 0).isCompact cl
  exact ⟨u, Set.mem_iInter.mp hu⟩

lemma prints_links (hf : s.Coheres f) (u : Lines p) (hu : s.Prints f u) : s.Links u := by
  rw [links_iff]
  intro b
  simp only [(hu 0).1, (hu 0).2]
  rw [hf.first, deck_zero (drop 0 b)]

/-- Read off all values from the waves. -/
lemma from_links (u : Lines p) (hu : s.Links u) :
    ∃ f, s.Coheres f ∧ s.Prints f u := by
  rw [links_iff] at hu
  let f : Ledger p
    | 0, _ => mass 1 1 (s.w (lab s.g) 0 u)
    | n+1, b => mass (n+1) b (s.v (lab s.g) n u)
  have h : s.Prints f u := by
    intro n
    refine ⟨fun _ => rfl, ?_⟩
    cases n with
    | zero =>
      intro b
      apply mul_left_cancel₀ s.unit_sub.ne_zero
      rw [hu b]
      exact (hu 1).symm
    | succ n => exact s.mass_w_next n u
  refine ⟨f, ⟨(hu 1).symm, ?_⟩, h⟩
  intro n b
  change ∑ c with drop (n+1) c = b, mass _ c (s.v (lab s.g) (n+1) u) = _
  rw [mass_drop, mass_v_next, (h n).1, (h n).2]

/-- When a=0 the sign kernel is exactly vanishing on parity. -/
lemma line_zero (hf : s.Coheres f) (u : Lines p) (hu : s.Prints f u)
    (ha : s.a = 0) (i : Fin 2) :
    u i = 0 ↔ ∀ n, n = 0 ∨ n%2 = i.val → ∀ b, f n b = 0 := by
  constructor
  · intro h
    have pos (n) (hn : (n+1)%2 = i.val) (b) : f (n+1) b = 0 := by
      rw [← (hu n).1, (s.parity _ n u ha i h).1 hn, map_zero]
    intro n
    cases n with
    | succ n => exact fun h => pos n (by omega)
    | zero =>
      intro _ b
      by_cases hi : i.val = 0
      · have : drop 0 1 = b := (deck_zero _).trans (deck_zero _).symm
        rw [← this, ← (hu 0).2, (s.parity _ _ u ha i h).2 hi.symm, map_zero]
      · rw [deck_zero b]
        apply mul_left_cancel₀ s.unit_sub.ne_zero
        rw [← hf.first, mul_zero]
        exact Finset.sum_eq_zero fun _ _ => pos 0 (by omega) _
  · intro h
    let y : Lines p := fun j => if j = i then 0 else u j
    have hi : y i = 0 := _root_.ite_eq_left rfl
    suffices e : u = y by rw [e, hi]
    refine s.lines_ext fun n b => ?_
    by_cases hn : (n+1)%2 = i.val
    · rw [(hu n).1, h _ (.inr hn), (s.parity _ _ y ha i hi).1 hn, map_zero]
    · let j : Fin 2 := ⟨(n+1)%2, by omega⟩
      have hj : (u-y) j = 0 := sub_eq_zero.mpr (_root_.ite_eq_right (show j ≠ i from
        fun h => hn (congrArg Fin.val h))).symm
      rw [← sub_eq_zero, ← map_sub, ← map_sub, (s.parity _ _ _ ha j hj).1 rfl, map_zero]

/-! A closed-kernel argument by finite double annihilation. -/

private lemma approximate {X : Type} [AddCommGroup X] (tor : ∀ x : X, IsOfFinAddOrder x)
    (H : AddSubgroup (QModZ.Dual X)) (ℓ : QModZ.Dual X)
    (kill : ∀ x, (∀ e ∈ H, (e : QModZ.Dual X) x = 0) → ℓ x = 0)
    {I : Type} [Fintype I] (x : I → X) :
    ∃ e ∈ H, ∀ i, (e : QModZ.Dual X) (x i) = ℓ (x i) := by
  classical
  let G i := AddSubgroup.zmultiples (x i)
  have fin (i) : Finite (G i) := (tor (x i)).finite_zmultiples
  let f : (∀ i, G i) →+ X :=
    { toFun := fun y => ∑ i, (y i : X)
      map_zero' := by simp
      map_add' := by simp [Finset.sum_add_distrib] }
  let r := (QModZ.dual f).comp H.subtype
  have : QModZ.dual f ℓ ∈ r.range := by
    rw [QModZ.mem_range_iff]
    intro χ hc
    obtain ⟨y, rfl⟩ := (QModZ.eval_bijective _).2 χ
    change ℓ (f y) = 0
    exact kill _ fun e he => DFunLike.congr_fun hc ⟨e, he⟩
  obtain ⟨e, he⟩ := this
  refine ⟨e, e.property, fun i => ?_⟩
  let y : ∀ i, G i := Pi.single i ⟨x i, AddSubgroup.mem_zmultiples _⟩
  have eq : f y = x i := by
    change ∑ j, (y j : X) = _
    rw [Fintype.sum_eq_single i]
    · simp [y]
    · exact fun j h => by simp [y, h]
  rw [← eq]
  exact DFunLike.congr_fun he y

lemma seen_kernel {X : Type} [AddCommGroup X] (tor : ∀ x : X, IsOfFinAddOrder x)
    (col : CharacterModule X →+ Lines p)
    (x : (n : ℕ) → Deck p (n+1) → ℕ → X)
    (val : ∀ ℓ n b r, QModZ.padicStep r (mass (n+1) b (s.v (lab s.g) n (col ℓ))) =
      ℓ (x n b r))
    (i : Fin 2) (ℓ : CharacterModule X)
    (kill : ∀ z, (∀ e, col e i = 0 → e z = 0) → ℓ z = 0) :
    col ℓ i = 0 := by
  let H := ((Pi.evalAddMonoidHom (fun _ : Fin 2 => Ω p) i).comp col).ker
  let T : Set (Lines p) := {u | u i = 0}
  have comp : IsCompact T := (isClosed_eq (continuous_apply i) continuous_const).isCompact
  let V (a : (n : ℕ) × Deck p (n+1) × ℕ) : Set (Lines p) :=
    {u | QModZ.padicStep a.2.2 (mass (a.1+1) a.2.1 (s.v (lab s.g) a.1 u)) =
      ℓ (x a.1 a.2.1 a.2.2)}
  have cl (a) : IsClosed (V a) :=
    ((QModZ.padicStep_lc _).comp_continuous
      ((continuous_mass _ _).comp (s.vw_cont _ _).1)).isClosed_fiber _
  have ne : (T ∩ ⋂ a, V a).Nonempty := by
    refine comp.inter_iInter_nonempty _ cl fun U => ?_
    obtain ⟨e, he, eq⟩ := approximate tor H ℓ kill
      (fun a : U => x a.val.1 a.val.2.1 a.val.2.2)
    exact ⟨col e, he, Set.mem_iInter₂.mpr fun a ha =>
      (val e _ _ _).trans (eq ⟨a, ha⟩)⟩
  obtain ⟨u, hu, eu⟩ := ne
  have : u = col ℓ := by
    refine s.lines_ext fun n b => QModZ.padicStep_ext _ _ (fun r => ?_)
    rw [val]
    exact Set.mem_iInter.mp eu ⟨n, b, r⟩
  exact this ▸ hu

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Plan
