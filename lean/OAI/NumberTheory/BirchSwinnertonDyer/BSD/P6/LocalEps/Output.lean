module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Euler
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlopeJoin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BKTwist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Tau
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Defs

/-!
# Slope interface for Local Epsilon gluing argument
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open _root_.CategoryTheory CategoryTheory Module Common Common.Hodge
open scoped BSD.ModuleTop


variable (p : Nat.Primes)

/-- Valuation of the factorial term in Tate-shifting.
With customary convention of omitting a zero factor (`valuation 0 = 0`). -/
def toll (n : ℕ) {ι : Type*} [Fintype ι] (w : ι → ℤ) : ℤ :=
  ∑ i, ∑ k ∈ Finset.range n, Padic.valuation (w i + k : ℚ_[p])

/-- A slope function for de Rham representations of strictly positive pole weights,
with three laws. `join` reduces sums of slopes to the case of pole weight one
given a crystalline comparison. `seq` measures the slope defect in an exact
sequence, and `tone` calibrates the slope by a Tate shift. The value on a
representation not positive or without module topology is a dummy value. -/
structure Slope where
  s (V : CRep ℚ_[p] (Gp p)) : ℝ
  /-- Rational dévissage after inverting `t` and freely unramified twisting,
  reducing to pure pole weight one. -/
  join {K : Base p} (X Y : Word K) (m : JoinMat X Y)
    (hx : ∀ i, Positive (X.V i)) (hy : ∀ i, Positive (Y.V i))
    (hyw : ∀ i, Weights (base p) (Y.V i) 1 1) :
      ∑ i, s (X.V i) = ∑ i, s (Y.V i)
  /-- Extension dévissage; slope defect from the Euler factors obstructing
  additivity across nontrivial monodromy. -/
  seq {A B C : CRep ℚ_[p] (Gp p)} [Module.Finite ℚ_[p] A] [Module.Finite ℚ_[p] B]
    [Module.Finite ℚ_[p] C] [IsModuleTopology ℚ_[p] A] [IsModuleTopology ℚ_[p] B]
    [IsModuleTopology ℚ_[p] C] (f : A ⟶ B) (g : B ⟶ C)
    (hi : Function.Injective f) (he : Function.Exact f g) (hs : Function.Surjective g)
    (hA : Positive A) (hB : Positive B) (hC : Positive C)
    (k c : ℤ)
    (h : ∀ a : ℚ_[p], a ≠ 0 → Regular A a → Regular B a → Regular C a →
      delta B a - delta A a - delta C a = k * Padic.valuation a + c) :
      s B - s A - s C = -(k : ℝ)
  /-- Calibration. Change of the Euler-corrected BK covolume upon
  Tate shift is controlled by slope apart from the standard factorial correction.
  Uses regularity at the two ends of the shift but not in between. -/
  tone (V : CRep ℚ_[p] (Gp p)) [Module.Finite ℚ_[p] V]
    [IsModuleTopology ℚ_[p] V]
    (n : ℕ) (T : V.ZLattice p) {ι : Type} [Fintype ι]
    (d : Basis ι ℚ_[p] (DR (base p) V)) (w : ι → ℤ)
    (u : Basis ι ℚ_[p] V.H1)
    (v : Basis ι ℚ_[p] (V.tateTwist p n).H1)
    (hV : IsDR (base p) V) (hu : IsBK d w u)
    (hv : IsBK (V := V.tateTwist p n) (d.map (DR.twist (base p) V n))
      (fun i => w i + n) v)
    (hw : ∀ i, 0 ≤ w i) (hn : 1 ≤ n)
    (hr : Regular V 1) (hrn : Regular (V.tateTwist p n) 1) :
      ((T.tateTwist n).tau v : ℝ) - delta (V.tateTwist p n) 1 =
        T.tau u - (delta V 1 : ℝ) - n * s (V.tateTwist p n) - toll p n w

/-- Zero representation, for sequence considerations. -/
abbrev hush : CRep ℚ_[p] (Gp p) :=
  CRep.of (Representation.trivial _ _ Unit) continuous_snd

variable {p}

lemma Slope.of_subsingleton (S : Slope p) (A : CRep ℚ_[p] (Gp p))
    [Subsingleton A] : S.s A = 0 := by
  have h := S.seq (0 : A ⟶ A) (0 : A ⟶ A) (Function.injective_of_subsingleton _)
    (fun _ => iff_of_true (Subsingleton.elim ..) ⟨0, Subsingleton.elim ..⟩)
    (fun _ => ⟨0, Subsingleton.elim ..⟩) (positive_subsingleton _)
    (positive_subsingleton _) (positive_subsingleton _) 0 0
    (fun a _ _ _ _ => by rw [delta_subsingleton]; ring)
  simpa using h

lemma Slope.iso (S : Slope p) {A B : CRep ℚ_[p] (Gp p)}
    [IsModuleTopology ℚ_[p] A] [IsModuleTopology ℚ_[p] B]
    (e : A ≅ B) (hA : Positive A) : S.s A = S.s B := by
  have := hA.finite
  have := (hA.iso e).finite
  let i := (CRep.forgetModule.mapIso e).toLinearEquiv
  have h := S.seq e.hom (0 : B ⟶ hush p) i.injective
    (fun x => iff_of_true (Subsingleton.elim ..) (i.surjective x))
    (fun _ => ⟨0, Subsingleton.elim ..⟩) hA (hA.iso e) (positive_subsingleton _) 0 0
    (fun a _ _ _ _ => by rw [delta_iso e, delta_subsingleton (hush p)]; ring)
  symm
  simpa [S.of_subsingleton (hush p), sub_eq_zero] using h

variable (p)

/-- Telescope of factorial valuations including starting at weight zero. -/
lemma sum_valuation_interval (m n : ℕ) :
    (∑ k ∈ Finset.range n, Padic.valuation (m + k : ℚ_[p])) =
      Padic.valuation ((m+n-1).factorial : ℚ_[p]) -
      Padic.valuation ((m-1).factorial : ℚ_[p]) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, ← Nat.cast_add, Nat.add_succ, Nat.succ_sub_one]
    generalize m + n = a
    cases a with
    | zero => simp
    | succ a =>
      rw [Nat.succ_sub_one, Nat.factorial_succ a, Nat.cast_mul,
        Padic.valuation_mul (by exact_mod_cast a.succ_ne_zero) (by exact_mod_cast (by positivity))]
      ring

lemma toll_nat (n : ℕ) {ι : Type*} [Fintype ι] (w : ι → ℕ) :
    toll p n (fun i => w i) = ∑ i, (
      Padic.valuation ((w i+n-1).factorial : ℚ_[p]) -
      Padic.valuation ((w i-1).factorial : ℚ_[p])) := by
  simp [toll, sum_valuation_interval]

lemma toll_zero_one (n : ℕ) (w : Fin 2 → ℤ)
    (hw : w 0 = 0 ∧ w 1 = 1 ∨ w 0 = 1 ∧ w 1 = 0) :
    toll p n w =
      Padic.valuation (((n-1).factorial : ℚ_[p]) * (n.factorial : ℚ_[p])) := by
  have h0 := sum_valuation_interval p 0 n
  have h1 := sum_valuation_interval p 1 n
  rw [add_comm 1] at h1
  simp at h0 h1
  rw [Padic.valuation_mul
    (by exact_mod_cast (by positivity))
    (by exact_mod_cast (by positivity))]
  rcases hw with ⟨ha,hb⟩|⟨ha,hb⟩ <;>
    simp [toll, Fin.sum_univ_two, ha, hb, h0, h1]
  exact add_comm _ _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
