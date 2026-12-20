module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.JetCompression.SheafCodes.Interpolate
public import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Basic

/-!
 # Interpolation vanishing after large Frobenius
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Dilation.Travel

open Carrier Coding Endpoint Filter LineBundle

variable {k : Type} [Field k] {d cost : ℕ} {A S : Panel k d}
  {R : S.Path} {L : Dilation k d}
  (T : L.Travel A R cost) (q : Setup d)

lemma φline_degree : (T.φline q).degree L.β = T.long q := by
  have := L.projective.isProper
  rw [φline, degree_pow _ L.dim.le, T.φ.degree, mul_one]

lemma σline_degree : (T.σline q).degree L.β = T.long q := by
  have := L.projective.isProper
  have h (s : Finset (Fin T.e)) :
      (∏ i ∈ s, (T.σ i).line ^ q.jetLength cost).degree L.β = ↑s.card * (q.jetLength cost : ℤ) := by
    induction s using Finset.induction_on with
    | empty => simp [degree_one]
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi,
        degree_mul _ L.dim.le, degree_pow _ L.dim.le, (T.σ i).degree, ih, mul_one,
        Nat.cast_add, add_mul, Nat.cast_one, one_mul, add_comm]
  rw [σline, h, long, Finset.card_univ, Fintype.card_fin, Nat.cast_mul]

lemma fade_cost {D : L.B.Line} (hd : D.degree L.β = T.long q) :
    (D⁻¹ * (L.toll q * T.route q)).degree L.β < - ((q.m:ℤ) * L.Δ.degree L.β) := by
  have := L.projective.isProper
  simp only [route, negative, toll, degree_mul _ L.dim.le, degree_inv _ L.dim.le,
    degree_pow _ L.dim.le, hd, φline_degree, T.φ.degree, short, Setup.padding]
  push_cast
  have pos : (1:ℤ) ≤ T.e := by exact_mod_cast T.pos
  linarith [mul_le_mul_of_nonneg_left T.bound
    (show 0 ≤ (q.m:ℤ) + q.B + q.m by positivity)]

variable [Fact (ringChar k).Prime] [IsAlgClosed k] [DilateVanish]

local notation "p" => ringChar k

theorem ready_frob (E : (L.F.D 1).Mod) (hE : E.VB) :
    ∀ᶠ e : ℕ in atTop, ∀ M : (L.F.D (q.m * p ^ e)).Mod, M.VB →
      ((M.pb (L.X.thickIncl L.F.x (mul_pow_pos' q.mpos e))).Equiv E) →
      T.Ready q (M.fwd (L.frobD e q.m)) := by
  have v := DilateVanish.laws L
  have hs : q.m < q.s := by rw [q.s_eq]; have := q.Ppos; omega
  have hpos : 0 < T.φ.line.degree L.β := by rw [T.φ.degree]; decide
  have neg {D : L.B.Line} (hd : D.degree L.β = T.long q) :
      ∀ᶠ e : ℕ in atTop, ∀ M : (L.F.D (q.m * p ^ e)).Mod, M.VB →
        ((M.pb (L.X.thickIncl L.F.x (mul_pow_pos' q.mpos e))).Equiv E) →
        T.Fades q (M.fwd (L.frobD e q.m)) D := by
    filter_upwards [v.negative q.mpos (T.fade_cost q hd) E hE] with e he M hM hm b
    rw [signalModule, signalMod, ModSh.twist_twist, ← map_inv, ← map_mul]
    exact he M hM hm _ _
  filter_upwards [v.positive q.mpos hs hpos E hE, neg (T.φline_degree q),
    neg (T.σline_degree q)] with e hp hφ hσ M hM hm
  exact ⟨v.regular _ _ hM, fun _ => v.regular_corner _ _ hM _ _,
    hp M hM hm, hφ M hM hm, hσ M hM hm⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Dilation.Travel
