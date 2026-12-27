module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Square

/-!
# Realization and trace tests

Given local readings wrapped in `Δ`, realizes them to high order by two
sections. Their coefficients synchronously tested by `tr` against actual
sections.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Lapis

open PowerSeries DivTable
open scoped Matrix Classical
variable {T : Tower} {S : DivTable T} {n : ℕ+}
  (σ : AlgebraicClosure ℚ →+* ℂ)

local notation "R" => ℂ⟦X⟧
local notation "Loc" => Family S n ℂ
local notation "Expn" => S.Gen n → R
local notation "F" => S.Flocal σ n

lemma unitF : IsUnit (F).det := by
  have t := (S.det_unit n).map (map σ)
  rwa [RingHom.map_det] at t

def coords (v : Loc) : Expn := F⁻¹ *ᵥ gr v

def co (v : Loc) : Expn := Δ S σ n • coords σ v

lemma coords_spec (v : Loc) : F *ᵥ coords σ v = gr v := by
  rw [coords, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (unitF σ), Matrix.one_mulVec]

def wrap (a : S.Index n) : R :=
  expand a.mult a.pos.ne' (Δ S σ n)

lemma co_spec (v : Loc) :
    F *ᵥ co σ v = gr (fun a => wrap σ a * v a) := by
  rw [co, Matrix.mulVec_smul, coords_spec]
  funext i
  exact (group_expand_mul (S.slot n i).1.pos _ _ _).symm

def synth (d : ℕ) (w : Expn) (m : S.Mon n d) : ℂ :=
  (w m.1.gen).coeff m.1.x

lemma synth_ok (d : ℕ) (w : Expn)
    (h : ∀ g q, d < S.topStart n + q → (w g).coeff q = 0) :
    S.encode (synth d w) = w := by
  ext g q
  rcases le_or_gt ((S.pencil n).start g + q) d with hh|hh
  · let m : S.Mon n d := ⟨⟨g, q, _⟩, Nat.add_sub_of_le hh⟩
    exact S.encode_coeff _ m
  rw [h _ _ (hh.trans_le (Nat.add_le_add_right (S.start_le g) q)), encode, map_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  split_ifs with he
  · have hx : q ≠ m.1.x := by
      rintro rfl
      have := m.2
      unfold P2.PencilData.weight at this
      rw [he] at this
      omega
    simp [coeff_X_pow, hx]
  · exact map_zero _

lemma tester {d j : ℕ} {g : S.Gen n} (z : S.Mon n d → ℂ)
    (he : S.encode z = (C (scale S n : ℂ)⁻¹ * X^j) • ((G S σ n).adjugate g))
    (v : Loc) :
    tr (v * readings σ z) = co σ v g * X^(j+shift S n) := by
  rw [← tr_pair, ← coords_spec σ v,
    show gr (readings σ z) = _ from S.grouped_eq σ z,
    ← Flocal, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← G, he, smul_dotProduct]
  have h := scale_ne_zero (S:=S) (n:=n) σ
  change _ * ((G S σ n).adjugate *ᵥ (G S σ n *ᵥ coords σ v)) g = _
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    det_G, co, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, pow_add]
  have hs : C (scale S n : ℂ)⁻¹ * C (scale S n) = 1 := by rw [← map_mul, inv_mul_cancel₀ h, map_one]
  linear_combination ((X:R)^j * Δ S σ n * (X:R)^(shift S n)*coords σ v g) * hs

def A (i j : S.Gen n) := C (scale S n : ℂ)⁻¹ * (G S σ n).adjugate i j

lemma uniform :
    ∃ b : ℕ, (∀ i j q, b < q → (A σ (n:=n) (S:=S) i j).coeff q = 0) := by
  choose b hb using fun i j => bounded ((polyG (n:=n) (S:=S) σ).2 i j)
  refine ⟨Finset.univ.sup (Function.uncurry b), fun i j q hq => ?_⟩
  rw [A, coeff_C_mul, hb _ _ _
    ((Finset.le_sup (f:=Function.uncurry b) (Finset.mem_univ (i, j))).trans_lt hq),
    mul_zero]

structure Recipe (S : DivTable T) (σ : AlgebraicClosure ℚ →+* ℂ) (n : ℕ+) where
  b : ℕ
  big : S.topStart n ≤ b
  norm : ℝ
  test : ∀ {d q N}, q ≤ N → b + (N-q) ≤ d → ∀ g : S.Gen n,
    ∃ z : S.Mon n d → ℂ, ‖z‖ ≤ norm ∧
      ∀ v, (co σ v g).coeff q = (tr (v * readings σ z)).coeff (N+shift S n)

lemma recipe : Nonempty (Recipe S σ n) := by
  obtain ⟨b, hb⟩ := uniform (S:=S) (n:=n) σ
  obtain ⟨D, hD⟩ := (Set.finite_range fun p : S.Gen n × S.Gen n × Fin (b+1) =>
    ‖(A σ p.1 p.2.1).coeff p.2.2‖).bddAbove
  have hA (i j : S.Gen n) (k) : ‖(A σ i j).coeff k‖ ≤ max 0 D := by
    rcases lt_or_ge b k with hk|hk
    · rw [hb _ _ _ hk, norm_zero]; exact le_max_left ..
    exact le_max_of_le_right (hD ⟨⟨i, j, k, by omega⟩, rfl⟩)
  refine ⟨⟨S.topStart n + b, by omega, max 0 D, ?_⟩⟩
  intro d q N hq hd g
  let j := N-q
  let w : Expn := fun i => A σ g i * X^j
  refine ⟨synth d w, ?_, fun v => ?_⟩
  · refine (pi_norm_le_iff_of_nonneg (le_max_left _ _)).mpr fun m => ?_
    simp only [synth, w, coeff_mul_X_pow']
    split
    · exact hA _ _ _
    · simp
  rw [tester (j:=j) (g:=g), show N+shift S n = q+(j+shift S n) by omega,
    coeff_mul_X_pow]
  rw [synth_ok]
  · funext i
    simp [w, A, mul_right_comm]
  · intro i k hk
    rw [show w i = _ from rfl, coeff_mul_X_pow']
    split
    · exact hb _ _ _ (by omega)
    · rfl

def Agree (N : ℕ) (f g : R) : Prop := ∀ i < N, f.coeff i = g.coeff i

namespace Agree

variable {N : ℕ} {f g h : R}

lemma refl (f : R) : Agree N f f := fun _ _ => rfl

lemma symm (a : Agree N f g) : Agree N g f := fun i hi => (a i hi).symm

lemma trans (a : Agree N f g) (b : Agree N g h) : Agree N f h :=
  fun i hi => (a i hi).trans (b i hi)

lemma mul_left (a : Agree N f g) (h : R) : Agree N (h*f) (h*g) := by
  intro i hi
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have := Finset.mem_antidiagonal.mp hp
  rw [a _ (by omega)]

lemma sum {ι : Type} [Fintype ι] {f g : ι → R} (a : ∀ i, Agree N (f i) (g i)) :
    Agree N (∑ i, f i) (∑ i, g i) := by
  intro q hq
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => a i q hq

end Agree

lemma writeout (u v : Loc) (N : ℕ) (w : Expn)
    (hu : F *ᵥ w = gr u)
    (hw : ∀ i, Agree N (w i) (co σ v i))
    (a : S.Index n) :
    Agree (a.mult*N) (u a) (wrap σ a * v a) := by
  intro q hq
  let p : S.Slice n := ⟨a, q%a.mult, Nat.mod_lt _ a.pos⟩
  let i := (S.slot n).symm p
  have t : Agree N (gr u i) (gr (fun a => wrap σ a * v a) i) := by
    rw [← hu, ← co_spec]
    exact Agree.sum fun i => (hw i).mul_left _
  specialize t (q/a.mult) ((Nat.div_lt_iff_lt_mul a.pos).mpr (by rwa [mul_comm]))
  rw [gr, gr, show S.slot n i = p from (S.slot n).apply_symm_apply _, coeff_group, coeff_group] at t
  rwa [← Nat.div_add_mod q a.mult]

def chunk (v : Loc) (l h : ℕ) : Expn :=
  fun g => .mk fun q => if l ≤ q ∧ q < h then (co σ v g).coeff q else 0

/-- Piece extracted from a range of degrees. -/
def piece (v : Loc) (l h d : ℕ) := synth d (chunk σ v l h)

lemma piece_bound (v : Loc) (l h d : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ g q, l ≤ q → q < h → ‖(co σ v g).coeff q‖ ≤ B) :
    ‖piece σ v l h d‖ ≤ B := by
  refine (pi_norm_le_iff_of_nonneg hB).mpr fun m => ?_
  rw [piece, synth, chunk, coeff_mk]
  split
  · exact hb _ _ (by omega) (by omega)
  · simpa

lemma piece_zero (l h d : ℕ) :
    piece σ (0 : Loc) l h d = 0 := by
  have g : gr (0 : Loc) = 0 := by funext i; simp [gr]
  ext
  simp [piece, synth, chunk, co, coords, g]

lemma chunk_spec (v : Loc) (l : ℕ) {h d : ℕ} (hd : S.topStart n + h ≤ d) :
    F *ᵥ chunk σ v l h = gr (readings σ (piece σ v l h d)) := by
  have t := S.grouped_eq σ (piece σ v l h d)
  rw [piece, synth_ok] at t
  · exact t.symm
  · intro i k hk
    rw [chunk, coeff_mk, _root_.ite_eq_right]
    omega

lemma piece_short (v : Loc) {k L d : ℕ} (hk : k ≤ L) (hL : S.topStart n + L ≤ d)
    (a : S.Index n) :
    Agree (a.mult*k) (a.read S σ (piece σ v 0 L d)) (wrap σ a * v a) := by
  apply writeout _ _ _ _ _ (chunk_spec σ v 0 hL)
  intro i q hq
  rw [chunk, coeff_mk, _root_.ite_eq_left]
  omega

lemma piece_tail (v : Loc) {L N d d' : ℕ} (hL : S.topStart n + L ≤ d)
    (hN : S.topStart n + N ≤ d') (a : S.Index n) :
    Agree (a.mult*N)
      (a.read S σ (piece σ v 0 L d) + a.read S σ (piece σ v L N d'))
      (wrap σ a * v a) := by
  let u := readings σ (piece σ v 0 L d) + readings σ (piece σ v L N d')
  refine writeout σ u _ _ (chunk σ v 0 L + chunk σ v L N) ?_ ?_ a
  · rw [Matrix.mulVec_add, chunk_spec _ _ _ hL, chunk_spec _ _ _ hN]
    funext i
    simp [u, gr]
  · intro i q hq
    simp only [chunk, Pi.add_apply, map_add, coeff_mk]
    split_ifs <;> first | omega | simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Lapis
