module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Tile.Piece
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Kron.Transform

/-!
Piecewise-polynomial tile weights give quasimodular series.

For monomials supported on fixed residue classes the raw tile
generating series indexed by det factors as a product of two divisor
moment series. [`Kron.pureForm`](../Kron/Transform.lean) gives modularity for
pure moments. We differentiate to get mixed moments, then
pass from det to det/2 by parity.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi

open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

namespace Tile

open Kron Matrix Function

private theorem moments {L : ℕ} [NeZero L] {r s : ZMod L}
    (hr : r ≠ 0) (hs : s ≠ 0) (i j : ℕ) :
    ∃ f ∈ V (2*L^2) (i+j+1), QSeries 2 f (moment r s i j) ∧
      (i = 0 → j = 0 → IsForm (Gamma (2*L^2)) 1 f) := by
  induction i generalizing j with
  | zero =>
    have h := pureForm hr hs j
    refine ⟨_, V.ofForm ?_, (growth ..).qseries (by norm_num), ?_⟩
    · simpa using h
    · rintro _ rfl; simpa using h
  | succ i ih =>
    cases j with
    | zero =>
      rw [moment_swap]
      exact ⟨_, V.ofForm (by simpa using pureForm hs hr (i+1)),
        (growth ..).qseries (by norm_num), by simp⟩
    | succ j =>
      obtain ⟨g,hg,q,-⟩ := ih j
      have q' := (q.normalizedDeriv (by norm_num)).smul 2
      refine ⟨_, V.mono (by omega) (Submodule.smul_mem _ (2:ℂ) (V.derivative hg)), ?_, by simp⟩
      convert! q' using 1
      funext n
      rw [moment_succ, Pi.smul_apply, smul_eq_mul]
      norm_num

      ring

variable {L d : ℕ}

private abbrev Parts := Σ _ : ℕ × ℕ, (ℤ × ℤ) × (ℤ × ℤ)

private def pieces (r : Residue L) (n : ℕ) : Finset Parts :=
  (Finset.antidiagonal n).sigma fun p =>
    pairs (r 0 0) (r 1 1) p.1 ×ˢ pairs (r 1 0) (-r 0 1) p.2

private def assemble (s : Parts) : Mat :=
  !![s.2.1.1, -s.2.2.2; s.2.2.1, s.2.1.2]

private def splitMat (M : Mat) : Parts :=
  ⟨((M 0 0*M 1 1).toNat, (M 1 0*(-M 0 1)).toNat),
   (M 0 0,M 1 1), M 1 0,-M 0 1⟩

private theorem facts {r : Residue L} {n} {s} (h : s ∈ pieces r n) :
    let M := assemble s
    splitMat M = s ∧ reduce L M = r ∧ M.det = n ∧
      0 < (M 0 0*M 1 1)*(M 1 0*(-M 0 1)) := by
  simp only [pieces,Finset.mem_sigma,Finset.mem_antidiagonal,Finset.mem_product,mem_pairs] at h
  obtain ⟨h,⟨ha,ha1,ha2,ha3⟩,hb,hb1,hb2,hb3⟩ := h
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [splitMat,assemble,ha3,hb3]
  · ext i j
    rw [reduce_apply]
    fin_cases i <;> fin_cases j
    · exact ha1
    · simp [assemble,hb2]
    · exact hb1
    · exact ha2
  · rw [det_two]; simp [assemble,ha3,hb3,← h]
  · simpa [assemble] using mul_pos ha hb

private theorem covers (r : Residue L) (e) (n : ℕ) :
    support (dot (atom ℂ r e) left right n) ⊆ ((pieces r n).image assemble : Set Mat) := by
  intro M h
  obtain ⟨hs,he,hx⟩ := label_ne (by
    intro t
    exact h (by rw [dot,t,zero_smul]))
  have hr : reduce L M = r := by_contra fun H =>
    h (by rw [dot,atom,_root_.ite_eq_right H,smul_zero])
  rw [edge_base, mul_one, crossing_formula hs] at hx
  rw [det_two] at he
  have hc : 0 < M 0 0*M 1 1 ∧ 0 < M 1 0*(-M 0 1) := by
    split at hx
    · rename_i g; rcases mul_pos_iff.mp g with g|g
      · exact g
      · omega
    · contradiction
  refine Finset.mem_image.mpr ⟨splitMat M, ?_, ?_⟩
  · simp only [pieces,splitMat,Finset.mem_sigma,Finset.mem_antidiagonal,Finset.mem_product,mem_pairs]
    rw [← hr, reduce_apply, reduce_apply, reduce_apply, reduce_apply, Int.cast_neg]
    exact ⟨by omega, ⟨hc.1,rfl,rfl,by omega⟩,hc.2,rfl,rfl,by omega⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [splitMat,assemble]

private theorem factor (r : Residue L) (hr : ∀ M, reduce L M = r → Solid M)
    (e : Ix → ℕ) (n : ℕ) :
    ink (atom ℂ r e) left right n =
    (-1)^e (0,1) * ∑ p ∈ Finset.antidiagonal n,
      moment (r 0 0) (r 1 1) (e (0,0)) (e (1,1)) p.1 *
      moment (r 1 0) (-r 0 1) (e (1,0)) (e (0,1)) p.2 := by
  have inj : Set.InjOn assemble (pieces r n) := by
    intro s hs t ht h
    rw [← (facts hs).1, h, (facts ht).1]
  rw [ink, finsum_eq_sum_of_support_subset _ (covers ..), Finset.sum_image inj]
  -- Expand moment products and join the antidiagonal.
  conv_rhs =>
    arg 2
    simp only [moment,Finset.sum_mul_sum,← Finset.sum_product',Finset.sum_sigma']
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  obtain ⟨-,he,hd,hp⟩ := facts hs
  have h := hr _ he
  rw [dot,label,_root_.ite_eq_left ⟨h,hd⟩,edge_base,mul_one,crossing_formula h,_root_.ite_eq_left hp,
    atom,_root_.ite_eq_left he,zsmul_eq_mul]
  simp [assemble, Ix, Fintype.prod_prod_type, Fin.prod_univ_two]
  rw [← neg_one_mul (s.2.2.2:ℂ), mul_pow]
  ring

private theorem parity (M : Mat) : Solid M ↔ ∀ i j, (M i j : ZMod 2) ≠ 0 := by
  simp [Solid, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, ← even_iff_two_dvd]

open Periodic (qParam)

private theorem narrow {w : Mat → ℂ} {f : ℍ → ℂ}
    (q : QSeries 2 f (fun n => ink w left right n)) :
    QSeries 1 f (tile w) := by
  intro τ
  have inj : Injective fun n : ℕ => 2*n := by intro a b h; dsimp at h; omega
  have hs := q τ
  have zero (n : ℕ) (hn : n ∉ Set.range (fun n : ℕ => 2*n)) :
      ink w left right n * qParam 2 τ ^ n = 0 := by
    suffices ink w left right n = 0 by rw [this, zero_mul]
    apply finsum_eq_zero_of_forall_eq_zero
    intro M
    rw [dot,label]
    split
    · rename_i h
      have : Even (n:ℤ) := by
        rw [← h.2,det_fin_two]
        exact ((h.1 ..).mul (h.1 ..)).sub_odd ((h.1 ..).mul (h.1 ..))
      obtain ⟨k,hk⟩ := this
      exact (hn ⟨k.toNat, by dsimp; omega⟩).elim
    · exact zero_smul ..
  apply ((inj.hasSum_iff zero).mpr hs).congr_fun
  intro n
  have : qParam 2 τ ^ 2 = qParam 1 τ := by
    simp [Periodic.qParam, ← Complex.exp_nat_mul]
    ring_nf
  rw [tile, Function.comp_apply, pow_mul, this]
  push_cast; rfl

theorem series [NeZero L] (hL : 2 ∣ L) {w} (hw : w ∈ Piece ℂ L d) :
    ∃ f ∈ V (2*L^2) (2+4*d), QSeries 1 f (tile w) ∧
      (d = 0 → IsForm (Gamma (2*L^2)) 2 f) := by
  let P (a) := ∃ f ∈ V (2*L^2) (2+4*d), QSeries 1 f a ∧
    (d = 0 → IsForm (Gamma (2*L^2)) 2 f)
  have zero : P 0 := ⟨_, Submodule.zero_mem _, .zero, fun _ => .zero⟩
  refine Piece.induction ?_ ?_ ?_ ?_ hw
  · intro r e he
    let c := ZMod.castHom hL (ZMod 2)
    have compat (M : Mat) (h : reduce L M = r) :
        Solid M ↔ ∀ i j, c (r i j) ≠ 0 := by
      simp [parity, ← h, reduce_apply]
    by_cases h : ∀ i j, c (r i j) ≠ 0
    swap
    · have hw : tile (atom ℂ r e) = 0 := by
        rw [← tile_zero]
        funext n
        exact tile_congr _ _ _ fun M hM _ => by
          rw [atom, _root_.ite_eq_right (fun t => h ((compat _ t).mp hM))]
          rfl
      rw [hw]; exact zero
    have hn (i j) : r i j ≠ 0 := fun t => h i j (by rw [t,map_zero])
    obtain ⟨f,hf,qf,mf⟩ := moments (hn 0 0) (hn 1 1) (e (0,0)) (e (1,1))
    obtain ⟨g,hg,qg,mg⟩ := moments (hn 1 0) (neg_ne_zero.mpr (hn 0 1)) (e (1,0)) (e (0,1))
    refine ⟨_, Submodule.smul_mem _ ((-1:ℂ)^e (0,1))
      (V.mono ?_ (V.mul hf hg)), narrow ?_, ?_⟩
    · linarith [he (0,0), he (1,1), he (1,0), he (0,1)]
    · convert (qf.mul qg).smul _ using 1
      exact funext (factor r (fun _ t => (compat _ t).mpr h) e)
    · rintro rfl
      simp only [nonpos_iff_eq_zero] at he
      exact ((mf (he _) (he _)).mul (mg (he _) (he _))).smul _
  · rw [tile_zero]; exact zero
  · rintro _ _ ⟨f,hf,qf,mf⟩ ⟨g,hg,qg,mg⟩
    rw [tile_add]
    exact ⟨_, Submodule.add_mem _ hf hg, qf.add qg, fun t => (mf t).add (mg t)⟩
  · rintro z _ ⟨f,hf,qf,mf⟩
    rw [tile_smul]
    exact ⟨_, Submodule.smul_mem _ z hf, qf.smul z, fun t => (mf t).smul _⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Tile
