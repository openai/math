module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.BoundedGerbeExponent.PushLaw
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentJets.MatrixMark
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentJets.MerTilt
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentJets.Tile
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Panel

/-!
# Choosing a raw basis with prescribed expansions

For the outer push we choose a raw basis expanding exactly to the
digit monomials. Starting with an arbitrary basis b, write the matrix
expressing digit lifts in b. Its expansion has a vertical inverse, so
the matrix is invertible at all the marked points. Thus we can make it
globally invertible without changing the expansion.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Synthesis

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open Surf BFlag

variable {k : Type} [Field k] [IsAlgClosed k] {d : ℕ}


open Scheme Panel Matrix Jet

lemma IsBase.change {X Y : Scheme.{0}} {f : X ⟶ Y}
    {D : Type} [Fintype D] [DecidableEq D] {b : D → X.R0}
    (hb : IsBase f b) {C : Matrix D D Y.R0} (hC : IsUnit C) :
    IsBase f (fun j ↦ unbase f b (C.col j)) := by
  unfold IsBase
  have : unbase f (fun j ↦ unbase f b (C.col j)) = unbase f b ∘ C.mulVec := by
    funext v
    simp only [unbase, Finset.sum_mul, Function.comp_apply, Matrix.mulVec, dotProduct,
      map_sum, map_mul, Finset.mul_sum, mul_assoc, Matrix.col_apply]
    exact Finset.sum_comm
  rw [this]
  exact Function.Bijective.comp hb (isEquiv_square.mpr hC)

variable (P : Panel k d) [ExpansionLaw]

omit [ExpansionLaw] [IsAlgClosed k] in
lemma noetherian_D (n : ℕ) : IsNoetherian (P.D n) :=
  have := QuasiCompact.compactSpace_of_compactSpace (P.ι n)
  { __ := LocallyOfFiniteType.isLocallyNoetherian (P.ι n) }

private lemma exists_t_lift {n : ℕ} (hn : 0 < n) :
    ∃ r, P.expn n r = t 1 := by
  obtain ⟨r,hr⟩ := P.patch_ptD hn (fun s ↦ (P.ptD hn s).r0 (P.axisR0 s.1 n))
  exact ⟨r, ext_spot fun s ↦ by rw [P.spot_expn_congr hn s (hr s)]; simp⟩

variable {R : ℕ} [NeZero R] (U : P.Tilt R) {n : ℕ}

private lemma probe (hn : 0 < n) (j : Digit R) :
    ∃ r, P.expn (R*n) r = tile R (d := n) (w := none) (fun i ↦ if i = j then 1 else 0) := by
  obtain ⟨v,hv⟩ := exists_t_lift P (Nat.mul_pos (NeZero.pos R) hn)
  refine ⟨P.xR0 _ ^ j.1.val * v ^ j.2.val, ?_⟩
  rw [map_mul, map_pow, map_pow, expn_xR0, hv, x_pow, t_pow_one, t, tile_apply]
  rw [mono_mul (by simp [Pos]) (by simp [Pos])]
  simp [apply_ite (boost R)]

private lemma unbase_tile (o : U.Over)
    {b : Digit R → (P.D (R*n)).R0}
    {Z : Matrix (Digit R) (Digit R) (Jet k (Mark d) n)}
    (hZ : ∀ j, P.expn (R*n) (b j) = tile R (Z.col j))
    (v : Digit R → (P.D n).R0) :
    P.expn (R*n) (unbase (U.totalD n) b v) =
      tile R (Z *ᵥ (P.expn n ∘ v)) := by
  have : Z *ᵥ (P.expn n ∘ v) = ∑ j, (fun i ↦ P.expn n (v j) * Z.col j i) := by
    funext i; simp [Matrix.mulVec,dotProduct,mul_comm]
  rw [unbase, map_sum, this, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, hZ, P.expn_tilt U o, inflate_full, tile_mul]
  exact mul_comm ..

omit [IsAlgClosed k] [ExpansionLaw] [NeZero R] in
lemma rank_totalD (y) : (U.totalD n).finrank y = Fintype.card (Digit R) := by
  rw [U.totalD_finrank]
  simp [Digit, sq]

lemma digit_basis [PushLaw] (o : U.Over) (hn : 0 < n) :
    ∃ b : Digit R → (P.D (R*n)).R0, IsBase (U.totalD n) b ∧ ∀ v,
      P.expn (R*n) (unbase (U.totalD n) b v) = tile R (P.expn n ∘ v) := by
  have := noetherian_D P n
  have := U.totalD_finite n
  have := U.totalD_flat n
  obtain ⟨b,hb⟩ := PushLaw.base _ (rank_totalD P U (n := n))
  let e := tile (k := k) (S := Mark d) (d := n) (w := none) R
  let Z : Matrix (Digit R) (Digit R) (Jet k (Mark d) n) :=
    of fun i j ↦ e.symm (P.expn (R*n) (b j)) i
  have hZ (j) : P.expn (R*n) (b j) = e (Z.col j) := (e.apply_symm_apply _).symm
  have hv (i j) : (Z i j).Vert 0 :=
    (vert_tile R 0 (Z.col j)).mp (by rw [mul_zero, ← hZ]; exact P.vert_expn _) i

  choose r hr using probe (R := R) P hn
  choose v hv' using fun j ↦ hb.2 (r j)
  let C := of fun i j ↦ v j i
  have right : Z * C.map (P.expn n) = 1 := by
    apply Matrix.ext; intro i j
    rw [Matrix.one_apply]
    have g := unbase_tile P U o hZ (v j)
    rw [hv', hr] at g
    exact congrFun (e.injective g.symm) i

  obtain ⟨A,hA,h⟩ := P.patch_unit_matrix hn _ (P.unit_of_vert_inverse_matrix hn hv right)
  rw [← P.map_expn_congr hn h] at right
  refine ⟨_, hb.change hA, fun u ↦ ?_⟩
  rw [unbase_tile P U o (Z := 1)]
  · rw [Matrix.one_mulVec]
  · intro j
    rw [unbase_tile P U o hZ]
    change e ((Z * A.map (P.expn n)).col j) = _
    rw [right]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Synthesis
