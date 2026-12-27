module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.MatrixCenter
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Info.Avg

/-!
The logarithmic charge (mean square of log singular values). We use it
to formulate the matched-cost API without exposing SVD choices.
Only need upper bounds by explicit factorizations. We take an inf
instead of invoking uniqueness.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.MatU
open Info

variable {G H : Type} [Finite G] [Finite H]
variable {u : MatU G} {a : ℝ}

/-- Log singular value mean square. -/
def charge (u : MatU G) : ℝ :=
  ⨅ s : SVD u, avg (fun i => Real.log ‖(s.d i : ℂ)‖ ^ 2)

theorem charge_nonneg (u : MatU G) : 0 ≤ u.charge :=
  le_ciInf fun _ => avg_nonneg (fun _ => sq_nonneg _)

theorem charge_le (s : SVD u) :
    u.charge ≤ avg (fun i => Real.log ‖(s.d i : ℂ)‖ ^ 2) :=
  ciInf_le ⟨0, by rintro _ ⟨_,rfl⟩; exact avg_nonneg (fun _ => sq_nonneg _)⟩ s

theorem exists_svd_charge (u : MatU G) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : SVD u, avg (fun i => Real.log ‖(s.d i : ℂ)‖ ^ 2) ≤ u.charge + ε := by
  obtain ⟨s,h⟩ := exists_lt_of_ciInf_lt (show u.charge < _ from lt_add_of_pos_right _ hε)
  exact ⟨s,h.le⟩

theorem charge_diag_le (d : G → ℂˣ) :
    (diag d).charge ≤ avg (fun i => Real.log ‖(d i : ℂ)‖ ^ 2) :=
  charge_le (.ofDiag d)

theorem Unitary.charge_mul (hu : u.Unitary) (w : MatU G) :
    (u * w).charge = w.charge := by
  have aux {u : MatU G} (hu : u.Unitary) (w : MatU G) : (u * w).charge ≤ w.charge :=
    le_ciInf fun s =>
      charge_le (u:=u*w) ⟨u*s.left, s.d, s.right,
        hu.mul s.unitary_left, s.unitary_right, by simpa [mul_assoc] using congrArg (u * ·) s.eq⟩
  exact le_antisymm (aux hu w) (by simpa using aux hu.inv (u*w))

theorem Unitary.mul_charge (hu : u.Unitary) (w : MatU G) :
    (w * u).charge = w.charge := by
  have aux {u : MatU G} (hu : u.Unitary) (w : MatU G) : (w * u).charge ≤ w.charge :=
    le_ciInf fun s =>
      charge_le (u:=w*u) ⟨s.left, s.d, s.right*u,
        s.unitary_left, s.unitary_right.mul hu, by simpa [mul_assoc] using congrArg (· * u) s.eq⟩
  exact le_antisymm (aux hu w) (by simpa using aux hu.inv (w*u))

private theorem charge_reindex_le (e : G ≃ H) (u : MatU G) :
    (u.reindex e).charge ≤ u.charge := by
  apply le_ciInf
  intro s
  refine (charge_le (u:=u.reindex e) ⟨s.left.reindex e, fun i => s.d (e.symm i), s.right.reindex e,
    s.unitary_left.reindex e, s.unitary_right.reindex e,
    by simpa [reindex_mul, reindex_diag] using congrArg (reindex e) s.eq⟩).trans ?_
  exact (avg_relabel e.symm (fun i => Real.log ‖(s.d i : ℂ)‖ ^ 2)).le

@[simp] theorem charge_reindex (e : G ≃ H) (u : MatU G) :
    (u.reindex e).charge = u.charge :=
  le_antisymm (charge_reindex_le ..) (by simpa using charge_reindex_le e.symm (u.reindex e))

variable [Nonempty G]

theorem Bound.charge_le (h : u.Bound a) : u.charge ≤ a ^ 2 :=
  (MatU.charge_le u.svd).trans (avg_le fun i =>
    sq_le_sq.mpr (((u.svd.bound_iff a).mp h i).trans (le_abs_self _)))

theorem charge_scalar_le (z : ℂˣ) :
    (scalar G z).charge ≤ Real.log ‖(z : ℂ)‖ ^ 2 :=
  (charge_diag_le _).trans (avg_le fun _ => le_rfl)

theorem Unitary.charge (h : u.Unitary) : u.charge = 0 :=
  le_antisymm (by simpa using h.bound.charge_le) u.charge_nonneg

@[simp] theorem charge_one : (1 : MatU G).charge = 0 := Unitary.one.charge

theorem charge_block_le (f : G → MatU H) :
    (block f).charge ≤ avg (fun i => (f i).charge) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  choose s hs using fun i => (f i).exists_svd_charge hε
  refine (charge_le (.ofBlock s)).trans ?_
  rw [avg_prod]
  refine (avg_mono hs).trans ?_
  rw [avg_add, avg_const]

theorem charge_block_le_sq [Nonempty H] {f : G → MatU H} {b : G → ℝ}
    (h : ∀ i, (f i).Bound (b i)) :
    (block f).charge ≤ avg (fun i => b i ^ 2) :=
  (charge_block_le _).trans (avg_mono fun i => (h i).charge_le)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.MatU
