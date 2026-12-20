module
public import OAI.NumberTheory.BSD.RADCOM.EC.Sand.Request
public import OAI.NumberTheory.BSD.RADCOM.EC.Sand.Walls
public import OAI.NumberTheory.BSD.RADCOM.EC.Sand.Clear
public import OAI.NumberTheory.BSD.RADCOM.EC.Sand.Auxiliary

/-!
# Arithmetic projection matrix
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sand

open C04 C04.Raster Curve Jet AG
open scoped Matrix

variable {E : Curve} {g : ℕ} {budget : ℝ}
  {b : WallId → Site E} {s t : Slot (Fin g)}

structure Financed (b : WallId → Site E) (budget : ℝ) {ι κ : Type}
    (M : Matrix ι κ KB) : Prop where
  integral (i j) : IsIntegral ℤ (M i j)
  field (K) (h : ok b K) (i j) : M i j ∈ K
  arch (σ : KB →+* ℂ) (i j) : ‖σ (M i j)‖ ≤ Real.exp budget

private lemma weave [BandBasis] [BandAPI] [WidthRank] {cost : ℝ}
    (hs : ∀ i, 0 < s.deg i)
    (pay : Funds E (price E s.deg + cost) budget)
    {ι : Type} [Fintype ι] (pair : ι × Fin s.aux ≃ Fin t.aux)
    (f : ι → (Box E (Fin g)).Fn →ₗ[KB] (Box E (Fin g)).Fn)
    (hf : ∀ j k, Paid E (ok b) (sheet E s.deg)
      (f j ((boxFrame E t.deg).sec k)) cost) :
    ∃ M : Matrix s.idx t.idx KB, Financed b budget M ∧
      ∀ v c, Associated (part E s (M *ᵥ v) c)
        (∑ j, f j (part E t v (pair (j,c)))) := by
  obtain ⟨a,ha,h⟩ := pay
  have eqp := equipped E _ hs
  let col j k := (boxFrame E s.deg).coord (f j ((boxFrame E t.deg).sec k))
  have hx j k i := h (col j k i) (fun v => by
    rw [allowance_add]
    exact (eqp.loss v).coord (hf j k).mem ((hf j k).size v) i)
  let M : Matrix s.idx t.idx KB := .of fun i l =>
    if (pair.symm l.1).2 = i.1 then a * col (pair.symm l.1).1 l.2 i.2 else 0
  refine ⟨M, ⟨fun i l => ?_, fun K hK i l => ?_, fun σ i l => ?_⟩, fun v c => ?_⟩
  · unfold M; rw [Matrix.of_apply]; split
    · exact (hx ..).1
    · exact isIntegral_zero
  · unfold M; rw [Matrix.of_apply]; split
    · exact mul_mem (natCast_mem ..) (eqp.field.coord_mem eqp.spans
        (hf _ _).mem ((hf _ _).field hK) _)
    · exact zero_mem _
  · unfold M; rw [Matrix.of_apply]; split
    · exact (hx ..).2 σ
    · simpa using (Real.exp_pos budget).le
  have vec : slice s (M *ᵥ v) c =
      (a : KB) • ∑ j, ∑ k, v (pair (j,c), k) • col j k := by
    ext i
    simp only [slice, Matrix.mulVec, dotProduct, M, Matrix.of_apply, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul]
    rw [Fintype.sum_prod_type, ← pair.sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [ite_mul, mul_assoc, mul_comm (col j k i)]
  have expr : part E s (M *ᵥ v) c =
      (a : KB) • ∑ j, f j (part E t v (pair (j,c))) := by
    rw [part, vec, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum]
    conv_rhs => rw [part, make, Frame.synth_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [col]
    rw [map_smul, map_smul, make, eqp.spans.synth_coord (hf j k).mem]
    rfl
  rw [expr, Algebra.smul_def, mul_comm]
  exact associated_mul_unit_left _ _ ((isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr ha.ne')).map _)

variable {L N : ℕ} {r : Chart g} {w : WI}

abbrev Pairing (r : Chart g) (s t : Slot (Fin g)) :=
  Fin r.b × Fin s.aux ≃ Fin t.aux

def quote [BandAPI] (H : Header E r) (w : WI) (L N : ℕ) (s t : Slot (Fin g)) : ℝ :=
  price E s.deg +
    (N * ((total w * szRate E) / L^2) + (H.cost + price E t.deg))

def Projects (H : Header E r) (W : Mortar g L N b w)
    (pair : Pairing r s t) (M : Matrix s.idx t.idx KB) : Prop :=
  ∀ v c x, Associated (rd x (part E s (M *ᵥ v) c))
    (rd x W.sec * ∑ j, rd x (H.sec j) *
      rd (act r.φ x) (part E t v (pair (j,c))))

structure Fit (H : Header E r) (w : WI) (N : ℕ) (s t : Slot (Fin g)) : Prop where
  valid : r.Valid
  spos (i) : 0 < s.deg i
  tpos (i) : 0 < t.deg i
  seven (i) : Even (s.deg i)
  teven (i) : Even (t.deg i)
  balance :
    N • wallWidth g w + ((8*H.m) • r.φ.sq + (board t.deg).pull r.φ) = board s.deg

lemma projection [BandBasis] [BandAPI] [WidthRank] [CubeLaw]
    (H : Header E r) (W : Mortar g L N b w) (pair : Pairing r s t)
    (fit : Fit H w N s t) (pay : Funds E (quote H w L N s t) budget) :
    ∃ M : Matrix s.idx t.idx KB, Financed b budget M ∧ Projects H W pair M := by
  let φ := beam E r.φ
  let line := W.line + (header E r H.m + (sheet E t.deg).pull φ)
  let u := (sheet E s.deg - line).canon 0
  have tr : Tracks line (board s.deg) := by
    rw [←fit.balance]
    exact W.tracks.add ((tracks_header E fit.valid _).add
      ((tracks_sheet E _ fit.teven).pull fit.valid.int))
  let f j : (Box E (Fin g)).Fn →ₗ[KB] (Box E (Fin g)).Fn :=
    { toFun := fun x => u * (W.sec * (H.sec j * φ.comap x))
      map_add' := by simp [mul_add]
      map_smul' := by simp }
  obtain ⟨M,fin,hM⟩ := weave (b := b) fit.spos pay pair f (fun j k =>
    (W.paid.mul (((H.paid j).restrict (fun _ _ => trivial)).mul
      ((Paid.basic fit.tpos k).comap (sheet_canon ..) (beam_add ..)
        (fun _ => over_beam _ _)))).shift_box tr (tracks_sheet E _ fit.seven))
  refine ⟨M, fin, fun v c x => ((hM v c).map _).trans ?_⟩
  simp only [map_sum, f, LinearMap.coe_mk, AddHom.coe_mk, φ, map_mul, rd_comap,
    ←Finset.mul_sum]
  rw [mul_comm]
  exact associated_mul_unit_left _ _ ((Line.canon_isUnit ..).map _)

end OAI.NumberTheory.BSD.RADCOM.Sand
