module

public import OAI.NumberTheory.BSD.C05.Sep.PermCost
public import OAI.NumberTheory.BSD.C05.Sep.Sectors
public import OAI.NumberTheory.BSD.Cat.DiagSectors
import OAI.NumberTheory.BSD.C05.Flags.Width

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR Function OAI.NumberTheory.BSD
open scoped BigOperators symmDiff

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj
variable {C : Stage} {S I κ : Type}

private lemma conj_disp [C.Full] {V : C.Obj} (y : V.Flt) (u r : V ≅ₒ V)
    (hr : r.mapF y = y) :
    dist (u.mapF y) (r.mapF (u.mapF y)) ≤ 2 * dist y (u.mapF y) := by
  have h := r.dist_mapF y (u.mapF y)
  rw [hr] at h
  apply (dist_triangle _ y _).trans
  rw [h, dist_comm _ y, two_mul]

section
variable [Fintype S] (X : S → C.Obj)

/-- Flip selected summands. -/
def sectorSign (a : Set S) : C.pi X ≅ₒ C.pi X :=
  ⟨(diag_maskHom X).sign (Diag.tone a), (diag_maskHom X).sign_bijective _⟩

theorem sectorSign_apply (a : Set S) (v : C.pi X) (s : S) :
    sectorSign X a v s = (Diag.tone a s : ℤ) • v s :=
  diag_maskHom_sign_apply ..

variable [C.Full] [C.Rational]

theorem sectorSign_mapF (a : Set S) (x : (C.pi X).Flt) :
    (sectorSign X a).mapF x = pushF ((sectorSigns X).act a) x := rfl

theorem sectorSign_mapF_pi (a : Set S) (x : ∀ s, (X s).Flt) :
    (sectorSign X a).mapF (Flt.pi x) = Flt.pi x :=
  (sectorSigns X).pushF_act_of_fits a (sectors_fits_pi X x)

variable [Fintype I]

omit [C.Full] [C.Rational] in
private lemma sign_intertwine (e : S → Equiv.Perm I) (a : Set I) :
    (ctrlReindex X e).trans (sectorSign _ a) =
      (Iso.pi (fun i => sectorSign X {s | e s i ∈ a})).trans (ctrlReindex X e) := by
  ext v; funext i s
  rw [Iso.trans_apply, sectorSign_apply, Iso.trans_apply, ctrlReindex_apply,
    Iso.pi_apply, sectorSign_apply]
  change (_ : ℤ) • ctrlReindex X e v i s = _
  rw [ctrlReindex_apply]
  simp only [Diag.tone, Set.mem_ofPred_eq]
  by_cases h : i ∈ a
  · rw [ite_eq_left h, ite_eq_left (by rw [Equiv.apply_symm_apply]; exact h)]
  · rw [ite_eq_right h, ite_eq_right (by rw [Equiv.apply_symm_apply]; exact h)]

private lemma sum_displacement_le (e : S → Equiv.Perm I) (a : Set I)
    (x : (C.pi X).Flt) :
    ∑ i, dist x ((sectorSign X {s | e s i ∈ a}).mapF x) ^ 2 ≤
      4 * dist (x.copies I) ((ctrlReindex X e).mapF (x.copies I)) ^ 2 := by
  let u := ctrlReindex X e
  let y := x.copies I
  rw [← Flt.dist_sq_pi, ← Iso.pi_mapF_pi, ← u.dist_mapF,
    ← Iso.mapF_trans, ← sign_intertwine, Iso.mapF_trans]
  let r := sectorSign (fun _ : I => C.pi X) a
  rw [show (4:ℝ) = 2 ^ 2 by norm_num, ← mul_pow]
  exact pow_le_pow_left₀ dist_nonneg (conj_disp y u r (sectorSign_mapF_pi ..)) 2

variable {X} [Fintype κ] [LinearOrder κ]

/-- Routing estimate. -/
theorem dist_grade_route_le (e : S → Equiv.Perm I)
    (p : S → κ) (hp : ∀ s t i, e s i = e t i → p s = p t)
    (x : (C.pi X).Flt) :
    Real.sqrt (Nat.card I) * dist x (((sectors X).coarsen p).grF x) ≤
      4 * dist (x.copies I) ((ctrlReindex X e).mapF (x.copies I)) := by
  classical
  let d := dist x (((sectors X).coarsen p).grF x)
  let D := dist (x.copies I) ((ctrlReindex X e).mapF (x.copies I))
  let cost (i : I) (a : Set I) := dist x ((sectorSign X {s | e s i ∈ a}).mapF x) ^ 2
  have hd (i : I) : d ^ 2 ≤ 4 * 𝔼 a, cost i a := by
    refine (sectorSigns X).dist_sq_grF_le x (fun a => (fun s => e s i) ⁻¹' a) ?_ p ?_
    · intro a
      exact ⟨⟨(a ∆ ·), (a ∆ ·), fun b => by simp, fun b => by simp⟩,
        fun b => Set.preimage_symmDiff a b⟩
    · exact fun s t h => hp s t i ((h {e t i}).mpr (Set.mem_singleton _))
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ = ∑ _i : I, d ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      simp [d, Nat.card_eq_fintype_card]
    _ ≤ ∑ i, 4 * 𝔼 a, cost i a := Finset.sum_le_sum fun i _ => hd i
    _ = 4 * 𝔼 a, ∑ i, cost i a := by rw [← Finset.mul_sum, Finset.expect_sum_comm]
    _ ≤ 4 * (4 * D ^ 2) :=
      mul_le_mul_of_nonneg_left (Finset.expect_le Finset.univ_nonempty
        fun a _ => sum_displacement_le X e a x) (by norm_num)
    _ = (4 * D) ^ 2 := by ring

end

variable [C.Full] [C.Rational] [Fintype S] {X : S → C.Obj}
variable {ι : Type} [Finite ι]
variable [Fintype κ] [LinearOrder κ]

theorem dist_query_le (π : S → Equiv.Perm ι) (y : Bits ι)
    (r : Bits ι → κ) (x : (C.pi X).Flt) :
    dist x (((sectors X).coarsen (fun s => r (y ∘ π s))).grF x) ≤
      8 * Real.sqrt (permCost π x) := by
  cases nonempty_fintype (Bits ι)
  let u := bitPerm X π
  let w := ctrlReindex X (fun _ => Equiv.addRight y)
  let k s := Bits.reindex (π s)
  let e s := ((k s).trans (Equiv.addRight y)).trans (k s).symm
  have hi (s) (a) : e s a = a + y ∘ π s :=
    congrArg (· + y ∘ π s) ((k s).symm_apply_apply a)
  have hp : ∀ s t a, e s a = e t a → r (y ∘ π s) = r (y ∘ π t) := by
    intro s t a
    rw [hi, hi]
    exact fun h => congrArg r (add_left_cancel h)
  have he : ctrlReindex X e = (u.trans w).trans u.symm := by
    rw [ctrlReindex_trans, ctrlReindex_symm]; rfl
  have hc : 0 < Nat.card (Bits ι) := Nat.card_pos
  have hs : 0 < Real.sqrt (Nat.card (Bits ι)) := by positivity
  rw [← mul_le_mul_iff_right₀ hs, mul_left_comm _ 8, ← dist_bitPerm]
  apply (dist_grade_route_le e _ hp x).trans
  rw [show (8:ℝ) = 4 * 2 by norm_num, mul_assoc, he,
    ← u.dist_mapF _ (((u.trans w).trans u.symm).mapF _), Iso.mapF_trans,
    Iso.mapF_symm_mapF, Iso.mapF_trans]
  exact mul_le_mul_of_nonneg_left (conj_disp _ u w
    (copiesEquiv_mapF_pi (Equiv.addRight y) (fun _ => x))) (by norm_num)

theorem dist_query_inv_le (π : S → Equiv.Perm ι) (y : Bits ι)
    (r : Bits ι → κ) (x : (C.pi X).Flt) :
    dist x (((sectors X).coarsen (fun s => r (y ∘ (π s).symm))).grF x) ≤
      8 * Real.sqrt (permCost π x) := by
  rw [← permCost_inv]
  exact dist_query_le π⁻¹ y r x

end OAI.NumberTheory.ShaFiniteness.Stage.Obj
