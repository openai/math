module

public import OAI.NumberTheory.BSD.AG.Rel.Deck
public import OAI.NumberTheory.BSD.AG.Rel.CurveRR
import OAI.NumberTheory.BSD.AG.Rel.FormCalc

/-!
# Fourier matrices on auxiliary powers

To show the matrix of readings of the isos on any deck orbit is invertible,
pair against the reciprocal columns. Off-diagonal pairings vanish by a
no-invariant lemma. This reduces to a single coordinate, where we use
interpolation on an auxiliary orbit (division on curve, degree zero
vanishing). No flat descent.
-/

noncomputable section
set_option autoImplicit false

-- Save synthesis time; not using complex modules.
attribute [-instance]
  IntermediateField.instSMulSubtypeMem IntermediateField.instMulActionSubtypeMem
  IntermediateField.instDistribMulActionSubtypeMem IntermediateField.instSMulWithZeroSubtypeMem
  IntermediateField.instMulActionWithZeroSubtypeMem IntermediateField.instModuleSubtypeMem
  IntermediateField.instAlgebraSubtypeMem Subsemiring.instModuleSubtypeMem

namespace OAI.NumberTheory.BSD.C11.AuxGeom

open AG
open scoped AuxFast
local notation "k" => Kalg

namespace DeckProof

/-! ## Invertibility from a no-invariant criterion -/

variable {X : Shape} {I : Type}

/-- No deck-invariant sections (on k-points). -/
def NI (τ : I → X.K) (L : Line X.sp) : Prop :=
  ∀ f ∈ Γ' L, (∀ z i, f (z + τ i) = f z) → f = 0

/-- Strict invariance of the line under deck translations plus no-invariant
gives zero deck averages. -/
theorem NI.sum [AddCommGroup I] [Fintype I]
    {τ : I → X.K} {L : Line X.sp} (h : NI τ L)
    (ha : ∀ i j, τ (i+j) = τ i + τ j)
    (hi : ∀ i, L.pull (Map.id + .const (τ i)).hom = L)
    {f} (hf : f ∈ Γ' L) (z : X.K) :
    ∑ i, f (z + τ i) = 0 := by
  let t (i : I) (z : X.K) := f (z + τ i)
  have hm (i : I) : t i ∈ Γ' L := by
    have H := Γ'.pull hf (Map.id + .const (τ i))
    simpa only [hi, Map.add_apply, Map.id_apply, Map.const_apply] using H
  have hz : ∑ i, t i = 0 := by
    apply h _ ((Γ' L).sum_mem (fun i _ => hm i))
    intro x j
    simp only [Finset.sum_apply, t, add_assoc, ← ha]
    exact Equiv.sum_comp (Equiv.addLeft j) (fun i => f (x + τ i))
  simpa only [Finset.sum_apply, Pi.zero_apply] using congrFun hz z

theorem matrix [AddCommGroup I] [Fintype I] [DecidableEq I]
    (τ : I → X.K) {F : I → Line X.sp} {L : Line X.sp}
    (e : ∀ p, (F p).Iso L)
    (ha : ∀ i j, τ (i+j) = τ i + τ j)
    (hi : ∀ p i, (F p).pull (Map.id + .const (τ i)).hom = F p)
    (h : ∀ p q, p ≠ q → NI τ (F p - F q))
    (z : X.K) :
    IsUnit (Matrix.of fun i p => atK (z + τ i) (e p).val) := by
  let c : k := (Fintype.card I : k)⁻¹
  let B := Matrix.of fun p i => c * atK (z + τ i) (e p).symm.val
  apply IsUnit.of_mul_eq_one B
  apply mul_eq_one_comm.mp
  ext p q : 1
  simp only [Matrix.mul_apply, B, Matrix.of_apply, mul_assoc, ← Finset.mul_sum, ← map_mul,
    Matrix.one_apply]
  split
  next he =>
    subst q
    have h0 : (Fintype.card I : k) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [c, h0]
  next he =>
    apply mul_eq_zero_of_right
    exact (h p q he).sum ha (fun i => by rw [Line.sub_pull, hi, hi])
      (ΓOn.mem ((e q).trans (e p).symm).isSection id) z

theorem stabilize {n : ℕ} {x : X.K} (hx : n • x = 0) :
    (n • Map.id).comp (Map.id + .const x) = n • Map.id := by
  rw [Map.nsmul_comp, Map.id_comp, smul_add, ← Map.const_nsmul, hx, Map.const_zero, add_zero]

theorem killed {n : ℕ} (i : Tors.grid n) : n • i.val.pt = 0 := by
  rw [← map_nsmul, Tors.mem_grid.mp i.property, map_zero]

section Curve
/-! ## The curve no-invariant lemma -/

variable {n : ℕ}

def D (n : ℕ) (x : M.K) := (pointD x).pull (n • Map.id).hom
def s (n : ℕ) (x t : M.K) : k := pointS x (n • t)

theorem deg [Curve.CubeAPI] (n : ℕ) (x : M.K) : Deg' (D n x) ((n : ℤ)^2) := by
  simpa only [D,one_mul] using (Deg'.pt x).mul_n n

theorem s_mem [Curve.ThetaAPI] (n : ℕ) (x : M.K) : s n x ∈ Γ' (D n x) := by
  unfold s D
  simpa only [Map.nsmul_apply, Map.id_apply] using Γ'.pull (pointS_mem x) (n • Map.id)

theorem diff (y z : M.K) : D n y - D n z =
    P (n • Map.id) (.const (-y)) - P (n • Map.id) (.const (-z)) := by
  simp only [D, pointD_eq, Line.add_pull, add_sub_add_left_eq_sub, P_pull,
    Map.id_comp, Map.const_comp]

theorem nontriv [CurveRR] [Curve.CubeAPI] {y z : M.K} (hne : n • z ≠ n • y)
    {f} (hf : f ∈ Γ' (D n y - D n z)) :
    f = 0 := by
  by_contra hf0
  have hd := (deg n y).sub (deg n z)
  rw [sub_self] at hd
  obtain ⟨e, _⟩ := CurveRR.unit' hd hf hf0
  have H : Pic.cl (D n y - D n z) = Pic.cl 0 := Pic.cl_eq.mpr ⟨e.symm⟩
  rw [map_zero, diff, map_sub, ← cl_P_sub_right, ← Map.const_sub, neg_sub_neg,
    cl_P_nsmul_left, ← cl_P_nsmul_right, ← Map.const_nsmul, CurveRR.poincare_zero,
    smul_sub, sub_eq_zero] at H
  exact hne H

theorem lift [CurveRR] (n : ℕ) [NeZero n] (x : M.K) : ∃ t, n • t = x := by
  have : 0 < n := NeZero.pos n
  obtain ⟨A,hA,hm⟩ := CurveRR.roots (n := n) (by positivity) x
  have ha : (0 : ℤ) < A.card := by rw [hA]; positivity
  obtain ⟨t,ht⟩ := Finset.card_pos.mp (by exact_mod_cast ha : 0 < A.card)
  exact ⟨t, by simpa using (hm t).mp ht⟩

variable [NeZero n] [CurveRR] [Basic] [Curve.CoordAPI]

theorem s_ne (n : ℕ) [NeZero n] (x : M.K) : s n x ≠ 0 := by
  have : Infinite M.K := Infinite.of_injective Tors.pt M.pt_injective
  obtain ⟨y,hy⟩ := exists_ne x
  obtain ⟨t,ht⟩ := lift n y
  intro h
  have : pointS x (n • t) = 0 := congrFun h t
  exact hy (ht ▸ pointS_eq_zero.mp this)

variable [Curve.CubeAPI] [Curve.ThetaAPI]

/-- A single auxiliary orbit detects sections: divide by its equation,
landing in nontrivial degree zero. -/
theorem detect {y z u : M.K} (hne : n • z ≠ n • y) (hu : n • u = z)
    {g} (hg : g ∈ Γ' (D n y)) (hv : ∀ i : Tors.grid n, g (u + i.val.pt) = 0) :
    g = 0 := by
  let p : Tors.grid n ↪ M.K :=
    ⟨fun i => u + i.val.pt, fun _ _ h => Subtype.ext (M.pt_injective (add_left_cancel h))⟩
  let A := Finset.univ.map p
  have ha : (A.card : ℤ) = (n : ℤ)^2 := by simp [A, Tors.card_grid]
  have hz : ∀ t ∈ A, s n z t = 0 := by
    intro _ ht
    obtain ⟨i,-,rfl⟩ := Finset.mem_map.mp ht
    exact pointS_eq_zero.mpr (show n • (u + i.val.pt) = z by
      rw [smul_add, killed, hu, add_zero])
  have hz' : ∀ t ∈ A, g t = 0 := by
    intro _ ht
    obtain ⟨i,-,rfl⟩ := Finset.mem_map.mp ht
    exact hv i
  obtain ⟨f,hf,he⟩ := CurveRR.divide_by' (deg n z) (s_mem _ _) (s_ne _ _) A ha hz hg hz'
  rw [he, nontriv hne hf, mul_zero]

/-- The invariant sections of the pulled-back point divisor are spanned by
its point section. -/
theorem invariant {y : M.K} {g} (hg : g ∈ Γ' (D n y))
    (hi : ∀ u (i : Tors.grid n), g (u + i.val.pt) = g u) :
    ∃ c : k, g = c • s n y := by
  have : Infinite M.K := Infinite.of_injective Tors.pt M.pt_injective
  obtain ⟨w,hw⟩ := exists_ne (n • y)
  obtain ⟨z,rfl⟩ := lift n w
  have hzy : z ≠ y := fun he => hw (congrArg _ he)
  obtain ⟨u,hu⟩ := lift n z
  refine ⟨g u, sub_eq_zero.mp (detect hw hu ?_ ?_)⟩
  · exact (Γ' _).sub_mem hg ((Γ' _).smul_mem _ (s_mem _ _))
  · intro i
    rw [Pi.sub_apply, hi, Pi.smul_apply, s, smul_add, killed, hu, add_zero,
      pointS_one hzy, smul_eq_mul, mul_one, sub_self]

/-- Clear a denominator by a point section. Applying `invariant` would give
a scalar multiple of the other point section, forced zero by the zero
throughout the first fiber. -/
theorem NI_D {y x : M.K} (hne : y ≠ x) :
    NI (fun i : Tors.grid n => i.val.pt) (D n y - D n x) := by
  intro f hf hi
  have hg := ΓOn.mul hf (s_mem n x)
  rw [sub_add_cancel] at hg
  have hi' (u : M.K) (i : Tors.grid n) :
      (f * s n x) (u + i.val.pt) = (f * s n x) u := by
    simp only [Pi.mul_apply, hi, s, smul_add]
    rw [killed, add_zero]
  obtain ⟨c,hc⟩ := invariant hg hi'
  obtain ⟨t,ht⟩ := lift n x
  have h0 : c = 0 := by
    simpa [s, ht, pointS_one hne.symm] using congrFun hc.symm t
  rw [h0, zero_smul] at hc
  exact (Γ'.domain hf (s_mem n x) hc).resolve_right (s_ne n x)

theorem NI_P {y x : M.K} (hne : y ≠ x) :
    NI (fun i : Tors.grid n => i.val.pt)
      (P (n • Map.id) (.const y) - P (n • Map.id) (.const x)) := by
  simpa only [diff, neg_neg] using NI_D (n := n) (neg_injective.ne hne)

end Curve

/-! ## Power: reduce to one coordinate -/

variable {ι : Type} {n : ℕ}

def τ (i : ι → Tors.grid n) : (pow ι).K := (pow ι).pt (fun j => (i j).val)

theorem τ_add (i j : ι → Tors.grid n) : τ (i + j) = τ i + τ j :=
  funext fun l => map_add Tors.pt (i l).val (j l).val

theorem τ_killed (i : ι → Tors.grid n) : n • τ i = 0 :=
  funext fun l => killed (i l)

variable [DecidableEq ι]

def axis (z : (pow ι).K) (j : ι) : Map M (pow ι) :=
  Map.pi fun l => if l = j then Map.id else .const (z l)

theorem axis_self (z : (pow ι).K) (j : ι) : axis z j (z j) = z := by
  funext l
  by_cases h : l = j
  · subst l; simp [axis]
  · simp [axis,h]

theorem axis_add (z : (pow ι).K) (j : ι) (u : M.K) (i : Tors.grid n) :
    axis z j (u + i.val.pt) = axis z j u + τ (Pi.single j i) := by
  funext l
  rw [Pi.add_apply]
  by_cases h : l = j <;> simp [axis, τ, Pi.single_apply, h]

variable [Fintype ι]

theorem axis_pull (n : ℕ) (z y : (pow ι).K) (j : ι) :
    (pair (n • Map.id) (.const y)).pull (axis z j).hom = P (n • Map.id) (.const (y j)) := by
  rw [pair_pull, Map.const_comp, Map.nsmul_comp, Map.id_comp, pair,
    Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · rw [(Map.Additive.proj j).comp_nsmul, axis, Map.proj_pi, ite_eq_left rfl, Map.comp_const,
      Map.proj_apply]
  · intro l _ h
    rw [(Map.Additive.proj l).comp_nsmul, axis, Map.proj_pi, ite_eq_right h, ← Map.const_nsmul,
      Map.comp_const, P_const]

theorem NI_pair [NeZero n] [CurveRR] [Basic] [Curve.CoordAPI] [Curve.CubeAPI]
    [Curve.ThetaAPI] {y x : (pow ι).K} (hne : y ≠ x) :
    NI (τ (n := n)) (pair (n • Map.id) (.const y) - pair (n • Map.id) (.const x)) := by
  obtain ⟨j,hj⟩ : ∃ j, y j ≠ x j := Function.ne_iff.mp hne
  intro f hf hi
  funext z
  have hp := Γ'.pull hf (axis z j)
  rw [Line.sub_pull, axis_pull, axis_pull] at hp
  have h0 : (fun u => f (axis z j u)) = 0 := NI_P hj _ hp (by
    intro u i
    dsimp only
    rw [axis_add, hi])
  simpa only [axis_self, Pi.zero_apply] using congrFun h0 (z j)

end DeckProof

open DeckProof

public theorem deckProof [CurveRR] [Basic] [Curve.CoordAPI] [Curve.CubeAPI] [Curve.ThetaAPI] :
    Deck where
  curve n _ _ := by
    have he (p : Tors.grid n) :
        Nonempty ((P (n • Map.id) (.const ((-p.val).pt))).Iso 0) := by
      apply Pic.cl_eq.mp
      rw [cl_P_nsmul_left, ← cl_P_nsmul_right, ← Map.const_nsmul, map_neg, smul_neg,
        killed, neg_zero, Map.const_zero, P_zero_right]
    let e := fun p => (he p).some
    refine ⟨e, matrix (fun i => i.val.pt) e ?_ ?_ ?_⟩
    · exact fun i j => map_add Tors.pt i.val j.val
    · intro p i
      rw [P_pull, stabilize (killed i), Map.const_comp]
    · intro p q h
      exact NI_P (M.pt_injective.ne (neg_injective.ne (Subtype.val_injective.ne h)))
  pow {ι} _ _ {L} h n _ _ := by
    obtain ⟨u,hu⟩ := Form.repr_tors h
    rw [mat_zero, zero_add, ← Pic.cl_eq] at hu
    let t (j : ι) := Tors.lift n (u j)
    let y (p : ι → Tors.grid n) := (pow ι).pt (fun j => t j + (p j).val)
    have inj : Function.Injective y := by
      intro p q e
      have e' := (pow ι).pt_injective e
      exact funext fun j => Subtype.ext (add_left_cancel (congrFun e' j))
    have he (p : ι → Tors.grid n) :
        Nonempty ((pair (n • Map.id) (.const (y p))).Iso L) := by
      have hy : n • y p = (pow ι).pt u := by
        funext j
        change n • (t j + (p j).val).pt = (u j).pt
        rw [← map_nsmul, smul_add, Tors.mem_grid.mp (p j).property, add_zero]
        exact congrArg Tors.pt (Tors.nsmul_lift (NeZero.ne n) _)
      apply Pic.cl_eq.mp
      rw [hu, cl_pair_nsmul_left, ← cl_pair_nsmul_right, ← Map.const_nsmul, hy]
    let e := fun p => (he p).some
    refine ⟨t, e, matrix τ e τ_add ?_ ?_⟩
    · intro p i
      rw [pair_pull, stabilize (τ_killed i), Map.const_comp]
    · exact fun _ _ hp => NI_pair (inj.ne hp)

end OAI.NumberTheory.BSD.C11.AuxGeom
