module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Ratio.Turn.Cove
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.HolPlane
public import Mathlib.NumberTheory.Real.Irrational

/-!
# A plane with two periods
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Ratio.Turn
open Plate Plate.ExtQ Plate.Rzn TensorProduct Filter Module P6.Higher
open scoped Topology

/-- A holomorphic period column with ratio it. -/
structure Fork (t : ℝ) extends Rzn.Obj where
  hol : HolPlane X
  b : Basis (Fin 2) ℚ V
  v : ℂ ⊗[ℚ] V
  d : v ∈ X.D
  f : v ∈ X.F 1
  ne : (b.baseChange ℂ).repr v 0 ≠ 0
  ratio : (b.baseChange ℂ).repr v 1 =
    Complex.I * t * (b.baseChange ℂ).repr v 0
  real : X.RealGood
  action : ∃ G, X.Acts G ∧ qbarConj ∈ G ∧ (G : Set (GalAbs ℚ)) ∈ 𝓝 1

namespace Fork

variable {t s : ℝ} (A : Fork t) (B : Fork s)

abbrev cb := A.b.baseChange ℂ

def r (g : GalAbs ℚ) : Square ℚ_[2] :=
  LinearMap.toMatrix (A.b.baseChange ℚ_[2]) (A.b.baseChange ℚ_[2]) (A.X.ρ g)

theorem project {x} (hx : x ∈ A.X.F 1) :
    A.cb.repr x 1 = Complex.I * t * A.cb.repr x 0 := by
  have vn : A.v ≠ 0 := fun h => A.ne (by simp [h])
  rw [←A.hol.span_hol A.f vn] at hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
  simp [cb, A.ratio]; ring

theorem base (k : Type) [Field k] [CharZero k] (f : A.V →ₗ[ℚ] B.V) (i j : Fin 2) :
    LinearMap.toMatrix (A.b.baseChange k) (B.b.baseChange k) (f.baseChange k) i j =
      LinearMap.toMatrix A.b B.b f i j := by
  simp [LinearMap.toMatrix_apply, Basis.baseChange_repr_tmul, Rat.smul_def]

theorem matrix (g) :
    LinearMap.toMatrix A.cb A.cb (A.X.rhoC g) = (A.r g).map dy := by
  have ch (x) (i) : A.cb.repr (changeV dy x) i =
      dy ((A.b.baseChange ℚ_[2]).repr x i) := by
    induction x with
    | add _ _ ih jh => simp [ih, jh]
    | tmul a x => simp [cb, Basis.baseChange_repr_tmul, Rat.smul_def]
  ext i j
  rw [Matrix.map_apply, r, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
    ←ch, ←rhoC_changeV]
  simp [cb]

/-- Reading a coordinate for the orbit. -/
theorem see_coordinate (i) :
    See (A.cb.repr A.v i) (fun g =>
      dy (A.r g i 0)* A.cb.repr A.v 0 + dy (A.r g i 1)* A.cb.repr A.v 1) := by
  rw [show A.cb.repr A.v i = _ from repr_row _ _ _]
  refine (see A.hol.eligible _ A.d).congr (Eventually.of_forall (fun g => ?_))
  dsimp only
  rw [←repr_row, ← (A.X.rhoC g).toMatrix_mulVec_repr A.cb, A.matrix]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem one : A.r 1 = 1 := by rw [r, A.X.one, LinearMap.toMatrix_one]

theorem maps {g k} (eq : A.X.ρ (g*k) = A.X.ρ g * A.X.ρ k) :
    A.r (g*k) = A.r g * A.r k := by
  rw [r, eq, LinearMap.toMatrix_mul]; rfl

theorem mul : ∀ᶠ z in 𝓝 ((1, 1) : GalAbs ℚ × GalAbs ℚ),
    A.r (z.1*z.2) = A.r z.1 * A.r z.2 := A.X.mul.mono (fun _ => A.maps)

theorem cont : ContinuousAt A.r 1 := by
  suffices ∀ i j, ContinuousAt (fun g => A.r g i j) 1 from
    continuousAt_pi.mpr (fun i => continuousAt_pi.mpr (this i))
  intro i j
  simp only [r, LinearMap.toMatrix_apply]
  exact A.X.cont _ ((A.b.baseChange ℚ_[2]).coord i)

theorem det : ∀ᶠ g in 𝓝 1, dy (A.r g).det = (cycC g)⁻¹ := by
  filter_upwards [A.hol.det] with g h
  rw [dy.map_det, ←h, ←LinearMap.det_toMatrix A.cb, A.matrix]
  rfl

theorem crosses (a b : Fin 2) (ne : a ≠ b) :
    ¬ ∀ᶠ g in 𝓝 1, A.r g a b = 0 := by
  intro e
  apply no_line (m := 0) A.hol.eligible (by simpa [target] using A.hol.weight)
    (A.b b) (A.b.ne_zero _)
  filter_upwards [e] with g h
  rw [show emb ℂ (A.b b) = A.cb b by simp [cb]; rfl]
  rw [Submodule.mem_span_singleton]
  refine ⟨dy (A.r g b b), A.cb.ext_elem fun i => ?_⟩
  rw [←LinearMap.toMatrix_apply, A.matrix, Matrix.map_apply, map_smul]
  have : i = a ∨ i = b := by omega
  rcases this with rfl|rfl <;> simp [h, ne]

private theorem terms (f : A.V →ₗ[ℚ] B.V)
    (x : ℝ) (irr : Irrational (x*s))
    (y) (h : f.baseChange ℂ y ∈ B.X.F 1)
    (hy : A.cb.repr y 0 ≠ 0)
    (ratio : A.cb.repr y 1 = Complex.I * x * A.cb.repr y 0) :
    let M := LinearMap.toMatrix A.b B.b f
    M 0 1 = 0 ∧ M 1 0 = 0 ∧ (M 1 1 : ℝ) * x = s * M 0 0 := by
  intro M
  have p := B.project h
  rw [← LinearMap.toMatrix_mulVec_repr A.cb] at p
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ratio] at p
  simp only [cb, base] at p
  have step : (M 1 0 : ℂ) + M 1 1 * (Complex.I * x) =
      Complex.I * s * (M 0 0 + M 0 1 * (Complex.I * x)) := by
    apply mul_right_cancel₀ hy
    unfold M
    unfold cb
    linear_combination p
  have re := congrArg Complex.re step
  have im := congrArg Complex.im step
  simp at re im
  have z : M 0 1 = 0 := by
    by_contra nz
    apply irr.ne_rat (-M 1 0 / M 0 1)
    rw [Rat.cast_div, Rat.cast_neg, eq_div_iff (by exact_mod_cast nz)]
    linear_combination re
  simp [z] at re
  exact ⟨z, re, im⟩

private theorem shape (irr : Irrational (t*t)) :
    ∃ z : ℚ_[2], A.r qbarConj = z • diag := by
  obtain ⟨c, hc⟩ := A.real
  let M := LinearMap.toMatrix A.b A.b c
  have he (i) : A.cb.repr (changeV (starRingEnd ℂ) A.v) i =
      starRingEnd ℂ (A.cb.repr A.v i) := by
    rw [cb, repr_row, row_changeV, repr_row]
  obtain ⟨ha, hb, hd⟩ := A.terms A c (-t) (by rw [neg_mul]; exact irr.neg)
    _ (hc.filtration 1 A.f)
    (by rw [he, map_ne_zero_iff _ (RingHom.injective _)]; exact A.ne)
    (by simp only [he, cb, A.ratio, map_mul]; simp)
  have dd : LinearMap.toMatrix A.b A.b c 1 1 = - LinearMap.toMatrix A.b A.b c 0 0 := by
    rw [mul_neg, neg_eq_iff_eq_neg, mul_comm t, ←neg_mul] at hd
    have := mul_right_cancel₀ (left_ne_zero_of_mul irr.ne_zero) hd
    exact_mod_cast this
  refine ⟨M 0 0, ?_⟩
  ext i j
  rw [r, ←hc.gal, base]
  fin_cases i <;> fin_cases j <;> simp [diag, M, ha, hb, dd]

theorem turn (irr : Irrational (t*t)) :
    ∀ᶠ g in 𝓝 1, A.r (qbarConj*g*qbarConj⁻¹) = diag*A.r g*diag := by
  obtain ⟨G, act, hc, op⟩ := A.action
  obtain ⟨z, e⟩ := A.shape irr
  have dd : diag*diag=1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diag]
  filter_upwards [op] with g hg
  have hi : A.r qbarConj * A.r qbarConj⁻¹ = 1 := by
    rw [←A.maps (act hc (G.inv_mem hc)), mul_inv_cancel, A.one]
  have calc' : A.r qbarConj * A.r g = diag*A.r g*diag*A.r qbarConj := by
    rw [e, smul_mul_assoc, mul_smul_comm, mul_assoc (_*_ ) diag diag, dd, mul_one]
  rw [A.maps (act (G.mul_mem hc hg) (G.inv_mem hc)), A.maps (act hc hg), calc']
  rw [mul_assoc, hi, mul_one]

private theorem entries (same : Prop) (eq : same → t = s)
    (irr : Irrational (t*s)) (div : ¬same → Irrational (t/s))
    (f : A.V →ₗ[ℚ] B.V) (h : f.baseChange ℂ A.v ∈ B.X.F 1) :
    let M := LinearMap.toMatrix A.cb B.cb (f.baseChange ℂ)
    M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = M 0 0 ∧ (¬same → M 0 0 = 0) := by
  let D := LinearMap.toMatrix A.b B.b f
  obtain ⟨ha, hb, hc⟩ := A.terms B f t irr A.v h A.ne A.ratio
  change (D 1 1 : ℝ) * t = s * (D 0 0 : ℝ) at hc
  simp only [cb, base, ha, hb, Rat.cast_zero, true_and]
  have ns := right_ne_zero_of_mul irr.ne_zero
  by_cases e : same
  · have : D 1 1 = D 0 0 := by
      rw [eq e, mul_comm s] at hc
      exact_mod_cast mul_right_cancel₀ ns hc
    exact ⟨congrArg _ this, fun h => (h e).elim⟩
  · have z : D 1 1 = 0 := by
      by_contra nz
      apply (div e).ne_rat (D 0 0 / D 1 1)
      rw [Rat.cast_div, div_eq_div_iff ns (by exact_mod_cast nz)]
      linear_combination hc
    simp [z, ns] at hc
    simp [show LinearMap.toMatrix A.b B.b f = D from rfl, z, hc]

theorem apart (same : Prop) (eq : same → t = s)
    (irr : Irrational (t*s)) (div : ¬same → Irrational (t/s))
    (p : Square ℚ_[2]) (h : ∀ᶠ g in 𝓝 1, p * A.r g = B.r g * p) :
    p = 0 ∨ (same ∧ ∃ c : ℚ_[2], p = c • (1 : Square ℚ_[2])) := by
  let S : Submodule ℂ (Square ℂ) := {
    carrier := {M | M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = M 0 0 ∧ (¬same → M 0 0 = 0)}
    zero_mem' := by simp
    add_mem' := by simp +contextual
    smul_mem' := by simp +contextual }
  obtain ⟨f, hf⟩ := (LinearMap.toMatrix A.cb B.cb).surjective (p.map dy)
  have inv : ∀ᶠ g in 𝓝 1, ∀ x, f (A.X.rhoC g x) = B.X.rhoC g (f x) := by
    filter_upwards [h] with g hg
    have : f ∘ₗ A.X.rhoC g = B.X.rhoC g ∘ₗ f := by
      apply (LinearMap.toMatrix A.cb B.cb).injective
      rw [LinearMap.toMatrix_comp _ A.cb, LinearMap.toMatrix_comp _ B.cb,
        hf, A.matrix, B.matrix, ←Matrix.map_mul, ←Matrix.map_mul, hg]
    exact DFunLike.congr_fun this
  have z : p.map dy ∈ S := by
    rw [←hf]
    change f ∈ S.comap (LinearMap.toMatrix A.cb B.cb).toLinearMap
    refine Submodule.span_le.mpr ?_ (A.hol.span B.hol f inv)
    rintro _ ⟨a, rfl, ha⟩
    exact A.entries B same eq irr div a (ha _ A.f)
  simp [S] at z
  have sc : p = p 0 0 • (1 : Square ℚ_[2]) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [z.1, z.2.1, dy.injective z.2.2.1]
  by_cases e : same
  · exact Or.inr ⟨e, _, sc⟩
  · exact Or.inl (by simpa [z.2.2.2 e] using sc)

/-- Joint independence via open-image shear travel. -/
theorem independent {ι : Type} [Finite ι] (t : ι → ℝ) (A : ∀ i, Fork (t i))
    (prod : ∀ i j, Irrational (t i * t j))
    (div : Pairwise fun i j => Irrational (t i / t j)) :
    AlgebraicIndependent alg (fun i => (t i : ℂ)) := by
  let r g (i : ι) := (A i).r g
  have h : Cove r := {
    one := funext fun i => (A i).one
    mul := (eventually_all.mpr (fun i => (A i).mul)).mono fun _ h => funext h
    cont := continuousAt_pi.mpr fun i => (A i).cont
    det := by
      filter_upwards [eventually_all.mpr (fun i => (A i).det)] with g d i j
      exact dy.injective ((d i).trans (d j).symm)
    turn := (eventually_all.mpr (fun i => (A i).turn (prod i i))).mono fun _ h => funext h
    crosses i := (A i).crosses
    apart i j := (A i).apart (A j) (i=j) (congrArg t) (prod i j) (fun ne => div ne) }
  exact h.independent fun i =>
    ⟨_, _, (A i).ne, (A i).ratio, (A i).see_coordinate 0, (A i).see_coordinate 1⟩

end Fork

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Ratio.Turn
