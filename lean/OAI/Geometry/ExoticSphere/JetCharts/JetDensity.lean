import OAI.Geometry.ExoticSphere.JetCharts.TraceIdentities
import OAI.RepresentationTheory.JetSplitting

/-!
Conjugation by a nonconstant diagonal holonomy produces root subgroups to arbitrary jet order.
Regular coordinates are tested on finite truncations.
-/

/-! Root subgroup extraction via a multiplicative path. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace JetCharts

open OAI.RepresentationTheory.Algebraic OAI.RepresentationTheory.Algebraic.GL2
  OAI.RepresentationTheory.Graded.GL2Jet PowerSeries

namespace RootSubgroup

variable {V : Type} [AddCommGroup V] [Module ℂ V]

lemma shift {f : ℂˣ → V} (hf : IsPolynomial puncturedLine f) (i j : ℤ) :
    integrate (laurent i) f =
      integrate (laurent j) (fun z => z.val ^ (j-i) • f z) := by
  refine IsPolynomial.induction_span puncturedLine_span hf ?_ ?_ ?_
  · change integrate _ (0 : ℂˣ → V) = _
    simp
    exact (map_zero (integrate (V := V) _)).symm
  · intro x y hx hy
    simp only [map_add_fun, hx, hy, smul_add]
  · intro k v
    simp only [smul_smul, ← zpow_add₀ (Units.ne_zero _), integrate_gen, laurent_zpow]
    simp only [show j-i+k = j ↔ k = i by omega]

lemma punct_at_one {f : ℂˣ → V} (hf : IsPolynomial puncturedLine f)
    (h : ∀ z, z ≠ 1 → f z = 0) : f 1 = 0 := by
  obtain ⟨s, hs⟩ := puncturedLine_sum hf
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset s
  have k := hs (insert n s) (Finset.subset_insert ..) 1
  rw [Finset.sum_insert hn, hs s (by rfl), add_eq_right] at k
  rw [←hs s (by rfl)]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [shift hf i n]
  have e : (fun z => z.val ^ (n-i) • f z) = f := by
    funext z
    by_cases hz : z = 1
    · subst z; simp
    rw [h z hz, smul_zero]
  rw [e]
  simpa using k

def D (r : Series) : MatrixSeries := !![r, 0;0, 1]

def E (r : Series) : MatrixSeries := !![1, 0;0, r]

lemma mul (r : Series) : E r * D r = r • 1 := by
  unfold E D
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

def mat (y : InvertibleSeries) (r : Series) : MatrixSeries := D r * Ad y (matrixUnit 0 0) * E r

lemma mat_regular {r : ℂˣ → Series} (hr : RegularSeries puncturedLine r) (y : InvertibleSeries) :
    RegularMatrixSeries puncturedLine (fun z => mat y (r z)) := by
  have d : RegularMatrixSeries puncturedLine (fun z => D (r z)) := by
    refine RegularMatrixSeries.mk (fun i j => ?_)
    fin_cases i <;> fin_cases j
    exact hr
    exact RegularSeries.const 0
    exact RegularSeries.const 0
    exact RegularSeries.const 1
  refine (d.mul (RegularMatrixSeries.const _)).mul (RegularMatrixSeries.mk (fun i j => ?_))
  fin_cases i <;> fin_cases j
  exact RegularSeries.const 1
  exact RegularSeries.const 0
  exact RegularSeries.const 0
  exact hr

lemma mat_zero (y : InvertibleSeries) : mat y 0 = Ad y (matrixUnit 0 0) 1 0 • matrixUnit 1 0 := by
  have d : D 0 = matrixUnit 1 1 := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [D, matrixUnit]
  have k : E 0 = matrixUnit 0 0 := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [E, matrixUnit]
  rw [mat, d, k, strip_boxes]

lemma mat_sq (y : InvertibleSeries) (r : Series) : mat y r * mat y r = r • mat y r := by
  have f : (matrixUnit 0 0 : MatrixSeries) * matrixUnit 0 0 = matrixUnit 0 0 := by simp [matrixUnit]
  unfold mat
  simp only [mul_assoc]
  rw [←mul_assoc (E r), mul, smul_mul_assoc, one_mul, mul_smul_comm,
    ←mul_assoc (Ad y _), ←map_mul, f, mul_smul_comm]

def germ (y : InvertibleSeries) (u : T) : InvertibleSeries where
  val := 1 + mat y (u.val - 1)
  inv := 1 - u.inv • mat y (u.val - 1)
  val_inv := by
    rw [mul_sub, mul_one, mul_smul_comm, add_mul, one_mul, mat_sq]
    rw [sub_smul, one_smul, add_sub_cancel, smul_smul, u.inv_val, one_smul, add_sub_cancel_right]
  inv_val := by
    rw [sub_mul, one_mul, smul_mul_assoc, mul_add, mul_one, mat_sq]
    rw [sub_smul, one_smul, add_sub_cancel, smul_smul, u.inv_val, one_smul, add_sub_cancel_right]

lemma germ_one (y : InvertibleSeries) : germ y 1 = lowerShear (Ad y (matrixUnit 0 0) 1 0) := by
  apply Units.ext
  change 1 + mat y (1-1) = _
  rw [sub_self, mat_zero, lowerShear_val]

lemma germ_conj (y : InvertibleSeries) (u r : T) (h : u.val - 1 = r.val) :
    germ y u = diagFirst r * (y * diagFirst u * y⁻¹) * (diagFirst r)⁻¹ := by
  have e : (diagFirst u).val = 1 + r.val • (matrixUnit 0 0) := by
    rw [pinch_box, ←h, ←flag_box, one_smul]
    abel
  apply Units.ext
  change 1 + mat y (u.val - 1) = Ad (diagFirst r) (Ad y (diagFirst u).val)
  rw [e, map_add, map_one, map_smul, map_add, map_one, map_smul, h, mat, Ad_apply (diagFirst r)]
  have a : D r.val = (diagFirst r).val := (pinch_box r).symm
  have b : E r.val = r.val • (diagFirst r).inv := calc
    _ = E r.val * D r.val * (diagFirst r).inv := by
      rw [a, mul_assoc, (diagFirst r).val_inv, mul_one]
    _ = _ := by rw [mul,smul_mul_assoc,one_mul]
  rw [a, b, mul_smul_comm]

lemma reg (y : InvertibleSeries) :
    IsRegular puncturedLine proj (fun z => germ y (torConstantUnit z)) := by
  have a := mat_regular ((tor_val.comp reg_torConstantUnit).sub (.const 1)) y
  exact reg_full ((RegularMatrixSeries.const _).add a)
    ((RegularMatrixSeries.const _).sub (RegularMatrixSeries.smul (tor_inv.comp reg_torConstantUnit) a)).to_constantCoeff

lemma seed (H : Subgroup InvertibleSeries)
    (closed : ∀ k, IsRegular puncturedLine proj k → (∀ z, z ≠ 1 → k z ∈ H) → k 1 ∈ H)
    (diag : ∀ z, diagFirst (torConstantUnit z) ∈ H)
    {y : InvertibleSeries} (hy : y ∈ H) :
    lowerShear (Ad y (matrixUnit 0 0) 1 0) ∈ H := by
  rw [←germ_one, ←map_one torConstantUnit]
  refine closed _ (reg y) (fun z h => ?_)
  let r := Units.mk0 (z.val - 1) (sub_ne_zero.mpr (fun e => h (Units.ext e)))
  have e : (torConstantUnit z).val - 1 = (torConstantUnit r).val := by
    change C z.val - 1 = C (z.val - 1)
    rw [map_sub, map_one]
  rw [germ_conj _ _ _ e]
  exact H.mul_mem (H.mul_mem (diag _) (H.mul_mem (H.mul_mem hy (diag _))
    (H.inv_mem hy))) (H.inv_mem (diag _))

end RootSubgroup
end JetCharts

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace JetCharts
open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Algebraic
  OAI.RepresentationTheory.Algebraic.GL2 OAI.RepresentationTheory.Graded
  OAI.RepresentationTheory.Graded.GL2Jet

namespace ContractingTranslations

variable {N : Type} [Group N] (S : DilationGroup N)

def step (x : N) : Module.End ℂ S.O := S.regular.right x - LinearMap.id

private lemma nil_hom {x : N} (hx : S.dilate 0 x = 1) (n k : ℕ) (f : S.O)
    (hf : f ∈ S.levels.component (loopDegree k)) (hk : k < n) :
    (ContractingTranslations.step S x ^ n) f = 0 := by
  induction n generalizing k f with
  | zero => omega
  | succ n ih =>
    obtain ⟨ι, I, c, d, h, t⟩ := S.cop hf
    have g : ContractingTranslations.step S x f = ∑ i, (ev x (c i) - ev 1 (c i)) • d i := by
      simp only [sub_smul, Finset.sum_sub_distrib, h.counit_l]
      change S.regular.right x f - f = _
      exact congrArg (· - f) (h.right_orbitExpansion S.regular x)
    rw [pow_succ, Module.End.mul_apply, g, map_sum]
    apply Finset.sum_eq_zero
    intro i _
    obtain ⟨a, b, e, u, v, -⟩ := t i
    rw [map_smul]
    by_cases ha : a = 0

    · rw [ha, Nat.cast_zero, loop_zero] at u
      have z : ev 1 (c i) = ev x (c i) := by
        have p := S.levels.mem_component.mp u
        rw [S.proj_zero] at p
        rw [←hx]
        exact congrArg (ev x) p
      rw [z, sub_self, zero_smul]
    · rw [ih _ _ v (by omega), smul_zero]

lemma nil_step {x : N} (hx : S.dilate 0 x = 1) (f : S.O) :
    ∃ n : ℕ, (ContractingTranslations.step S x ^ n) f = 0 := by
  induction f using S.induction with
  | add f g h h' =>
    obtain ⟨m, hm⟩ := h
    obtain ⟨n, hn⟩ := h'
    exact ⟨m+n, by
      rw [map_add, pow_add]
      nth_rw 1 [pow_mul_comm]
      rw [Module.End.mul_apply, hm, map_zero, zero_add, Module.End.mul_apply, hn, map_zero]⟩
  | loop n f h => exact ⟨n+1,nil_hom S hx _ _ _ h (by omega)⟩

end ContractingTranslations

variable {V : Type} [AddCommGroup V] [Module ℂ V]

lemma eq_zero_of_eigenvalue_ne_one {N : Type} [Group N] (S : DilationGroup N) {x : N} (hx : S.dilate 0 x = 1)
    {ρ : RationalRep S.O V} {v : V} {z : ℂ} (hz : z ≠ 1) (hv : ρ x v = z • v) :
    v = 0 := by
  apply dual_ext
  intro l
  let f : S.O := ⟨_, IsPolynomial.scalar.mp ((ρ.poly v).map l)⟩
  obtain ⟨n, hn⟩ := ContractingTranslations.nil_step S hx f

  have k : S.regular.right x f = z • f := ev_ext fun g => by
    rw [map_smul]
    change l (ρ (g*x) v) = _
    rw [ρ.mul, hv, map_smul, map_smul]
    rfl
  have k' : ContractingTranslations.step S x f = (z-1) • f := by
    rw [sub_smul, one_smul, ←k]
    rfl
  have w (m : ℕ) : (ContractingTranslations.step S x ^ m) f = (z-1)^m • f := by
    induction m with
    | zero => rw [pow_zero,pow_zero,one_smul]; rfl
    | succ m ih => rw [pow_succ,Module.End.mul_apply,k',map_smul,ih,smul_smul,pow_succ']
  rw [w] at hn
  have h := (smul_eq_zero.mp hn).resolve_left (pow_ne_zero n (sub_ne_zero.mpr hz))
  rw [map_zero, ←ρ.one v]
  exact (congrArg (ev 1) h).trans (map_zero _)

lemma constant_invariantHomogeneous (ρ : RationalRep tor V) (t : T)
    (h : ∀ n : ℤ, n ≠ 0 → (torBase t).val ^ n ≠ 1)
    {v : V} (hv : ρ t v = v) (z : ℂˣ) :
    ρ (torConstantUnit z) v = v := by
  let σ : RationalRep puncturedLine V := ρ.along torConstantUnit reg_torConstantUnit
  obtain ⟨s, e⟩ := σ.sum_weightProj v
  change σ z v = v
  rw [←e, map_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [σ.weightProj_mem n v z]
  by_cases hn : n = 0
  · rw [hn, zpow_zero, one_smul]
  suffices σ.weightProj n v = 0 by rw [this,smul_zero]
  have c : σ.Intertwines σ (ρ t⁻¹) := fun a w => by
    change ρ t⁻¹ (ρ (torConstantUnit a) w) = ρ (torConstantUnit a) (ρ t⁻¹ w)
    rw [←ρ.mul, mul_comm, ρ.mul]
  have i : ρ t⁻¹ v = v := by
    calc
      _ = ρ t⁻¹ (ρ t v) := by rw [hv]
      _ = _ := by rw [←ρ.mul,inv_mul_cancel,ρ.one]
  have k : ρ t⁻¹ (σ.weightProj n v) = σ.weightProj n v := by
    change _ = σ.project (laurent n) v
    exact (c.project _ _).trans (by rw [i])
  refine eq_zero_of_eigenvalue_ne_one torDilationGroup (ρ := ρ) (x := torConstantUnit (torBase t) * t⁻¹) ?_ (h n hn) ?_
  · change torDilate 0 _ = _
    simp
  · rw [ρ.mul, k]
    exact σ.weightProj_mem n v (torBase t)

end JetCharts

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace JetCharts

open OAI.RepresentationTheory.Algebraic OAI.RepresentationTheory.Algebraic.GL2
  OAI.RepresentationTheory.Graded.GL2Jet PowerSeries

variable {V : Type} [AddCommGroup V] [Module ℂ V]

namespace JetDensity

private lemma c_div (j : Series) (hz : _root_.PowerSeries.constantCoeff j = 0)
    (h : _root_.PowerSeries.coeff 1 j ≠ 0)
    (u : Series) (hu : IsUnit u) (a : Series) :
    ∃ (c : ℂ) (b : Series), a = C c * u + j * b := by
  obtain ⟨c, hc⟩ :=
    show _root_.PowerSeries.constantCoeff u ∣ _root_.PowerSeries.constantCoeff a from (hu.map _).dvd
  have d : X ∣ a - C c * u := by
    rw [X_dvd_iff, map_sub, map_mul, hc, constantCoeff_C, mul_comm, sub_self]
  obtain ⟨k, rfl⟩ := X_dvd_iff.mpr hz
  have w : IsUnit k := by
    rw [_root_.PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
    simpa [coeff_one_mul] using h
  obtain ⟨e, de⟩ := d
  obtain ⟨b, rfl⟩ := show k ∣ e from w.dvd
  exact ⟨c, b, by rw [mul_assoc, ←de]; ring⟩

lemma approx (H : Subgroup InvertibleSeries) (diag : ∀ z, diagFirst (torConstantUnit z) ∈ H)
    (t : T) (ht : diagFirst t ∈ H) (h : _root_.PowerSeries.coeff 1 t.val ≠ 0)
    (u : Series) (hu : IsUnit u) (seed : lowerShear u ∈ H)
    (n : ℕ) (a : Series) :
    ∃ b, lowerShear b ∈ H ∧ X ^ n ∣ a - b := by
  have add {x y} (hx : lowerShear x ∈ H) (hy : lowerShear y ∈ H) : lowerShear (x+y) ∈ H := by
    rw [lowerShear_add]; exact H.mul_mem hx hy
  have mul {s : T} {x} (hs : diagFirst s ∈ H) (hx : lowerShear x ∈ H) :
      lowerShear (s.val*x) ∈ H := by
    rw [lowerShear_shift, map_inv, inv_inv]
    exact H.mul_mem (H.mul_mem (H.inv_mem hs) hx) hs
  have const {x} (c : ℂ) (hx : lowerShear x ∈ H) : lowerShear (C c * x) ∈ H := by
    by_cases hc : c = 0
    · rw [hc, map_zero, zero_mul, lowerShear_zero]; exact H.one_mem
    exact mul (s := torConstantUnit (Units.mk0 c hc)) (x := x) (diag (Units.mk0 c hc)) hx
  let j := t.val + C (-_root_.PowerSeries.constantCoeff t.val)
  have jz : constantCoeff j = 0 := by simp [j]
  have jh : coeff 1 j ≠ 0 := by
    unfold j
    rwa [map_add, coeff_C, ite_eq_right (by decide), add_zero]
  induction n generalizing a with
  | zero => exact ⟨u,seed,by simp⟩
  | succ n ih =>
    obtain ⟨c, b, rfl⟩ := c_div j jz jh u hu a

    obtain ⟨d, hd, e⟩ := ih b
    refine ⟨C c * u + j * d, add (const c seed) ?_, ?_⟩
    · unfold j; rw [add_mul]; exact add (mul ht hd) (const _ hd)
    rw [add_sub_add_left_eq_sub, ←mul_sub, pow_succ']
    exact mul_dvd_mul (X_dvd_iff.mpr jz) e

def FiniteOrder {W : Type} (f : Series → W) : Prop :=
  ∃ n : ℕ, ∀ a b : Series, X ^ n ∣ a - b → f a = f b

lemma combine {B D E : Type} {f : Series → B} {g : Series → D}
    (hf : FiniteOrder f) (hg : FiniteOrder g) (k : B → D → E) :
    FiniteOrder (fun a => k (f a) (g a)) := by
  obtain ⟨n, hn⟩ := hf
  obtain ⟨m, hm⟩ := hg
  refine ⟨max n m, fun a b h => ?_⟩
  dsimp only
  rw [hn a b ((pow_dvd_pow _ (le_max_left n m)).trans h),
      hm a b ((pow_dvd_pow _ (le_max_right n m)).trans h)]

def truncationCoordinates : CoordinateRing Series where
  carrier := {f | FiniteOrder f}
  mul_mem' hf hg := combine hf hg (·*·)
  add_mem' hf hg := combine hf hg (·+·)
  algebraMap_mem' _ := ⟨0, fun _ _ _ => rfl⟩

lemma ser : RegularSeries truncationCoordinates (fun x => x) :=
  fun n => IsPolynomial.scalar.mpr ⟨n+1, fun a b h => sub_eq_zero.mp
    ((map_sub (_root_.PowerSeries.coeff n) a b).symm.trans (X_pow_dvd_iff.mp h n (by omega)))⟩

lemma reg : IsRegular truncationCoordinates proj lowerShear := by
  have l :=
    (RegularMatrixSeries.const (1 : MatrixSeries)).add (RegularMatrixSeries.smul ser
        (.const (matrixUnit 1 0)))
  have m :=
    (RegularMatrixSeries.const (1 : MatrixSeries)).add (RegularMatrixSeries.smul ser.neg
        (.const (matrixUnit 1 0)))
  exact reg_full (l.congr (fun _ => (lowerShear_val _).symm))
    (m.congr (g := fun x => (lowerShear x).inv)
      (fun x => (lowerShear_val (-x)).symm)).to_constantCoeff

lemma finiteOrder {f : Series → V} (hf : IsPolynomial truncationCoordinates f) : FiniteOrder f := by
  induction hf with
  | gen hs v =>
    obtain ⟨n, k⟩ := hs
    exact ⟨n, fun a b h => by dsimp only; rw [k a b h]⟩
  | add _ _ x y => exact combine x y (·+·)

def stabilizer (ρ : RationalRep proj V) (v : V) : Subgroup InvertibleSeries where
  carrier := {g | ρ g v = v}
  one_mem' := ρ.one v
  mul_mem' {a b} ha hb := by
    change ρ (a*b) v = _
    rw [ρ.mul, show ρ b v = v from hb]
    exact ha
  inv_mem' {a} ha := by
    change ρ a⁻¹ v = v
    calc
      _ = ρ a⁻¹ (ρ a v) := congrArg _ (show ρ a v = v from ha).symm
      _ = v := by rw [←ρ.mul,inv_mul_cancel,ρ.one]

end JetDensity
open JetDensity

lemma act_of_Ad (ρ : RationalRep proj V) {x y : InvertibleSeries} (h : Ad x = Ad y) (v : V) :
    ρ x v = ρ y v :=
  eq_of_Ad (ρ.poly v) (fun _ _ => DFunLike.congr_fun h _)

lemma jet_density
    (sqrt : ∀ z : Series, IsUnit z → ∃ r : T, r.val ^ 2 = z)
    (t : T)
    (ht : ∀ n : ℤ, n ≠ 0 → (torBase t).val ^ n ≠ 1)
    (ht' : _root_.PowerSeries.coeff 1 t.val ≠ 0)
    (y : InvertibleSeries) (trace : IsUnit (TraceIdentities.tr y))
    (yl : IsUnit (y.val 1 0)) (yr : IsUnit (y.val 0 1))
    (ρ : RationalRep proj V) (v : V)
    (hx : ρ (diagFirst t) v = v) (hy : ρ y v = v) :
    v ∈ ρ.invariants := by
  let H := JetDensity.stabilizer ρ v
  have diag (z) : diagFirst (torConstantUnit z) ∈ H :=
    constant_invariantHomogeneous (ρ.along diagFirst reg_pinch) t ht hx z
  change y ∈ H at hy
  obtain ⟨z, hz, u⟩ := pole_unit H hy yl trace
  have seed : lowerShear (Ad z (matrixUnit 0 0) 1 0) ∈ H := by
    refine RootSubgroup.seed H ?_ diag hz
    intro k hk h
    have f : IsPolynomial puncturedLine (fun x => ρ (k x) v - v) :=
      ((ρ.poly v).comp hk).sub (IsPolynomial.const _)
    exact sub_eq_zero.mp (RootSubgroup.punct_at_one f (fun x e => sub_eq_zero.mpr (h x e)))

  intro g
  change g ∈ H
  refine Projection.generate H sqrt ?_ ?_ hy yr g
  · intro r
    have e : Ad (Projection.scalar r) = Ad 1 := Ad_smul_coordinateEq r.val rfl
    exact (act_of_Ad ρ e v).trans (ρ.one _)
  · intro a
    obtain ⟨n, hn⟩ := finiteOrder ((ρ.poly v).comp JetDensity.reg)
    obtain ⟨b, hb, h⟩ := approx H diag t hx ht' _ u seed n a
    exact (hn a b h).trans hb

end JetCharts

end

end OAI.Geometry.ExoticSphere
