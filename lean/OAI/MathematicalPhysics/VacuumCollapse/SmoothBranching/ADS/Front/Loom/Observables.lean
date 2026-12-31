module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Loom.APIPathCoil
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsCapSysKernel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsErgoWeight

/-!
# Finite spectral calculus for the packet model

Elementary observations on position and momentum observables (`hod`, `rod`).
Also kernel formulas for commutations and averages. Everything will be
done on finite spectral sums and matrices, so in particular we don't need
a calculus of unbounded operators.

We use `Cab` for (both sides) finite spectral matrices. They are conveniently
presented by sums of rank-one operators.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Loom

set_option autoImplicit false

@[expose] public section
noncomputable section

open RM Micro MeasureTheory
open scoped ComplexConjugate

/-! ## Elementary matrix algebra -/

section
variable {I J K : Type}

/-- Rank-one operator |u><v|. -/
def dyad (u : Arr J) (v : Arr I) : MatOp I J :=
  ⟨fun i j => u i * conj (v j)⟩

theorem dyad_get (u : Arr J) (v : Arr I) (i j) :
    (dyad u v).get i j = u i * conj (v j) := rfl

attribute [irreducible] dyad

theorem dyad_col (u : Arr J) (v : Arr I) (j) :
    (dyad u v).col j = conj (v j) • u := by
  funext i
  rw [MatOp.col_apply, dyad_get]
  exact mul_comm ..

theorem dyad_dag (u : Arr J) (v : Arr I) :
    (dyad u v)† = dyad v u := by
  apply MatOp.ext
  intro i j
  rw [MatOp.dag_get, dyad_get, dyad_get, map_mul, starRingEnd_self_apply, mul_comm]

theorem mul_dyad (A : MatOp J K) (u : Arr J) (v : Arr I) :
    A ⊚ dyad u v = dyad (A u) v := by
  apply MatOp.ext_col
  intro i
  rw [MatOp.mul_col, dyad_col, dyad_col, MatOp.ap_smul]

theorem dyad_mul (u : Arr K) (v : Arr J) (A : MatOp I J) :
    dyad u v ⊚ A = dyad u (A† v) := by
  apply MatOp.dag_injective
  rw [MatOp.dag_mul, dyad_dag, dyad_dag, mul_dyad]

theorem smul_dyad (z : ℂ) (u : Arr J) (v : Arr I) :
    z • dyad u v = dyad (z • u) v := by
  apply MatOp.ext
  intro i j
  rw [MatOp.smul_get, dyad_get, dyad_get]
  exact (mul_assoc ..).symm

theorem dyad_ap (u : Arr J) (v w : Arr I) :
    dyad u v w = pair v w • u := by
  funext i
  rw [MatOp.ap_eq, dyad_dag, dyad_col, pair_smul_left, starRingEnd_self_apply]
  exact mul_comm ..

theorem mat_ap (A : MatOp I J) (u : Arr I) (j) :
    A u j = hsum fun i => A.get j i * u i := by
  rw [MatOp.ap_eq, pair_def]
  simp only [MatOp.col_apply, MatOp.dag_get, starRingEnd_self_apply]

theorem nz_ap {A : MatOp I J} {u : Arr I} {j} (h : A u j ≠ 0) :
    ∃ i, A.get j i ≠ 0 ∧ u i ≠ 0 := by
  by_contra! h'
  apply h
  rw [mat_ap, hsum_eq_sum ∅, Finset.sum_empty]
  intro i _
  by_cases hi : A.get j i = 0
  · rw [hi, zero_mul]
  · rw [h' i hi, mul_zero]

theorem nz_mul {A : MatOp J K} {B : MatOp I J} {k i} (h : (A ⊚ B).get k i ≠ 0) :
    ∃ j, A.get k j ≠ 0 ∧ B.get j i ≠ 0 := by
  rw [MatOp.mul_get] at h
  simpa only [MatOp.col_apply] using nz_ap h

theorem mul_dag_eq_sum [Fintype I] (A : MatOp I J) (B : MatOp I K) :
    A ⊚ B† = ∑ i, dyad (A.col i) (B.col i) := by
  apply MatOp.ext
  intro j k
  rw [MatOp.sum_get, MatOp.mul_get, mat_ap, hsum_eq_sum Finset.univ]
  · simp only [dyad_get, MatOp.col_apply, MatOp.dag_get]
  · exact fun _ hi => (hi (Finset.mem_univ _)).elim

/-- Operators with finitely many nonzero entries. -/
inductive Cab : MatOp I J → Prop
  | rank {u : Arr J} {v : Arr I} : FinSupp u → FinSupp v → Cab (dyad u v)
  | add {A B} : Cab A → Cab B → Cab (A + B)

namespace Cab
variable {A B : MatOp I J}

theorem zero : Cab (0 : MatOp I J) := by
  have e : (0 : MatOp I J) = dyad 0 0 := by
    apply MatOp.ext
    intro i j
    rw [MatOp.zero_get, dyad_get, Pi.zero_apply, zero_mul]
  rw [e]
  exact .rank .zero .zero

theorem smul (h : Cab A) (z : ℂ) : Cab (z • A) := by
  induction h with
  | rank hu hv =>
    rw [smul_dyad]
    exact .rank (hu.smul z) hv
  | add _ _ ha hb => rw [smul_add]; exact .add ha hb

theorem sub (ha : Cab A) (hb : Cab B) : Cab (A - B) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ]
  exact ha.add (hb.smul _)

theorem sum {ι : Type} {F : ι → MatOp I J} {s : Finset ι} (h : ∀ i ∈ s, Cab (F i)) :
    Cab (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | insert _ _ hl ih =>
    rw [Finset.sum_insert hl]
    rw [Finset.forall_mem_insert] at h
    exact h.1.add (ih h.2)

theorem dag (h : Cab A) : Cab A† := by
  induction h with
  | rank hu hv => rw [dyad_dag]; exact .rank hv hu
  | add _ _ ha hb => rw [MatOp.dag_add]; exact ha.add hb

theorem ap (h : Cab A) (u) : FinSupp (A u) := by
  induction h with
  | rank hx _ => rw [dyad_ap]; exact hx.smul _
  | add _ _ ha hb => rw [MatOp.add_ap]; exact ha.add hb

theorem cf (h : Cab A) : A.ColFin :=
  fun i => MatOp.ap_unit A i ▸ h.ap _

theorem rf (h : Cab A) : A.RowFin := h.dag.cf

theorem mul_left (h : Cab A) {Y : MatOp J K} (g : Y.ColFin) : Cab (Y ⊚ A) := by
  induction h with
  | rank hx hy => rw [mul_dyad]; exact .rank (g.ap hx) hy
  | add _ _ ha hb => rw [MatOp.mul_add]; exact ha.add hb

theorem mul_right (h : Cab A) {Y : MatOp K I} (g : Y.RowFin) : Cab (A ⊚ Y) := by
  rw [← MatOp.dag_dag (A ⊚ Y), MatOp.dag_mul]
  exact (h.dag.mul_left g.dag).dag

end Cab

/-- Spectral support condition on both sides. -/
def Deck (s : Set I) (X : MatOp I I) : Prop :=
  ∀ ⦃i j⦄, X.get i j ≠ 0 → i ∈ s ∧ j ∈ s

namespace Deck
variable {s : Set I} {X : MatOp I I}

theorem expansion (h : Deck s X) (hs : s.Finite) :
    X = ∑ k ∈ hs.toFinset ×ˢ hs.toFinset,
      X.get k.1 k.2 • dyad (unit k.1) (unit k.2) := by
  classical
  apply MatOp.ext
  intro i j
  rw [MatOp.sum_get, Finset.sum_eq_single (i, j)]
  · simp [MatOp.smul_get, dyad_get]
  · rintro ⟨a, b⟩ _ hne
    rw [MatOp.smul_get, dyad_get]
    by_cases hi : i = a
    · have hj : j ≠ b := fun hj => hne (Prod.ext hi.symm hj.symm)
      simp [unit_apply, hj]
    · simp [unit_apply, hi]
  · intro hij
    have : X.get i j = 0 := by
      by_contra hne
      exact hij (by simpa using h hne)
    rw [MatOp.smul_get]
    simp [this]

theorem cab (h : Deck s X) (hs : s.Finite) : Cab X := by
  rw [h.expansion hs]
  exact .sum fun _ _ => .smul (.rank (.unit _) (.unit _)) _

theorem lifting_cont {T : Type} [TopologicalSpace T] {f : T → MatOp I I}
    (hf : ∀ t, Deck s (f t)) (hs : s.Finite) (hc : ∀ i j, Continuous (fun t => (f t).get i j))
    (L : MatOp I I →ₗ[ℂ] ℂ) : Continuous (fun t => L (f t)) := by
  have he t := congrArg L ((hf t).expansion hs)
  simp only [map_sum, map_smul] at he
  simp_rw [he]
  exact continuous_finsetSum _ fun k _ => (hc ..).smul continuous_const

theorem lifting_integral {T : Type} [MeasurableSpace T] {μ : Measure T}
    {f : T → MatOp I I} (hf : ∀ t, Deck s (f t)) (hs : s.Finite)
    (hi : ∀ i j, Integrable (fun t => (f t).get i j) μ)
    (hx : Deck s X) (he : ∀ i j, X.get i j = ∫ t, (f t).get i j ∂μ)
    (L : MatOp I I →ₗ[ℂ] ℂ) :
    L X = ∫ t, L (f t) ∂μ := by
  have e t := congrArg L ((hf t).expansion hs)
  simp_rw [e]
  rw [hx.expansion hs]
  simp only [map_sum, map_smul, smul_eq_mul, he]
  rw [integral_finsetSum]
  · simp_rw [integral_mul_const]
  · exact fun k _ => (hi ..).mul_const _

end Deck

end

/-! ## Physical realization -/

abbrev Note := S3.Freq × Unit

/-- Evaluation in physical space. -/
def face (x : S3) : Line →ₗ[ℂ] ℂ where
  toFun v := stoFn v x ()
  map_add' := by intros; rw [map_add]; rfl
  map_smul' := by intros; rw [map_smul]; rfl

theorem face_def (x v) : face x v = stoFn v x () := rfl

attribute [irreducible] face

section
variable [BaseAPI] {u v : Line}

theorem continuous_face (hu : FinSupp u) : Continuous (fun x => face x u) := by
  simp_rw [face_def]
  exact (continuous_apply _).comp (continuous_stoFn (hu.fits _))

theorem face_ext (hu : Fits 1 u) (hv : Fits 1 v)
    (h : ∀ x, face x u = face x v) : u = v := by
  rw [← scoeff_stoFn hu, ← scoeff_stoFn hv]
  congr 1
  funext x i
  cases i
  rw [← face_def, ← face_def, h]

theorem face_parseval (hu : Fits 1 u) :
    wnorm 1 u ^ 2 = ∫ x, ‖face x u‖ ^ 2 ∂area3 := by
  simpa [face_def, scoeff_stoFn hu] using wnorm_scoeff_sq (SRep.to_fn hu).memLp

theorem face_pair (hu : Fits 1 u) (hv : Fits 1 v) :
    pair u v = ∫ x, conj (face x u) * face x v ∂area3 := by
  simpa [face_def, scoeff_stoFn hu, scoeff_stoFn hv, dotProduct] using
    pair_scoeff (SRep.to_fn hu).memLp (SRep.to_fn hv).memLp

theorem face_scalar (hu : FinSupp u) {f : S3 → ℂ} (hf : Continuous f) (x) :
    face x (sscalarOp f u) = f x * face x u := by
  simp only [face_def, ((SRep.to_fn (hu.fits 1)).scalar (memLp_area3 hf)).stoFn_eq
    (hf.smul (continuous_stoFn (hu.fits _)))]
  rfl

theorem face_cf (hu : Fits 1 u) (i : Note) :
    spaceWaves.cf₀ (fun x => face x u) i.1 = u i := by
  simp_rw [face_def]
  exact (spaceWaves.cf_def _ i).symm.trans (congrFun (scoeff_stoFn hu) i)

end

/-! ## Spectral support -/

abbrev notes (s : Set ℝ) : Set Note := {q | slam q.1 ∈ s}

theorem finite_notes [BaseAPI] {s} (hb : BddAbove s) : (notes s).Finite := by
  obtain ⟨R, hR⟩ := hb
  exact (finite_spat_le R).subset fun _ h => hR h

theorem slam_shell {p q : Note} (h : sShell p = sShell q) : slam p.1 = slam q.1 := by
  have e : S3.deg p.1 = S3.deg q.1 := congrArg Prod.fst h
  rw [slam, slam, e]

/-- Spatial spectrum in a set of frequencies. -/
def Tone (s : Set ℝ) (v : Line) : Prop :=
  ∀ ⦃q⦄, v q ≠ 0 → slam q.1 ∈ s

namespace Tone
variable {s s' : Set ℝ} {u v : Line}

theorem fin [BaseAPI] (hu : Tone s u) (hb : BddAbove s) : FinSupp u :=
  show (Function.support u).Finite from (finite_notes hb).subset fun _ h => hu h

theorem mono (hu : Tone s u) (hs : s ⊆ s') : Tone s' u := fun _ h => hs (hu h)

theorem eq_zero (hu : Tone s u) {q} (h : slam q.1 ∉ s) : u q = 0 :=
  not_ne_iff.mp fun hn => h (hu hn)

theorem of_eq_zero (h : ∀ q, slam q.1 ∉ s → u q = 0) : Tone s u :=
  fun q hq => not_not.mp fun hn => hq (h q hn)

theorem zero : Tone s 0 := of_eq_zero fun _ _ => rfl

theorem smul (hu : Tone s u) (c : ℂ) : Tone s (c • u) :=
  of_eq_zero fun _ h => by rw [Pi.smul_apply, hu.eq_zero h, smul_zero]

theorem add (hu : Tone s u) (hv : Tone s v) : Tone s (u + v) :=
  of_eq_zero fun _ h => by rw [Pi.add_apply, hu.eq_zero h, hv.eq_zero h, add_zero]

theorem sub (hu : Tone s u) (hv : Tone s v) : Tone s (u - v) :=
  of_eq_zero fun _ h => by rw [Pi.sub_apply, hu.eq_zero h, hv.eq_zero h, sub_self]

theorem sum {ι : Type} {t : Finset ι} {f : ι → Line} (hf : ∀ i ∈ t, Tone s (f i)) :
    Tone s (∑ i ∈ t, f i) :=
  of_eq_zero fun _ h => by
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun i hi => (hf i hi).eq_zero h

theorem ap (hu : Tone s u) {X : Op}
    (h : ∀ ⦃q p⦄, X.get q p ≠ 0 → slam p.1 ∈ s → slam q.1 ∈ s') : Tone s' (X u) := by
  intro q hq
  obtain ⟨p, hx, hp⟩ := nz_ap hq
  exact h hx (hu hp)

theorem shell (hu : Tone s u) {X : Op}
    (h : ∀ ⦃q p⦄, X.get q p ≠ 0 → sShell q = sShell p) : Tone s (X u) :=
  hu.ap fun _ _ hx hp => (slam_shell (h hx)).symm ▸ hp

end Tone

theorem exists_tone {u : Line} (hu : FinSupp u) : ∃ R, Tone (Set.Iic R) u := by
  obtain ⟨R, h⟩ := (hu.image fun q => slam q.1).bddAbove
  exact ⟨_, fun q hq => h ⟨q, hq, rfl⟩⟩

section
variable {s : Set ℝ} [BaseAPI]

theorem Tone.expansion {u} (hu : Tone s u) (hb : BddAbove s) :
    u = ∑ q ∈ (finite_notes hb).toFinset, u q • unit q := by
  classical
  funext i
  rw [Finset.sum_apply, Finset.sum_eq_single i]
  · rw [Pi.smul_apply, unit_apply, ite_eq_left rfl, smul_eq_mul, mul_one]
  · intro q _ hq
    rw [Pi.smul_apply, unit_apply, ite_eq_right (Ne.symm hq), smul_zero]
  · intro hi
    have : i ∉ notes s := by simpa using hi
    rw [Pi.smul_apply, hu.eq_zero this, zero_smul]

theorem Tone.deriv {f : ℝ → Line} {v t} (hf : ∀ z, Tone s (f z))
    (hv : Tone s v) (hb : BddAbove s) (hd : ∀ q, HasDerivAt (fun z => f z q) (v q) t)
    (L : Line →ₗ[ℂ] ℂ) :
    HasDerivAt (fun z => L (f z)) (L v) t := by
  have e z := congrArg L ((hf z).expansion hb)
  simp_rw [e]
  rw [hv.expansion hb]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact .fun_sum fun q _ => (hd q).mul_const _

end

/-! ## Shifts -/

section
variable [TranslateAPI] {u : Line}

theorem face_rightShift (hu : FinSupp u) (x y : S3) :
    face y (rightShift x u) = face (y * x) u := by
  rw [face_def, face_def, stoFn_rightShift (hu.fits _)]

theorem face_leftShift (hu : FinSupp u) (x y : S3) :
    face y (leftShift x u) = face (x * y) u := by
  rw [face_def, face_def, stoFn_leftShift (hu.fits _)]

theorem deriv_face [BaseAPI] (hu : FinSupp u) (x : S3) (v : V 3) (t : ℝ) :
    HasDerivAt (fun z => face (x * S3.exp (z • v)) u)
      (face (x * S3.exp (t • v)) (rightVel v u)) t := by
  obtain ⟨R, hR⟩ := exists_tone hu
  simp_rw [← face_rightShift hu]
  rw [← face_rightShift ((colFin_rightVel v).ap hu)]
  exact Tone.deriv
    (fun _ => hR.shell (fun _ _ => rightShift_support _))
    ((hR.shell (fun _ _ => rightVel_support v)).shell (fun _ _ => rightShift_support _))
    bddAbove_Iic
    (fun q => deriv_rightShift_ap u v q t) (face x)

end

abbrev axis (i : Fin 3) : V 3 := Pi.single i 1

abbrev turn (x : S3) (i : Fin 3) (t : ℝ) : S3 := x * S3.exp (t • axis i)

theorem turn_zero (x i) : turn x i 0 = x := by
  unfold turn
  rw [zero_smul, S3.exp_zero, mul_one]

theorem deriv_face_turn [TranslateAPI] [BaseAPI] {u : Line} (hu : FinSupp u) (x i) :
    HasDerivAt (fun z => face (turn x i z) u) (face x (rightGen i u)) 0 := by
  simpa only [zero_smul, S3.exp_zero, mul_one, axis, rightVel_single] using
    deriv_face hu x (axis i) 0

/-! ## Self-adjoint observables -/

theorem dag_hod (k) : (hod k)† = hod k := by
  rw [hod, dag_sscalarOp]
  simp only [Complex.conj_ofReal]

theorem cf_hod [BaseAPI] (k) : (hod k).ColFin := by
  rw [hod]
  exact (SPoly.coord k).scolFin

theorem support_hod [BaseAPI] (k) {q p} (h : (hod k).get q p ≠ 0) :
    |slam q.1 - slam p.1| ≤ 1 := by
  rw [hod] at h
  obtain ⟨h₁, h₂, _⟩ := (SPoly.coord k).sband h
  rw [slam, slam]
  have h₃ : (S3.deg q.1 : ℝ) ≤ S3.deg p.1 + (1 : ℝ) := by exact_mod_cast h₁
  have h₄ : (S3.deg p.1 : ℝ) ≤ S3.deg q.1 + (1 : ℝ) := by exact_mod_cast h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem face_hod [BaseAPI] {u : Line} (hu : FinSupp u) (x k) :
    face x (hod k u) = x.1 k * face x u := by
  rw [hod]
  exact face_scalar hu (SPoly.coord k).cm.continuous x

section
variable [TranslateAPI]

theorem dag_rod (i) : (rod i)† = rod i := by
  rw [rod, MatOp.dag_smul, dag_rightGen, map_neg, Complex.conj_I, neg_neg,
    smul_neg, neg_smul]

theorem cf_rod (i) : (rod i).ColFin := by
  rw [rod]
  exact (colFin_rightGen _).smul _

theorem Tone.rod_ap {s u} (hu : Tone s u) (i) : Tone s (rod i u) := by
  rw [rod, MatOp.smul_ap]
  exact (hu.shell (fun _ _ => rightGen_support i)).smul _

theorem dag_tooth (w y ξ j) : (tooth w y ξ j)† = tooth w y ξ j := by
  cases j with
  | inl k =>
    rw [tooth, MatOp.dag_smul, MatOp.dag_sub, MatOp.dag_smul, MatOp.dag_one, dag_hod,
      map_inv₀, Complex.conj_ofReal, Complex.conj_ofReal]
  | inr i =>
    rw [tooth, MatOp.dag_smul, MatOp.dag_sub, MatOp.dag_smul, MatOp.dag_one, dag_rod,
      Complex.conj_ofReal, Complex.conj_ofReal]

theorem Tone.tooth_inr {s u} (hu : Tone s u) (w y ξ i) :
    Tone s (tooth w y ξ (.inr i) u) := by
  rw [tooth, MatOp.smul_ap, MatOp.sub_ap, MatOp.smul_ap, MatOp.one_ap]
  exact ((hu.rod_ap i).sub (hu.smul _)).smul _

variable [BaseAPI]

theorem cf_tooth (w y ξ j) : (tooth w y ξ j).ColFin := by
  cases j with
  | inl k => rw [tooth]; exact ((cf_hod _).sub (.smul .one _)).smul _
  | inr i => rw [tooth]; exact ((cf_rod _).sub (.smul .one _)).smul _

theorem rf_tooth (w y ξ j) : (tooth w y ξ j).RowFin := by
  rw [← dag_tooth]
  exact (cf_tooth w y ξ j).dag

theorem Tone.tooth_ap {R u} (hu : Tone (Set.Iic R) u) (w y ξ j) :
    Tone (Set.Iic (R + 1)) (tooth w y ξ j u) := by
  have h : Set.Iic R ⊆ Set.Iic (R + 1) := Set.Iic_subset_Iic.mpr (by linarith)
  cases j with
  | inr i => exact (hu.tooth_inr w y ξ i).mono h
  | inl k =>
    rw [tooth, MatOp.smul_ap, MatOp.sub_ap, MatOp.smul_ap, MatOp.one_ap]
    refine .smul (.sub (hu.ap ?_) ((hu.mono h).smul _)) _
    intro q p hn hp
    rw [Set.mem_Iic] at hp ⊢
    linarith [(abs_le.mp (support_hod _ hn)).2]

end

theorem face_tooth [BaseAPI] {u : Line} (hu : FinSupp u) (w y ξ k x) :
    face x (tooth w y ξ (.inl k) u) = (x.1 k - (y.1 k : ℂ)) / w * face x u := by
  rw [tooth, MatOp.smul_ap, MatOp.sub_ap, MatOp.smul_ap, MatOp.one_ap, map_smul,
    map_sub, map_smul, face_hod hu]
  simp only [smul_eq_mul]
  ring

theorem deriv_conj {f : ℝ → ℂ} {f' x} (h : HasDerivAt f f' x) :
    HasDerivAt (fun t => conj (f t)) (conj f') x :=
  Complex.conjCLE.hasFDerivAt.comp_hasDerivAt _ h

/-! ## Kernels -/

section
variable [Period]

def cloth (x y : S3) : Op →ₗ[ℂ] ℂ where
  toFun X := kernel .space X x y () ()
  map_add' := by intros; rw [kernel_add]; rfl
  map_smul' := by intros; rw [kernel_smul]; rfl

theorem cloth_def (x y X) : cloth x y X = kernel .space X x y () () := rfl

attribute [irreducible] cloth

variable [BaseAPI] [KernelAPI]

private theorem rank_kernel {u v : Line} (hu : FinSupp u) (hv : FinSupp v) :
    RegularKernel .space (dyad u v) ∧
      ∀ x y, cloth x y (dyad u v) = face x u * conj (face y v) := by
  let K (x y : S3) : Matrix Unit Unit ℂ :=
    Matrix.of fun _ _ => face x u * conj (face y v)
  have hc : Continuous (Function.uncurry K) :=
    continuous_matrix fun _ _ =>
      ((continuous_face hu).comp continuous_fst).mul
        ((continuous_face hv).comp continuous_snd).star
  have e : dyad u v = kernelOp .space K := by
    apply MatOp.ext
    intro q p
    rw [dyad_get, kernelOp]
    change _ = spaceWaves.cf₀ (fun x =>
      conj (spaceWaves.cf₀ (fun y => conj (face x u * conj (face y v))) p.1)) q.1
    simp only [map_mul, starRingEnd_self_apply]
    have he (x) :
        conj (spaceWaves.cf₀ (fun y => conj (face x u) * face y v) p.1) =
          conj (v p) * face x u := by
      change conj (spaceWaves.cf₀ (conj (face x u) • fun y => face y v) _) = _
      rw [map_smul, Pi.smul_apply, face_cf (hv.fits _) p, smul_eq_mul, map_mul,
        starRingEnd_self_apply, mul_comm]
    simp_rw [he]
    change _ = spaceWaves.cf₀ (conj (v p) • fun x => face x u) _
    rw [map_smul, Pi.smul_apply, face_cf (hu.fits _) q, smul_eq_mul, mul_comm]
  rw [e]
  refine ⟨regularKernel_kernelOp hc trivial (fun _ => trivial), ?_⟩
  intro x y
  rw [cloth_def, kernel_kernelOp (d := .space) hc trivial (fun _ => trivial)]
  rfl

theorem cloth_dyad {u v : Line} (hu : FinSupp u) (hv : FinSupp v) (x y) :
    cloth x y (dyad u v) = face x u * conj (face y v) :=
  (rank_kernel hu hv).2 x y

theorem Cab.reg {X : Op} (h : Cab X) : RegularKernel .space X := by
  induction h with
  | rank hu hv => exact (rank_kernel hu hv).1
  | add _ _ ha hb => exact ha.add hb

theorem Cab.hod {X : Op} (h : Cab X) (x y k) :
    cloth x y (hod k ⊚ X - X ⊚ hod k) =
      (x.1 k - (y.1 k : ℂ)) * cloth x y X := by
  induction h with
  | rank hu hv =>
    rw [mul_dyad, dyad_mul, dag_hod, map_sub, cloth_dyad ((cf_hod _).ap hu) hv,
      cloth_dyad hu ((cf_hod _).ap hv), cloth_dyad hu hv, face_hod hu, face_hod hv,
      map_mul, Complex.conj_ofReal]
    ring
  | add _ _ ha hb =>
    rw [MatOp.mul_add, MatOp.add_mul, add_sub_add_comm, map_add, ha, hb, map_add, mul_add]

theorem Cab.deriv_cloth [TranslateAPI] {X : Op} (h : Cab X) (x y i) :
    HasDerivAt (fun z => cloth (turn x i z) (turn y i z) X)
      (cloth x y (rightGen i ⊚ X - X ⊚ rightGen i)) 0 := by
  induction h with
  | rank hu hv =>
    simp_rw [cloth_dyad hu hv]
    have hv' := (colFin_rightGen i).ap hv
    rw [mul_dyad, dyad_mul, dag_rightGen, MatOp.neg_ap, map_sub,
      cloth_dyad ((colFin_rightGen i).ap hu) hv, cloth_dyad hu hv'.neg, map_neg,
      map_neg, mul_neg, sub_neg_eq_add]
    simpa only [turn_zero] using!
      ((deriv_face_turn hu x i).mul (deriv_conj (deriv_face_turn hv y i)))
  | add _ _ ha hb =>
    rw [MatOp.mul_add, MatOp.add_mul, add_sub_add_comm]
    simp_rw [map_add]
    exact ha.add hb

end

/-! ## Right action -/

/-- Conjugation by the right shift. -/
def turnOp (s : S3) (X : Op) : Op := rightShift s ⊚ X ⊚ (rightShift s)†

theorem turnOp_def (s X) : turnOp s X = rightShift s ⊚ X ⊚ (rightShift s)† := rfl

attribute [irreducible] turnOp

theorem turnOp_add (s X Y) : turnOp s (X + Y) = turnOp s X + turnOp s Y := by
  rw [turnOp_def, MatOp.add_mul, MatOp.mul_add, turnOp_def, turnOp_def]

theorem turnOp_smul (s) (c : ℂ) (X) : turnOp s (c • X) = c • turnOp s X := by
  rw [turnOp_def, MatOp.smul_mul, MatOp.mul_smul, turnOp_def]

theorem turnOp_dyad (s u v) :
    turnOp s (dyad u v) = dyad (rightShift s u) (rightShift s v) := by
  rw [turnOp_def, dyad_mul, mul_dyad, MatOp.dag_dag]

section
variable [TranslateAPI]

theorem dag_turnOp (s X) : (turnOp s X)† = turnOp s X† := by
  rw [turnOp_def, MatOp.dag_mul, MatOp.dag_mul, MatOp.dag_dag,
    (rowFin_rightShift _).mul_assoc, turnOp_def]

theorem Deck.turn {s X} (h : Deck (notes s) X) (z) :
    Deck (notes s) (turnOp z X) := by
  rw [turnOp_def, dag_rightShift]
  intro q p hn
  obtain ⟨a, ha, hn⟩ := nz_mul hn
  obtain ⟨b, hb, hb'⟩ := nz_mul hn
  change slam q.1 ∈ s ∧ slam p.1 ∈ s
  rw [slam_shell (rightShift_support _ ha), ← slam_shell (rightShift_support _ hb')]
  exact h hb

theorem Cab.cloth_turn [Period] [BaseAPI] [KernelAPI] {X : Op} (h : Cab X) (s x y) :
    cloth x y (turnOp s X) = cloth (x * s) (y * s) X := by
  induction h with
  | rank hu hv =>
    rw [turnOp_dyad, cloth_dyad hu hv,
      cloth_dyad ((colFin_rightShift _).ap hu) ((colFin_rightShift _).ap hv),
      face_rightShift hu, face_rightShift hv]
  | add _ _ ha hb => rw [turnOp_add, map_add, ha, hb, map_add]

private theorem cont_turn {X : Op} (h : Cab X) (q p) :
    Continuous (fun s => (turnOp s X).get q p) := by
  induction h with
  | rank hu hv =>
    simp_rw [turnOp_dyad, dyad_get]
    exact (cm_rightShift_ap _ _).continuous.mul (cm_rightShift_ap _ _).continuous.star
  | add _ _ ha hb =>
    simp_rw [turnOp_add, MatOp.add_get]
    exact ha.add hb

end

/-! ## Averaging -/

def lot (d : S3 → ℝ) (X : Op) (q p : Note) (s : S3) :=
  (d s : ℂ) * (turnOp s X).get q p

/-- Average of the conjugated operator with a given weight. -/
def swab (d : S3 → ℝ) : Op →ₗ[ℂ] Op where
  toFun X := ⟨fun q p => hintegral area3 (lot d X q p)⟩
  map_add' X Y := by
    apply MatOp.ext
    intro q p
    rw [MatOp.add_get]
    have h : lot d (X + Y) q p = lot d X q p + lot d Y q p := by
      funext s
      simp [lot, turnOp_add, MatOp.add_get, mul_add]
    exact (congrArg _ h).trans (map_add (hintegral area3) ..)
  map_smul' c X := by
    apply MatOp.ext
    intro q p
    rw [MatOp.smul_get]
    have h : lot d (c • X) q p = c • lot d X q p := by
      funext s
      simp [lot, turnOp_smul, MatOp.smul_get, mul_left_comm]
    exact (congrArg _ h).trans (map_smul (hintegral area3) ..)

private theorem swab_lot (d X q p) :
    (swab d X).get q p = hintegral area3 (lot d X q p) := rfl

attribute [irreducible] swab

section
variable [TranslateAPI] {s : Set ℝ} {d : S3 → ℝ} {X : Op}

theorem Deck.swab_op (h : Deck (notes s) X) (d) : Deck (notes s) (swab d X) := by
  intro q p hn
  by_contra hf
  have h0 : lot d X q p = 0 := by
    funext z
    have he : (turnOp z X).get q p = 0 := not_ne_iff.mp fun ne => hf (h.turn z ne)
    rw [lot, he, mul_zero, Pi.zero_apply]
  rw [swab_lot, h0, map_zero] at hn
  exact hn rfl

variable [BaseAPI]

private theorem lot_integrable (hd : Continuous d) (h : Cab X) (q p) :
    Integrable (lot d X q p) area3 :=
  memLp_one_iff_integrable.mp
    (memLp_area3 ((Complex.continuous_ofReal.comp hd).mul (cont_turn h q p)))

private theorem swab_get (hd : Continuous d) (h : Cab X) (q p) :
    (swab d X).get q p = ∫ z, (d z : ℂ) * (turnOp z X).get q p ∂area3 :=
  (swab_lot ..).trans (hintegral_eq _ (lot_integrable hd h q p))

theorem dag_swab (hd : Continuous d) (h : Cab X) :
    (swab d X)† = swab d X† := by
  apply MatOp.ext
  intro q p
  rw [MatOp.dag_get, swab_get hd h, swab_get hd h.dag, ← integral_conj]
  simp_rw [← dag_turnOp, MatOp.dag_get, map_mul, Complex.conj_ofReal]

theorem swab_lin (hx : Deck (notes s) X) (hs : BddAbove s) (hd : Continuous d)
    (L : Op →ₗ[ℂ] ℂ) :
    L (swab d X) = ∫ z, (d z : ℂ) * L (turnOp z X) ∂area3 := by
  have hc := hx.cab (finite_notes hs)
  rw [Deck.lifting_integral (μ := area3) (f := fun z => (d z : ℂ) • turnOp z X)
      _ (finite_notes hs) _ (hx.swab_op d)]
  · simp_rw [map_smul, smul_eq_mul]
  · intro q p
    simp_rw [swab_get hd hc, MatOp.smul_get, smul_eq_mul]
  · intro z q p hn
    rw [MatOp.smul_get, smul_eq_mul] at hn
    exact hx.turn z (right_ne_zero_of_mul hn)
  · intro q p
    simp_rw [MatOp.smul_get]
    exact lot_integrable hd hc q p

end

theorem swab_cont {T : Type} [TopologicalSpace T] {s : Set Note} {X : T → Op}
    (hx : ∀ t, Deck s (X t)) (hs : s.Finite)
    (hc : ∀ q p, Continuous (fun t => (X t).get q p)) (d q p) :
    Continuous (fun t => (swab d (X t)).get q p) := by
  let L : Op →ₗ[ℂ] ℂ :=
    { toFun := fun A => A.get q p
      map_add' := fun _ _ => MatOp.add_get ..
      map_smul' := fun _ _ => MatOp.smul_get .. }
  exact Deck.lifting_cont hx hs hc (L.comp (swab d))

/-! ## Kernels in step coordinates -/

/-- Step multiplier on the group. -/
def pace (p : ℝ) (z : V 3) : S3 := S3.exp (-(p⁻¹ • z))

def ad (A X : Op) : Op := A ⊚ X - X ⊚ A

theorem ad_ap (A X) {v} (hv : FinSupp v) : ad A X v = A (X v) - X (A v) := by
  rw [ad, MatOp.sub_ap, MatOp.mul_ap_finSupp hv, MatOp.mul_ap_finSupp hv]

theorem ad_one (X) : ad 1 X = 0 := by
  rw [ad, MatOp.one_mul, MatOp.mul_one, sub_self]

theorem ad_sub (A B X) : ad (A - B) X = ad A X - ad B X := by
  rw [ad, ad, ad, MatOp.sub_mul, MatOp.mul_sub, sub_sub_sub_comm]

theorem ad_smul (c : ℂ) (A X) : ad (c • A) X = c • ad A X := by
  rw [ad, ad, MatOp.smul_mul, MatOp.mul_smul, smul_sub]

theorem Cab.ad_tooth [BaseAPI] [TranslateAPI] {X : Op} (h : Cab X) (w y ξ j) :
    Cab (ad (tooth w y ξ j) X) := by
  rw [ad]
  exact (h.mul_left (cf_tooth _ _ _ _)).sub (h.mul_right (rf_tooth _ _ _ _))

attribute [irreducible] ad

section
variable [Period]

/-- Kernel incorporating step-coordinate density. -/
def tread (p : ℝ) (z : V 3) (x : S3) : Op →ₗ[ℂ] ℂ :=
  (↑(Page.spatialDensity (-(p⁻¹ • z)) / p ^ 3) : ℂ) • cloth x (pace p z * x)

theorem tread_step (p z x X) : tread p z x X = stepKernel .space p X x z () () := by
  rw [tread, stepKernel]
  rw [LinearMap.smul_apply, cloth_def, Matrix.smul_apply, Complex.coe_smul]
  rfl

private theorem tread_def (p z x X) :
    tread p z x X =
      (Page.spatialDensity (-(p⁻¹ • z)) / p ^ 3 : ℝ) * cloth x (pace p z * x) X := rfl

attribute [irreducible] tread

variable [BaseAPI] [KernelAPI] {X : Op}

theorem Cab.tread_cont (h : Cab X) (p z) :
    Continuous (fun x => tread p z x X) := by
  simp_rw [tread_step]
  exact (h.reg.stepKernel_continuous p z).matrix_elem _ _

theorem tread_ad_inl (h : Cab X) (w y ξ k p z x) :
    tread p z x (ad (tooth w y ξ (.inl k)) X) =
      ↑((x.1 k - (pace p z * x).1 k) / w) * tread p z x X := by
  rw [tooth, ad_smul, ad_sub, ad_smul, ad_one, smul_zero, sub_zero, map_smul, tread_def,
    ad, h.hod, tread_def]
  simp only [smul_eq_mul, Complex.ofReal_div, Complex.ofReal_sub]
  ring

variable [TranslateAPI]

theorem tread_deriv (h : Cab X) (p z x i) :
    HasDerivAt (fun t => tread p z (turn x i t) X)
      (tread p z x (ad (rightGen i) X)) 0 := by
  simp_rw [tread_def, turn, ← mul_assoc (pace p z) x]
  rw [ad]
  exact (h.deriv_cloth ..).const_mul _

theorem tread_ad_inr (h : Cab X) (w y ξ i p z x) :
    tread p z x (ad (tooth w y ξ (.inr i)) X) =
      (-Complex.I * w) * deriv (fun t => tread p z (turn x i t) X) 0 := by
  rw [(tread_deriv h p z x i).deriv, tooth, ad_smul, ad_sub, ad_smul, ad_one,
    smul_zero, sub_zero, rod, ad_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

theorem tread_turn (h : Cab X) (s p z x) :
    tread p z x (turnOp s X) = tread p z (x * s) X := by
  rw [tread_def, tread_def, h.cloth_turn, mul_assoc]

theorem tread_swab {s d} (hx : Deck (notes s) X) (hs : BddAbove s) (hd : Continuous d) (p z x) :
    tread p z x (swab d X) = ∫ g, (d g : ℂ) * tread p z (x * g) X ∂area3 := by
  rw [swab_lin hx hs hd]
  simp_rw [tread_turn (hx.cab (finite_notes hs))]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Loom
