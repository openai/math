module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Cross
public import Mathlib.RingTheory.PowerSeries.Expand

/-!
# Grouped jet matrix

Regroup the jets at a pencil's centers by residue classes, presenting
them as Card(Gen) power series in the base variable t=U/R.
The change from BG coefficients is by a **fixed square** matrix F(t),
with F(0) invertible.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common CategoryTheory

namespace BSD.P4.Interp

local notation "Ω" => AlgebraicClosure ℚ

namespace DivTable

open BSD.P2
open scoped PowerSeries

open PowerSeries
open scoped Classical

variable {T : Tower} {K : Type} [Field K]

/-- Extract one residue class. -/
def group {e : ℕ} (r : Fin e) : K⟦X⟧ →ₗ[K] K⟦X⟧ where
  toFun f := .mk fun j => f.coeff (e*j+r.val)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

theorem coeff_group {e : ℕ} (r : Fin e) (f : K⟦X⟧) (j : ℕ) :
    (group r f).coeff j = f.coeff (e*j+r.val) := by simp [group]

variable (U : DivTable T) (σ : AlgebraicClosure ℚ →+* K)

theorem group_map {e : ℕ} (r : Fin e) (f : Ω⟦X⟧) :
    group r (map σ f) = map σ (group r f) := by
  ext; simp [coeff_group]

theorem group_shift {e : ℕ} (r : Fin e) (f : K⟦X⟧) (n : ℕ) :
    group r (f * X^(e*n)) = group r f * X^n := by
  ext j
  rw [coeff_group, coeff_mul_X_pow', coeff_mul_X_pow']
  rcases lt_or_ge j n with h|h
  · have : e*j + r.val < e*n := by
      calc e*j + r.val < e*(j+1) := by rw [mul_add,mul_one]; gcongr; exact r.isLt
           _ ≤ e*n := Nat.mul_le_mul_left e h
    rw [_root_.ite_eq_right this.not_ge, _root_.ite_eq_right h.not_ge]
  · have := Nat.mul_le_mul_left e h
    rw [_root_.ite_eq_left (this.trans (Nat.le_add_right _ _)), _root_.ite_eq_left h, coeff_group,
      Nat.mul_sub, show e*j + r.val - e*n = _ from (by omega : _ = e*j - e*n + r.val)]

variable {n : ℕ+} {d : ℕ}

theorem mon_ext {m m' : U.Mon n d} (hg : m.1.gen = m'.1.gen) (hx : m.1.x = m'.1.x) :
    m = m' := by
  rcases m with ⟨⟨g,x,y⟩,hy⟩
  rcases m' with ⟨⟨g',x',y'⟩,hy'⟩
  change g = g' at hg
  change x = x' at hx
  subst g' x'
  have h : y = y' := Nat.add_left_cancel (show (U.pencil n).start g + x + y = _ from hy.trans hy'.symm)
  subst y'; rfl

theorem x_le (m : U.Mon n d) : m.1.x ≤ d := by
  have := m.2
  unfold PencilData.weight at this
  omega

/-- Generator-indexed polynomial vector of BG coordinates. -/
def encode (z : U.Mon n d → K) (g : U.Gen n) : K⟦X⟧ :=
  ∑ m, if m.1.gen = g then z m • X ^ m.1.x else 0

theorem encode_coeff (z : U.Mon n d → K) (m : U.Mon n d) :
    (U.encode z m.1.gen).coeff m.1.x = z m := by
  unfold encode
  rw [map_sum, Finset.sum_eq_single_of_mem m (Finset.mem_univ _)]
  · simp
  · intro m' _ hne
    split_ifs with hg
    · have hx : m'.1.x ≠ m.1.x := fun hx => hne (U.mon_ext hg hx)
      simp [coeff_X_pow,hx.symm]
    · exact map_zero _

section grouping
variable {e : ℕ} (he : 0 < e)

include he

/-- Jointly injective. -/
lemma group_ext (f g : K⟦X⟧) (h : ∀ r : Fin e, group r f = group r g) : f = g := by
  ext m
  rw [← Nat.mod_add_div m e, add_comm]
  simpa only [coeff_group] using congrArg (coeff (m/e))
    (h ⟨m % e, Nat.mod_lt _ he⟩)

/-- Ungrouping. -/
lemma group_unpack (r : Fin e) (f : Fin e → K⟦X⟧) :
    group r (∑ j, expand e he.ne' (f j) * X^j.val) = f r := by
  ext n
  rw [coeff_group, map_sum, Finset.sum_eq_single_of_mem r (Finset.mem_univ _)]
  · rw [coeff_mul_X_pow, coeff_expand_mul]
  · intro j _ hj
    rw [coeff_mul_X_pow']
    split_ifs with h
    · apply coeff_expand_of_not_dvd
      rintro ⟨i, hi⟩
      have h₀ : e*n+r.val = e*i+j.val := by omega
      have := congrArg (· % e) h₀
      rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt, Nat.mod_eq_of_lt j.isLt] at this
      exact hj (Fin.ext this.symm)
    · rfl

lemma unpack_group (f : K⟦X⟧) :
    ∑ j : Fin e, expand e he.ne' (group j f) * X^j.val = f :=
  group_ext he _ _ (fun r => group_unpack he r (fun j => group j f))

lemma group_expand_mul (f g : K⟦X⟧) (r : Fin e) :
    group r (expand e he.ne' f * g) = f * group r g := by
  conv_lhs => rw [← unpack_group he g, Finset.mul_sum]
  simp_rw [← mul_assoc, ← map_mul]
  exact group_unpack he r (fun j => f * group j g)

lemma group_mul (f g : K⟦X⟧) (r : Fin e) :
    group r (f*g) = ∑ j : Fin e, group r (f * X^j.val) * group j g := by
  conv_lhs => rw [← unpack_group he g, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_left_comm, group_expand_mul he, mul_comm]

end grouping

lemma regroup (f : K⟦X⟧) {e : ℕ} (he : e ≠ 0) :
    ∑ r : Fin e, X ^ r.val * expand e he (group r f) = f := by
  simpa only [mul_comm (X^_)] using unpack_group (Nat.pos_of_ne_zero he) f

abbrev Slice (n : ℕ+) := Rows (U := U) (n := n) Index.mult

/-- Convenient arbitrary reindexing to square matrices. -/
def slot (n : ℕ+) : U.Gen n ≃ U.Slice n :=
  Fintype.equivOfCardEq (show Fintype.card (U.Gen n) = Fintype.card (U.Slice n) by
    rw [show Fintype.card (U.Slice n) = _ from U.card_rows (n:=n) Index.mult, sum_mult_index]
    exact U.pencil_deg n)

def F (n : ℕ+) : Matrix (U.Gen n) (U.Gen n) Ω⟦X⟧ :=
  .of fun i g => group (U.slot n i).2 ((U.slot n i).1.gen U g)

/-- Grouped reading. -/
def grouped (z : U.Mon n d → K) (i : U.Gen n) : K⟦X⟧ :=
  group (U.slot n i).2 ((U.slot n i).1.read U σ z)

theorem grouped_eq (z : U.Mon n d → K) :
    U.grouped σ z = ((U.F n).map (map σ)).mulVec (U.encode z) := by
  funext i
  simp only [Matrix.mulVec,dotProduct,encode,Finset.mul_sum]
  rw [Finset.sum_comm, grouped, Index.read_apply, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_eq_single_of_mem _ (Finset.mem_univ m.1.gen)
    (fun g _ h => by rw [_root_.ite_eq_right (Ne.symm h), mul_zero])]
  simp only [Index.term,Index.cross_self, ← pow_mul, map_smul,
    map_mul, map_pow, map_X, group_shift, group_map, _root_.ite_true,
    mul_smul_comm, Matrix.map_apply, F, Matrix.of_apply]

theorem grouped_id (z : U.Mon n d → Ω) :
    U.grouped (.id Ω) z = (U.F n).mulVec (U.encode z) := by
  rw [grouped_eq,map_id]
  rfl

/-- BG divisibility in grouped terms. -/
theorem div_of_grouped_zero (z : U.Mon n d → Ω)
    (hz : ∀ i, (U.grouped (.id Ω) z i).constantCoeff = 0)
    (m : U.Mon n d) (hm : m.1.x = 0) : z m = 0 := by
  have hj (a : U.Index n) :
      (a.mult : ℕ∞) ≤ (a.read U (.id Ω) z).order := by
    refine nat_le_order _ _ fun j hj => ?_
    specialize hz ((U.slot n).symm ⟨a,j,hj⟩)
    rw [← coeff_zero_eq_constantCoeff_apply, grouped, Equiv.apply_symm_apply,
      coeff_group, mul_zero, zero_add] at hz
    exact hz
  by_contra hne
  suffices 1 ≤ m.1.x by omega
  refine (U.pencil n).good.divisible_X _ _ ((U.pencil n).pure_inflate d z) ?_ m.1 ?_
  · rintro p
    obtain ⟨p,rfl⟩ := (U.point n).surjective p
    have he : ((U.pencil n).tX (U.point n p)).order = (U.sec n).order p := by
      unfold pencil point
      rw [(U.data n).tX, ← LineBundle.Section.order_param]
    rw [he]
    by_cases hp : (U.sec n).app p = 0
    · obtain ⟨a,rfl⟩ := (U.sec_app_eq_zero n p).mp hp
      rw [U.sec_order, ← Pencil.taylor_mulVec_eq_zero_iff]
      exact (a.order_read_id_iff U z _).mp (hj a)
    · rw [LineBundle.Section.order_eq_zero.mpr hp]
      exact zero_le
  · rwa [Pencil.inflate_hMon]

/-- Maximum starting degree. -/
def topStart (n : ℕ+) := Finset.univ.sup (U.pencil n).start

theorem start_le (g : U.Gen n) : (U.pencil n).start g ≤ U.topStart n :=
  Finset.le_sup (f := _) (Finset.mem_univ g)

/-- BG implies the grouped change is invertible at zero. -/
theorem det_unit (n : ℕ+) : IsUnit (U.F n).det := by
  rw [isUnit_iff_constantCoeff, RingHom.map_det, isUnit_iff_ne_zero, Ne,
    ← Matrix.exists_mulVec_eq_zero_iff]
  rintro ⟨v,hne,hv⟩
  change ((U.F n).map constantCoeff).mulVec v = 0 at hv
  let m (g : U.Gen n) : U.Mon n (U.topStart n) :=
    ⟨⟨g,0,_⟩,show (U.pencil n).start g + 0 + (U.topStart n - (U.pencil n).start g) = _
      by rw [add_zero,Nat.add_sub_of_le (U.start_le g)]⟩
  let z (j : U.Mon n (U.topStart n)) := v j.1.gen
  have he : constantCoeff ∘ U.encode z = v := by
    funext g
    rw [Function.comp_apply, ← coeff_zero_eq_constantCoeff_apply]
    exact U.encode_coeff z (m g)
  apply hne
  funext g
  refine U.div_of_grouped_zero z ?_ (m g) rfl
  intro i
  rw [grouped_id, RingHom.map_mulVec, he, hv]
  rfl

def V (n : ℕ+) : Matrix (U.Gen n) (U.Gen n) Ω⟦X⟧ :=
  (U.F n).det⁻¹ • (U.F n).adjugate

theorem V_F (n : ℕ+) : U.V n * U.F n = 1 := by
  rw [V, smul_mul_assoc, Matrix.adjugate_mul, smul_smul,
    PowerSeries.inv_mul_cancel _ (isUnit_iff_constantCoeff.mp (U.det_unit n)).ne_zero, one_smul]

theorem decode (z : U.Mon n d → Ω) :
    (U.V n).mulVec (U.grouped (.id Ω) z) = U.encode z := by
  rw [grouped_id, Matrix.mulVec_mulVec, V_F, Matrix.one_mulVec]

def Flocal (n : ℕ+) : Matrix (U.Gen n) (U.Gen n) K⟦X⟧ := (U.F n).map (map σ)

theorem Flocal_det_ne (n : ℕ+) : (U.Flocal σ n).det ≠ 0 := by
  have h := ((U.det_unit n).map (map σ)).ne_zero
  rw [RingHom.map_det] at h
  exact h

theorem decode_local (z : U.Mon n d → K) :
    ((U.V n).map (map σ)).mulVec (U.grouped σ z) = U.encode z := by
  rw [grouped_eq, Matrix.mulVec_mulVec, ← Matrix.map_mul, V_F,
    Matrix.map_one, Matrix.one_mulVec] <;> simp

variable (S : DivTable T)

/-- One step of recovery & conversion through slice i. -/
def step (d : ℕ) (i : U.Gen n) : Matrix (U.Mon n d) (S.Mon n d) Ω :=
  .of fun m l =>
    (U.V n m.1.gen i * group (U.slot n i).2 ((U.slot n i).1.term S l)).coeff m.1.x

theorem step_apply (z : S.Mon n d → Ω) (i : U.Gen n) (m : U.Mon n d) :
    (U.step S d i).mulVec z m =
      (U.V n m.1.gen i * group (U.slot n i).2
        ((U.slot n i).1.read S (.id Ω) z)).coeff m.1.x := by
  simp only [Index.read_apply, map_id, id_eq, map_sum, map_smul, Finset.mul_sum,
    mul_smul_comm, smul_eq_mul, Matrix.mulVec, dotProduct, step, Matrix.of_apply]
  refine Finset.sum_congr rfl fun _ _ => mul_comm ..

theorem sum_step (z : S.Mon n d → Ω) :
    ∑ i, (U.step S d i).mulVec z = U.switch S (.id Ω) z := by
  funext m
  rw [Finset.sum_apply, ← U.encode_coeff (U.switch S (.id Ω) z), ← U.decode]
  conv_rhs => rw [Matrix.mulVec, dotProduct, map_sum]
  simp only [step_apply,grouped,Index.read_switch]

theorem step_kills (z : S.Mon n d → Ω) (i : U.Gen n)
    (h : (((U.slot n i).1.mult * (d+1) : ℕ) : ℕ∞) ≤
      ((U.slot n i).1.read S (.id Ω) z).order) :
    (U.step S d i).mulVec z = 0 := by
  funext m
  rw [Pi.zero_apply, step_apply, coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have he := Finset.mem_antidiagonal.mp hp
  have hl : p.2 ≤ d := (Nat.le_add_left _ p.1).trans (he.le.trans (U.x_le m))
  rw [coeff_group, coeff_of_lt_order _ (lt_of_lt_of_le ?_ h), mul_zero]
  norm_cast
  rw [mul_add, mul_one]
  exact add_lt_add_of_le_of_lt (Nat.mul_le_mul_left _ hl) (U.slot n i).2.isLt

/-- Recovery through a single center. Sum over centers is identity. -/
def restore (d : ℕ) (a : U.Index n) : Matrix (S.Mon n d) (S.Mon n d) Ω :=
  (∑ i : S.Gen n, S.step U d i) * ∑ r, U.step S d ((U.slot n).symm ⟨a,r⟩)

theorem sum_restore (z : S.Mon n d → Ω) :
    ∑ a, (U.restore S d a).mulVec z = z := by
  have h := (U.slot n).symm.sum_comp fun i => (U.step S d i).mulVec z
  rw [Fintype.sum_sigma,sum_step] at h
  simp only [restore, ← Matrix.mulVec_mulVec]
  rw [← Matrix.mulVec_sum]
  conv_lhs =>
    arg 2
    simp only [Matrix.sum_mulVec]
  rw [h,Matrix.sum_mulVec,sum_step, ← switch_symm, LinearEquiv.symm_apply_apply]

theorem restore_kills (z : S.Mon n d → Ω) (a : U.Index n)
    (h : ((a.mult * (d+1) : ℕ) : ℕ∞) ≤ (a.read S (.id Ω) z).order) :
    (U.restore S d a).mulVec z = 0 := by
  rw [restore, ← Matrix.mulVec_mulVec]
  suffices (∑ r, U.step S d ((U.slot n).symm ⟨a,r⟩)).mulVec z = 0 by
    rw [this, Matrix.mulVec_zero]
  rw [Matrix.sum_mulVec]
  refine Finset.sum_eq_zero fun r _ => U.step_kills S _ _ ?_
  rw [Equiv.apply_symm_apply]
  exact h

end DivTable
end BSD.P4.Interp

namespace BSD.P4.Interp

/-- A property closed under ring operations passes to adjugate and determinant. -/
lemma good_det_adj {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (P : R → Prop) (hadd : ∀ x y, P x → P y → P (x+y))
    (hmul : ∀ x y, P x → P y → P (x*y))
    (hneg : ∀ x, P x → P (-x)) (h1 : P 1)
    (M : Matrix ι ι R) (hM : ∀ i j, P (M i j)) :
    P M.det ∧ ∀ i j, P (M.adjugate i j) := by
  let A : Subring R := {
    carrier := {x | P x}
    add_mem' := hadd _ _
    mul_mem' := hmul _ _
    neg_mem' := hneg _
    one_mem' := h1
    zero_mem' := show P 0 from by simpa using hadd _ _ h1 (hneg _ h1) }
  let N : Matrix ι ι A := .of fun i j => ⟨_,hM i j⟩
  change P (A.subtype.mapMatrix N).det ∧ ∀ i j, P ((A.subtype.mapMatrix N).adjugate i j)
  rw [← RingHom.map_det, ← RingHom.map_adjugate]
  exact ⟨N.det.2,fun i j => (N.adjugate i j).2⟩

end BSD.P4.Interp

end OAI.NumberTheory.BirchSwinnertonDyer
