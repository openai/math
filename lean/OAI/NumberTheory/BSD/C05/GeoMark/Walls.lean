module

public import OAI.NumberTheory.BSD.C05.GeoMark.VModel
public import OAI.NumberTheory.BSD.C05.GeoMark.Ordinary
import OAI.NumberTheory.BSD.C04.Herm.Order
import OAI.NumberTheory.BSD.C04.Herm.RankOne

/-!
# Vector-space model from walls

We have seen markers and ordinary spacing behavior. We now ask for
appropriate sections at individual walls and thicknesses. This
suffices for the model. We also reduce the corner PD tests.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C05.GeoMark
open Filter MarkPlace VModel
open RankCircuits.EC (Geo)
open scoped ComplexOrder

-- Performance (Kalg)
attribute [-instance] IntermediateField.instSMulSubtypeMem
  IntermediateField.instMulActionSubtypeMem
  IntermediateField.instDistribMulActionSubtypeMem
  IntermediateField.instSMulWithZeroSubtypeMem
  IntermediateField.instMulActionWithZeroSubtypeMem
  IntermediateField.instModuleSubtypeMem
  IntermediateField.instAlgebraSubtypeMem
  Subsemiring.instModuleSubtypeMem

variable {ι κ : Type} [Finite ι] [Finite κ] {E : Geo} {c : Color}

/-- Wall sections at single thicknesses, except for triangle test. -/
structure WData (E : Geo) (c : Color) where
  term {ι : Type} [Finite ι] : ℕ → Wall ι → Thick ℚ → MarkVal
  zero {ι : Type} [Finite ι] (n : ℕ) (a : Wall ι) : term n a 0 = 1
  add {ι : Type} [Finite ι] (a : Wall ι) (s t : Thick ℚ) :
    ∀ᶠ n in atTop, term n a (s+t) = term n a s * term n a t
  pad {ι κ : Type} [Finite ι] [Finite κ] (a : Wall ι) (s : Thick ℚ) (e : ι ↪ κ) :
    ∀ᶠ n in atTop, term n (a.pad e) s = shift c e (term n a s)
  mem {ι : Type} [Finite ι] (a : Wall ι) (s : Thick ℚ) :
    ∀ᶠ n in atTop, term n a s ∈ ordSpace E c n (s.val • a.sq ℚ)

  cover {ι : Type} [Finite ι] {a b : Wall ι} (h : a.Alt b) (s t : Thick ℚ) :
    ∀ᶠ n in atTop, NoBase (term n a s) (term n b t)

namespace WData
variable (D : WData E c)

def wall (n : ℕ) (p : WallPos ι ℚ) : MarkVal :=
  ∏ a ∈ p.val.support, D.term n a (p.coeff a)

theorem wall_zero (n : ℕ) : D.wall n (0 : WallPos ι ℚ) = 1 := by
  simp [wall]

theorem wall_eq (n : ℕ) (p : WallPos ι ℚ) {u : Finset (Wall ι)}
    (h : p.val.support ⊆ u) :
    D.wall n p = ∏ a ∈ u, D.term n a (p.coeff a) := by
  refine Finset.prod_subset h fun a _ ha => ?_
  have hz : p.coeff a = 0 := Subtype.ext (Finsupp.notMem_support_iff.mp ha)
  rw [hz,D.zero]

theorem wall_single (n : ℕ) (a : Wall ι) (s : Thick ℚ) :
    D.wall n (WallPos.single a s) = D.term n a s := by
  have ht : (WallPos.single a s).coeff a = s := Subtype.ext (Finsupp.single_eq_same)
  rw [wall_eq _ _ _ (u := {a}),Finset.prod_singleton,ht]
  exact Finsupp.support_single_subset

theorem wall_add (p q : WallPos ι ℚ) :
    ∀ᶠ n in atTop, D.wall n (p+q) = D.wall n p * D.wall n q := by
  classical
  let u := p.val.support ∪ q.val.support
  have hp : p.val.support ⊆ u := Finset.subset_union_left
  have hq : q.val.support ⊆ u := Finset.subset_union_right
  have hs : (p + q).val.support ⊆ u := Finsupp.support_add
  have h : ∀ᶠ n in atTop, ∀ a ∈ u, D.term n a ((p+q).coeff a) =
      D.term n a (p.coeff a) * D.term n a (q.coeff a) :=
    (eventually_all_finset _).mpr fun a _ => D.add a (p.coeff a) (q.coeff a)
  filter_upwards [h] with n hn
  rw [wall_eq _ _ _ hp,wall_eq _ _ _ hq,wall_eq _ _ _ hs, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl hn

theorem wall_pad (p : WallPos ι ℚ) (e : ι ↪ κ) :
    ∀ᶠ n in atTop, D.wall n (p.pad e) = shift c e (D.wall n p) := by
  induction p using WallPos.induction with
  | zero => simp [wall_zero]
  | single a s =>
    simpa only [WallPos.pad_single,wall_single] using D.pad a s e
  | add p q hp hq =>
    filter_upwards [hp,hq,D.wall_add p q,D.wall_add (p.pad e) (q.pad e)] with n hp hq h h'
    rw [map_add,h,h',map_mul,hp,hq]

variable [MarkAPI]

theorem wall_mem (p : WallPos ι ℚ) :
    ∀ᶠ n in atTop, D.wall n p ∈ ordSpace E c n p.weight := by
  induction p using WallPos.induction with
  | zero => simp [wall_zero,ord_one]
  | single a s =>
    simpa only [wall_single,WallPos.weight_single] using D.mem a s
  | add p q hp hq =>
    filter_upwards [hp,hq,D.wall_add p q] with n hp hq h
    rw [map_add,h]
    exact ord_mul hp hq

def model (n : ℕ) : VModel (geoMarkAlg E c) where
  V := vSpace E c n
  fin := v_fin E c n
  wall := D.wall n
  mark := fun {ι} [_] => evalMark E c n ι

theorem model_single (n : ℕ) (a : Wall ι) (s : Thick ℚ) :
    (D.model n).wall (WallPos.single a s) = D.term n a s :=
  D.wall_single n a s

variable [MarkRR]

theorem wall_cover {a b : Wall ι} (h : a.Alt b)
    (s t : Thick ℚ) (A : Herm ι ℚ) (ha : (A - (s.val + t.val) • a.sq ℚ).PD) :
    ∀ᶠ n in atTop, ∀ x ∈ (D.model n).V A,
      (D.model n).WDecomp (WallPos.single a s) (WallPos.single b t) A x := by
  have hd : (A - s.val • a.sq ℚ - t.val • b.sq ℚ).PD := by
    rwa [← h.sq ℚ,sub_sub, ← add_smul]

  filter_upwards [GeoMark.cover E c (smul_nonneg s.property (a.sq_nonneg ℚ))
      (smul_nonneg t.property (b.sq_nonneg ℚ)) hd,
    D.mem a s,D.mem b t,D.cover h s t] with n hc ha hb hno
  intro x hx
  rw [WDecomp,model_single,model_single,WallPos.weight_single,WallPos.weight_single]
  exact hc hno ha hb x hx

theorem good [GeoMarkAlg]
    (h : ∀ (j : ℤ) (s t : Thick ℚ), 0 < s.val → s.val < 1/100 →
      99/100 < t.val → t.val < 101/100 →
      ∀ᶠ n in atTop, (D.model n).CornerTest j s t) :
    Good c D.model where
  vol A := (ok c A).mono fun _ h => v_vol h
  inside _ := .of_forall fun _ _ hx => v_in hx
  reindex e _ := .of_forall fun _ _ hx => v_shift e hx
  join _ _ := .of_forall fun _ _ hx _ hy => v_pair hx hy
  kunneth := GeoMark.kunneth E c
  one := .of_forall (v_one E c)
  read_map a _ := (evalMark_mem a).mono fun _ hm _ => v_mul hm
  read_pad a e := .of_forall fun _ => evalMark_pad a e
  read_cover h _ := evalMark_cover h
  wall_map p _ := (D.wall_mem p).mono fun _ hm _ => v_mul hm
  wall_zero ι := .of_forall (D.wall_zero (ι := ι))
  wall_add := D.wall_add
  wall_pad := D.wall_pad
  wall_cover := D.wall_cover
  triangle := h

end WData

namespace VModel.Corner

theorem pd_sub {S : Herm (Fin 2) ℚ} (hs : 0 ≤ S) (ht : S.trace < 4) :
    (box - S).PD := by
  apply (Herm.pd_one.smul (sub_pos.mpr ht)).mono
  rw [sub_smul]
  have e : box = (4 : ℚ) • (1 : Herm (Fin 2) ℚ) := by
    ext i j
    rw [box,Herm.diag_apply,Herm.smul_apply,Herm.one_apply]
    split <;> simp
  rw [e]
  exact sub_le_sub_left (Herm.le_trace_smul_one hs) _

theorem trace_a (j : ℤ) : ((a j).sq ℚ).trace = 1 := by
  simp [a,Herm.trace_eq,Matrix.trace,Col.sq_apply,Col.axis_apply]

theorem trace_b (j : ℤ) : ((b j).sq ℚ).trace = 1 := by
  simp [b,Herm.trace_eq,Matrix.trace,Col.sq_apply,Col.axis_apply]

theorem trace_c : (Corner.c.sq ℚ).trace = 2 := by
  simp [Corner.c,Herm.trace_eq,Matrix.trace,Fin.sum_univ_two,Col.sq_apply,
    Col.pair_apply (show (0 : Fin 2) ≠ 1 from zero_ne_one),Col.axis_apply]
  norm_num

theorem pd_ab (j : ℤ) {s t : Thick ℚ} (hs : s.val < 1/100) (ht : t.val < 101/100) :
    (box - s.val • (a j).sq ℚ - t.val • (b j).sq ℚ).PD := by
  rw [sub_sub]
  apply pd_sub
  · exact add_nonneg (smul_nonneg s.property (Wall.sq_nonneg ..))
      (smul_nonneg t.property (Wall.sq_nonneg ..))
  rw [Herm.trace_add,Herm.trace_smul,Herm.trace_smul,trace_a,trace_b,smul_eq_mul,smul_eq_mul]
  linarith

theorem pd_ac (j : ℤ) {s t : Thick ℚ} (hs : s.val < 1/100) (ht : t.val < 101/100) :
    (box - s.val • (a j).sq ℚ - t.val • Corner.c.sq ℚ).PD := by
  rw [sub_sub]
  apply pd_sub
  · exact add_nonneg (smul_nonneg s.property (Wall.sq_nonneg ..))
      (smul_nonneg t.property (Wall.sq_nonneg ..))
  rw [Herm.trace_add,Herm.trace_smul,Herm.trace_smul,trace_a,trace_c,smul_eq_mul,smul_eq_mul]
  linarith

end VModel.Corner

variable [MarkAPI]

theorem WData.tri (D : WData E c) {n : ℕ}
    {a b d : Wall ι} {s t : Thick ℚ} {A : Herm ι ℚ}
    (h : (A - s.val • a.sq ℚ - t.val • b.sq ℚ).PD)
    (htri : ∀ z ∈ ordSpace E c n (A - (s+t).val • d.sq ℚ),
       ∃ x ∈ ordSpace E c n (A - s.val • a.sq ℚ),
       ∃ y ∈ ordSpace E c n (A - t.val • b.sq ℚ),
         D.term n d (s+t) * z = D.term n a s * x + D.term n b t * y) :
    (D.model n).Tri (WallPos.single a s) (WallPos.single b t)
      (WallPos.single d (s+t)) A := by
  have ha : (A - s.val • a.sq ℚ).PD := by
    simpa using h.add_nonneg (smul_nonneg t.property (b.sq_nonneg ℚ))
  have hb : (A - t.val • b.sq ℚ).PD := by
    rw [sub_right_comm] at h
    simpa using h.add_nonneg (smul_nonneg s.property (a.sq_nonneg ℚ))
  unfold Tri WDecomp
  simp only [WallPos.weight_single,D.model_single]
  intro z hz
  obtain ⟨x,hx,y,hy,e⟩ := htri z (v_le hz)
  rw [← v_pd ha] at hx
  rw [← v_pd hb] at hy
  exact ⟨x,hx,y,hy,e⟩

omit [MarkAPI]

/-! ### Columns as rows on the standard placement -/

variable (c)

def rowCol (v : Col ι) : MarkRow := (std ι c).row (v.vec ℚ)

theorem rowCol_ag (v : Col ι) : AGRow false c (rowCol c v) :=
  let h := (uniform_std ι c).goodRow_row (v.vec ℚ)
  { toBlockRow := h.toBlockRow
    rat := h.rat
    int := fun i _ => (std ι c).all_row (v.vec ℚ) (P := fun _ z => z ∈ ZI)
      (by simp) (by simp) i }

theorem rowCol_in (v : Col ι) : (rowCol c v).support ⊆ (std ι c).scope :=
  support_row ..

theorem rowCol_neg (v : Col ι) : rowCol c (-v) = -rowCol c v := by
  rw [rowCol,Col.vec_neg,row_neg,rowCol]

theorem rowCol_pair {i j : ι} (h : i ≠ j) :
    rowCol c (Col.pair i j) = rowCol c (Col.axis i) + rowCol c (Col.axis j) := by
  rw [rowCol,Col.vec_pair h,row_add,rowCol,rowCol]

theorem ww_sq (v : Col ι) (s : Thick ℚ) :
    ∀ᶠ n in atTop, ww c n (s.val • v.sq ℚ) =
      depth n s.val • FMat.outer (rowCol c v) := by
  filter_upwards [depth_eq s.property] with n hn
  rw [ww, ← mul_smul,put_smul,Col.sq_eq,put_outer, ← hn,rowCol, Nat.cast_smul_eq_nsmul]

theorem rowCol_pad (v : Col ι) (e : ι ↪ κ) :
    FMat.vecMul (rowCol c v) ((std ι c).placeW ((std κ c).comp e)) = rowCol c (v.pad e) := by
  rw [rowCol,rowCol,vecMul_row_placeW]
  set q := std κ c
  apply q.eq_row ((support_row ..).trans (q.scope_comp_subset e))
  intro j
  by_cases hj : j ∈ Set.range e
  · obtain ⟨i,rfl⟩ := hj
    rw [← q.comp_apply, row_apply]
    simp
  · have hj' : q j ∉ (q.comp e).scope := by
      rw [mem_scope]
      rintro ⟨i,h⟩
      exact hj ⟨i,q.injective h⟩
    rw [row_out _ _ hj']
    simp [Col.pad_apply_of_notMem v e hj]

end OAI.NumberTheory.BSD.C05.GeoMark
