module

public import OAI.NumberTheory.BSD.C02.Studio.Measure
import OAI.NumberTheory.BSD.C02.RowCalc

public noncomputable section

namespace OAI.NumberTheory.BSD.C02.Studio

variable {I : Type 1} {K Z : Type} [Field K] {a : Atmos I K} {cat : Catalog Z}
variable {P : Panel a cat} {N : Paint P}
variable {R S T : Rack cat} {A B C D E : Row I}

namespace Dot

open Mat (fst)
variable [CharZero K] [a.Air] [N.Valid]

private theorem form (ea : Row.Match a.U E A) (da : Row.Match a.U D A)
    {x : P.T R D} (hx : N.Gen x) {m : Mat a (E+A) D} (hm : Onto m) :
    ∃ z : Dot N R A,
      (∀ M, z.eval M = M.F.res (M.F.im m (M.see x))) ∧
      z.value = mass N (P.post m x) - mass N (P.post (fst a E A) (P.post m x)) := by
  let s : Sheet N R A := ⟨E, D, ea, da, x, hx, m, hm⟩
  exact ⟨mk s, eval_mk s, value_mk s⟩

/-- Peeling off a projection/restriction pair. -/
private theorem grade (h : Row.Match a.U A B) (z : Dot N R (A+B)) :
    ∃ p : Dot N R A × Dot N R B,
      (∀ M, p.1.eval M = M.F.pr (z.eval M)) ∧
      (∀ M, p.2.eval M = M.F.res (z.eval M)) ∧
      z.value = p.1.value + p.2.value := by
  obtain ⟨s,rfl⟩ := z.exists_sheet
  have ea := s.ea.trans h.left.symm
  have da := s.da.trans h.left.symm

  let g := Change.perm a (Row.sumAssoc s.E A B)
  have om := (Onto.hom g.symm).mul s.onto
  obtain ⟨x, ex, vx⟩ := form ea da s.gen (Onto.fst.mul om)
  obtain ⟨y, ey, vy⟩ := form (ea.right.symm.trans h) (da.trans h) s.gen om

  have zm (M : View P R) : (mk s).eval M = M.F.res (M.F.act g
      (M.F.im (g.symm.hom * s.π) (M.see s.x))) := by
    rw [M.F.im_mul, M.F.act_symm, eval_mk]; rfl
  refine ⟨⟨x, y⟩, fun M => ?_, fun M => ?_, ?_⟩
  · rw [ex, zm, M.F.im_mul]; exact M.F.res_pr _
  · rw [ey, zm]; exact M.F.res_res _
  rw [value_mk, vx, vy, P.post_mul (fst ..)]
  have proj : fst a s.E A * fst a (s.E+A) B * g.symm.hom = fst a s.E (A+B) := by rowcalc
  rw [← P.post_mul (fst a s.E A), P.post_mul g.symm.hom,
    ← P.post_mul (fst .. * fst ..), proj]
  rw [add_comm, sub_add_sub_cancel, ← Panel.act, mass_act s.good_image, N.delta_symm,
    N.delta_perm, neg_zero, mul_zero, add_zero, Sheet.value]

def pr (h : Row.Match a.U A B) (z : Dot N R (A+B)) : Dot N R A :=
  (grade h z).choose.1

def res (h : Row.Match a.U A B) (z : Dot N R (A+B)) : Dot N R B :=
  (grade h z).choose.2

theorem eval_pr (h : Row.Match a.U A B) (z : Dot N R (A+B)) (M : View P R) :
    (pr h z).eval M = M.F.pr (z.eval M) :=
  (grade h z).choose_spec.1 M

theorem eval_res (h : Row.Match a.U A B) (z : Dot N R (A+B)) (M : View P R) :
    (res h z).eval M = M.F.res (z.eval M) :=
  (grade h z).choose_spec.2.1 M

theorem value_grade (h : Row.Match a.U A B) (z : Dot N R (A+B)) :
    z.value = (pr h z).value + (res h z).value :=
  (grade h z).choose_spec.2.2

private theorem act_spec (g : Change a A B) (z : Dot N R A) :
    ∃ w : Dot N R B,
      (∀ M, w.eval M = M.F.act g (z.eval M)) ∧
      w.value = z.value + Row.wt a.U A * N.delta R g := by
  obtain ⟨s,rfl⟩ := z.exists_sheet
  let G := (Change.refl a s.E).sum g
  obtain ⟨w,ew,vw⟩ := form (s.ea.trans g.matches) (s.da.trans g.matches) s.gen
    ((Onto.hom G).mul s.onto)
  refine ⟨w, fun M => ?_, ?_⟩
  · rw [ew, M.F.im_mul, eval_mk]; exact M.F.res_act _ _ _
  rw [vw, P.post_mul, ← P.post_mul (fst ..),
    show fst a s.E B * G.hom = fst a s.E A by rowcalc]
  rw [value_mk, ← Panel.act, mass_act s.good_image, N.delta_sum _ s.ea, N.delta_refl,
    mul_zero, zero_add, add_sub_right_comm, Sheet.value]

def act (g : Change a A B) (z : Dot N R A) : Dot N R B := (act_spec g z).choose

theorem eval_act (g : Change a A B) (z : Dot N R A) (M : View P R) :
    (act g z).eval M = M.F.act g (z.eval M) := (act_spec g z).choose_spec.1 M

theorem value_act (g : Change a A B) (z : Dot N R A) :
    (act g z).value = z.value + Row.wt a.U A * N.delta R g :=
  (act_spec g z).choose_spec.2

private theorem sum_spec (h : Row.Match a.U A B) (x : Dot N R A) (y : Dot N R B) :
    ∃ w : Dot N R (A+B), ∀ M, w.eval M = M.F.sum (x.eval M) (y.eval M) := by
  obtain ⟨s,rfl⟩ := x.exists_sheet
  obtain ⟨t,rfl⟩ := y.exists_sheet
  have ea := (s.ea.trans h.left).add (t.ea.trans h.right)
  have da := (s.da.trans h.left).add (t.da.trans h.right)
  have gen := N.gen_sum (s.da.trans (h.trans t.da.symm)) s.gen t.gen
  let g := Change.perm a (Row.sumSum s.E A t.E B)
  obtain ⟨w,e,_⟩ := form ea da gen ((Onto.hom g).mul (s.onto.block t.onto))
  refine ⟨w, fun M => ?_⟩
  rw [e, M.see_sum, M.F.im_mul, M.F.im_block, eval_mk, eval_mk]
  exact M.F.res_sumSum _ _

def sum (h : Row.Match a.U A B) (x : Dot N R A) (y : Dot N R B) : Dot N R (A+B) :=
  (sum_spec h x y).choose

theorem eval_sum (h : Row.Match a.U A B) (x : Dot N R A) (y : Dot N R B) (M : View P R) :
    (sum h x y).eval M = M.F.sum (x.eval M) (y.eval M) :=
  (sum_spec h x y).choose_spec M

private theorem via_spec (r : Rack.Iso R S) (z : Dot N R A) :
    ∃ w : Dot N S A, (∀ M, w.eval M = z.eval (M.back r)) ∧ w.value = z.value := by
  obtain ⟨s,rfl⟩ := z.exists_sheet
  obtain ⟨w, e, v⟩ := form s.ea s.da (N.gen_via r s.gen) s.onto
  refine ⟨w, fun M => ?_, ?_⟩
  · rw [e, eval_mk]; rfl
  rw [v, ← P.via_post, ← P.via_post]
  have aux {A} (y : P.T R A) (hy : N.Good y) :
      mass N (P.via r y) = mass N y := by rw [mass, N.v_via r hy, mass]
  rw [aux s.image s.good_image, aux _ (N.good_fst s.ea s.good_image), value_mk, Sheet.value]

def via (r : Rack.Iso R S) (z : Dot N R A) : Dot N S A :=
  (via_spec r z).choose

theorem eval_via (r : Rack.Iso R S) (z : Dot N R A) (M : View P S) :
    (via r z).eval M = z.eval (M.back r) := (via_spec r z).choose_spec.1 M

theorem value_via (r : Rack.Iso R S) (z : Dot N R A) :
    (via r z).value = z.value := (via_spec r z).choose_spec.2

/-! ### Lattice structure via grading and the addition shear -/

def join (x y : Dot N R A) :=
  pr (.refl A) (act (.shear 1) (sum (.refl A) x y))

def meet (x y : Dot N R A) :=
  res (.refl A) (act (.shear 1) (sum (.refl A) x y))

private theorem eval_join (x y : Dot N R A) (M : View P R) :
    (join x y).eval M = x.eval M ⊔ y.eval M := by
  rw [join, eval_pr, eval_act, eval_sum, M.F.pr_shear, M.F.im_one]

private theorem eval_meet (x y : Dot N R A) (M : View P R) :
    (meet x y).eval M = x.eval M ⊓ y.eval M := by
  rw [meet, eval_res, eval_act, eval_sum, M.F.res_shear, M.F.pre_one]

instance : Lattice (Dot N R A) where
  __ := (inferInstance : PartialOrder (Dot N R A))
  sup := join
  inf := meet
  le_sup_left x y := le_iff.mpr fun M => by rw [eval_join]; exact le_sup_left
  le_sup_right x y := le_iff.mpr fun M => by rw [eval_join]; exact le_sup_right
  sup_le x y z h k := le_iff.mpr fun M => by
    rw [eval_join]; exact sup_le (le_iff.mp h M) (le_iff.mp k M)
  inf_le_left x y := le_iff.mpr fun M => by rw [eval_meet]; exact inf_le_left
  inf_le_right x y := le_iff.mpr fun M => by rw [eval_meet]; exact inf_le_right
  le_inf x y z h k := le_iff.mpr fun M => by
    rw [eval_meet]; exact le_inf (le_iff.mp h M) (le_iff.mp k M)

theorem eval_sup (x y : Dot N R A) (M : View P R) :
    (x ⊔ y).eval M = x.eval M ⊔ y.eval M := eval_join x y M

theorem eval_inf (x y : Dot N R A) (M : View P R) :
    (x ⊓ y).eval M = x.eval M ⊓ y.eval M := eval_meet x y M

/-! ### Generators -/

/-- Calibration at (projections of) generators. We pad equations
by a dummy block, which doesn't change the total charge. -/
private theorem project {x : P.T R D} (hx : N.Gen x)
    (da : Row.Match a.U D A) {m : Mat a A D} (hm : Onto m) :
    ∃ z : Dot N R A, (∀ M, z.eval M = M.F.im m (M.see x)) ∧
      z.value = mass N (P.post m x) := by
  obtain ⟨z,e,v⟩ := form (.refl A) da.symm.left.symm
    (N.gen_sum da.symm (N.gen_o R A) hx)
    ((Onto.one (A := A)).block hm)
  refine ⟨z, fun M => ?_, ?_⟩
  · rw [e, M.see_sum, M.F.im_block, M.F.res_sum]
  rw [v, P.post_block_sum, P.post_one, P.post_fst_sum]
  have hv := N.v_sum (.refl A) (N.good_o R A) (hm.good da (N.good_of_gen hx))
  exact sub_eq_of_eq_add' hv

variable (N)

private theorem rep_spec (x : P.T R A) :
    ∃ z : Dot N R A, N.Gen x → (∀ M, z.eval M = M.see x) ∧ z.value = mass N x := by
  by_cases hx : N.Gen x
  · obtain ⟨z,e,v⟩ := project hx (.refl A) Onto.one
    rw [P.post_one] at v
    exact ⟨z, fun _ => ⟨fun M => (e M).trans (M.F.im_one _), v⟩⟩
  · obtain ⟨z,-⟩ := project (N.gen_o R A) (.refl A) Onto.one
    exact ⟨z, fun h => False.elim (hx h)⟩

def rep (x : P.T R A) : Dot N R A := (rep_spec N x).choose

variable {N}

theorem eval_rep {x : P.T R A} (hx : N.Gen x) (M : View P R) :
    (rep N x).eval M = M.see x := ((rep_spec N x).choose_spec hx).1 M

theorem value_rep {x : P.T R A} (hx : N.Gen x) :
    (rep N x).value = mass N x := ((rep_spec N x).choose_spec hx).2

theorem value_pr_rep (h : Row.Match a.U A B) {x : P.T R (A+B)} (hx : N.Gen x) :
    (pr h (rep N x)).value = mass N (P.post (fst a A B) x) := by
  obtain ⟨z,e,v⟩ := project hx h.left.symm Onto.fst
  rw [← v, show pr h (rep N x) = z from ext fun M => by rw [eval_pr, eval_rep hx, e]]

omit [CharZero K] [a.Air] in
private theorem im_zero (F : RowModel a) (X : F.Sub A) :
    F.im (0 : Mat a B A) X = ⊥ := by
  apply bot_unique
  exact F.im_le fun x _ => by rw [F.zero_map]; exact AddSubgroup.zero_mem _

/-- Reduce general sheets to selections of equation and output rows
in a single generator, using a dummy summand and two shears. -/
theorem normal (z : Dot N R A) :
    ∃ (E D : Row I) (h : Row.Match a.U E A) (k : Row.Match a.U (E+A) D)
      (x : P.T R (E+A+D)), N.Gen x ∧ z = res h (pr k (rep N x)) := by
  obtain ⟨s,rfl⟩ := z.exists_sheet
  obtain ⟨n,hn⟩ := s.onto
  have k := (s.da.trans s.ea.right).symm
  have gx := N.gen_act (Change.complete s.π n) (N.gen_sum k (N.gen_o R _) s.gen)
  refine ⟨s.E,s.D,s.ea,k,_,gx,ext fun M => ?_⟩
  rw [eval_res, eval_pr, eval_rep gx, M.see_act, M.see_sum,
    RowModel.pr, RowModel.act, ← M.F.im_mul,
    Change.fst_mul_complete _ _ hn, M.F.im_copair, im_zero, bot_sup_eq, eval_mk]
  rfl

end Dot

end OAI.NumberTheory.BSD.C02.Studio
