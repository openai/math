module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Ctx.Palette
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Loom.Transfer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SectionExtend
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AffineFunc

/-! Weights on an affine. Partitions of unity; base change. -/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry

namespace BSD.Common.Ctx

variable {R S : Type} [CommRing R] [CommRing S] {X Y : Sch R}
variable {C D : Ctx X} {p : X.Arg}
variable {w z : C.Code} {x y : C.Palette}

open Loom

section
variable [X.Aff]

lemma generated (w : C.Code) : Generated w := by
  obtain ⟨L,u,rfl⟩ := w.effective
  intro a
  obtain ⟨s,h⟩ := L.exists_basicOpen_aff a.spot
  exact ⟨u.ink s,u.tone s,(recipe_spot u s a).mp h⟩

lemma top_of_samples (I : Ideal X.Func)
    (h : ∀ a : C.Sample, ∃ f ∈ I, a.probe (C.oil f) ≠ 0) : I = ⊤ := by
  by_contra e
  have : Nontrivial (X.Func ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr e
  let p := (Sch.Arg.of X.gpt).under (.of (Ideal.Quotient.mk I))
  have : Nontrivial p := this
  obtain ⟨a,⟨i⟩⟩ := Sample.exists_hom C p
  obtain ⟨f,hf,ne⟩ := h a
  apply ne
  rw [Sample.probe_oil, Sch.Arg.eval_map i]
  change i.φ (X.eval (X.map _ _ X.gpt) f) = 0
  rw [Sch.eval_map_apply, X.eval_gpt]
  change i.φ (Ideal.Quotient.mk I f) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hf, map_zero]

lemma partition {ι : Type*} [Fintype ι] {w : ι → C.Code} {x : ι → C.Palette}
    (hx : ∀ i, Tone (w i) (x i)) (h : ∀ a : C.Sample, ∃ i, a.probe (x i) ≠ 0) :
    ∃ y : ι → C.Palette, (∀ i, Tone (w i)⁻¹ (y i)) ∧ ∑ i, x i * y i = 1 := by
  classical
  let I : Ideal X.Func :=
    { carrier := {f | ∃ y : ι → C.Palette, (∀ i, Tone (w i)⁻¹ (y i)) ∧ ∑ i, x i * y i = C.oil f}
      zero_mem' := ⟨fun _ => 0,fun _ => .zero _,by simp⟩
      add_mem' := by
        rintro f g ⟨y,hy,e⟩ ⟨z,hz,d⟩
        exact ⟨fun i => y i + z i,fun i => (hy i).add (hz i),
          by simp [mul_add, Finset.sum_add_distrib,e,d]⟩
      smul_mem' := by
        rintro f g ⟨y,hy,e⟩
        exact ⟨fun i => C.oil f * y i,fun i => (Tone.oil ..).scale (hy i),
          by rw [smul_eq_mul,map_mul, ← e,Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ =>
               mul_left_comm ..⟩ }
  have E : I = ⊤ := by
    refine top_of_samples (C := C) I fun a => ?_
    obtain ⟨i,hi⟩ := h a
    obtain ⟨y,hy,ne⟩ := generated (w i)⁻¹ a
    obtain ⟨f,hf⟩ := ((hx i).mul hy).change (mul_inv_cancel _) |>.of_one

    refine ⟨f,⟨fun j => if j=i then y else 0, fun j => ?_, ?_⟩,
      by rw [hf,map_mul]; exact mul_ne_zero hi ne⟩
    · by_cases e : j=i
      · simpa [e] using hy
      · simp [e,Tone.zero]
    · simp [hf, mul_ite]
  obtain ⟨y,hy,h⟩ := show 1 ∈ I from E.symm ▸ Submodule.mem_top
  exact ⟨y,hy,h.trans (map_one _)⟩

lemma Cuts.bezout (h : Cuts x y) (hx : Tone w x) (hy : Tone z y) :
    ∃ a b, Tone w⁻¹ a ∧ Tone z⁻¹ b ∧ x*a + y*b = 1 := by
  obtain ⟨s,hs,e⟩ := partition (ι := Bool) (w := Bool.rec w z) (x := Bool.rec x y)
    (fun | false => hx | true => hy)
    (fun a => (h a).elim (fun n => ⟨false,n⟩) (fun n => ⟨true,n⟩))
  refine ⟨_,_,hs false,hs true,?_⟩
  simpa [add_comm] using e

lemma dual_pair (w : C.Code) :
    ∃ (ι : Type 1) (_ : Fintype ι) (x y : ι → C.Palette),
      (∀ i, Tone w (x i)) ∧ (∀ i, Tone w⁻¹ (y i)) ∧ ∑ i, x i * y i = 1 := by
  choose U hU using fun i : wt w => (tone_of i).open
  have : IsAffine X.scheme.left := Sch.Aff.scheme X
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover (fun i => (U i : Set X.scheme.left)) (fun i => (U i).isOpen) (by
    rintro z -
    obtain ⟨a,rfl⟩ := Sample.surjective C z
    obtain ⟨x,hx,h⟩ := generated w a
    apply Set.mem_iUnion.mpr
    exact ⟨⟨x,hx⟩,(hU ⟨x,hx⟩ a).mpr h⟩)
  obtain ⟨y,hy,e⟩ := partition (fun i : t => tone_of i.val) (fun a => by
    obtain ⟨i,hi,h⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ a.spot))
    exact ⟨⟨i,hi⟩,(hU i a).mp h⟩)
  exact ⟨t, inferInstance, _, y, fun i => tone_of i.val, hy,e⟩

end

/-- Multiplication into the target weight by a section. -/
def print (x : C.Palette) (hx : Tone w x) : X.Func →ₗ[R] wt w where
  toFun a := ⟨C.oil a * x,(Tone.oil C a).scale hx⟩
  map_add' _ _ := Subtype.ext (by simp [add_mul])
  map_smul' _ _ := Subtype.ext (by simp)

@[simp] lemma print_val (hx : Tone w x) (a : X.Func) :
    (print x hx a).val = C.oil a * x := rfl

/-- Pairing against a section of opposite weight. -/
def pair (y : C.Palette) (hy : Tone w⁻¹ y) : wt w →ₗ[R] X.Func :=
  C.oilEquiv.symm.toLinearMap.comp (show wt w →ₗ[R] wt (C := C) 1 from {
    toFun x := ⟨x.val * y, ((tone_of x).mul hy).change (mul_inv_cancel _)⟩
    map_add' _ _ := Subtype.ext (by simp [add_mul])
    map_smul' _ _ := Subtype.ext (by simp) })

@[simp] lemma oil_pair (hy : Tone w⁻¹ y) (x : wt w) :
    C.oil (pair y hy x) = x.val * y :=
  congrArg Subtype.val (C.oilEquiv.apply_symm_apply ⟨x.val * y, ((tone_of x).mul hy).change (mul_inv_cancel _)⟩)

lemma expand {ι : Type*} [Fintype ι] {x y : ι → C.Palette}
    (hx : ∀ i, Tone w (x i)) (hy : ∀ i, Tone w⁻¹ (y i))
    (e : ∑ i, x i * y i = 1) (z : wt w) :
    ∑ i, print (x i) (hx i) (pair (y i) (hy i) z) = z := by
  apply Subtype.ext
  simp only [AddSubmonoidClass.coe_finsetSum, print_val, oil_pair]
  simp_rw [mul_assoc, mul_comm (y _), ← Finset.mul_sum, e, mul_one]

def liftWt (w : C.Code) (f : R →+* S) : wt w →ₛₗ[f] wt (Code.bc f w) where
  toFun x := ⟨C.steep f x,(tone_of x).steep f⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (steep_smul ..)

@[simp] lemma liftWt_val (f : R →+* S) (x : wt w) :
    (liftWt w f x).val = C.steep f x := rfl

def liftFunc (X : Sch R) (f : R →+* S) : X.Func →ₛₗ[f] (X.bc f).Func where
  toFun x := X.funcBc f x
  map_add' _ _ := map_add _ _ _
  map_smul' _ _ := by simp [Algebra.smul_def]

section
variable [Algebra R S]

lemma transfer_func [X.Aff] : Transfer (liftFunc X (algebraMap R S)) :=
  Transfer.of_equiv (X.tensorFuncBc S).toLinearEquiv (X.tensorFuncBc_tmul S)

lemma transfer_aff [X.Aff] (w : C.Code) : Transfer (liftWt w (algebraMap R S)) := by
  obtain ⟨ι,_,x,y,hx,hy,e⟩ := dual_pair w
  let f := algebraMap R S
  have hx' := fun i => (hx i).steep f
  have hy' := fun i => ((hy i).steep f).change (map_inv _ _)
  refine transfer_func.retract
    (fun i => pair _ (hy i)) (fun i => print _ (hx i))
    (fun i => pair _ (hy' i)) (fun i => print _ (hx' i)) ?_ ?_
    (expand hx hy e) (expand hx' hy' (by rw [← map_one (C.steep f), ← e, map_sum]; simp))
  · intro i z
    apply (C.bc f).oil_injective
    rw [oil_pair,liftWt_val]
    rw [← map_mul, ← oil_pair (hy i), steep_oil]; rfl
  · intro i z
    apply Subtype.ext
    rw [liftWt_val,print_val,print_val,map_mul,steep_oil]
    rfl

end

def sendWt (w : C.Code) (u : Y ⟶ X) : wt w →ₗ[R] wt (Code.pull u w) where
  toFun x := ⟨C.rinse u x,(tone_of x).rinse u⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

@[simp] lemma sendWt_val (u : Y ⟶ X) (x : wt w) :
    (sendWt w u x).val = C.rinse u x := rfl

def shift (w : C.Code) (t : X.Func) : Module.End R (wt w) where
  toFun x := print x.val (tone_of x) t
  map_add' _ _ := Subtype.ext (by simp [mul_add])
  map_smul' _ _ := Subtype.ext (by simp)

@[simp] lemma shift_val (t : X.Func) (x : wt w) :
    (shift w t x).val = C.oil t * x := rfl

@[simp] lemma shift_pow_val (t : X.Func) (x : wt w) (n : ℕ) :
    ((shift w t ^ n) x).val = C.oil t ^ n * x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Module.End.mul_apply, shift_val, ih, pow_succ', mul_assoc]

lemma send_shift (t : X.Func) (u : Y ⟶ X) (x : wt w) :
    sendWt w u (shift w t x) = shift _ (u.pullFun t) (sendWt w u x) :=
  Subtype.ext (by simp)

lemma send_print (h : Tone w x) (u : Y ⟶ X) (v : X.Func) :
    sendWt w u (print x h v) = print _ (h.rinse u) (u.pullFun v) :=
  Subtype.ext (by simp)

lemma shift_print (h : Tone w x) (t v : X.Func) :
    shift w t (print x h v) = print x h (t*v) :=
  Subtype.ext (by simp [mul_assoc])

lemma send_pair (h : Tone w⁻¹ y) (u : Y ⟶ X) (x : wt w) :
    u.pullFun (pair y h x) =
      pair _ ((h.rinse u).change (map_inv _ _)) (sendWt w u x) :=
  (C.pull u).oil_injective (by rw [← rinse_oil, oil_pair, map_mul, oil_pair]; rfl)

def Tone.swing (h : Tone z x) (e : IsUnit x) {a b : C.Code} (ha : a*z=b) :
    wt a ≃ₗ[R] wt b where
  toFun y := ⟨y.val*x,((tone_of y).mul h).change ha⟩
  map_add' _ _ := Subtype.ext (add_mul ..)
  map_smul' _ _ := Subtype.ext (smul_mul_assoc ..)
  invFun y := ⟨y.val * ↑(e.unit⁻¹), ((tone_of y).mul (h.reciprocal e.unit.mul_inv)).change
    (by rw [← ha, mul_assoc, mul_inv_cancel, mul_one])⟩
  left_inv y := Subtype.ext ((mul_assoc _ _ _).trans (by rw [e.mul_val_inv, mul_one]))
  right_inv y := Subtype.ext ((mul_assoc _ _ _).trans (by rw [e.val_inv_mul, mul_one]))

@[simp] lemma Tone.swing_val (h : Tone z x) (e : IsUnit x)
    {a b : C.Code} (ha : a*z=b) (y : wt a) : (h.swing e ha y).val = y.val*x := rfl

end BSD.Common.Ctx

end OAI.NumberTheory.BirchSwinnertonDyer
