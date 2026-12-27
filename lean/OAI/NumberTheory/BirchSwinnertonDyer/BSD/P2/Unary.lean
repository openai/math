module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SecBasic

/-!
# Sections in one variable and inclusion of one factor
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open scoped PowerSeries
local notation "𝕂" => AlgebraicClosure ℚ

namespace Pencil

variable (P : Pencil)

@[expose] def uMon (m : P.Mon) : P.USec := Sec.ofMon _ (fun _ => m)

@[expose] def uGen (g : P.Gen) := P.uMon (P.mGen g)
@[expose] def uX := P.uMon P.mX
@[expose] def uY := P.uMon P.mY

@[simp] lemma uGen_unit : P.uGen P.unit = 1 := rfl

lemma pure_uMon (m) : (P.uMon m).Pure (fun _ => P.weight m) :=
  Sec.pure_ofMon (fun _ => P) (fun _ => m)

lemma ofMon_unit (m) : Sec.ofMon (fun _ : Unit => P) m = P.uMon (m ()) := rfl

@[simp] lemma X_unit : Sec.X (fun _ : Unit => P) () = P.uX := by
  simp [Sec.X, ofMon_unit, uX]

@[simp] lemma Y_unit : Sec.Y (fun _ : Unit => P) () = P.uY := by
  simp [Sec.Y, ofMon_unit, uY]

@[simp] lemma gen_unit_eq (g) : Sec.gen (fun _ : Unit => P) () g = P.uGen g := by
  simp [Sec.gen, ofMon_unit, uGen]

@[simp] lemma uMon_ne_zero (m) : P.uMon m ≠ 0 := Sec.ofMon_ne_zero _ _
@[simp] lemma uX_ne_zero : P.uX ≠ 0 := P.uMon_ne_zero _
@[simp] lemma uY_ne_zero : P.uY ≠ 0 := P.uMon_ne_zero _
@[simp] lemma uGen_ne_zero (g) : P.uGen g ≠ 0 := P.uMon_ne_zero _

end Pencil

namespace Sec

variable (P : Pencil)

lemma uni_injective : Function.Injective (uni (Q := P)) := P.uEquiv.injective

@[simp] lemma uni_zero : (0 : P.USec).uni = 0 := P.uEquiv.map_zero

@[simp] lemma uni_uMon (m) : (P.uMon m).uni = Finsupp.single m 1 := by
  classical
  ext n
  simp [uni_apply, Pencil.uMon, Finsupp.single_apply, funext_iff]

@[simp] lemma uni_one : (1 : P.USec).uni = Finsupp.single P.mOne 1 := uni_uMon P _

lemma uni_uMon_mul_uMon (m n) : (P.uMon m * P.uMon n).uni = P.times m n := by
  ext r
  rw [uni_apply, Pencil.uMon, Pencil.uMon, coeff_ofMon_mul_ofMon, Fintype.prod_unique]

variable {P} (s t : P.USec)

@[simp] lemma uni_add : (s + t).uni = s.uni + t.uni := P.uEquiv.map_add s t
@[simp] lemma uni_neg : (-s).uni = -s.uni := P.uEquiv.map_neg s
@[simp] lemma uni_sub : (s - t).uni = s.uni - t.uni := P.uEquiv.map_sub s t
@[simp] lemma uni_smul (a : 𝕂) : (a • s).uni = a • s.uni := P.uEquiv.map_smul _ _
@[simp] lemma uni_sum {I : Type*} (T : Finset I) (f : I → P.USec) :
    (∑ i ∈ T, f i).uni = ∑ i ∈ T, (f i).uni := map_sum P.uEquiv _ _

@[simp] lemma uni_eq_zero : s.uni = 0 ↔ s = 0 := map_eq_zero_iff P.uEquiv P.uEquiv.injective

lemma sum_uMon : ∑ m ∈ s.uni.support, s.uni m • P.uMon m = s := by
  apply uni_injective P
  rw [uni_sum]
  simp only [uni_smul, uni_uMon, Finsupp.smul_single, smul_eq_mul, mul_one]
  exact Finsupp.sum_single _

end Sec

namespace Pencil

variable (P : Pencil)
variable {A : Type*} [CommRing A] [Algebra (AlgebraicClosure ℚ) A]

def uEval (f : P.Mon → A) (hf : P.IsEval f) : P.USec →ₐ[𝕂] A :=
  Sec.evalHom (fun _ : Unit => P) (fun _ => f) (fun _ => hf)

@[simp] lemma uEval_uMon (f : P.Mon → A) (hf) (m) :
    P.uEval f hf (P.uMon m) = f m := by
  rw [uEval, Sec.evalHom_apply, uMon, Sec.eval_ofMon, Fintype.prod_unique]

lemma uEval_apply (f : P.Mon → A) (hf) (s) :
    P.uEval f hf s = Finsupp.linearCombination 𝕂 f s.uni := by
  conv_lhs => rw [← s.sum_uMon]
  simp [Finsupp.linearCombination_apply, Finsupp.sum]

def uExpansion (p : P.Point) : P.USec →ₐ[𝕂] 𝕂⟦X⟧ :=
  P.uEval _ (P.isEval_term p)

lemma uExpansion_apply (p s) : P.uExpansion p s = P.expansion p s.uni := by
  rw [uExpansion, uEval_apply]
  rfl

@[simp] lemma uExpansion_uMon (p m) : P.uExpansion p (P.uMon m) = P.term p m :=
  P.uEval_uMon _ _ _

lemma order_unit (s : P.USec) (p) : s.order () p = (P.uExpansion p s).order := by
  simp [Sec.order, uExpansion_apply]

end Pencil

namespace Sec

variable {ι : Type} [Finite ι] (P : ι → Pencil) (i : ι)

def incl : (P i).USec →ₐ[𝕂] Sec P :=
  (P i).uEval _ (isEval_solo P i)

@[simp] lemma incl_uMon (m) :
    incl P i ((P i).uMon m) = ofMon P (MMon.solo P i m) :=
  (P i).uEval_uMon _ _ _

@[simp] lemma incl_uGen (g) : incl P i ((P i).uGen g) = gen P i g := incl_uMon ..
@[simp] lemma incl_uX : incl P i (P i).uX = X P i := incl_uMon ..
@[simp] lemma incl_uY : incl P i (P i).uY = Y P i := incl_uMon ..

lemma coeff_incl (s) :
    (incl P i s).coeff = s.uni.embDomain ⟨MMon.solo P i, MMon.solo_injective _ _⟩ := by
  induction s using induction_on with
  | zero => simp
  | mon m =>
    rw [(P i).ofMon_unit, incl_uMon, coeff_ofMon, uni_uMon, Finsupp.embDomain_single]
    rfl
  | add s t hs ht => simp only [map_add, coeff_add, hs, ht, uni_add, Finsupp.embDomain_add]
  | smul a s hs =>
    rw [map_smul, coeff_smul, hs, uni_smul]
    rw [Finsupp.embDomain_eq_mapDomain, Finsupp.embDomain_eq_mapDomain, Finsupp.mapDomain_smul]

@[simp] lemma coeff_incl_solo (s m) : (incl P i s).coeff (MMon.solo P i m) = s.uni m := by
  rw [coeff_incl]
  exact Finsupp.embDomain_apply_self ..

lemma incl_injective : Function.Injective (incl P i) := by
  intro s t h
  apply uni_injective
  ext
  rw [← coeff_incl_solo P i, ← coeff_incl_solo P i, h]

lemma pure_incl [DecidableEq ι] {s : (P i).USec} {d} (hs : s.Pure (fun _ => d)) :
    (incl P i s).Pure (Pi.single i d) := by
  rw [← s.sum_uMon, map_sum]
  refine pure_sum fun m hm => ?_
  rw [map_smul, incl_uMon]
  have h : (P i).weight m = d :=
    ((s.pure_uni_iff d).mpr hs) m (Finsupp.mem_support_iff.mp hm)
  rw [← h]
  exact (pure_solo P i m).smul _

lemma entire_incl {s : (P i).USec} (hs : s.Entire) : (incl P i s).Entire := by
  rw [← s.sum_uMon, map_sum]
  refine entire_sum fun m _ => ?_
  rw [map_smul, incl_uMon]
  exact (entire_ofMon _ _).smul (by rw [uni_apply]; exact hs _)

end Sec

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
