module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Direction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Split

/-! Euclidean formulas for Wirtinger operators. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage
open Filter Blade Scene Module
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {z : E} {α : E → Blade E}
local notation "S" => Salon E
local notation "M" => Room E
local notation "J" => Turn.std E

lemma SmoothAt.cdv_tensor {u} (h : (M).SmoothAt (Room ℂ) u z) (b : Blade E) (v : CVec E) :
    (M).cdv (fun y => u y • b) z v = v ((M).dv u z) • b := by
  rw [((M).smoothAt_const (Room (Blade E))).cdv_smul h, (M).cdv_const, (M).cdv_complex]
  simp
  rfl

namespace Good
variable (h : (Room E).Good α z)
include h

variable {ι : Type} [Fintype ι]
lemma del_symbol {l : ι → Cov E} {v : ι → CVec E}
    (hs : ∀ a, ∑ i, v i a • l i = (J).blue a) :
    (S).del α z = ∑ i, of (l i) * (M).cdv α z (v i) := by
  refine good_room_induction ?_ ?_ h
  · intro u hu b
    simp only [hu.del_tensor,hu.cdv_tensor]
    rw [← hs,map_sum,Finset.sum_mul]
    simp only [map_smul,smul_mul_assoc,mul_smul_comm]
  · intro a b ha hb ia ib
    rw [map_add,Pi.add_apply,ia,ib]
    have e : (a+b : E → Blade E) = fun y => a y + b y := rfl
    simp only [e,ha.smooth.cdv_add hb.smooth,LinearMap.add_apply,mul_add,Finset.sum_add_distrib]

lemma del_real (b : Basis ι ℝ E) :
    (S).del α z = ∑ i, of ((J).blue (realDual b i)) * fderiv ℝ α z (b i) := by
  rw [h.del_symbol (l := fun i => (J).blue (realDual b i)) (v := fun i => (vec (b i) : CVec E))]
  · apply Finset.sum_congr rfl; intro i _
    exact congrArg (_ * ·) (cdv_vec_room α z (b i))
  · intro a
    simp only [vec_apply,← map_smul, ← map_sum,realDual_sum]

lemma del_plus (b : Basis ι ℝ E) :
    (S).del α z = ∑ i, of (realDual b i) * (M).cdv α z ((J).plus (b i)) :=
  h.del_symbol (fun a => realDual_sum b ((J).blue a))

lemma delbar_symbol {l : ι → Cov E} {v : ι → CVec E}
    (hs : ∀ a, ∑ i, v i a • l i = (J).red a) :
    (S).delbar α z = ∑ i, of (l i) * (M).cdv α z (v i) := by
  refine good_room_induction ?_ ?_ h
  · intro u hu b
    simp only [hu.delbar_tensor,hu.cdv_tensor]
    rw [← hs,map_sum,Finset.sum_mul]
    simp only [map_smul,smul_mul_assoc,mul_smul_comm]
  · intro a b ha hb ia ib
    rw [map_add,Pi.add_apply,ia,ib]
    have e : (a+b : E → Blade E) = fun y => a y + b y := rfl
    simp only [e,ha.smooth.cdv_add hb.smooth,LinearMap.add_apply,mul_add,Finset.sum_add_distrib]

lemma delbar_real (b : Basis ι ℝ E) :
    (S).delbar α z = ∑ i, of ((J).red (realDual b i)) * fderiv ℝ α z (b i) := by
  rw [h.delbar_symbol (l := fun i => (J).red (realDual b i)) (v := fun i => (vec (b i) : CVec E))]
  · apply Finset.sum_congr rfl; intro i _
    exact congrArg (_ * ·) (cdv_vec_room α z (b i))
  · intro a
    simp only [vec_apply,← map_smul, ← map_sum,realDual_sum]

lemma delbar_minus (b : Basis ι ℝ E) :
    (S).delbar α z = ∑ i, of (realDual b i) * (M).cdv α z ((J).minus (b i)) :=
  h.delbar_symbol (fun a => realDual_sum b ((J).red a))

lemma del_coframe {l : ι → Cov E} (hl : (J).Coframe l) :
    (S).del α z = ∑ i, of (l i) * (M).cdv α z ((J).plus (hl.vec i)) :=
  h.del_symbol fun a => hl.sum_blue ((J).blue_mem a)

lemma delbar_coframe {l : ι → Cov E} (hl : (J).Coframe l) :
    (S).delbar α z = ∑ i, of (barCov (l i)) * (M).cdv α z ((J).minus (hl.vec i)) :=
  h.delbar_symbol fun a => hl.sum_red ((J).red_mem a)

lemma contract_del (u : CVec E) :
    contract u ((S).del α z) + (S).del (fun y => contract u (α y)) z =
      (M).cdv α z (u.comp (J).blue) := by
  refine good_room_induction ?_ ?_ h
  · intro f hf b
    rw [hf.del_tensor, hf.cdv_tensor]
    simp only [map_smul,hf.del_tensor,LinearMap.comp_apply]
    rw [contract_mul,contract_of,odd_of]
    simp
  · intro a b ha hb ia ib
    rw [map_add,Pi.add_apply,map_add]
    have e : (a+b : E → Blade E) = fun y => a y + b y := rfl
    simp only [e,map_add,ha.smooth.cdv_add hb.smooth,LinearMap.add_apply]
    rw [← ia, ← ib,
      show (fun y => contract u (a y) + contract u (b y)) =
        ((fun y => contract u (a y)) + (fun y => contract u (b y)) : (S).Form) from rfl,
      map_add,Pi.add_apply]
    abel

lemma cut_del (v : E) :
    Blade.cut v ((S).del α z) + (S).del (fun y => Blade.cut v (α y)) z =
      (M).cdv α z ((J).plus v) := by
  rw [cut_eq]; exact h.contract_del (vec v)

lemma contract_delbar (u : CVec E) :
    contract u ((S).delbar α z) + (S).delbar (fun y => contract u (α y)) z =
      (M).cdv α z (u.comp (J).red) := by
  refine good_room_induction ?_ ?_ h
  · intro f hf b
    rw [hf.delbar_tensor, hf.cdv_tensor]
    simp only [map_smul,hf.delbar_tensor,LinearMap.comp_apply]
    rw [contract_mul,contract_of,odd_of]
    simp
  · intro a b ha hb ia ib
    rw [map_add,Pi.add_apply,map_add]
    have e : (a+b : E → Blade E) = fun y => a y + b y := rfl
    simp only [e,map_add,ha.smooth.cdv_add hb.smooth,LinearMap.add_apply]
    rw [← ia, ← ib,
      show (fun y => contract u (a y) + contract u (b y)) =
        ((fun y => contract u (a y)) + (fun y => contract u (b y)) : (S).Form) from rfl,
      map_add,Pi.add_apply]
    abel

lemma cut_delbar (v : E) :
    Blade.cut v ((S).delbar α z) + (S).delbar (fun y => Blade.cut v (α y)) z =
      (M).cdv α z ((J).minus v) := by
  rw [cut_eq]; exact h.contract_delbar (vec v)

lemma contract_del_plus {u : CVec E} (hu : (J).Plus u) :
    contract u ((S).del α z) + (S).del (fun y => contract u (α y)) z =
      (M).cdv α z u := by
  rw [h.contract_del, show u.comp (J).blue = u from LinearMap.ext hu.blue]

lemma contract_del_minus {u : CVec E} (hu : (J).Minus u) :
    contract u ((S).del α z) + (S).del (fun y => contract u (α y)) z = 0 := by
  rw [h.contract_del, show u.comp (J).blue = 0 from
    LinearMap.ext fun _ => hu _ ((J).blue_mem _), map_zero]

lemma cdv_left (p) (u : CVec E) :
    (M).cdv ((S).left p α : E → Blade E) z u = (J).left p ((M).cdv α z u) :=
  h.smooth.cdv_linear ((J).left p) u

lemma contract_delbar_minus {u : CVec E} (hu : (J).Minus u) :
    contract u ((S).delbar α z) + (S).delbar (fun y => contract u (α y)) z =
      (M).cdv α z u := by
  rw [h.contract_delbar, show u.comp (J).red = u from LinearMap.ext hu.red]

lemma contract_delbar_plus {u : CVec E} (hu : (J).Plus u) :
    contract u ((S).delbar α z) + (S).delbar (fun y => contract u (α y)) z = 0 := by
  rw [h.contract_delbar, show u.comp (J).red = 0 from
    LinearMap.ext fun _ => hu _ ((J).red_mem _), map_zero]

lemma cdv_right (p) (u : CVec E) :
    (M).cdv ((S).right p α : E → Blade E) z u = (J).right p ((M).cdv α z u) :=
  h.smooth.cdv_linear ((J).right p) u

lemma del_cdv (u : CVec E) :
    (S).del (fun y => (M).cdv α y u) z =
    (M).cdv ((S).del α : E → Blade E) z u := by
  refine (J).leftTint.part_ext fun p => ?_
  let a : E → Blade E := (S).left (p-1) α
  have ha : (M).Good a z := h.left_salon _
  have hd : (M).Good ((S).del α) z := Good.del (C := S) h
  have eq : (M).Agree z ((S).left (p-1) (fun y => (M).cdv α y u))
      (fun y => (M).cdv a y u) :=
    h.eventually.mono fun _ hy => (hy.cdv_left _ _).symm
  change (S).left p ((S).del _) z = (J).left p _
  erw [← hd.cdv_left,left_del_eq,left_del_eq,left_apply,(M).d_congr eq,ha.d_cdv]
  exact ha.d.cdv_left p u |>.symm

lemma delbar_cdv (u : CVec E) :
    (S).delbar (fun y => (M).cdv α y u) z =
    (M).cdv ((S).delbar α : E → Blade E) z u := by
  refine (J).rightTint.part_ext fun p => ?_
  let a : E → Blade E := (S).right (p-1) α
  have ha : (M).Good a z := h.right_salon _
  have hd : (M).Good ((S).delbar α) z := Good.delbar (C := S) h
  have eq : (M).Agree z ((S).right (p-1) (fun y => (M).cdv α y u))
      (fun y => (M).cdv a y u) :=
    h.eventually.mono fun _ hy => (hy.cdv_right _ _).symm
  change (S).right p ((S).delbar _) z = (J).right p _
  erw [← hd.cdv_right,right_delbar_eq,right_delbar_eq,right_apply,(M).d_congr eq,ha.d_cdv]
  exact ha.d.cdv_right p u |>.symm

lemma contract_delbar_of_right (hr : ∀ᶠ y in 𝓝 z, (J).Right 0 (α y)) (v : E) :
    contract ((J).minus v) ((S).delbar α z) = (M).cdv α z ((J).minus v) := by
  have e : (M).Agree z (fun y => contract ((J).minus v) (α y)) 0 :=
    hr.mono fun _ hy => (J).right_iff_minus.mp hy v
  rw [← h.contract_delbar_minus ((J).minus_mem v),(S).delbar_congr e,map_zero,
    Pi.zero_apply,add_zero]

lemma delbar_zero
    (hc : (J).Respects (Turn.std (Blade E)) ((M).dv α z)) : (S).delbar α z = 0 := by
  have h0 : ∀ v, (M).cdv α z ((J).minus v) = 0 := (CVec.respects_iff ..).mp hc
  rw [h.delbar_minus (finBasis ℝ E)]
  exact Finset.sum_eq_zero fun _ _ => by rw [h0,mul_zero]

lemma delbar_zero_iff (hr : ∀ᶠ y in 𝓝 z, (J).Right 0 (α y)) :
    (S).delbar α z = 0 ↔ (J).Respects (Turn.std (Blade E)) ((M).dv α z) := by
  refine ⟨fun h0 => (CVec.respects_iff ..).mpr fun v => ?_, h.delbar_zero⟩
  change (M).cdv α z _ = _
  rw [← h.contract_delbar_of_right hr,h0,map_zero]

lemma del_dv (v : E) :
    (S).del (fun y => fderiv ℝ α y v) z =
    fderiv ℝ ((S).del α : E → Blade E) z v := by
  simpa only [cdv_vec_room] using! h.del_cdv (vec v)

lemma del_zero_of_cdv (hc : ∀ v, (M).cdv α z ((J).plus v) = 0) : (S).del α z = 0 := by
  rw [h.del_plus (finBasis ℝ E)]
  exact Finset.sum_eq_zero fun _ _ => by rw [hc,mul_zero]

lemma del_closed_cdv
    (hd : ∀ᶠ y in 𝓝 z, (S).del α y = 0) (u : CVec E) :
    (S).del (fun y => (M).cdv α y u) z = 0 := by
  have e : ((S).del α : E → Blade E) =ᶠ[𝓝 z] (fun _ => (0:Blade E)) := hd
  rw [h.del_cdv,(M).cdv_congr e,cdv_const]; rfl

lemma delbar_dv (v : E) :
    (S).delbar (fun y => fderiv ℝ α y v) z =
    fderiv ℝ ((S).delbar α : E → Blade E) z v := by
  simpa only [cdv_vec_room] using! h.delbar_cdv (vec v)

lemma delbar_zero_of_cdv (hc : ∀ v, (M).cdv α z ((J).minus v) = 0) : (S).delbar α z = 0 := by
  rw [h.delbar_minus (finBasis ℝ E)]
  exact Finset.sum_eq_zero fun _ _ => by rw [hc,mul_zero]

lemma delbar_closed_cdv
    (hd : ∀ᶠ y in 𝓝 z, (S).delbar α y = 0) (u : CVec E) :
    (S).delbar (fun y => (M).cdv α y u) z = 0 := by
  have e : ((S).delbar α : E → Blade E) =ᶠ[𝓝 z] (fun _ => (0:Blade E)) := hd
  rw [h.delbar_cdv,(M).cdv_congr e,cdv_const]; rfl

end Good

lemma delbar_zero_of_holAt (hf : (S).HolAt (Salon (Blade E)) α z) :
    (S).delbar α z = 0 :=
  (good_room_iff.mpr hf.smooth).delbar_zero hf.respects

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage
