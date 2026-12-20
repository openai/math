module
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.Retention
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Wt
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product

/-!
# Inserting a spectator in a cut
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Split
open Sheet Sheet.Ob Sheet.Cut Sheet.Arr OAI.NumberTheory.HeckeWeil.AR

variable {C : Sheet} [C.Tensor] [C.Rectangle]
  {P P' B B' Q : C.Ob} {x y : C.Cut}

@[wt] theorem cyl_le_full (B P Q : C.Ob) (x : C.Cut) :
    cyl B P Q x ≤ (P * Q * B).full := by
  unfold cyl
  wt

theorem cyl_eq (hx : x ≤ (P * B).full) (Q : C.Ob) :
    cyl B P Q x = (P.id * B.swap Q).map (x * Q.full) := by
  rw [cyl, ← map_swap_mul hx le_rfl, ← map_comp, swap_mul_left]
  rwₒ [← comp_assoc, ← comp_mul_id, swap_swap, ← id_mul, id_comp]

@[simp] theorem cyl_bot (B P Q : C.Ob) : cyl B P Q ⊥ = ⊥ := by simp [cyl]

theorem cyl_prod (hx : x ≤ P.full) (hy : y ≤ B.full) (Q : C.Ob) :
    cyl B P Q (x * y) = x * Q.full * y := by
  rwₒ [cyl, ← mul_assoc, map_mul_id, map_swap_mul]

@[simp] theorem cyl_full (B P Q : C.Ob) :
    cyl B P Q (P * B).full = (P * Q * B).full := by
  rw [full_mul, cyl_prod le_rfl le_rfl, ← full_mul, ← full_mul]

theorem cyl_one (hx : x ≤ (P * B).full) : cyl B P 1 x = x := by
  rwₒ [cyl, full_one, one_mul, swap_one_left, ← id_mul, map_id, inf_of_le_left]

theorem cyl_mono (h : x ≤ y) : cyl B P Q x ≤ cyl B P Q y :=
  map_mono _ (mul_le_mul' le_rfl h)

theorem cyl_sup (B P Q : C.Ob) (x y : C.Cut) :
    cyl B P Q (x ⊔ y) = cyl B P Q x ⊔ cyl B P Q y := by
  unfold cyl
  rw [mul_sup_cut, map_sup]

theorem cyl_inf [C.FlatRects] (hx : x ≤ (P * B).full) (hy : y ≤ (P * B).full) (Q : C.Ob) :
    cyl B P Q (x ⊓ y) = cyl B P Q x ⊓ cyl B P Q y := by
  unfold cyl
  rwₒ [mul_inf_cut le_rfl hx hy, Arr.Mono.map_inf]

theorem cyl_mul_right (hx : x ≤ (P * B).full) (hy : y ≤ B'.full) (Q : C.Ob) :
    cyl (B * B') P Q (x * y) = cyl B P Q x * y := by
  unfold cyl
  rwₒ [id_mul, ← mul_assoc, ← mul_assoc, map_mul_id]

private theorem rotate {X Y Z : C.Ob} {U V : C.Cut} (h : U*V ≤ ((X*Y)*Z).full) :
    U*V ≤ (X*(Y*Z)).full := by rw [← mul_assoc]; exact h

attribute [local wt low] rotate

theorem cyl_mul_left (hx : x ≤ P.full) (hy : y ≤ (P' * B).full) (Q : C.Ob) :
    cyl B (P * P') Q (x * y) = x * cyl B P' Q y := by
  rwₒ [cyl_eq, cyl_eq, id_mul, mul_assoc, mul_assoc, map_id_mul]

theorem cyl_cyl (hx : x ≤ (P * B).full) (Q R : C.Ob) :
    cyl B (P * Q) R (cyl B P Q x) = cyl B P (Q * R) x := by
  rwₒ [cyl_eq, cyl_eq, ← map_mul_id (Y := R), ← map_comp]
  rwₒ [cyl_eq, full_mul, swap_mul_right, id_mul_comp, id_mul]
  simp only [mul_assoc]

theorem cyl_cyl' (hx : x ≤ (P * B).full) (Q R : C.Ob) :
    cyl (R * B) P Q (cyl B P R x) = cyl B P (Q * R) x := by
  unfold cyl
  rwₒ [← map_id_mul (X := Q), ← map_comp, full_mul, swap_mul_left, comp_mul_id, id_mul]
  simp only [mul_assoc]

theorem map_swap_cyl (hx : x ≤ (P * B).full) (Q : C.Ob) :
    (P.swap Q * B.id).map (cyl B P Q x) = Q.full * x := by
  rwₒ [cyl, ← map_comp, ← comp_mul_id, swap_swap, ← id_mul, map_id, inf_of_le_left]

theorem map_cyl {f g : C.Arr} (hf : f :ₒ P ⟶ P') (hg : g :ₒ B ⟶ B')
    (hx : x ≤ (P * B).full) (Q : C.Ob) :
    (f * Q.id * g).map (cyl B P Q x) = cyl B' P' Q ((f * g).map x) := by
  unfold cyl
  rwₒ [← map_id_mul (X := Q), ← mul_assoc Q.id, ← map_comp, ← map_comp,
    ← comp_mul_comp, ← comp_mul_comp, swap_nat_on (show Q.id :ₒ Q ⟶ Q by wt) hf,
    comp_id, id_comp]

theorem map_spec_cyl_eq {Q' : C.Ob} {k : C.Arr} (hk : k :ₒ Q ⟶ Q')
    (hx : x ≤ (P * B).full) :
    (P.id * k * B.id).map (cyl B P Q x) =
      (Q'.swap P * B.id).map (k.im * x) := by
  rwₒ [cyl, ← map_comp, ← comp_mul_id, ← swap_nat_on hk (show P.id :ₒ P ⟶ P by wt),
    comp_mul_id, map_comp, mul_assoc k, ← id_mul, map_mul_id]
  rw [← hk.src]
  rfl

theorem map_spec_cyl {Q' : C.Ob} {k : C.Arr} (hk : k :ₒ Q ⟶ Q')
    (hx : x ≤ (P * B).full) :
    (P.id * k * B.id).map (cyl B P Q x) ≤ cyl B P Q' x := by
  rw [map_spec_cyl_eq hk hx, cyl]
  exact map_mono _ (mul_le_mul' (by wt) le_rfl)

theorem map_epi_spec_cyl {Q' : C.Ob} {k : C.Arr} (hk : k :ₒ Q ⟶ Q') (he : k.Epi)
    (hx : x ≤ (P * B).full) :
    (P.id * k * B.id).map (cyl B P Q x) = cyl B P Q' x := by
  rw [map_spec_cyl_eq hk hx, he.im, hk.tgt]; rfl

variable [C.Length]

omit [C.Tensor] [C.Rectangle] in
theorem dist_map_mono {f : C.Arr} (hf : f.Mono) (hx : x ≤ f.src.full) (hy : y ≤ f.src.full) :
    dist (f.map x) (f.map y) = dist x y := by
  rwₒ [Cut.dist_eq, Cut.dist_eq, d1_eq_sub, d1_eq_sub, ← map_sup, ← hf.map_inf,
    hf.len_map, hf.len_map]

variable [C.ProductLength]

theorem len_cyl (hx : x ≤ (P * B).full) (Q : C.Ob) :
    len (cyl B P Q x) = len x * Q.rk := by
  rwₒ [cyl, Arr.Mono.len_map, Cut.len_mul le_rfl hx]
  exact mul_comm _ _

theorem dist_cyl (hx : x ≤ (P * B).full) (hy : y ≤ (P * B).full) (Q : C.Ob) :
    dist (cyl B P Q x) (cyl B P Q y) = dist x y * Q.rk := by
  rwₒ [cyl, cyl, dist_map_mono, Cut.dist_mul_left le_rfl hx hy]
  exact mul_comm _ _

end OAI.NumberTheory.BSD.RADCOM.Split
