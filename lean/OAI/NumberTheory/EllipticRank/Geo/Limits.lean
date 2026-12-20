module

public import OAI.NumberTheory.EllipticRank.Geo.Inventory
public import OAI.NumberTheory.EllipticRank.Housing.Weight
public import OAI.NumberTheory.EllipticRank.Housing.Activate

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open FW Housing
open scoped Stage Layer Shape Rise Classical

variable {p : Stage}

open Finset

namespace Slot

private theorem payload_formula {d} (z w : ℝ) (t : Tags) (c : Point d) :
    (Cell.payload ⟨z,t,⟨c,fun _ => w⟩⟩) = w^d / z^(d+8) := by
  simp [Cell.payload,Rect.vol]

private theorem scale (j : Layer p) {w z : ℝ} (t : Tags) (c : Point p.e.d)
    {w' z'} (hw : w = j.lift * w') (hz : z = j.lift * z') :
    j.echo * (Cell.payload ⟨z,t,⟨c,fun _ => w⟩⟩) = w'^p.e.d / z'^(p.e.d+8) := by
  have nz : j.lift ≠ 0 := by grows
  rw [payload_formula,hw,hz,j.echo_eq,mul_pow,mul_pow,pow_add]
  field_simp

private def hubLoad (p : Stage) := (p.dust*p.mesh)^p.e.d / p.e.zmin^(p.e.d+8)
private def slotLoad (x : Node p) :=
  (p.dust*x.s.B/x.s.gridN)^p.e.d / (p.e.zmin*x.s.P)^(p.e.d+8)

private theorem hub_scale (j : Layer p) :
    j.echo * j.booth.payload = hubLoad p :=
  scale j _ _ (by rw [Layer.width,Layer.W,mul_assoc]) rfl

private theorem slot_scale (j : Layer p) (x : Node p) :
    j.echo * (x.s.booth j x.grid).payload = slotLoad x :=
  scale j _ _ (by rw [Shape.width, Shape.total, Layer.W, mul_assoc,mul_div_assoc])
    (by rw [Shape.level,Layer.Q,mul_assoc])

private def quota (p : Stage) :=
  (∑ _ : Share p, hubLoad p) +
    ∑ _ : Fin p.copies, ∑ x : Node p, slotLoad x

/-- Equal nominal total mass per layer. -/
private theorem sum_layers (g : Layer p → ℝ) :
    (∑ x : Slot p, g x.layer * x.booth.payload) = ∑ j, g j * quota p := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_sigma]
  conv_lhs =>
    rhs
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Fintype.sum_sigma]
  rw [←sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [quota,mul_add]
  congr 1
  · change (∑ _ : Fin j.echo, ∑ _ : Share p, g j * j.booth.payload) = _
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun _ _ => ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_left_comm,hub_scale]
  · change (∑ _ : Fin j.echo, ∑ _ : Fin p.copies, ∑ x : Node p,
      g j * (x.s.booth j x.grid).payload) = _
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun _ _ => ?_
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_left_comm,slot_scale]

private theorem full :
    p.stock.weight Set.univ = p.height * quota p := by
  rw [Stock.weight_univ]
  change (∑ᶠ x : Slot p, x.booth.payload) = _
  rw [finsum_eq_sum_of_fintype]
  simpa [Layer] using sum_layers (p:=p) (fun _ => 1)

private def last (p : Stage) : Layer p :=
  ⟨p.height-1,by have := NeZero.pos p.height; omega⟩

private theorem last_open (j : Layer p) : j.Open ↔ j ≠ last p := by
  simp only [Layer.Open,last,Ne,Fin.ext_iff]
  omega

private theorem base : p.stock.weight {x : Slot p | x.layer.Open} =
    (p.height - 1 : ℝ) * quota p := by
  let g (j : Layer p) := 1 - (if j = last p then (1:ℝ) else 0)
  change (∑ᶠ x : Slot p, _) = _
  rw [finsum_eq_sum_of_fintype]
  apply Eq.trans (b := ∑ x : Slot p, g x.layer * x.booth.payload)
  · refine sum_congr rfl fun x _ => ?_
    simp only [Set.indicator,Set.mem_ofPred,last_open,stock_place,g]
    split_ifs <;> simp_all
  rw [sum_layers, ← sum_mul]
  simp [g,sum_sub_distrib, Layer]

/-- `Ready` if packed and covering inputs on all non-final layers. -/
theorem bridge_ready {P : Piece p.stock} (pack : P.Packed p.e)
    (inc : ∀ x : Slot p, x.layer.Open → x ∈ P.xs) :
    Ready p.e p.stock p.L⁻¹ P.table := by
  apply pack.ready p.valid p.fits (by grows)
  apply Up.trans_le _ (p.fits.weight_mono p.valid (show {x : Slot p | x.layer.Open} ⊆ P.xs
    from fun x => inc x))
  apply Up.of_linear (p.fits.weight_nonneg p.valid _) (p.fits.weight_nonneg p.valid _)
  have nn := p.fits.weight_nonneg p.valid Set.univ
  rw [full] at nn ⊢
  rw [base,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _
    (nonneg_of_mul_nonneg_right nn (by grows))
  have a : 1 ≤ p.L := by grows
  cash only [a,p.height_rule]

end Slot
end OAI.NumberTheory.EllipticRank.Geo
