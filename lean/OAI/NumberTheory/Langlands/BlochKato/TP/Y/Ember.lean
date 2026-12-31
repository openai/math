module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Discount
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Mask
import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Route

/-!
# Static caps as zero-vector coupons
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open ED Shape Cap

variable {R U : Type} [CommRing R] [AddCommGroup U] [Lattice U] [Module ℝ U]
  [IsOrderedAddMonoid U] [PosSMulMono ℝ U]
variable {B : Budget R U} {X : Shape B ℝ}

theorem cache_strip (hr : X.Regular) {p : U} {x : R} (hx : x ∈ cache B p) (a : U) :
    x ∈ X.strip .unit a p 1 0 := by
  have h : (1 : R) ∈ X.strip .unit a 0 1 0 :=
    (X.strip_zero ..).symm ▸ hr.quiet_cone B.quiet.one_mem _ _
  have := hr.static_mul_mem_family hx.1 hx.2 ?_ h
  · simpa [strip,add_comm p] using this
  · exact .inr (by simp)

variable [Algebra K0 R] [Quartic] [Package]

theorem ember {M : ℕ} (hr : X.Regular) (d L : U)
    {a : U} {t : ℝ} (ht : 0 ≤ t)
    {x : Line R} (h : Under (cache B (t • a)) x) :
    X.Discount d L a 0 (0 : Pulse B (J M)) (map B.truncateAlg x) := by
  refine ⟨t,ht,0,map_zero _,?_⟩
  rw [map_zero,sub_zero,zero_smul,zero_add]
  refine h.map _ fun _ hy => hr.truncate_mem_route (I := .unit) ?_
  rw [neg_zero]
  exact cache_strip hr hy _

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
