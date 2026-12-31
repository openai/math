module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.Marked.Sticker
public import OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.WingAPI
import OAI.NumberTheory.Langlands.BlochKato.Price.Wire
import OAI.NumberTheory.Langlands.BlochKato.Price.SoftTags
import OAI.NumberTheory.Langlands.Tensor.Scale

/-!
# Raw activation and its error-tolerant variant

If a pricing room both quotes the scalar price and represents arrow
coupons, the arithmetic category satisfies full activation. Moreover
one can allow errors at a cost controlled by scalar widths.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Lynx

open Price
open Tensor Peak
open scoped Ac

variable {X I : Type} {p : Tensor.Price X ℚ} {D : Room k (Set.univ : Set X)}

public lemma Seal.width (s : Seal p D) (P : Finset X) (ne : P.Nonempty) :
    D.width P = p.width .trivial P := by
  classical
  let F : Format X Bool := Format.diag P ne
  let n (b : Bool) := Mark.tag P b.toNat
  have h (z : (Set.univ : Set X)) (b c : Bool) :
      n b z = n c z ↔ s.m F b z = s.m F c z := by
    rw [s.sep]
    by_cases h : z.val ∈ P
    · cases b <;> cases c <;> simp [F, n, h]
    · simp [F, n, h]
  have cost : D.h (D.pair P D.u D.u) = s.cost F (fun _ => D.u) := by
    rw [show D.pair P D.u D.u = ∑ b, D.label (n b) D.u by
          simp [Pre.pair, Pre.tag, n, add_comm], s.cost_eq]
    apply D.charge.bill_eq
    exact le_antisymm
      (D.bill_relabel _ _ _ (fun z b _ c _ => (h z b c).mpr) (fun _ => D.u))
      (D.bill_relabel _ _ _ (fun z b _ c _ => (h z b c).mp) (fun _ => D.u))
  rw [Room.width, cost, Tensor.Price.width, dite_eq_left ne, show Tariff.trivial.side = (0 : ℝ) from rfl,
      sub_zero]
  congr 1
  have e := s.scalar F D.u (fun _ => 1)
  simp only [map_one, one_smul, D.charge.unit, mul_one] at e
  rw [e]
  change Real.log (wexp _) = (p.eval F _).unbotD _
  cases p.eval F (fun _ => 1) <;> simp

variable {C : Ac.{0}} [Tensor C] [Abel C] [Measured C] [QLinear C]
  {x y : X} {w : ℝ} (m : Marked C w D x y) (s : Seal p D)

include m s

private lemma purchase [Fintype I] {U V : Type} [Fintype U] [Fintype V]
    {S Z W T : C} (F : Format X I) (r : I × U × V → ℚ)
    (b : U → Mor W T) (a : V → Mor S Z) (g : Mor Z W) :
    m.sticker s F (fun i => ∑ u, ∑ v, r (i,u,v) • (a v ≫ₐ g ≫ₐ b u)) ≤
      wexp (p.eval (tie x y F) r) * (len C).rk g ^ w := by
  classical
  rw [← m.scalar]
  refine le_trans ?_ (m.post s _ _ (fun z => b z.2.1) ?local_x)
  case local_x =>
    intro z z' h
    rw [(Format.single_eqAt ..).mp h.2.1 rfl]
  refine le_trans ?_ (m.pre s _ _ (fun z => a z.2.2) ?local_y)
  case local_y =>
    intro z z' h
    rw [(Format.single_eqAt ..).mp h.2.2 rfl]
  refine m.merge s Prod.fst (fun _ _ _ h => h.1) ?_
  intro i
  rw [Fintype.sum_prod_type_right]
  simp [Fintype.sum_prod_type]

public theorem Marked.full : Full C p x y w := by
  intro I U V _ _ _ F t r Z b a g f sig
  have sig' : (fun i => t i • f) =
      (fun i => ∑ u, ∑ v, r (i,u,v) • (a v ≫ₐ g ≫ₐ b u)) := funext sig
  let := Fintype.ofFinite I
  rw [← wexp_le_wexp, wexp_add, wexp_add, wexp_coe_mul, wexp_coe_mul,
      wexp_wlog ((len C).rk_nonneg _), wexp_wlog ((len C).rk_nonneg _),
      ← m.scalar s, sig']
  exact purchase m s F r b a g

variable [Fintype I] {P : Finset X} {F : Format X I}

-- Sticker-price bound with coordinate-wise errors.
private lemma errors {S T : C} (f g : I → Mor S T)
    (hx : x ∈ P) (hy : y ∈ P) (on : ∀ i, (s.m F i).On P)
    {d : ℝ} (dpos : 0 < d) (bound : D.width P ≤ d) :
    m.sticker s F f ^ d⁻¹ ≤ m.sticker s F g ^ d⁻¹ +
      ∑ i, ((len C).rk (f i - g i) ^ w) ^ d⁻¹ := by
  classical
  let l (i : I) (z : Mor S T) := D.label (s.m F i) (m.m.val z)
  let main := ∑ i, l i (g i)
  let v : Option I → D.V := fun j => Option.elim j main (fun i => l i (f i - g i))
  have loc i z : D.Lives P (l i z) := by
    refine ((m.m.lives z).mono ?_).label (on i)
    simp [Set.insert_subset_iff, hx, hy]
  have lives : ∀ j, D.Lives P (v j)
    | none => Pre.Lives.sum (fun i _ => loc i (g i))
    | some i => loc i _
  have decomposition : m.sticker s F f = D.h (∑ j, v j) := by
    simp [Marked.sticker, Seal.cost_eq, Fintype.sum_option, v, main, l]
  rw [decomposition]
  have ha : Active Set.univ P := ⟨⟨_, hx⟩, Set.subset_univ _⟩
  have nn (j) := D.nn (v j)
  have total := (D.h_sum_le_softs ha v lives).trans
    (softs_width_mono (D.width_nonneg ha) nn bound)
  refine (Real.rpow_le_rpow (D.charge.nn _) total (inv_pos.mpr dpos).le).trans_eq ?_
  have h0 : D.h (v none) = m.sticker s F g := (s.cost_eq ..).symm
  have h (i) : D.h (v (some i)) = (len C).rk (f i - g i) ^ w :=
    (D.charge.bill_eq (D.bill_label ..)).trans (m.price _)
  rw [softs_rpow dpos.ne' nn, Fintype.sum_option, h0]
  simp only [h]

public theorem Marked.cushion
    (hx : x ∈ P) (hy : y ∈ P) (on : ∀ i, (s.m F i).On P)
    {d : ℝ} (dpos : 0 < d) (bound : p.width .trivial P ≤ d) :
    Cushion p x y F d⁻¹ C w := by
  intro U V _ _ t r S Z W T b a g f
  rw [← m.scalar s]
  rw [← s.width P ⟨_, hx⟩] at bound
  exact (errors m s _ _ hx hy on dpos bound).trans <|
    add_le_add_left (Real.rpow_le_rpow (m.sticker_nn ..)
      (purchase m s F r b a g) (inv_pos.mpr dpos).le) _

end OAI.NumberTheory.Langlands.BlochKato.TP.Lynx
