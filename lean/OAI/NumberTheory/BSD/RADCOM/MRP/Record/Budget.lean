module
public import OAI.NumberTheory.BSD.RADCOM.MRP.Record.Price
public import OAI.NumberTheory.BSD.RADCOM.C05.Perm.Defs
import OAI.NumberTheory.BSD.RADCOM.MRP.Record.Row
import OAI.NumberTheory.BSD.RADCOM.MRP.Record.Control
import OAI.NumberTheory.BSD.RADCOM.MRP.Record.Double
import OAI.NumberTheory.BSD.RADCOM.Cat.Weave.Tensor

/-!
# The fee for a perm object

At a suitable scale D, worst parity bound and shift suffice.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR Finset
open scoped Classical
variable {C : Sheet} {J : Type}


namespace MRP
open PermCharge
variable [C.Length] [C.Complete] [Fintype J] {Λ : Type} [Fintype Λ]

structure Budget (P : PermObj C Λ J) (D b : ℝ) : Prop where
  scale : 0 < D
  pos : 0 < P.X.total.rk
  shift : ∃ L ≥ 0, P.Shift L ∧ 2 * L^2 * Fintype.card J ≤ D^2
  nonneg : 0 ≤ b
  parity_bound (z) :
    P.X.dispSign P.F (fun s => parity (P.π s) z) ^ 2 ≤ (b*D)^2 * P.X.total.rk

namespace Budget
variable [C.Tensor] [C.Rectangle] [C.Reg] [C.ProductLength]
variable {P : PermObj C Λ J} {D b : ℝ}

private def combine (u v : J → C.Arr) : J × Bool → C.Arr
| (i,false) => u i
| (j,true) => v j

@[no_expose] def fee (h : Budget P D b) : Fee C J b where
  val := cost P.X P.π P.F D
  nonneg {Q x} _ _ := by
    obtain ⟨V,_,_,e⟩ := cost_given P.X P.π P.F D Q
    rw [e]
    exact V.price_nonneg _ _ _ h.scale _
  triangle {Q x y} _ hx hy := by
    obtain ⟨V,hv,rfl,e⟩ := cost_given P.X P.π P.F D Q
    rw [e]
    exact hv.price_triangle _ _ _ h.scale hx hy
  left {Q u} _ hu hi := by
    obtain ⟨V,hv,rfl,e⟩ := cost_given P.X P.π P.F D Q
    rw [e]
    apply hv.price_local _ _ _ _ (f := combine u (fun j => (V.pack.r j).id))
    · rintro ⟨i,_|_⟩
      · exact hu i
      · exact ⟨rfl,rfl⟩
    · rintro ⟨i,_|_⟩
      · exact hi i
      · exact Ob.iso_id _
  quadr {Q x y z} _ hx hy hz hxy hyz := by
    obtain ⟨V,hv,rfl,e⟩ := cost_given P.X P.π P.F D Q
    rw [e]
    exact hv.price_quadr _ _ _ _ hx hy hz hxy hyz
  amplify {Q R x y} _ hl hx hy he := by
    obtain ⟨V,hv,rfl⟩ := Q.exists_weave
    obtain ⟨W,hw,rfl⟩ := R.exists_weave
    rw [← Weave.mul_pack, cost_eq _ _ _ _ (hv.mul hw) hy, cost_eq _ _ _ _ hv hx]
    exact hv.price_amp hw _ _ _ h.scale hl hx hy he
  transport {Q R x y} u v _ _ hx hy hu iu hv iv he := by
    obtain ⟨V,g,rfl,e⟩ := cost_given P.X P.π P.F D Q
    obtain ⟨W,f,rfl,e'⟩ := cost_given P.X P.π P.F D R
    rw [e, e']
    refine g.price_transport f _ _ _ _ hx hy (f := combine u v) ?_ ?_ he
    · rintro ⟨i,_|_⟩
      · exact hu i
      · exact hv i
    · rintro ⟨i,_|_⟩
      · exact iu i
      · exact iv i
  triangular {Q x y} _ hx hy h₀ h₁ := by
    obtain ⟨V,hv,rfl,e⟩ := cost_given P.X P.π P.F D Q
    obtain ⟨W,hw,k,e'⟩ := cost_given P.X P.π P.F D (V.pack * Pack.bit)
    rw [e, e']
    exact hv.price_triangular hw k _ _ _ h.scale hx (by rwa [k]) h₀ h₁
  row {Q x} i {_} hl hx hδ he hr := by
    obtain ⟨V,hv,rfl,e⟩ := cost_given P.X P.π P.F D Q
    obtain ⟨L,hL,hs,hn⟩ := h.shift
    rw [e]
    exact hv.price_row hx i he h.pos hL hs hl h.scale hn hδ hr
  controlled {Q p q} hl hp hq := by
    obtain ⟨V,hv,rfl,e⟩ := cost_given P.X P.π P.F D Q
    rw [e]
    refine hv.price_control (p := combine p q) ?_ h.scale h.nonneg hl h.pos h.parity_bound
    rintro ⟨i,_|_⟩
    · exact hp i
    · exact hq i

theorem val_fee (h : Budget P D b) {V : C.Weave (J × Bool)}
    (hv : V.Good) {x} (hx : V.pack.Auto x) :
    h.fee.val V.pack x = V.price P.X P.π P.F D x :=
  cost_eq _ _ _ _ hv hx

theorem cheap (h : Budget P D b) {t : Test C J} (a : Divider t)
    (ht : t.Valid) (hl : t.Live) {ε δ : ℝ}
    (hp : h.fee.Light t.pack a.p ε) (hq : h.fee.Light t.pack a.q ε)
    (he : ε * D ≤ δ / 8) :
    a.Cheap P.X P.π P.F δ := by
  intro k s u
  have l : h.fee.Light t.pack (a.pr k) ε := by cases k; exact hp; exact hq
  have c : t.V.price P.X P.π P.F D (a.mask k s u) ≤ ε := by
    rw [← h.val_fee ht.good ⟨a.mask_on k s u, a.mask_iso k s u⟩]
    unfold Divider.mask
    cases s
    · simpa only [Divider.side, Bool.false_eq_true, ↓reduceIte,
        decide_eq_true_eq] using l.l (fun i => decide (u i ≠ 0))
    · simpa only [Divider.side, ↓reduceIte, decide_eq_true_eq]
        using l.r (fun i => decide (u i ≠ 0))
  have pos := Real.sqrt_pos.mpr (mul_pos (ht.good.rk_total_pos hl) h.pos)
  rw [Weave.price, div_le_iff₀ (mul_pos h.scale pos), ← mul_assoc] at c
  exact c.trans (mul_le_mul_of_nonneg_right he pos.le)

end Budget
end MRP
end OAI.NumberTheory.BSD.RADCOM
