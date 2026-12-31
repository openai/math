module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Offer
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.CatalystInput.Catalyst
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Fiber
import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Discount.DiscountLemmas

/-!
# Spark to light the radius catalyst

Use blank-base passive estimates on *two* wall fibers against the same actor,
so their difference represents a specified multiple and gets a low coupon
pair. This supplies the hypothesis of the catalyst in the Market.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open ED Pad Filter
open Cap hiding Cost

variable {R D : Type} [CommRing R] [Algebra K0 R]
variable [AddCommGroup D] [Lattice D] [Module ℝ D]
  [IsOrderedAddMonoid D] [PosSMulMono ℝ D]
variable {B : Budget R (Cost D)} [Quartic] [Package]
variable (E : Point) [Module E.R R] [B.toSpectrum.Resonates E] [B.FiniteLength E]

namespace Port

variable {m M : ℕ} {P : Port B (J m)} {f : Fiber m M} {w : Line R}
  {d L : Cost D} {V : ℝ}

structure Blank (P : Port B (J m)) (f : Fiber m M) (w : Line R)
    (d L : Cost D) (V : ℝ) : Prop extends P.Opened E f.point m w d 0 L V where
  sunny : P.score = Shape.sharp B
  bot : (P.booth E (J M) d 1 1).L = ⊥

variable {E} {x : Pulse B (ZMod M)} {y : Pulse B (J M)}

namespace Blank

variable (h : P.Blank E f w d L V)
include h

theorem pew : Pew (P.row E (J M) d 0 1) (B.slot E _ d) := by
  refine ⟨h.ripe _ le_rfl, Eventually.of_forall fun t => ?_⟩
  rw [row,smul_zero,add_zero,h.bot,sup_bot_eq]
  exact ⟨le_rfl,inf_le_right⟩

theorem multiple (hy : P.Picks E f.point d 0 x y)
    (β : J M) (hf : ∀ i, m • f.point i = m • β) :
    m • y = m • offer B E β x := by
  obtain ⟨t,ht,det⟩ := ((show Answers .. from hy).and h.pew.detect).exists
  rw [row, smul_zero,add_zero] at det ht
  apply sub_eq_zero.mp
  apply Submodule.mem_bot (R := E.R) |>.mp
  rw [← h.bot]
  refine det ((Submodule.mem_iInf _).mpr fun i => ?_)
  rw [← LinearMap.smul_apply, ← map_nsmul, ← hf i, map_nsmul,
    LinearMap.smul_apply,← smul_sub]
  exact nsmul_mem (ht i) _

theorem get' (hc : B.Closed) (hx : x ∈ B.slot E _ d) :
    ∃ y ∈ B.slot E _ d, P.Picks E f.point d 0 x y := by
  refine h.pew.get (Eventually.of_forall fun t i => ?_)
  rw [row,smul_zero,add_zero]
  exact offer_mem E hc _ hx

end Blank
end Port

namespace Fare

omit [Quartic] [Package]

variable (p : Fare)

theorem loss_le_big : p.loss ≤ (p.H ^ 64 * p.T / p.m)^2 :=
  pow_le_pow_left₀ (div_nonneg
    (mul_nonneg (pow_nonneg p.Hpos.le _) p.Tpos.le) p.mpos.le)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
      (le_trans (by norm_num) p.big) (by decide)) p.Tpos.le) p.mpos.le) _

theorem price_two {V M : ℝ} (hv : 0 ≤ V) (hm : p.m ≤ M) :
    V*p.price + V*p.price ≤ 64 * V * (1 + Real.log M) / p.H :=
  calc
    _ = 64 * V * 1 / p.H := by unfold price; ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (Real.log_nonneg (by linarith [p.base]))) (by positivity)) p.Hpos.le

end Fare

variable [B.Scalar] [SMulCommClass K0 E.R R]

theorem pilot (A : Chart D) (b : Widths) (M : ℕ) [NeZero M] (hc : B.Closed)
    (serve : ∀ d z, A.wide b (.inl z) d = 1 →
      ∃ l l', Spare A b d z l l' ∧ ∀ m [NeZero m], 2 ≤ m →
        ∃ w : Line R, ∀ f : Fiber m M,
          ∃ P : Port B (J m), P.Blank E f w d (poi z l) (A.vol b d)) :
    CatalystInput A b B E M 64 := by
  intro d z hz
  obtain ⟨l,l',spare,all⟩ := serve d z hz
  refine ⟨l,l',spare,?_⟩
  intro m hm hdiv H r hH hr t input tiny β
  let : NeZero m := ⟨by omega⟩
  obtain ⟨w,openAll⟩ := all m hm
  obtain ⟨f,hf⟩ := Fiber.exists_shift hdiv β
  obtain ⟨f',hf'⟩ := Fiber.exists_shift hdiv 0
  obtain ⟨P,h⟩ := openAll f
  obtain ⟨P',h'⟩ := openAll f'
  obtain ⟨y,hy,picks⟩ := h.get' hc (integer_slot E hc input)
  obtain ⟨y',hy',picks'⟩ := h'.get' hc (integer_slot E hc input)
  let p : Fare := ⟨m,r,H,by exact_mod_cast hm,hr,hH⟩
  have pay := (h.deal hc p rfl tiny input picks).and (h'.deal hc p rfl tiny input picks')

  rw [h.sunny,h'.sunny] at pay
  norm_num only [Nat.cast_ofNat]
  have le : p.m ≤ M := Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos M) hdiv)
  refine (pay.mono (p.price_two h.nonneg le)).imp ?_
  intro g ⟨disc,disc'⟩
  refine ⟨_, g • y, (Budget.mem_slot (E := E) hc).mp
    ((B.slot E _ _).smul_mem (E.of g) hy),
    g • y', (Budget.mem_slot (E := E) hc).mp
      ((B.slot E _ _).smul_mem (E.of g) hy'),
    Shape.Discount.mono disc (Shape.sharp_regular hc) h.spare le_rfl p.loss_le_big,
    Shape.Discount.mono disc' (Shape.sharp_regular hc) h.spare le_rfl p.loss_le_big,
    ?_⟩
  rw [← smul_sub, smul_comm m g, smul_sub m, h.multiple picks β hf,
    h'.multiple picks' _ hf', map_zero, LinearMap.zero_apply, smul_zero,
    sub_zero, offer_label, smul_comm g m]

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
