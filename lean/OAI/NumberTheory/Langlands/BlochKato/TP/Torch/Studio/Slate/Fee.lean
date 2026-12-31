module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Slate.Bright
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Slate.Cut
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Slate.Runs.Action

/-!
# Fee comparisons
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Studio

open ArithmeticIntersections Toric Toric.Axis First OrdFrame
open Filter _root_.Topology OrderDual MPoly _root_.NumberField

variable {g : ℕ} {μ : Type} [Finite μ]

namespace Slate

variable (R S : Slate g μ) (F : GField) (V W : (frame g).Width)

variable {F} {τ : Raw μ U.ultra}
variable {Λ : PlaceTower} (M : Machine (frame g) Λ)
variable [BookAPI] {X Y : Word μ U.ultra}

def fee (f : Profile F.G) (X : Word μ U.ultra) : ℝ :=
  gap (R.cut F W M X) (toDual (M.slot F R.m W f))

variable {f : Profile F.G}

lemma fee_dual (X) : R.fee W M f X =
    gap (M.slot F R.m W f) (ofDual (R.cut F W M X)) :=
  gap_toDual (α := M.Slab F R.m W) (ofDual (R.cut F W M X)) _

lemma fee_whole (full : M.Full) (hf : f.Step) :
    R.fee W M f (R.pad F W) = F.d * debit f.mass (sky W.w) R.lo R.hi := by
  rw [fee_dual,cut_top]
  change gap _ ⊥ = _
  rw [gap,inf_bot_eq,rk_bot, sub_zero, full.slot_rank hf,
    Axes.r,R.rho, debit, sky_width, max_eq_left W.nonneg, min_comm]
  rw [mul_comm (breadth ..), mul_assoc]

variable {R S W V}

lemma fee_le (hx : Legal X) (ex : X ≤ R.pad F W)
    (hy : Legal Y) (ey : Y ≤ R.pad F W) :
    R.fee W M f X ≤ F.d * gapW F X Y + R.fee W M f Y := by
  rw [← cut_gap M hx ex hy ey]
  exact gap_triangle ..

variable {M} [PUnits] (full : M.Full) (hf : f.Step)
include full hf

lemma Bridge.fee (b : R.Bridge S V W F τ) (hx : Legal X) (ex : X ≤ R.pad F V) :
    times τ X ≤ S.pad F W ∧ R.fee V M f X = S.fee W M f (times τ X) := by
  obtain ⟨hw,ht,A,h⟩ := b
  rw [← mask_im,fee_dual,fee_dual]
  refine ⟨((mask τ).im_mono ex).trans h.sends,?_⟩
  rw [← h.push_slot ht hw full hf, Mor.gap_gc, h.pull M hx ex]

lemma compare [InkAPI] [RegularAPI] (hx : Legal X) (ex : X ≤ R.pad F V)
    (hy : Legal Y) (ey : Y ≤ S.pad F W) (ht : Regular τ) (ho : τ ∈ over U.ultra F) :
    R.fee V M f X ≤ F.d * gapW F X (times τ Y) + S.fee W M f Y ∧
    S.fee W M f Y ≤ F.d * gapW F (times τ Y) X + R.fee V M f X := by
  obtain ⟨c,T,L,b,d⟩ := R.bridges_pair S V W ht ho
  have hc := b.2.1.ne
  have hz := hy.times uLate τ
  obtain ⟨ex',fx⟩ := b.fee full hf hx ex
  obtain ⟨ey',fy⟩ := d.fee full hf hy ey
  rw [fx,fy,← gapW_times uLate F hc hx hz, ← gapW_times uLate F hc hz hx, ← times_mul]
  exact ⟨fee_le M (hx.times uLate _) ex' (hy.times uLate _) ey',
    fee_le M (hy.times uLate _) ey' (hx.times uLate _) ex'⟩

variable [InkAPI] [RegularAPI] {q : Pin}

lemma bill_test (hx : Legal X) (ex : X ≤ R.pad F V)
    (hq : q.Through F) (l h : μ → ℝ) (ht : Regular τ) (ho : τ ∈ over U.ultra F) :
    let Y := times τ (book U.ultra F q l h)
    F.d * (debit f.mass q l h - gapW F Y X) ≤ R.fee V M f X ∧
    R.fee V M f X ≤ F.d * (debit f.mass q l h + gapW F X Y) := by
  dsimp only
  rw [mul_sub, mul_add, sub_le_iff_le_add', add_comm (↑F.d * debit ..) (↑F.d * gapW ..)]
  rcases lt_or_ge (Pin.width q) 0 with hn|hn
  · have d : F.d * debit f.mass q l h = R.fee V M f ⊥ := by
      rw [debit, max_eq_right hn.le, min_eq_right f.mass_nonneg,mul_zero,mul_zero,
        fee,cut_bot,gap,bot_inf_eq,sub_self]
    rw [d,book_neg uLate hn,times_bot]
    exact ⟨fee_le M legal_bot bot_le hx ex, fee_le M hx ex legal_bot bot_le⟩
  · let S := custom R.card l h
    let W := (frame g).width (Pin.width q)
    have e : Pin.width (sky W.w) = Pin.width q := (sky_width _).trans (width_w hn)
    obtain ⟨α,ha⟩ := exists_stamp (hq.sub (sky_through W.w _)) (by rw [map_sub,e,sub_self])
    have d : F.d * debit f.mass q l h = S.fee W M f (S.pad F W) := by
      rw [fee_whole S W M full hf,debit,debit,e]
      rfl
    have hm := ha.move uLate
    have y : times (τ * wick U.ultra α) (S.pad F W) = times τ (book U.ultra F q l h) := by
      rw [times_mul,pad,hm.times_book,sub_add_cancel]
      rfl
    rw [d,← y]
    exact (compare full hf hx ex (legal_book uLate) le_rfl
      (ht.mul (ha.regular uLate)) (over_mul ho hm.light.over)).symm

end Slate

end Studio
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
