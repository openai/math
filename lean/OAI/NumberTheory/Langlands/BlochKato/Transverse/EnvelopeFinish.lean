module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Breaking
public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Axis
public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Projection

/-!
# Prefix projection

All slots assembled. The upper line is exact even on prefixes,
by exact linear scaling along one axis and splicing. For the lower
line, scalar→whole by complementary upper; whole→prefix by
complementary splice upper (again) with a bounded defect.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse

open Section Fam Model _root_.MeasureTheory _root_.Filter
open scoped ENNReal

local notation "e+" => ENNReal.ofReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}

open Gauge TimeGroup Surface

namespace Deck

open Analysis.Langlands

variable {p : Nat.Primes} {c : Corners F} {R : Radar F} {M N : F.Model}

local notation "ν" => legMeasure G p
local notation "μ" => phaseMeasure G p
local notation "κ" => kappa G
local notation "j" => R.j p

variable [F.Sound] [BasicAPI] [AxisAPI] [RRAPI] [SecondCountableTopology G]
variable (k : Deck c R) (hp : p ∈ B.good)

include k hp


variable [OrdinaryAPI] [Scope.RoomAPI] [Scope.SunAPI]
variable {x : F.Generic}

private lemma lane (hx : F.Regular x) {i q t} (h : Hop (B.lane i q t) M N) :
    TipBound R p x M N := by
  have s := h.spec hx
  have l : ∀ᵐ z ∂ν, toll j i M (M.spec N x) z ≤
      e+ (delta (R.axis i p) M (M.spec N x) (eye i z)) := by
    by_cases he : p = q
    · subst q; exact k.axis_toll hp s
    filter_upwards [(k.scan hp).toll_far s.toStep he] with z hz
    rw [hz]; exact bot_le
  filter_upwards [(k.scan hp).tip_bound h.toStep (off_lane B i p q t)
    h.left.adm.finite h.right.adm.finite hx, k.cal.incr_spec hp h.toMove hx,
    k.cal.incr_lane hp s,l] with z b e v u r hr t ht
  rw [e,v,ENNReal.ofReal_mul (factor_nonneg i hr.le)]
  exact (b hr ht).trans (mul_le_mul_right (mul_le_mul_right u _) _)

variable [T2Space G]

private lemma horiz (hx : F.Regular x) {a f} (h : Hop (B.rel f) M N) (hf : Short a f) :
    TipBound R p x M N := by
  have s := h.spec hx
  have b (i) := (k.scan hp).tip_bound h.toStep (i := i) (by simp)
    h.left.adm.finite h.right.adm.finite hx
  filter_upwards [b false,b true,k.cal.incr_spec hp h.toMove hx,k.cal.incr_rel hp s hf,
    k.h_toll hp s hf,k.v_toll hp s hf] with z bh bv e v w u r hr t ht
  rw [e,v,rayFactor]
  rcases le_total 1 (r * Age.u (B.focal a z)) with j₁|j₁
  · rw [min_eq_left j₁, one_mul]
    simpa [factor] using (bh hr ht).trans
      (mul_le_mul_right (mul_le_mul_right w _) _)
  rw [min_eq_right j₁,mul_assoc,ENNReal.ofReal_mul hr.le, ← u]
  exact bv hr ht

lemma upper (h : Move M N) (hx : F.Regular x) : TipBound R p x M N := by
  have xa := (F.rr.regular_good hx).1
  refine h.pieces k.adm (TipBound R p x) span_pos
    (fun _ _ _ _ _ h => k.lane hp hx h)
    (fun a _ _ _ h hf => k.horiz hp hx (a := a) h ⟨rel_pos h.toStep,hf⟩) ?_
  intro X Y Z u v a b
  filter_upwards [a,b,k.cal.incr_nn hp u xa,k.cal.incr_nn hp v xa]
    with z az bz uz vz s hs t ht
  rw [← R.incr_trans z s x X Y,ENNReal.ofReal_add (uz hs.le) (vz hs.le),mul_add]
  exact (cok_trans _ _ (tip_change u.le _) (tip_change v.le _) s t).trans
    (add_le_add (az hs ht) (bz hs ht))

private def LB (R : Radar F) (p : Nat.Primes) (M N P : F.Model) :=
  ∀ᵐ z ∂legMeasure G p, ∀ {s}, 0 < s → Below s
    (fun t => loss (R.j p z) M.val N.val (F.triangle p s t P.val))
    (e+ (R.incr z s ⊤ M N))

private lemma first {P : F.Model} (u : Move M P) (v : Move P N)
    (h : LB R p M N N) : LB R p M P N := by
  filter_upwards [h,(k.upper hp v F.rr.regular_top).top,k.cal.incr_nn hp u F.actual_top,
    k.cal.incr_nn hp v F.actual_top] with z lo up uz vz s hs
  specialize lo hs
  rw [← R.incr_trans z s ⊤ M P, ENNReal.ofReal_add (uz hs.le) (vz hs.le)] at lo
  refine lo.drop ENNReal.ofReal_lt_top fun t ht => ?_
  exact (loss_add _ (show M.val ≤ P.val from u.le) v.le _).symm.trans_le
    (add_le_add le_rfl (up hs ht))

private lemma lower_all (h : Move M N) : LB R p M N N := by
  obtain ⟨d,hd⟩ := h.hop
  have lo : LB R p M (twist d M) (twist d M) := by
    filter_upwards [k.jet.below_scalar k.adm h.left.adm hd.cap hp,
      k.cal.incr_twist k.adm hp h.left hd.cap] with z l e s hs
    rw [e]; exact l hs
  filter_upwards [k.first hp h (hd.rest k.adm).toMove lo] with z l s hs
  refine (l hs).mono ENNReal.zero_lt_top (fun t _ => ?_)
  rw [add_zero]
  exact loss_anti _ _ _ (F.triangle_mono p s t hd.bound)

lemma projection : ProjectionLaws R where
  upper {_} hq {_ _} h {_} hx := k.upper hq h hx
  vertical {_ _} hm hn {_} hf := k.v_total hp hm hn hf
  lower {q} hq {M N} h {x} hx := by
    obtain ⟨u,v⟩ := h.spec hx
    filter_upwards [k.first hq u v (k.lower_all hq h), k.cal.incr_spec hq h hx,
      (k.scan hq).finite (stamp_spec_loss h.le hx h.left.adm.finite h.right.adm.finite)]
      with z lo e fin s hs
    rw [e]
    refine (lo hs).mono fin (fun t _ => ?_)
    rw [add_comm]
    refine ((R.j q z).triangle _ _ _).trans (add_le_add le_rfl ?_)
    rw [sup_comm M.val (N.val ⊓ _), (R.j q z).trim_sup _ le_sup_left]
    exact (R.j q z).anti_right (sup_le_sup (M.tip_le x) le_rfl)

/-- Whole bound in the form needed for AnchorLaws. -/
lemma triangle_cok (h : Move M N) :
    ∀ᵐ z ∂ν, ∀ {s}, 0 < s → ∀ {t}, 0 ≤ t →
      cok (j z) p s M.val N.val t ≤ e+ (t/s * R.incr z s ⊤ M N) := by
  filter_upwards [(k.upper hp h F.rr.regular_top).top] with z hz s hs t ht
  rw [ENNReal.ofReal_mul (div_nonneg ht hs.le)]
  exact hz hs ht

end Deck
end OAI.NumberTheory.Langlands.BlochKato.Transverse
