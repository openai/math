module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.ScaleDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Holds
public import OAI.NumberTheory.Langlands.Base.Transport
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Glass.GlassActive
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Glass.GlassIncrement
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ScaleDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ScaleSpec
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.Good.SpecUnique
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Deg

/-!
# Validity under degree scaling
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith

namespace ScaleAux

variable [HaveCanSpec] {R : Arith} [Full R]
  (c : {x : ℝ // 0 < x}) [Full (R.scale c)] (v : R.Place)

private theorem sp (A : R.Bundle) (X : A.Cut) {a b a' b' : ℝ}
    (ha : c * a = a') (hb : c * b = b') :
    (v.scale c).canSpec.sp a' b' (A.scale c) X =
      ((v.scales_scale c).reduceIso ha hb A.obj).hom.push (v.canSpec.sp a b A X) := by
  have eq : (v.scale c).canSpec = v.canSpec.scale (v.scales_scale c) :=
    Specialization.Good.unique inferInstance inferInstance
  rw [eq]
  exact v.canSpec.scale_sp (v.scales_scale c) ha hb A X

private abbrev meet (A : R.Bundle) (X Y : A.Cut) (H : ℝ) :=
  v.len (v.canSpec.sp 0 H A X ⊓ v.canSpec.sp 0 H A Y).obj

omit [HaveCanSpec] [Full R] [Full (R.scale c)] in
private theorem down (H) : c * ((Glass.scale c).d * H) = H :=
  mul_inv_cancel_left₀ c.2.ne' _

private theorem cross (A : R.Bundle) (X Y : A.Cut) (H : ℝ) :
    meet v A X Y ((Glass.scale c).d * H) =
      (Glass.scale c).d * meet (v.scale c) (A.scale c) X Y H := by
  unfold meet
  rw [sp c v A X (mul_zero _) (down c H), sp c v A Y (mul_zero _) (down c H)]
  let i := (v.scales_scale c).reduceIso (mul_zero _) (down c H) A.obj
  have e (s) : (v.scale c).len (i.hom.push s).obj = c * v.len s.obj :=
    calc
      _ = (v.scale c).len s.obj :=
        congrArg (· / _) ((R.scale c).deg_push_of_monic i.hom_monic s)
      _ = _ := (v.scales_scale c).len _
  erw [← i.hom_monic.push_inf, e]
  exact (inv_mul_cancel_left₀ c.2.ne' _).symm

private theorem sp_le (A : R.Bundle) (X Y : A.Cut) (a b : ℝ)
    (h : v.canSpec.sp ((Glass.scale c).d * a) ((Glass.scale c).d * b) A X ≤
      v.canSpec.sp ((Glass.scale c).d * a) ((Glass.scale c).d * b) A Y) :
    (v.scale c).canSpec.sp a b (A.scale c) X ≤ (v.scale c).canSpec.sp a b (A.scale c) Y := by
  rw [sp c v A X (down c a) (down c b), sp c v A Y (down c a) (down c b)]
  exact Mor.push_mono _ h

omit [HaveCanSpec] [Full R] [Full (R.scale c)] in
private theorem lower (A : R.Bundle) (X : A.Cut) (t : ℝ)
    (h : -A.d X ≤ (((Glass.scale c).d * t : ℝ) : EReal)) :
    -(A.scale c).d X ≤ (t : EReal) := by
  rw [Bundle.scale_d]
  have hc : 0 ≤ ((c : ℝ) : EReal) := EReal.coe_nonneg.mpr c.2.le
  have q := mul_le_mul_of_nonneg_left h hc
  rw [← EReal.coe_mul,down] at q
  simpa using q

end ScaleAux

open ScaleAux

variable [HaveCanSpec] {B : Base} [Full B.R] {K : Set GField} {r w : ℝ}

theorem Hub.works_scale {x : Hub B.R} (h : x.Works B.pal K r w)
    (c : {x : ℝ // 0 < x}) [Full (B.scale c).R] :
    (x.scale c).Works (B.scale c).pal K r w :=
  have hn := (Bundle.scale_neutral c x.X).mpr h.neutral
  have hw : (Glass.scale c).a * w = w := one_mul _
  { neutral := hn
    rank := h.rank
    mult_nonneg := h.mult_nonneg
    width_nonneg := h.width_nonneg
    clear {i} hi := by
      change (x.X.scale c).d (x.L i) = 0
      rw [Bundle.scale_d,h.clear hi,mul_zero]
    rank_L hi := h.rank_L hi
    sup hi hj := h.sup hi hj
    refine hF hK hle f := by
      change x.slot _ ((Glass.scale c).read _) = _
      rw [Glass.read_refine]; exact h.refine hF hK hle ((Glass.scale c).read f)
    active {F} hF := by
      have hr : r * (Glass.scale c).a = r := mul_one _
      rw [← hr]
      refine (Glass.scale c).active (P := x.slot F) (A := B.pal F)
        (X := x.X) (by rw [hw]; exact h.active hF) ?_
        (fun v H f k => cross c ((B.pal F).place v) x.X _ _ H)
        (fun f => lower c x.X _)
      rw [hr]
      exact {
        neutral := hn
        rank := h.rank
        mult_nonneg := h.mult_nonneg
        width_nonneg := h.width_nonneg
        slot_rank f := ((h.active hF).slot_rank ((Glass.scale c).read f)).trans (by
          rw [Glass.mass_read, show (Glass.scale c).a = 1 by rfl, one_mul])
        slot_sup f k := by
          change x.slot F ((Glass.scale c).read _) = _
          rw [Glass.read_sup]; exact (h.active hF).slot_sup .. }
    increment {p _ t a b} h₁ h₂ h₃ h₄ :=
      sp_le c (B.prime p) x.X _ (x.L _) a b (by
        have h' : x.Works B.pal K r ((Glass.scale c).a * w) := by rw [hw]; exact h
        have e := (Glass.scale c).increment h' h₁ h₂ h₃ h₄
        rw [show (Glass.scale c).a * t = t from one_mul _] at e
        exact e) }

theorem Spindle.Valid.scale {s : Spindle B.R} (h : s.Valid B.pal K r)
    (c : {x : ℝ // 0 < x}) [Full (B.scale c).R] :
    (s.scale c).Valid (B.scale c).pal K r :=
  have hw w (g : 0 ≤ w) := Hub.works_scale (x := s.hub w) (h.holds g) c
  { pos := h.pos
    holds g := hw _ g
    push k hF f := h.push k hF ((Glass.scale c).read f)
    shaft :=
      { node g := (hw _ g).toValid
        link k :=
          have l := h.shaft.link k
          ⟨l.epic,l.ker,fun hj => l.push hj⟩
        id g := h.shaft.id g
        comp a b := h.shaft.comp a b } }

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
