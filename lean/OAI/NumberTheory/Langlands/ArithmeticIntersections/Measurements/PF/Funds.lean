module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Settlement
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Stretch

/-!
# Settlements are funded

Apply the product formula at scaled support positions. Homogeneity puts
the scaling factor on the outside of the price.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF
open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed Arith
open scoped Ac NNReal PrimeCentral
variable {B : Base} {N L M : Type}
variable [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable {X : Roster B N} {r : Account}

namespace Settlement

open Analysis.Langlands

variable (d : Settlement X r L) [Finite L]

private abbrev total (j : d.I) := ∑ᶠ l, d.f l j

private lemma expected_le (S : Station X) (y : S.samples.Pack L) {p : Nat.Primes} (hp : p ∈ r.E)
    (hy : d.payment S p ≤ y p) :
    X.Q.expected (post B p) d.A d.C d.F d.a d.total (d.x p) ≤ S.samples.av p y := by
  let w := post B p
  let z := d.x p
  let g (i : X.world p) := wExtend ((X.Q.loc w i).placed d.A d.C d.F d.a
    (fun j => atPlace w (d.total j)) z)
  have e : (fun j => atPlace w (d.total j)) =
      (fun j => ∑ᶠ l, (d.localMotion p).f l j) :=
    funext fun j => atPlace_finsum w (fun l => d.f l j)
  have h : Allowed (C := w.val.L) Bundle.BoundedSlopes
      (d.A.retime z.tin) (d.C.retime z.tout) (z.format d.F d.a) z.score
      (fun j => atPlace w (d.total j)) := by
    erw [e]
    exact ((d.localMotion p).legal (d.measured p hp)).total
  have hm : LowerSemicontinuous g := (X.law.regular w).lsc h
  refine ((X.extendsLaw p).eIntegral_le hm.measurable.aemeasurable).trans ?_
  have k (i) : (d.payment S p i).price = g i := by
    unfold g
    erw [e]
    exact (X.localD p i).price_token ((d.localMotion p).legal (d.measured p hp))
  exact (X.μ p).upper_mono fun i => (k i).symm.le.trans (Probe.price_mono (hy i))

variable [Desk B]

set_option backward.isDefEq.respectTransparency.types false in
omit [SlopeTensor B.R] [∀ v : B.ground, v.val.Central] in
private lemma route (r : Account) :
    ∃ t : Tour B.ground r.E, t.bonus = 0 ∧
      (∀ p, t.spot p = post B p) ∧ (∀ p, t.wt p = 1) ∧ t.total = r.E.card := by
  have hc : (0:ℝ) + ∑ p : r.E, (post B p).val.weight = r.E.card := by
    simp [Desk.weight]
  refine ⟨⟨fun p => post B p, ?_, 0, le_rfl, hc.symm ▸ r.card_pos⟩, rfl,
    fun _ => rfl, fun p => Desk.weight _, hc⟩
  exact fun _ _ e => Subtype.ext (Desk.injective (congrArg Subtype.val e))

omit [Desk B] in
private lemma accepts {t : Tour B.ground r.E}
    (tb : t.bonus = 0) (ts : ∀ p, t.spot p = post B p)
    (tw : ∀ p, t.wt p = 1) (tt : t.total = r.E.card) :
    t.Accepts X.f.m d.A d.C d.F d.total (r.t • d.z) d.z
      (fun p => d.x p) d.D (fun j p => d.b j p) 0 := by
  have h := d.motion.valid_smul d.legal r.pos.le
  refine
    { source := d.legal.source
      target := d.legal.target
      layout := ?_
      zscores := h.scores
      yscores := d.legal.scores
      xscores := fun p => (d.measured _ p.property).scores
      zruns := h.total.runs
      yruns := fun _ => d.legal.total.runs
      xruns := ?_
      symmetric := d.symmetric
      budget := fun j =>
        ⟨budget_finsum (fun l => d.budget l j),d.bounded j,
         fun p => by rw [ts]; exact d.split j _ p.property⟩
      pays := ?_ }
  · simp only [tt,tb,tw,zero_smul,zero_add,one_smul]
    change _ • (r.t • d.z.layout) = _
    rw [smul_smul, mul_comm _ r.t]
    exact d.layout.trans (Finset.sum_attach r.E (fun p => (d.x p).layout)).symm
  · intro p j
    rw [ts]
    dsimp only [total]
    erw [atPlace_finsum (post B (p : Nat.Primes)) (fun l => d.f l j)]
    exact (d.measured p p.property).total.runs j
  · intro j
    simp only [tt,tb,tw,Tour.outside,zero_mul,one_mul,zero_add,add_zero]
    rw [show (r.t • d.z).score j = r.t * d.z.score j from rfl,
      ← mul_assoc, mul_comm _ r.t]
    have e (g : Nat.Primes → ℝ) : ∑ p : r.E, g p = ∑ p ∈ r.E, g p :=
      Finset.sum_attach r.E g
    rw [e (d.b j), e (fun p => (d.x p).score j)]
    exact d.fees j

omit [Desk B] in
private lemma support_eq {t : Tour B.ground r.E}
    (tt : t.total = r.E.card) :
    wExtend (X.Q.gen.placed (d.A.paint t.color) (d.C.paint t.color) d.F d.a
      d.total (r.t • d.z)) =
    (r.t : EReal) * d.voucher.price := by
  let c : ℝ≥0 := ⟨r.t,r.pos.le⟩
  have col : t.color = c * r.tint := by
    apply NNReal.eq
    rw [t.coe_color, tt, NNReal.coe_mul]
    simp only [Account.tint, Real.coe_toNNReal _ (inv_nonneg.mpr r.rate_pos.le)]
    change _ = r.t * (r.t * r.E.card)⁻¹
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ r.pos.ne', one_mul]
  have hm := d.motion.valid_smul d.legal r.pos.le
  have eq : (d.motion.trial hm).paint t.color =
      (d.play.paint r.tint).stretch c := by
    erw [col, Trial.stretch_paint, Moving.trial_smul]
    exact d.legal
  have k := X.generic.price_stretch X.law.homogeneous (d.play.paint r.tint)
    (show 0 < c from r.pos)
  erw [← eq, Scene.price_ofTrial] at k
  exact k

theorem funded (S : Station X) (y : S.samples.Pack L)
    (h : ∀ p ∈ r.E, d.payment S p ≤ y p) :
    (r.rate : EReal) * d.voucher.price ≤ ∑ p ∈ r.E, S.samples.av p y := by
  obtain ⟨t,tb,ts,tw,tt⟩ := route (B := B) r
  have k := X.law.pf (accepts d tb ts tw tt) d.a
  rw [support_eq d tt, ← mul_assoc, ← EReal.coe_mul, tt, mul_comm _ r.t, tb,
    EReal.coe_zero, zero_mul, zero_add, add_zero] at k
  refine k.trans ?_
  rw [← Finset.sum_attach r.E (fun p => S.samples.av p y)]
  refine Finset.sum_le_sum (s := Finset.univ) fun p _ => ?_
  rw [tw, EReal.coe_one, one_mul, ts]
  exact expected_le d S y p.property (h p p.property)

end Settlement

namespace Station

variable [Desk B] [Finite L] (S : Station X)

theorem Backed.funded {y : S.samples.Pack L} {p : Nat.Primes} {g : Play B N L}
    (h : S.Backed r y p g) (i) :
    (r.rate : EReal) * (S.render g p i).price ≤ ∑ q ∈ r.E, S.samples.av q y := by
  obtain ⟨hg,d,vg,c⟩ := h
  exact (mul_le_mul_of_nonneg_left
    ((S.price_render_le g p i hg).trans (Probe.price_mono vg)) (EReal.coe_nonneg.mpr r.rate_pos.le)
    ).trans (d.funded S y c)

theorem draw_bound (r : Account) (y : S.samples.Pack L) :
    (r.rate : EReal) * S.samples.price (S.bank.draw r y) ≤
      ∑ q ∈ r.E, S.samples.av q y := by
  have k : S.samples.price (S.bank.draw r y) ≤
      ((r.rate⁻¹ : ℝ) : EReal) * ∑ q ∈ r.E, S.samples.av q y := by
    refine S.samples.price_le fun p i => ?_
    simp only [draw_eq, Probe.price_iSup, iSup_le_iff]
    intro g h
    have hh := mul_le_mul_of_nonneg_left (Backed.funded S h i)
      (EReal.coe_nonneg.mpr (inv_nonneg.mpr r.rate_pos.le))
    rwa [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ r.rate_pos.ne', EReal.coe_one,
      one_mul] at hh
  have hh := mul_le_mul_of_nonneg_left k (EReal.coe_nonneg.mpr r.rate_pos.le)
  rwa [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ r.rate_pos.ne', EReal.coe_one,
    one_mul] at hh

end Station
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF
