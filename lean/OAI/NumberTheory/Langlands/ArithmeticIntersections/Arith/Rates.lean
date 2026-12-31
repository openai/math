module

public import OAI.NumberTheory.Langlands.Air
public import OAI.NumberTheory.Langlands.Kindle
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength.Tariff
public import OAI.NumberTheory.Langlands.DiffusePencil
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SampleSeq
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormPrices
import OAI.NumberTheory.Langlands.FundamentalCurve.Reading.HeightTheory
import OAI.NumberTheory.Langlands.ED.Squares

/-!
# Arithmetic proof of optimal rates, via system prices
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open FundamentalCurve Trop ED Division Forms

lemma charge_of_lat
    {k A L : Type} [Field k] [CommRing A] [Algebra k A] [Lattice L] [Nonempty L]
    (E : Edifice k A L) (w : LatticeData k A L)
    (deg : ∀ x y, E.d y - E.d x = w.deg y - w.deg x)
    (reach : ∀ x y, E.reach x y = w.binds x y)
    (a b : A) (X : System k A) (hX : X.sub = Submodule.span k {a,b}) :
    E.Charge a b (w.alpha X.term) := by
  have h (x y) : X.sub ≤ w.binds x y ↔ a ∈ E.reach x y ∧ b ∈ E.reach x y := by
    rw [hX, Submodule.span_le, reach]
    rw [Set.insert_subset_iff, Set.singleton_subset_iff]
    rfl
  refine ⟨?_,?_⟩
  · intro x y ha hb
    rw [deg]
    exact w.alpha_le ((h x y).mpr ⟨ha,hb⟩)
  · intro ε hε
    rw [w.alpha_term]
    have : ∃ x, w.gain X x ≤ w.low X + ε := by
      by_contra! hh
      exact (lt_add_of_pos_right (w.low X) hε).not_ge
        (w.le_low (fun a => (hh a).le))
    obtain ⟨x,hx⟩ := this
    obtain ⟨ha,hb⟩ := (h x _).mp ((w.act_le X x _).mp le_rfl)
    exact ⟨x,_,ha,hb,by rw [deg]; exact hx⟩

variable {k : Type} [Field k] [Division] [Algebra K0 k] [Points k] [Points.FramesAPI k]
  {R : Arith}

public theorem rateLaw
    [HaveDiffuse] [Uncountable k] [Points.HeightAPI k]
    [R.Coherent] {ℓ : TorsionLength R} (hℓ : ℓ.FullTariff)
    (s : k →+* R.k) : RateLaw s where
  nib {A} {x} hx many _ _ p W a := by
    refine ⟨p.nib_coprime W a, ?_⟩
    have hp := hℓ.priced s x.carrier.form
    have := hp.regular
    have := hp.carries
    have h : x.carrier.form.On x.act := ⟨hx.rat,many⟩
    have he := h.beta_fixed hℓ.toTariff hx.rat.ok (fee := x.meter.height)
      (by rw [hℓ.fee]; intro; rfl)
    have e : 2 * x.q (p.phi a) =
        (h.lat hℓ.toTariff).alpha (p.system W a).term := by
      erw [Signal.q,Meter.q,hx.rat.ok.q_lift (p.lift_system W a),he,map_rat_smul]
      norm_num [Rat.smul_def, ← mul_assoc]
    rw [e]
    refine charge_of_lat _ _ (fun u v => ?_) (fun u v => ?_) _ _ _ (p.sub_system W a)
    · rw [h.full_deg hℓ, h.full_deg hℓ]
      change v.val.deg / R.rank x.carrier.gen - u.val.deg / R.rank x.carrier.gen = _
      ring
    · rw [h.binds]
      rfl

open Laws

public theorem kindling [Laws] (s : k →+* R.k) [Signal.Prices s] [RateLaw s] :
    Brief.Kindling s := by
  intro x hx
  let y : Brief s := ⟨_, x.frame.map x.act.inc.hom, x.act.openAir⟩
  refine ⟨y, hx.openAir, x.act.inc, ⟨hx.air_wide, ?_⟩, x.act.matches_inc,
    (x.frame.phi_map ..).symm, rfl⟩
  intro i
  have h := (hx.rate y.frame (tw i) (Pi.single () 1)).charge
  simp only [Framed.nib,sqS_single,sqT_single,Framed.eval_castArrow] at h
  rw [show (Pi.single () 1 : Unit → GaussRat) = 1 by funext ⟨⟩; simp] at h
  simp only [Framed.first, Framed.second, letterS,letterT,Framed.eval_castArrow]
  exact h

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
