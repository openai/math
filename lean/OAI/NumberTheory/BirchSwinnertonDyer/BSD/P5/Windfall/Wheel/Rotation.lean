module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Bill.Gate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FinPin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Ward.Price
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel.Key
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel.Sentinel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel.Cog
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Jump
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Paths


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel
open _root_.CategoryTheory CategoryTheory Limits P2 P3 P4 SharedCat Log BSD.Bound
open scoped SharedCat.Cut

variable {α : Type} {b : Budget α} {C : Context} {P : Primary}
    {B : α → AxBlock ℝ Unit} {c c' : α → ℝ}
    (u : Bill C P b B () c)
    (v : Bill C P b B () c')

/-- Two-sided sharp price including actual comparison. -/
def Both {W : Store} {a b : Obj W.O} (x : Ward W a) (y : Ward W b) (f : a ⟶ b) : Prop :=
  ∃ g, x.Match y f g ∧ IsIso g

lemma Both.psm {W : Store} {a b : Obj W.O} {x : Ward W a} {y : Ward W b} {f : a ⟶ b}
    (h : Both x y f) : x.PSM y f :=
  let ⟨_,m,_⟩ := h
  m.psm inferInstance

variable (cash : Bool)

abbrev Stand (p : Cut (OTb b.loose Unit)) (d) :=
  ((u.dress.slot [p]).ward d).opt cash

lemma stand_shows (p : Cut (OTb b.loose Unit)) (d) :
    (Stand u cash p d).Shows :=
  Ward.Shows.opt cash (u.lamp.pin_repr _ _)

private lemma track {g} (m : u.dress.MatchHom v.dress (u.jump v) g)
    (p : Cut (OTb b.loose Unit)) (d) :
    (Stand u cash p d).Match (Stand v cash p d)
      ((Γmap (QSlot.map [p] (u.jump v))).app d)
      ((Obj.change (easeShed C.R b B cash)).map ((Γmap (QSlot.map [p] g)).app d)) := by
  have k : (u.dress.slot [p]).MatchHom (v.dress.slot [p])
      (QSlot.map [p] (u.jump v)) (QSlot.map [p] g) := by
    unfold Dress.MatchHom
    rw [← Sat.ofNat_qslot, ← Sat.ofNat_qslot]
    exact Dress.Match.slot m _
  exact (k.app d).opt _

open Real

private lemma notch (p : PinPrime b.loose.u) (s : Cut (Ctrl b.loose.u ℝ)) {K : ℝ}
    (h : ∀ i, s.val i ≤ K * exp (c i) * log (p.p i)) :
    ∃ (n : ℕ) (t : Cut (Ctrl b.loose.u ℝ)), (n+1) • t = s ∧
      ∀ i, t.val i ≤ exp (c i) / 2 * log (p.p i) := by
  obtain ⟨n,hk⟩ := exists_nat_gt (K*2)
  let z : Ctrl b.loose.u ℝ := ((n:ℝ)+1)⁻¹ • s.val
  have e (i) : z i = ((n:ℝ)+1)⁻¹ * s.val i := rfl
  refine ⟨n,⟨z, fun i => mul_nonneg (by positivity : (0:ℝ) ≤ ((n:ℝ)+1)⁻¹) (s.prop i)⟩,
    Subtype.ext (Ctrl.ext (funext fun i => ?_)), fun i => ?_⟩
  · simp [e]; rw [mul_inv_cancel_left₀ (by positivity)]
  · have l := log_pos (by exact_mod_cast (p.p i).property.one_lt : 1 < (p.p i : ℝ))
    change z i ≤ _
    rw [e,inv_mul_le_iff₀ (by positivity), ← mul_assoc]
    apply (h i).trans
    rw [show ((n:ℝ)+1) * (exp (c i)/2) = (((n:ℝ)+1)/2) * exp (c i) by ring]
    gcongr
    linarith

/-- Jump at a pin: both directions at sharp price. -/
theorem rotation
    (le : c ≤ c') (room : ∀ i, Roomy C (B i) 5)
    (p : PinPrime b.loose.u)
    (odd : ∀ i, (p.p i).val ≠ 2)
    (good : ∀ i, P.obj.GoodAt (p.p i))
    (den : cash = true → Poly b.loose.u (fun i => (p.p i : ℝ)))
    (s : Cut (Ctrl b.loose.u ℝ)) {K : ℝ}
    (h : ∀ i, s.val i ≤ K * exp (c i) * log (p.p i))
    (d) :
    Both (Stand u cash (p.cut () s) d) (Stand v cash (p.cut () s) d)
      ((Γmap (QSlot.map [p.cut () s] (u.jump v))).app d) := by
  obtain ⟨g,m⟩ := Dress.paidHom_iff.mp (u.paid_jump v le)
  refine ⟨_,track u v cash m _ _,?_⟩
  obtain ⟨n,t,rfl,w⟩ := notch p s h
  rw [map_nsmul]
  refine spin_mul g _ u.lamp v.lamp (fun d => ?_) n d
  let a : Haul.Pass b.loose := ⟨p,t,c,c',u.hc,v.hc,le,fun i => by
    rw [min_eq_left (le i), div_le_iff₀ (log_pos (by exact_mod_cast (p.p i).property.one_lt))]
    exact w i⟩
  refine restore (narrow a u v room odd good den d) (track u v cash m _ _)
    (key u v le p t ⟨b.loose_light,u.hc,v.hc,?_⟩ den d)
    (stand_shows ..) (stand_shows ..)
  refine ((lin_log_prime p.bound).poly.div_const 2).of_le' fun i => ?_
  rw [abs_of_nonneg (div_nonneg (t.prop i) (exp_pos _).le),
    min_eq_left (le i), div_le_iff₀ (exp_pos _)]
  exact (w i).trans (by apply le_of_eq; ring)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel
