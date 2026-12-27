module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Cart
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.BoxPush

/-!
# Raw cartesian arrows into injectives
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open Plate CategoryTheory

variable {X Y : Land} {f : Y ⟶ X} {A C : Box X} {B : Box Y}

namespace RawCart
variable {e : (pull f A).raw B}

theorem inj (h : RawCart f e) (b : B.Inj) : A.Inj where
  extend {T S u} du mu t := by
    obtain ⟨v,k⟩ := b.extend ((rp f).deg₀ du) (mu.rp _) (e.comp (rp f t))
    exact ⟨h.lift v, by rw [← h.lift_comp, k, h.lift_rp]⟩

@[reassoc] theorem forward_dcl (h : RawCart f e) {u : C.raw A} (cu : (C.raw A).Cycle u) :
    dcl (h.forward u) = pb f (dcl u) ≫ dcl e := by
  rw [pb_dcl _ cu]
  exact dcl_comp h.closed.cyc ((rp f).cycle cu)

theorem forward_toD (h : RawCart f e) (u : (C.raw A).H) :
    toD (h.forward.H u) = pb f (toD u) ≫ dcl e := by
  induction u using DG.H_induction with
  | _ u cu =>
    rw [DG.Hom.H_cl, toD_cl, toD_cl, h.forward_dcl cu]

/-- Raw pushforward computes derived pushforward on termwise injectives. -/
theorem cart (h : RawCart f e) (b : B.Inj) : Cart f (dcl e) where
  deg := h.closed.deg_dcl
  bij C := by
    refine (((h.inj b).bij_toD C).of_comp_iff _).mp ?_
    have eq :
        (fun u : C ⟶ A => pb f u ≫ dcl e) ∘ toD = toD ∘ h.forward.H :=
      funext fun u => (h.forward_toD u).symm
    rw [eq]
    exact (b.bij_toD _).comp (h.forward.qi_of_bijective (h.bij C)).bijective

@[reassoc]
theorem lift_dcl (h : RawCart f e) (k : Cart f (dcl e))
    {u : (pull f C).raw B} (cu : ((pull f C).raw B).Cycle u) :
    k.lift (dcl u) = dcl (h.lift u) := by
  rw [k.lift_eq_iff, ← h.forward_dcl (h.lift.cycle cu)]
  change _ = dcl (e.comp (rp f (h.lift u)))
  rw [h.fac]

end RawCart

theorem Inj.push (b : B.Inj) (f : Y ⟶ X) : (push f B).Inj :=
  (cartPush ..).inj b

theorem Backend.exists_cart (f : Y ⟶ X) (B : Box Y) :
    ∃ (A : Box X) (e : pull f A ⟶ B), Cart f e :=
  ⟨_, _, ((cartPush ..).cart B.inj_resolve).total₀ B.deg_dcl_embed.inv₀⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
