module
public import OAI.NumberTheory.BSD.C05.Var.Border.Append
import OAI.NumberTheory.BSD.Cat.CutPi

/-!
# The setup for variation

A Setting over a diagram system consists of an initial bordered matrix
and a carrier. Each lane (summand of carrier) has positive mass and a
specified slope from the lane's tangent Schur complement. One component
suffices for our application.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C05

open HeckeWeil.AR ShaFiniteness ShaFiniteness.Stage Term
open scoped Matrix

namespace Cell
variable {ι κ : Type} [Fintype ι]

/-- Tangent Schur complement. `E` adds to the center, `f` face. -/
def faceSlope (B : Cell ι κ) (f : Face ι ℝ) (E : Herm ι ℝ) : Herm κ ℝ :=
  B.D - ((f.eff (B.A + E))⁻¹).push (f.tangent ℝ * B.C)ᵀ

end Cell

namespace Border
variable {ι κ : Bool → Type} [∀ b, Fintype (ι b)]

/-- Lane slope via tangents at offset. -/
def slope (B : Border ι κ) (x : Vtx ι) : DWidth κ :=
  fun b => (B b).faceSlope (x.face.val b) (x.width b)

theorem slope_apply (B : Border ι κ) (x : Vtx ι) (b) :
    B.slope x b = (B b).faceSlope (x.face.val b) (x.width b) := rfl

end Border

variable {M : MarkAlg} {C : Stage}

/-- Initial bordered setup relative to a diagram system.

Use the tensor structure when interpreting the lanes as bundles.
`w` equals the scaled length of each lane (given diagram and tensor volume laws);
`g` is the tangent Schur complement (initial slope). -/
structure Setting (W : Ground M C) (κ : Bool → Type) [∀ b, Fintype (κ b)] extends Plot κ where
  Lane : Type
  [laneFintype : Fintype Lane]
  lane : Lane → Term.Lane C base
  w : Lane → ℝ
  w_pos (i) : 0 < w i
  w_eq (i) : w i = μ₀ * ((lane i).coeff.vol *
    (lane i).offset.face.val.cap (B₀.A + (lane i).offset.width))
  g : Lane → DWidth κ
  g_eq (i) : (lane i).offset.face.val.PD (B₀.A + (lane i).offset.width) →
    g i = B₀.slope (lane i).offset

attribute [instance] Setting.laneFintype

namespace Setting
variable {W : Ground M C} {κ : Bool → Type} [∀ b, Fintype (κ b)] (S : Setting W κ)

theorem pd (i) :
    (S.lane i).offset.face.val.PD (S.B₀.A + (S.lane i).offset.width) := by
  by_contra h
  exact (S.w_pos i).ne' (by rw [S.w_eq, DFace.cap_of_not h, mul_zero, mul_zero])

theorem g_slope (i) : S.g i = S.B₀.slope (S.lane i).offset :=
  S.g_eq i (S.pd i)

variable [C.Tensor]

/-- Bundle of a lane. -/
@[implicit_reducible] def bead (i : S.Lane) : Bundle W := (S.lane i).bundle W

/-- Sum of lanes. -/
@[implicit_reducible] def carrier : Bundle W := Bundle.pi S.bead

theorem bead_good (i) : (S.bead i).Good S.base := (S.lane i).good W

theorem carrier_good : S.carrier.Good S.base := .pi S.bead_good

theorem bead_obj (i) (y : World) :
    (S.bead i).obj y =
      (S.lane i).coeff ⊗ₒ (W y.site.ax).obj (shift (S.lane i).offset y.site y.v) := rfl

theorem carrier_obj (y) :
    S.carrier.obj y = C.pi (fun i => (S.bead i).obj y) := rfl

section Stripe

open Classical in
/-- The cut corresponding to a subset of lanes. -/
def stripe (a : Set S.Lane) : S.carrier.Cut :=
  Bundle.Cut.pi fun i => if i ∈ a then ⊤ else ⊥

theorem mem_stripe {a : Set S.Lane} {y : World} {x : S.carrier.obj y} :
    x ∈ S.stripe a y ↔ ∀ i ∉ a, x i = 0 := by
  classical
  change (∀ i, x i ∈ (if i ∈ a then ⊤ else ⊥ : (S.bead i).Cut) y) ↔ _
  refine forall_congr' fun i => ?_
  by_cases h : i ∈ a <;> simp [h]

theorem stripe_apply (a : Set S.Lane) [DecidablePred (· ∈ a)] (y : World) :
    S.stripe a y = Obj.Cut.pi fun i => if i ∈ a then ⊤ else ⊥ := by
  apply Obj.Cut.ext; intro x
  rw [S.mem_stripe, Obj.Cut.mem_pi]
  refine forall_congr' fun i => ?_
  by_cases h : i ∈ a <;> simp [h]

theorem stripe_univ : S.stripe Set.univ = ⊤ := by
  funext y
  simp [stripe_apply]

theorem stripe_empty : S.stripe ∅ = ⊥ := by
  funext y
  simp [stripe_apply]

theorem stripe_union (a b : Set S.Lane) :
    S.stripe (a ∪ b) = S.stripe a ⊔ S.stripe b := by
  classical
  funext y
  rw [Pi.sup_apply, stripe_apply, stripe_apply, stripe_apply, ← Obj.Cut.pi_sup]
  apply congrArg Obj.Cut.pi
  funext i
  by_cases h : i ∈ a <;> simp [h]

theorem stripe_inter (a b : Set S.Lane) :
    S.stripe (a ∩ b) = S.stripe a ⊓ S.stripe b := by
  classical
  funext y
  rw [Pi.inf_apply, stripe_apply, stripe_apply, stripe_apply, ← Obj.Cut.pi_inf]
  apply congrArg Obj.Cut.pi
  funext i
  by_cases h : i ∈ a <;> simp [h]

theorem stripe_singleton [DecidableEq S.Lane] (i : S.Lane) :
    S.stripe {i} = (Bundle.single S.bead i).range := by
  funext y
  change S.stripe _ _ = (Obj.single (fun j => (S.bead j).obj y) i).range
  rw [stripe_apply, ← Obj.Hom.map_top, Obj.Cut.single_map_eq_pi]
  apply congrArg Obj.Cut.pi
  funext j
  rcases eq_or_ne j i with rfl|hne
  · simp
  · simp [hne]

theorem len_stripe (a : Finset S.Lane) (y) :
    len (S.stripe a y) = ∑ i ∈ a, ((S.bead i).obj y).vol := by
  classical
  rw [stripe_apply, Obj.Cut.len_pi, ← Finset.sum_filter_of_ne (p := (· ∈ a))]
  · simp
    exact Finset.sum_congr rfl fun i hi => by rw [ite_eq_left hi]; rfl
  · intro i _ h
    by_contra hi
    exact h (by simp [hi])

theorem len_stripe_singleton (i : S.Lane) (y) :
    len (S.stripe {i} y) = ((S.bead i).obj y).vol := by
  simpa using S.len_stripe {i} y

/-- Projecting an element of a singleton stripe loses no length. -/
theorem len_eval_map {i} {U : S.carrier.Cut} (h : U ≤ S.stripe {i}) (y) :
    len ((Bundle.eval S.bead i).map U y) = len (U y) := by
  have he : U y ⊓ (Bundle.eval S.bead i y).ker = ⊥ := by
    apply le_bot_iff.mp
    intro x hx
    obtain ⟨hu, hk⟩ := Obj.Cut.mem_inf.mp hx
    change x = 0
    funext j
    rcases eq_or_ne j i with rfl|hne
    · exact Obj.Hom.mem_ker.mp hk
    · exact S.mem_stripe.mp (h y hu) j hne
  have rank := (Bundle.eval S.bead i y).rank (U y)
  rw [he, Obj.Cut.len_bot, add_zero] at rank
  exact rank

end Stripe
end Setting
end OAI.NumberTheory.BSD.C05
