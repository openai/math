module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Current.Tide
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ProbeHigh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Sounder.Send
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.Shift

/-!
# The colength estimate with spectators

An unprojected bound with implicit constant (depending on slot
and twist), enough to control error rates on measured sections
at any live regular slot.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Current
open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Common.Hodge MeasureTheory Filter
open scoped SharedCat.Cut

attribute [local irreducible] QSlot

variable {p : Nat.Primes} {n : ℕ}
variable {I : Type} [Finite I] [LinearOrder I] {x y : I}
variable {M D : Type*} [Category* M] [Preadditive M] [Category* D] [Abelian D] [LengthInf D]
  {Q : Obj M ⥤ D} [Q.Additive] {c : ℝ}
variable {X : Sh I (Twist I (RefinedPole p) Seam) (Obj M)}

local notation "T" => Twist I (RefinedPole p) Seam

namespace Layer

variable (L : Layer n Q c X x y)

open Cyc RankCalc

section Price

variable {C : Type*} [Category* C] [Abelian C] [Length C] {U V : C}

/-- Colength grows at most linearly in y mesh-mass. -/
def Fare (b : Bi p → End U) : Prop :=
  ∃ R : ℝ, 0 ≤ R ∧ ∀ (A : Cyc.Chart p) u,
    len (kernel (b (A.P false u)).coeHom) ≤ R * A.emp u (fun _ => 1)

lemma Fare.epi {b : Bi p → End U} {b' : Bi p → End V} (h : Fare b) (f : U ⟶ V) [Epi f]
    (e : ∀ z, f ≫ (b' z).coeHom = (b z).coeHom ≫ f) : Fare b' := by
  obtain ⟨R, r, h⟩ := h
  refine ⟨R, r, fun A u => le_trans ?_ (h A u)⟩
  let z := A.P false u
  have d := rk_le_rk_comp_add_len_cokernel (b z).coeHom f
  rw [← e, rk_of_epi f, rk_epi_comp, len_cokernel] at d
  rw [len_kernel, len_kernel, sub_le_iff_le_add']
  exact d

lemma Fare.mono {ι : Type} [Finite ι] {W : ι → C}
    {b : Bi p → End U} {b' : ∀ i, Bi p → End (W i)}
    (h : ∀ i, Fare (b' i)) (f : ∀ i, U ⟶ W i)
    (m : ∀ (V : C) (k : V ⟶ U), (∀ i, k ≫ f i = 0) → k = 0)
    (e : ∀ i z, (b z).coeHom ≫ f i = f i ≫ (b' i z).coeHom) : Fare b := by
  choose R r h using h
  let := Fintype.ofFinite ι
  refine ⟨∑ i, R i, Finset.sum_nonneg fun i _ => r i, fun A u => ?_⟩
  let z := A.P false u
  let g i := kernel.lift _ (kernel.ι (b z).coeHom ≫ f i)
    (by rw [Category.assoc, ←e i z, kernel.condition_assoc, zero_comp])
  have : Mono (biproduct.lift g) := by
    constructor
    intro V k l hk
    rw [←sub_eq_zero, ←cancel_mono (kernel.ι (b z).coeHom), zero_comp]
    apply m
    intro i
    have fac : g i ≫ kernel.ι _ = kernel.ι _ ≫ f i := kernel.lift_ι ..
    rw [Category.assoc, ←fac, ←biproduct.lift_π g i, Category.assoc, ←Category.assoc,
      Preadditive.sub_comp, hk, sub_self, zero_comp]
  apply (len_le_of_mono (biproduct.lift g)).trans
  rw [len_biproduct, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => h i A u

end Price

open QSlot (Live Regular)
variable {qs : List (Cut (Twist I (RefinedPole p) Seam))}

/-- Listen to Bi. -/
abbrev receipt (l : Live X (pins p x y) qs) (r : Regular X qs) (t) :=
  (L.S.listen _ r t _ l).comp L.bi

def Paying : Prop :=
  ∀ a b t, Fare (L.receipt (box_live a b) (L.box_regular a b) t)

structure Buoyant : Prop extends L.Calm where
  pay : L.Paying

lemma buoyant (xy : Twins x y) (falls : L.FallsLaw) : L.Buoyant where
  toCalm := L.calm xy falls
  pay := by
    intro a b t
    have := L.c_nonneg xy
    have pos := Phase.period_pos p
    refine ⟨c * (a * Phase.period p) * Phase.period p, by positivity, fun A u => ?_⟩
    have h := L.loss_product xy MeasurableSet.univ pos.le (.of_forall fun z _ => z.2.delta_le)
      A u a b t
    rw [loss, crop_eq, Events.univ, mul_one, map_one, End.coeHom_one, rk_id,
      probReal_univ, mul_one, ←mul_assoc] at h
    rw [len_kernel]
    exact h

variable {L}

set_option backward.isDefEq.respectTransparency false in
lemma Buoyant.fare (h : L.Buoyant) (l : Live X (pins p x y) qs) (r : Regular X qs) (t) :
    Fare (L.receipt l r t) := by
  obtain ⟨a, ka⟩ := killed_exponent l .fst
  obtain ⟨b, kb⟩ := killed_exponent l .snd
  have i : QSlot.Restr X (box p x y a b) qs := by
    intro d hd
    rcases List.mem_cons.mp hd with rfl|m
    · exact ka.mono (expPin_le_window ..)
    rw [List.mem_singleton.mp m]
    exact kb.mono (expPin_le_window ..)
  have := L.setting.left
  obtain ⟨u, le, epi, mono⟩ := (L.setting.mat r).toIsWeak.detect_high Q
    (L.epi_high (L.box_regular a b) r i) t
  let g j := L.S.send r r (.inc (le j))
  have hu j : Fare (L.receipt l r (u j)) :=
    have := epi j
    (h.pay a b (u j)).epi (L.S.send _ _ (QSlot.Step.self.mpr i))
      (fun w => L.S.send_listen ..)
  refine Fare.mono hu g ?_ (fun j w => (L.S.send_listen ..).symm)
  intro B k hk
  ext
  change k.hom = 0
  apply mono.right_cancellation
  rw [zero_comp]
  ext j
  rw [Category.assoc, biproduct.lift_π, zero_comp]
  have eq := congrArg (·.hom) (hk j)
  unfold g at eq
  rw [ObjectProperty.FullSubcategory.comp_hom, Sounder.hom_send, QSlot.Step.sections_map] at eq
  exact eq

end Layer
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Current
