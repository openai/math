module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.AwaySite

/-!
# From tiny to polynomial finite-pin repayment

It suffices to show the single-step toll (charge) for tiny durations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory SharedCat P2 BSD.Bound Log Rail Route Station

variable {I α : Type} {b : Budget α}

namespace PinPrime

variable (P : PinPrime b.u) {c d : α → ℝ}
variable (light : b.Light) (hc : Lin b.u c) (hd : Lin b.u d)

include light hc hd

/-- Repayment charge for tiny pins. -/
def charge : Toll b :=
  ⟨fun i => (P.p i : ℤ) ^ dilate (P.p i) (c i) (d i),
    light.scaledModerate_iff.mpr <| (expLin_pow_dilate hc hd P.bound).moderate.congr
      (fun _ => by simp)⟩

@[simp] lemma charge_val (i) :
    (P.charge light hc hd).val i = (P.p i : ℤ) ^ dilate (P.p i) (c i) (d i) := rfl

lemma charge_pos (i) : 0 < (P.charge light hc hd).val i :=
  pow_pos (Int.natCast_pos.mpr (P.p i).property.pos) _

end PinPrime

variable [Finite I] [LinearOrder I]
variable {R : Realization} [R.World] {B : α → AxBlock ℝ I}

/-- The finite-pin repayment theorem for one letter and axis on the given plot. -/
def Model.Tickets (M : Model R) (b : Budget α) (B : α → AxBlock ℝ I)
    (a : Letter) (j : I) :=
  ∀ (P : PinPrime b.u) {c d s}
    (hs : Affordable b c d s)
    (_ : ∀ i, a.Before (c i) (d i))
    (_ : M.Valid b B (fun i => .ins a j (c i)))
    (_ : M.Valid b B (fun i => .ins a j (d i))) {w} (_ : M.Valid b B w),
    (M.station b B).Repays [P.cut j s] (hs.toll P ^ a.height)
      (fun i => (WOp.cutoff a j (c i) (d i)).right (w i))

/-- Repayment theorem for tiny durations at one-step charge. -/
def Model.Rush (M : Model R) (b : Budget α) (B : α → AxBlock ℝ I)
    (a : Letter) (j : I) :=
  ∀ (P : PinPrime b.u) {c d : α → ℝ} {s : Cut (Ctrl b.u ℝ)}
    (_ : Tiny c d s)
    (_ : ∀ i, a.Before (c i) (d i))
    (hc : M.Valid b B (fun i => .ins a j (c i)))
    (hd : M.Valid b B (fun i => .ins a j (d i))) {w} (_ : M.Valid b B w),
    (M.station b B).Repays [P.cut j s] (P.charge hc.light_ins hc.lin_ins hd.lin_ins)
      (fun i => (WOp.cutoff a j (c i) (d i)).right (w i))

namespace Model


variable {M : Model R} {a : Letter} {j : I}

private lemma mono_iso {C : Type*} [Category* C] {X Y : C} {f : X ⟶ Y} (_ : IsIso f) :
    Mono f := inferInstance

lemma tickets_of_rush (ht : a.height = 1)
    (rush : ∀ {β : Type} (r : β → α), M.Rush (b.comp r) (fun i => B (r i)) a j) :
    M.Tickets b B a j := by
  intro P c d s h before hc hd w hw
  let E : Edge h.length → α := Sigma.fst
  let q := P.charge h.light h.lin_c h.lin_d
  have toll : h.toll P = q.powBy h.poly_length := by
    apply Subtype.ext
    funext i
    simp [q,repay,pow_mul,Affordable.length]
  rw [ht, pow_one, toll]
  refine h.repays (.ofPrime P) j ((M.distance j before hc hd).has_right hw)
    (M.single (hc.mul hw) (P.cut j s)) (M.single (hd.mul hw) (P.cut j s)) q
    (fun i => (P.charge_pos _ _ _ i).ne') P.hits_ne ?_ ?_
    (M.single ((hc.mul hw).comp E) _) (M.single ((hd.mul hw).comp E) _)
  · intro t u hu
    exact mono_iso (P.iso_act _ j s u before ((M.distance j before hc hd).has_right hw)
      (M.single (hc.mul hw) _) (M.single (hd.mul hw) _) t hu)
  · exact rush E (P.reindex E (.refl _)) h.tiny (fun i => before _) (hc.comp E)
      (hd.comp E) (hw.comp E)

lemma returns_of_tickets (h : ∀ a j, M.Tickets b B a j) :
    (M.station b B).Returns where
  repays_right P a j := h a j P

end Model
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
