module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TT

/-! # Cuts, wellformedness and cost of operations -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P2 SharedCat

variable {I J : Type} {x y z u v : Wrd I}

namespace WKey

/-- The pin cut at one place with uniform duration. -/
def duration (v : Place ℚ) (s : Cut ℝ) : Cut Pole :=
  ⟨(s : ℝ) • Pole.atBase v, smul_nonneg s.2 (fun _ => Set.indicator_nonneg
    (fun _ _ => zero_le_one) _)⟩

@[simp] lemma coe_duration (v : Place ℚ) (s : Cut ℝ) :
    (duration v s : Pole) = (s : ℝ) • Pole.atBase v := rfl

def cuts : WKey I → List (Cut (TT I))
  | glob => []
  | edge i j e => [LegTwist.edgeCut i j e]
  | pin i v s => [LegTwist.pinCut i (duration v s)]

def WF : WKey I → Prop
  | edge i j e => i ≠ j ∧ (e : Seam).Compact
  | _ => True

variable (i j : I) (e : Cut Seam) (v : Place ℚ) (s : Cut ℝ)

@[simp] lemma cuts_glob : (glob : WKey I).cuts = [] := rfl
@[simp] lemma cuts_edge : (edge i j e).cuts = [LegTwist.edgeCut i j e] := rfl
@[simp] lemma cuts_pin : (pin i v s).cuts = [LegTwist.pinCut i (duration v s)] := rfl
@[simp] lemma wf_glob : (glob : WKey I).WF := trivial
@[simp] lemma wf_edge : (edge i j e).WF ↔ i ≠ j ∧ (e : Seam).Compact := Iff.rfl
@[simp] lemma wf_pin : (pin i v s).WF := trivial

lemma WF.reaxis {k : WKey I} (hk : k.WF) {σ : I → J} (h : Function.Injective σ) :
    (k.reaxis σ).WF := by
  cases k with
  | edge => exact ⟨h.ne hk.1, hk.2⟩
  | glob | pin => trivial

end WKey

/-- Cost contribution of one entry. -/
def wEntry (i : I) (P : Pole) (L : Leg) : TT I :=
  LegTwist.unary i P + LegTwist.oneLeg i L

def wCost (l : List (I × Pole × Leg)) : TT I :=
  (l.map fun a => wEntry a.1 a.2.1 a.2.2).sum

@[simp] lemma wEntry_unary (i : I) (P : Pole) : wEntry i P 0 = LegTwist.unary i P := by
  simp [wEntry]
@[simp] lemma wEntry_oneLeg (i : I) (L : Leg) : wEntry i 0 L = LegTwist.oneLeg i L := by
  simp [wEntry]

@[simp] lemma wCost_nil : wCost ([] : List (I × Pole × Leg)) = 0 := rfl

@[simp] lemma wCost_cons (a : I × Pole × Leg) (l) :
    wCost (a :: l) = wEntry a.1 a.2.1 a.2.2 + wCost l := by simp [wCost]

@[simp] lemma wCost_append (l l' : List (I × Pole × Leg)) :
    wCost (l ++ l') = wCost l + wCost l' := by simp [wCost]

namespace WAtom

def cost (a : WAtom x y) : TT I := wCost a.fee

def WF (a : WAtom x y) : Prop :=
  a.key.WF ∧ ∀ c ∈ a.fee, 0 ≤ c.2.1 ∧ c.2.1.IsPin

lemma WF.reaxis {a : WAtom x y} (ha : a.WF) {σ : I → J} (h : Function.Injective σ) :
    (a.reaxis σ).WF := by
  refine ⟨ha.1.reaxis h, fun c hc => ?_⟩
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
  exact ha.2 d hd

@[simp] lemma cost_left (a : WAtom x y) (w : Wrd I) : (a.left w).cost = a.cost := rfl
@[simp] lemma cost_right (a : WAtom x y) (w : Wrd I) : (a.right w).cost = a.cost := rfl
@[simp] lemma wf_left (a : WAtom x y) (w : Wrd I) : (a.left w).WF ↔ a.WF := Iff.rfl
@[simp] lemma wf_right (a : WAtom x y) (w : Wrd I) : (a.right w).WF ↔ a.WF := Iff.rfl

end WAtom

namespace WOp

def cuts (f : WOp x y) : List (Cut (TT I)) :=
  f.keys.flatMap WKey.cuts

def cost (f : WOp x y) : TT I :=
  WOp.rec (motive := fun _ _ _ => TT I) (fun a => a.cost) (fun _ => 0) (fun _ _ => (· + ·)) f

def WF (f : WOp x y) : Prop := f.All (fun a => a.WF)

variable (a : WAtom x y) (f : WOp x y) (g : WOp y z) (k : WOp u v) (w : Wrd I)

@[simp] lemma cuts_atom : (atom a).cuts = a.key.cuts := by simp [cuts]
@[simp] lemma cuts_id : (id w).cuts = [] := rfl
@[simp] lemma cuts_comp : (f.comp g).cuts = f.cuts ++ g.cuts := by simp [cuts]
@[simp] lemma cuts_left : (f.left w).cuts = f.cuts := by simp [cuts]
@[simp] lemma cuts_right : (f.right w).cuts = f.cuts := by simp [cuts]
@[simp] lemma cuts_tensor : (f.tensor k).cuts = f.cuts ++ k.cuts := by simp [cuts]

@[simp] lemma cost_atom : (atom a).cost = a.cost := rfl
@[simp] lemma cost_id : (id w).cost = 0 := rfl
@[simp] lemma cost_comp : (f.comp g).cost = f.cost + g.cost := rfl
lemma cost_eq : f.cost = wCost f.fee := by
  induction f <;> simp_all [WAtom.cost]

@[simp] lemma cost_left : (f.left w).cost = f.cost := by simp [cost_eq]
@[simp] lemma cost_right : (f.right w).cost = f.cost := by simp [cost_eq]
@[simp] lemma cost_tensor : (f.tensor k).cost = f.cost + k.cost := by simp [cost_eq]

@[simp] lemma wf_atom : (atom a).WF ↔ a.WF := Iff.rfl
@[simp] lemma wf_id : (id w).WF := trivial
@[simp] lemma wf_comp : (f.comp g).WF ↔ f.WF ∧ g.WF := Iff.rfl
@[simp] lemma wf_left : (f.left w).WF ↔ f.WF := by simp [WF]
@[simp] lemma wf_right : (f.right w).WF ↔ f.WF := by simp [WF]
@[simp] lemma wf_tensor : (f.tensor k).WF ↔ f.WF ∧ k.WF := by simp [WF]

lemma WF.reaxis {f : WOp x y} (hf : f.WF) {σ : I → J} (h : Function.Injective σ) :
    (f.reaxis σ).WF := by
  rw [WOp.WF, all_reaxis]
  exact All.imp hf fun _ ha => ha.reaxis h

end WOp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
