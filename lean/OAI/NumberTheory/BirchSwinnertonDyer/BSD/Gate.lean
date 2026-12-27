module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dial
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOpSingle

/-!
# Single gates

Slots on which we lift primitive operations: global, arch pin, or one edge.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open P2 SharedCat Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {α β I J : Type} {b : Budget α} {c : Budget β}

section
variable {P : Type} [AddCommGroup P] [PartialOrder P] [Controls P]
variable {u : α → ℝ} {v : β → ℝ}

namespace SharedCat.Cut

def atIndex (p : Cut (Ctrl u P)) (a : α) : Cut P :=
  ⟨p.val a, p.property a⟩

@[simp] lemma coe_atIndex (p : Cut (Ctrl u P)) (a : α) :
    (p.atIndex a : P) = p.val a := rfl

def onIndex (p : Cut (Ctrl u P)) (r : β → α) (hr : Lin v (u ∘ r)) : Cut (Ctrl v P) :=
  ⟨Ctrl.reindex r hr p.val, fun j => p.property (r j)⟩

@[simp] lemma coe_onIndex (p : Cut (Ctrl u P)) (r : β → α) (hr : Lin v (u ∘ r)) :
    (p.onIndex r hr).val = Ctrl.reindex r hr p.val := rfl

@[simp] lemma atIndex_onIndex (p : Cut (Ctrl u P)) (r : β → α) (hr : Lin v (u ∘ r)) (j : β) :
    (p.onIndex r hr).atIndex j = p.atIndex (r j) := rfl

end SharedCat.Cut

end

namespace P4

variable {T : Type} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]

inductive Gate (b : Budget α) (I : Type)
  | glob
  | arch (i : I) (s : Cut (Ctrl b.u ℝ))
  | edge (i j : I) (e : Cut (Ctrl b.u Seam))

namespace Gate

def WF : Gate b I → Prop
  | .glob | .arch .. => True
  | .edge i j e => i ≠ j ∧ Seam.Short b.u e.val

def key : Gate b I → α → WKey I
  | .glob, _ => .glob
  | .arch i s, a => .pin i (.infinite ratInf) (s.atIndex a)
  | .edge i j e, a => .edge i j (e.atIndex a)

def cut : Gate b I → List (Cut (OTb b I))
  | .glob => []
  | .arch i s => [unaryCut i ((atlas (Ctrl b.u Pole)).cut false s)]
  | .edge i j e => [seamCut i j e]

def cuts (k : Gate b I) (D : Dial b I T) : List (Cut T) := k.cut.map D.cut

def rev : Gate b I → Gate b I
  | .glob => .glob
  | .arch i s => .arch i s
  | .edge i j e => .edge j i (revCut e)

def reindex (k : Gate b I) (r : β → α) (hr : Lin c.u (b.u ∘ r)) : Gate c I :=
  match k with
  | .glob => .glob
  | .arch i s => .arch i (s.onIndex r hr)
  | .edge i j e => .edge i j (e.onIndex r hr)

def reaxis (k : Gate b I) (σ : I → J) : Gate b J :=
  match k with
  | .glob => .glob
  | .arch i s => .arch (σ i) s
  | .edge i j e => .edge (σ i) (σ j) e

variable (i j : I) (s : Cut (Ctrl b.u ℝ)) (e : Cut (Ctrl b.u Seam)) (k : Gate b I)
variable (a : α) (D : Dial b I T)
variable (r : β → α) (hr : Lin c.u (b.u ∘ r)) (σ : I → J)

@[simp] lemma wf_glob : (glob : Gate b I).WF := trivial
@[simp] lemma wf_arch : (arch i s).WF := trivial
@[simp] lemma wf_edge : (edge i j e).WF ↔ i ≠ j ∧ Seam.Short b.u e.val := Iff.rfl

@[simp] lemma key_glob : (glob : Gate b I).key a = .glob := rfl
@[simp] lemma key_arch : (arch i s).key a = .pin i (.infinite ratInf) (s.atIndex a) := rfl
@[simp] lemma key_edge : (edge i j e).key a = .edge i j (e.atIndex a) := rfl

@[simp] lemma cut_glob : (glob : Gate b I).cut = [] := rfl
@[simp] lemma cut_arch : (arch i s).cut = [unaryCut i ((atlas (Ctrl b.u Pole)).cut false s)] := rfl
@[simp] lemma cut_edge : (edge i j e).cut = [seamCut i j e] := rfl

@[simp] lemma cuts_glob : (glob : Gate b I).cuts D = [] := rfl
@[simp] lemma cuts_arch :
    (arch i s).cuts D = [D.cut (unaryCut i ((atlas (Ctrl b.u Pole)).cut false s))] := rfl
@[simp] lemma cuts_edge : (edge i j e).cuts D = [D.cut (seamCut i j e)] := rfl

@[simp] lemma rev_glob : (glob : Gate b I).rev = .glob := rfl
@[simp] lemma rev_arch : (arch i s).rev = .arch i s := rfl
@[simp] lemma rev_edge : (edge i j e).rev = .edge j i (revCut e) := rfl

@[simp] lemma reindex_glob : (glob : Gate b I).reindex r hr = .glob := rfl
@[simp] lemma reindex_arch : (arch i s).reindex r hr = .arch i (s.onIndex r hr) := rfl
@[simp] lemma reindex_edge : (edge i j e).reindex r hr = .edge i j (e.onIndex r hr) := rfl

@[simp] lemma reaxis_glob : (glob : Gate b I).reaxis σ = .glob := rfl
@[simp] lemma reaxis_arch : (arch i s).reaxis σ = .arch (σ i) s := rfl
@[simp] lemma reaxis_edge : (edge i j e).reaxis σ = .edge (σ i) (σ j) e := rfl

@[simp] lemma rev_rev : k.rev.rev = k := by cases k <;> simp
@[simp] lemma key_rev : k.rev.key a = (k.key a).rev := by cases k <;> rfl
@[simp] lemma cut_rev : k.rev.cut = k.cut := by cases k <;> simp
@[simp] lemma cuts_rev : k.rev.cuts D = k.cuts D := by simp [cuts]

@[simp] lemma rev_reaxis : (k.reaxis σ).rev = k.rev.reaxis σ := by cases k <;> rfl
@[simp] lemma rev_reindex : (k.reindex r hr).rev = k.rev.reindex r hr := by cases k <;> rfl
@[simp] lemma key_reaxis : (k.reaxis σ).key a = (k.key a).reaxis σ := by cases k <;> rfl
@[simp] lemma key_reindex (i) : (k.reindex r hr).key i = k.key (r i) := by cases k <;> rfl

lemma cuts_ord : k.cuts (.ord b I) = k.cut := by cases k <;> rfl
lemma cuts_leg : k.cuts (.leg b I) = k.cut.map LegTwist.plainCut := rfl

lemma WF.key {k : Gate b I} (hk : k.WF) : (k.key a).WF := by
  cases k with
  | edge => exact ⟨hk.1, hk.2.compact _⟩
  | _ => trivial

lemma WF.rev {k : Gate b I} (hk : k.WF) : k.rev.WF := by
  cases k with
  | edge => exact ⟨Ne.symm hk.1, hk.2.rev⟩
  | _ => trivial

@[simp] lemma wf_rev : k.rev.WF ↔ k.WF :=
  ⟨fun h => by simpa using h.rev, WF.rev⟩

lemma WF.reindex {k : Gate b I} (hk : k.WF) : (k.reindex r hr).WF := by
  cases k with
  | edge => exact ⟨hk.1, hk.2.reindex r hr⟩
  | _ => trivial

lemma WF.reaxis {k : Gate b I} (hk : k.WF) {σ : I → J} (h : Function.Injective σ) :
    (k.reaxis σ).WF := by
  cases k with
  | edge => exact ⟨h.ne hk.1, hk.2⟩
  | _ => trivial

lemma cuts_eval :
    (k.cuts D).map (TMap.ofHom (D.eval a)).cut = (k.key a).cuts := by
  cases k with
  | glob => rfl
  | arch =>
    simp
    apply Subtype.ext
    simp
    rfl
  | edge =>
    simp
    apply Subtype.ext
    simp
    rfl

lemma cut_reindex :
    (k.reindex r hr).cut = k.cut.map (TMap.ofHom (Twist.reindexHom r hr)).cut := by
  cases k with
  | glob => rfl
  | arch =>
    simp
    apply Subtype.ext
    simp
    rfl
  | edge =>
    simp
    apply Subtype.ext
    simp

end Gate

@[simp] lemma Dial.ord_cut (z : Cut (OTb b I)) : (Dial.ord b I).cut z = z := rfl
@[simp] lemma Dial.leg_cut (z : Cut (OTb b I)) :
    (Dial.leg b I).cut z = LegTwist.plainCut z := rfl

end P4
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
