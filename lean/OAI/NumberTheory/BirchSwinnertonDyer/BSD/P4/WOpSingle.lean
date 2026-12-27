module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOpCost

/-!
# Operation with a single common key

`f.Single k` means its keys are global or are `k` or (for an edge)
its reverse. In particular, the slot with `k.cuts` has all the
required cuts.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P2 SharedCat

variable {I J : Type}

namespace WKey

def rev : WKey I → WKey I
  | glob => glob
  | edge i j e => edge j i (revCut e)
  | pin i v s => pin i v s

variable (k : WKey I)

@[simp] lemma rev_glob : (glob : WKey I).rev = glob := rfl
@[simp] lemma rev_pin (i : I) (v : Place ℚ) (s : Cut ℝ) :
    (pin i v s).rev = pin i v s := rfl
@[simp] lemma rev_edge (i j : I) (e : Cut Seam) :
    (edge i j e).rev = edge j i (revCut e) := rfl
@[simp] lemma rev_rev : k.rev.rev = k := by cases k <;> simp
@[simp] lemma cuts_rev : k.rev.cuts = k.cuts := by cases k <;> simp
@[simp] lemma reaxis_rev (f : I → J) : k.rev.reaxis f = (k.reaxis f).rev := by
  cases k <;> rfl

lemma WF.rev {k : WKey I} (h : k.WF) : k.rev.WF := by
  cases k with
  | glob | pin => trivial
  | edge i j e =>
    refine ⟨Ne.symm h.1, ?_⟩
    obtain ⟨l,hl⟩ := h.2
    refine ⟨l, fun z hz => ?_⟩
    change (e : Seam).transpose z ≠ 0 at hz
    rw [Seam.toProfile_transpose, Profile.transpose_apply] at hz
    simpa using hl (z⁻¹) (right_ne_zero_of_mul hz)

@[simp] lemma wf_rev : k.rev.WF ↔ k.WF :=
  ⟨fun h => by have := h.rev; rwa [rev_rev] at this, WF.rev⟩

end WKey

namespace WOp

variable {x y z u v : Wrd I}

/-- Uses only global atoms or atoms with a single common key (up to orientation). -/
def Single (f : WOp x y) (k : WKey I) : Prop :=
  ∀ l ∈ f.keys, l = .glob ∨ l = k ∨ l = k.rev

variable (a : WAtom x y) (f : WOp x y) (g : WOp y z) (h : WOp u v) (k : WKey I) (w : Wrd I)

@[simp] lemma single_atom : (atom a).Single k ↔
    a.key = .glob ∨ a.key = k ∨ a.key = k.rev := by simp [Single]
@[simp] lemma single_id : (id w).Single k := by simp [Single]
@[simp] lemma single_comp : (f.comp g).Single k ↔ f.Single k ∧ g.Single k := by
  simp [Single, or_imp, forall_and]
@[simp] lemma single_left : (f.left w).Single k ↔ f.Single k := by simp [Single]
@[simp] lemma single_right : (f.right w).Single k ↔ f.Single k := by simp [Single]
@[simp] lemma single_tensor : (f.tensor h).Single k ↔ f.Single k ∧ h.Single k := by
  simp [tensor]

@[simp] lemma single_rev : f.Single k.rev ↔ f.Single k := by simp [Single, or_comm]

lemma single_glob : f.Single .glob ↔ f.cuts = [] := by
  have h : ∀ k : WKey I, k.cuts = [] ↔ k = .glob := by intro k; cases k <;> simp
  simp [Single, cuts, h]

variable {f k g h}

lemma Single.any (hf : f.Single .glob) (k : WKey I) : f.Single k := by
  simp [Single] at hf
  exact fun l hl => .inl (hf l hl)

lemma Single.rev (hf : f.Single k) : f.Single k.rev := (single_rev ..).mpr hf

lemma Single.left (hf : f.Single k) (w : Wrd I) : (f.left w).Single k :=
  (single_left ..).mpr hf

lemma Single.right (hf : f.Single k) (w : Wrd I) : (f.right w).Single k :=
  (single_right ..).mpr hf

lemma Single.comp (hf : f.Single k) (hg : g.Single k) : (f.comp g).Single k :=
  (single_comp ..).mpr ⟨hf,hg⟩

lemma Single.tensor (hf : f.Single k) (hg : h.Single k) : (f.tensor h).Single k :=
  (single_tensor ..).mpr ⟨hf,hg⟩

lemma Single.reaxis (hf : f.Single k) (σ : I → J) :
    (f.reaxis σ).Single (k.reaxis σ) := by
  intro l hl
  rw [keys_reaxis] at hl
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hl
  rcases hf m hm with rfl|rfl|rfl <;> simp

lemma Single.cuts (hf : f.Single k) : f.cuts ⊆ k.cuts := by
  intro d hd
  obtain ⟨m,hm,hd⟩ := List.mem_flatMap.mp hd
  rcases hf m hm with rfl|rfl|rfl
  · simp at hd
  · exact hd
  · rwa [WKey.cuts_rev] at hd

lemma Single.mat_eq (hf : f.Single k) (p : Nat.Primes) {g h : I → GQ}
    (he : k.label g = k.label h) :
    f.mat p g = f.mat p h := by
  induction f with
  | atom a =>
    rw [mat_atom, mat_atom]
    rcases (single_atom ..).mp hf with h'|h'|h'
    · rw [h']; rfl
    · rw [h', he]
    · rw [h']
      congr 1
      cases k with
      | glob => rfl
      | pin => exact he
      | edge =>
        rw [WKey.label_edge, WKey.label_edge] at he
        simpa only [inv_div] using! congrArg Inv.inv he
  | id => rfl
  | comp f g ih jh =>
    obtain ⟨hf,hg⟩ := (single_comp ..).mp hf
    rw [mat_comp, mat_comp, ih hf, jh hg]

end WOp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
