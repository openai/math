module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WTest
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ordinary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TMap

/-!
# Key cuts in sensors

Also `k.withPin t`: change the duration if this is a pin key.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P2 P3 SharedCat

variable {I J : Type}

namespace STw

variable (p : Nat.Primes) (i j : I)

/-- Ordinary pin cut. -/
def ordPin : Cut Pole →+o Cut (STw p I) :=
  (TMap.ofHom ((LegTwist.unary i).comp (ordinary (RefinedPole p)))).cut

@[simp]
lemma coe_ordPin (u : Cut Pole) :
    (ordPin p i u).1 = LegTwist.unary i (ordinary _ u) := rfl

lemma ordPin_apply (u : Cut Pole) :
    ordPin p i u = LegTwist.pinCut i ((TMap.ofHom (ordinary _)).cut u) := rfl

lemma ofTT_cut_pinCut (u : Cut Pole) :
    (TMap.ofHom (ofTT p)).cut (LegTwist.pinCut i u) = ordPin p i u :=
  Subtype.ext (ofTT_unary ..)

lemma ofTT_cut_edgeCut (e : Cut Seam) :
    (TMap.ofHom (ofTT p)).cut (LegTwist.edgeCut i j e) = LegTwist.edgeCut i j e :=
  Subtype.ext (ofTT_pair ..)

end STw

namespace WKey

def scuts (p : Nat.Primes) : WKey I → List (Cut (STw p I))
  | glob => []
  | edge i j e => [LegTwist.edgeCut i j e]
  | pin i v s => [STw.ordPin p i (duration v s)]

variable (k : WKey I) (p : Nat.Primes) (i j : I) (e : Cut Seam) (v : Place ℚ) (s : Cut ℝ)

@[simp] lemma scuts_glob : (glob : WKey I).scuts p = [] := rfl
@[simp] lemma scuts_edge : (edge i j e).scuts p = [LegTwist.edgeCut i j e] := rfl
@[simp] lemma scuts_pin : (pin i v s).scuts p = [STw.ordPin p i (duration v s)] := rfl

@[simp] lemma scuts_rev : k.rev.scuts p = k.scuts p := by cases k <;> simp

lemma scuts_eq : k.scuts p = k.cuts.map (TMap.ofHom (STw.ofTT p)).cut := by
  cases k <;> simp [STw.ofTT_cut_pinCut, STw.ofTT_cut_edgeCut]

def withPin : WKey I → Cut ℝ → WKey I
  | glob, _ => glob
  | edge i j e, _ => edge i j e
  | pin i v _, t => pin i v t

variable (t : Cut ℝ)

@[simp] lemma withPin_glob : (glob : WKey I).withPin t = glob := rfl
@[simp] lemma withPin_edge : (edge i j e).withPin t = edge i j e := rfl
@[simp] lemma withPin_pin : (pin i v s).withPin t = pin i v t := rfl

@[simp] lemma withPin_withPin : (k.withPin s).withPin t = k.withPin t := by cases k <;> rfl
@[simp] lemma label_withPin : (k.withPin t).label = k.label := by cases k <;> rfl
@[simp] lemma rev_withPin : (k.withPin t).rev = k.rev.withPin t := by cases k <;> rfl
@[simp] lemma reaxis_withPin (σ : I → J) :
    (k.withPin t).reaxis σ = (k.reaxis σ).withPin t := by cases k <;> rfl

lemma exists_withPin : ∃ t, k.withPin t = k := by
  cases k <;> simp

@[simp] lemma wf_withPin : (k.withPin t).WF ↔ k.WF := by cases k <;> rfl

@[simp] lemma wfAt_withPin : (k.withPin t).WFAt p ↔ k.WFAt p := by cases k <;> simp

lemma WFAt.withPin {k : WKey I} {p : Nat.Primes} (hk : k.WFAt p) (t : Cut ℝ) :
    (k.withPin t).WFAt p := (wfAt_withPin ..).mpr hk

@[simp] lemma duration_zero : duration v 0 = 0 := Subtype.ext (zero_smul ..)
lemma duration_add : duration v (s+t) = duration v s + duration v t :=
  Subtype.ext (add_smul ..)

lemma duration_mono : Monotone (duration v) := by
  intro s t h x
  exact mul_le_mul_of_nonneg_right h (Set.indicator_nonneg (fun _ _ => zero_le_one) _)

lemma scuts_withPin_mono {s t : Cut ℝ} (h : s ≤ t) :
    ∀ c ∈ (k.withPin t).scuts p, ∃ b ∈ (k.withPin s).scuts p, b ≤ c := by
  cases k with
  | pin i v _ =>
    simp only [withPin_pin, scuts_pin, List.mem_singleton]
    rintro _ rfl
    exact ⟨_, rfl, (STw.ordPin p i).monotone' (duration_mono v h)⟩
  | glob | edge => exact fun _ h => ⟨_,h,le_rfl⟩

end WKey

namespace WOp

variable {x y z u v : Wrd I}

def scuts (f : WOp x y) (p : Nat.Primes) : List (Cut (STw p I)) :=
  f.keys.flatMap (WKey.scuts p)

lemma scuts_eq (f : WOp x y) (p : Nat.Primes) :
    f.scuts p = f.cuts.map (TMap.ofHom (STw.ofTT p)).cut := by
  simp [scuts, cuts, List.map_flatMap, ← WKey.scuts_eq]

variable (f : WOp x y) (g : WOp y z) (l : WOp u v) (a : WAtom x y) (p : Nat.Primes) (w : Wrd I)

@[simp] lemma scuts_atom : (atom a).scuts p = a.key.scuts p := by simp [scuts]
@[simp] lemma scuts_id : (id w).scuts p = [] := rfl
@[simp] lemma scuts_comp : (f.comp g).scuts p = f.scuts p ++ g.scuts p := by simp [scuts]
@[simp] lemma scuts_left : (f.left w).scuts p = f.scuts p := by simp [scuts]
@[simp] lemma scuts_right : (f.right w).scuts p = f.scuts p := by simp [scuts]
@[simp] lemma scuts_tensor : (f.tensor l).scuts p = f.scuts p ++ l.scuts p := by simp [scuts]

lemma Single.scuts {f : WOp x y} {k : WKey I} (hf : f.Single k) (p : Nat.Primes) :
    f.scuts p ⊆ k.scuts p := by
  rw [scuts_eq, k.scuts_eq]
  exact List.map_subset _ hf.cuts

end WOp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
