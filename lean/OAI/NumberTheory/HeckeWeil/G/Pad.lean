module
public import OAI.NumberTheory.HeckeWeil.G.Route

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

/-!
# Spectator tapes

Points live on registers A. Supposing we attach a spectator tape T,
a point on A ▣ T is called mobile if the two ways to pad it into
A ▣ T ▣ T (use the front or the back spectator, tensoring in a zero)
agree. Equivalently it is immaterial how we pad it into any larger tape.
-/

namespace Dup
open OAI.NumberTheory.HeckeWeil.AR Web Filter
open scoped Topology

variable {F : Frame} {A B C S T U V : F} {W : Web F}

/-- A padding of registers. -/
structure Pad (A B : F) where
  rest : F
  via : (A ▣ rest) ⟶ᵍ B

namespace Pad

def left (A B : F) : Pad A (A ▣ B) := ⟨B, F.id _⟩

def right (A B : F) : Pad B (A ▣ B) := ⟨A, F.swap B A⟩

def iso (g : A ⟶ᵍ B) : Pad A B := ⟨_, F.unitor _ ≫ᵍ g⟩

def trans (p : Pad A B) (q : Pad B C) : Pad A C :=
  ⟨_, (F.assoc ..)⁻¹ᵍ ≫ᵍ p.via ⊠ᵍ F.id _ ≫ᵍ q.via⟩

def par (p : Pad A S) (q : Pad B T) : Pad (A ▣ B) (S ▣ T) :=
  ⟨_, F.shuffle .. ≫ᵍ p.via ⊠ᵍ q.via⟩

def after (p : Pad S T) (A : F) : Pad (A ▣ S) (A ▣ T) :=
  ⟨_, F.assoc .. ≫ᵍ F.id A ⊠ᵍ p.via⟩

def flow (p : Pad A B) (x : W A) : W B := p.via ▷ᵍ (x ⊗ᵍ 0)

/-- Placement of the tape, leaving the front register alone. -/
abbrev run (p : Pad S T) (x : W (A ▣ S)) : W (A ▣ T) :=
  (p.after A).flow x

section
variable (p : Pad A B)

@[simp] lemma flow_zero : p.flow (0 : W A) = 0 := by simp [flow]

@[simp] lemma dist_flow (x y : W A) : dist (p.flow x) (p.flow y) = dist x y := by
  simp [flow]

lemma isometry : Isometry (p.flow (W := W)) :=
  Isometry.of_dist_eq p.dist_flow

lemma inj : Function.Injective (p.flow (W := W)) := p.isometry.injective

@[simp] lemma size_flow (x : W A) : size (p.flow x) = size x := by simp [flow]

@[simp] lemma center_flow (x : W A) : Center (p.flow x) ↔ Center x := by simp [flow]
end

lemma run_eq (p : Pad S T) (x : W (A ▣ S)) :
    p.run x = (F.id A ⊠ᵍ p.via) ▷ᵍ F.assoc _ _ _ ▷ᵍ (x ⊗ᵍ 0) := by
  exact W.act_seq ..

@[simp] lemma run_ten (p : Pad S T) (x : W A) (y : W S) :
    p.run (x ⊗ᵍ y) = x ⊗ᵍ p.flow y := by simp [run_eq, flow]

@[simp] lemma run_left (T : F) (x : W (A ▣ S)) :
    (left S T).run x = F.assoc A S T ▷ᵍ (x ⊗ᵍ 0) := by simp [run_eq, left]

@[simp] lemma run_right (S : F) (x : W (A ▣ T)) :
    (right S T).run x =
      (F.id _ ⊠ᵍ F.swap _ _) ▷ᵍ F.assoc A T S ▷ᵍ (x ⊗ᵍ 0) := by rw [run_eq]; rfl

@[simp] lemma run_iso (g : S ⟶ᵍ T) (x : W (A ▣ S)) :
    (iso g).run x = (F.id A ⊠ᵍ g) ▷ᵍ x := by
  unfold iso; rw [run_eq]
  dsimp
  route_via F.unitor _

lemma run_trans (p : Pad S T) (q : Pad T U) (x : W (A ▣ S)) :
    (p.trans q).run x = q.run (p.run x) := by
  unfold trans
  rw [run_eq, run_eq, run_eq]; dsimp
  route_via (F.assoc ..)⁻¹ᵍ
  rw [inv_act_eq_iff, act_assoc, ten_zero]

lemma run_act (p : Pad S T) (g : A ⟶ᵍ B) (x : W (A ▣ S)) :
    p.run ((g ⊠ᵍ F.id _) ▷ᵍ x) = (g ⊠ᵍ F.id _) ▷ᵍ p.run x := by
  rw [run_eq, run_eq]
  route_via

end Pad

/-- Independent of placement of tape T in any larger tape. -/
def Mobile (x : W (A ▣ T)) : Prop :=
  ∀ {U} (p q : Pad T U), p.run x = q.run x

lemma Mobile.pad {x : W (A ▣ T)} (hx : Mobile x) (p : Pad T U) :
    Mobile (p.run x) := by
  intro _ q r
  rw [← Pad.run_trans, ← Pad.run_trans]
  exact hx ..

lemma pure_mobile (x : W A) : Mobile (x ⊗ᵍ W.o T) := by intro _ p q; simp [o]

lemma isClosed_mobile : IsClosed {x : W (A ▣ T) | Mobile x} := by
  simp only [Mobile, Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun p => isClosed_iInter fun q =>
    isClosed_eq (p.after _).isometry.continuous (q.after _).isometry.continuous

private lemma back_pad (x : W (A ▣ T))
    (h : (Pad.left T T).run x = (Pad.right T T).run x) (p : Pad T U) :
    (Pad.left T U).run x = (Pad.right T U).run (p.run x) := by
  calc
    _ = (p.after T).run ((Pad.left T T).run x) := by
      unfold Pad.after
      rw [Pad.run_left, Pad.run_left, Pad.run_eq]
      dsimp
      symm
      route_via F.assoc .. ≫ᵍ F.id _ ⊠ᵍ p.via
    _ = (p.after T).run ((Pad.right T T).run x) := by rw [h]
    _ = _ := by
      unfold Pad.after
      rw [Pad.run_right, Pad.run_right, Pad.run_eq, Pad.run_eq]
      dsimp
      route_via F.assoc .. ≫ᵍ F.id _ ⊠ᵍ F.swap _ _ ≫ᵍ (F.assoc ..)⁻¹ᵍ
      rw [inv_act_eq_iff, act_assoc, ten_zero]

lemma mobile_iff (x : W (A ▣ T)) :
    Mobile x ↔ (Pad.left T T).run x = (Pad.right T T).run x := by
  refine ⟨fun h => h .., fun h U p q => ?_⟩
  exact ((Pad.right T U).after A).inj ((back_pad x h p).symm.trans (back_pad x h q))

/-- Tensor points using separate tapes. -/
def weave (x : W (A ▣ S)) (y : W (B ▣ T)) : W ((A ▣ B) ▣ S ▣ T) :=
  F.shuffle .. ▷ᵍ (x ⊗ᵍ y)

lemma Pad.run_weave (p : Pad S U) (q : Pad T V) (x : W (A ▣ S)) (y : W (B ▣ T)) :
    (p.par q).run (weave x y) = weave (p.run x) (q.run y) := by
  unfold weave par
  rw [run_eq, run_eq, run_eq]
  dsimp
  symm
  route_via F.shuffle ..

lemma Mobile.weave {x : W (A ▣ S)} {y : W (B ▣ T)} (hx : Mobile x) (hy : Mobile y) :
    Mobile (weave x y) := by
  rw [mobile_iff]
  have h := congrArg₂ Dup.weave ((mobile_iff x).mp hx) ((mobile_iff y).mp hy)
  rw [← Pad.run_weave, ← Pad.run_weave] at h
  generalize Dup.weave x y = z at *
  unfold Pad.par Pad.left Pad.right at h
  rw [Pad.run_eq, Pad.run_eq] at h
  dsimp at h
  rw [Pad.run_left, Pad.run_right]
  apply (W.act_isometry (F.id _ ⊠ᵍ F.shuffle S T S T)).injective
  refine Eq.trans ?_ (h.trans ?_) <;> route_via

/-! The filter of large tapes. -/

scoped instance : Preorder F where
  le S T := Nonempty (Pad S T)
  le_refl S := ⟨Pad.iso (F.id S)⟩
  le_trans _ _ _ h k := h.elim fun p => k.elim fun q => ⟨p.trans q⟩

scoped instance : IsDirectedOrder F where
  directed S T := ⟨S ▣ T, ⟨Pad.left S T⟩, ⟨Pad.right S T⟩⟩

scoped instance : Nonempty F := ⟨F.unit⟩

/-- We arrange (via ultralimit) that countably many tapes
can always be padded into a common tape. -/
class Rich (F : Frame) : Prop where
  bound (T : ℕ → F) : ∃ U, ∀ n, T n ≤ U

end OAI.NumberTheory.HeckeWeil.G.Dup
