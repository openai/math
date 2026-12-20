module
public import OAI.NumberTheory.HeckeWeil.G.DupLat

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

/-!
# Representing arrays

When representing an array on A, put the tape with A as the payload.
-/

namespace Dup
open OAI.NumberTheory.HeckeWeil.AR Web Filter
open scoped Topology

variable {F : Frame} {A B C T U : F} {W : Web F}

structure SplitRep (x : W (C ▣ A ▣ T)) (a : web W (C ▣ A)) : Prop where
  rep : Rep ((F.assoc ..)⁻¹ᵍ ▷ᵍ x) a

lemma Rep.split {x : W ((C ▣ A) ▣ T)} {a : web W (C ▣ A)} (hx : Rep x a) :
    SplitRep (F.assoc .. ▷ᵍ x) a :=
  ⟨by rwa [inv_act]⟩

namespace SplitRep
variable {x y : W (C ▣ A ▣ T)} {a b : web W (C ▣ A)}
variable (hx : SplitRep x a) (hy : SplitRep y b)

include hx

include hy in
lemma eq (e : x = y) : a = b :=
  hx.rep.eq hy.rep (by rw [e])

include hy in
lemma dist : dist a b = dist x y :=
  (hx.rep.dist hy.rep).trans (W.dist_act ..)

lemma act {D : F} (g : C ⟶ᵍ D) (h : A ⟶ᵍ B) :
    SplitRep ((g ⊠ᵍ h ⊠ᵍ F.id T) ▷ᵍ x) ((g ⊠ᵍ h) ▷ᵍ a) := by
  constructor
  convert (hx.rep.act (g ⊠ᵍ h)) using 1
  route_via

lemma ten {z : W (B ▣ U)} {c : web W B} (hz : Rep z c) :
    SplitRep ((F.id _ ⊠ᵍ F.shuffle ..) ▷ᵍ F.assoc .. ▷ᵍ (x ⊗ᵍ z))
      (F.assoc .. ▷ᵍ (a ⊗ᵍ c)) := by
  constructor
  convert ((hx.rep.ten hz).act (F.assoc ..)) using 1
  unfold weave
  route_via

lemma run (p : Pad T U) :
    (p.after A).run x = F.assoc .. ▷ᵍ view a U := by
  rw [← hx.rep.run p]
  unfold Pad.after
  rw [Pad.run_eq, Pad.run_eq]
  dsimp
  route_via

variable [Rich F] [Lat W]

include hy in
lemma inf : SplitRep (x ⊓ y) (a ⊓ b) :=
  ⟨by rw [Lat.act_inf]; exact hx.rep.inf hy.rep⟩

include hy in
lemma sup : SplitRep (x ⊔ y) (a ⊔ b) :=
  ⟨by rw [Lat.act_sup]; exact hx.rep.sup hy.rep⟩

lemma shift (s) : SplitRep (shift x s) (shift a s) :=
  ⟨by rw [Lat.act_shift]; exact hx.rep.shift s⟩

end SplitRep

lemma split_read {x : W (C ▣ A ▣ T)} {f : ∀ U, W (C ▣ A ▣ U)}
    (h : ∀ U (p : Pad T U), (p.after A).run x = f U) :
    SplitRep x (read fun U => (F.assoc ..)⁻¹ᵍ ▷ᵍ f U) := by
  refine ⟨rep_read fun U p => ?_⟩
  rw [← h U p]
  unfold Pad.after
  rw [Pad.run_eq, Pad.run_eq]
  dsimp
  route_via

variable [Copies F]

lemma write_all {ω : F.Ω} {I : Slots} (p : F.L (F.copy I) ω → Prop) :
    (∀ x, p x) ↔ ∀ i, p (F.write I ω i) :=
  (F.write I ω).forall_congr_right.symm

lemma SplitRep.ctrl (I : Slots) {x : W (F.copy I ▣ A ▣ T)} {a : web W (F.copy I ▣ A)}
    (hx : SplitRep x a) (g : I → (A ⟶ᵍ B)) :
    SplitRep (F.ctrl I (fun i => g i ⊠ᵍ F.id _) ▷ᵍ x) (F.ctrl I g ▷ᵍ a) := by
  constructor
  have e :
      F.ctrl I (fun i => g i ⊠ᵍ F.id T) ≫ᵍ (F.assoc ..)⁻¹ᵍ =
      (F.assoc ..)⁻¹ᵍ ≫ᵍ F.ctrl I g ⊠ᵍ F.id T := by chase_gate [write_all]
  rw [← act_seq, e, act_seq]
  exact hx.rep.act _

variable [Lat W] [Blocks W]

lemma payload (I : Slots) (g : A ⟶ᵍ B) (x : I → W A) :
    (F.id _ ⊠ᵍ g) ▷ᵍ stack I x = stack I (fun i => g ▷ᵍ x i) := by
  have e : F.id _ ⊠ᵍ g = F.ctrl I (fun _ => g) := by chase_gate [write_all]
  rw [e, Blocks.ctrl_stack]

lemma Pad.run_stack (p : Pad A B) (I : Slots) (x : I → W A) :
    p.run (stack I x) = stack I (fun i => p.flow (x i)) := by
  rw [run_eq, Blocks.stack_ten, payload]
  rfl

lemma Pad.run_mix (p : Pad A B) (I : Slots) (g : I.GLQ) (x : W (F.copy I ▣ A)) :
    p.run (mix I g x) = mix I g (p.run x) := by
  rw [run_eq, run_eq, Blocks.mix_act, Blocks.mix_ten]

instance : BlockData (web W) where
  stack I _ a :=
    read fun T => (F.assoc ..)⁻¹ᵍ ▷ᵍ stack I (fun i => view (a i) T)
  mix I _ g a :=
    read fun T => (F.assoc ..)⁻¹ᵍ ▷ᵍ mix I g (F.assoc .. ▷ᵍ view a T)

lemma st (I : Slots) {x : I → W (A ▣ T)} {a : I → web W A}
    (hx : ∀ i, Rep (x i) (a i)) :
    SplitRep (stack I x) (stack I a) := by
  refine split_read (f := fun U => stack I (fun i => view (a i) U)) ?_
  intro U p
  rw [Pad.run_stack]
  exact congrArg _ (funext fun i => (hx i).run p)

lemma SplitRep.mix (I : Slots) {x : W (F.copy I ▣ A ▣ T)} {a : web W (F.copy I ▣ A)}
    (hx : SplitRep x a) (g : I.GLQ) :
    SplitRep (mix I g x) (mix I g a) := by
  refine split_read (f := fun U => G.mix I g (F.assoc .. ▷ᵍ view a U)) ?_
  intro U p
  rw [Pad.run_mix, hx.run p]

end OAI.NumberTheory.HeckeWeil.G.Dup
