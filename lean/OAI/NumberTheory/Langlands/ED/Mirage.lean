module

public import OAI.NumberTheory.Langlands.ED.Landing
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Whiff
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormLip
import OAI.NumberTheory.Langlands.AF
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormTransport
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionSeq

/-! # Changing presentation across a landing -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ED

open ArithmeticIntersections Arith Filter Topology
open scoped Ac ENNReal
variable [Division]
variable {d : Type} [Fintype d]
variable {R : Arith}

private def rd {C : Width d → R.C} {B : Width d → R.G}
    (e : ∀ W, IsoA (R.η (C W)) (B W))
    (h : ∀ W, IsBundle (C W))
    (r : ∀ {W V}, Division.Arrow W V → RelA (B W) (B V)) :
    RelDiagram d R := ⟨fun W => ⟨_,_,e W,h W⟩,r⟩

lemma RelDiagram.post_post {S T : Arith}
    (D : RelDiagram d R) (f : AddMap R S) (g : AddMap S T) :
    (D.post f).post g = D.post (f.seq g) :=
  congrArg₂ (fun e r => rd e (fun W => inferInstanceAs
    (IsBundle ((f.seq g).bundle (D W)).obj)) @r)
    (funext fun W => (f.seq_bundle_iso g (D W)).symm)
    (funext fun _ => funext fun _ => funext fun a =>
      (f.exactG.seq_relMap g.g (D.rel a)).symm)

variable {I : Type} {U : UFrame I}

def Mirage (U : UFrame I) (X Y : I → RelDiagram d R) : Prop :=
  ∃ e : ∀ W i, IsoA (X i W).gen (Y i W).gen,
    (∀ W, Whiff (R := fun _ => R) U (fun i => X i W) (fun i => Y i W) (e W)) ∧
    ∀ i {W V} (f : Division.Arrow W V),
      (Y i).rel f = (e W i).inv.asRel ≫ᵣ (X i).rel f ≫ᵣ (e V i).hom.asRel

namespace Mirage

variable {X Y : I → RelDiagram d R}

lemma post {S : Arith} (h : Mirage U X Y) (f : I → AddMap R S)
    {a b : I → ℝ} {r} (ha : Tendsto a U.f (𝓝 r)) (hf : ∀ i, (f i).Affine (a i) (b i)) :
    Mirage U (fun i => (X i).post (f i)) (fun i => (Y i).post (f i)) := by
  obtain ⟨e,w,rel⟩ := h
  refine ⟨fun W i => (f i).g.iso (e W i),fun W => ?_,?_⟩
  · have v := (tendsto_real_toNNReal ha).add_const 1
    have v' := ENNReal.Tendsto.mul (ENNReal.tendsto_coe.mpr v) (by simp) (w W) (by simp)
    rw [mul_zero] at v'
    unfold Whiff
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds v'
      (fun _ => bot_le) (fun i => ?_)
    change edist ((((f i).bundle (X i W)).form).reframe ((f i).g.iso _))
      ((f i).bundle (Y i W)).form ≤ _
    rw [← (f i).form_bundle,← (f i).form_bundle,← (f i).form_reframe]
    exact (hf i).lipschitz_form _ _ _
  · intro i W V a
    change (f i).g.relMap ((Y i).rel a) = _
    rw [rel,(f i).exactG.relMap_seq,(f i).exactG.relMap_seq, AF.relMap_asRel,
      AF.relMap_asRel]
    rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma lands [R.Coherent] [RelAPI] (h : Mirage U X Y)
    {S : Arith} {p : Passage U (fun _ => R) S} {A : Diagram d S.B}
    (l : Lands p X A) : Lands p Y A := by
  obtain ⟨e,w,rel⟩ := h
  obtain ⟨b⟩ := l
  choose c f g using fun W => (w W).switch (b.bridge W)
  refine ⟨⟨c,?_⟩⟩
  intro W V a
  simpa [rel] using (g W).seq ((b.lifts a).seq (f V))

end Mirage
end OAI.NumberTheory.Langlands.ED
