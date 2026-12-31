module

public import OAI.NumberTheory.Langlands.ED.AmbientDefs
public import OAI.NumberTheory.Langlands.ED.PencilExtension
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimBridge
import OAI.NumberTheory.Langlands.ED.Family
import OAI.NumberTheory.Langlands.ED.PencilPath
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Coherent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UITail
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.AFExact

/-! # UI sandwich for a width -/

public section

namespace OAI.NumberTheory.Langlands.ED
open ArithmeticIntersections Arith
open scoped Ac

variable [Division] {I : Type} {U : UFrame I}
  {R : I → Arith} {S : Arith}
  {d : Type} [Fintype d]

variable [PencilExtension.{0}]
  {A : ∀ i, Diagram d (R i).B} {s : ∀ i, Scalar (R i)}
  (p : Passage U R S)

include p in
theorem width_ui (hs : ∀ i, (s i).Valid)
    (ha : ∀ i, IsPencil (s i).target Set.univ (A i))
    {W V Z : Width d} (wl : Width.Nonneg (Z - W)) (wv : Width.Nonneg (V - Z))
    (hu : UI U (fun i => A i W)) (hv : UI U (fun i => A i V)) :
    UI U (fun i => A i Z) := by
  have sends (i) : SendsShort (s i).target (R i).obj := fun _ _ _ _ _ h => h
  let lo (X : Width d) : Prop :=
    ∃ C : ∀ i, (R i).Bundle, UI U C ∧
      ∀ i, ∃ f : Mor (C i).obj ((R i).obj (A i X)), f.Epic
  have hz : lo Z := by
    apply Upper.univ.path_induction (Set.mem_univ W) wl lo _
      ⟨_, hu, fun _ => ⟨aid _, (IsoA.refl _).hom_epic⟩⟩
    rintro X _ x hy _ ⟨C,h,hf⟩
    refine ⟨_, p.closed.bip h h, fun i => ?_⟩
    obtain ⟨_,ee⟩ := hf i
    exact ⟨_, (bip.epic_map ee ee).seq
      ((ha i).sq_epic (hs i).effective .univ (sends i) hy)⟩
  let hi (X : Width d) : Prop :=
    ∃ C : ∀ i, (R i).Bundle, UI U C ∧
      ∀ i, ∃ f : Mor ((R i).obj (A i X)) (C i).obj, f.Monic
  have hz' : hi Z := by
    apply Upper.univ.path_down (Set.mem_univ Z) wv hi _
      ⟨_, hv, fun _ => ⟨aid _, (IsoA.refl _).hom_monic⟩⟩
    rintro X hx x _ _ ⟨C,h,hf⟩
    refine ⟨_, p.closed.bip h h, fun i => ?_⟩
    obtain ⟨_,ee⟩ := hf i
    exact ⟨_, ((ha i).sq_short (hs i).effective .univ (sends i) hx x).monic.seq
      (bip.monic_map ee ee)⟩
  have := p.coherent_src
  obtain ⟨_,hu,hf⟩ := hz
  obtain ⟨_,hv,hg⟩ := hz'
  refine hu.sandwich hv (.of_forall fun i => ?_)
  obtain ⟨f,ef⟩ := hf i
  obtain ⟨g,eg⟩ := hg i
  exact ⟨f,g,(R i).exact.map_epic ef,eg⟩

end OAI.NumberTheory.Langlands.ED
