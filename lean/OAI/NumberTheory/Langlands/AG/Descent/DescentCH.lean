module

public import OAI.NumberTheory.Langlands.AG.Descent.Cocone
public import OAI.NumberTheory.Langlands.AG.ChowDescent

/-!
# Chow descent
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Descent

open _root_.CategoryTheory Space

variable {k : Type} [Field k]
variable [ChowBM k] [Biv (Space k)] [CycleAPI k] [DimLift k]
variable {X Y Z : Space k}
variable [Good X] {f : Y ⟶ X}

lemma lift_cl (p : BProper f) {x} (h : x ∈ Set.range (ptMap f)) :
    ∃ c ∈ grade Y (iDim x), push f c = cl X x := by
  have := p.rep.source
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,_,e,d⟩ := DimLift.down f a
  rw [← e] at d ⊢
  refine ⟨(pushWeight f b)⁻¹ • cl _ b, Submodule.smul_mem _ _ (by rw [← d]; exact cl_grade b),
    ?_⟩
  rw [map_smul, push_cl p, inv_smul_smul₀ (pushWeight_pos p d.symm).ne']

omit [DimLift k] in
lemma full_of_cl (U : Submodule ℚ (CH X)) (h : ∀ x, cl X x ∈ U) : U = ⊤ := by
  apply top_unique
  intro c hc; clear hc
  induction c using ch_induction with
  | zero => exact U.zero_mem
  | add _ _ ha hb => exact U.add_mem ha hb
  | smul _ _ ha => exact U.smul_mem _ ha
  | cl x => exact h x

lemma surj (p : BProper f) (hs : Function.Surjective (ptMap f)) :
    Function.Surjective (push f) :=
  LinearMap.range_eq_top.mp (full_of_cl _ fun x => by
    obtain ⟨c,_,e⟩ := lift_cl p (hs x)
    exact ⟨c,e⟩)

lemma lift {i : Z ⟶ X} (h : DescentPair f i) (c : CH X) :
    ∃ y z, c = push f y + push i z := by
  have eq : LinearMap.range (push f) ⊔ LinearMap.range (push i) = ⊤ := by
    refine full_of_cl _ fun x => ?_
    rcases h.cover x with e|e
    · obtain ⟨c,_,hc⟩ := lift_cl h.properLeft e
      exact Submodule.mem_sup_left ⟨c,hc⟩
    · obtain ⟨c,_,hc⟩ := lift_cl h.properRight e
      exact Submodule.mem_sup_right ⟨c,hc⟩
  obtain ⟨a,⟨y,rfl⟩,b,⟨z,rfl⟩,e⟩ := Submodule.mem_sup.mp (eq.ge (Submodule.mem_top (x := c)))
  exact ⟨_,_,e.symm⟩

variable [Orientation k] [FlatAPI k] [ProjLineAPI k] [CycleRelAPI k]

lemma kernel (p : BProper f) (hs : Function.Surjective (ptMap f))
    {c} (hc : push f c = 0) :
    ∃ y, c = push (pb.fst f f) y - push (pb.snd ..) y := by
  let C : Cover Unit X := ⟨fun _ => Y,fun _ => f,fun _ => p,fun x => ⟨(),hs x⟩⟩
  let D := LinearMap.range (push (pb.fst f f) - push (pb.snd ..))
  obtain ⟨G,g⟩ := cocone C (fun _ => D.mkQ) (by
    intro _ _ y; rw [← sub_eq_zero, ← map_sub]; exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨y,rfl⟩)
  have eq : G (push f c) = D.mkQ c := g () c
  rw [hc,map_zero] at eq
  obtain ⟨y,e⟩ := (Submodule.Quotient.mk_eq_zero _).mp eq.symm
  exact ⟨_,e.symm⟩

end OAI.NumberTheory.Langlands.AG.Descent
