module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.HB

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter Scale

variable {I : ℕ → Type} {A : Type}

/-- A moderation predicate for arrays. -/
structure ReelTape (I : ℕ → Type) (A : Type) [AddCommGroup A] [Module ℝ A] where
  ok : RowSeq I A → Prop
  congr {f g} : ok f → (∀ᶠ n in uf.f, ∀ i, f n i = g n i) → ok g
  const (a : A) : ok (fun _ _ => a)
  add {f g} : ok f → ok g → ok (fun n i => f n i + g n i)
  smul {f c} : ok f → RowQP c → ok (fun n i => c n i • f n i)

namespace ReelTape

variable [AddCommGroup A] [Module ℝ A] (t : ReelTape I A)

scoped instance : Module (HB I) (Rows I A) :=
  Module.compHom _ HB.rowsRing

def sub : Submodule (HB I) (Rows I A) where
  carrier := {r | ∃ f, uf.cls f = r ∧ t.ok f}
  zero_mem' := ⟨_,rfl,t.const 0⟩
  add_mem' := by rintro _ _ ⟨_,rfl,h⟩ ⟨_,rfl,k⟩; exact ⟨_,rfl,t.add h k⟩
  smul_mem' := by
    rintro a _ ⟨f,rfl,h⟩
    refine ⟨_, ?_, t.smul h a.qp⟩
    change _ = rows a • uf.cls f
    rw [(draw a).rows_eq]
    rfl

lemma sub_ok {f} (hf : uf.cls f ∈ t.sub) : t.ok f := by
  obtain ⟨g,e,h⟩ := hf
  exact t.congr h ((uf.cls_eq.mp e).mono fun n => congrFun)

end ReelTape

class ReelAct (X : Type) (I : ℕ → Type) (A : Type)
    [Reel X I A] [SMul (HB I) X] [SMul ℝ A] : Prop where
  rows_smul (a : HB I) (x : X) : rows (a • x) = rows a • rows x

section
variable {X : Type} [Reel X I A] [SMul (HB I) X] [SMul ℝ A] [ReelAct X I A]
  {a : HB I} {x : X} {c : RowSeq I ℝ} {f : RowSeq I A}

lemma Draw.smul (ha : Draw a c) (hx : Draw x f) :
    Draw (a • x) (fun n i => c n i • f n i) := by
  rw [Draw, ReelAct.rows_smul, ha.rows_eq, hx.rows_eq]; rfl

namespace Slices
@[scoped ultra_rule] lemma reel_smul (ha : Draw a c) (hx : Draw x f) :
    reel ha • reel hx = reel (ha.smul hx) := rfl
end Slices

end

instance : ReelAct (HB I) I ℝ := ⟨fun _ _ => rfl⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
