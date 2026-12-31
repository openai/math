module

public import OAI.NumberTheory.Langlands.EN.Tables
public import OAI.NumberTheory.Langlands.UltraBasic
import OAI.NumberTheory.Langlands.LabelFamily.UltraGerm

/-!
# Tables in ultraproduct kits

Assume availability of oversized labels (all sequences). Since this
property is purely about gates, using these oversized labels only
requires their availability in *some* geometry tested for displacement,
e.g., to prove control at temperature zero.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EN

open Lab Filter

variable {I : Type} {F : LabelFamily I}

namespace FiberGate

section

variable (A B C : Lab F.kit) (g : ∀ i, FiberGate (A.seq i) (B.seq i) (C.seq i))

/-- Limit of a family of fiber gates. -/
def ultra : FiberGate A B C :=
  ofGate (Gate.ultra _ _ (fun i => (g i).gate)) (by
    intro x
    obtain ⟨x,rfl⟩ := (A.prod B).surjective_cls x
    rw [Gate.ultra_cls]
    rfl)

lemma ultra_cls (x y) : (ultra A B C g).fiber (A.cls x) (B.cls y) =
    C.cls (fun i => (g i).fiber (x i) (y i)) := by
  rw [ultra, ofGate_apply]
  exact congrArg Prod.snd (Gate.ultra_cls (A.prod B) (A.prod C)
    (fun i => (g i).gate) (fun i => (x i, y i)))

end

lemma exists_seq {A B : Lab F.kit} (e : FiberGate A B B) :
    ∃ g : ∀ i, FiberGate (A.seq i) (B.seq i) (B.seq i),
      ∀ x y, e.fiber (A.cls x) (B.cls y) = B.cls (fun i => (g i).fiber (x i) (y i)) := by
  classical
  obtain ⟨f,h⟩ := e.gate.exists_reps fun _ => .refl _
  have hf : ∀ᶠ i in F.U.f, ∀ p, (f i p).1 = p.1 := by
    rw [F.U.eventually_forall]
    intro p
    exact A.cls_eq_iff.mp (congrArg Prod.fst (h p).symm)
  refine ⟨fun i => if hi : ∀ p, (f i p).1 = p.1 then ofGate (f i) hi
      else const _ (.refl _), fun x y => ?_⟩
  exact (show _ = B.cls (fun i => (f i (x i, y i)).2) from
    congrArg Prod.snd (h (fun i => (x i, y i)))).trans (B.cls_eq_iff.mpr (by
      filter_upwards [hf] with i hi
      rw [dite_eq_left hi, ofGate_apply]))

end FiberGate

lemma tables_ultra (h : ∀ i, Tables (F.K i)) (hok : ∀ A, F.ok A) : Tables F.kit := by
  intro B C e
  obtain ⟨g,hg⟩ := e.exists_seq
  choose ds r u hru using fun i => h i (B := B.seq i) (C := C.seq i) (g i)
  let D := F.germ ds (hok ds)
  refine ⟨D, .ultra _ _ _ r, .ultra _ _ _ u, fun b b' p => ?_⟩
  obtain ⟨b,rfl⟩ := B.surjective_cls b
  obtain ⟨b',rfl⟩ := B.surjective_cls b'
  obtain ⟨p,rfl⟩ := (C.prod D).surjective_cls p
  let s (i) := (r i).fiber (b i) (p i)
  let t (i) := ((g i).fiber (b i, b' i) (s i).1, (s i).2)
  have he :
      (e.fiber (B.cls b, B.cls b') ((C.prod D).cls s).1, ((C.prod D).cls s).2) =
        (C.prod D).cls t :=
    Prod.ext (hg (fun i => (b i, b' i)) (fun i => (s i).1)) rfl
  simp only [FiberGate.ultra_cls]
  rw [he, FiberGate.ultra_cls]
  exact congrArg _ (funext fun i => hru i _ _ _)

end OAI.NumberTheory.Langlands.EN
