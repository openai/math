module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Push.Tide
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.RailTest
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Station.Stable
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Sleeve
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Post

/-!
# Slot tests throughout the sky
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable

open _root_.CategoryTheory CategoryTheory Limits SharedCat Stars

open Common P4 Raw Formal _root_.HomologicalComplex HomologicalComplex
open scoped Formal.Lengths

namespace Push

variable {C : Context} {S : Finset Nat.Primes}
variable (D : Sheet C) (M : FRep (GalS ℚ S)) (v : Place ℚ)

-- As also in `OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Beach.Impl.Testing`
private lemma draft_of_plump {A : Type*} [Category* A] [Abelian A]
    {p : Spokes → Prop} {Y : Subtype p ⥤ A} {bw : ℝ → ℝ}
    (h : PlumpTest Y bw) (ℓ : ℝ) : DraftInsert Y ℓ bw := by
  rintro J e _ _ _ ⟨_,_,b⟩
  refine h e fun i hi => ?_
  rw [show e.w i = fun _ => e.w i 1 from funext (fun g => (b i hi).same _ _),
    Spoke.mass_const]
  exact (b i hi).mass _

private lemma plump (c : Child) : PlumpTest (slots D M v c) D.width :=
  (((loc M v).plumpC c D rfl).restrict (broaden v)).post _

private lemma shrink (c : Child) : AcyclicShrink (slots D M v c) :=
  (((loc M v).shrinkC c D).restrict (broaden v)).post _

lemma slot_tested (c : Child) : Tested (slots D M v c) (Node.reach S) D.width :=
  let h := plump D M v c
  let t := ((loc M v).stablePro_fullC c D rfl).tests13.restrict (broaden v)
  ⟨⟨t.toSubdivision, t.epic, h.insert _⟩, draft_of_plump h _⟩

lemma guarded {A B : Sample (hub C S).Valid} (j : Join A B) :
    (tide D M v).Guarded ⊤ ⊤ j :=
  (tide D M v).roof_guarded (kb D M v) (fun _ => rfl)
    (m := fun a => inferInstanceAs (Mono ((kb D M v).app a)))
    (Domain.long _).habitat (slot_tested D M v .k).toSubdivision j

lemma mark_test (i : ℝ) (t : WithTop ℝ) :
    EpicShrink ((tide D M v).rootMark i t).diagram ∧
      DraftInsert ((tide D M v).rootMark i t).diagram (Node.reach S) D.width := by
  have hp := (Domain.long (hub C S)).habitat.fixed i
  have l := fixed_le (hub C S).Valid i
  let W := widenFunctor l
  have hx := (slot_tested D M v .b).toSubdivision.restrict l
  cases t with
  | top =>
    exact Mark.examine _ hp hx ((shrink D M v .k).restrict l)
      (draft_of_plump ((plump D M v .k).restrict l) _)
      (fun a => (kb D M v).app (W.obj a))
      (mu := fun a => inferInstanceAs (Mono ((kb D M v).app (W.obj a))))
      (fun _ => rfl) (fun f => (kb D M v).naturality (W.map f))
  | coe d =>
    have h : Raw.Paths D (.jet v d) (Fixed (hub C S).Valid i) :=
      (Paths.fixed D _ i).weaken (fun _ a =>
        ⟨Wheel.valid (up v (S := S) ⟨_,a.1⟩), a.2⟩)
    refine Mark.examine _ hp hx ((h.shrink M.ab).post (guests C))
      (draft_of_plump ((h.plump M.ab).post _) _)
      (fun a => jet D M v (W.obj a) d)
      (mu := fun a => inferInstanceAs (Mono (jet D M v (W.obj a) d)))
      (fun _ => rfl) ?_
    intro a b f
    refine lift_cover D M v (W.map f) ((h.system M.ab).map f) ?_
    rw [actual_same D M v _ (a.property.2.trans b.property.2.symm)]
    exact (Wide.Band.Hom.jetι_mapL _
      (h.ready a.property b.property f.le M.ab v d ⟨rfl,rfl⟩)).symm

end Push
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable
