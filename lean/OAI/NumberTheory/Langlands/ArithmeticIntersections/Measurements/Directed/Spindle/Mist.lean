module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Dust
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Swim
public import OAI.NumberTheory.Langlands.Still
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Realization
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimNeutral

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
open scoped Ac
open Arith Filter

variable {I : Type} {c : Clock I}
  {A : Arith} [NeutralTensor A] {R : I → Arith} {S : Arith}
  {J : Ribbon A.B} {G : ∀ i, TFun A.B (R i).B} {p : Passage c.U R S} {F : Frame c S.B}

def Swim.standard {J : ∀ i, Ribbon (R i).B} (z : F.Realization J p) :
    Swim J p F where
  bridge X := z.bridge (.standard J X)
  mat _ _ _ _ := z.map _ _ _ _ (.of_forall fun _ _ _ => shelfMap_spec ..)
  mul _ _ := z.mul _ _ _ _ (.of_forall fun _ _ _ => shelfMul_incl ..)

private lemma powder (h : J.Valid) (g : ∀ i, Gentle (G i)) :
    Powder h.still (fun i => A.nSub.restrictT (G i)) where
  temp := h.still_length
  rk i := (g i).neutral_rk

private lemma dust_ui (h : J.Valid) (g : ∀ i, Gentle (G i))
    (v : Jug (marks c (Snow.kit A.N))) :
    UI c.U (fun i => A.nSub.restrictT (G i) (h.still.hold (v.val i) (v.energy i))) := by
  obtain ⟨m, _, t⟩ := v.ok.1
  let X (i) := h.still.hold (v.val i) (v.energy i)
  change UI c.U (fun i => G i (A.ofN (X i)))
  refine UI.of_neutral ⟨m+1, ?_⟩ (.of_forall fun i => (g i).neutral _ (A.neutral_ofN _))
  refine (t.eventually (gt_mem_nhds (show m < m+1 by linarith))).mono fun i u => ?_
  rw [(g i).rank]
  change len A.N (v.val i ⊗ₒ h.still.obj (v.energy i)) ≤ _
  rw [len_tObj, h.still_length]
  exact le_of_lt u

theorem mist (h : J.Valid) (g : ∀ i, Gentle (G i))
    (s : Swim (fun i => J.push (G i)) p F) :
    ∃ M : Motor (Snow.kit A.N) (F.push S.genT), M.Law ∧ Snow.Crisp M := by
  obtain ⟨l⟩ : Nonempty (Float h.still (fun i => A.nSub.restrictT (G i)) p F) :=
    Swim.float s
  let d : Dust _ _ _ _ := ⟨l, dust_ui h g⟩
  exact ⟨d.engine, d.engine_law, d.crisp (powder h g)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
