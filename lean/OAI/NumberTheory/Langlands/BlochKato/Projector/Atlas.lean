module

public import OAI.NumberTheory.Langlands.BlochKato.Projector.Valid.ProjectorValid
public import OAI.NumberTheory.Langlands.FundamentalCurve.Restored
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.IsTape
public import OAI.NumberTheory.Langlands.Origins

/-! # Projector via restored motion of atlas -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Projector

open FundamentalCurve

variable [HaveRestoration] {B : Base} [B.Valid] {T : Tower B} [T.Valid]
  (A : T.Atlas) (C : Reel T.K) (k : ℕ)

def ofAtlas : Projector C k B :=
  ⟨_, A.tape, A.proj (.lie (C.q k)), T.restored (C.q k)⟩

theorem restored_mem {O : Origins T.K} (h : C.Realizes O) {p} (hp : p ∈ C.good) :
    p ∈ (T.restored (C.q k)).retained := by
  have eq : {x | (C.q k).proj x = 1} = ((C.q k).kernel : Set T.K) :=
    Set.ext (C.q k).proj_eq_one
  rw [T.mem_restored, eq]
  exact h.good hp k

theorem valid_ofAtlas [A.Valid] {O : Origins T.K} (h : C.Realizes O) :
    (ofAtlas A C k).Valid where
  phase := T.restored_phase _ (A.phase _) A.full A.uses
  full := A.full
  uses := A.uses
  retained := fun _ hp => restored_mem C k h hp
  exists_phi {p} hp := by
    rw [Reel.phi, h.lift]
    exact T.exists_restored_h (C.q k) (restored_mem C k h hp) (O.rational p)
  conjugate {p} hp e := by
    let q := C.q k
    have g : p ∈ (T.restored q).retained := restored_mem C k h hp
    obtain ⟨z,hz⟩ := ((O.point p).rational_eq (T.primePt p e)).mp
      ((O.rational p).trans (T.rational_primePt p e).symm)
    rw [Reel.phi, h.lift, Origins.lift]
    change IsConj ((T.restored q).h p e) (q.proj (O.point p).displacement)
    rw [T.restored_h q g, ← hz,
      ((T.mem_restored q p).mp g).displacement_smul (O.rational p)]
    exact (isConj_iff.mpr ⟨_,rfl⟩).symm

end OAI.NumberTheory.Langlands.BlochKato.Projector
