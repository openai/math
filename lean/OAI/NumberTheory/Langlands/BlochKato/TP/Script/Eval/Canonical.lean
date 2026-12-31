module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Wedge
public import OAI.NumberTheory.Langlands.ED.PencilPath
import OAI.NumberTheory.Langlands.ED.Width.WidthCone

/-!
# Canonical exact pencils from diagram actions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open ED ED.Torsion
open scoped Ac

variable [Division] [TorsionData] [TorsionLaws] {C : Ac.{0}}
  {d : Type} [Fintype d] {T : Target C} {D : Set (Width d)} {A : Diagram d C}

lemma row_pillar (v : Vect d) : Pillar (twice v) (rowPair v) where
  at_sq := ⟨_,rfl⟩
  mem := rowPair_mem v
  span := ⟨v, fun b => ⟨b,b,1,by rw [sub_self]; exact gamma_one,0,zero_mem _,by simp⟩⟩

def beam (ha : IsPencil T D A) :
    Ray (Subtype.val : D → Width d) (fun w => A w) :=
  play ha Subtype.property

lemma beam_go (ha : IsPencil T D A) (s t f) :
    (beam ha).go s t f = A.map (emit _ _ f) := rfl

variable [PencilExtension.{0}] {G : Ac} [Abel G] {F : AF C G}

lemma beam_short (ha : IsPencil T D A) (ht : T.Effective) (hd : Upper D)
    (hf : SendsShort T F) {s t r : D} {v}
    (st : t.val - s.val = twice v) (tr : r.val - t.val = twice v) :
    let a := (beam ha).post F
    let f := a.tube s t (rowPair v)
    let g := a.tube t r (rowPair v)
    ShortExactA (bip.lift (f false) (f true)) (bip.desc (-g true) (g false)) := by
  obtain ⟨_,_⟩ := t
  obtain ⟨_,_⟩ := r
  simp only [sub_eq_iff_eq_add'] at st tr
  subst_vars
  simp only [Ray.tube, Ray.post_go, beam_go ha, emit_rowPair_true, emit_rowPair_false]
  exact ha.sq_short ht hd hf s.property v

lemma beam_radiant (ha : IsPencil T D A) (ht : T.Effective) (hd : Upper D)
    (hf : SendsShort T F) :
    ((beam ha).post F).Radiant := by
  have step (s : D) (v) : ∃ t : D, t.val - s.val = twice v := by
    have hp : Width.Nonneg (twice v) := (Width.nonneg_sq v).smul (by norm_num)
    exact ⟨⟨_,hd.add s.property hp⟩, add_sub_cancel_left ..⟩
  refine ⟨step, ⟨?_,?_⟩,?_⟩
  · intro _ _ _ _ x hx
    simp at hx
    simp [hx]
  · intro s t v h x hx
    obtain ⟨r,hr⟩ := step t v
    change x = 0
    simp at hx
    exact (beam_short ha ht hd hf h hr).monic.eq_zero.mp (by simp [hx])
  · intro s t r v st tr x hx
    have H := (beam_short ha ht hd hf st tr).exact
    obtain ⟨y,hy⟩ := H.exists_of_eq_zero (y := bip.pair (x false) (x true)) (by
      simp [hx true false])
    rw [bip.lift_apply, bip.pair_inj] at hy
    refine ⟨y, ?_⟩
    rintro (_|_)
    · exact hy.1
    · exact hy.2

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval
