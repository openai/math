module
public import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Corridor.Geometric
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Additive

/-!
# Acting by relations on cuts
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Moment
open Sheet OAI.NumberTheory.HeckeWeil.AR
namespace Lace
variable {C : Sheet} {P X : C.Ob} {U : C.Cut}

/-- Image of a cut under the relation. -/
def act (P X : C.Ob) (U z : C.Cut) : C.Cut :=
  (P.snd X).map (U ⊓ (P.fst X).comap z)

theorem act_le (P X : C.Ob) (U z : C.Cut) :
    act P X U z ≤ X.full :=
  Arr.map_le_full _ _

theorem mono_act (P X : C.Ob) (U : C.Cut) : Monotone (act P X U) :=
  fun _ _ h => Arr.map_mono _ (inf_le_inf_left _ (Arr.comap_mono _ h))

theorem act_full (hu : U ≤ (P ⊞ X).full) :
    act P X U P.full = ran P X U := by
  rw [act, Arr.comap_full (P.tgt_fst X), Ob.src_fst, inf_eq_left.mpr hu]
  rfl

theorem act_bot (P X : C.Ob) (U : C.Cut) :
    act P X U ⊥ = ker P X U := by
  rw [act, ker, ← Arr.ker, Ob.ker_fst, ← Ob.im_inr,
    inf_comm, ← Arr.map_comap, ← Arr.map_comp, Ob.snd_inr, Ob.map_id]
  exact inf_eq_left.mpr (Arr.comap_le_full _ _)

theorem reg_act {S : Shell C} {d : Chart S ℝ} (hd : d.Law)
    {A B} (hb : S.Ok B) (hU : d.Reg (S.plus A B) U) {z} (hz : d.Reg A z) :
    d.Reg B (act (S.η A) (S.η B) U z) :=
  (hd.tight_snd (hd.ok hz) hb).map hd
    (hd.inf hU ((hd.tight_fst (hd.ok hz) hb).comap hd hz))

end Lace
end OAI.NumberTheory.BSD.RADCOM.C11.Moment
