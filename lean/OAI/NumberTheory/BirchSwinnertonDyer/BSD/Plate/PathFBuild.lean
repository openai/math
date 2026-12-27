module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.QPReader
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Filtration
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Mixed

/-!
# Constructing the path filtration
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open CategoryTheory

open Common TruncPath Bar QP
open scoped Common.Analytic

variable (X : QP ℂ) (d : ℕ) (x y : X.pt (.id ℂ))

namespace QP

def flag : Flag d x := fun y =>
  { carrier := {p | ∀ S : Reader (trivial ℂ) X,
      ∀ s : (S.pt (.id ℂ)).Ends x y,
        ∀ u ∈ ((S.W d).MH (.id ℂ)).F 1, s.pair d ℂ u p = 0}
    zero_mem' := fun _ _ _ _ => map_zero _
    add_mem' := fun hp hq S s u hu => by
      rw [map_add, hp S s u hu, hq S s u hu, add_zero]
    smul_mem' := fun r _ hp S s u hu => by
      rw [map_smul, hp S s u hu, smul_zero] }

end QP

namespace Bar.Reader
variable {X d x y}

lemma hit {S : Reader (trivial ℂ) X}
    (s : (S.pt (.id ℂ)).Ends x y) (p : P ℂ d x y) :
    p ∈ X.flag d x y ↔
      ∀ u ∈ ((S.W d).MH (.id ℂ)).F 1, s.pair d ℂ u p = 0 := by
  refine ⟨fun h => h S s, fun h T t u hu => ?_⟩
  have a : S.a = T.a := X.tip_injective ((s.a ()).trans (t.a ()).symm)
  have z : S.z = T.z := X.tip_injective ((s.z ()).trans (t.z ()).symm)
  let L := S.side T (𝟙 X) (by simpa using a) (by simpa using z)
  let e := RingHom.id ℂ
  have k := h _ (((L.w d).MH_pull e).f 1 hu)
  have he : (L.w d).pt e = (L.map _ (preserves_ptFunctor e)).w d := L.map_w d _ _
  rw [he] at k
  exact (s.pair_id t _ rfl u p).symm.trans k

end Bar.Reader

open Sing

lemma QP.flag_unit : (1 : P ℂ d x x) ∈ X.flag d x x := by
  intro S s u hu
  let e := RingHom.id ℂ
  have a : S.a = S.z := X.tip_injective ((s.a ()).trans (s.z ()).symm)
  let Y := S.read.obj Bar.Ar.empty
  have hf : (((S.pt e).ev s.eq d).B ℂ u) ∈ (Y.MH e).F 1 :=
    ((S.ev a d).MH_pull e).f 1 hu
  rw [s.ev_mark] at hf
  have hz := (Y.MH_bounds e).f_bot (show (0 : ℤ) < 1 by decide) (deg_bCnst ..) hf
  rw [s.pair_one]
  have hh := congrArg (bAtPt (s.rootDot.pt : Y.pt e)) hz
  erw [bAtPt_bCnst, map_zero] at hh
  exact hh

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
