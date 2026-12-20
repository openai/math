module
public import OAI.NumberTheory.BSD.C10.Query.W
import OAI.NumberTheory.BSD.C10.DSL.SpectatorTwo

/-!
Functoriality of raw masks and raw W in the spectator.
-/

public section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj Function

namespace OAI.NumberTheory.BSD.C10.Engine

variable (e : Engine)

section
variable (c : Cfg) (q : Shot.At c.A) (d : ℝ) {E F : e.L.Obj}

theorem rawMask_incR (F : e.L.Obj) (P : Tags ((e.sec c).lim ⊗ₒ E).Cut) :
    e.rawMask c q d (P.on (Cut.incR F)) = (e.rawMask c q d P).incR F := by
  rw [rawMask, rawMask, Tags.meet_on, Tags.map_meet _ (Cut.incR_top _) (Cut.incR_inf F)]
  exact congrArg P.meet (funext fun _ => funext fun _ => e.pull_incR ..)

theorem rawMask_comap (f : E ⟶ₒ F) (P : Tags ((e.sec c).lim ⊗ₒ F).Cut) :
    e.rawMask c q d (P.on ((e.sec c).lim.id ⊗ₕ f).comap) =
      ((e.sec (q.add c d)).lim.id ⊗ₕ f).comap (e.rawMask c q d P) := by
  rw [rawMask, rawMask, Tags.meet_on, Tags.map_meet _ (Hom.comap_top _) (Hom.comap_inf _)]
  exact congrArg P.meet (funext fun _ => funext fun _ => e.pull_comap ..)

end

variable (p : PConfig) (q : Shot.At p.A) (t : ℝ) {E F : e.L.Obj}

theorem rawW_incR (F : e.L.Obj) (P : Penalty ((e.sec p.cfg).lim ⊗ₒ E).Cut) :
    e.rawW p q t (P.push (Cut.incR F)) = e.rawW p q t P * F.vol := by
  rw [rawW, rawW]
  split_ifs
  · rw [Penalty.tags_push, rawMask_incR, Cut.len_incR]
  · rw [zero_mul]

theorem rawW_bijective {f : E ⟶ₒ F} (hf : Bijective f)
    (P : Penalty ((e.sec p.cfg).lim ⊗ₒ E).Cut) :
    e.rawW p q t (P.push ((e.sec p.cfg).lim.id ⊗ₕ f).map) = e.rawW p q t P := by
  rw [rawW, rawW]
  split_ifs
  · let d := t / e.a + p.floor.eval q.col
    let g := (e.sec (q.add p.cfg d)).lim.id ⊗ₕ f
    have hm (U) : HeckeWeil.AR.len (g.comap U) = HeckeWeil.AR.len U := by
      rw [← Hom.len_map_of_injective (f := g) (Hom.tens_injective injective_id hf.1),
        Hom.map_comap_of_surjective (Hom.tens_surjective surjective_id hf.2)]
    rw [← hm, ← rawMask_comap, ← Penalty.tags_push, Penalty.push_push]
    have h : Injective ((e.sec p.cfg).lim.id ⊗ₕ f) := Hom.tens_injective injective_id hf.1
    simp only [Hom.comap_map_of_injective h, Penalty.push_id', d]
  · rfl

end OAI.NumberTheory.BSD.C10.Engine
