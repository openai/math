module

public import OAI.NumberTheory.BSD.C11.F.Resolve.Defs
public import OAI.NumberTheory.BSD.Prob.Label.StageDefs
public import OAI.NumberTheory.BSD.Cat.Form.ChartBase
import OAI.NumberTheory.BSD.Prob.Label.Proj
import OAI.NumberTheory.BSD.C11.F.Resolve.Map

/-! Resolution on an event subbundle. -/

set_option autoImplicit false
public section
namespace OAI.NumberTheory.BSD.Chart
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj

variable {C : Stage} [C.Full] {P : Palette C} {D : Chart P}
  {a b : P.Expr} {α : Type*} [MeasurableSpace α]
  {x : Label (P.obj a).Cut α} {y : Label (P.obj b).Cut α}
  {g : α → ℝ}

lemma SatMono.resolved {f : P.obj a ⟶ₒ P.obj b} (hf : D.SatMono a b f)
    (he : x.Intertwines f y) {s} (hr : f.range = y.ev s) (hy : (D.d b).Resolved y g) :
    (D.d a).Resolved x g := by
  refine hy.restrict s f.map ?_ (Hom.len_map_of_injective hf.injective)
    (fun _ => hf.reg_map) (fun u _ => hf.d_map u) ?_
  · intro t ht
    rw [he.map_ev, hr, y.ev_inter ht]
  · intro u
    rw [← hr]
    exact f.map_mono le_top

lemma Isom.resolved {f : P.obj a ≅ₒ P.obj b} (hf : D.Isom a b f)
    (he : x.Intertwines f.hom y) (hy : (D.d b).Resolved y g) :
    (D.d a).Resolved x g :=
  hf.satMono.resolved he (s := Set.univ) (by rw [Hom.range_eq_top.mpr f.surjective, y.ev_univ]) hy

end OAI.NumberTheory.BSD.Chart
