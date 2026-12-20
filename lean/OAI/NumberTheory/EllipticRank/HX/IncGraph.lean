module
public import OAI.NumberTheory.RankCircuits.HX.Quotient

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA Obj
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] Knobs.prod Obj.Sub.prod

variable {G : Scale} {kx : Sig G} {C : HX G kx} {X Y : C.Obj}

namespace Obj.Sub
variable (U : X.Sub) (V : Y.Sub)

theorem zone_inc_image (W : U.obj.Sub) : (U.inc.image W).zone = W.zone := by
  rw [inc,Descends.zone_image]
  have e : W.zone.image (Knobs.id _) = W.zone := by ext; simp [Zone.mem_image]
  rw [e]
  exact sup_eq_left.mpr W.lo

theorem inc_prod : U.inc.prod V.inc = (U.prod V).inc := by
  apply Hom.ext; intro x
  induction x using El.ind
  rename_i p h
  refine Eq.trans ?_ ((U.prod V).inc_view p h).symm
  apply El.ext
  · simp
  · simp

end Obj.Sub

namespace Hom

variable {U : X.Sub} {V : Y.Sub} (g : U.obj ⟶ₕ V.obj)

/-- The graph as a cut in the bigger space. -/
def billboard : (X ×ₕ Y).Sub := (U.inc.prod V.inc).image g.graph

@[legal] theorem legal_billboard : Legal (@billboard G kx C) := by unfold billboard; legal

theorem zone_billboard : g.billboard.zone = g.graph.zone := by
  rw [billboard,Sub.inc_prod]
  exact (U.prod V).zone_inc_image g.graph

theorem mem_billboard {s} (x : X.El s) (y : Y.El s) :
    x.pair y ∈ₕ g.billboard ↔ ∃ a, U.inc a = x ∧ V.inc (g a) = y := by
  simp [billboard,mem_image,El.exists_pair,El.ext_iff]

@[simp] theorem inc_mem_billboard {s} (a : U.obj.El s) (b : V.obj.El s) :
    (U.inc a).pair (V.inc b) ∈ₕ g.billboard ↔ g a = b := by simp [mem_billboard]

theorem billboard_graph (f : X ⟶ₕ Y) (h : V.inc.comp g = f.comp U.inc) :
    g.billboard = f.graph ⊓ U.prod V := by
  ext z
  obtain ⟨x,y,rfl⟩ : ∃ x y, x.pair y = z := ⟨z.fst,z.snd,by ext <;> simp⟩
  simp [mem_billboard]
  constructor
  · rintro ⟨a,rfl,rfl⟩
    simpa using (congr h a).symm
  · rintro ⟨rfl,hx,-⟩
    obtain ⟨a,rfl⟩ : ∃ a, U.inc a = x := mem_range.mp (by rwa [Sub.inc_range])
    exact ⟨a,rfl, by simpa using congr h a⟩

theorem zone_graph_restrict (f : X ⟶ₕ Y) (h : V.inc.comp g = f.comp U.inc) :
    g.graph.zone = f.graph.zone ⊓ U.zone.prod V.zone := by
  rw [← g.zone_billboard, g.billboard_graph f h]; rfl

end Hom
end OAI.NumberTheory.RankCircuits.HX
