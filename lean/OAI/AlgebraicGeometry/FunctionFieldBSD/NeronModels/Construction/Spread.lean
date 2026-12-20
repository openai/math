module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.Hor
public import OAI.NumberTheory.Transcendence.Geo.Point.Sub
import Mathlib.AlgebraicGeometry.SpreadingOut

/-! Spreading a germ to an open. -/

@[expose] public section
noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Neron

variable {B : Base} {X Y : SFT B.X}

namespace Hor

lemma Reg.spread {f : Hor X Y} {x : X.X} (r : f.Reg x) :
    ∃ (U : SFT B.X) (i : U ⟶ X) (g : U ⟶ Y) (u : U.X),
      IsOpenImmersion i.hom ∧ i.hom u = x ∧
      ∀ {R : Type} [CommRing R] [IsLocalRing R] {s : B.X.pt R}
        (z : U.pt s), loc z = u → f.Match (i.pt z) (g.pt z) := by
  obtain ⟨y,m⟩ := r
  obtain ⟨V,h,g,e,hg⟩ := spread_out_of_isGermInjective' X.π Y.π (x := x)
    y.val.hom (congrArg Scheme.pt.hom y.property)
  let i := X.openImm V
  let g' : X.openSub V ⟶ Y := ⟨g,hg⟩
  let u : (X.openSub V).X := ⟨x,h⟩
  refine ⟨_,i,g',u,inferInstance,rfl,?_⟩
  let p : (X.openSub V).X.pt (X.X.Os x) := ⟨V.fromSpecStalkOfMem x h⟩
  have hp : i.hom.pt p = X.X.ptOs x := Scheme.pt.ext (V.fromSpecStalkOfMem_ι ..)
  have hy : g'.hom.pt p = y.val := Scheme.pt.ext e.symm
  intro R _ _ s z hz
  have hz' : loc (i.pt z) = x := by rw [loc_pt,hz]; rfl
  let φ := (i.pt z).val.evalOs' x hz'
  obtain ⟨k,d⟩ := mv_osPt _ hz'
  have eq : g'.pt z = mv φ k y := by
    have ez : p.map φ = z.val :=
      i.hom.pt_injective (by rw [Scheme.pt.pt_map,hp]; exact congrArg Subtype.val d)
    apply Subtype.ext
    rw [mv_val, ← hy, ← Scheme.pt.pt_map, ez]
    rfl
  rw [eq, ← d]
  exact m.map φ k

end OAI.AlgebraicGeometry.FunctionFieldBSD.Neron.Hor
