module

public import OAI.NumberTheory.Langlands.Low.Generic
public import OAI.NumberTheory.Langlands.TFun
public import OAI.NumberTheory.Langlands.WireSys.Crystal
import OAI.NumberTheory.Langlands.Porthole.TagMetric
import OAI.CategoryTheory.Langlands.GenRedGap
import OAI.CategoryTheory.Langlands.ReductionTensor
import OAI.NumberTheory.Langlands.OfCategoryIndependent

/-!
# Reset after lag: ordinary coefficient readings still literal crystals after width
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galleries

open CategoryTheory.Langlands

open scoped Ac Topology
open Low WireSys Filter

variable [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]
  [LengthComplete C] [LocalCore C] [SemTensor C] [TailTensor C]
  [Subsingleton (Eval C)]
  {N : Ac.{0}} [Tensor N] (F : TFun N (FB C))

abbrev place := (F.seq (genT C)).wireSys

def towards : (place F).Emb (genPort F).sys where
  toHom := .id _
  rk_app _ := div_one _
  app_cyl Y {X} p := by
    let W := WireSys.ofCategory (FG C)
    exact W.map_seq ((genT C).mul _ _).hom ((genT C).map (F.mul X Y).hom)
      (W.ten.cyl ((genT C) (F Y)) p)

/-- By definition literal reduction genRed. -/
def width {d : ℝ} (hd : 0 < d) : (place F).Spec (port F hd).sys :=
  (genSpec F hd).comp (towards F).spec

variable {I J : Type} {V : UFrame J} {d : J → ℝ} (hd : ∀ j, 0 < d j)

theorem prism (t : Tendsto d V.f atTop) :
    Crystal V (fun j => width F (hd j)) := by
  intro X p q
  refine ((tendsto_rdist_genRed p q).comp t).congr (fun j => ?_)
  exact ((port F (hd j)).dist_tag (genRed _ p) (genRed _ q)).symm

theorem reset {U : UFrame I} (b : U.Branch V) {S : WireSys N} (f : I → S.Spec (place F))
    (a : Crystal U f) (t : ∀ᶠ i in U.f, Tendsto d (b.over i).f atTop) :
    Crystal V (fun j => (width F (hd j)).comp (f (b.base j))) :=
  Crystal.branch b (g := fun _ j => width F (hd j)) a (t.mono fun _ => prism F hd)

/-- Even though not an exact functor at a fixed width, reduction
interprets the rank tensor rectangle as the genuine width tensor
image (not by merely asserting tensor is intersection of cylinders
at width!). -/
theorem width_rect {d : ℝ} (hd : 0 < d) {X Y : N}
    (p : Sb (gen C (F X))) (q : Sb (gen C (F Y))) :
    genRed (B := F (X ⊗ₒ Y)) d ((place F).ten.rect (X := X) (Y := Y) p q) =
      (gadget F hd).rectangle (genRed d p) (genRed d q) := by
  rw [show (place F).ten.rect _ _ = _ from (F.seq (genT C)).wireSys_rect p q]
  change genRed _ ((aid _ ≫ₐ (gen C).map (F.mul X Y).hom).push (p.tensor q)) = _
  rw [Mor.aid_seq, genRed_push (F.mul X Y).hom_isIso.strictMono, genRed_tensor]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galleries
