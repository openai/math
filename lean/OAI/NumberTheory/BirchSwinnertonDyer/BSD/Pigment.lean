module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Mark
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Theta
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-! Absolute time projections commute with every theta. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2
open _root_.CategoryTheory CategoryTheory SharedCat

universe v

variable {I : Type*}
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {P : Type*} [Category.{v} P] [Preadditive P]
variable {X : Sh I T (Obj P)} {B : Bimod.{v} P} (θ : Theta B X)

lemma Theta.shade {p q : Cut T} {e : X ⟶ X}
    (h : Shade p q e) (c : CartSq X p q) :
    θ.Natural θ e :=
  haveI : Limits.PreservesFiniteLimits
      ((Functor.whiskeringRight (Chart I) _ _).obj (Obj.change B.inc)) := by
    constructor; infer_instance
  ((h.push (Obj.change B.inc)).central
    (c.map ((Functor.whiskeringRight _ _ _).obj (Obj.change B.inc))) θ.hom).symm

end BSD.P2

namespace BSD.P4.Context.Covers
open _root_.CategoryTheory CategoryTheory SharedCat Time P2 P6 Motion

variable {C : Context} {k} {G : EdgeKit C.R.W.arch (Cab k)}
variable {s : Finset ℝ} {I : Type} {u : I → ℝ}
variable (h : C.Covers G s)

lemma paint_natural {X : Daylit (h.wx u)}
    (θ : Theta (G.edge { u := u, S := C.RS s }) ((h.tm u).functor ⋙ X))
    (c : MarkCRT X) {x} (m : Marked X x) (U : I → Time.Zone) :
    θ.Natural θ (Functor.whiskerLeft (h.tm u).functor
      (paint X x (U ∘ Prod.fst))) := by
  obtain ⟨b,kb⟩ := m
  obtain ⟨a,hle⟩ := h.cofinal_mark b
  have good (V : I → Time.Zone) :
      h.CutOK (((h.mark a).cut (V ∘ Prod.fst)).atCut x) := by
    have e : h.mark (a.cut V) = (h.mark a).cut (V ∘ Prod.fst) :=
      (Scale.cab u k).marker_cut a V
    rw [← e]
    exact h.markOK ..
  obtain ⟨p,hp⟩ := good U
  obtain ⟨q,hq⟩ := good (fun i => (U i)ᶜ)
  apply θ.shade (p := p) (q := q)
  · apply Shade.precomp
    rw [hp,hq]
    apply c.shade
    exact kb.mono (b.atCut_mono _ x hle)
  · apply CartSq.precomp
    rw [hp,hq]
    exact c.sq x (h.mark a) (h.mark a) _

end BSD.P4.Context.Covers

end OAI.NumberTheory.BirchSwinnertonDyer
