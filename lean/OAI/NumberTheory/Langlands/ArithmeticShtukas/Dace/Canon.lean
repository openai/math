module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Strong
import OAI.NumberTheory.Langlands.DG.Underlying

/-!
# Desks at canonical stamps via the room mint
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace

set_option backward.isDefEq.lazyProjDelta false
open LatticeModifications Supply PIT Emission Cuisine Tide Stereo Cache
open Podium Galley DG _root_.CategoryTheory Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
variable {a o : Room K r} {e : Link a o}
variable {M : Type} [GeneralizedBooleanAlgebra M]
variable [Db.Law]

variable {t : Twin}

private def lens (p : JointTest a t) : Enh (jointDock a t).D a.br.C :=
  ((book a t).test.atPacket _ p).enh.comp
    (Stand.look (yd a) a.U t.face a.recd a.br.mint).rep

private theorem lens_h (p : JointTest a t) :
    (lens p).h = view a.br.mint p := by
  erw [lens, DGCat.Obj.comp_h, Strict.enh_h]
  rfl

private theorem lens_map {p : JointTest a t} {X Y} (f : X ⟶ Y) :
    (lens p).h.map f = (view a.br.mint p).map f := by
  exact (DGCat.Obj.comp_h_map _ _ _).trans (Strict.enh_h_map _ _)

private def base (w : DrawHere a t a.br.mint) (p : JointTest a t) :
    Desk (canon a t) p where
  lens := lens p
  read h := see w h

private lemma fast (h : Flush a t) (m : a.br.mint.Good 1)
    (w : DrawHere a t a.br.mint) (p : JointTest a t) :
    (base w p).Fast where
  bounded {z} hz := by
    change ((jointDock a t).price z).MapBounded a.br.metal.price (lens p).h
    rw [lens_h]
    exact h.bounded _ m _ hz
  buoy d := h.buoy d
  comm f hu hv := by
    change (lens p).h.map _ ≫ _ = _
    rw [lens_map]
    exact see_map w hu hv f

variable {ρ : Jacquard a M} {Ω : M} {σ : Strait t}
    {v : JointWord a t} {k : Chest M v}

omit [GeneralizedBooleanAlgebra M] in
private lemma lensVisa (p : JointTest a t) (q : Row M (jointDock a t).D.Obj) :
    (q.map (lens p).h).Visa (q.map (view a.br.mint p)) (𝟙 _) := by
  refine ⟨Row.isoMk (.refl _) (.refl _) (fun i => ?_), rfl⟩
  change (lens p).h.map _ ≫ 𝟙 _ = 𝟙 _ ≫ _
  erw [Category.comp_id,Category.id_comp]
  exact lens_map _

lemma Chest.Strong.full (h : Flush a t) (m : a.br.mint.Good 1)
    (g : k.Strong σ ρ Ω) : k.Full (canon a t) σ ρ Ω where
  taps := g.taps
  desk p := by
    obtain ⟨w⟩ := h.draw _ m
    refine ⟨_, fast h m w p, fun hw => ?_⟩
    obtain ⟨d,i⟩ := g.earn hw _ m w
    refine ⟨d, ?_⟩
    rw [← Category.id_comp ((base w p).read d).hom]
    exact (lensVisa p k.row).comp i

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
