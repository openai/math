module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.UVE
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Coords
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Rdim
import OAI.NumberTheory.Transcendence.MixedTate.AV.Standard
/-!
# Lie algebra dimensions for a UVE
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.AGp

variable {K : Type} [Field K]

section
variable {S : Scheme.{0}} {G : AGp S}

lemma lie_finrank_eq_rdim [Smooth G.alg.π] (s : S.pt K) :
    Module.finrank K (G.Lie s) = G.alg.π.rdim (0 : G.pt s).val.support := by
  rw [(Lie.tanEquiv ..).finrank_eq, (G.alg.π.smoothAt _).finrank_tangent]

namespace UVBase

variable (U : G.UVBase) {V : AGp S} (c : VectorCoords V (Fin U.n))

def vecHom : V ⟶ U.E where
  pt s := (U.i s).comp (c.pt s).toAddMonoidHom
  naturality := by
    intro T D _ _ s t φ h x
    change U.i _ (c.pt _ _) = U.E.map _ _ (U.i _ _)
    rw [map_i]
    exact congrArg _ (funext fun _ => c.naturality ..)

lemma vecHom_pt {R : Type} [CommRing R] (s : S.pt R) (x : V.pt s) :
    (U.vecHom c).pt s x = U.i _ (c.pt s x) := rfl

lemma extension_vecHom : Extension (U.vecHom c) U.p where
  inj s := (U.inj s).comp (c.pt s).injective
  exact s x := by
    rw [U.exact s x]
    simp only [Set.mem_range, vecHom_pt]
    exact (c.pt s).surjective.exists
  surj s := U.surj s

lemma lie_finrank_E (s : S.pt K) :
    Module.finrank K (U.E.Lie s) = U.n + Module.finrank K (G.Lie s) := by
  obtain ⟨V,⟨c⟩⟩ := exists_VectorCoords S (Fin U.n)
  rw [(U.extension_vecHom c).finrank, c.finrank, Fintype.card_fin]

end UVBase
end

namespace UVE

variable {k : Type} [CommRing k] {A : AGp (Sp k)} (U : A.UVE)

lemma lie_finrank (s : (Sp k).pt K) : Module.finrank K (A.Lie s) = U.n := by
  have := U.abVar.smooth
  rw [lie_finrank_eq_rdim, U.rdim]

lemma dim_cart {u : Sp K ⟶ Sp k} {B : AGp (Sp K)} (b : Cart u B A) :
    B.dim = U.n :=
  (b.d (s := Sp.pt (.id K)) rfl).finrank_eq.trans (U.lie_finrank _)

end UVE
end OAI.NumberTheory.Transcendence.AGp
