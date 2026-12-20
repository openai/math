module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.Here
/-!
# Two homomorphisms around a UVE

On fibres in characteristic p:
* pc from the UVE to the Frobenius-twisted vector group (column coordinates).
* vtil lifting Verschiebung.

Vtil is defined by desired factorization property when possible, zero
otherwise; in use this dummy branch never occurs. See laws in other files.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function

namespace OAI.NumberTheory.Transcendence.AGp.UVE

variable {k R S : Type} [CommRing k] [CommRing R] [CommRing S]
    {A : AGp (Sp k)}
    (U : A.UVE) (p : ℕ) [Fact p.Prime]
    (h : (p : R) = 0)

lemma exists_pc (s : k →+* R) :
    ∃ d : U.E.atPt s →+ (Fin U.n → R), ∀ x,
      U.i _ (d x) =
        U.E.mapPt (fro p h) (s := s) rfl x -
        (U.mapOver U (.fr A p h rfl)).here x := by
  let f : U.E.atPt s →+ U.E.atPt ((fro p h).comp s) :=
    U.E.mapPt _ rfl - (U.mapOver U (.fr A p h rfl)).here
  have (x : U.E.atPt s) : ∃ v, U.i _ v = f x :=
    (U.exact _ _).mp (by simp [f])
  choose d hd using this
  exact ⟨.mk' d (fun x y => U.inj (Sp.pt ((fro p h).comp s))
    (by rw [map_add,hd,hd,hd,map_add])), hd⟩

/-- Relative Frobenius minus the induced map on the UVE. -/
def pc (s : k →+* R) : U.E.atPt s →+ (Fin U.n → R) :=
  (U.exists_pc p h s).choose

variable {s t : k →+* R}

lemma i_pc (e : (fro p h).comp s = t) (x : U.E.atPt s) :
    U.i _ (U.pc p h s x) =
      U.E.mapPt (fro p h) e x - (U.mapOver U (.fr A p h e)).here x := by
  subst t
  exact (U.exists_pc p h s).choose_spec x

lemma pc_i (e : (fro p h).comp s = t) (v : Fin U.n → R) :
    U.pc p h s (U.i _ v) =
      ((fro p h) ∘ v) - U.onVecOver U (.fr A p h e) (.id R) v := by
  apply U.inj (Sp.pt t)
  rw [U.i_pc p h e, map_sub, U.mapPt_i, U.mapOver_here_i]
  rfl

lemma pc_natural {s' : k →+* S} (φ : R →+* S) (e : φ.comp s = s') (x : U.E.atPt s) :
    U.pc p (fro_char φ h) s' (U.E.mapPt φ e x) = φ ∘ U.pc p h s x := by
  let t := (fro p h).comp s
  let t' := φ.comp t
  have et' : (fro p (fro_char φ h)).comp s' = t' :=
    HomOver.fro_bc (t := t) rfl φ e rfl
  apply U.inj (Sp.pt t')
  rw [U.i_pc _ _ et']
  unfold Function.comp
  rw [← U.mapPt_i (i := t) φ rfl, U.i_pc p h (t := t) rfl, map_sub,
      HomOver.mapPt_here _ φ e, ← U.mapOver_bc, HomOver.fr_bc]
  congr 1
  rw [mapPt_mapPt,mapPt_mapPt]
  exact DFunLike.congr_fun (mapPt_congr _ (fro_comp p h φ)) _

/-- Lift of Verschiebung. -/
def vtil (e : (fro p h).comp s = t) : A.atPt t →+ U.E.atPt s :=
  open scoped Classical in
  if hf : ∃ f : A.atPt t →+ U.E.atPt s,
      ∀ x, f (U.p.pt _ x) = (U.mapOver U (.versch A p h e)).here x
  then hf.choose else 0

end OAI.NumberTheory.Transcendence.AGp.UVE
