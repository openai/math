module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Brief
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Points

/-!
# Short Weierstrass model as elliptic curve
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common

namespace BSD.Modular.Switch

namespace Brief

variable {K L M : Type} [Field K] [Field L] [Field M] [CharZero K] [CharZero L] [CharZero M]
variable (E : Brief K)

@[instance_reducible]
def ec : EC K := Cubic.ec E.curve

lemma ec_ofShort (W : WeierstrassCurve K) [W.IsElliptic] [W.IsShortNF] :
    (ofShort W).ec = Cubic.ec W := by
  have : ∀ (V U : WeierstrassCurve K) [V.IsElliptic] [U.IsElliptic],
      V = U → Cubic.ec V = Cubic.ec U := by rintro V U _ _ rfl; rfl
  exact this _ _ (curve_ofShort _)

open Classical

def affineEquiv (V : WeierstrassCurve K) (h : E.curve = V) :
    E.Pt ≃+ V.toAffine.Point := h ▸ (AddEquiv.refl E.Pt)

lemma affineEquiv_pt (V : WeierstrassCurve K) [V.IsElliptic] (h : E.curve = V)
    {x y : K} (e : E.Eqn x y) :
    E.affineEquiv V h e.pt =
    .mk (show V.toAffine.Equation x y from h ▸ (E.equation_iff x y).mpr e) := by
  subst V
  rfl

def link (f : K →+* L) : (E.map f).Pt ≃+ E.ec.pt f :=
  ((E.map f).affineEquiv _ (E.curve_map f)).trans (Cubic.ofPt _ _)

lemma link_pt (f : K →+* L) {x y : L} (e : (E.map f).Eqn x y) :
    E.link f e.pt =
    Cubic.aff E.curve f x y (E.curve_map f ▸ (equation_iff ..).mpr e) := by
  rw [link, AddEquiv.trans_apply, affineEquiv_pt]
  exact Cubic.ofPt_mk E.curve f (E.curve_map f ▸ (equation_iff ..).mpr e)

lemma map_link {f : K →+* L} {g : K →+* M}
    (i : L →+* M) (h : i.comp f = g) (P : (E.map f).Pt) :
    E.ec.map i h (E.link f P) = E.link g (Pt.map i (by subst g; rfl) P) := by
  obtain rfl|hn := eq_or_ne P 0
  · simp
  · obtain ⟨x,y,e,rfl⟩ := Pt.aff hn
    rw [Pt.map_pt, link_pt, link_pt]
    exact Cubic.map_aff _ _ _ _ _ _

abbrev pts (L : Type) [Field L] [CharZero L] (E : Brief ℚ) :
    (E.cast L).Pt ≃+ E.ec.pts L := E.link _

end Brief

end BSD.Modular.Switch

end OAI.NumberTheory.BirchSwinnertonDyer
