module

public import OAI.NumberTheory.BSD.C04.D.Finish.Raw
public import OAI.NumberTheory.BSD.Central.Arith.Defs
public import OAI.NumberTheory.BSD.C14.Dual.PlaceDefs
import OAI.NumberTheory.BSD.C03.Lit.Budget
import OAI.NumberTheory.BSD.Central.Arith.Down

/-! # Realization along sectors of an arithmetic system -/

@[expose] public section

noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OrderDual
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD

namespace ArithSys

abbrev sector (S : ArithSys) (s : C04.Sector) : S.A.Place := S.spot s.v

def tapeOverlap (S : ArithSys) (B : S.A.Bundle) (s : C04.Sector) (d : ℝ) (x y : B.DCut) : ℝ :=
  (S.sector s).dualOverlap d B x y

@[simp] lemma n_sector (S : ArithSys) (s : C04.Sector) :
    (S.sector s).n = s.weight := S.n_spot _

end ArithSys

abbrev C04.Realization (S : ArithSys) (a : C04.Ambient C04.Sector) :=
  C04.RawRealization S.A S.sector a

namespace AC.Place

open ShaFiniteness Stage Obj

lemma dualOverlap_eq_len {A : AC} [A.Tensor] (v : A.Place)
    (d : ℝ) (B : A.Bundle) (x y : B.DCut) :
    v.dualOverlap d B x y = len (v.dspec d B x ⊓ v.dspec d B y) := by
  rw [dualOverlap, sub_div, DCut.len_def, ofDual_inf,
      ofDual_dspec, ofDual_dspec, specL, specL,
      ← OrderIso.map_sup, v.len_wrapR, v.ord_len,
      v.vol_RL, ← v.ord_wt_R, v.ord_wt]

end AC.Place

lemma ArithSys.tapeOverlap_eq_len
    (S : ArithSys) (B : S.A.Bundle) (s : C04.Sector) (d : ℝ) (x y : B.DCut) :
    S.tapeOverlap B s d x y =
      len ((S.sector s).dspec d B x ⊓ (S.sector s).dspec d B y) :=
  (S.sector s).dualOverlap_eq_len d B x y

/-- The sector of the rational prime itself. -/
def C04.Sector.rat (p : Nat.Primes) : C04.Sector where
  F := ⊥
  p := p
  v := Classical.choice inferInstance
  gal := isGalois_bot

namespace ArithSys

private lemma place_ext {A : AC} [A.Tensor] {x y : A.Place}
    (h : x.toBarePlace = y.toBarePlace)
    (hd : ∀ t (B : A.Bundle) (U : B.Cut),
      (x.down y t B.obj).map (x.spec t B U) = y.spec t B U) : x = y := by
  obtain ⟨x,⟨mx,sx,dx,lx,tx,cx,rx⟩⟩ := x
  obtain ⟨y,⟨my,sy,dy,ly,ty,cy,ry⟩⟩ := y
  change x = y at h
  subst y
  have e : sx = sy := by
    funext t B U
    have hh := hd t B U
    change (x.down x t B.obj).map (sx t B U) = sy t B U at hh
    simpa using hh
  subst sy
  rfl

lemma sector_rat (S : ArithSys) (p : Nat.Primes) :
    S.sector (.rat p) = S.place p := by
  change S.spot (_ : Spot ⊥ (some p)) = _
  symm
  apply place_ext _ (S.down_spec _)
  apply congrArg S.coord.here
  exact Lit.Region.budget_injective (Spot.budget_bot _ le_top).symm

end ArithSys
end OAI.NumberTheory.BSD
