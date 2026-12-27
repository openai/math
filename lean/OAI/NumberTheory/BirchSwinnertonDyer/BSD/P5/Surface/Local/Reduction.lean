module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Surface.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Surface.Local.Trace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Model
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Existence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Proper
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Dim
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalValuation

/-!
# Good reduction and trace at seven, for the horizontal cubic curves
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Surface.Local
open Common CategoryTheory Gale Cubic IsLocalRing

variable {F : Type} [NontriviallyNormedField F] [LocalFld F]

local notation "O" => LocalInt F
local notation "ι" => algebraMap (LocalInt F) F

structure GoodTrace (A : AV F) (a : ℤ) : Prop where
  good : A.special.IsAV
  dim : A.special.dim = 1
  trace : av_a A.special = a

lemma GoodTrace.eq_of_isogenous {A B : AV F} {a b : ℤ}
    (ha : GoodTrace A a) (hb : GoodTrace B b)
    (h : A.toGS.Isogenous B.toGS) : a = b := by
  have := ha.good
  have := hb.good
  rw [← ha.trace, ← hb.trace]
  obtain ⟨u,n,hn,v,hu,hv⟩ := h
  refine trace_eq ha.dim hb.dim ⟨A.specialMap B u,n,hn,B.specialMap A v,?_,?_⟩
  · rw [← AV.specialMap_comp,hu,map_nsmul,AV.specialMap_id]
  · rw [← AV.specialMap_comp,hv,map_nsmul,AV.specialMap_id]

private lemma of_iso (A : AV F) (G : GS (LocalRes F)) [G.IsAV]
    (d : G.dim = 1) (e : A.special ≅ G) :
    GoodTrace A (av_a G) := by
  have := GS.IsAV.of_iso e
  have d' := (GS.dim_iso e).trans d
  exact ⟨this,d',trace_eq d' d (.of_iso e)⟩

open AlgebraicGeometry in
private lemma of_cubic (V : WeierstrassCurve O) [V.IsElliptic] :
    GoodTrace (ec (V.map ι)).toAV (av_a (grp (V.map (residue O)))) := by
  let A := (ec (V.map ι)).toAV
  let M : GroupModel O A.toGS := ⟨grp V, 𝟙 _⟩
  obtain ⟨s,-⟩ := space_good V
  have : M.scheme.IsSmooth := ⟨(space V).model,SmoothOfRelativeDimension.smooth 1 _⟩
  have : IsProper M.scheme.scheme.hom := inferInstanceAs (IsProper (space V).scheme.hom)
  have : IsIso M.generic := inferInstanceAs (IsIso (𝟙 _))
  exact of_iso A _ (dim _) <| (GS.baseChange (residue O)).mapIso
    (A.localNeron_spec.mapIso M.isNeron_of_proper (.refl _))

section Shapes

variable {R S : Type} [CommRing R] [CommRing S]

/-- `e = 0`: original; `e = 1`: twist. -/
@[expose] def shape (e : ℕ) (b : R) := form (b^e) (b^(e+1))

lemma map_shape (e : ℕ) (b : R) (i : R →+* S) :
    (shape e b).map i = shape e (i b) := by
  simp [shape,map_form]

end Shapes

@[expose] def seven (e n : ℕ) : ℤ := if n = 2 then 0 else if e = 0 then 4 else -4

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

variable {e n : ℕ} (he : e = 0 ∨ e = 1) (hn : n = 2 ∨ n = 3)
include he hn

private lemma count [h : (shape e (n : ZMod 7)).IsElliptic] :
    av_a (grp (shape e (n : ZMod 7))) = seven e n := by
  let W := shape e (n : ZMod 7)
  let f := (ofPt W (.id _)).symm.toEquiv.trans W.toAffine.pointEquiv
  rw [av_a,Nat.card_eq_fintype_card,ZMod.card]
  change _ - (Nat.card ((grp W).pt (.id _)) : ℤ) = _
  rw [Nat.card_congr f]
  simp only [W,shape,equation_form]
  change _ - (Nat.card (Option _) : ℤ) = _
  rw [Nat.card_eq_fintype_card]
  rcases he with rfl|rfl <;> rcases hn with rfl|rfl <;> decide

lemma of_seven [CharP (LocalRes F) 7]
    (d : ℕ) (hc : Nat.card (LocalRes F) = 7^d)
    (b : O) (hb : residue O b = n)
    (W : WeierstrassCurve F) [W.IsElliptic]
    (hw : W = shape e (ι b)) :
    GoodTrace (ec W).toAV (recur (seven e n) 7 d) := by
  let := (ZMod.castHom (dvd_refl 7) (LocalRes F)).toAlgebra
  have hd : Module.finrank (ZMod 7) (LocalRes F) = d := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 7),
      Nat.card_eq_fintype_card,ZMod.card] at hc
    exact pow_right_strictMono₀ (by decide) |>.injective hc
  let X := shape e (n : ZMod 7)
  have : X.IsElliptic := by
    refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
    dsimp only [X,shape]
    rw [delta_form]
    rcases he with rfl|rfl <;> rcases hn with rfl|rfl <;> decide
  let i := algebraMap (ZMod 7) (LocalRes F)
  have hy : (shape e b).map (residue O) = X.map i := by
    rw [map_shape,map_shape,hb,map_natCast]
  have : (shape e b).IsElliptic := by
    refine ⟨?_⟩
    rw [← isUnit_map_iff (residue O), ← WeierstrassCurve.map_Δ, hy]
    exact WeierstrassCurve.IsElliptic.isUnit
  rw [← map_shape] at hw
  subst W
  have hz := trace_bc (dim X) (LocalRes F)
  rw [grp_bc,count he hn,Nat.card_eq_fintype_card,ZMod.card,hd,Nat.cast_ofNat] at hz
  have ge : grp ((shape e b).map (residue O)) = grp (X.map i) :=
    by congr 1
  rw [← hz, ← ge]
  exact of_cubic (shape e b)

omit he hn

private lemma recur_mod (a : ℤ) (i : ℕ) :
    (recur a 7 (i+1) : ZMod 7) = (a : ZMod 7)^(i+1) := by
  induction i with
  | zero => simp [recur]
  | succ i ih =>
    rw [recur,Int.cast_sub,Int.cast_mul,Int.cast_mul,
      show ((7:ℤ) : ZMod 7) = 0 by decide,zero_mul,sub_zero,ih,pow_succ' _ (i+1)]

lemma traces_differ (d : ℕ) (hd : 0 < d) :
    recur (seven 0 2) 7 d ≠ recur (seven 0 3) 7 d := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  intro h
  apply_fun (fun a : ℤ => (a : ZMod 7)) at h
  rw [recur_mod,recur_mod,show seven 0 2 = 0 from rfl,Int.cast_zero,
    zero_pow hd.ne'] at h
  exact pow_ne_zero _ (by decide) h.symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Surface.Local
