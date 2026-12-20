module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.SheafMap
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Operations
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.TwistRank

/-!
# TB and ModSh: twisting by a line

`Rep.twist`, `Neutral.twistSheaf`.
-/

@[expose] public section
noncomputable section
open CategoryTheory OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.Scheme
open Matrix Filter

namespace TB
variable {X : Scheme.{0}} {M N : X.Mod} {i j : Type}

def Coord.twist (c : Coord i M) (L : X.Line) : Coord i (M.twist L) := ⟨c.stalk⟩

lemma Coord.raw_twist (c : Coord i M) (L : X.Line) (s : M.Raw) :
    (c.twist L).raw s = c.raw s := rfl

variable [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]
    {c : Coord i M} {A : X.TB i} {B : X.TB j}

lemma RegAt.smul_twist {x : X} {s} (h : A.RegAt x s) {L : X.Line} {t : X.Raw}
    (ht : L.RegAt x t) : (A.twist L).RegAt x (X.rawR0 t • s) := by
  rw [regAt_iff_small]
  filter_upwards [regAt_iff_small.mp h, nhds_small ht.eventually] with U hs ht
  rw [pull_twist,vmap_smul,U.ι.r0_rawR0]
  exact hs.smul_twist (LineBundle.RegOn.pull_ι fun _ hy ↦ ht _ hy)

lemma Rep.twist (h : A.Rep c) (L : X.Line) : (A.twist L).Rep (c.twist L) := by
  refine .mk' (h.rank.twist L).vb h.bc ?_
  intro x s hs
  obtain ⟨u,hu⟩ := L.exists_frame x
  have d := (h.regAt (hu.twist_iff.mp hs)).smul_twist hu
  rw [LinearMap.map_smulₛₗ, smul_smul, ← map_mul, Units.mul_inv, map_one, one_smul] at d
  exact d

lemma Rep.regAt_twist_iff (h : A.Rep c) (L : X.Line) (x : X) (s : M.Raw) :
    (A.twist L).RegAt x (c.raw s) ↔ (M.twist L).RegAt x s :=
  (h.twist L).regAt_iff

lemma Rep.coord_equiv_symm (ha : A.Rep c) (s) :
    c.raw (ha.equiv.symm.toHom.rawMap s) = A.coord s := by
  rw [← ha.coord_equiv]
  exact congrArg _ (funext fun x ↦ (ha.equiv x).apply_symm_apply (s x))

namespace Neutral

/-- Associated sheaf of a twist ↔ twist of the associated sheaf. -/
def twistSheaf (ha : A.Neutral) (L : X.Line) :
    (A.twist L).sheaf.Equiv (A.sheaf.twist L) :=
  (ha.rep.twist L).equiv.symm

lemma coord_twistSheaf (ha : A.Neutral) (L : X.Line) (s) :
    A.coord ((ha.twistSheaf L).toHom.rawMap s) = (A.twist L).coord s :=
  (ha.rep.twist L).coord_equiv_symm s

lemma stalk_twistSheaf (ha : A.Neutral) (L : X.Line) (p : X.GeomPt) (v) :
    A.coords.stalk p (ha.twistSheaf L p.center v) = (A.twist L).coords.stalk p v := by
  obtain ⟨s,_,rfl⟩ := (A.twist L).sheaf.exists_regAt v
  change A.coords.stalk p ((ha.twistSheaf L).toHom.rawMap s p.center) = _
  rw [← A.coords.eval_raw, ← (A.twist L).coords.eval_raw, ha.coord_twistSheaf]

lemma coord_twistSheaf_symm (ha : A.Neutral) (L : X.Line) (s : A.sheaf.Raw) :
    (A.twist L).coord ((ha.twistSheaf L).symm.toHom.rawMap s) = A.coord s :=
  (ha.rep.twist L).coord_equiv s

lemma twistSheaf_hom (ha : A.Neutral) (hb : B.Neutral) {F}
    (h : A.Hom B F) (L : X.Line) (x : X) (v) :
    hb.twistSheaf L x ((h.twist L).sheaf x v) =
      h.sheaf x (ha.twistSheaf L x v) := by
  obtain ⟨p,rfl⟩ := OverPoint.center_surjective x
  apply hb.bc.injective p
  rw [hb.stalk_twistSheaf,
    ((h.twist L).hasMatrix (ha.twist L) (hb.twist L)).stalk,
    (h.hasMatrix ha hb).stalk,ha.stalk_twistSheaf]

lemma twistSheaf_smul (ha : A.Neutral) (L : X.Line) (s : X.Raw)
    (h : A.Hom (A.twist L) (X.rawR0 s • 1)) (x : X) (v : A.sheaf x) :
    ha.twistSheaf L x (h.sheaf x v) = (s x : X.𝒪 x) • v := by
  obtain ⟨p,rfl⟩ := OverPoint.center_surjective x
  apply ha.bc.injective p
  rw [ha.stalk_twistSheaf, (h.hasMatrix ha (ha.twist L)).stalk,
    rmap_smul,rmap_one,smul_mulVec,one_mulVec,eval_rawR0, LinearMap.map_smulₛₗ]

end Neutral
end TB
end AlgebraicGeometry.Scheme
