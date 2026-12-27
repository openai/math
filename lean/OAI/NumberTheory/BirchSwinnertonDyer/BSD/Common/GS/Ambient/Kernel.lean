module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Pack

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.SplitK
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.PackSplit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CoeffGeo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.AmbientDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.GeoMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.RealizationTorus
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RealizationExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoHigh

/-!
# Homology as integral filtered kernel
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Ambient

open _root_.CategoryTheory CategoryTheory P4 Pool Log Module

variable {K : Type} [Field K] [NumberField K]
  {G H : GS K} (a : Ambient ℚ G) (b : Ambient ℚ H)
  {C : Context} (P : Pool C) (j : K →ₐ[ℚ] AlgebraicClosure ℚ)


section
variable {V W Z : GS ℚ} [V.IsSplitSemiAV] [W.IsSplitSemiAV] [Z.IsSplitSemiAV]

def geoD (f : V.HomOver W K) : P.D V.primary ⟶ P.D W.primary :=
  P.dmap V.primary W.primary (f.mapOver j).geoCof

lemma geoD_comp (f : V.HomOver W K) (g : W.HomOver Z K) :
    geoD P j (f ≫ g) = geoD P j f ≫ geoD P j g := by
  rw [geoD,NatHom.comp_mapOver,NatHom.comp_geoCof]
  exact P.dmap_comp _ W.primary _ _ _

lemma geoD_base (f : V ⟶ W) :
    geoD P j (f.baseChange K) = P.mapD ⟨f.cof⟩ := by
  rw [geoD,NatHom.baseChange_mapOver,NatHom.baseChange_geoCof]
  rfl
end

section
variable {V W : GS ℚ} [V.IsSplitSemiAV] [W.IsSplitSemiAV]

lemma geoD_filtered (f : V.HomOver W K) : P.Filtered (geoD P j f) :=
  P.filtered_dmap ..

def geoJ (f : V.HomOver W K) : P.J V.primary ⟶ P.J W.primary := P.onJ (geoD P j f)
end

/-- The map cutting out G. -/
def q : a.Y.HomOver a.A.toGS K :=
  a.π.baseChange K ≫ a.e


lemma designated_of_exact {Y Z W : GS ℚ} [hy : Y.IsSplitTorus] [Z.IsSplitSemiAV]
    [W.IsSplitSemiAV] {i : Y ⟶ Z} {p : Z ⟶ W} (h : SmoothExact i p) :
    Coeff.Designated i.cof p.cof where
  split := h.cof_splitting
  tag := .inl ⟨BSD.Common.GS.cof_low _, BSD.Common.GS.cof_low _, BSD.Common.GS.cof_low _⟩
  weights := by
    obtain ⟨n,⟨e⟩⟩ := hy.split
    exact Or.inr ((Coeff.DRWeights.trivial (.fin n)).twist.of_iso
      (splitTorus.cofIso _ ≪≫ cofIso e.symm))

lemma designated : Coeff.Designated a.i.cof a.π.cof := designated_of_exact a.smoothExact

def splitπ : P.FilteredSplit
    (⟨a.i.cof⟩ : a.T.primary ⟶ a.Y.primary)
    (⟨a.π.cof⟩ : a.Y.primary ⟶ a.A.toGS.primary) :=
  P.desplit _ _ a.designated

def sD : P.D a.A.toGS.primary ⟶ P.D a.Y.primary := (a.splitπ P).s

lemma sD_filtered : P.Filtered (a.sD P) := (a.splitπ P).filtered_s

def sJ : P.J a.A.toGS.primary ⟶ P.J a.Y.primary := P.onJ (a.sD P)

lemma s_shows : Shows C (fun P => a.sD P) :=
  (desplitFamily C (⟨a.i.cof⟩ : a.T.primary ⟶ a.Y.primary)
    (⟨a.π.cof⟩ : a.Y.primary ⟶ a.A.toGS.primary) a.designated).shows_s

lemma regD : geoD P j a.q ≫ a.sD P ≫ geoD P j a.q = geoD P j a.q := by
  rw [q,geoD_comp,geoD_base,Category.assoc,← Category.assoc (a.sD P)]
  suffices h : a.sD P ≫ P.mapD (⟨a.π.cof⟩ : a.Y.primary ⟶ a.A.toGS.primary) = 𝟙 _ by
    rw [h,Category.id_comp,← geoD_comp, a.idem]
  exact (a.splitπ P).s_p


lemma regJ : geoJ P j a.q ≫ a.sJ P ≫ geoJ P j a.q = geoJ P j a.q := by
  have h := congrArg P.onJ (a.regD P j)
  have f := geoD_filtered P j a.q
  rwa [((a.sD_filtered P).comp f).compJ,f.compJ] at h

def dKer : SplitK (geoD P j a.q) := .raw _ _ (a.regD P j)

def jKer : SplitK (geoJ P j a.q) := .raw _ _ (a.regJ P j)

/-- Homology. -/
abbrev homology := (a.dKer P j).X

/-- Its Lie quotient. -/
abbrev quotient := (a.jKer P j).X

def proj : a.homology P j ⟶ a.quotient P j :=
  (a.dKer P j).restrict (a.jKer P j) (P.projJ _)

def sec : a.quotient P j ⟶ a.homology P j :=
  (a.jKer P j).restrict (a.dKer P j) (P.incJ _)

private lemma respects :
    a.proj P j ≫ (a.jKer P j).i = (a.dKer P j).i ≫ P.projJ _ ∧
    (a.dKer P j).p ≫ a.proj P j = P.projJ _ ≫ (a.jKer P j).p :=
  (a.dKer P j).respects (a.jKer P j)
    (geoD_filtered P j a.q).proj (a.sD_filtered P).proj


@[reassoc]
lemma proj_i : a.proj P j ≫ (a.jKer P j).i = (a.dKer P j).i ≫ P.projJ _ :=
  (a.respects P j).1

@[reassoc]
lemma p_proj : (a.dKer P j).p ≫ a.proj P j = P.projJ _ ≫ (a.jKer P j).p :=
  (a.respects P j).2

@[reassoc]
lemma sec_proj : a.sec P j ≫ a.proj P j = 𝟙 _ :=
  (a.dKer P j).restrict_sec (a.jKer P j) (a.p_proj P j) (P.incJ_projJ _)

variable (C)

lemma shown_dKer :
    SplitK.Shown C.R.W.plotA (.basic 0) Pool.support (fun P => a.dKer P j) :=
  SplitK.shown_raw (showsD C _) (shows_dmap C _ _ _) a.s_shows _

lemma shown_jKer :
    SplitK.Shown C.R.W.plotA (.basic 0) Pool.support (fun P => a.jKer P j) :=
  SplitK.shown_raw (showsJ C _) (shows_jmap C _ _ _) (shows_onJ a.s_shows) _

lemma shows_proj : Shows C (fun P => a.proj P j) :=
  (a.shown_dKer C j).i.comp ((shows_projJ C _).comp (a.shown_jKer C j).p)

lemma shows_sec : Shows C (fun P => a.sec P j) :=
  (a.shown_jKer C j).i.comp ((shows_incJ C _).comp (a.shown_dKer C j).p)

variable {C}

/-! ## Restricted maps -/

variable (f : a.Y.HomOver b.Y K)

def resD : a.homology P j ⟶ b.homology P j :=
  (a.dKer P j).restrict (b.dKer P j) (geoD P j f)

def resJ : a.quotient P j ⟶ b.quotient P j :=
  (a.jKer P j).restrict (b.jKer P j) (geoJ P j f)


@[reassoc]
lemma res_proj : a.resD b P j f ≫ b.proj P j = a.proj P j ≫ a.resJ b P j f := by
  simp only [resD,resJ,SplitK.restrict,Category.assoc,proj_i_assoc,p_proj]
  unfold geoJ
  rw [(geoD_filtered P j f).proj_assoc]

variable (C)

lemma shows_resD : Shows C (fun P => a.resD b P j f) :=
  (a.shown_dKer C j).i.comp ((shows_dmap C _ _ _).comp (b.shown_dKer C j).p)

lemma shows_resJ : Shows C (fun P => a.resJ b P j f) :=
  (a.shown_jKer C j).i.comp ((shows_jmap C _ _ _).comp (b.shown_jKer C j).p)

variable {C}

def color : Timbre K (Raw.unit C.R.A).rational where
  scalar := AddMonoidHom.mk' (fun x => P.alphaHom (j x))
    (fun _ _ => by rw [map_add,alphaHom_add])
  mul x y := by
    change P.alphaHom (j x) ≫ P.alphaHom (j y) = P.alphaHom (j _)
    rw [mul_comm,map_mul,alphaHom_mul]

lemma color_one : (color P j).scalar 1 = 𝟙 _ := by
  change P.alphaHom (j 1) = _
  rw [map_one,alphaHom_one]

lemma color_rat (x : ℚ) : (color P j).scalar (algebraMap ℚ K x) = x • 𝟙 _ := by
  rw [Algebra.algebraMap_eq_smul_one,map_rat_smul, color_one]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Ambient
