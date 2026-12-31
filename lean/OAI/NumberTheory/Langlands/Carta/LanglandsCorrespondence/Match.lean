module

public import OAI.NumberTheory.Langlands.Carta.LanglandsCorrespondence.Matrices
public import OAI.NumberTheory.Langlands.Carta.LanglandsCorrespondence.Geometry
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.ParamCorr
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.Independence
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LLCAPI
import OAI.NumberTheory.Langlands.Carta.LanglandsCorrespondence.Compatible
import OAI.NumberTheory.Langlands.Carta.LanglandsCorrespondence.Transfer
import OAI.NumberTheory.Langlands.Param.Unitary
import OAI.NumberTheory.Langlands.FRep.SimpleBase
import OAI.NumberTheory.Langlands.HilbRep.Basic

/-!
# The correspondence for a Scene

Use the bijection on unitary classes to match cusps with eligible matrix
representations. Local-global compatibility gives all-place profiles; the
unramified part implies the much thinner matching condition in `Surface`.
Conversely, Satake uniqueness shows even that condition recognizes the correspondence.
-/

public noncomputable section

set_option autoImplicit false

open NumberField

namespace OAI.NumberTheory.Langlands.Carta.LanglandsCorrespondence

open GlobalLanglandsGroup

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

section
variable [HasLoc K] {n : ℕ}

/-- Parameter profile compatibility at each place. -/
@[expose] def Profile (P : UCusp F n) (ρ : ZF K ι →ₜ* GLC n) : Prop :=
  (∀ v, (P.params.finite v).rep.Iso (asRep (ρ.comp (locFin K ι v)).toMonoidHom)) ∧
  (∀ v, (P.params.infinite v).rep.Iso (asRep (ρ.comp (locInf K ι v)).toMonoidHom))

@[expose] def Profiles : Prop :=
  ∀ n [NeZero n] (π : Global F n) ρ, Matches (atlas F) (phi K ι) π ρ →
    ∃ P : UCusp F n, π.IsIso P.rep ∧ Profile K ι P ρ

end

variable [HasCoeff K]

section

variable {K ι} {n : ℕ} [NeZero n]

private abbrev Paired (P : UCusp F n) (ρ : ZF K ι →ₜ* GLC n) : Prop :=
  (coeff K ι P).rep.Iso (asRep ρ.toMonoidHom)

variable {P : UCusp F n} {ρ : ZF K ι →ₜ* GLC n}

section
variable [Corr K]

private lemma eligible (a : Paired P ρ) : Eligible ρ :=
  (eligible_iff (NeZero.ne _) ρ).mpr
    ⟨a.simple.mp (Corr.simple K ι P), a.unitary.mp (coeff K ι P).urep.rep_UNITARY⟩

variable (K ι) in
private lemma partner (P : UCusp F n) : ∃ ρ : ZF K ι →ₜ* GLC n, Paired P ρ := by
  let Y := (coeff K ι P).urep
  obtain ⟨ρ, a, _⟩ := exists_asRep _ Y.rep_UNITARY (Y.dim_rep.trans (Corr.dim K ι P))
  exact ⟨ρ, a⟩

private lemma partner' (e : Eligible ρ) : ∃ P, Paired P ρ := by
  obtain ⟨s, Y, i⟩ := (eligible_iff (NeZero.ne _) _).mp e
  have a := Y.cl_iso.trans i.symm
  obtain ⟨P, hP⟩ := Corr.surjective K ι Y.cl (a.simple.mpr s)
    (Y.cl.urep.dim_rep.symm.trans (a.dim.trans (dim_asRep _)))
  exact ⟨P, by rw [Paired, hP]; exact a⟩

end

variable [HasLoc K] [ParamCorr K]

private lemma profile (a : Paired P ρ) : Profile K ι P ρ := by
  let X := coeff K ι P
  have atMap {G : Type} [Group G] [TopologicalSpace G] (r : G →ₜ* ZF K ι) :
      (X.toParam.comp r).rep.Iso (asRep (ρ.comp r).toMonoidHom) :=
    (X.unitary_toParam.rep_comp r).trans
      ((X.rep_toParam.trans a).comp r.toMonoidHom)
  rw [Profile, ParamCorr.cusp K ι P]
  exact ⟨fun v => atMap (locFin K ι v), fun v => atMap (locInf K ι v)⟩

variable [LocalReciprocityGL] [Satake.Classify] {π : Global F n}

private lemma exact_match (d : Dictionary F n) (i : π.IsIso P.rep)
    (a : Paired P ρ) (v : FinPlace F) :
    (Unramified (atlas F n) π v ↔ ∀ x ∈ ram K ι v, ρ x = 1) ∧
      (Unramified (atlas F n) π v →
        (atlas F n).SatakeMatch π v (roots (ρ (phi K ι v)))) := by
  rw [unramified_params d P i v]
  have r := (profile a).1 v
  constructor
  · rw [unramified_matrix _ _ r]
    exact ⟨fun h _ ⟨g, hg, e⟩ => e ▸ h g hg, fun h g hg => h _ ⟨g, hg, rfl⟩⟩
  · intro h
    have s := satake_params d P i v h
    rw [eulerRoots_matrix _ _ r h] at s
    exact s

variable [Corr K]

private lemma recognizes (d : Dictionary F n) (i : π.IsIso P.rep)
    (a : Paired P ρ) : Matches (atlas F) (phi K ι) π ρ := by
  have c := (d.cusp π).mpr ⟨P, i⟩
  exact ⟨c, eligible a,
    (d.charter.regular π c).cofinite.mono fun v => (exact_match d i a v).2⟩

private lemma paired (d : Dictionary F n) (h : Fun.Independence)
    (m : Matches (atlas F) (phi K ι) π ρ) (i : π.IsIso P.rep) :
    Paired P ρ := by
  obtain ⟨Q, b⟩ := partner' m.2.1
  suffices P = Q by rwa [this]
  apply (Isobar.of_inj _ _).mp
  apply h.unique
  have j := HilbRep.IsIso.refl Q.rep
  refine ((m.2.2.and (recognizes d j b).2.2).mono ?_).filter_mono degreeOne_le_cofinite
  rintro v ⟨p, q⟩
  rw [Isobar.satake_of, Isobar.satake_of, ← ((d.satake P i v _).mp p).2,
    ← ((d.satake Q j v _).mp q).2]

variable (K ι) in
private lemma correspondence (d : Dictionary F n) (h : Fun.Independence) :
    Correspondence (atlas F) (phi K ι) (ram K ι) n where
  toMatrix π c := by
    obtain ⟨P, i⟩ := (d.cusp π).mp c
    obtain ⟨ρ, a⟩ := partner K ι P
    exact ⟨ρ, recognizes d i a⟩
  toCusp ρ e := by
    obtain ⟨P, a⟩ := partner' e
    exact ⟨_, recognizes d (.refl P.rep) a⟩
  classes π π' ρ ρ' m m' := by
    obtain ⟨P, i⟩ := (d.cusp π).mp m.1
    obtain ⟨Q, j⟩ := (d.cusp π').mp m'.1
    have b := paired d h m' j
    constructor
    · intro e
      exact (iso_asRep _ _).mp ((paired d h m (e.trans j)).symm.trans b)
    · intro c
      have a := paired d h m i
      have eq : P = Q := Corr.injective K ι <| (URep.Class.rep_iso_iff _ _).mp <|
        a.trans (((iso_asRep _ _).mpr c).trans b.symm)
      subst Q
      exact i.trans j.symm
  unramified π ρ m := by
    obtain ⟨P, i⟩ := (d.cusp π).mp m.1
    exact exact_match d i (paired d h m i)

end

theorem sound [HasLoc K] [ParamCorr K] [LocalReciprocityGL] [Satake.Classify] [Corr K]
    [LocCompatible K] [ComponentArtin K]
    (d : HaveDictionary) (h : Fun.Independence) :
    Sound (scene K ι).toWorld ∧ Profiles K ι := by
  refine ⟨⟨?_, compatible K ι, ?_⟩, ?_⟩
  · intro n hn
    have : NeZero n := ⟨hn⟩
    exact (d F n).charter
  · intro n hn
    have : NeZero n := ⟨hn⟩
    exact correspondence K ι (d F n) h
  · intro n _ π ρ m
    obtain ⟨P, i⟩ := ((d F n).cusp π).mp m.1
    exact ⟨P, i, profile (paired (d F n) h m i)⟩

end OAI.NumberTheory.Langlands.Carta.LanglandsCorrespondence
