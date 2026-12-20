module
import OAI.AlgebraicGeometry.FunctionFieldBSD.JetCompression.CornerCodes.Exact

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.HilbertSchemes.Sections
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EventualExtension
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Push
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Twist
public import OAI.NumberTheory.Transcendence.Geo.QC.Projective

/-! # Ideal module and high twist restriction -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function Filter OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.ModSh

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Moduli.S

variable {X Y : Scheme.{0}} {L : X.Line} {M : Y.Line}

variable (i : Y ⟶ X)

/-- Ideal as a submodule. -/
def idealModule : X.𝒪.self.Sub :=
  i.map𝒪.toMod.transpose.ker

def idealInclus (L : X.Line) : ((idealModule i).mod.twist L).Hom L.toMod :=
  (twistSelf L).toHom.comp ((idealModule i).subtype.twist L)

variable [IsClosedImmersion i]

lemma idealModule_fp [IsLocallyNoetherian X] : (idealModule i).mod.FP :=
  FP.ker _ X.𝒪.vbOfRank_self.fp (Y.𝒪.vbOfRank_self.fp.fwd i).qc

private lemma ker_tr {N : Y.Mod} {u : Map i.map𝒪 X.𝒪.self N}
    (h : u.IsBC) (x : X) :
    LinearMap.ker (u.transpose x) = i.ker.stalk x := by
  rw [h.ker_transpose_closed]
  exact Ideal.mul_top _

lemma idealModule_stalk (x : X) :
    idealModule i x = i.ker.stalk x :=
  ker_tr i i.map𝒪.isBC_toMod x

lemma idealExact (e : i.lineMap L = M) :
    ShortExact (idealInclus i L) (i.map𝒪.mapLineOfEq e).transpose := by
  have h := i.map𝒪.isBC_mapLineOfEq e
  refine ⟨fun _ => Subtype.val_injective, fun x => ?_, h.surjective_transpose_closed⟩
  rw [LinearMap.exact_iff, h.ker_transpose_closed]
  exact (Ideal.mul_top _).trans ((idealModule_stalk i x).symm.trans
    (Submodule.range_subtype _).symm)

variable {A B : Type} [CommRing A] [CommRing B] {p : X ⟶ Sp A} {q : Y ⟶ Sp B}
  {σ : A →+* B}

omit [IsClosedImmersion i] in
lemma res_fact (w : i ≫ p = q ≫ Sp.map σ) (e : i.lineMap L = M) (s : S p L) :
    res w e s = (M.toMod.counit i).sections
      ((i.map𝒪.mapLineOfEq e).transpose.sections s) :=
  ext (funext fun _ => ((i.map𝒪.mapLineOfEq e).counitMod_transpose ..).symm)

lemma exact_res (w : i ≫ p = q ≫ Sp.map σ) (e : i.lineMap L = M) :
    Function.Exact (idealInclus i L).sections (res w e) := by
  intro s
  have hs := res_fact i w e (s : S p L)
  rw [hs]
  refine (map_eq_zero_iff _ (M.toMod.isPush_counit i).bijective_sections.injective).trans ?_
  exact (idealExact i e).exact_on_sections s

lemma eventually_res_surj [IsNoetherianRing A] [IsProper p]
    (w : i ≫ p = q ≫ Sp.map σ) (ha : L.IsAmple) :
    ∀ᶠ n : ℕ in atTop, ∀ (M : Y.Line) (e : i.lineMap (L^n) = M),
      Function.Surjective (res w e) := by
  have := p.noetherian_dom
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    ((idealModule_fp i).eventually_acyclic p ha)] with n ac M e s
  rw [zpow_natCast] at ac
  obtain ⟨t,ht⟩ := (M.toMod.isPush_counit i).bijective_sections.surjective s
  obtain ⟨v,hv⟩ := (idealExact i e).surjective_sections ac t
  exact ⟨v,(res_fact ..).trans ((congrArg _ hv).trans ht)⟩

lemma eventually_cut [IsLocallyNoetherian X] [CompactSpace X] [QuasiSeparatedSpace X]
    (p : X ⟶ Sp A) (ha : L.IsAmple) :
    ∀ᶠ n : ℕ in atTop, ∃ (m : ℕ) (s : Fin m → S p (L^n)),
      ∀ x : X, i.ker.stalk x = Ideal.span (Set.range (fun j => raw (s j) x)) := by
  have fp := idealModule_fp i
  filter_upwards [ha.eventually_generated fp.qc fp.ft] with n gen
  obtain ⟨m,gm⟩ := GeneratedOn.finite_genOn gen isCompact_univ
    (fun x _ => (fp.twist _).ft x)
  obtain ⟨t,reg,span⟩ := genOn_iff_span.mp gm
  refine ⟨m,fun j => (idealInclus i _).sections
    (Sheets.mkGlobal _ (t j) (Sheets.global_of_regAt (fun _ => reg j trivial))), fun x => ?_⟩
  rw [← idealModule_stalk]
  have e := congrArg (Submodule.map (idealModule i x).subtype) (span x trivial)
  rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype] at e
  exact e.symm

end OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Moduli.S
