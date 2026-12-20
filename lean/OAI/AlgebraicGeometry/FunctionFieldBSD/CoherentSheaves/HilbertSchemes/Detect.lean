module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.HilbertSchemes.High
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.HilbertSchemes.FlatHigh
public import OAI.NumberTheory.Transcendence.Geo.Point.Cart

/-! # Detecting flatness by families through a section -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Moduli

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Lift.HilbertProof

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
  {X : SchFT A} {Y : SchFT R} {p : R →+* A} {i : X.X ⟶ Y.X}

variable {L : Y.X.Line}

lemma based_deform [IsNoetherianRing A] [IsProper X.π] [Flat X.π]
    (sq : i ≫ Y.π = X.π ≫ Sp.map p)
    {ι : Type} [Finite ι] {t : ι → S Y.π L}
    (based : S.Based (fun a => S.res sq rfl (t a)))
    [IsLocalRing B] [IsNoetherianRing B]
    {W : SchFT B} [IsProper W.π] [Flat W.π]
    {j : W.X ⟶ Y.X} {u : R →+* B} (eq : j ≫ Y.π = W.π ≫ Sp.map u)
    {k : Type} [Field k] {r : B →+* k} (sr : Function.Surjective r)
    {a : A →+* k} {Z : SchFT k} (g : SFT.Cart (Sp.map a) Z X) (h : SFT.Cart (Sp.map r) Z W)
    (comm : g.hom ≫ i = h.hom ≫ j) :
    S.Based (fun a => S.res eq rfl (t a)) := by
  apply S.Based.of_pull sr h.pb rfl
  have e : g.hom.lineMap (i.lineMap L) = h.hom.lineMap (j.lineMap L) := by
    simp only [← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap, comm]
  convert based.pull g.pb e using 1
  funext a
  apply S.ext
  simp only [S.raw_res, ← RingHom.comp_apply, ← Scheme.Hom.comp_rawMap, comm]

variable [IsNoetherianRing R] [IsDomain A] [IsPrincipalIdealRing A]

open Filter in
lemma eventually_based [IsProper Y.π] [IsProper X.π] [Flat X.π]
    [IsClosedImmersion i] (sq : i ≫ Y.π = X.π ≫ Sp.map p) (ha : L.IsAmple) :
    ∀ᶠ n : ℕ in atTop, ∃ (m : ℕ) (t : Fin m → S Y.π (L^n)),
      S.Based (fun a => S.res sq rfl (t a)) := by
  have := X.π.noetherian_dom
  have ac := X.X.𝒪.vbOfRank_self.fp.eventually_acyclic X.π (ha.pull_immersion i)
  filter_upwards [S.eventually_res_surj i sq ha, tendsto_natCast_atTop_atTop.eventually ac]
    with n surj h
  rw [zpow_natCast, ← LineBundle.toMod_one, ← LineBundle.toMod_mul,
    mul_one, ← map_pow] at h
  obtain ⟨m,v,b⟩ := S.exists_based (p := X.π) h
  choose t eq using (fun j => surj _ rfl (v j))
  exact ⟨m,t,(funext eq).symm ▸ b⟩

omit [IsNoetherianRing R] in
private lemma detect_coeff (B : Type) [CommRing B]
    {W : SchFT B} {j : W.X ⟶ Y.X} {u : R →+* B}
    (eq : j ≫ Y.π = W.π ≫ Sp.map u)
    {ι : Type} [Fintype ι] {t : ι → S Y.π L} (c : ι → R)
    (ez : ∑ a, c a • t a = 0)
    (based : S.Based (fun a => S.res eq rfl (t a))) (l : ι) : u (c l) = 0 := by
  obtain ⟨b,eb⟩ := based.2
  apply Fintype.linearIndependent_iff.mp b.linearIndependent (fun a => u (c a)) _ l
  simp_rw [eb, ← map_smulₛₗ, ← map_sum, ez, map_zero]

/-- Detect flatness via joint schematically dense flat families. -/
lemma flat_detect [IsProjective Y.π] [Flat X.π]
    (surj : Function.Surjective p) (jac : RingHom.ker p ≤ Ideal.jacobson ⊥)
    (cart : SFT.Cart (Sp.map p) X Y)
    (sep : ∀ x, p x = 0 →
      (∀ {B k : Type} [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Field k]
        (u : R →+* B)
        {W : SchFT B} [IsProper W.π] [Flat W.π]
        (j : W.X ⟶ Y.X) (_ : j ≫ Y.π = W.π ≫ Sp.map u)
        {Z : SchFT k} {r : B →+* k} {a : A →+* k} (_ : Function.Surjective r)
        (g : SFT.Cart (Sp.map a) Z X) (h : SFT.Cart (Sp.map r) Z W)
        (_ : g.hom ≫ cart.hom = h.hom ≫ j), u x = 0) →
      x = 0) :
    Flat Y.π := by
  have := IsProjective.isProper Y.π
  have := Y.π.noetherian_dom
  have : IsProper X.π :=
    MorphismProperty.of_isPullback (P := @IsProper) cart.pb inferInstance
  have : IsClosedImmersion (Sp.map p) := .spec_of_surjective _ surj
  have : IsClosedImmersion cart.hom :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) cart.pb.flip inferInstance
  obtain ⟨L,ha⟩ := IsProjective.exists_isAmple Y.π
  apply ModSh.flat_of_flat_high _ ha
  filter_upwards [eventually_based cart.over ha, S.eventually_ker surj cart.pb ha]
    with n h ker
  obtain ⟨m,t,based⟩ := h
  have li : LinearIndependent R t := by
    refine Fintype.linearIndependent_iff.mpr fun c ez l =>
      sep _ (detect_coeff _ cart.over c ez based l) ?_
    intro B k _ _ _ _ u W _ _ j eq Z r a sr g h comm
    exact detect_coeff _ eq c ez
      (based_deform cart.over based eq sr g h comm) l
  have := S.finite_sections Y.π (L^n)
  obtain ⟨b,eb⟩ := based.2
  have sp := span_reduction surj jac _ (ker _ rfl) (v := t) (by
    rw [← funext eb]; exact b.span_eq)
  change Module.Flat R (S Y.π (L^n))
  have := Module.Free.of_basis (Module.Basis.mk li sp.ge)
  infer_instance

end OAI.AlgebraicGeometry.FunctionFieldBSD.Lift.HilbertProof
