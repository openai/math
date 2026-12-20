module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.HilbertSchemes.Ideal
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.AffineTensor
public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.SpCut

/-! # High sections reduce modulo a fixed ideal -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function Filter OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.ModSh

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Moduli.S

variable {X Y : Scheme.{0}} {L : X.Line} {A B : Type} [CommRing A] [CommRing B]
  [IsNoetherianRing A] {p : X ⟶ Sp A} [IsProper p] {q : Y ⟶ Sp B}
  {σ : A →+* B} {i : Y ⟶ X}

lemma eventually_ker (surj : Function.Surjective σ)
    (sq : IsPullback i q p (Sp.map σ)) (ha : L.IsAmple) :
    ∀ᶠ n : ℕ in atTop, ∀ (M : Y.Line) (e : i.lineMap (L^n) = M),
      LinearMap.ker (res sq.w e) ≤ RingHom.ker σ • ⊤ := by
  have : IsClosedImmersion (Sp.map σ) := .spec_of_surjective _ surj
  have : IsClosedImmersion i :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) sq.flip inferInstance
  have := p.noetherian_dom
  obtain ⟨G,gen⟩ := isNoetherian_def.mp inferInstance (RingHom.ker σ)
  let O := X.𝒪.self
  let u : (pi (fun _ : G => O)).Hom O :=
    Hom.lsum (fun a => O.smulEnd (p.spSections a))
  have val (x : X) (v : G → X.𝒪 x) :
      u x v = ∑ a : G, p.spStalk x a * v a := by
    unfold u; rw [Hom.lsum_stalk, LinearMap.sum_apply]; rfl
  have range (x : X) : LinearMap.range (u x) = idealModule i x := by
    change Ideal.span (G : Set A) = _ at gen
    rw [idealModule_stalk, OAI.AlgebraicGeometry.FunctionFieldBSD.Lift.stalk_pullback_ker sq, ← gen,
      Ideal.map_span, ← Set.range_domRestrict]
    ext z
    rw [LinearMap.mem_range, Submodule.mem_span_range_iff_exists_fun]
    refine exists_congr fun v => ?_
    rw [val]
    simp only [smul_eq_mul]
    simp_rw [mul_comm (p.spStalk x _)]
    rfl
  let v := u.codRestrict (idealModule i)
    (fun x w => (range x).le ⟨w,rfl⟩)
  have sv (x : X) : Function.Surjective (v x) := by
    intro z
    obtain ⟨w,hw⟩ := (range x).ge z.property
    exact ⟨w,Subtype.ext hw⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (v.eventually_surjective_twist sv (FP.pi fun _ => X.𝒪.vbOfRank_self.fp)
      (idealModule_fp i).qc p ha)] with n hn M e s hs
  rw [zpow_natCast] at hn
  obtain ⟨t,rfl⟩ := (exact_res i sq.w e s).mp hs
  obtain ⟨w,rfl⟩ := hn t
  let z (a : G) : S p (L^n) := (twistSelf _).toHom.sections
    (((proj (fun _ : G => O) a).twist _).sections w)
  have eq : ((idealInclus i (L^n)).sections ((v.twist _).sections w) : S p (L^n)) =
      ∑ a : G, (a : A) • z a := by
    apply ext
    funext x
    rw [map_sum, Finset.sum_apply]
    exact val x (w x ())
  rw [eq]
  exact Submodule.sum_mem _ (fun a _ =>
    Submodule.smul_mem_smul (gen.le (Submodule.subset_span a.property)) trivial)

end OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Moduli.S
