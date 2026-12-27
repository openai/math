module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.QuadVp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.Change.Change
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CubicShort

/-!
# Quadratic twisting by admissible changes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open WeierstrassCurve _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic CategoryTheory

set_option backward.isDefEq.respectTransparency false
local notation "Ω" => AlgebraicClosure ℚ

variable {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
variable {d : ℕ} [NeZero d] (χ : DirichletCharacter ℤ d)

private abbrev emb := algebraMap ℚ Ω

lemma char_sign (g : GalAbs ℚ) : χ.geo g = 1 ∨ χ.geo g = -1 :=
  Int.isUnit_iff.mp ((Group.isUnit g).map _)

-- On a short (in y) equation.
private lemma negative {x y x' y' : Ω}
    (h : (V.map emb).toAffine.Equation x y) (h' : (V.map emb).toAffine.Equation x' y')
    (h1 : V.a₁ = 0) (h3 : V.a₃ = 0) (hx : x = x') (hy : y = -y') :
    aff V emb x y h = -aff V emb x' y' h' := by
  classical
  rw [← ofPt_mk _ _ h', ← map_neg]
  change _ = aff _ _ _ _ ((Affine.equation_neg _ _).mpr h')
  simpa [Affine.negY,toAffine,h1,h3] using And.intro hx hy

private lemma g_aff (g : GalAbs ℚ) {x y : Ω}
    (h : (V.map emb).toAffine.Equation x y) :
    g • (show (grp V).pts Ω from aff V emb x y h) =
      aff V emb (g x) (g y) (by
        have e := Cubic.map_triangle V (show g.toRingHom.comp emb = emb from Subsingleton.elim _ _)
        rw [← e]
        exact h.map g.toRingHom) :=
  map_aff V g.toRingHom (Subsingleton.elim _ _) x y h

/-- Twisting criterion for an admissible change into an equation short in y. -/
theorem pointTwist_of_change
    (c : VariableChange Ω)
    (h : c • V.map (algebraMap ℚ Ω) = W.map (algebraMap ℚ Ω))
    (h1 : V.a₁ = 0) (h3 : V.a₃ = 0)
    (hr : c.r = 0) (hs : c.s = 0)
    (hu : ∀ g : GalAbs ℚ, g c.u = χ.geo g * (c.u : Ω))
    (ht : ∀ g : GalAbs ℚ, g c.t = χ.geo g * c.t) :
    (ec W).GeometricTwist (ec V) χ := by
  let e : (grp W).pts Ω ≃+ (grp V).pts Ω := GS.isoPt (Change.iso c h) (.id Ω)
  have apply_aff {x y : Ω} (p : (W.map emb).toAffine.Equation x y) :
      e (aff W emb x y p) = aff V emb _ _ (Change.affine c h p) :=
    Change.act_affine c h p
  refine ⟨Change.iso c h,fun g P => ?_⟩
  change g • e P = χ.geo g • e (g • P)
  rcases aff_or_zero W emb P with ⟨x,y,p,rfl⟩|rfl
  · rw [apply_aff,g_aff,g_aff,apply_aff]
    rcases char_sign χ g with s|s
    · simp [s,Change.xNew,Change.yNew,hr,hs,hu,ht]
    rw [s,neg_smul,one_smul]
    apply negative _ _ h1 h3 <;> simp [Change.xNew,Change.yNew,hu,ht,s,hs,hr]
    ring
  · simp

lemma exists_scale : ∃ u : Ωˣ, ∀ g : GalAbs ℚ, g u = χ.geo g * (u : Ω) := by
  by_cases h : ∀ g, χ.geo g = 1
  · exact ⟨1,fun g => by simp [h]⟩
  push Not at h
  obtain ⟨s,hs⟩ := h
  let H : ClosedSubgroup (GalAbs ℚ) :=
    ⟨χ.geo.ker,Subgroup.isClosed_of_isOpen _ χ.geo_open_ker⟩
  have hn : s ∉ (IntermediateField.fixedField (H : Subgroup _)).fixingSubgroup := by
    rw [InfiniteGalois.fixingSubgroup_fixedField]
    exact hs
  rw [IntermediateField.mem_fixingSubgroup_iff] at hn
  push Not at hn
  obtain ⟨x,hx,e⟩ := hn
  refine ⟨Units.mk0 _ (sub_ne_zero.mpr e),fun g => ?_⟩
  have sm := (char_sign χ s).resolve_left hs
  have plus (f) (p : χ.geo f = 1) : f x = x := hx ⟨f,p⟩
  have minus (f) (p : χ.geo f = -1) : f x = s x := by
    have hsinv : χ.geo s⁻¹ = -1 := by
      have e' : χ.geo s * χ.geo s⁻¹ = 1 := by rw [← map_mul];simp
      rw [sm] at e';linarith
    simpa using congrArg s (plus (s⁻¹*f) (by rw [map_mul,hsinv,p]; norm_num))
  change g (s x - x) = _ * (s x - x)
  rw [map_sub,show g (s x) = (g*s) x from rfl]
  rcases char_sign χ g with h|h
  · rw [h,plus _ h,minus _ (by rw [map_mul,h,sm];norm_num)]
    simp
  · rw [h,minus _ h,plus _ (by rw [map_mul,h,sm];norm_num)]
    simp

theorem exists_twist_of_short (E : EC ℚ) (i : E.toGS ≅ grp W)
    (h1 : W.a₁ = 0) (h3 : W.a₃ = 0) :
    ∃ T, E.GeometricTwist T χ := by
  obtain ⟨u,hu⟩ := exists_scale χ
  obtain ⟨a,ha⟩ : ∃ a, emb a = (u:Ω)^2 := by
    apply IntermediateField.mem_bot.mp
    refine (InfiniteGalois.mem_bot_iff_fixed _).mpr fun g => ?_
    rw [map_pow,hu]
    rcases char_sign χ g with h|h <;> simp [h]
  let T : WeierstrassCurve ℚ :=
    ⟨0, a * W.a₂, 0, a^2 * W.a₄, a^3 * W.a₆⟩
  let c : VariableChange Ω := ⟨u,0,0,0⟩
  have eq : c • T.map emb = W.map emb := by
    have un := u.ne_zero
    have ha' : (a:Ω) = _ := ha
    ext <;> simp [variableChange_def,c,T,h1,h3,ha'] <;> field_simp
  have : T.IsElliptic := by
    constructor
    rw [isUnit_iff_ne_zero]
    intro hh
    have ne := (W.map emb).isUnit_Δ.ne_zero
    apply ne
    rw [← eq, variableChange_Δ,map_Δ,hh,map_zero,mul_zero]
  have p := pointTwist_of_change χ c eq rfl rfl rfl rfl hu (by simp [c])
  exact ⟨_,p.pre_iso i⟩

theorem exists_twist_impl (E : EC ℚ) :
    ∃ T, E.GeometricTwist T χ := by
  obtain ⟨W,_,_,⟨i⟩⟩ := E.exists_short
  exact exists_twist_of_short χ E i (by simp) (by simp)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
