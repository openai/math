module

import OAI.NumberTheory.Transcendence.Geo.Proj.TwistQC
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBasic
import Mathlib.AlgebraicGeometry.Artinian
import OAI.NumberTheory.Transcendence.Geo.Smooth.Dimension
import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.High
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.FitEuler

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD



namespace Panel

open BFlag Module

variable {k : Type} [Field k] {d : ℕ} (P : Panel k d)

/-- Interpolation loss bound from the Euler characteristic of the curve. -/
def margin : ℕ := ((1 : (P.D 1).Line).toMod.euler (P.πD 1)).natAbs + 1

private lemma exists_eval (L : (P.D 1).Line) (b : Mark d) (n : ℕ) :
    letI := L.toMod.sectionScalar (P.πD 1)
    ∃ f : L.toMod.Sections →ₗ[k] Fin n → k,
      ∀ s, f s = 0 → P.F.axisD b.1 1 (P.pointD zero_lt_one b) ^ n ∣
        (s (P.pointD zero_lt_one b) () : (P.D 1).Os _) := by
  let := L.toMod.sectionScalar (P.πD 1)
  rcases n.eq_zero_or_pos with rfl|hn
  · exact ⟨0, by simp⟩
  let p := P.pointK zero_lt_one hn b
  let i := P.κι b.1 1 n
  let := P.algebraK p
  let g : L.toMod.Sections →ₗ[k] (P.K b.1 1 n).Os p :=
    { toFun := fun s => i.mapOs p (s (i p) ())
      map_add' := fun s t => map_add _ (s (i p) ()) (t (i p) ())

      map_smul' := by
        intro a s
        let c : (P.D 1).Os (i p) := (P.πD 1).spStalk (i p) a
        let t : (P.D 1).Os (i p) := s (i p) ()
        let d : (P.K b.1 1 n).Os p := (i ≫ P.πD 1).spStalk p a
        have hd : i.mapOs p c = d := by
          dsimp only [d, c]
          rw [Scheme.Hom.comp_spStalk i]
          rfl
        change i.mapOs p (c * t) = d * i.mapOs p t
        rw [map_mul, hd] }
  let e : Fin 1 × Fin n ≃ Fin n := ⟨Prod.snd, fun x => (0,x),
    fun _ => Prod.ext (Subsingleton.elim ..) rfl, fun _ => rfl⟩
  let E := ((P.monomialBasis p).reindex e).equivFun
  refine ⟨E.toLinearMap.comp g, fun s h => ?_⟩
  rw [← P.κι_pointK zero_lt_one hn b]
  exact ((P.F.hypK b.1 1 n).mapOs_zero_iff ..).mp (show g s = 0 from E.injective
    ((show E (g s) = 0 from h).trans (map_zero E).symm))

theorem euler_HD (n : ℤ) :
    (P.HD 1 ^ n).toMod.euler (P.πD 1) =
      (1 : (P.D 1).Line).toMod.euler (P.πD 1) + n * d := by
  have h := P.euler_twist zero_lt_one (M := (1 : (P.D 1).Line).toMod)
    (LineBundle.fp _) (r := 1)
    (fun b => ⟨Basis.singleton (Fin 1) ((P.D 1).Os (P.pointD zero_lt_one b))⟩) n
  rwa [← LineBundle.toMod_mul, mul_one, Nat.cast_one, mul_one, mul_one] at h

theorem section_with_jets (n : ℤ) (u : Mark d → ℕ)
    (h : ((∑ i, u i : ℕ) : ℤ) ≤ n * d - P.margin) :
    ∃ s, (P.HD 1 ^ n).Reg s ∧ s ≠ 0 ∧ ∀ b,
      P.F.axisD b.1 1 (P.pointD zero_lt_one b) ^ u b ∣ s (P.pointD zero_lt_one b) := by
  have := (P.πD 1).noetherian_dom
  let L := P.HD 1 ^ n
  let := L.toMod.sectionScalar (P.πD 1)
  choose f hf using fun b => P.exists_eval L b (u b)
  have hker : ¬ Function.Injective (LinearMap.pi f) := by
    intro e
    have h₁ := LinearMap.finrank_le_finrank_of_injective e
    have he : finrank k L.toMod.Sections = L.toMod.h (P.πD 1) 0 :=
      ModSh.finrank_sections ..

    rw [he, finrank_pi_fintype] at h₁
    simp only [finrank_fintype_fun_eq_card, Fintype.card_fin] at h₁
    have h₂ := P.euler_HD n
    rw [ModSh.euler_dim_one _ _ P.surface.dim_D.le] at h₂
    unfold margin at h
    unfold L at h₁
    omega
  rw [injective_iff_map_eq_zero] at hker
  push Not at hker
  obtain ⟨s, hs, hne⟩ := hker
  refine ⟨fun p => s p (), LineBundle.toMod_global.mp s.isGlobal,
    fun h => hne (Sheets.Hom.ext (funext fun p => funext fun _ => congrFun h p)),
    fun b => hf b s (congrFun hs b)⟩

/-- Interpolate arbitrary stalk values modulo a nonzero Cartier section. -/
theorem _root_.OAI.NumberTheory.Transcendence.ModSh.interpolate_cut {X : Scheme.{0}} [IsNoetherian X]
    (hd : Order.krullDim X ≤ 1) {M : X.Mod} {L : X.Line} {s : X.Raw}
    (hs : L.Reg s) (hr : ∀ p, IsRegular (s p)) (ha : (M.twist L⁻¹).Acyclic)
    (v : ∀ p, M p) :
    ∃ σ : M.Sections, ∀ p, ∃ a, σ p () - v p = s p • a := by
  let i := X.cutι s
  have := i.noetherian_dom
  have : IsLocallyArtinian (X.cut s) := by
    apply IsLocallyArtinian.of_topologicalKrullDim_le_zero
    rw [Scheme.topologicalKrullDim_eq]
    simpa using hs.cut.krullDim_le (n := 0) hr (by simpa)
  let u := M.unit i
  obtain ⟨t,ht⟩ := (M.pb i).sections_discrete.surjective (fun q => u q (v (i q)))
  obtain ⟨σ,rfl⟩ := ModSh.surjective_sections_cut hd hs.cut hs ha (M.isBC_unit i) t
  refine ⟨σ, fun p => ?_⟩
  by_cases hp : IsUnit (s p)
  · exact ⟨(Ring.inverse (s p)) • (σ p () - v p), by
      rw [smul_smul, Ring.mul_inverse_cancel _ hp, one_smul]⟩
  obtain ⟨q,rfl⟩ := (hs.cut.mem_range_iff p).mpr hp
  obtain ⟨a,e⟩ := (hs.cut.exact_stalk (M.isBC_unit i) q (σ (i q) () - v (i q))).mp
    ((map_sub ..).trans (sub_eq_zero.mpr (congrFun ht q)))
  exact ⟨a,e.symm⟩

theorem Fit.interpolate {P : Panel k d} {c : ℤ} {r : ℕ} {M : (P.D 1).Mod}
    (h : P.Fit c r M) (n : ℤ) (u : Mark d → ℕ)
    (hu : ((∑ i, u i : ℕ) : ℤ) ≤ (n - c) * d - P.margin)
    (v : ∀ b, M (P.pointD zero_lt_one b)) :
    ∃ σ : (M.twist (P.HD 1 ^ n)).Sections, ∀ b, ∃ a,
      σ (P.pointD zero_lt_one b) () - v b =
        P.F.axisD b.1 1 (P.pointD zero_lt_one b) ^ u b • a := by
  classical
  let f := P.pointD zero_lt_one
  have hw (p) : ∃ w : M p, ∀ b (e : f b = p), w = (e ▸ v b : M p) := by
    by_cases hp : p ∈ Set.range f
    · obtain ⟨b,rfl⟩ := hp
      exact ⟨v b, fun b' e => by obtain rfl := P.pointD_injective _ e; rfl⟩
    exact ⟨0, fun b e => (hp ⟨b,e⟩).elim⟩
  choose w hw using hw
  have := (P.πD 1).noetherian_dom
  have := P.integral_D
  obtain ⟨s,hs,hs',hv⟩ := P.section_with_jets (n-c) u hu
  have ha : ((M.twist (P.HD 1 ^ n)).twist (P.HD 1 ^ (n-c))⁻¹).Acyclic := by
    rw [ModSh.twist_twist, ← zpow_neg, ← zpow_add, show -(n-c)+n = c by omega]
    exact h.regular c le_rfl

  obtain ⟨σ,hσ⟩ := ModSh.interpolate_cut P.surface.dim_D.le hs (hs.isRegular hs') ha w
  refine ⟨σ, fun b => ?_⟩
  obtain ⟨a,ha⟩ := hσ (f b)
  obtain ⟨t,ht⟩ := hv b
  refine ⟨t • a, ?_⟩
  rw [← show w _ = v b from hw _ b rfl, ha, ht, mul_smul]

end Panel
end OAI.AlgebraicGeometry.FunctionFieldBSD
