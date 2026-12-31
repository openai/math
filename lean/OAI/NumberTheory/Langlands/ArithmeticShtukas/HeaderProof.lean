module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Header
public import OAI.NumberTheory.Langlands.UCusp.GlobalLoc
import OAI.NumberTheory.Langlands.PlacesRational

/-! Unwrapping solutions -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open SatakeEq _root_.Filter

lemma above {F : Type} [Field F] [NumberField F] {P : FinPlace F → Prop}
    (h : ∀ᶠ v in cofinite, P v) :
    ∀ᶠ p : FinPlace ℚ in cofinite, ∀ v : FinPlace F, v.p = p.p → P v := by
  have hf : {v | ¬ P v}.Finite := h
  show {p : FinPlace ℚ | ¬ ∀ v : FinPlace F, v.p = p.p → P v}.Finite
  apply (hf.image (fun v => FinPlace.ratEquiv.symm v.p)).subset
  rintro p hp
  obtain ⟨v,hv⟩ := not_forall.mp hp
  obtain ⟨hvp,hn⟩ := Classical.not_imp.mp hv
  exact ⟨v,hn, FinPlace.ratEquiv.symm_apply_eq.mpr hvp⟩

variable [_root_.OAI.NumberTheory.Langlands.FundamentalCurve.HaveStabilizers]
  {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)
  {n : ℕ} (π : UCusp F n)

omit [_root_.OAI.NumberTheory.Langlands.FundamentalCurve.HaveStabilizers] [B.Valid] [T.Valid] in
lemma coarser {q r : LieQuotient T.K} (h : q ≤ r) {f g}
    (e : levelMap T.K ι r f = levelMap T.K ι r g) :
    levelMap T.K ι q f = levelMap T.K ι q g := by
  have et := congrArg Prod.fst e
  have es := congrArg Prod.snd e
  refine Prod.ext et ?_
  exact (q.proj_eq _ _).mpr (h ((r.proj_eq _ _).mp es))

variable [HasFlath]

public lemma sufficesForPlacements'
    (good : ∀ q : LieQuotient T.K, ∀ᶠ p in cofinite, goodPrime T.K p q.kernel)
    {works} (h : HasLifts (motionPlacements T.K ι) works) :
    SufficesForPlacements T ι π works := by
  rw [hasLifts_motion] at h
  intro q
  obtain ⟨r,hqr,hr⟩ := ((eventually_ge_atTop q).and h).exists
  filter_upwards [good q, above (π.eventually_spherical.and hr)] with p hp hm
  refine ⟨hp, ?_⟩
  intro v hv
  obtain ⟨hs,hl⟩ := hm v hv
  refine ⟨hs, ?_⟩
  intro ϕ hϕ
  obtain ⟨f,hrf,hf⟩ := hl ϕ hϕ
  exact ⟨f,coarser T ι hqr hrf,hf⟩

public lemma solutionExists'
    (good : ∀ q : LieQuotient T.K, ∀ᶠ p in cofinite, goodPrime T.K p q.kernel)
    (h : HasSolutions T.K) [NeZero n]
    (s : ℂ) : SolutionExists T ι π s := by
  obtain ⟨m,h1,hc,hl⟩ := h.general ι π s
  refine ⟨m,hc,h1,sufficesForPlacements' T ι π good ?_⟩
  filter_upwards [hl] with q hq
  filter_upwards [hq] with v hv ϕ hϕ
  obtain ⟨f,hf,hm⟩ := hv ϕ hϕ
  exact ⟨f,hf,fun a => hm a (Set.mem_univ _)⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas
