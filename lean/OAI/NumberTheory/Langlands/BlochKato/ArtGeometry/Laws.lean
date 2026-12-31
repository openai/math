module

public import OAI.NumberTheory.Langlands.BlochKato.ArtGeometry.Setting
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Rescale
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.GlobalFacts
import OAI.NumberTheory.Langlands.BlochKato.ArtGeometry.Healthy
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Polar
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.TraceSeparation

/-!
# From geometric setting facts to single-term laws
-/

noncomputable section

open OAI.ArithmeticGeometry.Langlands

/-!
## Polarized and equivariant actions in a setting
-/

namespace OAI.NumberTheory.Langlands.BlochKato.ArtGeometry

open _root_.CategoryTheory AG Space AlgebraicGeometry.Langlands.EtaleTheory HTheory

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F]
variable [Cohomology] [FiniteDimensionality]
variable {S : Setup F}

public lemma Setup.Facts.commutes (h : S.Facts) : S.rule.Commutes := by
  intro p _ x y w g z
  change (S p).act w _ = (y.rep p).ρ g ((S p).act w _)
  apply ((S p).here y).injective
  rw [Setting.here_act,Setting.here_rho,Setting.here_rho,Setting.here_act]
  obtain ⟨_,t,tk⟩ := (h.action p).box w g
  have hn : cycloQ F p g ≠ 0 := (Group.isUnit g |>.map (cycloQ F p)).ne_zero
  have eq := t.twisted (inv_ne_zero hn) ((h.action p).integral x g)
    tk w.degree (j := y.i) ((S p).here x z)
  rw [inv_inv] at eq
  exact eq

variable {x y : Piece F}
variable [ProjectiveFacts F] [ProjectiveFacts (AlgClosure F)]
variable (front : HasFronts (AlgClosure F))

include front in
omit [NumberField F] [Cohomology] [FiniteDimensionality] in
public lemma Wire.rescale
    {R R' : Type} [Field R] [Field R'] {σ : R →+* R'}
    {T : HTheory (AlgClosure F) R} {U : HTheory (AlgClosure F) R'}
    (w : Wire x y) (ht : T.Numerical) (hu : U.Numerical) (a : Rescale σ T U) (z) :
    w.apply U (a.c⁻¹^x.j • a.f x.geo_spd.toSP _ z) =
      a.c⁻¹^y.j • a.f y.geo_spd.toSP _ (w.apply T z) :=
  (a.tensor ht hu x.geo_spd y.geo_spd).twisted a.ne (a.scale ht hu front x.geo_spd)
    (a.ch ht hu _ w.batch_rank _) w.degree z

namespace Setting

variable {p : ℕ} [Fact p.Prime] [Algebra ℚ_[p] ℂ] (s : Setting F p)

public abbrev U := s.T.baseChange ℂ

public def across (x : Piece F) :
    ((x.rep p).baseChange ℂ) ≃ₗ[ℂ] s.U.H x.geo x.i :=
  (s.here x).baseChange ..

open scoped TensorProduct

omit [ProjectiveFacts F] [ProjectiveFacts (AlgClosure F)] in
private lemma across_inc (z : x.rep p) :
    s.across x (1 ⊗ₜ[ℚ_[p]] z) = (s.T.H _).inc ℂ (s.here x z) := by
  unfold across
  erw [LinearEquiv.baseChange_tmul]

variable (hn : s.T.Numerical)

include front hn in
public lemma across_act (w : Wire x y) (z : (x.rep p).baseChange ℂ) :
    s.across y ((s.act w).baseChange ℂ z) = w.apply s.U (s.across x z) := by
  change ℂ ⊗[ℚ_[p]] (x.rep p) at z
  induction z with
  | add _ _ hz hz' => simp [hz,hz']
  | tmul t z =>
    rw [show t ⊗ₜ[ℚ_[p]] z = t • (1 ⊗ₜ z) by simp [TensorProduct.smul_tmul'], map_smul]
    erw [map_smul,map_smul,map_smul,LinearMap.baseChange_tmul,across_inc,across_inc,here_act]
    have eq := w.rescale front hn (hn.baseChange ℂ front) (includeCoeff ℂ s.T) (s.here x z)
    rw [show (includeCoeff ℂ s.T).c = 1 from rfl, inv_one,one_pow,one_pow,one_smul,one_smul] at eq
    exact congrArg (t • ·) eq.symm

variable (p) in
private abbrev scale (g : AbsGal F) := algebraMap ℚ_[p] ℂ ((cycloQ F p g)⁻¹)

private abbrev gAct (x : Piece F) (g : AbsGal F) :
    GAlg.Semi (RingHom.id ℂ) (s.U.H x.geo) (s.U.H x.geo) :=
  .of ((s.gal x g).baseChange ℂ)

omit [ProjectiveFacts F] [ProjectiveFacts (AlgClosure F)] in
private lemma across_gal (g : AbsGal F) (z : (x.rep p).baseChange ℂ) :
    s.across x (((x.rep p).baseChange ℂ).ρ g z) =
      (scale p g)⁻¹^x.j • s.gAct x g x.i (s.across x z) := by
  change s.across x (((x.rep p).ρ g).baseChange ℂ z) = _
  change ℂ ⊗[ℚ_[p]] (x.rep p) at z
  induction z with
  | add _ _ hz hz' => simp [hz,hz']
  | tmul t z =>
    rw [show t ⊗ₜ[ℚ_[p]] z = t • (1 ⊗ₜ z) by simp [TensorProduct.smul_tmul'], map_smul]
    erw [map_smul,map_smul,map_smul]
    rw [LinearMap.baseChange_tmul,across_inc,across_inc,here_rho]
    unfold gAct scale
    rw [GAlg.inc_smul,map_pow,map_inv₀,inv_inv,
      GAlg.Semi.of_f,GAlg.Hom.baseChange_inc]
    exact smul_comm ..

variable (hg : s.GalLaws)
include hn hg front

private lemma integral_gAct (x : Piece F) (g : AbsGal F) :
    ScaleIntegral s.U s.U (s.gAct x g) x.d ((scale p g)^x.d) := by
  intro z
  rw [RingHom.id_apply]
  induction z using GAlg.baseChange_induction with
  | add _ _ hz hz' => simp only [map_add,hz,hz',mul_add]
  | smul _ _ hz => rw [map_smul,map_smul,hz,map_smul,smul_eq_mul,smul_eq_mul,mul_left_comm]
  | inc z =>
    have e := hg.integral x g z
    rw [GAlg.Semi.of_f,RingHom.id_apply] at e
    rw [gAct,GAlg.Semi.of_f,GAlg.Hom.baseChange_inc,
      hn.integral_inc ℂ front x.geo_spd,hn.integral_inc ℂ front x.geo_spd,e,map_mul,map_pow]

private lemma polar (J : s.U.HROperator) (x : Piece F) :
    ∃ b : Polar ((x.rep p).baseChange ℂ) (cycloPowOver F p ℂ 1),
      ∀ z, s.across x (b.J z) = J.op x.geo_spd.toSP _ (s.across x z) := by
  obtain ⟨l,hl,e⟩ := hg.line x
  obtain ⟨Q,ha,hp,he⟩ := J.polarization (hn.baseChange ℂ front) x.geo_spd hl x.i x.j x.eq
  let d := s.across x
  let j := d.symm.toLinearMap.comp ((J.op x.geo_spd.toSP x.i).comp d.toLinearMap)
  have dj z : d (j z) = J.op x.geo_spd.toSP _ (d z) := d.apply_symm_apply _
  refine ⟨⟨j,Q.compl₁₂ d.toLinearMap d.toLinearMap,fun _ => ha _,?_,?_⟩,dj⟩
  · intro g a a'
    have nz : scale p g ≠ 0 :=
      (map_ne_zero (algebraMap _ _)).mpr (inv_ne_zero ((Group.isUnit g).map (cycloQ F p)).ne_zero)
    have u : cycloPowOver F p ℂ 1 g = (scale p g)⁻¹ := by
      simp [cycloPowOver_apply',scale]
    have v : s.gAct x g _ (s.U.c _ l) = scale p g • s.U.c _ l := by
      rw [baseChange_c,gAct,GAlg.Semi.of_f,GAlg.Hom.baseChange_inc,e,GAlg.inc_smul]
    change Q (s.across x _) (s.across x _) = _
    rw [u,across_gal,across_gal]
    exact he _ nz (s.gAct x g) v (integral_gAct front s hn hg x g) _ _
  · intro a n
    change 0 < (Q (d a) (d (j a))).re
    rw [dj]
    exact hp _ ((map_ne_zero_iff d d.injective).mpr n)

end Setting

include front in
public theorem Setup.Facts.polarized (h : S.Facts) : S.rule.Polarized := by
  intro p _ _
  obtain ⟨J⟩ := h.hr p
  choose b eq using Setting.polar front (S p) (h.numerical p) (h.action p) J
  refine ⟨b,?_⟩
  intro x y w z
  change (b y).J (((S p).act w).baseChange ℂ z) =
    ((S p).act w).baseChange ℂ ((b x).J z)
  apply ((S p).across y).injective
  rw [eq,Setting.across_act front _ (h.numerical p),
    Setting.across_act front _ (h.numerical p),eq]
  have hn := (h.numerical p).baseChange ℂ front
  have e := w.rescale front hn hn J.rescale ((S p).across x z)
  rw [show J.rescale.c = 1 from rfl,inv_one,one_pow,one_pow,one_smul,one_smul] at e
  exact e.symm

end OAI.NumberTheory.Langlands.BlochKato.ArtGeometry

/-!
## Laws in a geometric setting: from alternating to individual traces
-/

namespace OAI.NumberTheory.Langlands.BlochKato.ArtGeometry

open _root_.CategoryTheory AG Space AlgebraicGeometry.Langlands.EtaleTheory HTheory

set_option autoImplicit false

open Filter

variable {F : Type} [Field F] [NumberField F]
variable [Cohomology] [FiniteDimensionality]

namespace Setting

variable {p : ℕ} [Fact p.Prime] (s : Setting F p)
variable {x y : Piece F} (w : Wire x y) (u : Wire y x)

def loopAux (i j : ℕ) : Module.End ℚ_[p] (x.untwisted p i) :=
  (s.iso x i).symm.toLinearMap ∘ₗ
    s.T.opr _ _ y.d _ j i (u.kernel s.T) ∘ₗ
    s.T.opr _ _ x.d _ i j (w.kernel s.T) ∘ₗ
    (s.iso x i).toLinearMap

def loop (i : ℕ) := s.loopAux w u i (i+2*w.a-2*x.d)

def tr (g : AbsGal F) (i : ℕ) : ℚ_[p] :=
  LinearMap.trace _ _ (s.loop w u i * (x.untwisted p i).ρ g)

lemma alt_eq (g : AbsGal F) :
    s.alt w u g = ∑ i ∈ Finset.range (2*x.d+1), (-1)^i * s.tr w u g i := by
  rw [alt,alternating]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tr,moment]
  congr 1
  let j := i + 2*w.a - 2*x.d
  let a := s.T.opr _ _ x.d _ i j (w.kernel s.T)
  let b := s.T.opr _ _ y.d _ j i (u.kernel s.T)
  let e := s.iso x i
  let f := (x.untwisted p i).ρ g
  have : Module.Finite ℚ_[p] (s.T.H x.geo i) := Module.Finite.equiv e
  symm
  change LinearMap.trace _ _ ((e.symm.toLinearMap ∘ₗ b ∘ₗ a) ∘ₗ (e.toLinearMap ∘ₗ f)) =
    LinearMap.trace _ _ ((s.gal x g i ∘ₗ b) ∘ₗ a)
  rw [LinearMap.trace_comp_comm']
  refine congrArg _ (LinearMap.ext fun z => ?_)
  change e ((x.untwisted p i).ρ g (e.symm (b (a z)))) = s.gal x g i (b (a z))
  rw [s.intertwine,e.apply_symm_apply]

lemma loop_act (z) : s.loop w u x.i z = s.act u (s.act w z) := by
  have eq : x.i + 2*w.a - 2*x.d = y.i := by
    have := x.eq; have := y.eq; have := w.degree
    omega
  unfold loop
  rw [eq]
  change (s.here x).symm (u.apply _ (w.apply _ (s.here x z))) = _
  rw [← here_act, ← here_act]
  exact (s.here x).symm_apply_apply _

def loopBar (i : ℕ) : Module.End (QpBar p) (x.var.rep p i) :=
  (s.loop w u i).baseChange (QpBar p)

lemma twisted (v : FinPlace F) (n i : ℕ) :
    x.var.twistedTrace p (s.loopBar w u) i v n =
      algebraMap ℚ_[p] (QpBar p) (s.tr w u (v.gFrob ^ n) i) := by
  rw [tr,← LinearMap.trace_baseChange, Module.End.mul_eq_comp, LinearMap.baseChange_comp]
  rfl

end Setting

namespace Setup

variable (S : Setup F) (p p' : ℕ) [Fact p.Prime] [Fact p'.Prime]
variable {x y : Piece F} (w : Wire x y) (u : Wire y x)

lemma trace_eq (g : AbsGal F) :
    S.rule.trace p w u g = cycloQ F p g ^ x.j * (S p).tr w u g x.i := by
  rw [Setting.tr,← smul_eq_mul, ← map_smul]
  unfold Rule.trace
  have eq : ((S p).act u).comp ((S p).act w) = (S p).loop w u x.i :=
    LinearMap.ext fun z => ((S p).loop_act _ _ _).symm
  rw [← LinearMap.comp_assoc]
  change LinearMap.trace _ _ (((S p).act u ∘ₗ (S p).act w) ∘ₗ (x.rep p).ρ g) = _
  rw [eq]
  have gal : (x.rep p).ρ g = cycloQ F p g ^ x.j • (x.untwisted p x.i).ρ g := by
    change cycloPowOver F p ℚ_[p] x.j g • (x.untwisted p x.i).ρ g = _
    simp [cycloPowOver_apply']
  rw [gal,LinearMap.comp_smul]
  rfl

variable {S} [ProjectiveFacts F]

lemma Facts.large (h : S.Facts) (hi : 2*x.d < x.i) (g : AbsGal F) :
    (S p).tr w u g x.i = 0 := by
  have := (h.numerical p).zero x.geo_spd _ hi
  have : Subsingleton (x.untwisted p x.i) := ((S p).iso x x.i).injective.subsingleton
  rw [Setting.tr,show (S p).loop w u x.i = 0 from LinearMap.ext fun _ => Subsingleton.elim _ _,
    zero_mul,map_zero]

variable [GlobalPure]

lemma Facts.tr_compatible (h : S.Facts) :
    ∀ᶠ v : FinPlace F in cofinite, ∀ n : ℕ, 0 < n → ∃ r : ℚ,
      (S p).tr w u (v.gFrob ^ n) x.i = r ∧ (S p').tr w u (v.gFrob ^ n) x.i = r := by
  by_cases hi : 2*x.d < x.i
  · exact Eventually.of_forall fun _ _ _ => ⟨0,by simp [h.large _ w u hi]⟩
  have e := x.var.compatible_of_alternating p p' ((S p).loopBar w u) ((S p').loopBar w u)
    (Finset.range (2*x.d+1)) ?_ x.i (Finset.mem_range.mpr (by omega))
  · filter_upwards [e] with v hv
    intro n hn
    obtain ⟨r,h₁,h₂⟩ := hv n hn
    rw [Setting.twisted] at h₁ h₂
    refine ⟨r,(algebraMap _ (QpBar p)).injective ?_,(algebraMap _ (QpBar p')).injective ?_⟩
    · rwa [map_ratCast]
    · rwa [map_ratCast]
  · filter_upwards [h.alt p p' w u] with v hv
    intro n hn
    obtain ⟨r,h₁,h₂⟩ := hv n hn
    rw [Setting.alt_eq] at h₁ h₂
    refine ⟨r,?_,?_⟩
    · simpa [Setting.twisted] using congrArg (algebraMap _ (QpBar p)) h₁
    · simpa [Setting.twisted] using congrArg (algebraMap _ (QpBar p')) h₂

public theorem Facts.compatible (h : S.Facts) : S.rule.Compatible := by
  intro p p' _ _ x y w u
  filter_upwards [h.tr_compatible p p' w u, eventually_away p, eventually_away p'] with v hv h₁ h₂
  intro n hn
  obtain ⟨r,a,b⟩ := hv n hn
  rw [trace_eq,trace_eq,map_pow,map_pow,cyclo_frob p h₁,cyclo_frob p' h₂,a,b]
  exact ⟨(((v.q : ℚ)⁻¹)^n)^x.j * r,by simp⟩

public theorem Facts.laws [ProjectiveFacts (AlgClosure F)]
    (front : HasFronts (AlgClosure F)) (h : S.Facts) : S.rule.Laws :=
  ⟨h.commutes,h.compatible,h.polarized front⟩

end Setup

end OAI.NumberTheory.Langlands.BlochKato.ArtGeometry
