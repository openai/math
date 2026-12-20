module

public import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Spread
public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Ranks
public import OAI.NumberTheory.BSD.RADCOM.C10.Geo.Basic
import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Lift
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Product
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Legal
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic

/-!
# Stage rank calculus

`Stage.family` averages ranks at a general covariance + noise.
`Stage.ρ` is the specialization along probe variation.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open MeasureTheory Filter Topology Sheet OAI.NumberTheory.HeckeWeil.AR
open scoped NNReal

variable {Ω : Samples}

namespace Samples

/-- A continuous function on samples is integrable. -/
theorem integrable {f : Ω → ℝ} (hf : Continuous f) : Integrable f Ω.μ := by
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

variable {E : Type*} [NormedAddCommGroup E] {s : Set E} {f : E → ℝ} {n : Ω → E}

/-- Lipschitz after continuous sample noise perturbation, uniformly. -/
theorem uniform_noise {t : Set E} (ht : IsCompact t)
    (hf : LocallyLipschitzOn s f) (hn : Continuous n)
    (h : ∀ x ∈ t, ∀ ω, x + n ω ∈ s) :
    ∃ K, ∀ ω : Ω, LipschitzOnWith K (fun x => f (x + n ω)) t := by
  let u := (fun p : E × Ω => p.1 + n p.2) '' (t ×ˢ Set.univ)
  have uc : IsCompact u :=
    (ht.prod isCompact_univ).image (continuous_fst.add (hn.comp continuous_snd))
  have us : u ⊆ s := by
    rintro _ ⟨⟨x, ω⟩, ⟨hx, -⟩, rfl⟩
    exact h x hx ω
  obtain ⟨K, hK⟩ := (hf.mono us).exists_lipschitzOnWith_of_compact uc
  refine ⟨K, fun ω x hx y hy => ?_⟩
  simpa only [edist_add_right] using
    hK (show x + n ω ∈ u from ⟨(x, ω), ⟨hx,trivial⟩, rfl⟩)
       (show y + n ω ∈ u from ⟨(y, ω), ⟨hy,trivial⟩, rfl⟩)

/-- Averaging with continuous sample noise. -/
theorem ll_integral_noise [LocallyCompactSpace E]
    (hf : LocallyLipschitzOn s f) (hn : Continuous n)
    {u : Set E} (hu : IsOpen u)
    (h : ∀ x ∈ u, ∀ ω, x + n ω ∈ s) :
    LocallyLipschitzOn u (fun x => ∫ ω, f (x + n ω) ∂Ω.μ) := by
  intro z hz
  obtain ⟨t, ht, htz, htu⟩ := exists_compact_subset hu hz
  obtain ⟨K, hK⟩ := uniform_noise ht hf hn (fun x hx => h x (htu hx))
  refine ⟨K, t, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp htz), ?_⟩
  have hi (x) (hx : x ∈ t) : Integrable (fun ω => f (x + n ω)) Ω.μ :=
    integrable (hf.continuousOn.comp_continuous (continuous_const.add hn) (h x (htu hx)))
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [dist_eq_norm, ← integral_sub (hi x hx) (hi y hy)]
  have hxy (ω) : ‖f (x + n ω) - f (y + n ω)‖ ≤ K * dist x y := by
    rw [← dist_eq_norm]
    exact (hK ω).dist_le_mul x hx y hy
  simpa using norm_integral_le_of_norm_le_const (μ := Ω.μ) (Eventually.of_forall hxy)

end Samples

/-- Composition for locally Lipschitz maps. -/
theorem ll_comp {E F G : Type*} [PseudoEMetricSpace E] [PseudoEMetricSpace F]
    [PseudoEMetricSpace G] {f : E → F} {g : F → G} {s : Set E} {t : Set F}
    (hg : LocallyLipschitzOn t g) (hf : LocallyLipschitzOn s f) (h : Set.MapsTo f s t) :
    LocallyLipschitzOn s (g ∘ f) := by
  intro x hx
  obtain ⟨K, u, hu, hK⟩ := hf hx
  obtain ⟨L, v, hv, hL⟩ := hg (h hx)
  refine ⟨L*K, u ∩ f ⁻¹' v, inter_mem hu ?_, hL.comp (hK.mono Set.inter_subset_left)
    (fun _ hx => hx.2)⟩
  exact (hf.continuousOn x hx).tendsto_nhdsWithin h hv

variable {s : Kit} {D C : Type} {a : D → C}

namespace Stage

variable (S : Stage s Ω a) {Z : HMat D}

theorem ll_avg_noise {E : Type*} [NormedAddCommGroup E] [LocallyCompactSpace E]
    {s : Set E} {f : E → ℝ} {n : Ω → E}
    (hf : LocallyLipschitzOn s f) (hn : Continuous n)
    {u : Set E} (hu : IsOpen u)
    (h : ∀ x ∈ u, ∀ ω, x + n ω ∈ s) :
    LocallyLipschitzOn u (fun x => S.avg (fun ω => f (x + n ω))) := by
  have H := Samples.ll_integral_noise hf hn hu h
  have hg : LocallyLipschitzOn Set.univ (fun x : ℝ => x / S.r) := by
    have lip : LipschitzWith ‖S.r⁻¹‖₊ (fun x : ℝ => x / S.r) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [dist_eq_norm, dist_eq_norm, ← sub_div, div_eq_mul_inv, norm_mul, mul_comm]
      exact le_rfl
    exact lip.locallyLipschitz.locallyLipschitzOn
  exact ll_comp hg H (fun _ _ => trivial)

@[expose] def family (U : S.Tpl) (X : HMat S.I) : ℝ :=
  S.avg (fun ω => U.rk (X + S.noise ω))

theorem family_base (U : S.Tpl) (Z : HMat D) :
    S.family U (S.base Z) = S.ρ Z U := rfl

variable [s.PPLL]

theorem locallyLipschitzOn_family (U : S.Tpl) :
    LocallyLipschitzOn {X | S.P.Legal X} (S.family U) :=
  S.ll_avg_noise U.locallyLipschitzOn_rk S.continuous_noise (Pins.isOpen_legal _)
    (fun _ h ω => Pins.Legal.mono h (le_add_of_nonneg_right (S.noise_nonneg ω)))

theorem locallyLipschitzOn_ρ (U : S.Tpl) :
    LocallyLipschitzOn S.dom (fun Z => S.ρ Z U) :=
  ll_comp (f := S.base) (g := S.family U) (S.locallyLipschitzOn_family U)
    S.base_lipschitz.choose_spec.locallyLipschitz.locallyLipschitzOn (fun _ h => h)

theorem continuousAt_ρ (h : Z ∈ S.dom) (U : S.Tpl) :
    ContinuousAt (fun Z => S.ρ Z U) Z :=
  (S.locallyLipschitzOn_ρ U).continuousOn.continuousAt (S.isOpen_dom.mem_nhds h)

theorem continuous_rk (h : Z ∈ S.dom) (U : S.Tpl) :
    Continuous (fun ω => U.rk (S.cov Z ω)) :=
  U.continuousOn_rk.comp_continuous (S.continuous_cov_right Z) (S.cov_legal h)

theorem integrable_rk (h : Z ∈ S.dom) (U : S.Tpl) :
    Integrable (fun ω => U.rk (S.cov Z ω)) Ω.μ :=
  Samples.integrable (S.continuous_rk h U)

theorem spread_ρ (h : Z ∈ S.dom) (U : S.Tpl) :
    Spread Ω S.r (S.ρ Z U) (fun ω => U.rk (S.cov Z ω)) :=
  S.spread_avg (S.integrable_rk h U)

theorem spread_dist (h : Z ∈ S.dom) (U V : S.Tpl) :
    Spread Ω S.r (S.dist Z U V) (fun ω => Term.rdist (S.cov Z ω) U V) :=
  (S.spread_ρ h _).sub (S.spread_ρ h _)

variable [s.PPRank]

theorem antitoneOn_ρ (U : S.Tpl) :
    AntitoneOn (fun Z => S.ρ Z U) S.dom :=
  fun _ h _ h' e => Spread.le S.r_pos (S.spread_ρ h' _) (S.spread_ρ h _) fun ω =>
    U.antitoneOn_rk (S.cov_legal h ω) (S.cov_legal h' ω) (S.cov_mono ω e)

theorem ρ_bot (h : Z ∈ S.dom) : S.ρ Z ⊥ = 0 :=
  Spread.congr S.r_pos (S.spread_ρ h ⊥) .zero fun ω => Term.rk_bot (S.cov_legal h ω)

theorem ρ_top (h : Z ∈ S.dom) : S.ρ Z ⊤ = S.total :=
  Spread.congr S.r_pos (S.spread_ρ h ⊤) S.spread_total fun ω => Term.rk_top (S.cov_legal h ω)

theorem ρ_mono (h : Z ∈ S.dom) : Monotone (S.ρ Z) :=
  fun _ _ e => Spread.le S.r_pos (S.spread_ρ h _) (S.spread_ρ h _) fun ω =>
    Term.rk_mono (S.cov_legal h ω) e

theorem ρ_nonneg (h : Z ∈ S.dom) (U : S.Tpl) : 0 ≤ S.ρ Z U :=
  (S.ρ_bot h).ge.trans (S.ρ_mono h bot_le)

theorem ρ_le (h : Z ∈ S.dom) (U : S.Tpl) : S.ρ Z U ≤ S.total :=
  (S.ρ_mono h le_top).trans (S.ρ_top h).le

theorem ρ_val (h : Z ∈ S.dom) (U V : S.Tpl) :
    S.ρ Z (U ⊓ V) + S.ρ Z (U ⊔ V) = S.ρ Z U + S.ρ Z V :=
  Spread.congr S.r_pos ((S.spread_ρ h _).add (S.spread_ρ h _))
    ((S.spread_ρ h _).add (S.spread_ρ h _)) fun ω =>
      Term.rk_val (S.cov_legal h ω) U V

@[expose] def rankVal (h : Z ∈ S.dom) : Val S.Tpl :=
  ⟨S.ρ Z, S.ρ_mono h, S.ρ_val h⟩

theorem dist_eq (h : Z ∈ S.dom) (U V : S.Tpl) :
    S.dist Z U V = (S.rankVal h).d1 U V :=
  ((S.rankVal h).d1_eq_sub U V).symm

theorem dist_nonneg (h : Z ∈ S.dom) (U V : S.Tpl) :
    0 ≤ S.dist Z U V :=
  sub_nonneg.mpr (S.ρ_mono h (inf_le_left.trans le_sup_left))

theorem dist_triangle (h : Z ∈ S.dom) (U V W : S.Tpl) :
    S.dist Z U W ≤ S.dist Z U V + S.dist Z V W := by
  simp only [S.dist_eq h]
  exact Val.d1_triangle ..

end Stage

theorem Scale.total_nonneg (m : Scale s) : 0 ≤ m.total :=
  div_nonneg m.Y.rk_nonneg m.r_pos.le

theorem Scale.Amp.total_eq {m n : Scale s} (u : m.Amp n) :
    n.total = m.total := by
  have e := u.f_iso.rk_eq
  rw [u.src, u.tgt, s.rk_mul] at e
  rw [Scale.total, Scale.total, ← e, u.r_eq, mul_div_mul_right _ _ u.pos.ne']

theorem Term.rk_fat [s.PPRank] {I : Type} [Fintype I] {P : Pins I} {Y Z : s.N.Ob}
    {X : HMat I} (h : P.Legal X) (U : Term s P Y) (u : Fat Y Z) :
    (U.fat u).rk X = U.rk X * u.W.rk := by
  rw [fat, rk_map_of_mono h u.f_on u.f_iso.1, rk_amp h]

theorem Geo.Ext.dom_subset {G H : Geo Ω a} (e : G.Ext H) :
    H.dom ⊆ G.dom := by
  intro _ h
  have := Pins.Legal.select h e.pe
  rw [e.base_eq] at this
  exact this

namespace Stage

variable (S : Stage s Ω a) (Z : HMat D)

@[simp] theorem dist_self (U : S.Tpl) : S.dist Z U U = 0 := by simp [dist]

theorem dist_comm (U V : S.Tpl) : S.dist Z U V = S.dist Z V U := by
  rw [dist, inf_comm, sup_comm, dist]

theorem dist_of_le {U V : S.Tpl} (h : U ≤ V) :
    S.dist Z U V = S.ρ Z V - S.ρ Z U := by
  rw [dist, inf_eq_left.mpr h, sup_eq_right.mpr h]

namespace Ext

variable {S Z} {T : Stage s Ω a} (e : S.Ext T)
include e

theorem dom_subset : T.dom ⊆ S.dom :=
  e.geo.dom_subset

theorem total_eq : T.total = S.total :=
  e.amp.total_eq

theorem avg_eq {f g : Ω → ℝ}
    (h : ∀ ω, g ω = f ω * e.amp.W.rk) : T.avg g = S.avg f := by
  rw [avg, funext h, integral_mul_const, e.amp.r_eq,
    mul_div_mul_right _ _ e.amp.pos.ne', avg]

variable [s.PPRank]

theorem rk_lift (h : Z ∈ T.dom) (U : S.Tpl) (ω : Ω) :
    (e.lift U).rk (T.cov Z ω) = U.rk (S.cov Z ω) * e.amp.W.rk := by
  rw [lift, Term.rk_fat (T.cov_legal h ω),
    Term.rk_lift (T.cov_legal h ω) e.geo.free, e.geo.cov_eq]

theorem ρ_lift (h : Z ∈ T.dom) (U : S.Tpl) :
    T.ρ Z (e.lift U) = S.ρ Z U :=
  e.avg_eq (e.rk_lift h U)

theorem dist_lift (h : Z ∈ T.dom) (U V : S.Tpl) :
    T.dist Z (e.lift U) (e.lift V) = S.dist Z U V := by
  rw [dist, ← lift_sup, ← lift_inf, ρ_lift _ h, ρ_lift _ h, dist]

end Ext
end Stage
end OAI.NumberTheory.BSD.RADCOM.C10
