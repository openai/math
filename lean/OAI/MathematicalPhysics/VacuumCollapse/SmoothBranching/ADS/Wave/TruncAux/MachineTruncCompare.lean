module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.TruncAux.MachineTruncTesting
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.TruncAux.MachineTruncPartner
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIWeak
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeBeamAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveLatticeGradient

/-!
# Justification of station truncation

Proof of the first-moment truncation estimate, and of the optical-field version
for finer resolution at especially narrow sites. After single-cell estimates
and a dual reading of the exact station gradient, this comes down to
the weak two-packet estimates. Occupation-graded result by division.

Also discharging the auxiliary calculations of interaction symmetries and estimates
using the through kernel law. Completes TruncTheory.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.TruncAux

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open ZoomCalc
open scoped Matrix

-- This proof-internal module uses a common bundle of lower-level APIs.

set_option linter.unusedSectionVars false

/-! ## The through kernel on moments -/

section
namespace Link
open Through
open Set

variable [Request] [Design] [Block] [Loom] [Through]
variable [ElemTheory] [ArcTheory] [GenericTheory] [IntegrationTheory]
variable [KmanTheory] [KBridgeTheory] [KPolarAPI] [ThroughTheory]
variable {p : ℝ} {Y Z : Trio}

variable (τ u v : K)

theorem good' (hp : 0 < p) (hz : RegularZ p Z univ) :
    (Z.share τ u v).Good p := by
  have hr : RegularZ p Z.first univ := hz.fst
  have h₁ := (good_total τ).evenZ hp.le hr
  have h₂ := (good_totalTime τ).evenZ hp.le hr
  have h₃ := (good_impact τ).evenZ hp.le hr
  have h₄ : EvenZ p (dipAdj (-τ) Z.second Z.third) :=
    dipAdj_evenZ hp.le _ hz.snd.fst hz.snd.snd
  unfold Trio.share
  constructor <;> simp only [Trio.mk_first, Trio.mk_second, Trio.mk_third]
  · exact ⟨fun x => by simp [h₁.even, h₄.even], h₁.reg.add ((RegularZ.const v).mul h₄.reg)⟩
  · exact ⟨fun x => by simp [h₂.even], (RegularZ.const u).mul h₂.reg⟩
  · intro x
    rw [Pi.smul_apply, Pi.smul_apply, KS2.grad_odd h₃.reg.smoothZ h₃.even, smul_neg]
  · exact (RegularZ.const u).smul (KS2.grad_reg hp.le h₃.reg)

/-- Densities against the partner dipole. -/
def coupling (τ : K) (Y Z : Trio) : K :=
  ∫ᶻ x, Y.first x * dipAdj τ Z.second Z.third x ∂kProb2

theorem expand (hy : RegularZ p Y univ) (hz : RegularZ p Z univ) :
    Y.pair (Z.share τ u v) =
      (∫ᶻ x, Y.first x * total τ Z.first x ∂kProb2) +
      (v * coupling (-τ) Y Z + u * coupling τ Z Y) := by
  have hz₁ : SmoothZ Z.first univ := hz.fst.smoothZ
  have hy₂ : SmoothZ Y.second univ := hy.snd.fst.smoothZ
  have hy₃ : SmoothZ Y.third univ := hy.snd.snd.smoothZ
  rw [Trio.pair, Trio.share, coupling, coupling, dipAdj_pair τ hz₁ hy₂ hy₃,
    ← integralZ_const_mul, ← integralZ_const_mul, ← integralZ_add, ← integralZ_add]
  congr 1
  funext x
  simp only [Trio.mk_first, Trio.mk_second, Trio.mk_third, Pi.add_apply, Pi.smul_apply,
    dotProduct_smul, smul_eq_mul]
  ring

theorem pair' (_ : 0 < p) (hy : RegularZ p Y univ) (hz : RegularZ p Z univ) :
    Y.pair (Z.share τ u v) = Z.pair (Y.share (-τ) v u) := by
  have hy₁ : SmoothZ Y.first univ := hy.fst.smoothZ
  have hz₁ : SmoothZ Z.first univ := hz.fst.smoothZ
  have he : total (-τ) Y.first = total τ Y.first := by
    funext x
    simp only [total, scalar, val_neg τ hy₁, K.sin_neg, mul_neg, K.log_neg]
  rw [expand τ u v hy hz, expand _ _ _ hz hy, neg_neg, he,
    ← (good_total τ).pair hy₁ hz₁, add_comm (v * _) (u * _)]
  congr 2
  exact funext fun x => mul_comm _ _

theorem tangent (Z : Trio) : (Z.share τ u v).Tangent := by
  intro n
  rw [Trio.share, Trio.mk_third, Pi.smul_apply, dotProduct_smul, KS2.grad, dot_kcross3_right,
    smul_zero]

theorem act_share (r : KS3) (hz : Z.Good p) :
    (Z.act r).share τ u v = (Z.share τ u v).act r := by
  have hr := hz.first.reg.smoothZ
  have ht := hz.second.reg.smoothZ
  have hj := hz.third.smoothZ
  have eqn (x) : r.rotate *ᵥ x = (r⁻¹).rotateᵀ *ᵥ x := by
    rw [← GradCalc.unrot_rot r⁻¹ (r.rotate *ᵥ x), ← Trio.rot_mul, inv_mul_cancel, Trio.rot_one]
  apply Trio.ext <;>
    simp only [Trio.share, Trio.act, Trio.mk_first, Trio.mk_second, Trio.mk_third, eqn]
  · have eq := funext (gradAdj_rotate hj r⁻¹)
    rw [dipAdj, dipAdj, (good_total _).rotate hr, (good_totalTime _).rotate ht, eq]
    rw [show (fun x => gradAdj Z.third (KS2.rotate r⁻¹ x)) =
      gradAdj Z.third ∘ KS2.rotate r⁻¹ from rfl,
      (good_impact _).rotate (gradAdj_smooth hj)]
    rfl
  · rw [(good_totalTime τ).rotate hr]
    rfl
  · rw [(good_impact τ).rotate hr]
    funext x
    rw [Pi.smul_apply, KS2.grad_rotate ((good_impact τ).smooth hr),
      Pi.smul_apply, Matrix.mulVec_smul]

theorem turn_share (a : Fin 3 → K) (hp : 0 < p) (hz : Z.Good p) :
    (Z.rTurn a).share τ u v = (Z.share τ u v).rTurn a := by
  have ht := hz.rTurn hp a
  have hs := good' τ u v hp hz.reg
  apply (good' τ u v hp ht.reg).detect (hs.rTurn hp a)
  intro Y hy
  have hw := good' (-τ) v u hp hy.reg
  rw [pair' τ u v hp hy.reg ht.reg]
  have e (r : KS3) : Y.pair ((Z.share τ u v).act r) =
      (Z.act r).pair (Y.share (-τ) v u) := by
    rw [← act_share _ _ _ _ hz, pair' τ u v hp hy.reg (hz.act hp.le r).reg]
  obtain ⟨c, hc, h⟩ := Trio.act_small hp a
  obtain ⟨az, gz, dz⟩ := h _ hz
  obtain ⟨as', gs, ds⟩ := h _ hs
  have d₁ := Trio.pair_dif (Y := fun _ => Y) (fun _ _ => hy) gs (.const _) as'
  have d₂ := Trio.pair_dif (Z := fun _ => Y.share (-τ) v u) gz (fun _ _ => hw) az (.const _)
  simp only [e, dz, ds, difZ_const, Trio.pair_zero, Trio.zero_pair,
    Trio.pair_smul, Trio.smul_pair, zero_add, add_zero] at d₁ d₂
  exact mul_left_cancel₀ hc (d₂.uniq d₁)

theorem two : ExactPrice 0 (2 : K) := by
  zprice []

variable {τ u v} {a b : ℝ}

theorem component_price (hp : 0 < p) (hb : ExactPrice b τ.sin)
    {ρ : KS2 → K} (h : RegularZ p ρ univ) (pr : Price a ρ) :
    Price (a - 4*p) (total τ ρ) ∧ Price (a - 4*p - b) (totalTime τ ρ) ∧
      Price (a - 4*p - b) (impact τ ρ) := by
  have hn := (Price.sin _).le hb.low
  have ps : Price 0 (scalar τ) := (Price.log _).neg.add (.real _)
  have pc := (Price.cos τ).div hb.low
  have pm : Price (0+a) (integralZ kProb2 ρ) :=
    price_integralZ_finite (by rw [kProb_mass]; exact Price.one)
      (h.liftsOn.mono (subset_univ _)) (fun x _ => pr x)
  refine ⟨fun x => ((ps.mul pm).mono ?_).add ((smooth_val.price hp.le τ h pr) x),
    fun x => ((pc.neg.mul pm).mono ?_).add (((smooth_time.price hp.le τ h pr) x).mono ?_),
    ((two.price.neg.mul pc).smul (smooth_poisson.price hp.le τ h pr)).mono ?_ |>.add
      ((smooth_reg.price hp.le τ h pr).mono ?_)⟩
  all_goals linarith only [hp,hn]

theorem price (hp : 0 < p) (hz : Z.Good p) (hu : Price 0 (u / τ.sin)) (hv : Price 0 (v / τ.sin))
    (ne : τ.sin ≠ 0) (pr : Price a Z) :
    Price (a - 1000 * p) (Z.share τ u v) := by
  obtain ⟨b,hb⟩ := exists_exact ne
  have pu := hb.div_price_zero_iff.mp hu
  have pv := hb.div_price_zero_iff.mp hv
  have hb' : ExactPrice b (-τ).sin := by rw [K.sin_neg]; exact hb.neg
  obtain ⟨pr₁,pr₂,pr₃⟩ := Trio.price_iff.mp pr
  obtain ⟨p₁,p₂,p₃⟩ := component_price hp hb hz.first.reg pr₁
  have pg := KS2.grad_price hp.le ((good_impact τ).reg hp.le hz.first.reg) p₃
  have pt := (component_price hp hb' hz.second.reg pr₂).2.1
  have pj := (component_price hp hb' (gradAdj_reg hp.le hz.third)
    (gradAdj_price hp.le hz.third pr₃)).2.2
  apply Trio.price_iff.mpr
  simp only [Trio.share, dipAdj, Trio.mk_first, Trio.mk_second, Trio.mk_third]
  refine ⟨(p₁.mono ?_).add ((pv.smul ((pt.mono ?_).add pj)).mono ?_),
    (pu.smul p₂).mono ?_, (pu.smul pg).mono ?_⟩
  all_goals linarith only [hp]

section
variable {P R : Type} [Reps P R] {s : Set P}

theorem left {f : P → K} (hf : LiftsOn f s) :
    LiftsOn (fun t => f t.1) (s ×ˢ (univ : Set KS2)) :=
  hf.comp LiftsOn.id.fst (fun _ ht => ht.1)

theorem component_joint {τ : P → K} (lt : LiftsOn τ s) (ls : LiftsOn (scalar ∘ τ) s)
    (lc : LiftsOn (fun t => (τ t).cos / (τ t).sin) s)
    {ρ : P → KS2 → K} (h : ∀ t ∈ s, RegularZ p (ρ t) univ)
    (l : LiftsOn (Function.uncurry ρ) (s ×ˢ univ)) :
    LiftsOn (fun t => total (τ t.1) (ρ t.1) t.2) (s ×ˢ univ) ∧
    LiftsOn (fun t => totalTime (τ t.1) (ρ t.1) t.2) (s ×ˢ univ) ∧
    LiftsOn (fun t => impact (τ t.1) (ρ t.1) t.2) (s ×ˢ univ) := by
  have lm : LiftsOn (fun t => integralZ kProb2 (ρ t)) s := by
    apply LiftsOn.integralZ_finite
    exact l.mono (fun _ ht => ⟨ht.1,trivial⟩)
  exact ⟨(left (ls.mul lm)).add (smooth_val.lifts lt h l),
    (left (lc.neg.mul lm)).add (smooth_time.lifts lt h l),
    ((left ((LiftsOn.const (-2 : K)).mul lc)).mul (smooth_poisson.lifts lt h l)).add
      (smooth_reg.lifts lt h l)⟩

theorem scalar_neg (x : K) : scalar (-x) = scalar x := by
  simp only [scalar, K.sin_neg, mul_neg, K.log_neg]

theorem joint' {τ u v : P → K} {Z : P → Trio} (hp : 0 < p)
    (h : ∀ t ∈ s, RegularZ p (Z t) univ)
    (lz : Trio.Joint Z s) (lt : LiftsOn τ s) (ls : LiftsOn (scalar ∘ τ) s)
    (lc : LiftsOn (fun t => (τ t).cos / (τ t).sin) s)
    (lu : LiftsOn u s) (lv : LiftsOn v s) :
    Trio.Joint (fun t => (Z t).share (τ t) (u t) (v t)) s := by
  have ls' : LiftsOn (scalar ∘ (fun t => -τ t)) s := by
    simpa [Function.comp_def, scalar_neg] using ls
  have lc' : LiftsOn (fun t => (-τ t).cos / (-τ t).sin) s := by
    simpa only [K.sin_neg, K.cos_neg, div_neg] using lc.neg
  unfold Trio.Joint at *
  have lz : LiftsOn (fun t => Z t.1 t.2) (s ×ˢ univ) :=
    lz.mono (fun _ ht => ht.1)
  refine LiftsOn.mono (U := s ×ˢ univ) ?_ (fun _ ht => ⟨ht,trivial⟩)
  have hf : ∀ t ∈ s, RegularZ p (Z t).first univ := fun t ht => (h t ht).fst
  obtain ⟨l₁,l₂,l₃⟩ := component_joint lt ls lc hf lz.fst
  have hg := KS2.grad_lifts hp.le
    (fun t ht => (good_impact (τ t)).reg hp.le (hf t ht)) l₃
  have ht : ∀ t ∈ s, RegularZ p (Z t).second univ := fun t ht => (h t ht).snd.fst
  have hj : ∀ t ∈ s, RegularZ p (Z t).third univ := fun t ht => (h t ht).snd.snd
  have l₄ := (component_joint lt.neg ls' lc' ht lz.snd.fst).2.1
  have lg := gradAdj_lifts (J := fun t => (Z t).third) hp.le hj lz.snd.snd
  have l₅ := (component_joint (ρ := fun t => gradAdj (Z t).third) lt.neg ls' lc'
    (fun t ht => gradAdj_reg hp.le (hj t ht)) lg).2.2
  simp only [Trio.share, Trio.mk, dipAdj, Pi.add_apply, Pi.smul_apply]
  exact (l₁.add ((left lv).mul (l₄.add l₅))).pair (((left lu).mul l₂).pair ((left lu).smul hg))

end

section

theorem component_arc (hp : 0 < p) {τ : K → K} (at' : Arc τ) (as' : Arc (scalar ∘ τ))
    (ac : Arc (fun t => (τ t).cos / (τ t).sin))
    (pt : ∀ t ∈ delta, Price p (τ t - τ 0))
    {ρ : K → KS2 → K} (h : ∀ t ∈ delta, RegularZ p (ρ t) univ)
    (ar : Arc ρ) (pr : ∀ t ∈ delta, Price a (ρ t)) :
    Arc (fun t => total (τ t) (ρ t)) ∧
    Arc (fun t => totalTime (τ t) (ρ t)) ∧
    Arc (fun t => impact (τ t) (ρ t)) := by
  have am : Arc (fun t => integralZ kProb2 (ρ t)) :=
    arc_integralZ_finite (fun n _ => ar n) (fun t ht => (h t ht).liftsOn.mono (subset_univ _))
  have l₁ := smooth_val.arc hp.le at' pt ar h pr
  have l₂ := smooth_time.arc hp.le at' pt ar h pr
  have l₃ := smooth_reg.arc hp.le at' pt ar h pr
  have l₄ := smooth_poisson.arc hp.le at' pt ar h pr
  exact ⟨fun x => (as'.mul am).add (l₁ x),
    fun x => (ac.neg.mul am).add (l₂ x),
    fun x => (((Arc.const (-2 : K)).mul ac).mul (l₄ x)).add (l₃ x)⟩

theorem arc {τ u v : K → K} {Z : K → Trio} {p a : ℝ} (hp : 0 < p)
    (hz : ∀ t ∈ delta, (Z t).Good p) (pz : ∀ t ∈ delta, Price a (Z t))
    (hτ : K.sin (τ 0) ≠ 0)
    (pt : ∀ t ∈ delta, Price (10 * p) ((τ t - τ 0) / K.sin (τ 0)))
    (aτ : Arc τ) (au : Arc u) (av : Arc v) (az : Arc Z) :
    Arc (fun t => (Z t).share (τ t) (u t) (v t)) := by
  obtain ⟨b,hb⟩ := exists_exact hτ
  have hn := (Price.sin _).le hb.low
  have pb (t) (ht : t ∈ delta) := hb.div_price_iff.mp (pt t ht)
  have pt' (t) (ht : t ∈ delta) : Price p (τ t - τ 0) :=
    (pb _ ht).mono (by linarith only [hp,hn])
  have pt0 (t) (ht : t ∈ delta) : Price 0 (τ t - τ 0) := (pt' t ht).mono hp.le
  have ps (t) (ht : t ∈ delta) : Price b ((τ t).sin - (τ 0).sin) :=
    (pb _ ht).sin_sub.mono (by linarith only [hp])
  have ass := aτ.sin pt0
  have as' : Arc (scalar ∘ τ) := by
    unfold scalar Function.comp
    refine (((Arc.const _).mul ass).log (two.mul hb).low ?_).neg.add (.const _)
    intro t ht
    rw [← mul_sub]
    exact two.price.mul (ps t ht)
  have ac : Arc (fun t => (τ t).cos / (τ t).sin) := by
    refine (aτ.cos pt0).div ass ?_ hb.low
    intro t ht
    rw [← sub_add_cancel ((τ t).sin) ((τ 0).sin)]
    exact (ps t ht).add hb.price
  have as'' : Arc (scalar ∘ (fun t => -τ t)) := by
    simpa only [Function.comp_def, scalar_neg] using as'
  have ac' : Arc (fun t => (-τ t).cos / (-τ t).sin) := by
    simpa only [K.sin_neg, K.cos_neg, div_neg] using ac.neg
  have pt'' (t) (ht : t ∈ delta) : Price p (-τ t - -τ 0) := by
    rw [show -τ t - -τ 0 = -(τ t - τ 0) by abel]
    exact (pt' t ht).neg
  obtain ⟨a₁,a₂,a₃⟩ := Trio.arc_iff.mp az
  have pc (t) (ht : t ∈ delta) := Trio.price_iff.mp (pz _ ht)
  have hf := fun t ht => (hz t ht).first.reg
  obtain ⟨l₁,l₂,l₃⟩ := component_arc hp aτ as' ac pt' hf a₁ (fun t ht => (pc t ht).1)
  have ag := KS2.grad_arc hp.le
    (fun t ht => (good_impact (τ t)).reg hp.le (hf t ht)) l₃
  have l₄ := (component_arc hp aτ.neg as'' ac' pt''
    (fun t ht => (hz t ht).second.reg) a₂ (fun t ht => (pc t ht).2.1)).2.1
  have hj := fun t ht => (hz t ht).third
  have l₅ := (component_arc hp aτ.neg as'' ac' pt''
    (ρ := fun t => gradAdj (Z t).third) (fun t ht => gradAdj_reg hp.le (hj t ht))
    (gradAdj_arc hp.le hj a₃) (fun t ht => gradAdj_price hp.le (hj t ht) (pc t ht).2.2)).2.2
  rw [Trio.arc_iff]
  simp only [Trio.share, Trio.mk_first, Trio.mk_second, Trio.mk_third, dipAdj]
  exact ⟨fun x => (l₁ x).add (av.mul ((l₄ x).add (l₅ x))),
    fun x => au.mul (l₂ x), fun x => au.smul (ag x)⟩

end

theorem shares : Trunc.Shares where
  good τ u v _ hp _ hz := good' τ u v hp hz.reg
  tangent τ u v _ _ _ _ := tangent τ u v _
  price hp _ hz _ hu := price hp hz hu
  zero τ u v := by
    have hp : (0 : ℝ) < 1 := by norm_num
    have hz : Trio.Good 1 0 := .zero
    apply (good' τ u v hp hz.reg).detect hz
    intro Y hy
    rw [pair' _ _ _ hp hy.reg hz.reg, Trio.zero_pair, Trio.pair_zero]
  add τ u v _ hp _ _ hy hz := by
    apply (good' τ u v hp (hy.add hz).reg).detect
      ((good' _ _ _ hp hy.reg).add (good' _ _ _ hp hz.reg))
    intro X hx
    rw [pair' _ _ _ hp hx.reg (hy.add hz).reg, Trio.add_pair, Trio.pair_add,
      pair' _ _ _ hp hx.reg hy.reg, pair' _ _ _ hp hx.reg hz.reg]
  smul τ u v a _ hp _ hz := by
    apply (good' τ u v hp (hz.smul a).reg).detect ((good' _ _ _ hp hz.reg).smul _)
    intro X hx
    rw [pair' _ _ _ hp hx.reg (hz.smul a).reg, Trio.smul_pair, Trio.pair_smul,
      pair' _ _ _ hp hx.reg hz.reg]
  pair τ u v _ hp _ _ hy hz := pair' _ _ _ hp hy.reg hz.reg
  act τ u v r _ _ _ hz := act_share τ u v r hz
  turn τ u v a _ hp _ hz := turn_share _ _ _ _ hp hz
  joint hp hz hτ lt lu lv lz := joint' hp (fun t ht => (hz t ht).reg) lz lt
    ((((LiftsOn.const _).mul lt.sin).log (fun t ht => mul_ne_zero two.ne_zero (hτ t ht))).neg.add
      (.const _))
    (lt.cos.div lt.sin hτ) lu lv
  arc := arc

theorem link : Link where
  api := shares
  good τ u v _ hp _ hz := good' τ u v hp hz
  joint τ u v := by
    intro _ _ _ _ _ _ hp hz lz
    exact joint' hp hz lz (.const τ) (.const _) (.const _) (.const _) (.const _)
  pair τ u v _ hp _ _ hy hz := pair' τ u v hp hy hz

end Link
end

open Pack
attribute [local instance] Link.link

variable [Request] [Design] [Block] [Loom]
variable [ElemTheory] [ArcTheory] [GenericTheory] [IntegrationTheory]
variable [KmanTheory] [KBridgeTheory] [KPolarAPI]
variable [MomentTheory] [TubeTheory] [FitTheory]
variable [AFTheory]
variable [KIPTheory]

variable [OptNorm] [SecNorm] [Screen.Tidy] [Screen.Portal]
variable [LoadTheory] [TorusTheory] [QuarticTheory] [HubTheory] [InstallTheory]
variable [Echo.Box.MotionTheory] [SiteTheory] [Through] [StrongTheory] [Echo.Rays.Theory]
variable [Degree.PairTheory]

variable [ThroughTheory] [OpticTheory] [OpticThroughTheory] [WeakTheory] [SingleTheory]

/-! ## Comparing distant parts -/

def kind (opt : Bool) : ModelKind := if opt then none else some true

-- Generous intermediate accuracy, used with small tweaks.

def target (opt : Bool) (U : ℝ) : ℝ :=
  (if opt then U else 0.98 * Vv) + 0.2 * Vv

variable {pl : Tray} {e opt : Bool} {p U V k : ℝ}
variable {v : Boat} {i j : Site} {z : Rad}

namespace Setting

variable (h : Setting v 1)
include h

theorem spot (hi : Narrow (0.98 * Vv) U (v.grid.u i)) : Spot v i (10 * Jj) U :=
  ⟨hi.mono (by zprice []), by zprice [], h.cell _, h.small _, h.flip _⟩

variable (opt : Bool) (hi : Narrow (0.98 * Vv) U (v.grid.u i)) (w : Word)
  (hz : RadSmall (10 * Jj) z) (hf : rflip z = z)
include hi hz hf

theorem compare_atom (e : Edge v i j) (r : Word) :
    Price (target opt U + 0.1 * Vv)
      ((farAtom v i w z (j,r)).re -
        (ray (v.x i w) z).pair (lantern opt (v.grid.q i) (v.grid.q j)
          (v.grid.u i) (v.grid.u j) (v.x j r))) := by
  obtain ⟨V, hj⟩ := h.narrow e.2.2
  have hx := ((h.cell i).band w).nice
  have good := lantern_good opt (v.grid.q i) (v.grid.q j) (v.grid.u i) hj.pos
    (h.cell _) (h.flip j) r
  have hp : 0 < 10 * Jj := by zprice []
  have ha := (h.across e).mono (show _ ≤ 10 * Jj by zprice [])
  have hu : 10 ^ 26 * (10 * Jj) ≤ 0.98 * Vv := by zprice []
  have hm := le_min hi.width hj.width
  rw [Trio.pair_comm, ← apply_dual good hx hz.toRadBand.nice,
    lantern_op _ _ _ _ hj.pos hx ((h.cell j).band r),
    farAtom_eq (h.spot hi) (h.spot hj) e.1.symm w hz.toRadBand, ← KC.sub_re]
  cases opt
  · exact (WeakTheory.weak_through hp ha (hi.mono hu) (hj.mono hu)
      (h.small i w) (h.small j r) hz (h.flip _ _) (h.flip _ _) hf).re.mono
      (by simp [target]; zprice [hm])
  · exact (WeakTheory.weak_optic hp ha (hi.mono hu) (hj.mono hu)
      (h.small i w) (h.small j r) hz (h.flip _ _) (h.flip _ _) hf).re.mono
      (by simp [target]; zprice [hm])

variable (hv : v.Light k pl e p)
include hv

theorem compare_site (j : Site) :
    Price (target opt U + 0.1 * Vv)
      ((∫ᶻ r, (farAtom v i w z (j,r)).re ∂readZ) -
        (ray (v.x i w) z).pair (part (kind opt) v 1 i j)) := by
  by_cases ej : Edge v i j
  swap
  · rw [vacant_part _ ej, Trio.pair_zero]
    have hvac : j = i ∨ v.x j = 0 := or_iff_not_imp_left.mpr fun hji =>
      hv.absent _ (by_contra fun hu => ej ⟨Ne.symm hji, hi.pos.ne', hu⟩)
    have ha (r) := farAtom_zero hv (h.spot hi) w hz.toRadBand (j,r)
      (hvac.imp_right fun hc => congrFun hc r)
    simp [ha]
  have hj := h.pos ej.2.2
  have ed : part (kind opt) v 1 i j =
    Trio.integral readZ (fun r =>
      lantern opt (v.grid.q i) (v.grid.q j) (v.grid.u i) (v.grid.u j) (v.x j r)) := by
    rw [edge_part _ ej, ← lanterns_one _ _ _ _ hj (h.cell j)]
    cases opt <;> rfl
  have lx : Lifts (ray (v.x i w) z) :=
    (ray_reg (by zprice []) (h.small i w).toRadBand hz.toRadBand).liftsOn
  have ly := lantern_joint opt (v.grid.q i) (v.grid.q j) (v.grid.u i) hj (h.cell j)
  rw [ed, Trio.pair_integral lx ly, ← integralZ_sub]
  refine Price.mono (price_integralZ_finite mass_readZ ?_ (fun r _ =>
    h.compare_atom opt hi w hz hf ej r)) (by rw [zero_add])
  refine LiftsOn.sub ((lifts_farAtom hv (h.spot hi) w hz.toRadBand).re.comp
    ((LiftsOn.const j).pair LiftsOn.id) ?_) (Trio.pair_joint ?_ ly)
  · exact fun t ht => ⟨by simp [siteZ_set], ht⟩
  · exact lx.comp LiftsOn.id.snd (fun _ _ => trivial)

theorem compare_far :
    Price (target opt U)
      ((integralZ slotZ (farAtom v i w z)).re -
        (ray (v.x i w) z).pair (Trio.integral siteZ (part (kind opt) v 1 i))) := by
  have lx : Lifts (ray (v.x i w) z) :=
    (ray_reg (by zprice []) (h.small i w).toRadBand hz.toRadBand).liftsOn
  rw [re_integral, slotZ, integralZ_prod,
    Trio.pair_integral lx (h.part_read _ _), ← integralZ_sub]
  refine Price.mono (price_integralZ_finite siteZ_mass_price.1 ?_ (fun j _ =>
    h.compare_site opt hi w hz hf hv j)) (by zprice [])
  refine LiftsOn.sub ?_ (Trio.pair_joint ?_ (h.part_read _ _))
  · apply LiftsOn.integralZ_finite
    exact (lifts_farAtom hv (h.spot hi) w hz.toRadBand).re
  · exact lx.comp LiftsOn.id.snd (fun _ _ => trivial)

end Setting

/-! ## Dual to strong estimate -/

def residual (v : Boat) (opt : Bool) (i : Site) (w : Word) : Rad :=
  (v.G4 - v.kg) i w - afLog (-K.log (v.grid.u i)) 1 (v.x i) w -
    (Trio.integral siteZ (part (kind opt) v 1 i)).applyRad (v.x i w)

open Pack.MomentTheory in
theorem apply_band {Y : Trio} (hp : 0 ≤ p) (hy : Y.Good p) {x : Rad} (hx : RadBand p x) :
    RadBand (2 * p) (Y.applyRad x) :=
  ((dens_laws.act_rad hp (r₁ hy) hx).add (time_laws.act_rad hp (r₂ hy) hx)).add
    (impact_laws.act_rad hp (r₃ hy) hx)

namespace Setting
variable (h : Setting v 1) (opt : Bool) (hi : Narrow (0.98 * Vv) U (v.grid.u i))
variable (hv : v.Light k pl e p) {w : Word}
include h hi

theorem cased : (v.x i).Cased := by
  obtain ⟨_,_,m⟩ := h.matched
  exact ⟨_, _, firm m hi.pos.ne', m.tight.site i⟩

theorem log_flip (L : K) (w : Word) :
    rflip (afLog L 1 (v.x i) w) = afLog L 1 (v.x i) w := by
  obtain ⟨_,_,hf,ht⟩ := h.cased hi
  rw [← afTri_diag]
  exact (retention.tight hf L 1 ht ht ht).flip w

include hv

theorem residual_test (hw : Short w) (hz : RadSmall (10 * Jj) z) (hf : rflip z = z) :
    Price (target opt U) (kip2 z (residual v opt i w)).re := by
  have hs := (test_price hv (h.spot hi) hw hz).re
  have hd := h.compare_far opt hi w hz hf hv
  rw [KC.sub_re] at hs
  rw [residual, kip2_sub_right, KC.sub_re, apply_dual (h.distant_good _ _)
    (((h.cell i).band w).nice) hz.toRadBand.nice, Trio.pair_comm]
  rw [← sub_add_sub_cancel _ (integralZ slotZ (farAtom v i w z)).re]
  exact (hs.mono (by unfold target; split <;> zprice [hi.width])).add hd

theorem residual_price (w : Word) :
    Price (target opt U - 400) (residual v opt i w) := by
  have hg := (gradientMatch hv).plain.site i
  have hl := log_plain (h.cased hi) (-K.log (v.grid.u i)) 1
  by_cases hw : Short w
  swap
  · rw [residual, not_ne_iff.mp (mt hg.short hw), not_ne_iff.mp (mt hl.short hw),
      not_ne_iff.mp (mt (h.cell i).short hw), apply_zero, sub_zero, sub_zero]
    exact .zero
  have hy := h.distant_good (kind opt) i
  have hx := (h.cell i).band w
  have hb : RadBand (2 * 100) (residual v opt i w) :=
    (((hg.band w).sub (hl.band w)).mono (by norm_num)).sub
      (apply_band (by norm_num) hy (hx.mono (by norm_num)))
  rw [show (400 : ℝ) = 2 * (2 * 100) by norm_num]
  refine detect_price (by norm_num) hb.band hb.helic fun t ht hf =>
    h.residual_test opt hi hv hw (ht.mono (by zprice [])) (hf ?_)
  rw [residual, rflip_linear.map_sub, rflip_linear.map_sub,
    ((gradientMatch hv).tight.site i).flip, h.log_flip hi, apply_flip hy hx.nice, h.flip]

/-! ## Installing the near part and kinetic correction -/

theorem quartic (w : Word) :
    Price (target opt U - 400) (v.G4 i w - model (kind opt) v 1 i w) := by
  have hx := (h.cell i).band w
  have one : (Trio.scalar 1).Good 100 :=
    Trio.good_scalar ⟨fun _ => rfl, RegularZ.const (1 : K)⟩
  have sf : v.selfField 1 i =
      (-v.speed.d0 - K.log (v.grid.u i) * budMass 1 (v.x i)) • Trio.scalar 1 := by
    apply Trio.ext <;> funext n <;> simp [Boat.selfField]
  have decomp : v.G4 i w - model (kind opt) v 1 i w =
      residual v opt i w +
      -v.speed.d0 • (rEnergy (v.grid.u i) (v.x i w) - mADens 1 (v.x i w)) := by
    simp only [model, Boat.trGrad, pool, sf, residual, Pi.sub_apply, Boat.kg, Pi.one_apply,
      logs.slope _ _ (h.cased hi), Pi.add_apply, Pi.smul_apply, Trio.bend, Sheaf.detune]
    rw [apply_add (one.smul _) (h.distant_good _ _) hx.nice, apply_smul one hx.nice,
      apply_one]
    simp only [smul_add, sub_smul, neg_mul, neg_smul, smul_sub, smul_smul]
    abel
  rw [decomp]
  refine (h.residual_price opt hi hv w).add (Price.mono (h.cabin.2.2.neg.smul
    (InstallTheory.energy_laws.price_error hx.band hi.exactPrice.1 (h.cabin.2.1 i w))) ?_)
  unfold target
  split <;> zprice [hi.width]

end Setting

variable {d : Helm}

theorem full_comparison (hv : v.Admit d pl e p) (hc : v.Cabin) (opt : Bool)
    (hu : Price U (v.grid.u i)) :
    Price (target opt U - 400) (v.G d i - model (kind opt) v 1 i) := by
  by_cases hi : v.grid.u i = 0
  · rw [hv.absent_G i hi, model_zero _ (hv.absent i hi), sub_zero]
    exact .zero
  have h := setting (hv.toPort.truncated hc)
  obtain ⟨V,hV⟩ := h.narrow hi
  have h₁ := hu.le hV.exactPrice.2
  have h₂ := hu.le (h.low hi)
  have hp := HubTheory.sub_G4 hv i
  rw [Pi.sub_apply] at hp
  rw [← sub_add_sub_cancel _ (v.G4 i)]
  refine (hp.mono (by unfold target; split <;> zprice [h₂])).add fun w =>
    Price.mono (h.quartic opt hV hv.toLight w) ?_
  unfold target
  split <;> zprice [h₁]

/-! ## Rounding and occupation grading -/

variable {l : Dose}

theorem round {G : Bank} (h : v.Truncated l)
    (H : ∀ (opt : Bool) (i : Site) {U : ℝ}, Price U (v.grid.u i) →
      Price (target opt U - 400 - 2 * (c 40 : ℝ)) (G i - model (kind opt) v l i)) :
    Trunc.Compared v l G := by
  have g : Price (1.1 * Vv) (G - v.Gtr true l) := by
    rw [tr_eq]
    exact fun i => (H false i (h.1.1 i)).mono (by simp [target]; zprice [])
  refine ⟨g, ?_, ?_⟩
  · rw [← sub_add_sub_cancel _ (v.Gtr true l)]
    exact (g.mono (by zprice [])).add (setting h).point.tr_sub
  · rw [opt_eq]
    exact fun i _ hu => (H true i hu).mono (by simp [target]; zprice [])

theorem comparison (h : v.Admit d pl e p) (hc : v.Cabin) :
    Trunc.Compared v 1 (v.G d) :=
  round (h.toPort.truncated hc) fun opt _ _ hu =>
    (full_comparison h hc opt hu).mono (by zprice [])

variable [Degree.DivisionTheory]

theorem divided (h : v.Divide d pl e p) (hc : v.Cabin) (hl : l ∈ occPool) :
    Trunc.Compared v l (v.divG d l) := by
  have hm (m : ModelKind) : Hol (model m v) occPool := by
    have gr := graded h.toDeck hc
    cases m with
    | none => rw [← opt_eq]; exact gr.hol_gopt
    | some b => rw [← tr_eq]; exact gr.hol_tr b
  apply round (h.toDeck.truncated hc hl)
  intro opt i U hu
  have he : Hol (fun lam => v.divG d lam i - model (kind opt) v lam i) occPool :=
    fun _ a b w x => (h.hol a b i w x).sub (hm (kind opt) a b i w x)
  refine Degree.price_site_of_inflate (i := i) (p := target opt U - 400)
    (g := fun lam => v.divG d lam i - model (kind opt) v lam i) he ?_ hl
  intro z hz _
  change Price _ (Bank.inflate z (v.divG d (z^2) - model (kind opt) v (z^2)) i)
  rw [Bank.inflate_sub, ← h.inflate hz,
    ← (setting (h.toDeck.truncated hc hz.sq)).model_inflate]
  exact full_comparison (h.admit_full hz) (hc.inflate (hz.price.mono (by zprice []))) opt hu

/-! ## Provider -/

theorem truncTheory : TruncTheory where
  shares := Link.api
  exchange := exchange
  point h := (setting h).point
  joint h lv ll := Plates.joints ⟨fun t ht => setting (h t ht), lv, ll⟩
  motion := motion
  symmetry h _ := symmetry (setting h)
  raw := raw
  graded := graded
  comparison := comparison
  divided := divided

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.TruncAux.truncTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.TruncAux
