module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Gates.Motion
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigNPolygonBooth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigNStrongDial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalTemporal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Gates

/-!
# Prelude and model geometry

Nb2. Finishing the gate inputs to a scaffold, including their dependence
on design parameters.

There are three levels here. First the standard, clean reel `D`, where
we chose logic directions and the would-be common line to red targeted by
the write arms. Then lifts and write frames can be chosen (depending
on the amount of repetition and the cavity scale), with write demands
nearly straight down that line, and terminal positions distinct. Finally,
design parameters allow for a little movement of gates/angles. This is on
a scale very small even compared to the parameters of the second stage.
Similarly, the movement of the metric due to pinning is very small.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped Extensions.Matrix SmoothBranching.Ultra.Grow

section
open SmoothBranching.Extensions
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Gates

open _root_.Set _root_.Filter Cal SmoothBranching.Cyl SmoothBranching.Bichar SmoothBranching.Ultra
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise

sb_fix_matrix

/-! ## Accounting for a small pin movement
We use a disk witness (`F`, smooth enough on spacetime × parameters).
-/

structure Clip (g : Hy Met) (g₀ : Met) (η : Hy ℝ) {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (F : E → Met) (a : Hy E) (a₀ : E) : Prop where
  now : Ev (g = F a)
  center : g₀ = F a₀
  close : Near (𝓝 a₀) a
  err : ‖a - a₀‖ ≲ η
  cd (x) : ContDiffAt ℝ 2 (fun y => F y.1 y.2) (a₀, x)
  sym (a x) : (F a x).IsSymm

structure Monitor (D : Reel) (g : Hy Met) (η : Hy ℝ) : Prop where
  clip : ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
    (_ : CompleteSpace E) (F : E → Met) (a : Hy E) (a₀ : E), Clip g D.g η (E := E) F a a₀
  rep : Ev (Reprise g D.s.P)

lemma cd_ratio {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E} {y z : Hy E}
    (hf : ContDiffAt ℝ 1 f x) (hy : Near (𝓝 x) y) (hz : Near (𝓝 x) z) :
    ‖f y - f z‖ ≲ ‖y-z‖ := by
  obtain ⟨K, t, ht, hl⟩ := hf.exists_lipschitzOnWith
  suffices Ev (‖f y - f z‖ ≤ (K:ℝ) * ‖y-z‖) by ugrow [this]
  filter_upwards [hy.mem ht, hz.mem ht] with i hy hz
  simpa [dist_eq_norm] using hl.dist_le_mul _ hy _ hz

variable {D : Reel} {g : Hy Met} {g₀ : Met} {η : Hy ℝ}

namespace Clip

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → Met} {a : Hy E} {a₀ : E} (h : Clip g g₀ η F a a₀)
include h

lemma tends (x) : TendsCAt 2 uf (fun i => @g i) g₀ x := by
  have t := ((tendsCAt_const h.close.tendsto).prodMk tendsCAt_id).andThen (h.cd x).tendsCAt
  rw [h.center]
  exact t.congr ((tendsto_fst.eventually h.now).mono fun y e => congrFun e.symm _) .rfl

private lemma regular (x) (hx : Regular g₀ x) :
    ∀ᶠ z in uf ×ˢ 𝓝 x, Regular (@g z.1) z.2 := by
  have t := h.tends x
  have hs := t.tendsto.eventually_sliced hx.sliced
    ((tendsto_fst.eventually h.now).mono fun y e => e.symm ▸ h.sym ..)
  filter_upwards [hs.eventually_snd, t.eventually_contDiffAt le_rfl (by simp)] with z hs hc
    using ⟨hc, hs⟩

lemma lite (hr : ∀ x ∈ vault, Regular g₀ x) :
    Lite uf (fun i => @g i) g₀ vault := by
  have t {s e t} (ht : Through g₀ vault s e t) :=
    ht.lives.tends le_rfl (by simp) (fun _ _ => h.tends _)
      (fun _ hu => h.regular _ (hr _ (ht.mem _ hu)))
  exact ⟨⟨vault_open, hr, fun x hx => h.regular x (hr x hx),
    fun x _ => (h.tends x).of_le (by simp)⟩,
    fun _ hx => (t hx).2, fun _ hx => (t hx).1.of_le (by simp)⟩

lemma met (x) : ‖g x - g₀ x‖ ≲ η := by
  rw [h.center]
  have r := cd_ratio ((h.cd x).of_le (by decide)) (h.close.prodMk (Near.const x))
    (.const (a₀, x))
  have e : Ev (g x - F a₀ x = F a x - F a₀ x) := h.now.mono fun e => by rw [e]
  dsimp only at r
  simp only [Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)] at r
  vgrow [r, e, h.err]

lemma ray_err [CompleteSpace E]
    {s t : ℝ} {e : Phase} (hl : Lives g₀ s e t)
    {t₁ t₂ : Hy ℝ} {e₁ e₂ : Hy Phase}
    (h₁ : Near (𝓝 (e, t)) (e₁, t₁)) (h₂ : Near (𝓝 (e, t)) (e₂, t₂))
    {δ : Hy ℝ} (hd : ‖e₁-e₂‖ ≲ δ) (ht : t₁-t₂ ≲ δ) (hk : η ≲ δ) :
    ‖ray g s e₁ t₁ - ray g₀ s e₂ t₂‖ ≲ δ := by
  rw [h.center] at hl ⊢
  have c := hl.cd_param le_rfl (by simp)
    (fun u hu => ⟨h.cd _, (h.cd _).continuousAt.tendsto.eventually_sliced
      (hl.sub hu).finish.1.sliced (.of_forall fun _ => h.sym ..)⟩)
  have r := cd_ratio c (h.close.prodMk ((Near.const s).prodMk h₁))
    ((Near.const a₀).prodMk ((Near.const s).prodMk h₂))
  dsimp only [inputs] at r
  simp only [Prod.mk_sub_mk, sub_self] at r
  have j : Ev (ray g s e₁ t₁ - ray (F a₀) s e₂ t₂ = ray (F a) s e₁ t₁ - ray (F a₀) s e₂ t₂) :=
    h.now.mono fun e => by rw [e]
  vgrow [r, j, hd, ht, hk, h.err]

end Clip

namespace Monitor

variable (h : Monitor D g η)
include h

lemma echo {q : Hy ℝ} (hq : BaseTime D q) : Ev (Reprise g q) := by
  filter_upwards [hq, h.rep] with i e r
  obtain ⟨n, en⟩ := e
  rw [en]; exact r.int_mul n

lemma pan [SiteCore] [HeaderFace] (d : D.Base)
    {q : Hy ℝ} (hq : BaseTime D q) : Pan g q D.g vault := by
  obtain ⟨_, _, _, _, _, _, _, hc⟩ := h.clip
  have k : Clip (shift q g) D.g η _ _ _ :=
    { hc with now := (h.echo hq).and hc.now |>.mono fun p => Eq.trans p.1 p.2 }
  exact k.lite (fun _ => vault_reg d.host)

lemma met (x) : ‖g x - D.g x‖ ≲ η := by
  obtain ⟨_, _, _, _, _, _, _, hc⟩ := h.clip; exact hc.met x

end Monitor

private lemma chamber_cd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → Fabric} {a₀ : E}
    (hc : ∀ x ∈ X, ContDiffAt ℝ 6 (Function.uncurry F) (a₀, x))
    (x) : ContDiffAt ℝ 2 (fun y => gi (F y.1) y.2) (a₀, x) := by
  have le : (2 : ℕ∞ω) ≤ ∞ := by decide
  have hp : ContDiffAt ℝ 2 (fun y => (y.1, place .i y.2)) (a₀, x) :=
    contDiffAt_fst.prodMk (((contDiff_place .i).of_le le).contDiffAt.comp (a₀, x) contDiffAt_snd)
  have hw := cdComp hp ((hc _ (place_ne .i x)).of_le (by decide : (2 : ℕ∞ω) ≤ 6))
  have hm := EAlg.mat.contDiff.contDiffAt.comp _ hw
  have hf : ContDiffAt ℝ 2 (fun y => frame .i y.2) (a₀, x) :=
    ((contDiff_frame .i).of_le le).contDiffAt.comp (a₀, x) contDiffAt_snd
  exact (hf.matrix_transpose.matrix_mul hm).matrix_mul hf

theorem Monitor.of_disk {f : ℝ → Fabric}
    (hdisk : ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
      (_ : CompleteSpace E) (z : ℝ → E) (F : E → Fabric),
      DifferentiableAt ℝ z 0 ∧ f =ᶠ[𝓝 0] F ∘ z ∧
        ∀ x ∈ X, ContDiffAt ℝ 6 (Function.uncurry F) (z 0, x))
    (h0 : D.g = gi (f 0))
    {p : ℕ} (hp : D.s.P = Cyl.shift p) (he : ∀ᶠ u in 𝓝 0, Echo p (f u))
    {u : Hy ℝ} (hu : u ≺ 1) (hu' : u ≲ η) : Monitor D (gi (f u)) η := by
  have v : Near (𝓝 0) u := tiny_real.mpr (by simpa)
  obtain ⟨E, _, _, _, z, F, hz, heq, hc⟩ := hdisk
  constructor
  · refine ⟨E, _, _, inferInstance, fun b => gi (F b), z u, z 0, ?_, ?_, v.map_nhds hz.continuousAt, ?_,
      chamber_cd hc, fun _ _ => back_symm ..⟩
    · exact (v.ev heq).mono fun e => congrArg _ e
    · rw [h0, heq.self_of_nhds]; rfl
    · obtain ⟨c, _, k⟩ := hz.isBigO_sub.exists_pos
      have a : Ev (‖z u - z 0‖ ≤ c * ‖u‖) := by simpa using v.ev k.bound
      vgrow [a, hu']
  · rw [hp]
    exact (v.ev he).mono fun h => funext (h.back _)

end

/-!
## Coordinates and dials at gates

The transverse coordinate on a gate slice can be taken very simply:
drop a pivotal coordinate in which the requested spatial momentum doesn't
vanish. The complementary (longitudinal) coordinate is given by an
*uncorrected* momentum, with dials turning it in the two transverse
components. We measure the residual to the requested direction in the
cut's angle chart, for which we need an asymptotic sign rule.
-/

section
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Gates

open SmoothBranching.Bichar
open scoped Topology

/-! ## Pivot projection -/

def drop (k : Fin 3) : V 3 →L[ℝ] V 2 :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (k.succAbove i)

lemma drop_apply (k : Fin 3) (x : V 3) (i : Fin 2) :
    drop k x i = x (k.succAbove i) := rfl

def expand (k : Fin 3) : V 2 →L[ℝ] V 3 :=
  ContinuousLinearMap.pi (k.insertNth 0 (fun i => ContinuousLinearMap.proj i))

lemma expand_pivot (k : Fin 3) (x : V 2) : expand k x k = 0 := by
  simp [expand]

lemma expand_other (k : Fin 3) (x : V 2) (i : Fin 2) :
    expand k x (k.succAbove i) = x i := by
  simp [expand]

lemma drop_expand (k : Fin 3) (x : V 2) : drop k (expand k x) = x :=
  funext (expand_other k x)

lemma drop_pivot (k : Fin 3) : drop k (Pi.single k 1) = 0 := by
  ext i
  rw [drop_apply, Pi.single_eq_of_ne (k.succAbove_ne i)]
  rfl

lemma drop_single (k : Fin 3) (i : Fin 2) :
    drop k (Pi.single (k.succAbove i) 1) = Pi.single i 1 := by
  ext j
  simp [drop_apply, Pi.single_apply]

lemma drop_bijective (k : Fin 3) {u : V 3} (hu : u k ≠ 0) :
    Function.Bijective ((dotProductB u).prod (drop k)) := by
  have s : Function.Surjective ((dotProductB u).prod (drop k)) := by
    rintro ⟨a, x⟩
    refine ⟨expand k x + ((a - u ⬝ᵥ expand k x) / u k) • Pi.single k 1, ?_⟩
    rw [ContinuousLinearMap.prod_apply, dotProductB_apply, dotProduct_add, dotProduct_smul,
      dotProduct_single_one, smul_eq_mul, div_mul_cancel₀ _ hu, add_sub_cancel,
      map_add, drop_expand, map_smul, drop_pivot, smul_zero, add_zero]
  have dim : Module.finrank ℝ (V 3) = Module.finrank ℝ (ℝ × V 2) := by simp
  refine ⟨?_, s⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim
    (f := ((dotProductB u).prod (drop k)).toLinearMap)).mpr s

/-! ## Angle formula -/

structure GateCut (k : Fin 3) (u : V 3) (c : Cut) (x : V 3) (r L : ℝ) : Prop where
  here : c.Here x
  coord (y : V 3) : c.coord (x + r • y) = (u ⬝ᵥ y / L, drop k y)

namespace GateCut

variable {k : Fin 3} {u p : V 3} {c : Cut} {x : V 3} {r L : ℝ}
    (h : GateCut k u c x r L)

include h

lemma derivative (y : V 3) :
    fderiv ℝ c.coord x (r • y) = (u ⬝ᵥ y / L, drop k y) := by
  let f (z : V 3) := x + r • z
  let B := ((L⁻¹ • dotProductB u).prod (drop k))
  have e : f 0 = x := by simp [f]
  have eq : c.coord ∘ f = B := by
    ext z : 1
    simp [f, B, h.coord, dotProductB_apply, div_eq_inv_mul]
  have h0 : HasFDerivAt f (r • ContinuousLinearMap.id ℝ _) 0 :=
    ((hasFDerivAt_id (𝕜 := ℝ) (0 : V 3)).const_smul r).const_add _
  have h1 : HasFDerivAt c.coord (fderiv ℝ c.coord x) (f 0) :=
    e.symm ▸ (h.here.coord.differentiableAt (by decide)).hasFDerivAt
  have hz := h1.comp _ h0
  rw [eq] at hz
  have he : fderiv ℝ c.coord x (r • y) = B y :=
    DFunLike.congr_fun (hz.unique B.hasFDerivAt) y
  rw [he, ← eq]
  exact h.coord _

lemma omega (hu : u k ≠ 0) (hL : L ≠ 0) (p : V 3) :
    c.omega (x, p) = (r * L) * (p k / u k) := by
  have hleft := h.here.d_left (r • Pi.single k 1)
  rw [h.derivative, dotProduct_single_one, drop_pivot,
    show (u k / L, (0 : V 2)) = (u k / L) • ((1, 0) : ℝ × V 2) by simp, map_smul] at hleft
  have hd : (u k / L) * c.omega (x, p) = r * p k := by
    rw [Cut.omega]
    change _ * (p ⬝ᵥ fderiv ℝ c.space (c.coord x) (1, 0)) = _
    rw [← smul_eq_mul, ← dotProduct_smul, hleft, dotProduct_smul, dotProduct_single_one]
    rfl
  apply mul_left_cancel₀ (div_ne_zero hu hL)
  rw [hd]
  field_simp

lemma angle (hu : u k ≠ 0) (hL : L ≠ 0) (hc : c.Valid (x, p)) (i : Fin 2) :
    L * (c.chart (x, p)).2 i =
      u (k.succAbove i) - p (k.succAbove i) / (p k / u k) := by
  have he := hc.dot (r • Pi.single (k.succAbove i) 1)
  dsimp only at he
  rw [dotProduct_smul, dotProduct_single_one, h.derivative, dotProduct_single_one, drop_single] at he
  dsimp only at he
  rw [dotProduct_single_one, h.omega hu hL p, smul_eq_mul] at he
  have hn := hc.pos.ne'
  rw [h.omega hu hL p, mul_ne_zero_iff, mul_ne_zero_iff] at hn
  rw [mul_assoc, mul_assoc] at he
  have he' := mul_left_cancel₀ hn.1.1 he
  rw [he', mul_left_comm L, mul_div_cancel_left₀ _ hn.2, mul_sub,
    mul_div_cancel₀ _ hL, sub_sub_cancel]

end GateCut

/-! ## First-order effects of a transverse tilt -/

open SmoothBranching.Ultra

/-- Family of dials rotating a nominal momentum. The cut coordinate uses
this momentum; there is no need to re-normalize. -/
def tilt (k : Fin 3) (q : V 3) (δ : ℝ) (d : V 2) : V 3 := q + δ • expand k d

lemma tilt_k (k q δ d) : tilt k q δ d k = q k := by simp [tilt, expand_pivot]

lemma drop_tilt (k q δ d) :
    drop k (tilt k q δ d) = drop k q + δ • d := by simp [tilt, drop_expand]

structure Commands (k : Hy (Fin 3)) (q : Hy (V 3)) : Prop where
  limited : ‖q‖ ≲ 1
  pilot : q k ≐ 1

namespace Commands

variable {k : Hy (Fin 3)} {q : Hy (V 3)}

lemma drop_le (k : Fin 3) : ‖drop k‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
  rw [one_mul]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  exact fun _ => norm_le_pi_norm y _

lemma expand_le (k : Fin 3) : ‖expand k‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
  rw [one_mul]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  refine k.succAboveCases ?_ fun i => ?_
  · simp [expand_pivot]
  · rw [expand_other]
    exact norm_le_pi_norm y _

lemma drop_bound (k : Hy (Fin 3)) : ‖drop k‖ ≲ 1 := by
  ugrow [show Ev (‖drop k‖ ≤ 1) from .of_forall (drop_le _)]

lemma expand_bound (k : Hy (Fin 3)) : ‖expand k‖ ≲ 1 := by
  ugrow [show Ev (‖expand k‖ ≤ 1) from .of_forall (expand_le _)]

lemma tilt_close {δ : Hy ℝ} {d : Hy (V 2)}
    (hd : ‖d‖ ≲ 1) : ‖tilt k q δ d - q‖ ≲ δ := by
  simp only [tilt, add_sub_cancel_left]
  vgrow [expand_bound k, hd]

lemma y_expand (k : Fin 3) (y : V 3) :
    y - expand k (drop k y) = Pi.single k (y k) := by
  ext i
  refine k.succAboveCases ?_ (fun j => ?_) i
  · simp [expand_pivot]
  · simp [expand_other, drop_apply]

variable (hq : Commands k q)
include hq

lemma tilt_commands {δ : Hy ℝ} {d : Hy (V 2)}
    (hδ : δ ≲ 1) (hd : ‖d‖ ≲ 1) : Commands k (tilt k q δ d) := by
  constructor
  · vgrow! [tilt_close (k := k) (q := q) (δ := δ) hd, hδ, hq.limited]
  · simpa only [tilt_k] using hq.pilot

lemma ne : Ev (q k ≠ 0) := by ugrow [hq.pilot]

lemma inv_aux (y : Hy (V 3)) :
    y k ≲ ‖(q ⬝ᵥ y, drop k y)‖ := by
  have h : Ev (q k * y k = q ⬝ᵥ y - dotProductB q (expand k (drop k y))) := by
    apply Ev.of_forall
    intro i
    rw [dotProductB_apply, ← dotProduct_sub]
    rw [y_expand, dotProduct_single]
  vgrow [h, hq.pilot, hq.limited, expand_bound k]

lemma inv_limit (y : Hy (V 3)) : ‖y‖ ≲ ‖(q ⬝ᵥ y, drop k y)‖ := by
  have h : Ev (‖y - expand k (drop k y)‖ = ‖y k‖) :=
    .of_forall (by intro; rw [y_expand, Pi.norm_single])
  vgrow! [h, hq.inv_aux y, expand_bound k]

lemma angle_limit {δ : Hy ℝ} (d : Hy (V 2)) {p : Hy (V 3)}
    {r L : Hy ℝ} {c : Hy Cut} {x : Hy (V 3)}
    (hδ : δ ≲ 1) (hp : ‖p - q‖ ≺ δ)
    (hr : Ev (0 < r)) (hL : Ev (0 < L))
    (hc : Ev (GateCut k (tilt k q δ d) c x r L)) :
    Ev (c.Valid (x, p)) ∧
    c.omega (x, p) / (r * L) - 1 ≺ δ ∧
    ‖(L / δ) • (c.chart (x, p)).2 - d‖ ≺ 1 := by
  have hkδ : p k - q k ≺ δ := by
    change (p - q) k ≺ δ
    vgrow [hp]
  have ha : p k / q k - 1 ≺ δ := by
    have : Ev (p k / q k - 1 = (p k - q k) / q k) := hq.ne.mono fun h => by field_simp
    ugrow [this, hkδ, hq.pilot]
  have hp' : Ev (0 < p k / q k) := by ugrow [ha, hδ]
  have htilt : Ev (tilt k q δ d k ≠ 0) := by simpa only [tilt_k] using hq.ne
  have ho : Ev (c.omega (x, p) / (r * L) = p k / q k) := by
    filter_upwards [hc, htilt, hr, hL] with i hc ht hr hL
    rw [hc.omega ht hL.ne', tilt_k, mul_div_cancel_left₀ _ (by positivity)]
  have hv : Ev (c.Valid (x, p)) := by
    have h : Ev (0 < c.omega (x, p)) := by ugrow [hr, hL, ho, hp']
    filter_upwards [h, hc] with i h hc using ⟨hc.here, h⟩
  refine ⟨hv, ?_, ?_⟩
  · intro hz
    exact ha (hz.congr (.of_forall rfl) (ho.mono fun e => by rw [e]))
  have e : Ev (
      (L / δ) • (c.chart (x, p)).2 - d =
      (δ * (p k / q k))⁻¹ • drop k ((p k / q k - 1) • q - (p - q))) := by
    have hn : Ev (δ ≠ 0) := by ugrow [hp]
    filter_upwards [hn, hp', hc, hv, htilt, hL] with i hn hp' hc hv ht hL
    ext j
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, drop_apply]
    rw [div_mul_eq_mul_div, hc.angle ht hL.ne' hv, tilt_k]
    generalize ha : p k / q k = a at hp' ⊢
    simp [tilt, expand_other]
    field_simp
    ring
  vgrow [e, drop_bound k, hp, ha, hδ, hq.limited]

end Commands

def pivot (q : V 3) : Fin 3 := (Finite.exists_max fun k => ‖q k‖).choose

lemma pivot_max (q : V 3) : ‖q‖ = |q (pivot q)| :=
  le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg (q (pivot q)))).mpr
    (Finite.exists_max (fun k => ‖q k‖)).choose_spec) (norm_le_pi_norm q _)

lemma pivot_nonzero {q : V 3} (hq : q ≠ 0) : q (pivot q) ≠ 0 := by
  have h := (norm_pos_iff.mpr hq)
  rwa [pivot_max, abs_pos] at h

lemma pivot_commands {q : Hy (V 3)} (hq : ‖q‖ ≐ 1) : Commands (pivot q) q :=
  ⟨hq.1, by ugrow [hq, show Ev (‖q‖ = |q (pivot q)|) from .of_forall (pivot_max q)]⟩

/-! ## Errors beyond the second level
We also prepare some post-placement estimates here. Operations such as
repairing a frame may have *large* cost, even if only locally, when
working with a strong boost. But the cost is set before we choose `b`.
-/

open SmoothBranching.Ultra.Budget

lemma std_size {x : Hy ℝ} (h : Std 1 x) (hx : Ev (x ≠ 0)) :
    x ≐[level 1] 1 := by
  ugrow [h.level_bound, hx, (show Std 1 x⁻¹ by ustd [h]).level_bound]

section
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- Standard datum (at second level), with blurred version moving on a
scale smaller than δ even at the second level. -/
structure Blur (δ : Hy ℝ) (x y : Hy E) : Prop where
  std : Std 1 x
  error : ‖y - x‖ ≺[level 1] δ
  small : δ ≲[level 1] 1

namespace Blur

variable {δ : Hy ℝ} {x y : Hy E} (h : Blur δ x y)
include h

lemma abs : ‖y - x‖ ≺ δ := by ugrow [h.error]
lemma near : NearAt 1 (𝓝 x) y := by
  rw [nearAt_nhds_iff h.std]
  simp only [dist_eq_norm]
  ugrow [h.error, h.small]

lemma prod {x' y' : Hy F} (k : Blur δ x' y') : Blur δ (x, x') (y, y') := by
  refine ⟨by ustd [h.std, k.std], ?_, h.small⟩
  simp only [Prod.mk_sub_mk]
  vgrow [h.error, k.error]

lemma congr {x' y' : Hy E} (ex : Ev (x = x')) (ey : Ev (y = y')) : Blur δ x' y' := by
  have e : Ev (‖y-x‖ = ‖y'-x'‖) := by
    filter_upwards [ex, ey] with i ex ey; rw [ex, ey]
  exact ⟨h.std.congr ex, by ugrow [h.error, e], h.small⟩

lemma map [NormedSpace ℝ E] [NormedSpace ℝ F]
    {f : Hy (E → F)} (hf : Std 1 f)
    (hd : Ev (DifferentiableAt ℝ f x)) :
    Blur δ (f x) (f y) := by
  refine ⟨hf.app h.std, ?_, h.small⟩
  have hi : Ev (∃ C : ℝ, ∀ᶠ z in 𝓝 x, ‖f z - f x‖ ≤ C * ‖z - x‖) := by
    filter_upwards [hd] with i hd
    obtain ⟨C, _, hc⟩ := hd.isBigO_sub.exists_pos
    exact ⟨_, hc.bound⟩
  rw [Std.ev_exists (k := 1)] at hi
  · obtain ⟨C, hC, hi⟩ := hi
    have e := h.near.ev (by ustd [hf, h.std, hC]) hi
    vgrow [e, hC.level_bound, h.error]
  · ustd [hf, h.std]

end Blur
end
end

section
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Gates

open Set Filter Cal SmoothBranching.Code SmoothBranching.Bichar SmoothBranching.Ultra SmoothBranching.Rig.Strong
open SmoothBranching.Hb (Arm)
open scoped ContDiff Topology Matrix.Norms.Elementwise

sb_fix_matrix

/-! ## Timing -/

def Ordered (p : ScorePlan) (d : Hb.Design) : Prop :=
  ∀ l ∈ p.c.gates, ∀ m ∈ p.c.gates, d.order l < d.order m →
    p.cue (.gate l) < p.cue (.gate m)

lemma plan {c : Circuit} {d : Hb.Design} {Λ : ℝ} (hc : c.Valid) (hd : d.Good c Λ) :
    ∃ p : ScorePlan, p.Good ∧ p.c = c ∧ Ordered p d := by
  let r e := Key.addr (.wing (.link e .stable))
  have ir : Function.Injective r := fun _ _ h =>
    (Hb.Socket.link.inj (Key.wing.inj (Key.addr_injective h))).1
  let f : Bar → ℤ := fun
    | .gate l => 8 + 8 * d.order l
    | .link e => 12 + 8 * r e
  have hb : ∀ᶠ K in atTop, ∀ b, Bar.Valid c b → 8 ≤ f b ∧ f b ≤ K - 8 := by
    filter_upwards [
      eventually_all.mpr (fun l : c.gates => eventually_ge_atTop (f (.gate l) + 8)),
      eventually_all.mpr (fun e : c.links => eventually_ge_atTop (f (.link e) + 8))]
      with K hg hl b h
    constructor
    · cases b <;> dsimp [f] <;> omega
    rw [le_sub_iff_add_le]
    cases b
    · exact hg ⟨_, h⟩
    · exact hl ⟨_, h⟩
  obtain ⟨K, hK, hk⟩ := ((eventually_ge_atTop 16).and hb).exists
  refine ⟨⟨c, K, f⟩, ⟨hc, hK, hk _, ?_⟩, rfl, ?_⟩
  · rintro (l|e) (m|e') h k v
    all_goals rw [abs_lt] at v; dsimp only [f] at v
    · exact congrArg _ (hd.order h k (by omega))
    · omega
    · omega
    · exact congrArg _ (ir (by omega))
  · intro l _ m _ h; dsimp only [f]; omega

def δ (τ : Tune) := τ.b ^ 5000

/-- Tolerance on movement of model data due to pinning. -/
def pin (τ : Tune) := τ.b ^ 900000

variable {τ : Hy Tune} {D : Reel}

/-- Scales in use after tuning the player. -/
structure Tempo (τ : Hy Tune) : Prop where
  style : Tune.Style τ

namespace Tempo

variable (h : Tempo τ)
include h

lemma good : Ev τ.Good := h.style.good

lemma score : Ev τ.toScore.Good := h.good.mono fun g => g.score
lemma a_pos : Ev (0 < τ.a) := h.good.mono fun g => g.a_pos
lemma b_pos : Ev (0 < τ.b) := h.good.mono fun g => g.b_pos
lemma r_pos : Ev (0 < τ.r) := h.good.mono fun g => g.r_pos

lemma L_pos : Ev (0 < τ.L) := h.good.mono fun g => g.L_pos
lemma a : τ.a ≺ 1 := h.style.cavity
lemma b₁ : τ.b ≺[Budget.level 1] 1 := h.style.bend

lemma b : τ.b ≺ 1 := by ugrow [h.b₁]
lemma width : τ.r ≺ τ.b ^ 1000000000 := h.style.width

lemma au : τ.a ≐[Budget.level 1] 1 := std_size h.style.a (h.a_pos.mono fun p => p.ne')

lemma Lu : τ.L ≐[Budget.level 1] 1 := by unfold Tune.L; ugrow [h.au]
lemma L : 1 ≺ τ.L := by unfold Tune.L; ugrow [h.a, h.a_pos]
lemma e₁ : Std 1 τ.e := h.style.a.map (· ^ 21)
lemma e_pos : Ev (0 < τ.e) := h.a_pos.mono fun a => pow_pos a _
lemma e : τ.e ≺ 1 := by unfold Tune.e; ugrow [h.a]
lemma eu : τ.e ≐[Budget.level 1] 1 := by unfold Tune.e; ugrow [h.au]
lemma ρ : τ.ρ ≺ 1 := by unfold Tune.ρ; ugrow [h.a]
lemma eρ : τ.e ≺ τ.ρ := by unfold Tune.e Tune.ρ; ugrow [h.a, h.a_pos]
lemma de : τ.d ≺ τ.e := by unfold Tune.d Tune.e; ugrow [h.a, h.a_pos]
lemma δ_pos : Ev (0 < δ τ) := h.b_pos.mono fun b => pow_pos b _
lemma δ₁ : δ τ ≺[Budget.level 1] 1 := by unfold δ; ugrow [h.b₁]

lemma δe : δ τ ≺ τ.e := by ugrow [h.δ₁, h.eu]
lemma pinδ : pin τ ≺[Budget.level 1] δ τ := by unfold pin δ; ugrow [h.b₁, h.b_pos]

lemma H₁ : Std 1 τ.H := by
  unfold Tune.H; ustd [h.style.P, h.style.plan.mono (by decide)]

lemma H_pos : Ev (0 < τ.H) :=
  h.good.mono fun g => div_pos g.P_pos (by exact_mod_cast lt_of_lt_of_le (by decide) g.size)

lemma H : 1 ≺ τ.H := by
  obtain ⟨A, ha⟩ := std_zero_iff.mp h.style.A
  have apos : Ev (0 < τ.A) := h.good.mono fun g => g.A_pos
  ugrow [ha, apos, h.style.tempo, h.a]

lemma per : Ev (τ.P = τ.K * τ.H) :=
  h.good.mono fun g => by
    have : (τ.K : ℝ) ≠ 0 := (show (0:ℝ) < τ.K from by
      exact_mod_cast lt_of_lt_of_le (by decide) g.size).ne'
    rw [Tune.H, mul_div_cancel₀ _ this]

lemma P : 1 ≺ τ.P := by
  have : Ev ((16:ℝ) ≤ τ.K) := h.good.mono fun g => by exact_mod_cast g.size
  ugrow [h.per, this, h.H]

end Tempo

/-- Slot center — also the local origin for lifted gates. -/
def bar (τ : Tune) (l : Gate) : ℝ := τ.cue (.gate l) * τ.H

/-- Terminal offset from the slot center. -/
def lag (τ : Tune) (a : Arm) : ℝ :=
  if a.gate.Emits then a.gateSide.sign * τ.e else 0

lemma gateTime (τ : Tune) (D : Reel) (l : Gate) :
    τ.gateTime D.w l = D.time l + bar τ l := add_comm _ _

lemma termTime (τ : Tune) (a : Arm) :
    τ.termTime a = lag τ a + bar τ a.gate := add_comm _ _

variable [SiteCore]

structure Timing (D : Reel) (τ : Hy Tune) : Prop extends Tempo τ where
  reel : D.Good
  circuit : Ev (τ.c = D.c)
  order : Ev (Ordered τ.toScorePlan D.d)
  slot : BaseTime D τ.H

namespace Timing

variable (h : Timing D τ)
include h

lemma base (l : Hy Gate) : BaseTime D (bar τ l) :=
  h.slot.mul _

lemma baseP : BaseTime D τ.P := by
  filter_upwards [h.slot.mul (τ.K), h.per] with i e eq
  rwa [eq]

lemma timeStd : Std 1 (τ.gateTime D.w) := by
  unfold Tune.gateTime
  ustd [h.H₁, h.style.plan.mono (by decide)]

lemma arm {a : Arm} (ha : a ∈ D.c.arms) : Ev (a ∈ τ.c.arms) := h.circuit.mono fun e => e.symm ▸ ha
lemma gate {l : Gate} (hl : l ∈ D.c.gates) : Ev (l ∈ τ.c.gates) := h.circuit.mono fun e => e.symm ▸ hl

private lemma lift {α : Type} (f : Circuit → Finset α) {x : Hy α} (hx : Ev (x ∈ f τ.c)) :
    ∃ a ∈ f D.c, Ev (x = a) := by
  have e : Ev (x ∈ (↑(f D.c) : Set α)) := by
    filter_upwards [hx, h.circuit] with i hx he
    rwa [he] at hx
  obtain ⟨a, ha⟩ := std_zero_iff.mp (Std.of_mem_finite (.const _) (.of_forall (f D.c).finite_toSet) e)
  exact ⟨a, ev_const.mp ((ha.and e).mono fun p => p.1 ▸ p.2), ha⟩

lemma lift_arm {a : Hy Arm} (ha : Ev (a ∈ τ.c.arms)) : ∃ x ∈ D.c.arms, Ev (a = x) := h.lift _ ha
lemma lift_gate {l : Hy Gate} (hl : Ev (l ∈ τ.c.gates)) : ∃ x ∈ D.c.gates, Ev (l = x) := h.lift _ hl

lemma forall_fin {α : Type} (f : Circuit → Finset α) {p : Hy (α → Prop)}
    (hp : ∀ x ∈ f D.c, Ev (p x)) : Ev (∀ x ∈ f τ.c, p x) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  obtain ⟨a, ha, eq⟩ := h.lift f hx
  filter_upwards [eq, hp a ha] with i eq hi
  rwa [eq]

lemma arms {p : Hy (Arm → Prop)} (hp : ∀ a ∈ D.c.arms, Ev (p a)) :
    Ev (∀ a ∈ τ.c.arms, p a) := h.forall_fin _ hp

lemma gates {p : Hy (Gate → Prop)} (hp : ∀ l ∈ D.c.gates, Ev (p l)) :
    Ev (∀ l ∈ τ.c.gates, p l) := h.forall_fin _ hp

omit [SiteCore] h in
lemma lag_err (τ : Hy Tune) (a : Arm) : lag τ a ≲ τ.e := by unfold lag; split <;> ugrow []

lemma lag_zero (a : Arm) : Near (𝓝 (0 : ℝ)) (lag τ a) :=
  tiny_real.mpr (by ugrow [lag_err τ a, h.e])

lemma margin : Ev (D.w < τ.H) := by ugrow [h.H_pos, h.H]

lemma gate_time : Ev (∀ l ∈ τ.c.gates, τ.gateTime D.w l ∈ Ioo τ.H (τ.P-τ.H)) := by
  filter_upwards [h.good, h.H_pos, h.per, h.margin] with i g hp per mw l hl
  obtain ⟨a, b⟩ := g.bounds (b := .gate l) hl
  have a' : (8 : ℝ) ≤ τ.cue (.gate l) := by exact_mod_cast a
  have b' : (τ.cue (.gate l) : ℝ) ≤ τ.K - 8 := by exact_mod_cast b
  have a'' := mul_le_mul_of_nonneg_right a' hp.le
  have b'' := mul_le_mul_of_nonneg_right b' hp.le
  rw [per, Tune.gateTime]
  split <;> constructor <;> linarith only [a'', b'', hp, mw, h.reel.write.time]

lemma gate_order : Ev (∀ l ∈ τ.c.gates, ∀ m ∈ τ.c.gates, D.d.order l < D.d.order m →
    τ.gateTime D.w l < τ.gateTime D.w m) := by
  filter_upwards [h.order, h.H_pos, h.margin] with i o hp mw l hl m hm lt
  have a : (τ.cue (.gate l) : ℝ) + 1 ≤ τ.cue (.gate m) := by
    exact_mod_cast Int.add_one_le_iff.mpr (o l hl m hm lt)
  have b := mul_le_mul_of_nonneg_right a hp.le
  unfold Tune.gateTime
  split <;> split <;> linarith only [b, mw, hp, h.reel.write.time]

lemma term (a : Arm) : Time (bar τ a.gate) 0 (τ.termTime a) := by
  simpa only [Time, termTime, add_sub_cancel_right] using h.lag_zero a

end Timing

omit [SiteCore] in
lemma clockGate (D : Reel) (τ : Hy Tune) (l : Gate) :
    Time (bar τ l) (D.time l) (τ.gateTime D.w l) := by
  simp only [gateTime]
  exact Time.center ..

end

open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Gates

open Set Filter Cal SmoothBranching.Geometry SmoothBranching.Code SmoothBranching.Bichar SmoothBranching.Ultra SmoothBranching.Rig.Strong
open SmoothBranching.Hb (Arm)
open scoped Topology Matrix.Norms.Elementwise
sb_fix_matrix

/-! ## Desks -/

def placeKey (l : Gate) (d : Desk) : V 3 := fun i => (Key.place l i).read d
def turnKey (a : Arm) (d : Desk) : V 2 := fun i => (Key.turn a i).read d

lemma placeKey_continuous (l : Gate) : Continuous (placeKey l) :=
  continuous_pi fun _ => Key.continuous_read _

lemma turnKey_continuous (a : Arm) : Continuous (turnKey a) :=
  continuous_pi fun _ => Key.continuous_read _

lemma placeKey_bound (l : Gate) {d : Desk} (hd : d ∈ cube) : ‖placeKey l d‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => Key.bound _ hd

lemma turnKey_bound (a : Arm) {d : Desk} (hd : d ∈ cube) : ‖turnKey a d‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => Key.bound _ hd

namespace Frames

variable (A : Frames) (D : Reel) (τ : Tune)

def k (a : Arm) : Fin 3 := pivot (A.mom D a)

/-- Prelude on the dial cube. Places only move for write gates. -/
def desk (d : Desk) : Prelude where
  x l := D.x l + δ τ • (if l.Emits then 0 else placeKey l d)
  U a := tilt (A.k D a) (A.mom D a) (δ τ) (turnKey a d)
  T a := drop (A.k D a)

lemma desk_logic (d : Desk) (l : Gate) (hl : l.Emits) : (A.desk D τ d).x l = 0 := by
  simp [desk, Reel.x, hl]

lemma desk_x (l : Gate) : Continuous (fun d => (A.desk D τ d).x l) := by
  dsimp only [desk]
  split
  · exact continuous_const
  · exact continuous_const.add ((placeKey_continuous l).const_smul (δ τ))

lemma desk_U (a : Arm) : Continuous (fun d => (A.desk D τ d).U a) :=
  continuous_const.add (((expand (A.k D a)).continuous.comp (turnKey_continuous a)).const_smul (δ τ))

lemma desk_gap (hδ : 0 ≤ δ τ) {d : Desk} (hd : d ∈ cube) (a : Arm) :
    dist ((A.desk D τ d).seat a) (A.seat D a) ≤ δ τ := by
  simp only [Prelude.seat, desk, seat, tilt, Prod.mk_sub_mk, Prod.norm_mk, dist_eq_norm, max_le_iff,
    add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hδ]
  constructor
  · apply mul_le_of_le_one_right hδ
    split
    · simp
    · exact placeKey_bound _ hd
  · apply mul_le_of_le_one_right hδ
    exact ((expand _).le_opNorm _).trans ((mul_le_of_le_one_left
      (norm_nonneg _) (Commands.expand_le _)).trans (turnKey_bound _ hd))

end Frames

lemma Tempo.family {τ : Hy Tune} (h : Tempo τ) (A : Hy Frames) (D : Reel) :
    Ev (Prelude.Family (A.desk D τ) cube τ) := by
  have e : Ev (δ τ + δ τ ≤ τ.b ^ 3000) := by unfold δ; ugrow [h.b, h.b_pos]
  filter_upwards [h.δ_pos, e] with i dp e
  exact ⟨fun _ => (A.desk_x ..).continuousOn, fun _ => (A.desk_U ..).continuousOn,
    fun _ => continuousOn_const,
    fun _ _ dx _ dy => (dist_triangle_right _ _ _).trans
      ((add_le_add (A.desk_gap _ _ dp.le dx _) (A.desk_gap _ _ dp.le dy _)).trans e)⟩

variable [SiteCore] {D : Reel} {τ : Hy Tune} {A : Hy Frames}

/-- Refocused frames. -/
structure Deck (D : Reel) (τ : Hy Tune) (A : Hy Frames) : Prop extends Timing D τ where
  std : Std 1 A
  ready : Ev (A.Ready D τ.e)

lemma Timing.deck [HeaderFace] (h : Timing D τ) {e : Hy (Gate → Spin.Pair)}
    (se : Std 1 e)
    (he : Ev (∀ l ∈ D.c.gates, ¬l.Emits → Spin.Pos (D.G l) D.wr.2 (e l))) :
    ∃ A : Hy Frames, Deck D τ A ∧
      Ev (∀ l ∈ D.c.gates, ¬l.Emits → A.Exhibits D l (e l)) := by
  have ha := (h.e_pos.and he).mono fun p => Frames.choose h.reel.toBase p.1 p.2
  rw [Std.ev_exists (k := 1)] at ha
  · obtain ⟨A, s, ha⟩ := ha
    exact ⟨A, ⟨h, s, (ev_and.mp ha).1⟩, (ev_and.mp ha).2⟩
  · ustd [se, h.e₁]

namespace Deck

variable (h : Deck D τ A)
include h

lemma mom_err {a} (ha : a ∈ D.c.arms) : ‖A.mom D a - D.mom a‖ ≲ τ.e := by
  have b := h.ready.mono fun r => r.near ha
  simp only [dist_eq_norm] at b
  vgrow [b]

lemma seat_err {a} (ha : a ∈ D.c.arms) : ‖A.seat D a - D.seat a‖ ≲ τ.e := by
  simpa only [Frames.seat, Reel.seat, Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero,
    max_eq_right (norm_nonneg _)] using h.mom_err ha

lemma seat {a} (ha : a ∈ D.c.arms) : Near (𝓝 (D.seat a)) (A.seat D a) :=
  tiny.mpr (by ugrow [h.seat_err ha, h.e])

lemma mom {a} (ha : a ∈ D.c.arms) : Near (𝓝 (D.mom a)) (A.mom D a) :=
  (h.seat ha).snd

variable [HeaderFace]

lemma commands {a} (ha : a ∈ D.c.arms) : Commands (A.k D a) (A.mom D a) :=
  pivot_commands (unit (h.mom ha) (h.reel.mom_ne ha))

def run (A : Frames) (D : Reel) (a : Arm) :=
  ray D.g (D.time a.gate) (A.seat D a) 0

lemma nominal {a} (ha : a ∈ D.c.arms) :
    Near (𝓝 (D.back a)) (run A D a) :=
  ((Near.const (D.time a.gate)).prodMk ((h.seat ha).prodMk (.const _))).map_nhds
    (h.reel.line ha).through.lives.cd1.continuousAt

lemma nominal_vault {a} (ha : a ∈ D.c.arms) :
    Ev (Through D.g vault (D.time a.gate) (A.seat D a) 0) := by
  have n := (Near.const (D.time a.gate)).prodMk ((h.seat ha).prodMk (Near.const (0:ℝ)))
  exact n.ev ((h.reel.line ha).through.eventually vault_open)

lemma nominal_sep [Sheet.ArenaAPI] {a b} (ha : a ∈ D.c.arms) (hb : b ∈ D.c.arms)
    (hne : a ≠ b) (he : a.gate = b.gate) (hl : ¬a.gate.Emits) :
    ‖(run A D a).1 - (run A D b).1‖ ≐[Budget.level 1] 1 := by
  apply std_size (by ustd [h.std])
  have x : Ev (rad (run A D a).1 ≤ D.φ.rho) := by
    apply ((h.nominal ha).fst.map_nhds continuous_rad.continuousAt).ev (p := (· ≤ D.φ.rho))
    rw [h.reel.back_zero ha, rad_zero]
    exact eventually_le_nhds h.reel.host.farm.sector.pos
  have ea : D.time a.gate = D.w := ite_eq_right hl
  have eb : D.time b.gate = D.w := he ▸ ea
  filter_upwards [h.ready, h.nominal_vault ha, h.nominal_vault hb, x] with i r va vb x
  rw [run, ea] at x
  rw [ea] at va; rw [eb] at vb
  rw [run, ea, run, eb]
  exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr (r.write_sep h.reel.toBase ha hb hne he va vb x))

end Deck

/-- At a point of the design cube, with model metric g. -/
structure Session (D : Reel) (τ : Hy Tune) (A : Hy Frames) (d : Hy Desk)
    (g : Hy Met) : Prop extends Deck D τ A where
  cube : Ev (d ∈ cube)
  monitor : Monitor D g (pin τ)

namespace Session

variable {d : Hy Desk} {g : Hy Met} (h : Session D τ A d g)
include h

local notation "F" => A.desk D τ d
local notation "Back" => Prelude.back F τ D.w g
local notation "Run" => Deck.run A D

lemma turn_bound (a : Arm) : ‖turnKey a d‖ ≲ 1 := by
  ugrow [h.cube.mono fun hd => turnKey_bound a hd]

lemma seatδ (a : Arm) : ‖(F).seat a - A.seat D a‖ ≲ δ τ := by
  have p := (h.δ_pos.and h.cube).mono fun z => A.desk_gap D _ z.1.le z.2 a
  simp only [dist_eq_norm] at p
  vgrow [p]

variable {a : Arm} (ha : a ∈ D.c.arms)
include ha

lemma seat_e : ‖(F).seat a - D.seat a‖ ≲ τ.e := by
  conv_lhs => enter [i, 1]; rw [← sub_add_sub_cancel _ (A.seat D a)]
  vgrow [h.seatδ a, h.δe, h.seat_err ha]

lemma listens : Near (𝓝 (D.seat a)) ((F).seat a) :=
  tiny.mpr (by ugrow [h.seat_e ha, h.e])

lemma U : Near (𝓝 (D.mom a)) ((F).U a) := (h.listens ha).snd

variable [HeaderFace]

lemma controls : Commands (A.k D a) ((F).U a) :=
  (h.commands ha).tilt_commands (by ugrow [h.δ₁]) (h.turn_bound a)

lemma lower (y : Hy (V 3)) : ‖y‖ ≲ ‖(F).lin a y‖ :=
  (h.controls ha).inv_limit y

private lemma ray_est {x : Hy Phase} (hx : Near (𝓝 (D.seat a)) x)
    {c : Hy ℝ} (hp : pin τ ≲ c) (ht : lag τ a ≲ c) (he : ‖(F).seat a - x‖ ≲ c) :
    ‖Back a - ray D.g (D.time a.gate) x 0‖ ≲ c := by
  obtain ⟨_, _, _, _, _, _, _, clip⟩ := h.monitor.clip
  have k := clip.ray_err (h.reel.line ha).through.lives
    ((h.listens ha).prodMk (h.lag_zero a)) (hx.prodMk (.const _)) he (by simpa) hp
  refine k.congr ?_ (.of_forall rfl)
  filter_upwards [h.monitor.echo (h.base a.gate)] with i e
  rw [Prelude.back, gateTime, termTime, e.ray]

lemma err : ‖Back a - D.back a‖ ≲ τ.e :=
  h.ray_est ha (.const _) (by ugrow [h.pinδ, h.δe]) (Timing.lag_err τ a) (h.seat_e ha)

lemma err_write (hl : ¬a.gate.Emits) : ‖Back a - Run a‖ ≲ δ τ :=
  h.ray_est ha (h.seat ha) (by ugrow [h.pinδ]) (by simp only [lag, ite_eq_right hl]; ugrow []) (h.seatδ a)

lemma pos : ‖(Back a).1‖ ≲ τ.e := by
  suffices ‖(Back a - D.back a).1‖ ≲ τ.e by simpa [h.reel.back_zero ha]
  vgrow [h.err ha]

lemma listen_back : Near (𝓝 (D.back a)) (Back a) :=
  tiny.mpr (by ugrow [h.err ha, h.e])

lemma angle : Ev (dir (Back a).2 0 < -0.966) :=
  ((h.listen_back ha).snd.ev (h.reel.back_ok ha).eventually).mono fun hp => hp.2

lemma through_vault : Ev (Through g vault (τ.gateTime D.w a.gate) ((F).seat a) (τ.termTime a)) :=
  (h.monitor.pan h.reel.toBase (h.base _)).through
    (V := {x | rad x < 0.110}) (isOpen_lt continuous_rad continuous_const) (Subset.refl _)
    (clockGate ..) (h.listens ha) (h.term a) (h.reel.line ha).through

lemma freq : Ev ((F).freq τ D.w g a ∈ Icc (2 / D.M) (D.M / 2)) := by
  have nx : Near (𝓝 (0:V 3)) (Back a).1 := tiny_zero.mpr (by ugrow [h.pos ha, h.e])
  have m := (h.monitor.pan h.reel.toBase (h.base _)).base.met (h.term a) nx
    (by norm_num [vault])
  rw [tx_zero_zero] at m
  have z := (m.prodMk (h.listen_back ha).snd).map_nhds
    (freq_cts h.reel.logic.sliced h.reel.vert (h.reel.back_ok ha).1)
  exact z.mem (Icc_mem_nhds (h.reel.freq ha).1 (h.reel.freq ha).2)

lemma logic_sep {b} (hb : b ∈ D.c.arms)
    (hne : a ≠ b) (he : a.gate = b.gate) (hl : a.gate.Emits) :
    dist (dir ((F).U a)) (dir ((F).U b)) ≐ 1 := by
  have z {a} (ha : a ∈ D.c.arms) :=
    (h.U ha).map_nhds (contDiffAt_dir (k := 0) (h.reel.mom_ne ha)).continuousAt
  simp only [dist_eq_norm]
  exact unit ((z ha).sub (z hb)) (sub_ne_zero.mpr (h.reel.logic_sep ha hb hne he hl))

variable [Sheet.ArenaAPI]

lemma write_unit {b} (hb : b ∈ D.c.arms)
    (hne : a ≠ b) (he : a.gate = b.gate) (hl : ¬a.gate.Emits) :
    dist (Back a).1 (Back b).1 ≐[Budget.level 1] 1 := by
  have k : ‖((Back a).1 - (Back b).1) - ((Run a).1 - (Run b).1)‖ ≲ δ τ := by
    conv_lhs => enter [i, 1]; rw [sub_sub_sub_comm]
    change ‖(Back a - Run a).1 - (Back b - Run b).1‖ ≲ δ τ
    vgrow [h.err_write ha hl, h.err_write hb (he ▸ hl)]
  simp only [dist_eq_norm]
  vgrow! [k, h.nominal_sep ha hb hne he hl, h.δ₁]

omit ha

omit [Sheet.ArenaAPI] in
lemma valid : Ev ((F).Valid τ D.w g) := by
  have e : Ev (∀ a ∈ τ.c.arms,
      Through g pit (τ.gateTime D.w a.gate) ((F).seat a) (τ.termTime a)) := by
    apply h.arms
    intro a ha
    have sub : vault ⊆ pit := fun _ hx => (show _ < (0.110:ℝ) from hx).le.trans (by norm_num)
    exact (h.through_vault ha).mono fun p => p.mono sub
  exact e.mono fun k => ⟨fun _ => Frames.desk_logic _ _ _ _ _, k _⟩

omit [HeaderFace] [Sheet.ArenaAPI] in
private lemma pair {a b : Hy Arm} (ha : Ev (a ∈ τ.c.arms)) (hb : Ev (b ∈ τ.c.arms))
    (hne : Ev (a ≠ b)) (he : Ev (a.gate = b.gate)) :
    ∃ x ∈ D.c.arms, ∃ y ∈ D.c.arms, x ≠ y ∧ x.gate = y.gate ∧ Ev (a = x) ∧ Ev (b = y) := by
  obtain ⟨x, hx, ex⟩ := h.lift_arm ha
  obtain ⟨y, hy, ey⟩ := h.lift_arm hb
  have k : Ev (x ≠ y ∧ x.gate = y.gate) := by
    filter_upwards [hne, he, ex, ey] with i n e ex ey
    rw [← ex, ← ey]
    exact ⟨n, e⟩
  exact ⟨_, hx, _, hy, (ev_const.mp k).1, (ev_const.mp k).2, ex, ey⟩

theorem prelude : Prelude.Style F τ D.w D.M g where
  valid := h.valid
  angle ha := by
    obtain ⟨x, hx, ex⟩ := h.lift_arm ha
    filter_upwards [ex, h.angle hx] with i ex hi; rwa [ex]
  freq ha := by
    obtain ⟨x, hx, ex⟩ := h.lift_arm ha
    filter_upwards [ex, h.freq hx] with i ex hi; rwa [ex]
  pos ha := by
    obtain ⟨x, hx, ex⟩ := h.lift_arm ha
    exact (h.pos hx).congr (ex.mono fun e => by rw [e]) (.of_forall rfl)
  U ha := by
    obtain ⟨x, hx, ex⟩ := h.lift_arm ha
    exact (finite (h.U hx)).congr (ex.mono fun e => by rw [e]) (.of_forall rfl)
  T _ := Commands.drop_bound _
  lower ha y := by
    obtain ⟨x, hx, ex⟩ := h.lift_arm ha
    exact (h.lower hx y).congr (.of_forall rfl) (ex.mono fun e => by rw [e])
  write_sep {a b} ha hb hn he hw := by
    obtain ⟨x, hx, y, hy, n, e, ex, ey⟩ := h.pair ha hb hn he
    have hl : ¬x.gate.Emits := by
      apply not_not.mpr
      exact ev_const.mp ((hw.and ex).mono fun p => p.2 ▸ p.1)
    have eq : Ev (dist (Back x).1 (Back y).1 = dist (Back a).1 (Back b).1) :=
      (ex.and ey).mono fun p => by rw [p.1, p.2]
    ugrow [eq, h.write_unit hx hy n e hl, h.b₁, h.b_pos]
  logic_sep {a b} ha hb hn he hw := by
    obtain ⟨x, hx, y, hy, n, e, ex, ey⟩ := h.pair ha hb hn he
    have hl : x.gate.Emits := ev_const.mp ((hw.and ex).mono fun p => p.2 ▸ p.1)
    obtain ⟨l, r⟩ := h.logic_sep hx hy n e hl
    exact ⟨l.congr ((ex.and ey).mono fun p => by rw [p.1, p.2]) (.of_forall rfl),
      r.congr (.of_forall rfl) ((ex.and ey).mono fun p => by rw [p.1, p.2])⟩

end Session

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Gates
