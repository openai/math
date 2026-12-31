module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Exit.Canonical
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Masks
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Exit

/-!
# Escape on the macro scale

Mq. Produce background data using `Damping.Universal`. In the strong
case the resulting symbol is adjusted by a small change of variables,
so that near array sites its expression in terms of the actual clock is exact.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Cyl SmoothBranching.Damping SmoothBranching.Ultra SmoothBranching.Rig.Zoom SmoothBranching.EAlg Filter Set
open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed Topology ContDiff

open SmoothBranching.Ultra.Budget

sb_fix_matrix

section
variable [Zoom]

/-- Macroscopic symbol for the background. -/
structure Canvas (l : ℕ) (d : Hy Kit) (f : Hy Symbol) : Prop where
  homo : Ev (Homo f)
  periodic : Ev (F d.period f = f)
  portrait (j : Hy ℤ) : ∃ g₀ : Hy Fabric, ∃ f₀ : Hy Symbol,
    Portrait l (recenter j d.g) (F j f) g₀ f₀

/-- Local agreement with the clock for the strong placement. -/
structure Clocked (g : Hy Fabric) (Y : Hy Field) (f : Hy Symbol) : Prop where
  jet {x : Hy (V 4)} (hx : ‖x‖ ≐ 1) : AllJetAt spare 1 Y x
  agrees : ∃ δ : Hy ℝ, Ev (0 < δ) ∧ δ ≐[spare] 1 ∧
    ∀ x k : Hy (V 4), ‖x‖ ≐ 1 → ‖k‖ ≐ 1 → Ev (x ∈ cavity δ) →
      P g x k ≺[spare] 1 →
      Ev (f =ᶠ[𝓝 (x, k)] fun z => Real.log |z.2 ⬝ᵥ Y z.1|)

structure ClockCanvas (d : Hy Kit) (f : Hy Symbol) : Prop extends Canvas 1 d f where
  clocked (j : Hy ℤ) : Clocked (recenter j d.g) (Hat j d.Y) (F j f)

/-! ## Shadow symbol -/

structure Under (l : ℕ) (p : Hy ℕ) (g : Hy Fabric) (f : Hy Symbol) : Prop where
  std : Std l f
  escape : Ev (Escape g p rate alpha f)
  period : Ev (F p f = f)
  cd (n : ℕ) : Ev (∀ z ∈ X ×ˢ X, ContDiffAt ℝ n f z)

variable {l : ℕ} {p : Hy ℕ} {g : Hy Fabric} {Y : Hy Field}
  {d : Hy Kit} {f : Hy Symbol}

lemma Under.clean (hf : Std l f) (he : Ev (Escape g p rate alpha f))
    (hc : ∀ n : ℕ, Ev (∀ z ∈ X ×ˢ X, ContDiffAt ℝ n f z)) :
    Under l p g (Exit.clean f) where
  std := hf.map Exit.clean
  escape := he.mono escape_clean
  period := he.mono fun h => Periodic.clean (fun _ _ => h.echo_f)
  cd n := (hc n).mono fun h _ hz => (h _ hz).congr_of_eventuallyEq (clean_germ _ hz)

section
variable [EscapeAPI] [Early]

lemma Mirror.under (h : Mirror l d p g) (hl : 1 ≤ l) :
    ∃ f : Hy Symbol, Under l p g f := by
  have hm : Ev (∃ f, Escape g p rate alpha f ∧
      ∀ n : ℕ, (∀ x ∈ X, ContDiffAt ℝ (n+1) g x) →
      ∀ z ∈ X ×ˢ X, ContDiffAt ℝ n f z) := by
    filter_upwards [h.ma, h.period, h.echo, h.cd 2] with _ hm hp he hc
    exact alpha_universal.exists_escape hm hp.1 he (by simpa using hc)
  rw [Std.ev_exists (k := l)] at hm
  swap
  · unfold rate; ustd [h.std, h.stem, Sstd.mono hl]
  obtain ⟨f, hf, hm⟩ := hm
  refine ⟨_, Under.clean hf hm.left (fun n => ?_)⟩
  filter_upwards [hm, h.cd (n+1)] with _ hm hc using hm.2 n (by simpa using hc)

end

def Holds (g : Fabric) (Y : Field) (f : Symbol) (δ : ℝ) : Prop :=
  ∀ x ∈ cavity δ, ∀ k ∈ X, |P g x k| ≤ δ * rad k ^ 2 → f (x, k) = Real.log |k ⬝ᵥ Y x|

omit [Zoom] in
lemma cavity_mem {x : V 4} {δ : ℝ} (hx : x ∈ cavity δ) : x ∈ X := by
  intro (e : x = 0)
  simpa [e] using hx.1

lemma ClockMirror.under [EscapeAPI] [Early] (h : ClockMirror d p g Y) :
    ∃ f : Hy Symbol, ∃ δ : Hy ℝ, Under 1 p g f ∧
      Ev (0 < δ ∧ Holds g Y f δ) ∧ Std 1 δ := by
  have hm : Ev (∃ f, Escape g p rate alpha f ∧
      (∀ n : ℕ, (∀ x ∈ X, ContDiffAt ℝ (n+1) g x) →
        (∀ x ∈ X, ContDiffAt ℝ n Y x) →
        ∀ z ∈ X ×ˢ X, ContDiffAt ℝ n f z) ∧
      ∃ δ, 0 < δ ∧ Holds g Y f δ) := by
    filter_upwards [h.ma, h.period, h.echo, h.cd 2, h.clock, h.short] with _ hm hp he hc hk hs
    exact alpha_universal.exists_escape_cavity hm hp.1 he (by simpa using hc) hk hs
  rw [Std.ev_exists (k := 1)] at hm
  swap
  · unfold rate; ustd [h.std, h.stem, Sstd, h.Ystd]
  obtain ⟨f, hf, hm⟩ := hm
  have ex := hm.right.right
  rw [Std.ev_exists (k := 1)] at ex
  swap
  · ustd [h.std, h.Ystd, hf]
  obtain ⟨δ, hδ, he⟩ := ex
  refine ⟨_, δ, Under.clean hf hm.left (fun n => ?_), ?_, hδ⟩
  · filter_upwards [hm, h.cd (n+1), h.Ycd n] with _ hm hc hy
    exact hm.2.1 n (by simpa using hc) hy
  · filter_upwards [he] with _ he
    refine ⟨he.1, fun x hx k hk hn => ?_⟩
    rw [clean_eq]
    · exact he.2 x hx k hk hn
    exact ⟨cavity_mem hx, hk⟩

omit [Zoom] in
lemma cavity_dy {x : V 4} {δ : ℝ} (j : ℤ) (hx : x ∈ cavity δ) :
    dy j x ∈ cavity δ := by
  have hp : 0 < (2 : ℝ)^j := by positivity
  refine ⟨mul_neg_of_pos_of_neg hp hx.1, ?_⟩
  rw [dy, sp_smul, rad_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hp,
    mul_left_comm δ]
  exact mul_lt_mul_of_pos_left hx.2 hp

omit [Zoom] in
lemma Holds.shift {g : Fabric} {Y : Field} {f : Symbol} {δ : ℝ}
    (h : Holds g Y f δ) (j : ℤ) :
    Holds (recenter j g) (Hat j Y) (F j f) δ := by
  intro x hx k hk hn
  have hq : |P g (dy j x) (dy (-j) k)| ≤ δ * rad (dy (-j) k)^2 := by
    rw [rad_dy, mul_pow, mul_left_comm, P]
    change |bil _ ((2 ^ (-j) : ℝ) • k) ((2 ^ (-j) : ℝ) • k)| ≤ _
    rw [bil_smul_smul, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left hn (sq_nonneg _)
  change f (dy j x, dy (-j) k) = _
  rw [h _ (cavity_dy j hx) _ (dy_mem _ hk) hq, Hat_eq _ _ (cavity_mem hx)]
  simp only [dy, smul_dotProduct, dotProduct_smul]

/-! ## Transferring the macro hypotheses to a recentered annulus -/

omit [Zoom] in
lemma Tint.change {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {u₀ u v : Hy (E → M)} {x₀ x : Hy E} (h : Tint l u₀ u x₀ x)
    (hd : ∀ n : ℕ, Ev (ContDiffAt ℝ n v x))
    (he : ∀ n : ℕ, jnorm n (v - u) x ≺[level l] 1) :
    Tint l u₀ v x₀ x := by
  have hj (n : ℕ) : JetAt (level l) n (jnorm n (v-u) x) (v-u) x := by
    refine ⟨?_, by ugrow []⟩
    filter_upwards [hd n, (h.jet n).cd] with _ hv hu using hv.sub hu
  refine ⟨h.diff₀, Color.close h.value ?_, Color.close h.der ?_, ?_⟩
  · have hs := (hj 0).val
    simp only [Pi.sub_apply] at hs
    ugrow [hs, he 0]
  · have hz := JetAt.fderiv (k := 0) (hj 1) |>.val
    have e : Ev (‖fderiv ℝ (v-u) x‖ = ‖fderiv ℝ v x - fderiv ℝ u x‖) := by
      filter_upwards [hd 1, h.diff] with _ hv hu
      rw [fderiv_sub (hv.differentiableAt (by simp)) hu]
    ugrow [hz, e, he 1]
  · have h' : AllJetAt (level l) 1 (v-u) x :=
      fun n => (hj n).mono (by ugrow [he n])
    simpa only [Pi.sub_apply, sub_add_cancel] using h'.add h.jet

def Rolls {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    (l : ℕ) (u₀ u : Hy (V 4 → M)) : Prop :=
  ∀ ⦃x₀ x : Hy (V 4)⦄, NearStd l x₀ x → Ev (x₀ ≠ 0) → Tint l u₀ u x₀ x

section
omit [Zoom]
variable {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {u₀ u : Hy (V 4 → M)} {x₀ x : Hy (V 4)}

lemma from_nonzero (hx : NearStd l x₀ x) (ex : Ev (x₀ ≠ 0)) : Ev (x ∈ X) :=
  hx.ev (.const (· ∈ X)) (ex.mono fun h => isOpen_X.mem_nhds h)

lemma rolls_of_near (h : Std l u₀)
    (hc : ∀ n : ℕ, Ev (∀ x ∈ X, ContDiffAt ℝ n u₀ x))
    (hd : ∀ n : ℕ, Ev (∀ x ∈ X, ContDiffAt ℝ n u x))
    (he : ∀ (n : ℕ) (x : Hy (V 4)), rad x ≐[level l] 1 →
      jnorm n (u - u₀) x ≺[level l] 1) :
    Rolls l u₀ u := by
  intro x₀ x hx ex
  refine (Tint.of_std hx h (fun n => ?_)).change (fun n => ?_) (fun n => he n x ?_)
  · filter_upwards [hc n, ex] with _ hc ex using hc _ ex
  · filter_upwards [hd n, from_nonzero hx ex] with _ hd e using hd _ e
  · exact (hx.map_const continuous_rad).order_one (ex.mono rad_eq_zero.not.mpr)

lemma Rolls.shift (h : Rolls l u₀ u) {j : Hy ℤ} (hj : Std l j) :
    Rolls l (recenter j u₀) (recenter j u) := by
  intro x₀ x hx ex
  have d := Tint.of_std hx (hj.map dy) (fun n => .of_forall (contDiff_dy _).contDiffAt)
  exact (h d.value (ex.mono (dy_mem _))).comp d

lemma Rolls.hat {u₀ u : Hy Field} (h : Rolls l u₀ u) {j : Hy ℤ} (hj : Std l j) :
    Rolls l (Hat j u₀) (Hat j u) := by
  intro x₀ x hx ex
  have hs := h.shift hj hx ex
  refine ((Tint.of_std hs.value (hj.map fun j => dy (-j))
    (fun _ => .of_forall (contDiff_dy _).contDiffAt)).comp hs).germ ?_ ?_
  · filter_upwards [ex] with _ ex
    filter_upwards [isOpen_X.mem_nhds ex] with z hz using Hat_eq _ _ hz
  · filter_upwards [from_nonzero hx ex] with _ ex
    filter_upwards [isOpen_X.mem_nhds ex] with z hz using Hat_eq _ _ hz

lemma Rolls.congr (h : Rolls l u₀ u) {v₀ v : Hy (V 4 → M)}
    (e₀ : Ev (u₀ = v₀)) (e : Ev (u = v)) : Rolls l v₀ v :=
  fun _ _ hx ex => (h hx ex).germ
    (e₀.mono fun e => .of_forall (congrFun e.symm))
    (e.mono fun e => .of_forall (congrFun e.symm))

end

lemma Mirror.mod_std (h : Mirror l d p g) (j : Hy ℤ) :
    Std l (j % (p : ℤ)) := by
  refine (h.stem.map fun p => Ico 0 (p : ℤ)).of_mem_finite
    (.of_forall (finite_Ico ..)) ?_
  filter_upwards [h.period] with _ hp
  have pos : 0 < (p:ℤ) := by exact_mod_cast hp.1
  exact ⟨Int.emod_nonneg _ pos.ne', Int.emod_lt_of_pos _ pos⟩

lemma Mirror.re_field (h : Mirror l d p g) (base : Optic.Foundation d) (j : Hy ℤ) :
    Rolls l (recenter j g) (recenter j d.g) := by
  have cd (n : ℕ) : Ev (∀ x ∈ X, ContDiffAt ℝ n d.g x) :=
    ev_forall.mpr fun x => ev_imp.mpr fun hx =>
      Optic.RawJet.cd (base.g.jet x hx) hx (.of_forall one_ne_zero) n
  have h' := rolls_of_near h.std h.cd cd (fun n _ => h.near n)
  exact (h'.shift (h.mod_std j)).congr
    (h.echo.mono fun e => period_mod (re_periodic e) _)
    (h.old_echo.mono fun e => period_mod (re_periodic e) _)

lemma ClockMirror.re_clock (h : ClockMirror d p g Y) (j : Hy ℤ) :
    Rolls 1 (Hat j Y) (Hat j d.Y) :=
  ((rolls_of_near h.Ystd h.Ycd h.old_Ycd (fun n _ => h.Ynear n)).hat
    (h.toMirror.mod_std j)).congr
    (h.clock.mono fun e => period_mod (Hat_periodic e.echo) _)
    (h.old_Yecho.mono fun e => period_mod (Hat_periodic e) _)

lemma Under.re_std (h : Mirror l d p g) (hf : Under l p g f) (j : Hy ℤ) :
    Std l (F j f) :=
  ((h.mod_std j).map₂ hf.std F).congr
    (hf.period.mono fun e => period_mod (F_periodic e) _)

lemma Under.re_cd (hf : Under l p g f) (j : Hy ℤ) (n : ℕ) :
    Ev (∀ z ∈ X ×ˢ X, ContDiffAt ℝ n (F j f) z) := by
  filter_upwards [hf.cd n] with _ hc z hz
  have hd : ContDiffAt ℝ n (fun z : Space => (dy j z.1, dy (-j) z.2)) z :=
    ((contDiff_dy _).contDiffAt.comp z contDiffAt_fst).prodMk
      ((contDiff_dy _).contDiffAt.comp z contDiffAt_snd)
  exact ContDiffAt.comp z (g := f) (by exact hc _ ⟨dy_mem _ hz.1, dy_mem _ hz.2⟩) hd

lemma Under.portrait [EscapeAPI] (h : Mirror l d p g) (hf : Under l p g f)
    (base : Optic.Foundation d) (lo : 1 ≤ l) (hi : l ≤ 2) (j : Hy ℤ) :
    Portrait l (recenter j d.g) (F j f) (recenter j g) (F j f) where
  lo := lo
  hi := hi
  good := h.ma.mono fun hv x hx => hv.base.good _ (dy_mem _ hx)
  strict := by
    filter_upwards [hf.escape] with _ e x hx k hn
    have e' := escape_shift e j
    rw [alpha_shift] at e'
    exact e'.strict hx hn.1 hn.2
  field hx ex := h.re_field base j hx ex
  sym hx ex hk ek := Tint.of_std (hx.prod hk) (hf.re_std h j) (fun n => by
    filter_upwards [hf.re_cd j n, ex, ek] with _ hc ex ek using hc _ ⟨ex, ek⟩)

/-- The weak macroscopic symbol. -/
lemma Input.Weak.canvas [EscapeAPI] [Early] (hd : Input.Weak d) :
    ∃ f : Hy Symbol, Canvas 2 d f := by
  obtain ⟨p, g, h⟩ := hd.mirror
  obtain ⟨f, hf⟩ := h.under (by decide)
  refine ⟨f, hf.escape.mono (fun e _ _ _ => e.homo), ?_,
    fun j => ⟨_, _, hf.portrait h hd.toFoundation (by decide) le_rfl j⟩⟩
  filter_upwards [h.period, hf.period] with _ hd he using F_dvd he hd.2

/-! ## Clock adjustment -/

section
omit [Zoom]

lemma Tint.then_do {E M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup N] [NormedSpace ℝ N]
    {u₀ u : Hy (E → M)} {v₀ v : Hy (M → N)} {x₀ x : Hy E}
    (hu : Tint l u₀ u x₀ x) (hv : Tint l v₀ v (u₀ x₀) (u x)) :
    Tint l (v₀ ∘ u₀) (v ∘ u) x₀ x := hv.comp hu

/-- Two clocks at a fixed recentering. -/
structure Watch (Y Y' : Hy Field) : Prop where
  pos : Ev (∀ x ∈ X, 0 < Y x 0)
  base : Rolls 1 Y Y
  rolls : Rolls 1 Y Y'

def key (Y Y' : Field) (z : Space) : V 4 := shunt (Y z.1) (Y' z.1) z.2

variable {Y' : Hy Field} {x₀ x k₀ k : Hy (V 4)}

lemma Watch.tint_key (h : Watch Y Y') (hx : NearStd 1 x₀ x) (ex : Ev (x₀ ≠ 0))
    (hk : NearStd 1 k₀ k) : Tint 1 Prod.snd (Exit.key Y Y') (x₀, k₀) (x, k) := by
  have hz := hx.prod hk
  have h₁ : Tint 1 Prod.fst Prod.fst (x₀, k₀) (x, k) :=
    Tint.of_smooth hz (.of_forall contDiffAt_fst)
  have h₂ : Tint 1 Prod.snd Prod.snd (x₀, k₀) (x, k) :=
    Tint.of_smooth hz (.of_forall contDiffAt_snd)
  have q := (h₁.then_do ((h.base hx ex).prodMk (h.rolls hx ex))).prodMk h₂
  let u (w : (V 4 × V 4) × V 4) := shunt w.1.1 w.1.2 w.2
  have c : Ev (ContDiffAt ℝ ∞ u ((Y x₀, Y x₀), k₀)) := by
    filter_upwards [h.pos, ex] with _ hp ex
    have yp := (hp _ ex).ne'
    unfold u shunt
    simp only [← dotProductB_apply]
    fun_prop (disch := exact yp)
  refine (q.then_do (Tint.of_smooth q.value c)).germ ?_ (.of_forall (.of_forall fun _ => rfl))
  exact .of_forall (.of_forall fun z => (shunt_same (Y z.1) z.2).symm)

lemma Watch.ne (h : Watch Y Y') (hx : ‖x‖ ≐ 1) : Ev (Y' x 0 ≠ 0) := by
  obtain ⟨x₀, hx, ex⟩ := Color.shadow (l := 1) (x := x) (by ugrow [hx])
  have hp : Ev (Y x₀ 0 ≠ 0) := by
    filter_upwards [h.pos, ex] with _ hp ex using (hp _ ex).ne'
  ugrow [((h.rolls hx ex).value.map_const (continuous_apply 0)).order_one hp]

end

lemma Watch.portrait {g g₀ : Hy Fabric} {Y' : Hy Field} (h : Watch Y Y')
    (q : Portrait 1 g f g₀ f) : Portrait 1 g (adjust Y Y' f) g₀ f := by
  refine { q with sym := ?_ }
  intro x₀ x k₀ k hx ex hk ek
  have ky := h.tint_key hx ex hk
  have hz := (Tint.of_smooth (hx.prod hk) (.of_forall contDiffAt_fst)).prodMk ky
  exact hz.then_do (q.sym hx ex ky.value ek)

omit [Zoom] in
lemma Holds.germ {g : Fabric} {Y Y' : Field} {f : Symbol} {δ : ℝ}
    {x k : V 4} (h : Holds g Y f δ)
    (hy : ∀ x ∈ X, 0 < Y x 0) (hx : x ∈ cavity δ)
    (hk : key Y Y' (x, k) ∈ X)
    (hq : |P g x (key Y Y' (x, k))| < δ * rad (key Y Y' (x, k)) ^ 2)
    (hc : ContinuousAt (key Y Y') (x, k))
    (hg : GoodAt g x) :
    adjust Y Y' f =ᶠ[𝓝 (x, k)] fun z => Real.log |z.2 ⬝ᵥ Y' z.1| := by
  have ho : IsOpen (cavity δ) :=
    (isOpen_lt (continuous_apply 0) continuous_const).inter
      (isOpen_lt (continuous_rad.comp continuous_sp)
        (continuous_const.mul (continuous_apply 0).abs))
  have cm : ContinuousAt (met g) x := mat.continuous.continuousAt.comp hg.diff.continuousAt
  have ci : ContinuousAt (fun y => (met g y)⁻¹) x :=
    (differentiableAt_matrix_inv hg.det).continuousAt.comp cm
  have ci' : ContinuousAt (fun z : Space => (met g z.1)⁻¹) (x, k) :=
    ci.comp_of_eq continuousAt_fst rfl
  have cq : ContinuousAt (fun z => P g z.1 (key Y Y' z)) (x, k) := by
    change ContinuousAt (fun z => dotProductB (key Y Y' z)
      (mulVecB ((met g z.1)⁻¹) (key Y Y' z))) _
    fun_prop
  have cb : ContinuousAt (fun z => δ * rad (key Y Y' z)^2) (x, k) :=
    continuousAt_const.mul ((continuous_rad.continuousAt.comp hc).pow _)
  filter_upwards [continuous_fst.continuousAt (ho.mem_nhds hx),
    hc (isOpen_X.mem_nhds hk), cq.abs.eventually_lt cb hq] with z hz he hq
  change f (z.1, key Y Y' z) = _
  rw [h _ hz _ he hq.le, key, shunt_dot (hy _ (cavity_mem hz)).ne']

lemma Watch.clocked {g g₀ : Hy Fabric} {Y' : Hy Field} {δ : Hy ℝ} (h : Watch Y Y')
    (q : Portrait 1 g f g₀ f) (base : Rolls 1 g₀ g₀)
    (hh : Ev (0 < δ ∧ Holds g₀ Y f δ)) (hd : Std 1 δ) :
    Clocked g Y' (adjust Y Y' f) where
  jet {x} hx :=
    let ⟨_, hx, ex⟩ := Color.shadow (l := 1) (x := x) (by ugrow [hx])
    (h.rolls hx ex).jet
  agrees := by
    have ds := (Color.pos (NearStd.refl hd) hh.left).2
    refine ⟨δ, hh.left, ds, ?_⟩
    intro x k hx hk hc hn
    obtain ⟨x₀, hx, ex⟩ := Color.shadow (l := 1) (x := x) (by ugrow [hx])
    obtain ⟨k₀, hk, ek⟩ := Color.shadow (l := 1) (x := k) (by ugrow [hk])
    have u := q.hue hx ex
    have b := base hx ex
    have ub : Hue 1 g₀ g₀ x₀ x := ⟨u.slice₀, b.value⟩
    have ky := h.tint_key hx ex hk
    have kk : NearStd 1 k₀ (Exit.key Y Y' (x, k)) := ky.value
    have hq : Ev (|P g₀ x (Exit.key Y Y' (x, k))| < δ * rad (Exit.key Y Y' (x, k)) ^ 2) := by
      ugrow [hn, Color.small (u.quad hk), Color.small (ub.quad kk), ds, hh.left,
        (kk.map_const continuous_rad).order_one (ek.mono rad_eq_zero.not.mpr)]
    filter_upwards [hh.right, h.pos, hc, from_nonzero kk ek, hq, ky.diff, ub.good b.diff]
      with _ hh hp hc he hq hd hg using hh.germ hp hc he hq hd.continuousAt hg

omit [Zoom] in
lemma Rolls.of_std {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {u : Hy (V 4 → M)} (hu : Std l u)
    (hc : ∀ n : ℕ, Ev (∀ x ∈ X, ContDiffAt ℝ n u x)) :
    Rolls l u u :=
  fun _ _ hx ex => Tint.of_std hx hu fun n => by
    filter_upwards [hc n, ex] with _ hc ex using hc _ ex

lemma Mirror.re_base (h : Mirror l d p g) (j : Hy ℤ) :
    Rolls l (recenter j g) (recenter j g) := by
  have e : Ev (recenter (j % p) g = recenter j g) :=
    h.echo.mono fun he => period_mod (re_periodic he) _
  exact ((Rolls.of_std h.std h.cd).shift (h.mod_std j)).congr e e

lemma ClockMirror.watch (h : ClockMirror d p g Y) (j : Hy ℤ) :
    Watch (Hat j Y) (Hat j d.Y) where
  pos := by
    filter_upwards [h.clock] with _ hc x hx
    rw [Hat_eq _ _ hx]
    exact mul_pos (by positivity) ((Cone.ofSlice_time ..).mp (hc.time _ (dy_mem _ hx))).2
  base := by
    have e : Ev (Hat (j % p) Y = Hat j Y) :=
      h.clock.mono fun hc => period_mod (Hat_periodic hc.echo) _
    exact ((Rolls.of_std h.Ystd h.Ycd).hat (h.toMirror.mod_std j)).congr e e
  rolls := h.re_clock j

omit [Zoom] in
lemma rad_tick {n : ℕ} (x : Hy (V n)) : Ev (0 ≤ rad x) ∧ rad x ≐ ‖x‖ := by
  have h : Ev (‖x‖ ≤ rad x ∧ rad x ≤ √n * ‖x‖) :=
    .of_forall ⟨norm_le_rad _, rad_le _⟩
  ugrow [h]

omit [Zoom] in
lemma ann_norm {x : Hy (V 4)} (hx : Ev (x ∈ ann)) : ‖x‖ ≐ 1 := by
  change Ev (1/128 ≤ rad x ∧ rad x ≤ 1/5) at hx
  ugrow [hx, rad_tick x]

/-- Macroscopic symbol for the strong array. -/
lemma Input.Strong.canvas [Bench] [EscapeAPI] [Early] (hd : Input.Strong d) :
    ∃ f : Hy Symbol, ClockCanvas d f := by
  obtain ⟨p, g, Y, h⟩ := hd.mirror
  obtain ⟨f, δ, hf, hh, hs⟩ := h.under
  let f' : Hy Symbol := adjust (Hat 0 Y) (Hat 0 d.Y) f
  have eqn (j : Hy ℤ) :
      (fun [_i : UIdx] => F j f') = (fun [_i : UIdx] =>
        adjust (Hat j Y) (Hat j d.Y) (F j f)) :=
    funext (fun _ => adjust_shift _)
  have po (j : Hy ℤ) :=
    hf.portrait h.toMirror hd.toFoundation le_rfl (by decide) j
  refine ⟨f', ⟨?_, ?_, ?_⟩, ?_⟩
  · have he : Ev (∀ j x, x ∈ ann → Hat j d.Y x 0 ≠ 0) :=
      ev_forall.mpr fun j => ev_forall.mpr fun x => ev_imp.mpr fun hx =>
        (h.watch j).ne (ann_norm hx)
    filter_upwards [he, (h.watch 0).pos, hf.escape] with _ he hp hf
    exact Homo.adjust (fun _ _ _ => hf.homo) fun x hx =>
      ⟨(hp x hx).ne', Hat_ne_of_ann he hx⟩
  · filter_upwards [h.clock, h.old_Yecho, hf.period, h.period] with _ hc hy hf hp
    have e : Hat p Y = Hat 0 Y :=
      by simpa only [zero_add] using Hat_periodic hc.echo 0
    have e' : Hat p d.Y = Hat 0 d.Y :=
      by simpa only [zero_add] using Hat_periodic hy 0
    apply F_dvd _ hp.2
    unfold f'
    rw [adjust_shift, e, e', hf]
  · intro j
    rw [eqn]
    exact ⟨_, _, (h.watch j).portrait (po j)⟩
  · intro j
    rw [eqn]
    exact (h.watch j).clocked (po j) (h.toMirror.re_base j)
      (hh.mono fun hh => ⟨hh.1, hh.2.shift _⟩) hs

/-! ## Application to the smooth metric -/

section
open scoped SmoothBranching.Ultra.JGrow
omit [Zoom]

lemma plot_of_raw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {β : Budget} {A δ : Hy ℝ} {u : Hy (V 4 → E)} {j : Hy ℤ} {x : Hy (V 4)}
    (hx : ‖x‖ ≐[β] 1)
    (h : Optic.RawJet β A δ u (dy j x)) :
    Plot β A δ (recenter j u) x := by
  have hp : Ev (rad x ≠ 0) := by ugrow [hx, rad_tick x]
  let t : Hy (V 4 → V 4) := fun y => (rad x)⁻¹ • y
  have ht : AllJetAt β 1 t 0 := by
    unfold t
    jgrow [hx, rad_tick x, show ‖(0:V 4)‖ ≲[β] 1 by simp only [norm_zero]; ugrow []]
  refine (ht.comp_left (h.congr_point (y := t 0) (.of_forall (by intro; simp [t])))).congr ?_
  filter_upwards [hp] with _ hx
  refine .of_forall fun y => ?_
  simp only [recenter_apply, Optic.Raw, t, rad_dy, smul_smul]
  rw [← mul_assoc δ _ (rad x), mul_assoc _ (rad x), mul_inv_cancel₀ hx, mul_one]
  simp only [dy, smul_add, smul_smul, mul_comm δ]

lemma of_plot_one {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {x : Hy E} {β : Budget} {A : Hy ℝ} {f : Hy (E → M)}
    (h : Plot β A 1 f x) :
    AllJetAt β A f x := by
  have h' := AllJetAt.comp_add_left (x := x) (-x)
    (h.congr_point (.of_forall (by intro; simp)))
  simpa only [one_smul, add_neg_cancel_left] using h'

lemma ne_of_norm {E : Type*} [NormedAddCommGroup E] {β : Budget} {x : Hy E}
    (hx : ‖x‖ ≐[β] 1) : Ev (x ≠ 0) := by
  have e : Ev (‖x‖ ≠ 0) := by ugrow [hx]
  exact e.mono norm_ne_zero_iff.mp

end

lemma sharp_jet [Depth] {g : Hy Fabric} (hs : Optic.Sharp d g) (j : Hy ℤ)
    {x : Hy (V 4)} (hx : ‖x‖ ≐[poly] 1) :
    AllJetAt poly r (recenter j g - recenter j d.g) x :=
  of_plot_one (plot_of_raw hx
    (hs.jet (dy j x) ((ne_of_norm hx).mono (dy_mem _))))

section
variable [Depth] [Early] [Slow] [Deep]

lemma Portrait.sharp {j : Hy ℤ} {g₀ : Hy Fabric} {f₀ : Hy Symbol}
    (h : Portrait l (recenter j d.g) f g₀ f₀) (hs : Optic.Sharp d g) :
    Portrait l (recenter j g) f g₀ f₀ := by
  refine { h with field := ?_ }
  intro x₀ x hx ex
  have t := h.field hx ex
  have hd := sharp_jet hs j (x := x) (by tempo [Color.order hx ex, h.high])
  refine t.change (fun n => ?_) (fun n => ?_)
  · filter_upwards [(hd n).cd, (t.jet n).cd] with _ hd hc
    simpa using hd.add hc
  · tempo [h.high, (hd n).bound]

end

/-! ### Compact padding for time costs -/

open MeasureTheory

/-- Continuous compact majorizing cutoff in time. -/
def pad (t : ℝ) : ℝ := max 0 (min 1 (2 - |t|))

section
omit [Zoom]

lemma pad_continuous : Continuous pad := by unfold pad; fun_prop

lemma pad_compact : HasCompactSupport pad := by
  apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (show Function.support pad ⊆ Icc (-2) 2 from ?_)
  intro t ht
  apply abs_le.mp
  by_contra! e
  apply ht
  exact max_eq_left ((min_le_right ..).trans (sub_nonpos.mpr e.le))

lemma pad_integrable : Integrable pad := pad_continuous.integrable_of_hasCompactSupport pad_compact

lemma pad_nonneg (t : ℝ) : 0 ≤ pad t := le_max_left ..

lemma pad_ann {x : V 4} (hx : x ∈ ann) : pad (x 0) = 1 := by
  have ht : |x 0| ≤ 1 := (norm_le_pi_norm x 0).trans
    ((norm_le_rad _).trans (hx.2.trans (by norm_num)))
  rw [pad, min_eq_left (by linarith), max_eq_right zero_le_one]

lemma alpha_jet [EscapeAPI] {x : Hy (V 4)} {β : Budget} (hx : ‖x‖ ≐ 1) :
    AllJetAt β 1 alpha x := by
  obtain ⟨x₀, hx, ex⟩ := Color.shadow (l := 0) (x := x) (by ugrow [hx])
  exact (Tint.of_smooth hx (ex.mono fun e => alpha_universal.smooth _ e)).jet.mono_budget
    (by rw [level_zero]; exact base_le _)

end

section
variable [EscapeAPI] [Early]

lemma Portrait.pass {g₀ : Hy Fabric} {f₀ : Hy Symbol}
    (h : Portrait l g f g₀ f₀) :
    Pass subp 1 g (fun _ => 1) alpha f := by
  have step : ∀ x k : Hy (V 4), Ev (x ∈ ann) → ‖k‖ ≐ 1 → Ev (Future g x k) →
      Ev (Strict g rate alpha f (x, k)) ∧ 1 ≲[subp] D g alpha (x, k) := by
    intro x k hx hk hn
    refine h.transfer (s := 0) (ann_norm hx) hk ?_ hn (.of_forall le_rfl) ?_ ?_ ?_ ?_
    all_goals simp only [sub_self, norm_zero, add_zero, zero_mul]
    all_goals intros; ugrow []
  refine ⟨⟨.of_forall (fun _ _ => le_rfl), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    fun hx hk hn => (step _ _ hx hk hn).1⟩
  · exact ⟨pad, .of_forall ⟨pad_continuous, pad_integrable, pad_nonneg,
      fun _ hx => (pad_ann hx).ge⟩, subp.bound_one.mpr (subp.const _)⟩
  · intros; ugrow []
  · intros; ugrow []
  · intro x k hx hk hn ht
    exact (step x k hx hk (hn.and ht)).2
  · exact fun hx hk => h.exp (ann_norm hx) hk (by ugrow [])
  · intros; exact .const (by ugrow [])
  · exact fun hx => plot (alpha_jet (ann_norm hx)) (by ugrow [])
  · exact fun hx => plot ((alpha_jet (ann_norm hx)).fderiv.map row) (by ugrow [])
  · intro x k hx hk
    have hx := ann_norm hx
    exact symbolJet ((h.sym_jet hx hk).mono_budget h.high) (by ugrow [hx])
      (by ugrow [hk]) (by ugrow [])
  · intro x k hx hk
    have hx := ann_norm hx
    exact symbolJet ((jet_gradX (h.sym_jet hx hk)).mono_budget h.high) (by ugrow [hx])
      (by ugrow [hk]) (by ugrow [])

lemma Canvas.smooth_of_local (h : Canvas l d f)
    (hp : ∀ j : Hy ℤ, ∃ g₀ f₀, Portrait l (recenter j g) (F j f) g₀ f₀) :
    Smooth d.period g := by
  have ha : Ev (Echo d.period alpha) := .of_forall (fun x => congrFun (alpha_shift _) x)
  refine ⟨alpha, f, certificate (.of_forall (fun _ => rfl)) ha
    (h.periodic.mono periodic_of_F) h.homo (.of_forall one_ne_zero) ?_⟩
  intro j
  obtain ⟨_, _, hp⟩ := hp j
  simp only [alpha_shift]
  exact hp.pass

lemma Canvas.smooth (h : Canvas l d f) : Smooth d.period d.g :=
  h.smooth_of_local h.portrait

lemma Canvas.smooth_sharp [Depth] [Slow] [Deep] (h : Canvas l d f)
    (hs : Optic.Sharp d g) : Smooth d.period g := by
  apply h.smooth_of_local
  intro j
  obtain ⟨g₀, f₀, hp⟩ := h.portrait j
  exact ⟨g₀, f₀, hp.sharp hs⟩

end

end

/-! ## Plan for rough synthesis

After any one recentering we construct:

* a spike profile s (function of time) with good scaled bounds and
  small integrated cost;
* a correction c to the escape symbol.

They will be glued across scales with the same partition of unity.
-/

abbrev Profile1 := ℝ → ℝ
abbrev Tiles := ℤ → Profile1
abbrev Labels := ℤ → Symbol

def DegreeZero (c : Symbol) : Prop :=
  ∀ ⦃x k : V 4⦄ ⦃t : ℝ⦄, k ≠ 0 → t ≠ 0 → c (x, t • k) = c (x, k)

open MeasureTheory

section
variable [Zoom] [Depth]

structure Spurt (l : ℕ) (s : Hy Profile1) : Prop where
  cont : Ev (Continuous s)
  nn : Ev (∀ t, 0 ≤ s t)
  int : Ev (Integrable s)
  cost : (∫ t, s t) ≺[level l] 1
  size (t : Hy ℝ) : r * s t ≲[subp] 1
  jet (t : Hy ℝ) : Plot subp (1 + s t) r s t
  temp (t u : Hy ℝ) : s u ≲[subp] (1 + s t) * (1 + |u-t| / r)^10

/-- Bounds at one cotangent point. -/
structure Mark (l : ℕ) (g G : Hy Fabric) (f c : Hy Symbol)
    (x k : Hy (V 4)) (w : Hy ℝ) : Prop where
  jet : SymbolJet poly (r * w) r c x k
  small : c (x, k) ≺[level l] 1
  error (hn : Ev (Future G x k)) :
    lie G f (x, k) - lie g f (x, k) + lie G c (x, k) ≺[level l] w

/-- Thinness at a point with local weight w. -/
def ThinAt (u : Hy Fabric) (x : Hy (V 4)) (w : Hy ℝ) : Prop :=
  JetAt subp 300 (thin b r w) (fun y => u (x + r • y)) 0

structure Score (l : ℕ) (g G u : Hy Fabric) (f : Hy Symbol)
    (s : Hy Profile1) (c : Hy Symbol) : Prop where
  spurt : Spurt l s
  homo : Ev (DegreeZero c)
  mark {x k : Hy (V 4)} (hx : Ev (x ∈ spotBand)) (hk : ‖k‖ ≐ 1) :
    Mark l g G f c x k (1 + s (x 0))
  thin {x : Hy (V 4)} (hx : Ev (x ∈ spotBand)) : ThinAt u x (1 + s (x 0))

/-- Local data across all recenterings. -/
structure Music (l : ℕ) (g G u : Hy Fabric) (f : Hy Symbol)
    (s : Hy Tiles) (c : Hy Labels) : Prop where
  score (j : Hy ℤ) :
    Score l (recenter j g) (recenter j G) (recenter j u) (F j f) (s j) (c j)

end

/-! ### Spot gluing -/

abbrev Scalar := V 4 → ℝ

def lamp (i : ℤ) (x : V 4) : ℝ := spotMask (dy (-i) x) ^ 2

lemma lamp_nonneg (i : ℤ) (x : V 4) : 0 ≤ lamp i x := sq_nonneg _

lemma lamp_cd (i : ℤ) : ContDiff ℝ ∞ (lamp i) :=
  (mask_spotMask.smooth.comp (contDiff_dy _)).pow _

lemma spot_ann : spotBand ⊆ ann := by
  intro x hx
  rw [mem_spotBand] at hx
  exact ⟨(by norm_num : (1:ℝ)/128 ≤ 1/64).trans hx.1, hx.2.trans (by norm_num)⟩

lemma lamp_hit {i : ℤ} {x : V 4} (h : lamp i x ≠ 0) :
    dy (-i) x ∈ spotBand :=
  support_spotMask (fun e => h (by rwa [lamp, sq_eq_zero_iff]))

lemma lamp_off {i : ℤ} {x : V 4} (h : dy (-i) x ∉ spotBand) :
    lamp i =ᶠ[𝓝 x] 0 := by
  have hc : Continuous (dy (n := 4) (-i)) := (contDiff_dy (m := 0) _).continuous
  filter_upwards [hc.continuousAt (isCompact_spotBand.isClosed.isOpen_compl.mem_nhds h)] with y hy
  exact not_ne_iff.mp (fun e => hy (lamp_hit e))

def fat : Set (V 4) := {x | rad x ∈ Icc (1/256) (1/4)}

private lemma fat_X {x} (hx : x ∈ fat) : x ∈ X :=
  rad_pos_iff.mp ((by norm_num : (0:ℝ) < 1/256).trans_le hx.1)

private lemma fat_mem {x} (hx : x ∈ ann) : fat ∈ 𝓝 x :=
  continuous_rad.continuousAt
    (Icc_mem_nhds ((by norm_num : (1:ℝ)/256 < 1/128).trans_le hx.1)
      (hx.2.trans_lt (by norm_num)))

theorem overlap :
    ∃ t : Finset ℤ, ∀ j, ∀ x ∈ fat, spotMask (dy (-j) x) ≠ 0 → j ∈ t :=
  mask_spotMask.annular.overlaps
    ((isCompact_rad_le (1/4)).of_isClosed_subset
      (isClosed_Icc.preimage continuous_rad) (fun _ hx => hx.2))
    (fun e => mem_X.mp (fat_X e) rfl)

def beats : Finset ℤ := overlap.choose

lemma partition {x} (hx : x ∈ ann) : ∑ i ∈ beats, lamp i x = 1 :=
  spot_sum (ann_mem hx)
    (fun i => overlap.choose_spec i x (mem_of_mem_nhds (fat_mem hx)))

private lemma lamp_sum {x} (hx : x ∈ fat) (u : ℤ → ℝ) :
    ∑ᶠ i, lamp i x * u i = ∑ i ∈ beats, lamp i x * u i :=
  finsum_eq_sum_of_support_subset _ fun i hi =>
    overlap.choose_spec i x hx (fun e => hi (by dsimp; simp [lamp, e]))

def prim (s : Profile1) (t : ℝ) := ∫ y in (0 : ℝ)..t, s y

def mix (s : Tiles) : Scalar :=
  fun x => ∑ᶠ i, lamp i x * s i (dy (-i) x 0)

def mixF (c : Labels) : Symbol :=
  fun z => ∑ᶠ i, lamp i z.1 * F (-i) (c i) z

def weight (s : Tiles) : Scalar := fun x => 1 + mix s x

def boost (s : Tiles) : Scalar := alpha + mix (prim ∘ s)

def tile (i : ℤ) (s : Profile1) : Scalar := fun x => lamp i x * s (dy (-i) x 0)

def tileF (i : ℤ) (c : Symbol) : Symbol := fun z => lamp i z.1 * F (-i) c z

lemma mix_germ (s : Tiles) {x} (hx : x ∈ ann) :
    mix s =ᶠ[𝓝 x] fun y => ∑ i ∈ beats, tile i (s i) y := by
  filter_upwards [fat_mem hx] with y hy
  exact lamp_sum hy (fun i => s i (dy (-i) y 0))

lemma mixF_germ (c : Labels) {z : Space} (hx : z.1 ∈ ann) :
    mixF c =ᶠ[𝓝 z] fun y => ∑ i ∈ beats, tileF i (c i) y := by
  filter_upwards [continuous_fst.continuousAt (fat_mem hx)] with y hy
  exact lamp_sum hy (fun i => F (-i) (c i) y)

lemma mix_shift (s : Tiles) (j : ℤ) :
    recenter j (mix s) = mix (fun i => s (j+i)) := by
  funext x
  rw [recenter_apply, mix, ← finsum_comp_equiv (Equiv.addLeft j)]
  simp only [Equiv.coe_addLeft, mix, lamp, ← dy_add]
  simp only [neg_add_rev, add_assoc, neg_add_cancel, add_zero]

lemma mixF_shift (c : Labels) (j : ℤ) :
    F j (mixF c) = mixF (fun i => c (j+i)) := by
  funext z
  rw [F, mixF, ← finsum_comp_equiv (Equiv.addLeft j)]
  simp only [Equiv.coe_addLeft, mixF, lamp, F, ← dy_add, neg_neg]
  simp only [show ∀ i, -(j+i)+j = -i by omega, show ∀ i, j+i+ -j = i by omega]

lemma weight_shift (s : Tiles) (j : ℤ) :
    recenter j (weight s) = weight (fun i => s (j+i)) :=
  funext fun x => congrArg (1 + ·) (congrFun (mix_shift s j) x)

lemma boost_shift [EscapeAPI] (s : Tiles) (j : ℤ) :
    recenter j (boost s) = boost (fun i => s (j+i)) := by
  rw [boost, map_add, alpha_shift, mix_shift]
  rfl

lemma DegreeZero.mix {c : Labels} (hc : ∀ i, DegreeZero (c i)) : DegreeZero (mixF c) := by
  intro x k t hk ht
  unfold mixF
  apply finsum_congr
  intro i
  simp only [F, dy_smul]
  rw [hc i (dy_mem _ hk) ht]

lemma Homo.plus {f c : Symbol} (hf : Homo f) (hc : DegreeZero c) : Homo (f+c) := by
  intro x k t hx hk ht
  rw [Pi.add_apply, hf hx hk ht, hc hk ht, add_assoc]
  rfl

lemma F_add (j : ℤ) (f c : Symbol) : F j (f + c) = F j f + F j c := rfl

/-! ### Organizing periodicity -/

section
variable [Zoom] [Depth] {l : ℕ} {g G u : Hy Fabric} {f : Hy Symbol}
  {s : Hy Tiles} {c : Hy Labels}

lemma Score.congr {s : Hy Profile1} {c : Hy Symbol} (h : Score l g G u f s c)
    {g' G' u' : Hy Fabric} {f' : Hy Symbol}
    (eg : Ev (g = g')) (eG : Ev (G = G')) (eu : Ev (u = u')) (ef : Ev (f = f')) :
    Score l g' G' u' f' s c := by
  refine ⟨h.spurt, h.homo, ?_, ?_⟩
  · intro x k hx hk
    have m := h.mark hx hk
    refine ⟨m.jet, m.small, fun hn => ?_⟩
    have hn' : Ev (Future G x k) := by
      filter_upwards [hn, eG] with _ hn e; rwa [e]
    have e : Ev (lie G' f' (x, k) - lie g' f' (x, k) + lie G' c (x, k) =
        lie G f (x, k) - lie g f (x, k) + lie G c (x, k)) := by
      filter_upwards [eg, eG, ef] with _ eg eG ef; rw [eg, eG, ef]
    ugrow [m.error hn', e]
  · intro x hx
    refine JetAt.congr (h.thin hx) ?_
    filter_upwards [eu] with _ e
    rw [e]

lemma Music.shift (h : Music l g G u f s c) (j : Hy ℤ) :
    Music l (recenter j g) (recenter j G) (recenter j u) (F j f)
      (fun i => s (j+i)) (fun i => c (j+i)) :=
  ⟨fun i => by simp only [re_re, F_F]; exact h.score _⟩

lemma Music.periodize (h : Music l g G u f s c) {p : Hy ℕ}
    (eg : Ev (Echo p g)) (eG : Ev (Echo p G)) (eu : Ev (Echo p u)) (ef : Ev (F p f = f)) :
    ∃ s : Hy Tiles, ∃ c : Hy Labels, Music l g G u f s c ∧
      Ev ((fun i => s (p+i)) = s ∧ (fun i => c (p+i)) = c) := by
  refine ⟨fun i => s (i%p), fun i => c (i%p), ⟨fun j => ?_⟩, ?_⟩
  · exact (h.score (j % p)).congr
      (eg.mono fun e => period_mod (re_periodic e) _)
      (eG.mono fun e => period_mod (re_periodic e) _)
      (eu.mono fun e => period_mod (re_periodic e) _)
      (ef.mono fun e => period_mod (F_periodic e) _)
  · refine .of_forall ?_
    intro
    simp

lemma Music.head (h : Music l g G u f s c) : Score l g G u f (s 0) (c 0) := by
  simpa only [re_zero, F_zero] using h.score 0

end

/-! ### Further plot estimates -/

lemma Plot.build {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup M] [NormedSpace ℝ M] {β : Budget} {A B δ : Hy ℝ}
    {f : Hy (E → M)} {g : Hy (E → E →L[ℝ] M)} {x : Hy E}
    (h : Plot β B δ g x)
    (hd : Ev (∀ᶠ y in 𝓝 x, HasFDerivAt f (g y) y))
    (hs : δ * B ≲[β] A) (hv : ‖f x‖ ≲[β] A) :
    Plot β A δ f x := by
  intro n
  refine (((h.const_smul (c := δ) (B := δ) (by ugrow [])).mono hs n).of_hasFDerivAt
    (f := fun y => f (x + δ • y)) ?_ ?_).of_le (.of_forall (Nat.le_succ n))
  · simpa using hv
  filter_upwards [hd] with _ hd
  let t (y : E) := x + δ • y
  have ht : Tendsto t (𝓝 0) (𝓝 x) := by
    simpa [t] using (show ContinuousAt t 0 from by unfold t; fun_prop).tendsto
  filter_upwards [ht.eventually hd] with y hy
  convert hy.comp (f := t) y (((hasFDerivAt_id y).const_smul δ).const_add x) using 1
  · rfl
  · ext; simp [t]

lemma lamp_lip (i : ℤ) (x y : Hy (V 4)) :
    lamp i x - lamp i y ≲ ‖x-y‖ := by
  have hc : HasCompactSupport (lamp i) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_spotBand.image (contDiff_dy (m := 0) i).continuous) ?_
    intro x hx
    exact ⟨_, lamp_hit hx, dy_dy_neg i x⟩
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc (lamp_cd i) (by simp)
  have h : Ev (|lamp i x - lamp i y| ≤ C * ‖x-y‖) := by
    refine .of_forall ?_
    intro
    simpa [dist_eq_norm] using hC.dist_le_mul x y
  ugrow [h]

lemma lamp_nn (i : ℤ) (x : Hy (V 4)) : Ev (0 ≤ lamp i x) :=
  .of_forall (lamp_nonneg ..)

lemma lamp_jet (i : ℤ) {x : Hy (V 4)} {β : Budget} (hx : Ev (x ∈ ann)) :
    AllJetAt β 1 (lamp i) x := by
  obtain ⟨x₀, hx, _⟩ := Color.shadow (l := 0) (x := x) (by ugrow [ann_norm hx])
  exact (Tint.of_smooth hx (.of_forall (lamp_cd i).contDiffAt)).jet.mono_budget
    (by rw [level_zero]; exact base_le _)

lemma lamp_plot [Zoom] [Depth] [Early] [Slow] (i : ℤ) {x : Hy (V 4)} {β : Budget}
    (hx : Ev (x ∈ ann)) :
    Plot β (lamp i x + r) r (lamp i) x := by
  refine Plot.build (plot (lamp_jet i hx).fderiv (by tempoR [])) ?_
    (by tempoR [lamp_nn i x]) (by tempoR [lamp_nn i x])
  exact .of_forall (.of_forall fun _ =>
    ((lamp_cd i).contDiffAt.differentiableAt (by simp)).hasFDerivAt)

lemma prim_diff {s : Profile1} (hs : Continuous s) (t : ℝ) :
    HasDerivAt (prim s) (s t) t :=
  intervalIntegral.integral_hasDerivAt_right (hs.intervalIntegrable _ _)
    hs.aestronglyMeasurable.stronglyMeasurableAtFilter hs.continuousAt

lemma Spurt.prim_small [Zoom] [Depth] {l : ℕ} {s : Hy Profile1}
    (h : Spurt l s) (t : Hy ℝ) : prim s t ≺[level l] 1 := by
  have e : Ev (|prim s t| ≤ ∫ y, s y) := by
    filter_upwards [h.nn, h.int] with _ hn hi
    rw [prim, intervalIntegral.abs_integral_eq_abs_integral_uIoc,
      abs_of_nonneg (integral_nonneg hn)]
    exact setIntegral_le_integral hi (.of_forall hn)
  ugrow [e, h.cost]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Exit
