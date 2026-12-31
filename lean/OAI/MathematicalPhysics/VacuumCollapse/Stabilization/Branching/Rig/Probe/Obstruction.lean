module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GravityFacts
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.Gaussian.Gap
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Extension
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe

open scoped Names

open_stabilization_methods

/-!
# Finite rank obstruction

The finite-rank obstruction identity lets us test an ambient reading with
*unretracted* inputs. By factorization, the errors involve derivatives
of an equation residual.

* On rectangular inputs, a multiple of the output plus certain residual
  terms must factor as a finite-rank pairing of the two input legs, if the
  desired dot isn't realized.
* Also identify the rectangular derivative of the Einstein map with a
  pointwise jet formula. We pay two extra regularity levels to lift
  differentiability directly to Banach spaces.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Probe

open SmoothBranching.Cyl SmoothBranching.Render Filter
open scoped ContDiff Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

section

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {x : E} {S : Submodule ℝ E}

namespace Rect
open SmoothBranching.Rig.Probe.Rect

variable {r : Rect E} {f g : E → F}

def push (L : E →L[ℝ] F) (r : Rect E) : Rect F := ⟨L r.u, L r.v, L r.w⟩

theorem map_post (hf : ContDiffAt ℝ 2 f x) (L : F →L[ℝ] G) :
    r.map (fun y => L (f y)) x = push L (r.map f x) :=
  (map_comp hf L.contDiff.contDiffAt).trans (map_clm L)

theorem map_pre (L : E →L[ℝ] F) {k : F → G} (hk : ContDiffAt ℝ 2 k (L x)) :
    r.map (fun y => k (L y)) x = (push L r).map k (L x) := by
  rw [map_comp L.contDiff.contDiffAt hk, map_clm]; rfl

theorem mixed_sub (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    (r.map (fun y => f y - g y) x).w = (r.map f x).w - (r.map g x).w := by
  let L := ContinuousLinearMap.fst ℝ F F - ContinuousLinearMap.snd ℝ F F
  change (r.map (fun y => L (f y, g y)) x).w = _
  rw [map_post (hf.prodMk hg), Rect.map_prod hf hg]
  rfl

end Rect

open SmoothBranching.Rig.Probe.Dot

/-- Hidden mixed response. -/
def Quiet (x : E) (S : Submodule ℝ E) (f : E → ℝ) : Prop :=
  Hidden S (fun r => (r.map f x).w)

namespace Quiet

variable {f g : E → ℝ}

theorem sub (hf : Quiet x S f) (hg : Quiet x S g)
    (cf : ContDiffAt ℝ 2 f x) (cg : ContDiffAt ℝ 2 g x) :
    Quiet x S (fun y => f y - g y) := by
  obtain ⟨Z, _, _, _, L, h⟩ := hf
  obtain ⟨W, _, _, _, K, k⟩ := hg
  refine ⟨Z × W, inferInstance, inferInstance, inferInstance, L.prod K, fun r hr he => ?_⟩
  dsimp only at h k ⊢
  rw [Rect.mixed_sub cf cg, h r hr (congrArg Prod.fst he), k r hr (congrArg Prod.snd he), sub_self]

theorem congr (hf : Quiet x S f) (he : g =ᶠ[𝓝 x] f) : Quiet x S g := by
  simpa only [Quiet, Rect.map_congr he]

theorem pre (L : E →L[ℝ] F) {f : F → ℝ} {T : Submodule ℝ F}
    (hf : Quiet (L x) T f) (cf : ContDiffAt ℝ 2 f (L x))
    (hS : ∀ y ∈ S, L y ∈ T) :
    Quiet x S (fun y => f (L y)) := by
  obtain ⟨Z, _, _, _, C, h⟩ := hf
  refine ⟨Z, inferInstance, inferInstance, inferInstance, C.comp L.toLinearMap, fun r hr he => ?_⟩
  dsimp only
  rw [Rect.map_pre L cf]
  exact h _ ⟨hS _ hr.1, hS _ hr.2.1, hS _ hr.2.2⟩ he

theorem post (hf : Quiet x S f) (cf : ContDiffAt ℝ 2 f x) (L : ℝ →L[ℝ] ℝ) :
    Quiet x S (fun y => L (f y)) := by
  obtain ⟨Z, _, _, _, C, h⟩ := hf
  refine ⟨Z, inferInstance, inferInstance, inferInstance, C, fun r hr he => ?_⟩
  simp only [Rect.map_post cf, Rect.push]
  exact (congrArg L (h r hr he)).trans L.map_zero

theorem of_stationary (h : Stationary f x) : Quiet x S f := by
  let A := fderiv ℝ (fderiv ℝ f) x
  refine ⟨A.range, inferInstance, inferInstance, h.2, A.toLinearMap.rangeRestrict,
    fun r _ he => ?_⟩
  have e : A r.u = 0 := congrArg Subtype.val he
  simp [Rect.map, A, h.1, e]

/-- The mixed response on supports depends bilinearly on the two first legs,
with finite rank. -/
theorem factor (hf : Quiet x S f) :
    ∃ (B : E →L[ℝ] E →L[ℝ] ℝ) (rank : ℕ) (C : E →ₗ[ℝ] (Fin rank → ℝ)),
      (∀ u ∈ S, C u = 0 → ∀ v ∈ S, B u v = 0) ∧
      ∀ r : Rect E, r.In S → (r.map f x).w = B r.u r.v := by
  obtain ⟨n, C, h⟩ := Hidden.finite hf
  refine ⟨fderiv ℝ (fderiv ℝ f) x, n, C, ?_, ?_⟩
  · intro u hu hz v hv
    simpa [Rect.map] using h ⟨u, v, 0⟩ ⟨hu, hv, S.zero_mem⟩ hz
  · intro r hr
    have e := h (.pure r.w) ⟨S.zero_mem, S.zero_mem, hr.2.2⟩ C.map_zero
    simp [Rect.map, Rect.pure] at e
    simp [Rect.map, e]

end Quiet

theorem separate_dot [FiniteDimensional ℝ F] {f : E → ℝ} {O : E → F} {y : F}
    (cf : ContDiffAt ℝ 2 f x) (co : ContDiffAt ℝ 2 O x)
    (fail : ¬ ∃ D : Dot x, D.In S ∧ D.on f = 0 ∧ D.on O = y) :
    ∃ (L : F →L[ℝ] ℝ) (c : ℝ →L[ℝ] ℝ), L y ≠ 0 ∧
      Quiet x S (fun a => L (O a) + c (f a)) := by
  by_contra no
  obtain ⟨D, hD, e⟩ := exists_dot (x := x) (S := S) (f := fun a => (O a, f a)) (y := (y, 0)) (by
    intro l hl
    by_contra h
    apply no
    let L := l.comp (.inl ℝ F ℝ)
    let c := l.comp (.inr ℝ F ℝ)
    refine ⟨L, c, h, ?_⟩
    have e : (fun a => L (O a) + c (f a)) = fun a => l (O a, f a) := by
      ext
      change l (_, 0) + l (0, _) = _
      rw [← map_add]; simp
    rw [e]
    simpa only [Quiet, Rect.map_post (co.prodMk cf), Rect.push])
  rw [D.prodMk co cf] at e
  exact fail ⟨D, hD, congrArg Prod.snd e, congrArg Prod.fst e⟩

/-- The obstruction identity. `O`: outputs; `y`: desired response;
`S`: supported variations; `R`: residual. The output covector `L` sees only a
finite-rank pairing `B` plus terms controlled by the first and mixed responses
of the residual. -/
structure Obstruction (O : E → F) (y : F) (x : E) (S : Submodule ℝ E)
  (R : E → G) where
  L : F →L[ℝ] ℝ
  sees : L y ≠ 0
  D : G →L[ℝ] ℝ
  H : E × G →L[ℝ] E × G →L[ℝ] ℝ
  B : E →L[ℝ] E →L[ℝ] ℝ
  rank : ℕ
  C : E →ₗ[ℝ] (Fin rank → ℝ)
  ker : ∀ u ∈ S, C u = 0 → ∀ v ∈ S, B u v = 0
  eqn (r : Rect E) (hr : r.In S) :
    let z := r.map R x
    L (r.map O x).w = B r.u r.v + D z.w +
      (H (r.u, z.u) (r.v, z.v) - H (r.u, 0) (r.v, 0))

theorem Obstruction.of_quiet {O : E → F} {y : F} {R : E → G}
    (co : ContDiffAt ℝ 2 O x) (cr : ContDiffAt ℝ 2 R x) (rz : R x = 0)
    (L : F →L[ℝ] ℝ) (ly : L y ≠ 0)
    {Q : E × G → ℝ} (cq : ContDiffAt ℝ 2 Q (x, 0))
    (h : Quiet x S (fun a => L (O a) - (Q (a, R a) - Q (a, 0)))) :
    Nonempty (Obstruction O y x S R) := by
  obtain ⟨B, rank, C, ker, fac⟩ := h.factor
  let d := fderiv ℝ Q (x, 0)
  refine ⟨⟨L, ly, d.comp (.inr ℝ E G), fderiv ℝ (fderiv ℝ Q) (x, 0), B, rank, C, ker, ?_⟩⟩
  intro r hr z
  have e := fac r hr
  have pair : ContDiffAt ℝ 2 (fun a => (a, R a)) x := contDiffAt_id.prodMk cr
  have pair0 : ContDiffAt ℝ 2 (fun a => (a, (0 : G))) x :=
    contDiffAt_id.prodMk contDiffAt_const
  have cq' : ContDiffAt ℝ 2 Q (x, R x) := by rwa [rz]
  have q := cq'.comp (f := fun a => (a, R a)) x pair
  have q0 := cq.comp (f := fun a => (a, (0 : G))) x pair0
  have lo := L.contDiff.contDiffAt.comp x co
  unfold Function.comp at q q0 lo
  rw [Rect.mixed_sub lo (q.sub q0), Rect.map_post co, Rect.mixed_sub q q0,
    Rect.map_comp pair cq', Rect.map_comp pair0 cq,
    Rect.map_prod (f := fun y => y) contDiffAt_id cr,
      Rect.map_prod (f := fun y => y) contDiffAt_id contDiffAt_const,
    Rect.map_id, Rect.map_const, rz] at e
  let H := fderiv ℝ (fderiv ℝ Q) (x, 0)
  change L (r.map O x).w -
    ((H (r.u, z.u) (r.v, z.v) + d (r.w, z.w)) - (H (r.u, 0) (r.v, 0) + d (r.w, 0))) = _ at e
  change _ = _ + d (0, z.w) + (H _ _ - H _ _)
  have eq : d (r.w, z.w) = d (r.w, 0) + d (0, z.w) := by rw [← map_add]; simp
  rw [eq] at e
  rw [← e]
  abel

end

/-! ## Application to retraction -/

abbrev ceiling (n : ℕ) := n + toll + 2
abbrev charge (n : ℕ) := n + toll - 2

variable {α : ℝ} {p n : ℕ}

abbrev restrict : Cell p (ceiling n) →L[ℝ] Cell p n :=
  Cyc.lower (Nat.le_trans (Nat.le_add_right _ toll) (Nat.le_add_right _ 2))

theorem CanProbe.obstruction {m : Cell p (ceiling n)} {F : Cell p n → ℝ}
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {O : Cell p n → Y} {y : Y} {Z : Set (V 4)}
    (h : CanProbe α p n F m.val)
    (co : ContDiffAt ℝ 2 O (restrict m))
    (fail : ¬ ∃ D : Dot (restrict m), D.In (away Z) ∧ D.on F = 0 ∧ D.on O = y)
    {R : Cell p (ceiling n) → Cell p (charge n)}
    (cr : ContDiffAt ℝ 2 R m) (rz : R m = 0)
    (ok : ∀ᶠ x in 𝓝 m, Cap α (grav x.val - (R x).val)) :
    Nonempty (Obstruction (O ∘ restrict) y m (away Z) R) := by
  let j := Cyc.lower (show n + toll ≤ ceiling n from Nat.le_add_right _ _) (E := EAlg.Ten ℝ)
    (p := p) (n := 4)
  let i : Cell p (ceiling n) →L[ℝ] Cell p n := restrict
  have ej x : (j x).val = x.val := Cyc.val_lower ..
  have ei x : (i x).val = x.val := Cyc.val_lower ..
  obtain ⟨cf, w, ew, P, eP, cP, hp, Δ, cΔ, zero, use⟩ := h
  have : w = j m := Cyc.val_injective (ew.trans (ej m).symm)
  subst w
  have p0 : P (j m) = i m := Cyc.val_injective (eP.trans (ei m).symm)
  rw [← ei m, Cyc.lift_val] at cf
  obtain ⟨L, c, ne, q⟩ := separate_dot cf co fail
  let Q (z : Cell p (ceiling n) × Cell p (charge n)) :=
    c (F (i z.1 + Δ (j z.1, z.2)))
  have cq : ContDiffAt ℝ 2 Q (m, 0) := by
    have d := cΔ.comp (f := fun z => (j z.1, z.2)) (m, 0)
      ((j.contDiff.comp contDiff_fst).contDiffAt.prodMk contDiffAt_snd)
    refine c.contDiff.contDiffAt.comp _ (ContDiffAt.comp _ ?_
      ((i.contDiff.comp contDiff_fst).contDiffAt.add d))
    simpa only [Function.comp_apply, zero.self_of_nhds, add_zero]
  refine Obstruction.of_quiet (co.comp _ i.contDiff.contDiffAt) cr rz L ne cq ?_
  have c₁ := (L.contDiff.contDiffAt.comp _ co).add (c.contDiff.contDiffAt.comp _ cf)
  have c₂ : ContDiffAt ℝ 2 (F ∘ P) (j m) :=
    ContDiffAt.comp _ (by rwa [p0]) cP
  have q₁ := q.pre (S := away Z) i c₁ (fun x hx => by simpa only [mem_away, ei] using hx)
  have q₂ := (Quiet.of_stationary (S := ⊤) hp).post c₂ c
  have c₃ := c.contDiff.contDiffAt.comp _ c₂
  apply (q₁.sub (q₂.pre j c₃ (by simp))
    (c₁.comp _ i.contDiff.contDiffAt) (c₃.comp _ j.contDiff.contDiffAt)).congr
  have t := (j.continuous.tendsto m).prodMk_nhds cr.continuousAt.tendsto
  rw [rz] at t
  filter_upwards [t.eventually use, ok, (j.continuous.tendsto m).eventually zero] with x he hx z
  have e : i x + Δ (j x, R x) = P (j x) := by
    apply Cyc.val_injective
    simpa only [Cyc.val_add, ei, ej] using (he (by simpa only [ej] using hx)).symm
  simp only [Q, e, z, add_zero, Function.comp_apply, sub_sub_eq_add_sub]
  rfl

/-! ## Gravity on cells -/

open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
open SmoothBranching.EAlg SmoothBranching.WJ

sb_fix_matrix

variable {x : V 4}

section
variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a : A} {f : A → V 4 → E} {j : ℕ}

theorem joint_pd (h : ContDiffAt ℝ (j + 1 : ℕ) (Function.uncurry f) (a, x))
    (i : Fin 4) :
    ContDiffAt ℝ j (fun z => pd i (f z.1) z.2) (a, x) := by
  have d := ContDiffAt.fderiv (m := j) (f := fun z : A × V 4 => f z.1)
    (h.comp ((a, x), x) (contDiffAt_fst.fst.prodMk contDiffAt_snd))
    contDiffAt_snd (by simp)
  exact d.clm_apply contDiffAt_const

theorem joint_rj2 (h : ContDiffAt ℝ (j + 2 : ℕ) (Function.uncurry f) (a, x))
    (hx : x ≠ 0) :
    ContDiffAt ℝ j (fun z => rj2 (f z.1) z.2) (a, x) := by
  have hg : ContDiffAt ℝ j (fun z => grad (f z.1) z.2) (a, x) :=
    contDiffAt_pi.mpr fun i => (joint_pd h i).of_le (by exact_mod_cast Nat.le_succ _)
  have he : ContDiffAt ℝ j (fun z => hess (f z.1) z.2) (a, x) :=
    contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun k =>
      joint_pd (f := fun a => pd k (f a)) (joint_pd h k) i
  have cr : ContDiffAt ℝ j (fun z => rad z.2) (a, x) :=
    (contDiffAt_rad hx).comp (f := Prod.snd) (a, x) contDiffAt_snd
  have c := h.of_le (show (j : ℕ∞ω) ≤ _ by exact_mod_cast Nat.le_add_right _ _)
  exact (c.prodMk (cr.smul hg)).prodMk ((cr.pow 2).smul he)

end

theorem ceiling_charge : charge n + 4 ≤ ceiling n := by
  have : 2 ≤ toll := le_trans (by decide) (min_loss 4)
  unfold charge ceiling; omega

theorem cell_joint_jet (m : Cell p (ceiling n)) (hx : x ≠ 0) :
    ContDiffAt ℝ (charge n + 2 : ℕ) (fun z => rj2 z.1.val z.2) (m, x) :=
  joint_rj2 (f := Cyc.val) ((m.joint hx).of_le (by exact_mod_cast ceiling_charge)) hx

/-- Jet map at a point. -/
def cellJet (hx : x ≠ 0) : Cell p (ceiling n) →L[ℝ] Jet2 (Ten ℝ) where
  toFun m := rj2 m.val x
  map_add' := by
    have c : (2 : ℕ∞ω) ≤ (ceiling n : ℕ) := by
      exact_mod_cast Nat.le_add_left 2 (n + toll)
    intro m k
    rw [Cyc.val_add, rj2_linear.add (m.isCd.of_le c) (k.isCd.of_le c)]; rfl
  map_smul' := by intro r m; rw [Cyc.val_smul, rj2_linear.smul]; rfl
  cont := continuous_iff_continuousAt.mpr fun m =>
    (cell_joint_jet m hx).continuousAt.comp (f := fun a => (a, x))
      (continuousAt_id.prodMk continuousAt_const)

def equation (m : Cell p (ceiling n)) : Cell p (charge n) :=
  Cyc.lift _ _ (grav m.val)

variable {m : Cell p (ceiling n)}

namespace equation

theorem grav_point (g : Tensor) (hx : x ≠ 0) : grav g x = ein 0 (rj2 g x) := by
  simp [grav, puncture, hx]

private theorem joint (h : Good m.val) (x : V 4) (hx : x ≠ 0) :
    ContDiffAt ℝ (charge n + 2 : ℕ) (fun z => grav z.1.val z.2) (m, x) := by
  apply (ein_cd (lam := fun _ => 0) contDiffAt_const (cell_joint_jet m hx)
    (det_ne_of_good h hx)).congr_of_eventuallyEq
  exact (continuousAt_snd.eventually_ne hx).mono fun _ hx => grav_point _ hx

private theorem echo (m : Cell p (ceiling n)) :
    Echo p (grav m.val) ∧ grav m.val 0 = 0 := by
  refine ⟨?_, by simp⟩
  have e := (loops_field _).mpr m.echo
  rw [← loops_field]
  unfold Loops scroll at *
  rw [← grav_dilate (by positivity), e]

theorem cd (hp : 0 < p) (h : Good m.val) : ContDiffAt ℝ 2 equation m :=
  Cyc.cd_lift (j := 2) hp (.of_forall echo) (joint h)

theorem val (hp : 0 < p) (h : Good m.val) :
    ∀ᶠ g in 𝓝 m, (equation g).val = grav g.val :=
  Cyc.val_lift_eventually hp (.of_forall echo)
    fun x hx => (joint h x hx).of_le (by exact_mod_cast Nat.le_add_right _ 2)

theorem point (hp : 0 < p) (h : Good m.val) (r : Rect (Cell p (ceiling n))) (hx : x ≠ 0) :
    (r.map equation m).push (Cyc.eval x) =
      (r.push (cellJet hx)).map (ein 0) (cellJet hx m) := by
  have cj : ContDiffAt ℝ 2 (ein 0) (cellJet hx m) :=
    ein_cd (lam := fun _ => 0)
      (g := fun y => y) contDiffAt_const contDiffAt_id (det_ne_of_good h hx)
  rw [← Rect.map_post (cd hp h), ← Rect.map_pre (Stabilization.Branching.Rig.Probe.cellJet hx) cj]
  apply Rect.map_congr
  filter_upwards [val hp h] with g e
  rw [Cyc.eval_apply, e, grav_point _ hx]
  rfl

end equation

/-- The pointwise formula as a field rectangle. -/
theorem equation.rect (hp : 0 < p) (h : Good m.val) (r : Rect (Cell p (ceiling n))) :
    let s := r.map equation m
    s.u.val = gravLin m.val r.u.val ∧ s.v.val = gravLin m.val r.v.val ∧
      s.w.val = gravHess m.val r.u.val r.v.val + gravLin m.val r.w.val := by
  intro s
  have e (x : V 4) (hx : x ≠ 0) := point hp h r hx
  refine ⟨?_, ?_, ?_⟩
  all_goals
    funext x
    by_cases hx : x = 0
    · subst x; simp [gravHess]
    simp [gravHess, gravLin, puncture, hx]
    rw [← Cyc.eval_apply]
  · exact congrArg Rect.u (e x hx)
  · exact congrArg Rect.v (e x hx)
  · exact congrArg Rect.w (e x hx)

/-! ## Extending the residual -/

/-- Charge bound on vacuum region. -/
def Resid (n : ℕ) (α B : ℝ) (f : Fabric) :=
  ∀ x ∈ region α, cnorm (charge n) f x ≤ B

local notation "CG" => Cell p (charge n)

structure Clamp (n p : ℕ) (α : ℝ) where
  k : Cell p (charge n) →L[ℝ] Cell p (charge n)
  C : ℝ
  nonneg : 0 ≤ C
  cap (u) : Cap α (u.val - (k u).val)
  annihilates (u) : Cap α u.val → k u = 0
  bound {u B} : 0 ≤ B → Resid n α B u.val → ‖k u‖ ≤ C * B

lemma clamp (hp : 0 < p) (ha : IsCut α) : Nonempty (Clamp n p α) := by
  rcases ha with ha|ha
  swap
  · refine ⟨ContinuousLinearMap.id ℝ _, 1, zero_le_one, fun u => ?_, fun u t => ?_, ?_⟩
    · rw [ContinuousLinearMap.id_apply, sub_self]; exact .zero
    · apply Cyc.val_injective
      rw [Cyc.val_zero]
      exact t.eq_zero_full ha u.isCd.at_zero
    · intro u B b r
      rw [ContinuousLinearMap.id_apply, one_mul, Cyc.norm_le]
      exact ⟨u.isCd, b, fun hx => r _ ⟨hx, lat_lt_full ha hx⟩⟩
  obtain ⟨C, c, h⟩ := extend_bound (E := Ten ℝ) ha (le_refl (charge n))
  let f (u : CG) : CG := Cyc.lift _ _ (extend α (charge n) u.val)
  have val (u : CG) : (f u).val = extend α (charge n) u.val := by
    apply Cyc.val_lift hp _ (isCd_extend ha le_rfl u.isCd)
    rw [← loops_field]
    exact ((loops_field _).mpr u.echo).extended
  let l : CG →ₗ[ℝ] CG :=
    { toFun := f
      map_add' := by intros; apply Cyc.val_injective; simp [val]
      map_smul' := by intros; apply Cyc.val_injective; simp [val] }
  have bd {u : CG} {B} (b : 0 ≤ B) (r : Resid n α B u.val) : ‖f u‖ ≤ C * B := by
    rw [Cyc.norm_le, val]
    exact h _ u.isCd _ b r
  refine ⟨l.mkContinuous C (fun u => bd (norm_nonneg _) (fun _ t => u.ball.bound t.1)), C, c,
    fun u => ?_, fun u t => ?_, bd⟩
  · change Cap α (u.val - (f u).val)
    rw [val]; exact cap_sub_extend _ ha.2
  · change f u = 0
    apply Cyc.val_injective
    rw [val, Cyc.val_zero, extend_zero_iff ha u.isCd]; exact t

namespace Gaussian

abbrev ceilingCell (n : ℕ) (s : Scene) (f : Fabric) : Cell s.p (ceiling n) := Cyc.lift _ _ f

def Local (n : ℕ) (s : Scene) (f : Fabric) :=
  (ceilingCell n s f).val = f ∧ ceilingCell n s f ∈ away s.Z

structure QuietInput (n : ℕ) (s : Scene) (A B : ℝ) (f : Fabric) : Prop where
  loc : Local n s f
  size : ‖ceilingCell n s f‖ ≤ A
  resid : Resid n s.α B (gravLin s.g f)

def Light (n : ℕ) (s : Scene) (A B : ℝ) (u : CField) :=
  QuietInput n s A B (red u) ∧ QuietInput n s A B (blue u)

def Filled (n : ℕ) (s : Scene) (B : ℝ) (u v w : CField) :=
  Local n s (red w) ∧ Resid n s.α B (red (mixed s.g u v w))

abbrev cell (n : ℕ) (s : Scene) (f : Fabric) : Cell s.p n :=
  restrict (ceilingCell n s f)

lemma cell_val {s : Scene} {f : Fabric} (h : Local n s f) : (cell n s f).val = f :=
  (Cyc.val_lower ..).trans h.1

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

section
variable (n : ℕ) (s : Scene) (O : Fabric → Y)

def reading : Cell s.p n → Y := O ∘ Cyc.val

def strike (f : Fabric) : Y :=
  fderiv ℝ (reading n s O) (cell n s s.g) (cell n s f)

def response (u v w : CField) : Y :=
  (Rect.map ⟨cell n s (red u), cell n s (red v), cell n s (red w)⟩
    (reading n s O) (cell n s s.g)).w -
  (Rect.map ⟨cell n s (blue u), cell n s (blue v), 0⟩
    (reading n s O) (cell n s s.g)).w
end

/-- Real score matrix is singular: left kernel for a list of rows vs all columns.
Indexing on ℕ for convenience with varying matrix size. -/
def Deficient (n : ℕ) (s : Scene) (d : ℕ) (score : CField → CField → ℝ) :=
  ∀ u : ℕ → CField, (∀ i < d, Local n s (red (u i)) ∧ Local n s (blue (u i))) →
    ∃ c : Fin d → ℝ, c ≠ 0 ∧ ∀ v,
      Local n s (red v) → Local n s (blue v) →
        ∑ i : Fin d, c i * score (u i) v = 0

structure Detector (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  L : Y →L[ℝ] ℝ
  score : CField → CField → ℝ
  K : ℝ
  d : ℕ

/-- Certifies an observation hidden modulo finite-rank and tiny errors. -/
structure Blind (n : ℕ) (s : Scene) (O : Fabric → Y) (y : Y) (d : Detector Y) : Prop where
  sees : d.L y ≠ 0
  pos : 0 < d.d
  rank : Deficient n s d.d d.score
  first {f B} : 0 ≤ B → Local n s f → Resid n s.α B (gravLin s.g f) →
    |d.L (strike n s O f)| ≤ d.K * B
  mixed {A B u v w} : 1 ≤ A → B ∈ Set.Icc 0 1 →
    Light n s A B u → Light n s A B v → Filled n s B u v w →
    |d.L (response n s O u v w) - d.score u v| ≤ d.K * B * A

/-! ## Making the detector -/

def value {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (H : E × F →L[ℝ] E × F →L[ℝ] ℝ)
    (x y : E) (u v : F) :=
  H (x, u) (y, v) - H (x, 0) (y, 0)

lemma value_bound {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (H : E × F →L[ℝ] E × F →L[ℝ] ℝ)
    {x y : E} {u v : F} {A B C : ℝ} (a : 1 ≤ A) (b : B ∈ Set.Icc 0 1) (c : 0 ≤ C)
    (hx : ‖x‖ ≤ A) (hy : ‖y‖ ≤ A) (hu : ‖u‖ ≤ C * B) (hv : ‖v‖ ≤ C * B) :
    |value H x y u v| ≤ ‖H‖ * C * (2 + C) * B * A := by
  have k : value H x y u v = H (0, u) (y, v) + H (x, 0) (0, v) := by
    rw [value, show (x, u) = (0, u) + (x, 0) by simp, map_add, add_apply,
      add_sub_assoc, ← map_sub]
    simp
  have b₀ := b.1
  have a₀ : 0 ≤ A := by positivity
  rw [k]
  refine (abs_add_le ..).trans ((add_le_add (H.le_opNorm₂ _ _) (H.le_opNorm₂ _ _)).trans ?_)
  have j : ‖(y, v)‖ ≤ (1 + C) * A := by
    rw [Prod.norm_def, add_mul, one_mul]
    exact max_le (hy.trans (le_add_of_nonneg_right (by positivity)))
      (hv.trans ((mul_le_mul_of_nonneg_left (b.2.trans a) c).trans (le_add_of_nonneg_left a₀)))
  rw [show ‖(x, (0 : F))‖ = ‖x‖ by simp [Prod.norm_def], show ‖((0 : E), u)‖ =
    ‖u‖ by simp [Prod.norm_def], show ‖((0 : E), v)‖ = ‖v‖ by simp [Prod.norm_def]]
  calc
    _ ≤ ‖H‖ * (C * B) * ((1 + C) * A) + ‖H‖ * A * (C * B) := by gcongr
    _ = _ := by ring

variable {s : Scene} {O : Fabric → Y} {y : Y}

local notation "base" => ceilingCell n s s.g

/-- Setup for observations at a sufficiently smooth base. -/
structure Prepared (n : ℕ) (s : Scene) : Prop where
  period : 0 < s.p
  alpha : IsCut s.α
  good : Good s.g
  vacuum : Cap s.α (grav s.g)
  full : (ceilingCell n s s.g).val = s.g

abbrev Block (s : Scene) (O : Fabric → Y) (y : Y) (k : Clamp n s.p s.α) :=
  Obstruction (reading n s O ∘ restrict) y (ceilingCell n s s.g) (away s.Z) (k.k ∘ equation)

namespace Block

variable {k : Clamp n s.p s.α} (o : Block s O y k)
local notation "U" => ceilingCell n s

def detector : Detector Y where
  L := o.L
  score u v := o.B (U (red u)) (U (red v)) - o.B (U (blue u)) (U (blue v))
  K := ‖o.D‖ * k.C + 2 * (‖o.H‖ * k.C * (2 + k.C))
  d := o.rank + o.rank + 1

lemma deficient : Deficient n s (detector o).d (detector o).score := by
  intro u hu
  let v (i : Fin (detector o).d) := (o.C (U (red (u i))), o.C (U (blue (u i))))
  have m : ¬LinearIndependent ℝ v := by
    intro h
    have m := h.fintype_card_le_finrank
    rw [Fintype.card_fin] at m
    simp [detector] at m
  obtain ⟨c, g, i, h⟩ := Fintype.not_linearIndependent_iff.mp m
  refine ⟨c, by rintro rfl; exact h rfl, fun z hz hz' => ?_⟩
  have q (f : CField → Fabric) (r : ∀ i < (detector o).d, Local n s (f (u i)))
    (t : ∑ i, c i • o.C (U (f (u i))) = 0) (p : Local n s (f z)) :
    ∑ i, c i * o.B (U (f (u i))) (U (f z)) = 0 := by
    have h := o.ker (∑ i, c i • U (f (u i)))
      ((away _).sum_mem fun i _ => (away _).smul_mem _ (r i i.isLt).2)
      (by simpa using t) _ p.2
    simpa [sum_apply] using h
  change ∑ i, c i * (o.B (U (red (u i))) _ - o.B (U (blue (u i))) _) = 0
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [q red (fun i j => (hu i j).1) _ hz, q blue (fun i j => (hu i j).2) _ hz', sub_self]
  · simpa [v, Prod.snd_sum] using congrArg Prod.snd g
  · simpa [v, Prod.fst_sum] using congrArg Prod.fst g

local notation "ec" => Cell s.p (ceiling n)

variable (pr : Prepared n s)
  (cd : ContDiffAt ℝ 2 (reading n s O) (cell n s s.g))
include pr

lemma eq_rect (r : Rect ec) :
    let z := r.map equation base
    z.u.val = gravLin s.g r.u.val ∧ z.v.val = gravLin s.g r.v.val ∧
      z.w.val = gravHess s.g r.u.val r.v.val + gravLin s.g r.w.val := by
  simpa only [pr.full] using equation.rect (m := base) pr.period (by rw [pr.full]; exact pr.good) r

include cd

lemma identity (r : Rect ec) (m : r.In (away s.Z)) :
    let z := r.map equation base
    o.L ((r.push restrict).map (reading n s O) (cell n s s.g)).w =
      o.B r.u r.v + o.D (k.k z.w) + value o.H r.u r.v (k.k z.u) (k.k z.v) := by
  have e := o.eqn r m
  have c := equation.cd (m := base) pr.period (by rw [pr.full]; exact pr.good)
  unfold Function.comp at e
  rw [Rect.map_post c, Rect.map_pre _ cd] at e
  exact e

lemma small {f B} (b : 0 ≤ B) (l : Local n s f)
    (r : Resid n s.α B (gravLin s.g f)) :
    |o.L (strike n s O f)| ≤ (detector o).K * B := by
  let d := fderiv ℝ equation base (U f)
  have z : d.val = gravLin s.g f := by
    simpa [Rect.map, l.1, d] using (eq_rect pr ⟨U f, 0, 0⟩).1
  have h := k.bound (u := d) b (by rwa [z])
  have e : o.L (strike n s O f) = o.D (k.k d) := by
    simpa [Rect.map, Rect.push, value, strike, d, cell] using
      identity o pr cd ⟨0, 0, U f⟩ ⟨(away _).zero_mem, (away _).zero_mem, l.2⟩
  rw [e]
  have c := k.nonneg
  apply (o.D.le_opNorm _).trans
  calc
    _ ≤ ‖o.D‖ * (k.C * B) := by gcongr
    _ ≤ (detector o).K * B := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) b

omit cd in
lemma rect_err {f g : Fabric} {A B} (a : 1 ≤ A) (b : B ∈ Set.Icc 0 1)
    (l : QuietInput n s A B f) (m : QuietInput n s A B g) (w : ec) :
    let z := Rect.map ⟨U f, U g, w⟩ equation base
    |value o.H (U f) (U g) (k.k z.u) (k.k z.v)| ≤ ‖o.H‖ * k.C * (2 + k.C) * B * A := by
  intro z
  obtain ⟨p, q, _⟩ := eq_rect pr ⟨U f, U g, w⟩
  simp only [l.loc.1, m.loc.1] at p q
  exact value_bound _ a b k.nonneg l.size m.size
    (k.bound b.1 (p.symm ▸ l.resid)) (k.bound b.1 (q.symm ▸ m.resid))

lemma blind : Blind n s O y (detector o) := by
  refine ⟨o.sees, Nat.zero_lt_succ _, deficient o, small o pr cd, ?_⟩
  intro A B u v w a b l m k'
  let r : Rect ec := ⟨U (red u), U (red v), U (red w)⟩
  let t : Rect ec := ⟨U (blue u), U (blue v), 0⟩
  let z (r : Rect ec) := r.map equation base
  let err (r : Rect ec) := value o.H r.u r.v (k.k (z r).u) (k.k (z r).v)
  let d := (z r).w - (z t).w
  have eq : d.val = red (mixed s.g u v w) := by
    rw [show d.val = (z r).w.val - (z t).w.val from Cyc.val_sub ..,
      (eq_rect pr r).2.2, (eq_rect pr t).2.2]
    simp only [r, t, l.1.loc.1, l.2.loc.1, m.1.loc.1, m.2.loc.1, k'.1.1, Cyc.val_zero,
      (gravLin_linear _).zero, add_zero]
    rw [add_sub_right_comm]
    rfl
  have e : o.detector.L (response n s O u v w) - o.detector.score u v =
    o.D (k.k d) + err r - err t := by
    let F (r : Rect ec) := ((r.push restrict).map (reading n s O) (cell n s s.g)).w
    have i : response n s O u v w = F r - F t := by
      simp [response, F, r, t, Rect.push, cell]
    change o.L (response ..) - (o.B r.u r.v - o.B t.u t.v) = _
    unfold d
    rw [i, map_sub, map_sub, map_sub, identity o pr cd r ⟨l.1.loc.2, m.1.loc.2, k'.1.2⟩,
      identity o pr cd t ⟨l.2.loc.2, m.2.loc.2, (away _).zero_mem⟩]
    abel
  have j : |o.D (k.k d)| ≤ ‖o.D‖ * k.C * B * A := by
    have h := k.bound (u := d) b.1 (by rw [eq]; exact k'.2)
    apply (o.D.le_opNorm _).trans
    have c := k.nonneg
    have b₀ := b.1
    apply le_trans _ (le_mul_of_one_le_right (by positivity) a)
    rw [mul_assoc]; gcongr
  rw [e]
  exact (abs_sub _ _).trans ((add_le_add ((abs_add_le ..).trans (add_le_add j
    (rect_err o pr a b l.1 m.1 (U (red w)))) ) (rect_err o pr a b l.2 m.2 0)).trans
    (le_of_eq (by simp only [detector]; ring)))

end Block

namespace Prepared

variable (pr : Prepared n s)
include pr

lemma val : (cell n s s.g).val = s.g := (Cyc.val_lower ..).trans pr.full

/-- If a symbolic differentiation rule fails, the observation has a detector. -/
lemma blind [FiniteDimensional ℝ Y] {F : Cell s.p n → ℝ}
    (can : CanProbe s.α s.p n F s.g)
    (cd : ContDiffAt ℝ 2 (reading n s O) (cell n s s.g))
    (fail : ¬∃ D : Dot (cell n s s.g), D.In (away s.Z) ∧ D.on F = 0 ∧ D.on (reading n s O) = y) :
    ∃ d, Blind n s O y d := by
  obtain ⟨k⟩ := clamp (n := n) pr.period pr.alpha
  have g : Good (base).val := by rw [pr.full]; exact pr.good
  have v := equation.val pr.period g
  have t : Nonempty (Block s O y k) := by
    apply CanProbe.obstruction (m := base) (by rwa [pr.full]) cd fail
    · exact k.k.contDiff.contDiffAt.comp _ (equation.cd pr.period g)
    · exact k.annihilates _ (by rw [v.self_of_nhds, pr.full]; exact pr.vacuum)
    · filter_upwards [v] with x e
      rw [← e]; exact k.cap _
  obtain ⟨o⟩ := t
  exact ⟨Block.detector o, Block.blind o pr cd⟩

end Prepared

end Gaussian
end

namespace Gaussian
open scoped SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Probe
open SmoothBranching.Ultra SmoothBranching.Cyl SmoothBranching.EAlg SmoothBranching.Render SmoothBranching.Rig.Zoom Filter
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-! ## Testing on the recordings -/

lemma cnorm_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n}
    (k : ℕ) (f : V n → E) (x : V n) :
    cnorm k f x = jnorm k (fun y => f (x + rad x • y)) 0 := by
  have e : (fun y => f (x + rad x • y)) = (fun y => f (rad x • (dir x + y))) := by
    funext; rw [smul_add, rad_smul_dir]
  rw [e, cnorm]
  simp only [jnorm, jnormWithin, iteratedFDerivWithin_univ,
    iteratedFDeriv_comp_add_left (f := fun y => f (rad x • y)), add_zero]

section
variable [Zoom] [Depth] [Early] [Slow] {n : ℕ} {s : Hy Scene}

def price (n : ℕ) : Hy ℝ := (r * r ^ (ceiling n))⁻¹

structure Usable (s : Hy Scene) (u : Hy CField) : Prop extends Played s.p u where
  period : Ev (0 < s.p)
  hush : Ev (∀ z ∈ s.Z, u =ᶠ[𝓝 z] 0)

lemma Usable.project {u : Hy CField} (h : Usable s u) (L : Ten ℂ →L[ℝ] Ten ℝ) (n : ℕ) :
    Ev (Local n s (L ∘ u) ∧ ‖ceilingCell n s (L ∘ u)‖ ≤ price n) := by
  have pospow : Ev (0 < r ^ (ceiling n)) := pitch.1.mono fun k => pow_pos k _
  have m : Ev (∀ x ∈ X, cnorm (ceiling n) (L ∘ u) x ≤ price n) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    unfold price
    simp_rw [cnorm_eq]
    have k : Grade r 1 (L ∘ u) x := (h.jet hx).map L
    ugrow [(k.larger (.r_small hx) (ceiling n)).bound, pitch, pospow]
  filter_upwards [h.period, h.echo, h.hush, h.cd (ceiling n), m,
    show Ev (0 ≤ price n) from by unfold price; ugrow [pitch, pospow]] with _ p e k c b pos
  have cd : IsCd (ceiling n) (L ∘ u) := c.post L.map_zero fun _ _ => L.contDiff.contDiffAt
  have val : (ceilingCell n s (L ∘ u)).val = L ∘ u :=
    Cyc.val_lift p (fun x => congrArg L (e x)) cd
  rw [Local, mem_away, Cyc.norm_le, val]
  refine ⟨⟨rfl, fun z hz => ?_⟩, cd, pos, b _⟩
  filter_upwards [k z hz] with y hy using (congrArg L hy).trans L.map_zero

lemma resid {f : Hy Fabric} (h : ∀ x : Hy (V 4), Ev (x ∈ region s.α) → TinyJet f x)
    (n m : ℕ) : Ev (Resid n s.α (r ^ m) f) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun k => ?_
  simp_rw [cnorm_eq]
  have t := (h x k (m + 1) (Probe.charge n)).bound
  simp only [one_mul, pow_succ] at t
  ugrow [t, pitch, show Ev (0 < r ^ m) from pitch.1.mono fun k => pow_pos k _]

def concert (s : Scene) (a : Recording) := replay s.p a.u

variable [Flight.TrailTheory] {v w : Hy Voice} {a b : Hy Recording} {c : Hy Chord}

lemma Tape.usable (h : Tape s v a) : Usable s (concert s a) :=
  ⟨h.single.toPlayed, h.period, h.hush⟩

lemma Tape.light (h : Tape s v a) (n m : ℕ) : Ev (Light n s (price n) (r ^ m) (concert s a)) := by
  have t {x : Hy (V 4)} (k : Ev (x ∈ region s.α)) : TinyJet (gravC s.g (concert s a)) x :=
    h.single.residual k
  have l := resid (s := s) (f := gravLin s.g (red (concert s a)))
    (fun _ k => (t k).map realPart) n m
  have b := resid (s := s) (f := gravLin s.g (blue (concert s a)))
    (fun _ k => (t k).map imagPart) n m
  filter_upwards [h.usable.project realPart n, h.usable.project imagPart n,
    l, b] with _ r i l b using
    ⟨⟨r.1, r.2, l⟩, i.1, i.2, b⟩

lemma Duet.usable (h : Duet s v w a b c) : Usable s c.w :=
  ⟨h.periodic.toPlayed, h.left.period, h.hush⟩

lemma Duet.filled (h : Duet s v w a b c) (n m : ℕ) :
    Ev (Filled n s (r ^ m) (concert s a) (concert s b) c.w) :=
  ev_and.mpr ⟨(h.usable.project realPart n).left,
    resid (fun _ k => (h.periodic.residual k).map realPart) n m⟩

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {O : Hy (Fabric → Y)} {y : Hy Y} {d : Hy (Detector Y)}

structure Hidden (n : ℕ) (s : Hy Scene) (O : Hy (Fabric → Y)) (y : Hy Y)
  (d : Hy (Detector Y)) : Prop where
  std : Std 2 d
  blind : Ev (Blind n s O y d)

namespace Hidden

variable (h : Hidden n s O y d)
include h

omit [Depth] [Slow] [Flight.TrailTheory] in
lemma cost : d.K ≲[subp] 1 := cheap (h.std.map Detector.K)

lemma strike_tiny (l : Tape s v a) (m : ℕ) :
    d.L (strike n s O (red (concert s a))) ≲[subp] r ^ m := by
  have e : Ev (|d.L (strike n s O (red (concert s a)))| ≤ d.K * r ^ m) := by
    filter_upwards [h.blind, l.light n m, pitch.1] with _ h l k using
      h.first (pow_nonneg k.le m) l.1.loc l.1.resid
  ugrow [e, h.cost]

def signal (n : ℕ) (s : Scene) (O : Fabric → Y) (d : Detector Y)
    (a b : Recording) (c : Chord) :=
  d.L (response n s O (concert s a) (concert s b) c.w)

lemma approximate (k : Duet s v w a b c) (m : ℕ) :
    signal n s O d a b c - d.score (concert s a) (concert s b) ≲[subp] r ^ m := by
  let j := m + ceiling n + 1
  have e : Ev (|signal n s O d a b c - d.score (concert s a) (concert s b)| ≤
    d.K * r ^ j * price n) := by
    filter_upwards [h.blind, k.left.light n j, k.right.light n j, k.filled n j, r_pos, r_lt]
      with _ h l m f p q
    refine h.mixed ?_ ⟨pow_nonneg p.le _, pow_le_one₀ p.le q.le⟩ l m f
    exact (one_le_inv₀ (mul_pos p (pow_pos p _))).mpr
      ((mul_le_of_le_one_left (pow_nonneg p.le _) q.le).trans (pow_le_one₀ p.le q.le))
  simp only [j, pow_succ, pow_add, price] at e
  ugrow [e, h.cost]

omit [Zoom] [Depth] [Early] [Slow] [Flight.TrailTheory] h in
private lemma independent {N : ℕ} (M : ℕ → ℕ → ℝ)
    (m : ∀ j < N, M j j ≠ 0 ∧ ∀ i < N, i ≠ j → N * |M i j| < |M j j|)
    (u : Fin N → ℝ) (k : ∀ j < N, ∑ i : Fin N, u i * M i j = 0) : u = 0 := by
  by_contra w
  obtain ⟨i, e⟩ := Function.ne_iff.mp w
  obtain ⟨j, _, t⟩ := Finset.exists_max_image Finset.univ (fun i => |u i|) ⟨i, Finset.mem_univ _⟩
  have p : 0 < |u j| := (abs_pos.mpr e).trans_le (t i (Finset.mem_univ i))
  obtain ⟨a, b⟩ := m j j.isLt
  let f (i : Fin N) := u i * M i j - if i = j then u j * M j j else 0
  have z : ∑ i, f i = -(u j * M j j) := by simp [f, Finset.sum_sub_distrib, k j j.isLt]
  have l : ↑N * |∑ i, f i| < ∑ _i : Fin N, |u j| * |M j j| := by
    apply (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) (Nat.cast_nonneg N)).trans_lt
    rw [Finset.mul_sum]
    apply Finset.sum_lt_sum_of_nonempty ⟨i, Finset.mem_univ _⟩
    intro r hr
    by_cases h : r = j
    · simpa [f, h] using mul_pos p (abs_pos.mpr a)
    simp only [f, ite_eq_right h, sub_zero, abs_mul]
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_right (t r hr) (by positivity)).trans_lt
      (mul_lt_mul_of_pos_left (b r r.isLt (fun k => h (Fin.ext k))) p)
  simp [z, abs_mul] at l

/-- A diagonal matrix of measured signals, through d.d rows/columns,
  contradicts the obstruction. -/
lemma impossible
    (l q : Hy (ℕ → Recording)) (c : Hy (ℕ → ℕ → Chord))
    (e : ∀ i j : Hy ℕ, Ev (i < d.d) → Ev (j < d.d) →
      ∃ v w : Hy Voice, Duet s v w (l i) (q j) (c i j))
    {A : Hy ℝ} (m : ℕ) (small : r ^ m ≺[subp] A)
    (diag : ∀ i : Hy ℕ, Ev (i < d.d) → A ≲[subp] signal n s O d (l i) (q i) (c i i))
    (off : ∀ i j : Hy ℕ, Ev (i < d.d) → Ev (j < d.d) → Ev (i ≠ j) →
      signal n s O d (l i) (q j) (c i j) ≺[subp] A) : False := by
  let U : Hy (ℕ → CField) := fun i => concert s (l i)
  let V : Hy (ℕ → CField) := fun i => concert s (q i)
  let M : Hy (ℕ → ℕ → ℝ) := fun i j => d.score (U i) (V j)
  have k : Ev (∀ i < d.d, Light n s (price n) (r ^ m) (U i) ∧ Light n s (price n) (r ^ m) (V i))
    := by
    refine ev_forall.mpr fun i => ev_imp.mpr fun hi => ?_
    obtain ⟨_, _, k⟩ := e i i hi hi
    exact (k.left.light n m).and (k.right.light n m)
  have t : Ev (∀ j < d.d, M j j ≠ 0 ∧ ∀ i < d.d, i ≠ j → d.d * |M i j| < |M j j|) := by
    refine ev_forall.mpr fun j => ev_imp.mpr fun hj => ?_
    have a (i : Hy ℕ) (hi : Ev (i < d.d)) :
      signal n s O d (l i) (q j) (c i j) - M i j ≲[subp] r ^ m := by
        obtain ⟨_, _, k⟩ := e i j hi hj
        exact h.approximate k m
    have b : A ≲[subp] M j j := by ugrow [a j hj, diag j hj, small]
    refine ev_and.mpr ⟨by ugrow [b, small],
      ev_forall.mpr fun i => ev_imp.mpr fun hi => ev_imp.mpr fun n => ?_⟩
    have g : ↑d.d ≲[subp] 1 := cheap (by ustd [h.std])
    ugrow [small, b, a i hi, g, off i j hi hj n]
  obtain ⟨_, k, t, l⟩ := (k.and (t.and h.blind)).exists_point
  obtain ⟨u, g, f⟩ := l.rank U fun i hi => ⟨(k i hi).1.1.loc, (k i hi).1.2.loc⟩
  exact g (independent M t u fun j hj => f _ (k j hj).2.1.loc (k j hj).2.2.loc)

end Hidden

end

/-! ## Obtaining classical thresholds -/

open Branching.Rig.Flight SmoothBranching.Rig.Flight

structure High (s : Scene) (k : ℕ) : Prop where
  reg : Render.Reg s.α s.p s.g
  cd : IsCd k s.g
  rate : s.ν ∈ Set.Ioo 0 (Flight.rate k)
  y : s.Y ⊆ X
  z : s.Z ⊆ X
  event : s.x ∈ s.Y
  inside : lat s.x < s.α

lemma High.frame {s k} (h : High s k) : FrameOK s :=
  ⟨h.reg.hp, h.reg.echo, h.reg.vac, h.y, h.z, h.event, h.inside⟩

lemma High.prep {s k} (h : High s k) {n} (t : ceiling n ≤ k) : Prepared n s :=
  ⟨h.reg.hp, h.reg.hα, h.reg.good, h.reg.vac,
    Cyc.val_lift h.reg.hp h.reg.echo (h.cd.of_le (by exact_mod_cast t))⟩

variable {Y E : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

structure Question (E Y : Type) where
  O : Scene → E → Fabric → Y
  target : Scene → E → Y
  valid : Scene → E → Prop

/-- Passes the obstruction test. -/
def Pass (q : Question E Y) (n k : ℕ) :=
  ∀ s e, High s k → q.valid s e → ∀ d, ¬ Blind n s (q.O s e) (q.target s e) d

lemma Pass.dot [FiniteDimensional ℝ Y] {q : Question E Y} {s e n k} (p : Pass q n k)
    (h : High s k) (v : q.valid s e) (t : ceiling n ≤ k)
    (m : Cell s.p n) (base : m.val = s.g) {F} (can : CanProbe s.α s.p n F m.val)
    (cd : ContDiffAt ℝ 2 (reading n s (q.O s e)) m) :
    ∃ D : Dot m, D.In (away s.Z) ∧ D.Has F 0 ∧ D.Has (reading n s (q.O s e)) (q.target s e) := by
  have c : ContDiffAt ℝ 2 F m := by simpa using can.1
  rw [base] at can
  have pr := h.prep t
  have eq := Cyc.val_injective (base.trans pr.val.symm)
  subst m
  by_contra z
  obtain ⟨d, b⟩ := pr.blind (y := q.target s e) can cd fun ⟨D, i, f, g⟩ => z ⟨D, i, ⟨c, f⟩, cd, g⟩
  exact p s e h v d b

section
variable [Zoom]

structure Lab (s : Hy Scene) : Prop where
  std : Std 2 s
  high : Ev (High s S)

namespace Lab

variable [Early] {s : Hy Scene} (h : Lab s)
include h

omit [Early] in
lemma reg : Ev (Render.Reg s.α s.p s.g) := h.high.mono High.reg

omit h in
lemma late (k : ℕ) : Ev (k ≤ S) :=
  (S_huge (fun [UIdx] => (k : ℝ)) (by ustd [])).mono fun t => Nat.cast_le.mp t.le

lemma prep (n : ℕ) : Ev (Prepared n s) :=
  (h.high.and (late _)).mono fun t => t.1.prep t.2

lemma cd (n : ℕ) : Ev (IsCd n s.g) :=
  (h.high.and (late n)).mono fun t => t.1.cd.of_le (by exact_mod_cast t.2)

lemma background : Background s.g where
  compact := by
    refine ⟨s.g '' band 0 (0 + Cyl.shift s.p), by ustd [h.std], ?_⟩
    filter_upwards [h.reg] with _ r
    refine ⟨(isCompact_band ..).image_of_continuousOn (fun x hx =>
      (r.cd.contDiffAt hx.1).continuousAt.continuousWithinAt), ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact r.good _ hx.1
    · intro x hx
      obtain ⟨i, t⟩ := exists_dy_mem_band hx 0 (Int.natCast_pos.mpr r.hp)
      exact ⟨_, t, r.echo.int_mul i x⟩
  jet {x} hx n := by
    let B : Hy ℝ := ‖Cyc.lift s.p n s.g‖
    refine ⟨?_, ?_⟩
    · filter_upwards [h.cd n, hx] with _ c m
      exact (show ContDiffAt ℝ n s.g (x + rad x • (0 : V 4)) by simpa using c.contDiffAt m).comp
        (f := fun y => x + rad x • y) _
        (contDiffAt_const.add (contDiffAt_id.const_smul _))
    simp_rw [← cnorm_eq]
    have m : Ev (0 ≤ cnorm n s.g x ∧ cnorm n s.g x ≤ B) := by
      filter_upwards [h.reg, h.cd n, hx] with _ r c m
      refine ⟨cnorm_nonneg .., ?_⟩
      have l := (Cyc.lift s.p n s.g).ball.bound m
      rwa [Cyc.val_lift r.hp r.echo c] at l
    have k : Std 2 B := h.std.map (fun s => ‖Cyc.lift s.p n s.g‖)
    ugrow [m, k.level_bound]

lemma openScene : OpenScene s :=
  ⟨h.std, h.high.mono High.frame, h.background, by
    have e := h.high.mono High.rate
    ugrow [e.mono (fun k => k.1), e.mono (fun k => k.2)]⟩

end Lab
end

theorem pass {q : Question E Y} {n : ℕ}
    (test : ∀ [Zoom] [Depth] [Early] [Slow] (s : Hy Scene) (e : Hy E) (d : Hy (Detector Y)),
      Lab s → Std 2 e → Ev (q.valid s e) →
      Hidden n s (q.O s e) (q.target s e) d → False) :
    ∀ᶠ k in atTop, Pass q n k := by
  by_contra h
  rw [eventually_atTop] at h
  unfold Pass at h
  push Not at h
  choose k hk s e hs he d fail using h
  let l : Hy ℕ := fresh 0
  have sl : Std 1 l := std_fresh (by decide)
  let : Zoom := ⟨k l, (↑(fresh 2) : ℝ)⁻¹⟩
  let : Depth := ⟨1⟩
  let : Early :=
    { Slim := huge_natCast_iff.mp (huge_fresh.mono (.of_forall (Nat.cast_le.mpr (hk _))))
      Sstd := sl.map k
      bsep := by
        change Huge 2 ((↑(fresh 2) : ℝ)⁻¹)⁻¹
        simp only [inv_inv]
        exact huge_fresh }
  let : Slow := ⟨.of_forall le_rfl, S_huge.one_lt.mono fun t => by
    change (↑(1 : ℕ) : ℝ) ≤ _
    simpa using Real.one_le_rpow t.le (show (0 : ℝ) ≤ 0.001 by norm_num)⟩
  have m := sl.mono (show 1 ≤ 2 by decide)
  exact test (s l) (e l) (d l) ⟨m.map s, .of_forall (hs _)⟩ (m.map e)
    (.of_forall (he _)) ⟨m.map d, .of_forall (fail _)⟩

end Gaussian

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe
