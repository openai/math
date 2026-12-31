module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross.Engine.Phase

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX

/-!
# Encoding crossing data in the algebra

We install the slow and fast coefficient data and eikonal in the crossing algebra,
setting up all estimates used for phase and amplitude, except for the translation-mode
cancellation. That estimate is most directly verified alongside the evaluation of
constructed waves.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross.Engine

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Filter Topology Ultra WJ
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

open A

namespace A

variable {S : Stage} {x y : A S} {u : Pair ℂ} {f g : Duo ℂ}
variable {b : Budget} {r : Hy ℝ}

def pack (f : Duo ℂ) : A S := Classical.epsilon fun x => Rep x f

theorem Rep.pack (h : Rep x f) : pack f = x := by
  have h' : Rep (A.pack (S := S) f) f :=
    Classical.epsilon_spec (p := fun x => Rep x f) ⟨_, h⟩
  exact ext fun s => (h' s).trans (h s).symm

def packSlow (u : Pair ℂ) : A S := pack (fun i y => u i (sp y))

theorem pack_slow (l : Level) (h : S.W.Bounds b r (l.weight S.W) u) :
    Shows (packSlow (S := S) u) u ∧ Tame b l r (packSlow (S := S) u) := by
  obtain ⟨x, hx, ht⟩ := lift l h
  rw [packSlow, Rep.pack hx]
  exact ⟨hx, ht⟩

def packLit (u : Hy (V 5 → ℂ)) : A S := Classical.epsilon fun x => Insert x u

theorem pack_lit {u : Hy (V 5 → ℂ)} (r : Fire S → Hy ℝ)
    (h : ∀ p : Fire S, Mag b p.L (r p) u p.z) :
    Insert (packLit (S := S) u) u ∧ ∀ p : Fire S, Hot b p (r p) (packLit u) := by
  have hi : Insert (packLit (S := S) u) u := by
    obtain ⟨x, hx, _⟩ := insert_hot r h
    exact Classical.epsilon_spec (p := fun x => Insert x u) ⟨x, hx⟩
  exact ⟨hi, fun p => (hi.over p).hot_iff.mpr (fiber_mag.mpr fun _ => (h p).lift)⟩

theorem Rep.eq (hx : Rep x f) (hy : Rep y g)
    (e : ∀ s : Spot S, Over s.z fun w => f s.i w = g s.i w) : x = y :=
  ext fun s => (hx.loc s).trans ((germ_eq.mpr (e s)).trans (hy.loc s).symm)

def onTop {E : Type*} [Zero E] (f : Hy (V 6 → E)) : Duo E :=
  fun i y => if i then f y else 0

def packFast (f : Fn) : A S := pack (onTop f)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Burst (S : Stage) (l : Level) (r : Hy ℝ) (f : Hy (V 6 → E)) : Prop where
  per (p : Fire S) : OverPeriodic S.T p.z f
  fiber (p : Fire S) : Fiber S.W p.z S.ω.sub (r * p.wt l) f
  off (z : Hy (V 5)) : S.W.Here true z → ¬S.active z → Over z fun y => f y = 0

structure Sparks (l : Level) (r : Hy ℝ) (x : A S) (f : Fn) : Prop where
  rep : Rep x (onTop f)
  flash : Flash x
  mild : Mild l r x

theorem pack_fast {l : Level} {f : Hy (V 6 → E)} (h : Burst S l r f)
    (π : E →L[ℝ] ℂ) :
    Sparks l r (packFast (S := S) (fun y => π (f y))) (fun y => π (f y)) := by
  let g : Duo ℂ := onTop (fun y => π (f y))
  have over (p : Fire S) : OverPeriodic S.T p.z (g true) ∧
      Fiber S.W p.z S.ω.sub (r * p.wt l) (g true) :=
    ⟨(Ev.mono (h.per p) fun h => h.mono fun _ h θ => congrArg π (h θ)),
      fiber_mag.mpr fun θ => (fiber_mag.mp (h.fiber p) θ).map π⟩
  have off : ∀ s : Spot S, ¬s.Lit → Over s.z fun y => g s.i y = 0 := by
    rintro ⟨_|_, z, hz⟩ h'
    · exact .all fun _ => rfl
    · exact (h.off z hz (fun ha => h' ⟨rfl, ha⟩)).mono fun _ e =>
        (congrArg π e).trans (map_zero _)
  obtain ⟨x, hx, hf, ht⟩ := add_fast g l r over off
  rw [show packFast _ = x from hx.pack]
  exact ⟨hx, hf, ht⟩

theorem rep_addFast (π : E →L[ℝ] ℂ) {u : Pair E} {f : Hy (V 6 → E)}
    (hx : Shows x (fun j z => π (u j z))) (hy : Rep y (onTop (fun w => π (f w)))) :
    Rep (x + y) (fun j w => π (addFast u f j w)) := by
  intro s
  refine ((hx.reads s).add (hy.reads s)).congr (g := fun w => π (addFast u f s.i w))
    (.all fun _ => ?_)
  simp only [onTop, addFast]
  split
  · exact (map_add _ _ _).symm
  · exact add_zero _

end A

/-- Bundles the slow propagation input and the fast signal. -/
structure Kit (ι : Type) [Fintype ι] where
  ω : Scale
  P : Passage
  W : Window
  slow : Slow ι
  ξ : Hy (V 4 → ℝ)
  c : Hy (V 4 → ι → ℂ)
  Ψ : Pair ℝ
  δ : Hy ℝ
  f : Fast ι
  b : Hy ℝ
  wave : Mid ω b
  normal : W.Normal
  bg : Background W slow
  eik : W.Eikonal P slow.a ξ Ψ
  transports : W.Transports P.σ ω.sub (velocity slow.a Ψ) c
  signal : Signal ω P W δ slow f

namespace Kit
open scoped Ultra.Grow

variable {ι : Type} [Fintype ι] (d : Kit ι)

def stage : Stage where
  ω := d.ω
  W := d.W
  normal := d.normal
  T := d.f.period
  pos := d.signal.period_pos
  active z := Ev (d.f.active z)
  low z h := ev_not.mp (d.signal.low z h)
  start z h e := ev_not.mp (d.signal.launch z h e)

local notation "β" => d.ω.sub
local notation "K" => d.ω.K
local notation "k" => d.ω.K⁻¹

theorem active (p : Fire d.stage) : ActiveAt d.ω d.W d.δ d.slow d.f p.z :=
  d.signal.active p.z p.band p.active

theorem inactive {z : Hy (V 5)} (hz : d.W.Here true z) (h : ¬d.stage.active z) :
    QuietAt d.f z := d.signal.inactive z hz (ev_not.mpr h)

def ρ : Hy ℝ := d.δ + d.b + k

theorem kmid : Mid d.ω k := d.stage.mid

theorem δmid : Mid d.ω d.δ := d.signal.small

theorem rates : d.δ ≲ d.ρ ∧ d.b ≲ d.ρ ∧ k ≲ d.ρ := by
  unfold ρ
  ugrow [d.kmid.pos, d.δmid.pos, d.wave.pos]

theorem small : Mid d.ω d.ρ where
  pos := by unfold ρ; ugrow [d.kmid.pos, d.δmid.pos, d.wave.pos]
  small := by unfold ρ; ugrow [d.kmid.small, d.δmid.small, d.wave.small]
  lower := by ugrow [d.wave.lower, d.rates]

/-! ## Components -/

def a₀ (i j : Fin 4) : A d.stage := packSlow fun v z => d.slow.a v z i j

def B₀ (i : Fin 4) (u v : ι) : A d.stage := packSlow fun w z => d.slow.b w z i u v

def U₀ (u v : ι) : A d.stage := packSlow fun w z => d.slow.c w z u v

def a' (i j : Fin 4) : A d.stage := packFast fun y => d.f.a y i j

def B' (i : Fin 4) (u v : ι) : A d.stage := packFast fun y => d.f.b y i u v

def U' (u v : ι) : A d.stage := packFast fun y => d.f.c y u v

def desk : Desk ι d.stage where
  σ := d.P.σ
  b := d.b
  ρ := d.ρ
  a i j := d.a₀ i j + d.a' i j
  B i u v := d.B₀ i u v + d.B' i u v
  U u v := d.U₀ u v + d.U' u v
  Z u := packFast fun y => d.f.Z y u
  ℓ u := packLit fun z => d.f.ℓ z u
  G i := packLit fun z => d.f.covΦ z i
  a₀ := d.a₀
  B₀ := d.B₀
  Ψ := packSlow fun v z => d.Ψ v z
  kick := d.c

theorem slow_a i j :
    Shows (d.desk.a₀ i j) (fun v z => d.slow.a v z i j) ∧
    Tame .base .a 1 (d.desk.a₀ i j) :=
  pack_slow (S := d.stage) .a ((d.bg.a.entry i j).map Complex.ofRealCLM)

theorem slow_B i u v :
    Shows (d.desk.B₀ i u v) (fun w z => d.slow.b w z i u v) ∧
    Tame .base .b 1 (d.desk.B₀ i u v) :=
  pack_slow (S := d.stage) .b ((d.bg.b.apply i).entry u v)

theorem slow_U u v :
    Shows (d.U₀ u v) (fun w z => d.slow.c w z u v) ∧
    Tame .base .c 1 (d.U₀ u v) :=
  pack_slow (S := d.stage) .c (d.bg.c.entry u v)

theorem slow_Ψ :
    Shows d.desk.Ψ (fun v z => d.Ψ v z) ∧
    Tame .base .φ 1 d.desk.Ψ :=
  pack_slow (S := d.stage) .φ (d.eik.bounds.map Complex.ofRealCLM)

theorem burst_a : Burst d.stage .a (k * d.δ) d.f.a where
  per p := (d.active p).periodic_a
  fiber p := (d.active p).a
  off _ hz h := (d.inactive hz h).a

theorem burst_b : Burst d.stage .b d.δ d.f.b where
  per p := (d.active p).periodic_b
  fiber p := (d.active p).b
  off _ hz h := (d.inactive hz h).b

theorem burst_c : Burst d.stage .c 1 d.f.c where
  per p := (d.active p).periodic_c
  fiber p := by simp only [one_mul]; exact (d.active p).c
  off _ hz h := (d.inactive hz h).c

theorem burst_Z : Burst d.stage .a d.δ d.f.Z where
  per p := (d.active p).periodic_Z
  fiber p := (d.active p).Z
  off _ hz h := (d.inactive hz h).Z

private def entry {α E : Type} [Fintype α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i j : α) : Matrix α α E →L[ℝ] E :=
  show (α → α → E) →L[ℝ] E from
    (ContinuousLinearMap.proj j : (α → E) →L[ℝ] E).comp (ContinuousLinearMap.proj i)

theorem fast_a i j :
    Sparks .a (k * d.δ) (d.a' i j) (fun y => d.f.a y i j) :=
  pack_fast d.burst_a (Complex.ofRealCLM.comp (entry i j))

theorem fast_B i u v :
    Sparks .b d.δ (d.B' i u v) (fun y => d.f.b y i u v) :=
  pack_fast d.burst_b ((entry u v).comp (ContinuousLinearMap.proj i))

theorem fast_U u v :
    Sparks .c 1 (d.U' u v) (fun y => d.f.c y u v) :=
  pack_fast d.burst_c (entry u v)

theorem fast_Z u :
    Sparks .a d.δ (d.desk.Z u) (fun y => d.f.Z y u) :=
  pack_fast d.burst_Z (ContinuousLinearMap.proj u)

theorem rep_a i j :
    Rep (d.desk.a i j) (fun w y => d.f.a' d.slow w y i j) :=
  rep_addFast (u := d.slow.a) (f := d.f.a)
    (Complex.ofRealCLM.comp (entry i j))
    (d.slow_a i j).1 (d.fast_a i j).rep

theorem rep_B i u v :
    Rep (d.desk.B i u v) (fun w y => d.f.b' d.slow w y i u v) :=
  rep_addFast (u := d.slow.b) (f := d.f.b)
    ((entry u v).comp (ContinuousLinearMap.proj i))
    (d.slow_B i u v).1 (d.fast_B i u v).rep

theorem rep_U u v :
    Rep (d.desk.U u v) (fun w y => d.f.c' d.slow w y u v) :=
  rep_addFast (u := d.slow.c) (f := d.f.c)
    (entry u v)
    (d.slow_U u v).1 (d.fast_U u v).rep

/-- Dropping one coordinate. -/
theorem pd_drop {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : V n → E) (z : V (n + 1)) (i : Fin n) :
    pd i.succ (fun w => f (sp w)) z = pd i f (sp z) := by
  by_cases h : DifferentiableAt ℝ (fun w => f (sp w)) z
  · conv_lhs => rw [← tx_sp z]
    exact (pd_tx_right (f := fun w => f (sp w)) (by rw [tx_sp]; exact h) i).symm
  · have h' : ¬DifferentiableAt ℝ f (sp z) :=
      fun h' => h (h'.comp z (spCLM n).differentiableAt)
    simp only [pd, fderiv_zero_of_not_differentiableAt h,
      fderiv_zero_of_not_differentiableAt h', zero_apply]

theorem pd_drop_zero {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : V n → E) (z : V (n + 1)) :
    pd 0 (fun w => f (sp w)) z = 0 := by
  rw [← tx_sp z]
  by_cases h : DifferentiableAt ℝ (fun w => f (sp w)) (tx (z 0) (sp z))
  · exact (hasDerivAt_tx_left h).unique (hasDerivAt_const _ (f (sp z)))
  · rw [pd, fderiv_zero_of_not_differentiableAt h]; rfl

theorem covΦ_mag (p : Fire d.stage) (i : Fin 4) :
    Mag .base p.L (1 / p.X i) (fun z => d.f.covΦ z i) p.z := by
  refine ((d.active p).phase.mag.pd p.n.awake i.succ).congr
    (.of_forall (Eventually.of_forall fun z => ?_))
  exact ((pd_sub_const _).trans (pd_drop d.f.Φ z i)).symm

theorem fast_G i :
    Insert (d.desk.G i) (fun z => d.f.covΦ z i) ∧
    ∀ p : Fire d.stage, Hot .base p (1 / p.X i) (d.desk.G i) :=
  pack_lit _ (fun p => (d.covΦ_mag p i).map Complex.ofRealCLM)

theorem fast_ℓ u :
    Insert (d.desk.ℓ u) (fun z => d.f.ℓ z u) ∧
    ∀ p : Fire d.stage, Hot β p (1 / p.d ^ 2) (d.desk.ℓ u) :=
  pack_lit _ (fun p => (d.active p).ℓ.mag.apply u)

/-! ## Quadratic expressions -/

theorem quad_reads {S : Stage} {s : Spot S} {a : Fin 4 → Fin 4 → A S}
    {p : Fin 4 → A S} {m : Hy (V 6 → Mat 4 4)} {q : Hy (V 6 → V 4)}
    (ha : ∀ i j, Reads s (a i j) (fun y => m y i j))
    (hp : ∀ i, Reads s (p i) (fun y => q y i)) :
    Reads s (∑ i, ∑ j, a i j * p i * p j) (fun y => (q y ⬝ᵥ m y *ᵥ q y : ℝ)) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Complex.ofReal_sum,
    Complex.ofReal_mul, ← mul_assoc]
  apply Reads.sum
  intro i
  apply Reads.sum
  intro j
  rw [mul_comm (a i j)]
  exact ((hp i).mul (ha i j)).mul (hp j)

theorem slow_V₀ (i) :
    Shows (d.desk.V₀ i) (fun v z => velocity d.slow.a d.Ψ v z i) := by
  intro s
  change Reads s (d.desk.V₀ i) (fun y => velocity d.slow.a d.Ψ s.i (sp y) i)
  simp only [Desk.V₀, velocity, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
    dotProduct, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sum]
  apply Reads.mul (.ofNat 2)
  apply Reads.sum
  exact fun j => ((d.slow_a i j).1.reads s).mul ((d.slow_Ψ.1.pd_real j.succ).reads s)

theorem eik_eq :
    R d.P.σ * ds d.desk.Ψ +
      ∑ i, ∑ j, d.desk.a₀ i j * dx i d.desk.Ψ * dx j d.desk.Ψ = 0 := by
  refine A.ext fun s => ?_
  have h := quad_reads (m := fun y => d.slow.a s.i (sp y))
    (q := fun y => cov (d.Ψ s.i) (sp y))
    (fun i j => (d.slow_a i j).1.reads s)
    (fun i => (d.slow_Ψ.1.pd_real i.succ).reads s)
  have ht := ((Reads.const d.P.σ).mul ((d.slow_Ψ.1.pd_real 0).reads s)).add h
  refine ht.loc.trans ?_
  rw [RingHom.map_zero, G.zero_rw, germ_eq]
  exact (d.eik.solves _ _ s.here).mono fun h => h.mono fun _ e _ => by
    dsimp only at e ⊢
    rw [←Complex.ofReal_mul, ←Complex.ofReal_add, sp_tx, e, Complex.ofReal_zero]

theorem hot_c (p : Fire d.stage) : Hot β p (1 / p.d) d.desk.c := by
  have h := quad_reads (m := d.f.a' d.slow true) (q := fun y => d.f.covΦ (sp y))
    (fun i j => (d.rep_a i j).reads p.over)
    (fun i => (d.fast_G i).1.over p)
  exact ((hot_R (r := K)).mul (h.hot_iff.mpr (fiber_mag.mpr fun θ =>
    (fiber_mag.mp (d.active p).eik θ).map Complex.ofRealCLM))).mono (by change K * (k / p.d) ≲[β] _; ugrow [])

def incident : Hy (V 5 → V 4) :=
  fun z => d.slow.a true z *ᵥ d.f.covΦ z

theorem reads_raw (p : Fire d.stage) :
    Reads p.over d.desk.raw
      (fun y => (2 * (cov (d.Ψ true) (sp y) ⬝ᵥ d.incident (sp y)) : ℝ)) := by
  simp only [Desk.raw, Desk.t₀, dotProduct, Finset.mul_sum,
    Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_ofNat]
  apply Reads.sum
  intro i
  rw [← Finset.mul_sum, mul_assoc, mul_comm (∑ _, _)]
  apply Reads.mul (.ofNat 2)
  apply Reads.mul
  · exact (d.slow_Ψ.1.pd_real i.succ).reads p.over
  simp only [incident, Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]
  apply Reads.sum
  exact fun j => ((d.slow_a i j).1.reads p.over).mul ((d.fast_G j).1.over p)

theorem incident_bound (p : Fire d.stage) (i : Fin 4) :
    d.incident p.z i ≲ 1 / p.d := by
  unfold incident Matrix.mulVec dotProduct
  apply Bound.sum
  intro j _
  have ha : ‖d.slow.a true p.z i j‖ ≲[.base] p.X i * p.X j / p.d :=
    (d.bg.aligned _ p.band i j).mag.val
  ugrow [ha, (d.covΦ_mag p j).val, p.wid i, p.wid j]

theorem speed (p : Fire d.stage) :
    G.Lower β (1 / p.d) (p.top d.desk.raw) := by
  refine ⟨_, (d.reads_raw p).top, fun θ => (β).of_bound ?_⟩
  let v : Hy (V 4) := cov (d.Ψ true) p.z
  let v₀ : Hy (V 4) := d.P.p (p.z 0)
  let n : Hy (V 4) := d.incident p.z
  have ht : 1 ≲ p.d * (v₀ ⬝ᵥ n) := d.signal.transverse _ p.band p.active
  have he : ‖v - v₀‖ ≺ 1 := d.eik.tracks true p.z p.over.here
  have hdiff : (v ⬝ᵥ n) - (v₀ ⬝ᵥ n) ≺₀ (1 / p.d) := by
    simp only [← sub_dotProduct]
    apply Little.sum
    intro i _
    have h : Ev (‖(v - v₀) i‖ ≤ ‖v - v₀‖) := .of_forall (norm_le_pi_norm ..)
    ugrow [he, h, show n i ≲ (1 / p.d) from d.incident_bound p i]
  simp only [sp_tx, Complex.norm_real]
  change _ ≲ ‖2 * (v ⬝ᵥ n)‖
  ugrow [hdiff, ht, p.facts]

theorem symm₀ i j : d.desk.a₀ i j = d.desk.a₀ j i :=
  (d.slow_a i j).1.eq (d.slow_a j i).1 fun _ _ hz =>
    (d.bg.symm _ _ hz).mono fun h => h.mono fun _ h =>
      congrArg Complex.ofReal (h.apply j i)

theorem symm i j : d.desk.a i j = d.desk.a j i := by
  have he : d.a' i j = d.a' j i := by
    refine A.ext fun s => ?_
    by_cases hs : s.Lit
    · rw [(d.fast_a i j).rep.loc, (d.fast_a j i).rep.loc, germ_eq]
      refine (d.signal.active s.z hs.band hs.2).symm.mono fun _ h => ?_
      simp only [onTop, hs.1, ↓reduceIte]
      exact congrArg Complex.ofReal (h.apply j i)
    · rw [(d.fast_a i j).flash.off s hs, (d.fast_a j i).flash.off s hs]
  exact congrArg₂ (· + ·) (d.symm₀ i j) he

theorem a_diff i j : d.desk.a i j - d.desk.a₀ i j = d.a' i j :=
  add_sub_cancel_left ..

theorem B_diff i u v : d.desk.B i u v - d.desk.B₀ i u v = d.B' i u v :=
  add_sub_cancel_left ..

/-- Ready to use phase and amplitude algebra (once translation is provided). -/
theorem ready : d.desk.Ready where
  wave := d.wave
  small := d.small
  bρ := (β).of_bound d.rates.2.1
  kρ := (β).of_bound d.rates.2.2
  real_a i j := (d.rep_a i j).real
  real_G i := (d.fast_G i).1.real
  real_a₀ i j := (d.slow_a i j).1.real
  real_Ψ := d.slow_Ψ.1.real
  symm := d.symm
  symm₀ := d.symm₀
  mute_a₀ i j := (d.slow_a i j).1.mute
  mute_B₀ i u v := (d.slow_B i u v).1.mute
  mute_Ψ := d.slow_Ψ.1.mute
  mute_G i := (d.fast_G i).1.mute
  mute_ℓ u := (d.fast_ℓ u).1.mute
  a₀ i j := (d.slow_a i j).2
  aligned i j p := by
    rw [Lane.top, (d.slow_a i j).1.loc]
    exact G.est_lift.mpr ((d.bg.aligned _ p.band i j).mag.map Complex.ofRealCLM)
  B₀ i u v := (d.slow_B i u v).2
  Ψ := d.slow_Ψ.2
  eik := d.eik_eq
  solves := solves d.slow_V₀ d.transports
  flash_a i j := by rw [a_diff]; exact (d.fast_a i j).flash
  diff_a i j := by
    rw [a_diff]
    exact (d.fast_a i j).mild.mono ((Budget.Bound.refl _).mul ((β).of_bound d.rates.1))
  diff_B i u v := by rw [B_diff]; exact (d.fast_B i u v).mild.mono ((β).of_bound d.rates.1)
  U u v := (d.slow_U u v).2.widen.add (d.fast_U u v).mild
  flash_Z u := (d.fast_Z u).flash
  Z u := (d.fast_Z u).mild.mono ((β).of_bound d.rates.1)
  ℓ p u := (d.fast_ℓ u).2 p
  G p i := (d.fast_G i).2 p
  c := d.hot_c
  speed := d.speed

/-! ## The model presentation -/

theorem over_Z (z : Hy (V 5)) (hz : d.W.Here true z) :
    Over z fun y => DifferentiableAt ℝ d.f.Z y := by
  have hc : ∀ u : ι, Over z (fun y => DifferentiableAt ℝ (fun w => d.f.Z w u) y) :=
    fun u => ((d.fast_Z u).rep.reads ⟨true, z, hz⟩).reg.diff
  unfold Over at hc
  refine (ev_forall_fin.mpr hc).mono fun h => (eventually_all.mpr h).mono fun _ h θ =>
    differentiableAt_pi.mpr fun u => h u θ

theorem rep_dZ u :
    Rep (D 0 (d.desk.Z u)) (onTop (fun y => pd 0 d.f.Z y u)) := by
  rintro ⟨_|_, z, hz⟩
  · exact (flash_D.off ⟨false, z, hz⟩ (fun e => Bool.false_ne_true e.1)).trans G.zero_rw
  · exact (((d.fast_Z u).rep.reads ⟨true, z, hz⟩).D 0).congr
      ((d.over_Z z hz).mono fun _ h => pd_apply h u)

theorem reads_product {s : Spot d.stage} {x : A d.stage} {r : Fn}
    (hx : Reads s x r) (hf : Flash x) (v) :
    Reads s (x * d.desk.ℓ v) (fun y => r y * d.f.ℓ (sp y) v) := by
  by_cases hs : s.Lit
  · exact hx.mul ((d.fast_ℓ v).1.lit hs)
  · have e := (germ_eq.mp (hx.loc.symm.trans ((hf.off s hs).trans G.zero_rw)))
    rw [Reads, RingHom.map_mul, hf.off _ hs, zero_mul, G.zero_rw]
    exact germ_eq.mpr (e.mono fun _ e => (congrArg (· * _) e |>.trans (zero_mul _)).symm)

abbrev model : Duo (LC ι ℂ) := d.f.model d.ω d.slow

theorem model_a i j : Rep (d.desk.a i j) (fun w y => (d.model w y).a i j) :=
  d.rep_a i j

theorem model_b i u v : Rep (d.desk.B i u v) (fun w y => (d.model w y).b i u v) :=
  d.rep_B i u v

theorem model_c u v : Rep (d.desk.full u v) (fun w y => (d.model w y).c u v) := by
  intro s
  change Reads s (d.desk.full u v) (fun y => (d.model s.i y).c u v)
  refine (((d.rep_U u v).reads s).add
    ((Reads.const K).mul (d.reads_product ((d.rep_dZ u).reads s) flash_D v))).congr ?_
  refine .all fun y => ?_
  simp only [model, Fast.model, LC.c, onTop, Matrix.add_apply]
  split
  · rfl
  · rw [zero_mul, mul_zero]; rfl

end Kit

open scoped Tally in
theorem Desk.Ready.full {ι : Type} [Fintype ι] {S : Stage} {d : Desk ι S} (h : d.Ready)
    (u v : ι) : Mild .c S.K (d.full u v) := by
  refine Tame.add ((h.U u v).mono S.ω.K_sub.bound) ?_
  apply Flash.tame (by tally [])
  intro p
  tally [h.Z_hot, h.ℓ, h.ρ1]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross.Engine
