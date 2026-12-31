module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge.Front
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge.Graph
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge.Stability
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEParam

/-!
# Characteristics of the front equation

Pure Hamilton-Jacobi, independent of the specific speed Hamiltonian of
the AP equations:

* Characteristic calculus and `Ham.Cross`, `Ham.Ride` (successful propagation).
* `Ham.Test`: stability of propagation.
* Contact identity and edge derivatives (`Ham.Cross.height`, `Ham.radial_derivative`).
* Gauge changes (`Ham.Cross.change`, `Ham.Ride.push`).

Compare also `Graph.HJ` in SmoothBranching. We give separate proofs
even of the basic characteristic formulas as we're using a concrete V3
phase space; no scaling parameter on the momentum; and a special
Hamiltonian extension with invariance. As there, we rely on SB's ODE and
`TendsCAt` calculus.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge

set_option autoImplicit false
noncomputable section

open SmoothBranching SmoothBranching.Extensions

open _root_.Filter _root_.Set
open scoped Topology _root_.ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-!
## Characteristic curves and propagation of fronts

In particular, angles stay on the sphere as a consequence of the
invariance of the Hamiltonian under addition of a multiple of the
angle to the covector.
-/

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma d_fst {f : ℝ → E × F} {v x} (h : HasDerivAt f v x) :
    HasDerivAt (fun t => (f t).1) v.1 x :=
  (ContinuousLinearMap.fst ℝ E F).hasFDerivAt.comp_hasDerivAt _ h

lemma d_snd {f : ℝ → E × F} {v x} (h : HasDerivAt f v x) :
    HasDerivAt (fun t => (f t).2) v.2 x :=
  (ContinuousLinearMap.snd ℝ E F).hasFDerivAt.comp_hasDerivAt _ h

lemma d_line (u v : E) : HasDerivAt (fun t : ℝ => u + t • v) v 0 := by
  simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add u

lemma d_dot {n} {f g : ℝ → V n} {v w x} (hf : HasDerivAt f v x) (hg : HasDerivAt g w x) :
    HasDerivAt (fun t => f t ⬝ᵥ g t) (v ⬝ᵥ g x + f x ⬝ᵥ w) x :=
  (dotProductB.hasFDerivAt.comp_hasDerivAt _ hf).clm_apply hg

lemma tends_dot {ι : Type*} {k l n} {f g : ι → E → V n} {f₀ g₀ x}
    (hf : TendsCAt k l f f₀ x) (hg : TendsCAt k l g g₀ x) :
    TendsCAt k l (fun i y => f i y ⬝ᵥ g i y) (fun y => f₀ y ⬝ᵥ g₀ y) x :=
  (hf.clm dotProductB).clm_apply hg

namespace Ham

open ContinuousLinearMap in
lemma fderiv_val (H : Ham) (z) (w : Phase) :
    fderiv ℝ H.val z (0,w) =
      H.dn z ⬝ᵥ w.1 + w.2.1 * H.dx z + H.dp z ⬝ᵥ w.2.2 := by
  have e : ((0:ℝ),w) =
      (0,w.1,0,0) + w.2.1 • (0,0,1,0) + (0,0,0,w.2.2) := by simp
  rw [e, map_add, map_add, map_smul]
  let M := (fderiv ℝ H.val z).comp (inr ℝ ℝ Phase)
  exact congrArg₂ (· + ·)
    (congrArg₂ (· + ·) (dual_dot (M.comp (inl ..)) _).symm rfl)
    (dual_dot ((M.comp (inr ..)).comp (inr ..)) _).symm

variable {H : Ham} {s t : ℝ} {q : Phase}

lemma d_val (hd : DifferentiableAt ℝ H.val (t,q))
    {γ : ℝ → Phase} {w a} (hγ : HasDerivAt γ w a) (he : γ a = q) :
    HasDerivAt (fun b => H (t,γ b))
      (H.dn (t,q) ⬝ᵥ w.1 + w.2.1 * H.dx (t,q) + H.dp (t,q) ⬝ᵥ w.2.2) a := by
  subst q
  rw [← fderiv_val]
  exact hd.hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_const _ _).prodMk hγ)

lemma d_p (hd : DifferentiableAt ℝ H.val (t,q)) (v : V 3) :
    HasDerivAt (fun b : ℝ => H (t,q.1,q.2.1,q.2.2 + b • v)) (H.dp (t,q) ⬝ᵥ v) 0 := by
  simpa using d_val hd ((hasDerivAt_const _ q.1).prodMk
    ((hasDerivAt_const _ q.2.1).prodMk (d_line q.2.2 v))) (by simp)

lemma tangent (hd : DifferentiableAt ℝ H.val (t,q)) : H.dp (t,q) ⬝ᵥ q.1 = 0 := by
  have h := d_p hd q.1
  simp only [invariant] at h
  exact h.unique (hasDerivAt_const _ _)

lemma velocity_tends {ι : Type*} {k l} {G : ι → E → Ham} {G₀ : E → Ham} {p z}
    (h : TendsCAt (k+1) l (fun i y => G i y.1 y.2) (fun y => G₀ y.1 y.2) (p,z)) :
    TendsCAt k l (fun i y => (G i y.1).velocity y.2)
      (fun y => (G₀ y.1).velocity y.2) (p,z) := by
  have hd := h.fderiv2 le_rfl
  have hn : TendsCAt k l (fun i y => (G i y.1).dn y.2) (fun y => (G₀ y.1).dn y.2) (p,z) :=
    .pi fun _ => hd.clm_apply tendsCAt_fixed
  have hp : TendsCAt k l (fun i y => (G i y.1).dp y.2) (fun y => (G₀ y.1).dp y.2) (p,z) :=
    .pi fun _ => hd.clm_apply tendsCAt_fixed
  have hx : TendsCAt k l (fun i y => (G i y.1).dx y.2) (fun y => (G₀ y.1).dx y.2) (p,z) :=
    hd.clm_apply tendsCAt_fixed
  exact hp.neg.prodMk <|
    ((h.of_le le_self_add).sub (tends_dot tendsCAt_snd.snd.snd.snd hp)).prodMk
      (hn.add (hx.smul tendsCAt_snd.snd.snd.snd))

lemma velocity_cd {z} (h : ContDiffAt ℝ 3 H.val z) :
    ContDiffAt ℝ 2 H.velocity z :=
  (velocity_tends (l := pure ()) (G := fun _ _ => H) (G₀ := fun _ => H)
    (p := (0:ℝ)) h.tendsCAt.snd').contDiffAt.comp z (contDiffAt_const.prodMk contDiffAt_id)

lemma dx_cd {z} (h : ContDiffAt ℝ 3 H.val z) : ContDiffAt ℝ 2 H.dx z :=
  (h.fderiv_right le_rfl).clm_apply contDiffAt_const

lemma good (H : Ham) : H.evol.Good :=
  ode_good
    (isOpen_iff_mem_nhds.mpr fun _ hz => ContDiffAt.eventually hz (by decide))
    (fun _ hz => OdeAt.of_contDiffAt ((velocity_cd hz).of_le (by decide)))

lemma flow_d (hl : H.evol.Lives s q t) :
    HasDerivAt (H.evol.flow s q) (H.velocity (t, H.evol.flow s q t)) t :=
  H.good.hasDerivAt hl

lemma flow_cdval (hl : H.evol.Lives s q t) :
    ContDiffAt ℝ 3 H.val (t, H.evol.flow s q t) :=
  H.good.finish hl

lemma flow_rad (hl : H.evol.Lives s q t) :
    rad (H.evol.flow s q t).1 = rad q.1 := by
  let n (u) := (H.evol.flow s q u).1
  have hd (u) (hu : u ∈ H.evol.life s q) :
      HasDerivAt (fun v => n v ⬝ᵥ n v) 0 u := by
    have hh : HasDerivAt n (-H.dp (u, H.evol.flow s q u)) u :=
      d_fst (flow_d hu)
    have e : H.dp (u, H.evol.flow s q u) ⬝ᵥ n u = 0 :=
      tangent ((flow_cdval hu).differentiableAt (by decide))
    simpa [dotProduct_comm (n u), e] using d_dot hh hh
  have he : n t ⬝ᵥ n t = n s ⬝ᵥ n s :=
    (H.good.isOpen_life s q).is_const_of_deriv_eq_zero (f := fun v => n v ⬝ᵥ n v)
      (H.good.isPreconnected_life s q)
      (fun u hu => (hd u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => (hd u hu).deriv) hl
      (H.good.uIcc_life hl left_mem_uIcc)
  rw [show n s = q.1 from congrArg Prod.fst (H.evol.flow_self ..)] at he
  exact congrArg Real.sqrt he

/-! ## Propagation -/

variable {f : Front} {u : ℝ} {W : ℝ → ℝ}

lemma Cross.sub (h : H.Cross s f t) (hu : u ∈ uIcc s t) :
    H.Cross s f u :=
  ⟨fun y => H.good.uIcc_life (h.lives y) hu,
   fun v hv => h.regular v (uIcc_subset_uIcc left_mem_uIcc hu hv)⟩

lemma Cross.hasDerivAt (h : H.Cross s f t) (y : V 3) :
    HasDerivAt (fun v => H.advance s f v y) (H.velocity (t, H.advance s f t y)) t :=
  flow_d (h.lives y)

lemma Cross.cd (h : H.Cross s f t) (y : V 3) :
    ContDiffAt ℝ 3 H.val (t, H.advance s f t y) :=
  flow_cdval (h.lives y)

lemma Ride.sub (h : H.Ride s f t W) (hu : u ∈ uIcc s t) : H.Ride s f u W :=
  ⟨h.toCross.sub hu, fun v hv => h.clear v (uIcc_subset_uIcc left_mem_uIcc hu hv)⟩

lemma Ride.refl (hr : f.Regular) (hs : ∀ y, ContDiffAt ℝ 3 H.val (s, f y))
    (hd : ∀ y, (s, f y) ∈ Afloat W) : H.Ride s f s W := by
  refine ⟨⟨fun y => H.good.lives_refl (hs y), ?_⟩, ?_⟩
  · simpa
  · simpa [Clear]

lemma Ride.trans (h : H.Ride s f t W) (h' : H.Ride t (H.advance s f t) u W) :
    H.Ride s f u W ∧ ∀ v ∈ uIcc t u,
      H.advance s f v = H.advance t (H.advance s f t) v := by
  have he (v) (hv : v ∈ uIcc t u) : H.advance s f v = H.advance t (H.advance s f t) v :=
    Front.ext fun y _ => (H.good.flow_flow (h.lives y)
      (H.good.lives_trans (h.lives y) ((h'.sub hv).lives y))).symm
  refine ⟨⟨⟨fun y => H.good.lives_trans (h.lives y) (h'.lives y), ?_⟩, ?_⟩, he⟩
  · intro v hv
    rcases uIcc_subset_uIcc_union_uIcc (b := t) hv with hv|hv
    · exact h.regular v hv
    · rw [he v hv]; exact h'.regular v hv
  · intro v hv
    rcases uIcc_subset_uIcc_union_uIcc (b := t) hv with hv|hv
    · exact h.clear v hv
    · rw [he v hv]; exact h'.clear v hv

/-- Recognize a candidate family of fronts by checking regularity and the ODE. -/
lemma propagate (G : ℝ → Front) (hs : G s = f)
    (hr : ∀ v ∈ uIcc s t, (G v).Regular)
    (h : ∀ v ∈ uIcc s t, ∀ y, ContDiffAt ℝ 3 H.val (v, G v y) ∧
      HasDerivAt (fun a => G a y) (H.velocity (v, G v y)) v) :
    H.Cross s f t ∧ ∀ v ∈ uIcc s t, H.advance s f v = G v := by
  subst f
  have sol y : H.evol.Sol (fun v => G v y) (uIcc s t) :=
    fun v hv => ⟨(h v hv y).1, (h v hv y).2.hasDerivWithinAt⟩
  have he v (hv : v ∈ uIcc s t) : H.advance s (G s) v = G v :=
    Front.ext fun y _ => H.good.eq_of_sol isPreconnected_uIcc (sol y) left_mem_uIcc hv
  refine ⟨⟨fun y => ⟨_, sol y, rfl⟩, fun v hv => ?_⟩, he⟩
  rw [he v hv]
  exact hr v hv

lemma ext {H H' : Ham} (he : ∀ z, H z = H' z) : H = H' := by
  have h : H.val = H'.val := funext he
  cases H; cases H'; cases h; rfl

private lemma sol_zero (q : Phase) (I : Set ℝ) :
    (0 : Ham).evol.Sol (fun _ => q) I := by
  intro v _
  have e : (0 : Ham).val = fun _ => 0 := rfl
  refine ⟨?_, ?_⟩
  · rw [mem_ofPred, e]
    exact contDiffAt_const
  · have hp : (0 : Ham).dp (v,q) = 0 := by ext; simp [dp, e]
    have hn : (0 : Ham).dn (v,q) = 0 := by ext; simp [dn, e]
    simp [velocity, hp, hn, dx, e]
    exact (hasDerivAt_const _ q).hasDerivWithinAt

lemma advance_zero (s : ℝ) (f : Front) (t : ℝ) : (0 : Ham).advance s f t = f :=
  Front.ext fun y _ =>
    (good 0).eq_of_sol isPreconnected_uIcc (sol_zero (f y) (uIcc s t)) left_mem_uIcc right_mem_uIcc

lemma cross_zero (hf : f.Regular) : (0 : Ham).Cross s f t :=
  ⟨fun _ => ⟨_, sol_zero _ _, rfl⟩, fun _ _ => by rw [advance_zero]; exact hf⟩

end Ham

end

/-!
## Stability of edge propagation

Joint smooth convergence of the Hamiltonians along the limiting
characteristics and of initial data yields joint smooth convergence
of propagated fronts by ordinary ODE stability. The no-caustics
condition persists by compactness.
-/

namespace Ham

variable {ι P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Stability hypotheses at one parameter and final time. -/
structure Test (k : ℕ∞ω) (l : Filter ι)
    (H : ι → P → Ham) (H₀ : P → Ham) (s : ℝ) (F : ι → P → Front) (F₀ : P → Front)
    (t : ℝ) (p : P) : Prop where
  lower : 2 ≤ k
  upper : k ≤ ∞
  base : (H₀ p).Cross s (F₀ p) t
  initial : Front.Tends k l F F₀ p
  along : ∀ u ∈ uIcc s t, ∀ y, TendsCAt (k+1) l
    (fun i z => H i z.1 z.2) (fun z => H₀ z.1 z.2) (p,u,(H₀ p).advance s (F₀ p) u y)

variable {W : ℝ → ℝ} {z : ℝ × Phase}

lemma afloat_pos (hz : z ∈ Afloat W) : 0 < z.2.2.1 :=
  lt_trans (by norm_num) hz.1.1

lemma afloat_interior (hW : ContinuousAt W z.1) (hz : z ∈ Afloat W) :
    z ∈ interior (Afloat W) := by
  have hr : ContinuousAt (fun z => z.2.2.1) z := continuousAt_snd.snd.fst
  rw [mem_interior_iff_mem_nhds]
  exact inter_mem (hr (isOpen_Ioo.mem_nhds hz.1))
    (ContinuousAt.eventually_lt (hr.inv₀ (afloat_pos hz).ne') (hW.comp continuousAt_fst) hz.2)

namespace Test

variable {k : ℕ∞ω} {l : Filter ι}
    {H : ι → P → Ham} {H₀ : P → Ham} {s : ℝ} {F : ι → P → Front} {F₀ : P → Front}
    {t : ℝ} {p : P}
variable (h : Test k l H H₀ s F F₀ t p)
include h

lemma sub {u} (hu : u ∈ uIcc s t) : Test k l H H₀ s F F₀ u p :=
  {h with
    base := h.base.sub hu
    along := fun _ hv => h.along _ (uIcc_subset_uIcc left_mem_uIcc hu hv)}

variable [CompleteSpace P]

private lemma ray (y) (hy : rad y = 1) :
    TendsCAt k l (fun i z => (H i z.1.1).advance s (F i z.1.1) z.1.2 z.2)
      (fun z => (H₀ z.1.1).advance s (F₀ z.1.1) z.1.2 z.2) ((p,t),y) ∧
    ∀ᶠ z in l ×ˢ 𝓝 ((p,t),y),
      (H z.1 z.2.1.1).evol.Lives s (F z.1 z.2.1.1 z.2.2) z.2.1.2 := by
  let D (G : Ham) := {z | ContDiffAt ℝ 3 G.val z}
  have mem (G : P → Ham) (z : P × ℝ × Phase)
      (hc : ContDiffAt ℝ 3 (fun w : P × ℝ × Phase => G w.1 w.2) z) : z.2 ∈ D (G z.1) :=
    hc.comp (f := fun x => (z.1,x)) z.2 (contDiffAt_const.prodMk contDiffAt_id)
  have hk3 : (3 : ℕ∞ω) ≤ k + 1 := add_le_add_left h.lower 1
  -- Apply ODE stability in the joint variables of parameter and ray data.
  obtain ⟨ht, hl, -⟩ := tendsCAt_flowMap_param
    (k := k) (l := l) (a := p)
    (D := fun b => D (H₀ b)) (D' := fun i b => D (H i b))
    (v := fun b => (H₀ b).velocity) (w := fun i b => (H i b).velocity)
    (h.base.lives y)
    (.of_forall fun _ => good _) (.of_forall fun _ => good _)
    (le_trans (by decide) h.lower) (lt_of_le_of_lt h.upper (by decide)).ne
    (fun u hu => (((h.along u hu y).contDiffAt.of_le hk3).eventually (by decide)).mono
      fun z => mem H₀ z)
    (fun u hu => ((h.along u hu y).eventually_contDiffAt hk3 (by decide)).mono
      fun z => mem (H z.1) z.2)
    (fun u hu => velocity_tends (h.along u hu y))
  have hf := (tendsCAt_fst.fst.prodMk tendsCAt_snd).andThen
    (x := ((p,t),y)) (h.initial y hy)
  have hi := tendsCAt_fst.fst.prodMk
    ((tendsCAt_fixed (c := s)).prodMk (hf.prodMk tendsCAt_fst.snd))
  exact ⟨hi.andThen ht, (tendsto_fst.prodMk hi.tendsto).eventually hl⟩

/-- Joint convergence of the propagated fronts, including time. -/
lemma tends : Front.Tends k l
    (fun i z => (H i z.1).advance s (F i z.1) z.2)
    (fun z => (H₀ z.1).advance s (F₀ z.1) z.2)
    (p,t) :=
  fun y hy => (h.ray y hy).1

lemma tends_fixed : Front.Tends k l
    (fun i b => (H i b).advance s (F i b) t)
    (fun b => (H₀ b).advance s (F₀ b) t) p :=
  h.tends.comp (g₀ := fun b => (b,t)) (q := p) (tendsCAt_id.prodMk tendsCAt_fixed)

omit h [NormedSpace ℝ P] [CompleteSpace P] in
private lemma segment {R : ι → P → ℝ → Prop}
    (hr : ∀ u ∈ uIcc s t, ∀ᶠ z in l ×ˢ 𝓝 (p,u), R z.1 z.2.1 z.2.2) :
    ∀ᶠ z in l ×ˢ 𝓝 (p,t), ∀ v ∈ uIcc s z.2.2, R z.1 z.2.1 v :=
  Evolution.eventually_uIcc (s := s) (t := t)
    tendsto_const_nhds tendsto_snd.snd_nhds fun u hu =>
      have ht : Tendsto (fun z => (z.1.1,z.1.2.1,z.2))
          ((l ×ˢ 𝓝 (p,t)) ×ˢ 𝓝 u) (l ×ˢ 𝓝 (p,u)) :=
        tendsto_fst.fst.prodMk (tendsto_fst.snd.fst_nhds.prodMk_nhds tendsto_snd)
      ht.eventually (hr u hu)

lemma near_cross : ∀ᶠ z in l ×ˢ 𝓝 (p,t), (F z.1 z.2.1).OnSphere →
    (H z.1 z.2.1).Cross s (F z.1 z.2.1) z.2.2 := by
  have hl : ∀ᶠ z in l ×ˢ 𝓝 (p,t), ∀ y, rad y = 1 →
      (H z.1 z.2.1).evol.Lives s (F z.1 z.2.1 y) z.2.2 :=
    uniform compact_unit fun y hy => (h.ray y hy).2
  let R (i : ι) (b : P) (u : ℝ) :=
    let f := (H i b).advance s (F i b) u
    f.OnSphere → f.Regular
  have hr := segment (R := R) (fun u hu =>
    (h.sub hu).tends.regular h.lower (h.base.regular u hu))
  filter_upwards [hl, hr] with z hl hr hs
  have hl' (y) : (H z.1 z.2.1).evol.Lives s (F z.1 z.2.1 y) z.2.2 := by
    simpa using hl _ (rad_hat y)
  exact ⟨hl', fun u hu => hr u hu (fun y =>
    (flow_rad ((good _).uIcc_life (hl' y) hu)).trans (hs y))⟩

lemma near_clear {D} (hd : (H₀ p).Clear s (F₀ p) t (interior D)) :
    ∀ᶠ z in l ×ˢ 𝓝 (p,t), (H z.1 z.2.1).Clear s (F z.1 z.2.1) z.2.2 D := by
  refine segment (R := fun i b u => ∀ y, (u, (H i b).advance s (F i b) u y) ∈ D)
    fun u hu => ?_
  have he : ∀ᶠ z in l ×ˢ 𝓝 (p,u), ∀ y, rad y = 1 →
      (z.2.2, (H z.1 z.2.1).advance s (F z.1 z.2.1) z.2.2 y) ∈ D :=
    uniform compact_unit fun y hy =>
      (tendsto_snd.fst_nhds.snd_nhds.prodMk_nhds ((h.sub hu).tends y hy).tendsto)
        (mem_interior_iff_mem_nhds.mp (hd u hu y))
  filter_upwards [he] with z hz y
  simpa using hz _ (rad_hat y)

lemma near_ride (hb : (H₀ p).Ride s (F₀ p) t W)
    (hW : ∀ u ∈ uIcc s t, ContinuousAt W u) :
    ∀ᶠ z in l ×ˢ 𝓝 (p,t), (F z.1 z.2.1).OnSphere →
      (H z.1 z.2.1).Ride s (F z.1 z.2.1) z.2.2 W := by
  have hc : (H₀ p).Clear s (F₀ p) t (interior (Afloat W)) :=
    fun u hu y => afloat_interior (hW u hu) (hb.clear u hu y)
  filter_upwards [h.near_cross, h.near_clear hc] with z hr hc hs
  exact ⟨hr hs, hc⟩

lemma ride (hb : (H₀ p).Ride s (F₀ p) t W)
    (hW : ∀ u ∈ uIcc s t, ContinuousAt W u) :
    ∀ᶠ z in l ×ˢ 𝓝 p, (F z.1 z.2).OnSphere →
      (H z.1 z.2).Ride s (F z.1 z.2) t W := by
  have ht : Tendsto (fun z => (z.1, z.2, t)) (l ×ˢ 𝓝 p) (l ×ˢ 𝓝 (p,t)) :=
    tendsto_fst.prodMk (tendsto_snd.prodMk_nhds tendsto_const_nhds)
  exact ht.eventually (h.near_ride hb hW)

end Test

variable {H : Ham} {s t : ℝ} {f : Front}

private lemma Cross.test (h : H.Cross s f t) :
    Test 2 (pure ()) (fun _ _ => H) (fun _ => H) s (fun _ _ => f) (fun _ => f) t (0 : ℝ) where
  lower := le_rfl
  upper := by decide
  base := h
  initial := fun y hy => (h.initial.smooth y hy).tendsCAt.snd'
  along := fun u hu y => ((h.sub hu).cd y).tendsCAt.snd'

lemma Cross.eventually (h : H.Cross s f t) :
    ∀ᶠ u in 𝓝 t, H.Cross s f u := by
  have ht : Tendsto (fun u => ((), 0, u)) (𝓝 t) (pure () ×ˢ 𝓝 ((0 : ℝ), t)) :=
    tendsto_const_pure.prodMk (tendsto_const_nhds.prodMk_nhds tendsto_id)
  filter_upwards [ht.eventually h.test.near_cross] with u hu using hu h.initial.sphere

lemma Cross.smooth (h : H.Cross s f t) :
    Front.Smooth 2 (H.advance s f) t :=
  h.test.tends.smooth.comp (g := fun u => (0,u)) (q := t) (contDiffAt_const.prodMk contDiffAt_id)

end Ham

/-!
## Contact form and edge derivatives

For a variation of a characteristic we have
```
  d/dt (δx - p · δn) = Hx (δx - p · δn).
```
This is the key particularly simple part of the variation system.
We use it in two ways:

1. Propagating an isotropic front gives an isotropic front, hence the
   height function solves the desired first-order equation.
2. At a radial trajectory with p=0 (and Hx constant here), the height
   variation is a known positive factor times the initial variation.
   We use this linearization for the template calculation.
-/

namespace Ham

private def form (q a : Phase) : ℝ := a.2.1 - q.2.2 ⬝ᵥ a.1

lemma velocity_form (H : Ham) (t : ℝ) (q : Phase) :
    (H.velocity (t,q)).2.1 - q.2.2 ⬝ᵥ (H.velocity (t,q)).1 = H (t,q) := by
  simp [velocity]

variable {H : Ham} {s t : ℝ} {q : Phase}

/-- Contact identity inside the variational equation. -/
private lemma identity (hd : ContDiffAt ℝ 3 H.val (t,q)) (a : Phase) :
    let v := H.velocity (t,q)
    let da := fderiv ℝ H.velocity (t,q) (0,a)
    da.2.1 - (v.2.2 ⬝ᵥ a.1 + q.2.2 ⬝ᵥ da.1) = H.dx (t,q) * form q a := by
  -- Differentiate velocity_form along a phase line.
  intro v da
  let γ (u : ℝ) := q + u • a
  have dγ : HasDerivAt γ a 0 := d_line q a
  have hγ : γ 0 = q := by simp [γ]
  have dv : HasDerivAt (fun u => H.velocity (t,γ u)) da 0 := by
    have hv : HasFDerivAt H.velocity (fderiv ℝ H.velocity (t,q)) (t,γ 0) := by
      rw [hγ]
      exact ((velocity_cd hd).differentiableAt (by decide)).hasFDerivAt
    exact hv.comp_hasDerivAt (f := fun u => (t,γ u)) 0 ((hasDerivAt_const _ t).prodMk dγ)
  have hl := (d_fst (d_snd dv)).fun_sub (d_dot (d_snd (d_snd dγ)) (d_fst dv))
  simp only [velocity_form, hγ] at hl
  have he := hl.unique (d_val (hd.differentiableAt (by decide)) dγ hγ)
  rw [show (H.velocity (t,q)).1 = -H.dp (t,q) from rfl, dotProduct_neg,
      dotProduct_comm a.2.2] at he
  rw [show v.2.2 = H.dn (t,q) + H.dx (t,q) • q.2.2 from rfl,
      add_dotProduct, smul_dotProduct, smul_eq_mul, form]
  linear_combination he

private lemma velocity_segment (hl : H.evol.Lives s q t) :
    ∀ u ∈ uIcc s t, ContDiffAt ℝ 1 H.velocity (u, H.evol.flow s q u) :=
  fun _ hu => (velocity_cd (flow_cdval (H.good.uIcc_life hl hu))).of_le (by decide)

private lemma d_form (hl : H.evol.Lives s q t) (a : Phase) :
    let z u := form (H.evol.flow s q u) (H.evol.stateDeriv s q u a)
    HasDerivAt z (H.dx (t, H.evol.flow s q t) * z t) t := by
  have dv := flow_d hl
  have da := H.good.hasDerivAt_stateDeriv_apply' hl (velocity_segment hl) a
  dsimp only
  rw [← identity (flow_cdval hl)]
  exact (d_fst (d_snd da)).fun_sub (d_dot (d_snd (d_snd dv)) (d_fst da))

private lemma form_eq (hl : H.evol.Lives s q t) (a : Phase) (g : ℝ → ℝ)
    (hs : form q a = g s)
    (hg : ∀ u ∈ uIcc s t, HasDerivAt g (H.dx (u, H.evol.flow s q u) * g u) u) :
    form (H.evol.flow s q t) (H.evol.stateDeriv s q t a) = g t := by
  let A (u : ℝ) := H.dx (u, H.evol.flow s q u) • ContinuousLinearMap.id ℝ ℝ
  have hc : ContinuousOn A (uIcc s t) := by
    intro u hu
    have hl' := H.good.uIcc_life hl hu
    exact (((dx_cd (flow_cdval hl')).continuousAt.comp_of_eq
      (continuousAt_id.prodMk (flow_d hl').continuousAt) rfl).smul
        continuousAt_const).continuousWithinAt
  exact unique_homogeneous_ode
    (γ := fun u => form (H.evol.flow s q u) (H.evol.stateDeriv s q u a)) (δ := g)
    isPreconnected_uIcc hc
    (fun u hu => (d_form (H.good.uIcc_life hl hu) a).hasDerivWithinAt)
    (fun u hu => (hg u hu).hasDerivWithinAt)
    left_mem_uIcc (by simpa [Evolution.flow_self, Evolution.stateDeriv_self]) right_mem_uIcc

private lemma d_flow_state (hl : H.evol.Lives s q t) :
    HasFDerivAt (fun r => H.evol.flow s r t) (H.evol.stateDeriv s q t) q :=
  H.good.hasFDerivAt_states hl (velocity_segment hl)

/-- Radial linearization, constant-rate case. -/
lemma radial_derivative {γ : ℝ → Phase} {r : ℝ}
    (hd : DifferentiableAt ℝ γ 0) (hr : HasDerivAt (fun u => (γ u).2.1) r 0)
    (he : γ 0 = q)
    (hl : H.evol.Lives s q t) (hs : q.2.2 = 0) (ht : (H.evol.flow s q t).2.2 = 0)
    {c : ℝ} (hc : ∀ u ∈ uIcc s t, H.dx (u, H.evol.flow s q u) = c) :
    HasDerivAt (fun u => (H.evol.flow s (γ u) t).2.1) (Real.exp (c*(t-s)) * r) 0 := by
  subst q
  let a := deriv γ 0
  have da : HasDerivAt γ a 0 := hd.hasDerivAt
  have ha : a.2.1 = r := (d_fst (d_snd da)).unique hr
  have ez := form_eq hl a (fun u => Real.exp (c*(u-s)) * r)
    (by simp [form, hs, ha]) (fun u hu => by
      have := (((hasDerivAt_id' u).sub_const s).const_mul c).exp.mul_const r
      rw [hc u hu]
      rw [show c * (Real.exp (c*(u-s)) * r) = Real.exp (c*(u-s)) * (c*1) * r by ring]
      exact this)
  simp only [form, ht, zero_dotProduct, sub_zero] at ez
  rw [← ez]
  exact d_fst (d_snd ((d_flow_state hl).comp_hasDerivAt (f := γ) 0 da))

variable {f : Front}

lemma Cross.isotropic (h : H.Cross s f t) (hf : f.Isotropic) :
    (H.advance s f t).Isotropic := by
  intro y hy v
  let a := fderiv ℝ f.run y v
  have hs : form (f y) a = 0 := sub_eq_zero.mpr (hf y hy v)
  have ez := form_eq (h.lives y) a (fun _ => 0) hs
    (fun u _ => by rw [mul_zero]; exact hasDerivAt_const u (0:ℝ))
  have hd := ((h.initial.smooth y hy).differentiableAt (by decide)).hasFDerivAt
  have d := (d_flow_state (h.lives y)).comp y hd
  change HasFDerivAt (H.advance s f t).run _ y at d
  rw [d.fderiv]
  exact sub_eq_zero.mp ez

end Ham

/-- Split a derivative into its two slots. -/
lemma d_split {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (g : E × F → G) (x : ℝ → E) (y : ℝ → F) {t : ℝ} {v w : G}
    (hg : DifferentiableAt ℝ g (x t, y t))
    (hx : DifferentiableAt ℝ x t) (hy : DifferentiableAt ℝ y t)
    (hv : HasDerivAt (fun u => g (x u, y t)) v t)
    (hw : HasDerivAt (fun u => g (x t, y u)) w t) :
    HasDerivAt (fun u => g (x u, y u)) (v+w) t := by
  rw [hv.unique (hg.hasFDerivAt.comp_hasDerivAt (f := fun u => (x u, y t)) t
        (hx.hasDerivAt.prodMk (hasDerivAt_const _ _))),
      hw.unique (hg.hasFDerivAt.comp_hasDerivAt (f := fun u => (x t, y u)) t
        ((hasDerivAt_const _ _).prodMk hy.hasDerivAt)),
      ← map_add, show (deriv x t, 0) + (0, deriv y t) = (deriv x t, deriv y t) by simp]
  exact hg.hasFDerivAt.comp_hasDerivAt (f := fun u => (x u, y u)) t
    (hx.hasDerivAt.prodMk hy.hasDerivAt)

namespace Ham

/-- The edge equation (Hamilton-Jacobi), evaluated along any
differentiable curve in time-angle space. -/
lemma Cross.height {H : Ham} {f : Front} {s t : ℝ}
    (h : H.Cross s f t) (hf : f.Isotropic)
    {y : V 3} (hy : rad y = 1)
    {u : ℝ → ℝ} {n : ℝ → V 3} {a du : ℝ} {dn : V 3}
    (hu : HasDerivAt u du a) (hn : HasDerivAt n dn a)
    (heu : u a = t) (hen : n a = (H.advance s f t y).1)
    (hs : ∀ᶠ b in 𝓝 a, rad (n b) = 1) :
    HasDerivAt (fun b => (H.advance s f (u b)).height (n b))
      ((H.advance s f t y).2.2 ⬝ᵥ dn + du * H (t, H.advance s f t y)) a := by
  subst t
  let F := H.advance s f
  let Y (b) := (F (u b)).label (n b)
  have he : Y a = y := by unfold Y; rw [hen]; exact h.final.label_eq hy
  have hY : DifferentiableAt ℝ Y a :=
    (((h.smooth.tends (l := pure ())).label le_rfl h.final
      hs.self_of_nhds).contDiffAt.differentiableAt (by decide)).comp
        (f := fun b => (u b,n b)) a (hu.differentiableAt.prodMk hn.differentiableAt)
  have hd : DifferentiableAt ℝ (fun z => F z.1 z.2) (u a, Y a) := by
    rw [he]; exact (h.smooth y hy).differentiableAt (by decide)
  let q := F (u a) y
  let v := H.velocity (u a,q)
  let w := fderiv ℝ (F (u a)).run y (deriv Y a)
  have d : HasDerivAt (fun b => F (u b) (Y b)) (du • v + w) a := by
    refine d_split (fun z => F z.1 z.2) u Y hd hu.differentiableAt hY ?_ ?_
    · rw [he]
      exact (h.hasDerivAt y).scomp a hu
    · have hw : HasFDerivAt (F (u a)).run (fderiv ℝ (F (u a)).run y) (Y a) := by
        rw [he]
        exact ((h.final.smooth y hy).differentiableAt (by decide)).hasFDerivAt
      exact hw.comp_hasDerivAt (f := Y) a hY.hasDerivAt
  have hen' : dn = du • v.1 + w.1 := by
    refine hn.unique ((d_fst d).congr_of_eventuallyEq ?_)
    filter_upwards [hs, hu.continuousAt.tendsto.eventually h.eventually]
      with b hb hr using (hr.final.fst_label hb).symm
  have hew : w.2.1 = q.2.2 ⬝ᵥ w.1 := h.isotropic hf y hy _
  have hev : v.2.1 - q.2.2 ⬝ᵥ v.1 = H (u a,q) := velocity_form ..
  change HasDerivAt _ (q.2.2 ⬝ᵥ dn + du * H (u a,q)) _
  rw [show q.2.2 ⬝ᵥ dn + du * H (u a,q) = du * v.2.1 + w.2.1 by
    rw [hen', dotProduct_add, dotProduct_smul, smul_eq_mul, hew, ← hev]
    ring]
  exact d_fst (d_snd d)

end Ham

/-!
## Changes of radial and time coordinates

Take the change
```
  t = T(v),   x' = a(v) + b(v) x,   p' = b(v) p,
  H'(v,n,x',p') = ȧ(v) + ḃ(v) x + b(v) Ṫ(v) H(t,n,x,p).
```
Here we show the compatibility of propagation in the two systems.
Importantly the identity need hold just as a germ in phase variables
at fixed time. This allows us also to switch the Hamiltonian extension
when concatenating slabs.

One application will be the long redshift rectangle; another is for
the thin pulse limit, with a time rescaling of the short pulse.
-/

namespace Ham

/-- At a fixed time: map from old phase to new. -/
@[expose] def changePhase (a b : ℝ) (q : Phase) : Phase :=
  (q.1, a + b * q.2.1, b • q.2.2)

variable {H G : Ham}

private lemma velocity_change {a b da db c t v : ℝ} {q : Phase}
    (hb : b ≠ 0)
    (hh : DifferentiableAt ℝ H.val (t,q))
    (hg : DifferentiableAt ℝ G.val (v, changePhase a b q))
    (he : ∀ᶠ r in 𝓝 q,
      G (v, changePhase a b r) = da + db * r.2.1 + b*c * H (t,r)) :
    let w := c • H.velocity (t,q)
    G.velocity (v, changePhase a b q) =
      (w.1, da + (db * q.2.1 + b * w.2.1), b • w.2.2 + db • q.2.2) := by
  let z := (t,q)
  let z' := (v, changePhase a b q)
  -- Phase derivative of the change of variables identity.
  have h (w : Phase) :
      G.dn z' ⬝ᵥ w.1 + b * w.2.1 * G.dx z' + G.dp z' ⬝ᵥ (b • w.2.2) =
      db * w.2.1 + b*c * (H.dn z ⬝ᵥ w.1 + w.2.1 * H.dx z + H.dp z ⬝ᵥ w.2.2) := by
    let γ (s : ℝ) := q + s • w
    have d : HasDerivAt γ w 0 := d_line q w
    have heγ : γ 0 = q := by simp [γ]
    have dx := d_fst (d_snd d)
    have dl : HasDerivAt (fun s => changePhase a b (γ s))
        (w.1, b * w.2.1, b • w.2.2) 0 :=
      (d_fst d).prodMk <| ((dx.const_mul b).const_add a).prodMk ((d_snd (d_snd d)).const_smul b)
    refine (d_val hg dl (congrArg _ heγ)).unique ?_
    have dr := ((dx.const_mul db).const_add da).add ((d_val hh d heγ).const_mul (b*c))
    have ht : Tendsto γ (𝓝 0) (𝓝 q) := heγ ▸ d.continuousAt.tendsto
    exact HasDerivAt.congr_of_eventuallyEq dr (ht.eventually he)
  have hn : G.dn z' = (b*c) • H.dn z := by
    ext i
    simpa using h (Pi.single i 1, 0, 0)
  have hx : G.dx z' * b = db + b*c * H.dx z := by
    rw [mul_comm]
    simpa using h (0,1,0)
  have hp : G.dp z' = c • H.dp z := by
    ext i
    apply mul_left_cancel₀ hb
    simpa [dotProduct_smul, mul_assoc] using h (0, 0, Pi.single i 1)
  have hv : G z' = da + db * q.2.1 + b*c * H z := he.self_of_nhds
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change -G.dp z' = c • (-H.dp z)
    rw [hp, smul_neg]
  · change G z' - (b • q.2.2) ⬝ᵥ G.dp z' =
      da + (db * q.2.1 + b * (c * (H z - q.2.2 ⬝ᵥ H.dp z)))
    rw [hv, hp, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  · change G.dn z' + G.dx z' • (b • q.2.2) =
      b • c • (H.dn z + H.dx z • q.2.2) + db • q.2.2
    rw [hn, smul_smul, hx, smul_smul, smul_add, smul_smul, add_smul]
    abel

variable {s t s' t' : ℝ} {f : Front}

/-- Change coordinates in a propagation. -/
lemma Cross.change (h : H.Cross s f t)
    (T a b : ℝ → ℝ) (hT : T s' = s)
    (hd : ∀ v ∈ uIcc s' t',
      T v ∈ uIcc s t ∧ b v ≠ 0 ∧
      DifferentiableAt ℝ T v ∧ DifferentiableAt ℝ a v ∧ DifferentiableAt ℝ b v)
    (he : ∀ v ∈ uIcc s' t', ∀ y, ∀ᶠ q in 𝓝 (H.advance s f (T v) y),
      let z := (v, changePhase (a v) (b v) q)
      ContDiffAt ℝ 3 G.val z ∧
      G z = deriv a v + deriv b v * q.2.1 + b v * deriv T v * H (T v,q)) :
    let f' := f.affine (a s') (b s')
    G.Cross s' f' t' ∧
    ∀ v ∈ uIcc s' t',
      G.advance s' f' v = (H.advance s f (T v)).affine (a v) (b v) := by
  dsimp only
  refine propagate _ ?_
    (fun v hv => (h.regular _ (hd v hv).1).affine _ _) ?_
  · rw [hT, advance_self]
  intro v hv y
  obtain ⟨ht, hb, hdt, hda, hdb⟩ := hd v hv
  have heg := (he v hv y).self_of_nhds.1
  have hhh := (h.sub ht).cd y
  have heq := velocity_change hb (hhh.differentiableAt (by decide))
    (heg.differentiableAt (by decide)) ((he v hv y).mono fun _ hr => hr.2)
  have dd := ((h.sub ht).hasDerivAt y).scomp v hdt.hasDerivAt
  refine ⟨heg, ?_⟩
  change HasDerivAt _ (G.velocity (v, changePhase (a v) (b v) _)) v
  rw [heq]
  exact (d_fst dd).prodMk <|
    (hda.hasDerivAt.add (hdb.hasDerivAt.mul (d_fst (d_snd dd)))).prodMk
      (hdb.hasDerivAt.smul (d_snd (d_snd dd)))

variable {W W' : ℝ → ℝ}

/-- Move a propagation by an affine time reparametrization, possibly
enlarging the top of the rectangle. -/
lemma Ride.push (h : H.Ride 0 f t W) (ht : 0 ≤ t) (a L : ℝ) (hL : 0 < L)
    (hle : ∀ u ∈ Icc 0 t, W u ≤ W' (a + L*u))
    (he : ∀ u ∈ Icc 0 t, ∀ q, (u,q) ∈ Afloat W → q.1 ≠ 0 →
      ContDiffAt ℝ 3 H.val (u,q) →
      ContDiffAt ℝ 3 G.val (a + L*u,q) ∧
      H (u,q) = L * G (a + L*u,q)) :
    G.Ride a f (a + L*t) W' ∧ ∀ u ∈ Icc 0 t,
      G.advance a f (a + L*u) = H.advance 0 f u := by
  let T (v : ℝ) := (v-a) / L
  have hle' : a ≤ a + L*t := le_add_of_nonneg_right (mul_nonneg hL.le ht)
  have hT v (hv : v ∈ uIcc a (a+L*t)) : T v ∈ Icc 0 t := by
    rw [uIcc_of_le hle'] at hv
    exact ⟨div_nonneg (sub_nonneg.mpr hv.1) hL.le, (div_le_iff₀ hL).mpr (by linarith [hv.2])⟩
  have e (v) : a + L*T v = v := by unfold T; field_simp; ring
  have hd (v) : HasDerivAt T L⁻¹ v := by
    simpa using (((hasDerivAt_id' v).sub_const a).div_const L)
  have hm v (hv : v ∈ uIcc a (a+L*t)) : T v ∈ uIcc 0 t := by
    rw [uIcc_of_le ht]
    exact hT v hv
  have hc : G.Cross a f (a+L*t) ∧ ∀ v ∈ uIcc a (a+L*t),
      G.advance a f v = H.advance 0 f (T v) := by
    -- use change of coordinates
    suffices G.Cross a (f.affine 0 1) (a+L*t) ∧ ∀ v ∈ uIcc a (a+L*t),
        G.advance a (f.affine 0 1) v = (H.advance 0 f (T v)).affine 0 1 by
      simpa only [Front.affine_id]
    refine h.toCross.change T (fun _ => 0) (fun _ => 1) (by simp [T])
      (fun v hv => ⟨hm v hv, one_ne_zero, (hd v).differentiableAt,
        differentiableAt_const _, differentiableAt_const _⟩) ?_
    intro v hv y
    let q := H.advance 0 f (T v) y
    have hu := hm v hv
    have hz := h.clear _ hu y
    have ha : ∀ᶠ r in 𝓝 q, (T v,r) ∈ Afloat (fun _ => W (T v)) := by
      -- Freeze W; no continuity in time needed.
      have hi := afloat_interior (W := fun _ => W (T v)) continuousAt_const hz
      exact (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
        (mem_interior_iff_mem_nhds.mp hi)
    have hn : ∀ᶠ r in 𝓝 q, r.1 ≠ 0 :=
      continuousAt_fst.eventually_ne (nz ((h.regular _ hu).sphere y))
    have hs : ∀ᶠ r in 𝓝 q, ContDiffAt ℝ 3 H.val (T v,r) :=
      (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
        (((h.toCross.sub hu).cd y).eventually (by decide))
    filter_upwards [ha, hn, hs] with r ha hn hs
    have hg := he _ (hT v hv) r ha hn hs
    rw [e] at hg
    simpa [changePhase, (hd v).deriv, hg.2, hL.ne'] using hg.1
  refine ⟨⟨hc.1, ?_⟩, ?_⟩
  · intro v hv y
    have hle'' := hle _ (hT v hv)
    rw [e] at hle''
    rw [hc.2 v hv]
    have hz := h.clear _ (hm v hv) y
    exact ⟨hz.1, hz.2.trans_le hle''⟩
  · intro u hu
    have hv : a+L*u ∈ uIcc a (a+L*t) := by
      rw [uIcc_of_le hle']
      exact ⟨le_add_of_nonneg_right (mul_nonneg hL.le hu.1),
        by gcongr; exact hu.2⟩
    rw [hc.2 _ hv, show T (a+L*u) = u by unfold T; field_simp; ring]

end Ham

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge
