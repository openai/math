module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Bill
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTorBall
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.PacketBasic

/-!
# Slice norms and pointwise domination

`OTor` packages a budgeted torus L² bound, including continuity and
periodicity membership. We give elementary algebra, scalarization,
and domination estimates, and relate to `Stat.Slice`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat

set_option autoImplicit false

public section
noncomputable section

open scoped Extensions.Matrix

open Ultra Micro
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {n : ℕ} {b b' : Budget} {f g : Hy (V n → E)} {u : Hy (V n → F)}
variable {r s : Hy ℝ}

/-- A continuous periodic field, L² bounded (budgeted). -/
abbrev OTor (b : Budget) (f : Hy (V n → E)) (r : Hy ℝ) : Prop :=
  GBound b.Bound (torGauge 1) f r

namespace OTor

theorem valid : EvValid (torGauge (n := n) (E := E) 1) := .of_forall (torGauge_valid _)

theorem trans (h : OTor b f r) (hrs : r ≲[b] s) : OTor b f s :=
  GBound.trans h hrs

theorem mono (h : OTor b f r) (hb : b ≤ b') : OTor b' f r :=
  GBound.mono h hb

theorem congr (h : OTor b f r) (e : Ev (f = g)) : OTor b g r :=
  GBound.congr h e

theorem per (h : OTor b f r) : Ev (TPer f) :=
  let ⟨_, hf, _⟩ := h
  hf.mono fun hf => TorBall.per hf

theorem continuous (h : OTor b f r) : Ev (Continuous f) :=
  let ⟨_, hf, _⟩ := h
  hf.mono fun hf => TorBall.continuous hf

theorem zero : OTor b (n := n) (E := E) 0 r := valid.zero

theorem add (h : OTor b f r) (h' : OTor b g r) : OTor b (f + g) r := valid.add h h'

theorem neg (h : OTor b f r) : OTor b (-f) r := valid.neg h

theorem sub (h : OTor b f r) (h' : OTor b g r) : OTor b (f - g) r := valid.sub h h'

theorem sum {ι : Type*} {S : Finset ι} {v : Hy (ι → V n → E)}
    (h : ∀ i ∈ S, OTor b (v i) r) : OTor b (∑ i ∈ S, v i) r := valid.sum h

theorem rsmul (h : OTor b f r) {a : Hy ℝ} (ha : a ≲[b] s) :
    OTor b (a • f) (s * r) := valid.smul ha h

private theorem fixed (a : ℝ) (h : r ≲[b] s) : a * r ≲[b] s :=
  (b.of_bound (.const_mul _ .rfl)).trans h

theorem clm (h : OTor b f r) {L : Hy (E →L[ℝ] F)} (hL : ‖L‖ ≲[b] s) :
    OTor b (L ∘ f) (s * r) :=
  let ⟨_, hf, hr⟩ := h
  ⟨_, hf.mono (fun hf => TorBall.clm hf _), hL.mul hr⟩

theorem post (h : OTor b f r) (L : E →L[ℝ] F) : OTor b (L ∘ f) r :=
  let ⟨_, hf, hr⟩ := h
  ⟨_, hf.mono (fun hf => TorBall.clm hf _), fixed _ hr⟩

theorem of_bound (hp : Ev (TPer f)) (hc : Ev (Continuous f))
    (h : ∀ x : Hy (V n), ‖f x‖ ≲[b] r) : OTor b f r := by
  obtain ⟨C, hC, _, g⟩ := b.uniform (fun _ => True) (fun x => ‖f x‖) (fun _ => r)
    (fun x _ => h x)
  refine ⟨_, ?_, GRel.scale (b.bound_one.mpr hC) r⟩
  filter_upwards [hp, hc, g] with _ hp hc g using
    torBall_of_bound hp hc (fun x => (le_abs_self _).trans (g x trivial))

theorem norm [FiniteDimensional ℝ E] (h : OTor b f r) :
    OTor b (fun x => ‖f x‖) r :=
  let ⟨_, hf, hr⟩ := h
  ⟨_, hf.mono (fun hf => TorBall.one_norm hf), fixed _ hr⟩

theorem dom_mul [FiniteDimensional ℝ E] (h : OTor b f r)
    (hp : Ev (TPer u)) (hc : Ev (Continuous u))
    (g : ∀ x : Hy (V n), ‖u x‖ ≲[b] s * ‖f x‖) :
    OTor b u (s * r) := by
  obtain ⟨C, hC, hCpos, hg⟩ := b.uniform (fun _ => True) (fun x => ‖u x‖)
    (fun x => s * ‖f x‖) (fun x _ => g x)
  have hs := h.rsmul (GRel.scale (b.bound_one.mpr hC) s)
  obtain ⟨_, hf, hr⟩ := hs
  refine ⟨_, ?_, fixed (frameCost E) hr⟩
  filter_upwards [hf, hp, hc, hg, hCpos] with _ hf hp hc hg hCpos
  refine TorBall.one_dom hf hp hc (fun x => ?_)
  rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos hCpos]
  simpa only [abs_mul, abs_norm, mul_assoc] using hg x trivial

theorem dom [FiniteDimensional ℝ E] (h : OTor b f r)
    (hp : Ev (TPer u)) (hc : Ev (Continuous u))
    (g : ∀ x : Hy (V n), ‖u x‖ ≲[b] ‖f x‖) :
    OTor b u r := by
  simpa only [one_mul] using h.dom_mul (s := 1) hp hc
    (fun x => by simpa only [one_mul] using g x)

/-! ## Scalarization -/

theorem project (h : OTor b f r) (L : E →L[ℝ] ℂ) :
    OBall b 1 (analyze (L ∘ f)) r :=
  let ⟨_, hf, hr⟩ := h.post L
  ⟨_, hf.mono TorBall.analyze_ball, fixed _ hr⟩

theorem of_analyze {v : Hy (V n → ℂ)} (hp : Ev (TPer v)) (hc : Ev (Continuous v))
    (h : OBall b 1 (analyze v) r) : OTor b v r := by
  obtain ⟨_, hf, hr⟩ := h
  refine ⟨_, ?_, hr⟩
  filter_upwards [hp, hc, hf] with _ hp hc hf using Ball.torBall hf hp hc (fun _ => rfl)

theorem analyze_cost {v : Hy (V n → ℂ)} (h : OTor b v r) : OBall b 1 (analyze v) r :=
  h.project (.id ℝ ℂ)

theorem of_basis {ι : Type*} [Fintype ι] (B : Module.Basis ι ℝ E)
    (h : ∀ i, OTor b (fun x => B.coord i (f x)) r) : OTor b f r := by
  have hi i := (h i).post ((ContinuousLinearMap.id ℝ ℝ).smulRight (B i))
  refine (OTor.sum (fun i (_ : i ∈ Finset.univ) => hi i)).congr (.of_forall ?_)
  intro _
  funext x
  rw [Finset.sum_apply]
  exact B.sum_repr _

theorem of_project [FiniteDimensional ℝ E] (hp : Ev (TPer f)) (hc : Ev (Continuous f))
    (h : ∀ L : E →L[ℝ] ℂ, OBall b 1 (analyze (L ∘ f)) r) : OTor b f r := by
  refine of_basis (Module.finBasis ℝ E) (fun i => ?_)
  let L := Complex.ofRealCLM.comp ((Module.finBasis ℝ E).coord i).toContinuousLinearMap
  exact (of_analyze (hp.mono fun hp => hp.map _) (hc.mono fun hc => L.continuous.comp hc)
    (h L)).post Complex.reCLM

theorem pi_iff {ι : Type*} [Fintype ι] {G : ι → Type*}
    [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)]
    {v : Hy (V n → (i : ι) → G i)} :
    OTor b v r ↔ ∀ i, OTor b (fun x => v x i) r := by
  classical
  refine ⟨fun h i => h.post (ContinuousLinearMap.proj i), fun h => ?_⟩
  have hi i := (h i).post (ContinuousLinearMap.single ℝ G i)
  refine (OTor.sum (fun i (_ : i ∈ Finset.univ) => hi i)).congr (.of_forall ?_)
  intro _
  funext x
  rw [Finset.sum_apply]
  exact Finset.univ_sum_single _

theorem matrix_iff {I J : Type*} [Fintype I] [Fintype J]
    {v : Hy (V n → Matrix I J E)} :
    OTor b v r ↔ ∀ i j, OTor b (fun x => v x i j) r :=
  (@pi_iff _ _ _ I _ (fun _ => J → E) _ _ v).trans (forall_congr' fun _ => pi_iff)

variable {I : Type} [Fintype I] {v : Hy (V n → I → ℂ)}

theorem vanalyze_cost (h : OTor b v r) : OBall b 1 (vanalyze v) r :=
  let ⟨_, hf, hr⟩ := h
  ⟨_, hf.mono TorBall.vanalyze_ball, fixed _ (fixed _ hr)⟩

theorem of_vanalyze (hp : Ev (TPer v)) (hc : Ev (Continuous v))
    (h : OBall b 1 (vanalyze v) r) : OTor b v r := by
  obtain ⟨_, hf, hr⟩ := h
  refine ⟨_, ?_, hr⟩
  filter_upwards [hp, hc, hf] with _ hp hc hf using Ball.torBall_vec hf hp hc (fun _ => rfl)

end OTor

/-! ## Spacetime slices -/

namespace Slice

variable {v : Hy (V (n+1) → E)}

theorem of_otor (h : ∀ t : Hy ℝ, OTor b (fun x => v (tx t x)) r) :
    Slice b v r := fun L t => (h t).project L

theorem otor [FiniteDimensional ℝ E] (h : Slice b v r) (hp : Ev (TPer v))
    (hc : Ev (Continuous v)) (t : Hy ℝ) : OTor b (fun x => v (tx t x)) r :=
  OTor.of_project (hp.mono fun hp => slicePer hp _)
    (hc.mono fun hc => hc.comp ((txCLE n).continuous.comp
      (continuous_const.prodMk continuous_id))) (fun L => h L t)

end Slice

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat
