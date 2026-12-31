module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APIPrimer

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPath
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix

/-!
# Threading a compact temporal box

For ADd1 and ADd3. Although we always work in a single Cartesian chart near the
compactum, and time is temporal, verticals needn't be timelike. For the compact
evolution we want verticals timelike; also for excising the piece below a spacelike
marker we want a well-behaved projection to the bottom.
A `Rail` gives an auxiliary diffeomorphism straightening a timelike threading; it
doesn't change the time or the bottom labels.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Filter Set Matrix
open scoped Topology ContDiff

/-- `go` sends straight to original coordinates. Use `Rail.Works` on a compactum
to have verticals timelike. -/
structure Rail where
  go : V 4 → V 4
  back : V 4 → V 4
  go_back : ∀ p, go (back p) = p
  back_go : ∀ q, back (go q) = q
  go_cd : ContDiff ℝ ∞ go
  back_cd : ContDiff ℝ ∞ back
  go_time : ∀ q, go q 0 = q 0
  go_bottom : ∀ x, go (tx 0 x) = tx 0 x

namespace Rail
open SmoothBranching.Extensions

attribute [simp] go_back back_go go_time go_bottom

variable (r : Rail)

/-- Projection to bottom spatial coordinates. -/
def proj (p : V 4) : V 3 := sp (r.back p)

/-- Point on thread through p. -/
def atT (p : V 4) (t : ℝ) : V 4 := r.go (tx t (r.proj p))

def vel (p : V 4) : V 4 := pd 0 r.go (r.back p)

/-- Thread timelike at p. -/
def Works (g : V 4 → Mat 4 4) (p : V 4) : Prop :=
  bil (g p) (r.vel p) (r.vel p) < 0

variable (p q : V 4) (t : ℝ) (x : V 3)

@[simp] lemma back_time : r.back p 0 = p 0 := by rw [← r.go_time (r.back p), r.go_back]

@[simp] lemma back_bottom : r.back (tx 0 x) = tx 0 x := by
  simpa using r.back_go (tx 0 x)

@[simp] lemma proj_go : r.proj (r.go q) = sp q := by simp [proj]

@[simp] lemma back_atT : r.back (r.atT p t) = tx t (r.proj p) := r.back_go _

@[simp] lemma proj_bottom : r.proj (tx 0 x) = x := by simp [proj]

@[simp] lemma proj_atT : r.proj (r.atT p t) = r.proj p := by simp [atT]

@[simp] lemma atT_zero : r.atT p 0 = tx 0 (r.proj p) := r.go_bottom _

@[simp] lemma atT_time : r.atT p t 0 = t := by simp [atT]

lemma back_eq : r.back p = tx (p 0) (r.proj p) := by
  rw [← r.back_time p, proj, tx_sp]

@[simp] lemma atT_self : r.atT p (p 0) = p := by rw [atT, ← r.back_eq, r.go_back]

lemma proj_cd : ContDiff ℝ ∞ r.proj := contDiff_sp.comp r.back_cd

lemma atT_cd : ContDiff ℝ ∞ (fun z : V 4 × ℝ => r.atT z.1 z.2) :=
  r.go_cd.comp (contDiff_snd.tx (r.proj_cd.comp contDiff_fst))

lemma go_diff : Differentiable ℝ r.go := r.go_cd.differentiable (by decide)
lemma back_diff : Differentiable ℝ r.back := r.back_cd.differentiable (by decide)

lemma vel_cd : ContDiff ℝ ∞ r.vel :=
  (r.go_cd.pd 0 (by decide)).comp r.back_cd

lemma hasDerivAt_atT : HasDerivAt (r.atT p) (r.vel (r.atT p t)) t := by
  rw [vel, back_atT]
  exact hasDerivAt_tx_left (r.go_diff _)

lemma jac_go_back : jacmat r.go (r.back p) * jacmat r.back p = 1 := by
  rw [← jacmat_comp (r.go_diff _) (r.back_diff _),
    show r.go ∘ r.back = id from funext r.go_back, jacmat_id]

lemma jac_back_go : jacmat r.back (r.go q) * jacmat r.go q = 1 := by
  rw [← jacmat_comp (r.back_diff _) (r.go_diff _),
    show r.back ∘ r.go = id from funext r.back_go, jacmat_id]

lemma det_go : (jacmat r.go q).det ≠ 0 :=
  det_ne_zero_of_left_inverse (r.jac_back_go q)

lemma det_back : (jacmat r.back p).det ≠ 0 :=
  det_ne_zero_of_left_inverse (r.jac_go_back p)

private lemma jac_time {y : V 4 → V 4} (hy : DifferentiableAt ℝ y p)
    (ht : ∀ q, y q 0 = q 0) (v : V 4) : (jacmat y p *ᵥ v) 0 = v 0 := by
  rw [jacmat_mulVec]
  change ((ContinuousLinearMap.proj (0 : Fin 4)).comp (fderiv ℝ y p)) v = _
  rw [← fderiv_apply hy, funext ht]
  exact congrArg (fun L : V 4 →L[ℝ] ℝ => L v)
    (ContinuousLinearMap.proj (0 : Fin 4)).fderiv

lemma jac_go_time (v : V 4) : (jacmat r.go q *ᵥ v) 0 = v 0 :=
  jac_time q (r.go_diff _) r.go_time v

lemma jac_back_time (v : V 4) : (jacmat r.back p *ᵥ v) 0 = v 0 :=
  jac_time p (r.back_diff _) r.back_time v

lemma vel_eq : r.vel p = jacmat r.go (r.back p) *ᵥ Pi.single 0 1 := by
  rw [jacmat_mulVec]
  rfl

@[simp] lemma vel_time : r.vel p 0 = 1 := by rw [vel_eq, jac_go_time, Pi.single_eq_same]

lemma jac_proj (v : V 4) : jacmat r.proj p *ᵥ v = sp (jacmat r.back p *ᵥ v) := by
  rw [jacmat_mulVec, jacmat_mulVec]
  change (fderiv ℝ (spCLM 3 ∘ r.back) p) v = _
  rw [fderiv_comp p (spCLM 3).differentiableAt (r.back_diff _), (spCLM 3).fderiv]
  rfl

variable {r p x} {g : V 4 → Mat 4 4} {v : V 4}

lemma Works.eventually (h : r.Works g p) (hg : ContinuousAt g p) :
    ∀ᶠ p in 𝓝 p, r.Works g p :=
  (hg.bil r.vel_cd.continuous.continuousAt r.vel_cd.continuous.continuousAt).eventually
    (gt_mem_nhds h)

lemma Works.proj_ne (h : r.Works g p) (hne : v ≠ 0) (hv : 0 ≤ bil (g p) v v) :
    jacmat r.proj p *ᵥ v ≠ 0 := by
  intro hz
  rw [jac_proj] at hz
  have e : jacmat r.back p *ᵥ v = v 0 • Pi.single 0 1 := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one,
      ← tx_sp (jacmat r.back p *ᵥ v), hz, jac_back_time, tx_single_zero]
  have e' : v = v 0 • r.vel p := by
    rw [vel_eq, ← mulVec_smul, ← e, mulVec_mulVec, jac_go_back, one_mulVec]
  have hn : v 0 ≠ 0 := fun hc => hne (e'.trans <| by rw [hc, zero_smul])
  rw [e', bil_smul_left, bil_smul_right, ← mul_assoc] at hv
  exact (mul_neg_of_pos_of_neg (mul_self_pos.2 hn) h).not_ge hv

/-- Projection along the thread is nonsingular on spacelike (or null) markers. -/
lemma Works.det_proj_comp {f : V 3 → V 4}
    (h : r.Works g (f x)) (hf : DifferentiableAt ℝ f x)
    (ht : ∀ v : V 3, v ≠ 0 → jacmat f x *ᵥ v ≠ 0 ∧
      0 ≤ bil (g (f x)) (jacmat f x *ᵥ v) (jacmat f x *ᵥ v)) :
    (jacmat (r.proj ∘ f) x).det ≠ 0 := by
  intro hz
  obtain ⟨v,hv,hz⟩ := exists_mulVec_eq_zero_iff.mpr hz
  rw [jacmat_comp (r.proj_cd.differentiable (by decide) _) hf, ← mulVec_mulVec] at hz
  exact h.proj_ne (ht v hv).1 (ht v hv).2 hz

lemma atT_of_proj_eq {q : V 4} (e : r.proj p = r.proj q) :
    r.atT p (q 0) = q := by rw [atT, e, ← atT, atT_self]

lemma Works.time (h : r.Works g p) :
    (Lor.ofSlice g).time p (r.vel p) := ⟨h, by simp⟩

end Rail

/-- Threading and downward-closure API, including the basic fact
that model compacts have no inflow away from the bottom. -/
class RailAPI : Prop where
  /-- Straighten the verticals for evolution or excision. -/
  exists_rail {K : Set (V 4)} {g : V 4 → Mat 4 4}
    (compact : IsCompact K)
    (good : ∀ p ∈ K, ContinuousAt g p ∧ Sliced (g p)) :
    ∃ r : Rail, ∀ p ∈ K, r.Works g p
  /-- Downward-closed regions contain the whole vertical segment to the bottom. -/
  vertical {K : Set (V 4)} {g : V 4 → Mat 4 4} {r : Rail}
    (closed : IsClosed K)
    (continuous : ∀ p ∈ K, ContinuousAt g p)
    (sliced : ∀ p ∈ K, ∀ᶠ q in 𝓝 p, Sliced (g q))
    (down : ∀ p ∈ K, 0 < p 0 → ∃ U ∈ 𝓝 p, ∀ q, (Lor.ofSlice g).Causal U q p → q ∈ K)
    (works : ∀ p ∈ K, r.Works g p)
    {p : V 4} (hp : p ∈ K) {t : ℝ} (ht : t ∈ Icc 0 (p 0)) :
    r.atT p t ∈ K
  model_down {m : Model} {k} (hm : m.Valid k) :
    ∀ p ∈ m.K, 0 < p 0 → ∃ U ∈ 𝓝 p, ∀ q, (Lor.ofSlice m.f.g).Causal U q p → q ∈ m.K

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit
