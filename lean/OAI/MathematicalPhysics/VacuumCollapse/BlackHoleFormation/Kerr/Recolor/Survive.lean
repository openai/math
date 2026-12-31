module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.RecolorSetup

/-!
# Uniform survival and bounds up to target points

Parametrize characteristics by `s` from 0 to 1, at remaining time
`(1-s)^2` times total duration. Their boundary depth `x` dominates both
`(1-s)^2` and final depth, so recentering around the target gives good
probes along the characteristics. Moreover the speed factor `(1-s)`
pays for a connection growth of order inverse square root of depth.

The evolution state is a point in the source coordinates and a gauge
matrix. Up to any point reached for all labels, apply the basic
finite-jet Gronwall argument of `Follow`. At a bootstrap test (aggregate
jet differences infinitesimal), the state jets are controlled at the
current comparison rates furnished by `Follow`. Crucially the gauge-depth
identity of the recoloring construction then makes the source paths good
probes too. Thus we have the needed RHS control. The resulting trajectory
bounds also serve as continuation bounds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Recolor

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open SmoothBranching.Ultra Filter Set
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastCLM
open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix
open SmoothBranching.Cartan SmoothBranching.CEFE

/-!
## Following finite jets through an evolution
-/

section

namespace Follow

variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev Seg := Icc (0 : ℝ) 1

section Gronwall

private lemma basic {f v : Hy (ℝ → F)} {t d : Hy ℝ} (ht : Ev (t ∈ Seg))
    (hf : Ev (f 0 = 0 ∧ ∀ s ∈ Icc 0 t, HasDerivAt f (v s) s))
    (h : ∀ s : Hy ℝ, Ev (s ∈ Icc 0 t) → ‖v s‖ ≲ |d| + ‖f s‖) : ‖f t‖ ≲ d := by
  obtain ⟨K, hK, hv⟩ := uniformizeBound (fun s => s ∈ Icc 0 t) (fun s => ‖v s‖)
    (fun s => |d| + ‖f s‖) h
  refine ⟨Real.exp K, Real.exp_pos _, ?_⟩
  filter_upwards [ht, hf, hv] with _ ht hf hv
  have g : ‖f t‖ ≤ gronwallBound 0 K (K * |d|) |t - 0| :=
    norm_le_gronwall
      (by rw [uIcc_of_le ht.1]; exact fun s hs => (hf.2 s hs).hasDerivWithinAt)
      (by rw [hf.1, norm_zero])
      (by
        rw [uIcc_of_le ht.1]
        intro s hs
        specialize hv s hs
        rw [abs_norm, abs_of_nonneg (by positivity), mul_add, add_comm] at hv
        exact hv)
  rw [sub_zero, abs_of_nonneg ht.1, gronwallBound_of_K_ne_0 hK.ne'] at g

  dsimp only at g
  rw [zero_mul, zero_add, mul_div_cancel_left₀ _ hK.ne'] at g
  rw [abs_norm, mul_comm]
  exact g.trans <| mul_le_mul_of_nonneg_left
    ((sub_le_self _ zero_le_one).trans <| Real.exp_le_exp.mpr (mul_le_of_le_one_right hK.le ht.2))
    (abs_nonneg _)

variable [Finite ι]

private lemma room {d : Hy (ι → ℝ)} (hd : ∀ i, d i ≺ 1) :
    ∃ δ : Hy ℝ, Ev (0 < δ) ∧ δ ≺ 1 ∧ ∀ i, d i ≺ δ := by
  let s (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have p n : 0 < s n := by unfold s; positivity
  obtain ⟨N, hN, h⟩ := overspill (fun n => ∀ i, |d i| ≤ s n * s n) fun n =>
    eventually_all.mpr fun i => by
      simpa only [Ev, abs_one, mul_one] using (hd i).little (mul_pos (p n) (p n))
  have sm : s N ≺ 1 := near_zero_iff.mp (hN.map tendsto_one_div_add_atTop_nhds_zero_nat)
  refine ⟨s N, Ev.of_forall (p N), sm, fun i => ?_⟩
  calc d i ≲ s N * s N := Bound.of_abs_le <| h.mono fun h => (h i).trans (le_abs_self _)
       _ ≺ 1 * s N := sm.mul_bound .rfl (Ev.of_forall (p N).ne')
       _ ≲ s N := by simp [Bound.rfl]

private lemma many {f v : Hy (ι → ℝ → F)} {d : Hy (ι → ℝ)} {t : Hy ℝ}
    (hd : ∀ i, d i ≺ 1) (ht : Ev (t ∈ Seg))
    (hf : Ev (∀ i, f i 0 = 0 ∧ ∀ s ∈ Icc 0 t, HasDerivAt (f i) (v i s) s))
    (h : ∀ s : Hy ℝ, Ev (s ∈ Icc 0 t) → (∀ i, ‖f i s‖ ≺ 1) →
      ∀ i, ‖v i s‖ ≲ |d i| + ‖f i s‖) :
    ∀ i, ‖f i t‖ ≲ d i := by
  obtain ⟨δ, hδ, sm, room⟩ := room hd
  have step (r : Hy ℝ) (hr : Ev (r ∈ Icc 0 t))
      (cap : Ev (∀ s ∈ Icc 0 r, ∀ i, ‖f i s‖ ≤ δ)) (i : ι) : ‖f i r‖ ≲ d i := by
    refine basic (v := v i) ((hr.and ht).mono fun e => ⟨e.1.1, e.1.2.trans e.2.2⟩)
      ((hf.and hr).mono fun e => ⟨(e.1 i).1, fun s hs => (e.1 i).2 s ⟨hs.1, hs.2.trans e.2.2⟩⟩)
      fun s hs => h s ((hs.and hr).mono fun e => ⟨e.1.1, e.1.2.trans e.2.2⟩) (fun j => ?_) i
    exact (Bound.of_le (Ev.of_forall (norm_nonneg _))
      ((hs.and cap).mono fun e => e.2 s e.1 j)).trans_strict sm
  have gain : Ev (∀ r ∈ Icc 0 t, (∀ s ∈ Icc 0 r, ∀ i, ‖f i s‖ ≤ δ) → ∀ i, ‖f i r‖ < δ) := by
    refine ev_forall.mpr fun r => ev_imp.mpr fun hr => ev_imp.mpr fun cap =>
      eventually_all.mpr fun i => ?_
    filter_upwards [((step r hr cap i).trans_strict (room i)).lt, hδ] with _ h hδ
    rwa [abs_norm, abs_of_pos hδ] at h
  refine step t (ht.mono fun ht => ⟨ht.1, le_rfl⟩) ?_
  filter_upwards [ht, hδ, hf, gain] with _ ht hδ hf gain
  refine Evolution.bootstrap isPreconnected_Icc (left_mem_Icc.mpr ht.1)
    (fun s => ∀ i, ‖f i s‖ ≤ δ) ?_ ?_ ?_
  · intro i; rw [(hf i).1, norm_zero]; exact hδ.le
  · intro r hr cap
    rw [uIcc_of_le hr.1] at cap
    exact eventually_all.mpr fun i =>
      ((hf i).2 r hr).continuousAt.norm.continuousWithinAt (ge_mem_nhds (gain r hr cap i))
  · exact fun r hr freq i => le_of_tendsto_of_frequently
      ((hf i).2 r hr).continuousAt.norm.continuousWithinAt
      (freq.mono fun _ h => h _ right_mem_uIcc i)

end Gronwall

structure Moves (f : ℝ → E → F) (s : ℝ) (v : E → F) : Prop where
  smooth : ContDiffAt ℝ ∞ (Function.uncurry f) (s, 0)
  velocity : ∀ᶠ y in 𝓝 0, HasDerivAt (fun t => f t y) (v y) s

namespace Moves

variable {f : ℝ → E → F} {s : ℝ} {v : E → F}

lemma slice (h : Moves f s v) : ContDiffAt ℝ ∞ (f s) 0 :=
  h.smooth.comp (f := fun y => (s, y)) 0 (contDiffAt_const.prodMk contDiffAt_id)

private lemma right {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : ℝ × E → G} {t : ℝ} {y : E} (d : DifferentiableAt ℝ g (t, y)) :
    HasFDerivAt (fun z => g (t, z)) ((fderiv ℝ g (t, y)).comp (ContinuousLinearMap.inr ℝ ℝ E)) y :=
  d.hasFDerivAt.comp y ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))

private lemma left {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : ℝ × E → G} {t : ℝ} {y : E} (d : DifferentiableAt ℝ g (t, y)) :
    HasDerivAt (fun r => g (r, y)) (fderiv ℝ g (t, y) (1, 0)) t :=
  d.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t y))

private lemma commute (h : Moves f s v) : Moves (fun t => fderiv ℝ (f t)) s (fderiv ℝ v) := by
  let D := fderiv ℝ (Function.uncurry f)
  let DF := (ℝ × E →L[ℝ] F)
  let r : DF →L[ℝ] (E →L[ℝ] F) :=
    ContinuousLinearMap.precomp F (ContinuousLinearMap.inr ℝ ℝ E)
  let l : DF →L[ℝ] F := ContinuousLinearMap.apply ℝ F (1, 0)
  have er : Function.uncurry (fun t => fderiv ℝ (f t)) =ᶠ[𝓝 (s, 0)] r ∘ D :=
    (oftenDiff h.smooth).mono fun _ d => (right d).fderiv
  have smoothD := smoothDer h.smooth
  refine ⟨(r.contDiff.comp_contDiffAt _ smoothD).congr_of_eventuallyEq er, ?_⟩
  have el : v =ᶠ[𝓝 0] fun z => l (D (s, z)) :=
    (h.velocity.and ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
      (oftenDiff h.smooth))).mono fun _ e => e.1.unique (left e.2)
  have cd := (h.smooth.of_le (WithTop.coe_le_coe.mpr le_top : (2 : ℕ∞ω) ≤ ∞)).eventually (by simp)
  have ev := ((oftenDiff smoothD).and cd).and er.eventually_nhds
  filter_upwards [((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually ev), el.eventually_nhds]
    with y ey el
  have dt := r.hasFDerivAt.comp_hasDerivAt _ (left ey.1.1)
  have dx := l.hasFDerivAt.comp _ (right ey.1.1)

  have e : fderiv ℝ v y = r (fderiv ℝ D (s, y) (1, 0)) :=
    (dx.congr_of_eventuallyEq el).fderiv.trans (ContinuousLinearMap.ext fun w =>
      ey.1.2.isSymmSndFDerivAt (by norm_num) (0, w) (1, 0))
  rw [e]
  exact dt.congr_of_eventuallyEq ((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually ey.2)

lemma iter (h : Moves f s v) (k : ℕ) :
    HasDerivAt (fun t => iteratedFDeriv ℝ k (f t) 0) (iteratedFDeriv ℝ k v 0) s := by
  induction k generalizing F with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.hasFDerivAt.comp_hasDerivAt _
      h.velocity.self_of_nhds
  | succ k ih =>
    simp only [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
    exact (continuousMultilinearCurryRightEquiv' ℝ k E F).symm.hasFDerivAt.comp_hasDerivAt _
      (ih h.commute)

end Moves

def pack (k : ℕ) (g : E → F) (j : Fin (k+1)) := iteratedFDeriv ℝ j.val g 0

lemma Moves.packD {f : ℝ → E → F} {s : ℝ} {v : E → F} (h : Moves f s v) (k : ℕ) :
    HasDerivAt (fun t => pack k (f t)) (pack k v) s :=
  hasDerivAt_pi.mpr fun j => h.iter j.val

variable {g : Hy (ι → E → F)} {ρ : Rate ι} {k : ℕ}

private lemma packed (h : FJet ρ.d k 1 g (fun _ => 0)) :
    TVal ρ.d 1 (fun i => pack k (g i)) :=
  TVal.pi fun j => h.iter (Nat.le_of_lt_succ j.isLt)

private lemma reconstruct (cd : ∀ i, Ev (ContDiffAt ℝ ∞ (g i) 0)) (i₀ : ι)
    (anchor : ‖pack k (g i₀)‖ ≲ 1)
    (hd : ∀ i j, ‖pack k (g i) - pack k (g j)‖ ≲ ρ.d i j) :
    FJet ρ.d k 1 g (fun _ => 0) := by
  have val : TVal ρ.d 1 (fun i => pack k (g i)) := by
    refine ⟨fun i => ?_, fun i j => by simpa only [mul_one] using hd i j⟩
    exact (Bound.of_le (Ev.of_forall (norm_nonneg _))
      (Ev.of_forall (norm_le_norm_sub_add _ _))).trans
      (((hd i i₀).trans (ρ.tiny i i₀).bound).add anchor)
  exact .of_iter (fun i => (cd i).mono fun h => h.of_le (WithTop.coe_le_coe.mpr le_top))
    fun j hj => val.apply ⟨j, Nat.lt_succ_of_le hj⟩

private lemma manyPairs [Finite ι] {t : Hy ℝ} (ht : Ev (t ∈ Seg))
    {f v : Hy (ι → ℝ → F)}
    (hf : Ev ((∀ i j, f i 0 = f j 0) ∧ ∀ s ∈ Icc 0 t, ∀ i, HasDerivAt (f i) (v i s) s))
    (h : ∀ s : Hy ℝ, Ev (s ∈ Icc 0 t) → ∀ σ, ρ.Allows σ →
      k ∈ σ.orders → σ.orders ⊆ Iic k →
      (∀ i j, ‖f i s - f j s‖ ≲ σ.d i j) →
      (∀ i j, ‖v i s - v j s‖ ≲ σ.d i j)) (i j : ι) :
    ‖f i t - f j t‖ ≲ ρ.d i j := by
  refine many (d := fun p : ι × ι => ρ.d p.1 p.2)
    (f := fun p s => f p.1 s - f p.2 s) (v := fun p s => v p.1 s - v p.2 s)
    (fun p => ρ.tiny _ _) ht ?_ ?_ (i, j)
  · exact hf.mono fun h p =>
      ⟨sub_eq_zero.mpr (h.1 _ _), fun s hs => (h.2 s hs _).sub (h.2 s hs _)⟩
  intro s hs sm p
  let σ : Rate ι :=
    { orders := Iic k
      zero := Nat.zero_le _
      d := fun i j => |ρ.d i j| + ‖f i s - f j s‖
      tiny := fun i j => ((abs_same _).1.trans_strict (ρ.tiny i j)).add (sm (i, j)) }
  have hw : ρ.Allows σ := fun i j => Bound.of_abs_le (Ev.of_forall
    ((le_add_of_nonneg_right (norm_nonneg _)).trans (le_abs_self _)))
  exact h s hs σ hw (le_refl k) (fun _ h => h) (fun i j =>
    Bound.of_le (Ev.of_forall (norm_nonneg _)) (Ev.of_forall (le_add_of_nonneg_left (abs_nonneg _))))
    p.1 p.2

/-- Smooth evolutions on a common segment. One label has bounded jets
and all labels agree initially. To propagate jet bounds and comparisons
it suffices to bound velocities in the same norm assuming a bound at
that instant. This test ranges over weaker rates and in particular over
fixed finite orders; the Gronwall argument tests on the input cost plus
the current size of each finite jet difference. -/
lemma follow [Finite ι] (i₀ : ι) {t : Hy ℝ} (ht : Ev (t ∈ Seg))
    {f v : Hy (ι → ℝ → E → F)}
    (hf : Ev ((∀ i, f i 0 = f i₀ 0) ∧ ∀ s ∈ Icc 0 t, ∀ i, Moves (f i) s (v i s)))
    (base : ∀ s : Hy ℝ, Ev (s ∈ Icc 0 t) →
      TJet ρ 1 (fun _ => f i₀ s) (fun _ => 0))
    (force : ∀ s : Hy ℝ, Ev (s ∈ Icc 0 t) → ∀ σ, ρ.Allows σ →
      TJet σ 1 (fun i => f i s) (fun _ => 0) →
      TJet σ 1 (fun i => v i s) (fun _ => 0)) :
    TJet ρ 1 (fun i => f i t) (fun _ => 0) := by
  have cd {s : Hy ℝ} (hs : Ev (s ∈ Icc 0 t)) (i : ι) :=
    (hf.and hs).mono fun h => (h.1.2 s h.2 i).slice
  have endpt : Ev (t ∈ Icc 0 t) := ht.mono fun h => ⟨h.1, le_rfl⟩
  refine ⟨cd endpt, fun k hk => ?_⟩

  have anc {s : Hy ℝ} (hs : Ev (s ∈ Icc 0 t)) :=
    (packed ((base s hs).finite hk)).val i₀
  refine reconstruct (cd endpt) i₀ (anc endpt)
    (manyPairs ht (k := k) (f := fun i s => pack k (f i s)) (v := fun i s => pack k (v i s)) ?_ ?_)
  · exact hf.mono fun h => ⟨fun i j => congrArg _ ((h.1 i).trans (h.1 j).symm),
      fun s hs i => (h.2 s hs i).packD k⟩
  intro s hs σ hw hk' hm d
  have tick := reconstruct (ρ := σ) (cd hs) i₀ (anc hs) d
  exact (packed ((force s hs σ hw ⟨cd hs, fun _ hl => tick.of_le (hm hl)⟩).finite hk')).diff_one

end Follow

end

/-!
## The square-root parametrization
-/

section

open Follow (Moves Seg)
open Sample

namespace Roll

/-- Final point `z`, parameter `s` goes from zero to one. -/
def tail (s : ℝ) (z : V 4) := (1-s)^2 * z 0
def tick (s : ℝ) (z : V 4) := z 0 - tail s z
def speed (s : ℝ) (z : V 4) := (1-s) * (2 * z 0)
def point (s : ℝ) (z : V 4) := Thread.flow (tick s z) (foot z)

variable {z : V 4} {s t : ℝ}

lemma deriv : HasDerivAt (tick · z) (speed s z) s := by
  convert! ((((hasDerivAt_id' s).const_sub 1).pow 2).mul_const (z 0)).const_sub (z 0) using 1
  dsimp [speed]
  ring
@[simp] lemma zero : tick 0 z = 0 := by simp [tick, tail]
@[simp] lemma one : tick 1 z = z 0 := by simp [tick, tail]

lemma mono (hz : Target z) : MonotoneOn (tick · z) Seg :=
  fun _ _ _ ht h => sub_le_sub_left
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (sub_nonneg.mpr ht.2) (sub_le_sub_left h 1) 2) hz.pos.le) _

lemma segment (hz : Target z) (hs : s ∈ Seg) : tick s z ∈ Icc 0 (z 0) :=
  ⟨zero (z := z) ▸ mono hz (left_mem_Icc.mpr zero_le_one) hs hs.1,
    one (z := z) ▸ mono hz hs (right_mem_Icc.mpr zero_le_one) hs.2⟩

lemma slab (hz : Target z) (hs : s ∈ Seg) : point s z ∈ InSlab :=
  (hz.atFoot (segment hz hs)).flow

lemma room (hz : Target z) (hs : s ∈ Seg) :
    point s z 0 ∈ Icc 0 0.008 ∧ x (point s z) < 0.507 := by
  have ht := segment hz hs
  refine ⟨?_, (hz.rangeX ht.2).2⟩
  rw [point, hz.flow, Thread.flow_time, add_sub_cancel]
  exact ⟨ht.1, ht.2.trans hz.1.2.le⟩

lemma pt (hz : Target z) : point s z = Thread.flow (-tail s z) z := by
  rw [point, hz.flow, tick, sub_right_comm, sub_self, zero_sub]

def A (sz : ℝ × V 4) := Real.exp (-tail sz.1 sz.2 / 4)
def B (sz : ℝ × V 4) := sz.2 0 * Thread.gain (tail sz.1 sz.2)

lemma dep (hz : Target z) :
    x (point s z) = x z * A (s, z) + (1-s)^2 * B (s, z) := by
  have tn : 0 ≤ tail s z := mul_nonneg (sq_nonneg _) hz.pos.le
  rw [pt hz, Thread.x_flow_of_nonpos hz.lt (neg_nonpos.mpr tn),
    Thread.shift_neg, A, B, ← mul_assoc]
  rfl

lemma c0 : ContDiff ℝ ∞ (fun sz : ℝ × V 4 => sz.2 0) :=
  (contDiff_apply ℝ ℝ _).comp contDiff_snd

lemma ct : ContDiff ℝ ∞ (fun sz : ℝ × V 4 => tail sz.1 sz.2) :=
  ((contDiff_const.sub contDiff_fst).pow _).mul c0

lemma ca : ContDiff ℝ ∞ A := (ct.neg.div_const _).exp
lemma cb : ContDiff ℝ ∞ B := c0.mul (Thread.contDiff_gain.comp ct)

section
variable (m : Plan)

def Live (z : V 4) (s : ℝ) := tick s z ∈ m.life (foot z)
def here (s : ℝ) (z : V 4) := m.path (foot z) (tick s z)
def force (s : ℝ) (z : V 4) := speed s z • m.rhs (point s z) (here m s z)

lemma launch : here m 0 z = (foot z, 1) := by rw [here, zero, m.init]
lemma arrive : here m 1 z = m.endState z := by rw [here, one]; rfl

variable {m}

lemma ideal (hm : m.Ideal) (hz : Target z) (hs : s ∈ Seg) : here m s z = (point s z, 1) :=
  (hm.state hz (segment hz hs)).2

lemma back (hz : Target z) (ht : t ∈ Seg) (h : Live m z t)
    (hs : s ∈ Icc 0 t) : Live m z s :=
  have u : s ∈ Seg := ⟨hs.1, hs.2.trans ht.2⟩
  m.good.uIcc_life h (mem_uIcc_of_le (segment hz u).1 (mono hz u ht hs.2))

private lemma cv (hz : Target z) :
    ContDiffAt ℝ ∞ (fun sz => (foot sz.2, tick sz.1 sz.2)) (s, z) :=
  (hz.cdFoot.comp (f := Prod.snd) (s, z) contDiffAt_snd).prodMk (c0.sub ct).contDiffAt

lemma localLive (hz : Target z) (h : Live m z s) : ∀ᶠ y in 𝓝 z, Live m y s :=
  (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
    ((cv hz).continuousAt.eventually (m.evLife h))

lemma dHere (h : Live m z s) :
    HasDerivAt (fun t => here m t z) (force m s z) s :=
  (m.deriv h).scomp (h := fun t => tick t z) s deriv

lemma moves (hm : m.Ready) (hz : Target z) (h : Live m z s) :
    Moves (fun t v => here m t (recenter z v)) s (fun v => force m s (recenter z v)) := by
  have c : ContDiffAt ℝ ∞ (Function.uncurry (here m)) (s, z) :=
    (hm.cdPath h).comp (f := fun sz => (foot sz.2, tick sz.1 sz.2)) (s, z) (cv hz)

  refine ⟨.comp (g := Function.uncurry (here m)) (f := fun tv : ℝ × BCoord => (tv.1, recenter z tv.2))
    (s, 0) (by simpa only [recenter_zero] using c) (contDiffAt_fst.prodMk
      ((contDiffAt_recenter hz.lt).comp (f := Prod.snd) (s, 0) contDiffAt_snd)), ?_⟩
  exact ((tendsto_recenter z).eventually (localLive hz h)).mono fun _ h => dHere h

end

structure Stop (p : Sample) (u : Hy ℝ) : Prop where
  target : Ev (Target p.z)
  seg : Ev (u ∈ Seg)

namespace Stop

variable {p : Sample} {u : Hy ℝ} (h : Stop p u)
include h

lemma nearU : ∃ l, Near (𝓝 l) u :=
  (near_of_isCompact isCompact_Icc h.seg).imp fun _ => And.right

def spot : Sample :=
  ⟨point u p.z, (h.target.and h.seg).mono fun a => slab a.1 a.2⟩

lemma clear : h.spot.Clear :=
  h.spot.clear_of ((h.target.and h.seg).mono fun a => room a.1 a.2)

lemma depth :
    x p.z ≲ x h.spot.z ∧ (1-u)^2 ≲ x h.spot.z := by
  obtain ⟨l, ln⟩ := h.nearU
  have t : 0 < p.lim 0 :=
    lt_of_lt_of_le (by norm_num)
      ((Near.const 0.001).le (p.near.apply 0) (h.target.mono fun a => a.1.1.le))
  have ma := near_same_order
    ((ln.prodMk p.near).map_nhds ca.continuous.continuousAt) (Real.exp_pos _).ne'
  have mb := near_same_order
    ((ln.prodMk p.near).map_nhds cb.continuous.continuousAt)
    (mul_pos t (Thread.gain_pos _)).ne'

  have ha := (Bound.refl (x p.z)).mul ma.2
  have hb := (Bound.refl ((1-u)^2)).mul mb.2
  simp only [mul_one] at ha hb
  have za : Ev (0 ≤ x p.z * A (u, p.z)) :=
    h.target.mono fun hz => (mul_pos hz.2.1 (Real.exp_pos _)).le
  have zb : Ev (0 ≤ (1-u)^2 * B (u, p.z)) :=
    h.target.mono fun hz => mul_nonneg (sq_nonneg _) (mul_pos hz.pos (Thread.gain_pos _)).le
  exact ⟨ha.trans (Bound.of_le za ((h.target.and zb).mono fun a =>
    (le_add_of_nonneg_right a.2).trans (dep a.1).symm.le)),
    hb.trans (Bound.of_le zb ((h.target.and za).mono fun a =>
      (le_add_of_nonneg_left a.2).trans (dep a.1).symm.le))⟩

lemma weight : (1-u) * h.spot.w ≲ 1 := by
  have abs := sqrt_bound h.depth.2 (Ev.of_forall (sq_nonneg _))
    (h.spot.xPos.mono fun x => x.le)
  simp only [Real.sqrt_sq_eq_abs] at abs
  exact (((abs_same _).2.trans abs).mul .rfl).trans (Bound.of_ev_eq
    (h.spot.xPos.mono fun x => mul_inv_cancel₀ (Real.sqrt_pos.mpr x).ne'))

lemma around : Ev (∀ᶠ v in 𝓝 0, Target (recenter p.z v)) :=
  h.target.mono fun hz => (tendsto_recenter _).eventually hz.ev

variable (σ : Rate Label)

lemma probe : h.spot.Probe σ (fun i v => point u (p.chart i v)) := by
  obtain ⟨l, ln⟩ := h.nearU
  have j : Jet0 σ 1 (fun i v => (u, p.chart i v)) :=
    (TJet.const (.same (near_bound ln))).prodMk (p.probe σ).jet
  have e (i : Label) : Ev (point u (p.chart i 0) = h.spot.z) :=
    Ev.of_forall (congrArg _ (recenter_zero _))
  refine ⟨?_, ?_, e 0, fun i => ((e i).and h.spot.slab).mono fun a => a.1.symm ▸ a.2⟩
  · have n : Near (𝓝 (l, p.lim)) (u, p.chart 0 0) :=
      ln.prodMk (p.probe σ).spot.near
    refine (j.map_near (i := 0) (q := fun sz : ℝ × V 4 =>
      Thread.flow (-tail sz.1 sz.2) sz.2) n ?_).congr fun _ =>
        h.around.mono fun ev => ev.mono fun _ hz => pt hz
    filter_upwards [((continuous_x.comp continuous_snd).continuousAt (x := (l, p.lim)))
      (gt_mem_nhds p.xLt)] with a ha
    exact Thread.contDiffAt_flow ct.neg.contDiffAt contDiffAt_snd ha

  · have sq : Jet0 σ (x h.spot.z) (fun _ _ => (1-u)^2) :=
      TJet.const (.same (by simpa [Real.norm_eq_abs] using h.depth.2.abs))
    exact ((((p.probe σ).depth.mono h.depth.1).mul (j.smooth ca)).of_mul_one.add
      ((sq.mul (j.smooth cb)).of_mul_one)).congr fun _ =>
        h.around.mono fun ev => ev.mono fun _ hz => dep hz

omit h in
lemma speedJet (p : Sample) (u : Hy ℝ) :
    Jet0 σ (1-u) (fun i v => speed u (p.chart i v)) :=
  have j : Jet0 σ (1-u) (fun _ _ => 1-u) :=
    TJet.const (.same (show |1-u| ≲ (1-u) from (abs_same _).1))
  (j.mul (((TJet.fixed (2 : ℝ)).mul ((p.probe σ).jet.apply 0)).of_mul_one)).of_mul_one

end Stop
end Roll

end

/-!
## Survival all the way to arrival
-/

section

open Sample Roll
open Follow (Seg)

structure Lives (a : Setup) (p : Sample) (t : Hy ℝ) : Prop extends Stop p t where
  all : Ev (∀ i, Live (a.m i) p.z t)

namespace Lives

variable {a : Setup} {p : Sample} {t : Hy ℝ} (h : Lives a p t)
include h

lemma each (i : Label) : Ev (Live (a.m i) p.z t) := h.all.mono fun e => e i

lemma back {s : Hy ℝ} (hs : Ev (s ∈ Icc 0 t)) : Lives a p s where
  target := h.target
  seg := (hs.and h.seg).mono fun e => ⟨e.1.1, e.1.2.trans e.2.2⟩
  all := by
    refine eventually_all.mpr fun i => ?_
    filter_upwards [h.target, h.seg, h.each i, hs] with _ z t l s
    exact Roll.back z t l s

lemma anchor : Ev (here (a.m 0) t p.z = (point t p.z, 1)) := by
  filter_upwards [a.ideal, h.target, h.seg] with _ m z s
  exact ideal m z s

lemma base : Jet0 a.ρ 1 (fun _ v => here (a.m 0) t (recenter p.z v)) := by
  refine ((h.probe a.ρ).jet.prodMk (.fixed 1)).congr fun i => ?_
  filter_upwards [a.ideal, h.around, h.seg] with _ m e s
  exact e.mono fun _ hz => ideal m hz s

variable [GaugeAPI]

lemma push (σ : Rate Label) (hw : a.ρ.Allows σ)
    (hd : Jet0 σ 1 (fun i v => here (a.m i) t (p.chart i v))) :
    Jet0 σ 1 (fun i v => force (a.m i) t (p.chart i v)) := by
  have r : Transit h.spot σ (fun i v => point t (p.chart i v))
      (fun i v => here (a.m i) t (p.chart i v)) := by
    refine ⟨h.probe σ, hd, h.anchor.mono fun e => ?_, fun i => ?_, fun i => ?_⟩
    · rw [Sample.chart, recenter_zero]
      exact e
    · filter_upwards [h.each i] with _ l
      rw [Sample.chart, recenter_zero]
      exact (Plan.dom _ l).2
    · filter_upwards [a.ready i, h.target, h.each i] with _ m z l
      exact ((tendsto_recenter _).eventually (localLive z l)).mono
        fun _ e => ⟨m.gauge e, m.depth e⟩
  exact ((Stop.speedJet σ p t).smul (a.rhs h.clear hw r)).mono h.weight

lemma jet : Jet0 a.ρ 1 (fun i v => here (a.m i) t (p.chart i v)) := by
  refine Follow.follow 0 h.seg
    (f := fun i s v => here (a.m i) s (p.chart i v))
    (v := fun i s v => force (a.m i) s (p.chart i v)) ?_
    (fun _ hs => (h.back hs).base) (fun _ hs => (h.back hs).push)
  have ready : Ev (∀ i, (a.m i).Ready) := eventually_all.mpr a.ready
  filter_upwards [ready, h.target, h.seg, h.all] with _ r z u l
  exact ⟨fun i => funext fun v => (launch _).trans (launch _).symm,
    fun s hs i => moves (r i) z (Roll.back z u (l i) hs)⟩

lemma center (i : Label) :
    Near (𝓝 (h.spot.lim, 1)) (here (a.m i) t p.z) := by
  have val := h.jet.val
  simp only [Sample.chart, recenter_zero] at val
  exact a.ρ.near val ((h.spot.near.prodMk (.const _)).congr
    (h.anchor.mono fun e => e.symm)) i

end Lives

/-! Compact reserve for continuation. Its positive depth floor is
allowed to depend on the target. -/

def lip (z : V 4) := min (x z) (1/4)

def reserve (z : V 4) : Set Plan.State :=
  ({y | ‖y‖ ≤ 2 ∧ y 0 ∈ Icc (-0.009) 0.009 ∧ x y ∈ Icc (lip z / 2) 0.509}) ×ˢ
    Metric.closedBall 1 1

lemma compactReserve (z : V 4) : IsCompact (reserve z) := by
  refine IsCompact.prod ?_ (isCompact_closedBall _ _)
  have closed := (isClosed_Icc (a := (-0.009:ℝ)) (b := 0.009) |>.preimage
    (continuous_apply (0 : Fin 4))).inter
    ((isClosed_Icc (a := lip z / 2) (b := 0.509)).preimage continuous_x)
  simpa only [Metric.closedBall, dist_zero_right] using!
    (isCompact_closedBall (0 : V 4) 2).inter_right closed

variable {z : V 4}

lemma reserveSlab (hz : Target z) {d : Plan.State} (hd : d ∈ reserve z) :
    d.1 ∈ InSlab :=
  have l : 0 < lip z / 2 := half_pos (lt_min hz.2.1 (by norm_num))
  ⟨⟨lt_of_lt_of_le (by norm_num) hd.1.2.1.1, lt_of_le_of_lt hd.1.2.1.2 (by norm_num)⟩,
    lt_of_lt_of_le l hd.1.2.2.1, lt_of_le_of_lt hd.1.2.2.2 (by norm_num)⟩

lemma lower {m : Plan} [GaugeAPI] (r : m.Ready) (hz : Target z) {s : ℝ} (l : Live m z s)
    (f : factor (here m s z).2 ≤ 2) :
    lip z / 2 ≤ x (here m s z).1 := by
  have e : factor (here m s z).2 * x (here m s z).1 = x (point s z) := r.depth l
  rw [pt hz] at e
  rw [div_le_iff₀' (by norm_num : (0:ℝ) < 2)]
  apply le_trans _ (mul_le_mul_of_nonneg_right f (m.dom l).2.2.1.le)
  refine le_trans ?_ e.ge
  have tq : 1/4 ∈ Ici (lip z) := min_le_right (x z) (1/4)
  have tz : x z ∈ Ici (lip z) := min_le_left (x z) (1/4)
  have tn : -Roll.tail s z ≤ 0 := neg_nonpos.mpr (mul_nonneg (sq_nonneg _) hz.pos.le)
  exact Thread.x_flow_mem (I := Ici (lip z)) (convex_Ici _) tq hz.lt tz tn

lemma Lives.reserve [GaugeAPI] {a : Setup} {p : Sample} {t : Hy ℝ} (h : Lives a p t) (i : Label) :
    Ev (here (a.m i) t p.z ∈ Recolor.reserve p.z) := by
  have rr := (h.target.and h.seg).mono fun e => room e.1 e.2
  have tlim := (h.spot.near.apply 0).closed isClosed_Icc rr.left
  have xlim := h.spot.xNear.le (.const _) (rr.right.mono fun x => x.le)
  have n := h.center i
  have time := (n.fst.apply 0).mem (Icc_mem_nhds
    (lt_of_lt_of_le (by norm_num : (-0.009 : ℝ) < 0) tlim.1)
    (lt_of_le_of_lt tlim.2 (by norm_num : (0.008 : ℝ) < 0.009)))
  have depth := (n.fst.map_nhds continuous_x.continuousAt).ev_lt (.const 0.509)
    (lt_of_le_of_lt xlim (by norm_num))
  have gauge := n.snd.mem (Metric.closedBall_mem_nhds _ zero_lt_one)
  have f := (n.snd.map_nhds
    (smoothFactor isGauge_one).self_of_nhds.continuousAt).ev_lt (.const 2)
      (by rw [factor_one]; norm_num)
  filter_upwards [a.ready i, h.target, h.each i, time, depth, gauge, f] with _ r z l e d g f
  exact ⟨⟨slab_bound (Plan.dom _ l).2, e, lower r z l f.le, d.le⟩, g⟩

private lemma extend {m : Label → Plan} (hz : Target z) (r : ∀ i, (m i).Ready)
    (h : ∀ s ∈ Seg, (∀ i, Live (m i) z s) → ∀ i, here (m i) s z ∈ reserve z) :
    ∀ i, Live (m i) z 1 := by
  refine Evolution.induction_clopen isPreconnected_Icc
    (left_mem_Icc.mpr zero_le_one) (fun s => ∀ i, Live (m i) z s) ?_ ?_ ?_ 1
      (right_mem_Icc.mpr zero_le_one)
  · intro i; rw [Live, zero]; exact (r i).launch hz
  · exact fun s _ l => eventually_all.mpr fun i =>
      Roll.deriv.continuousAt.continuousWithinAt ((m i).openLife.mem_nhds (l i))
  · intro s hs hf i
    let J := {u | (∀ j, Live (m j) z u) ∧ u ∈ Seg}
    have : (𝓝[J] s).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp
        (mem_closure_iff_frequently.mpr (frequently_nhdsWithin_iff.mp hf))

    have ev : ∀ᶠ u in 𝓝[J] s, u ∈ J := self_mem_nhdsWithin
    refine (m i).good.lives_of_frequently_isCompact (a := (tick · z))
      (K := {foot z} ×ˢ reserve z) (ev.mono fun _ e => e.1 i)
      Roll.deriv.continuousAt.continuousWithinAt
      (isCompact_singleton.prod (compactReserve z)) ?_ (ev.frequently.mono ?_)
    · rintro ⟨w, d⟩ ⟨rfl, hd⟩
      exact (r i).includes ⟨hz.atFoot (segment hz hs), reserveSlab hz hd⟩
    · intro u hu
      rw [(m i).flow (hu.1 i)]
      exact ⟨rfl, h u hu.2 hu.1 i⟩

lemma Setup.arrive [GaugeAPI] (a : Setup) (p : Sample) (hz : Ev (Target p.z)) :
    Arrival a p := by
  have h : Ev (∀ s ∈ Seg, (∀ i, Live (a.m i) p.z s) → ∀ i,
      here (a.m i) s p.z ∈ reserve p.z) :=
    ev_forall.mpr fun s => ev_imp.mpr fun hs => ev_imp.mpr fun hl =>
      eventually_all.mpr (Lives.reserve ⟨⟨hz, hs⟩, hl⟩)
  have r : Ev (∀ i, (a.m i).Ready) := eventually_all.mpr a.ready
  have l : Lives a p 1 :=
    ⟨⟨hz, Ev.of_forall (right_mem_Icc.mpr zero_le_one)⟩,
     ((hz.and r).and h).mono fun e => extend e.1.1 e.1.2 e.2⟩
  refine ⟨hz, fun i => ?_, l.jet.congr' fun _ _ => (Roll.arrive _).symm⟩
  filter_upwards [a.ready i, hz, l.each i] with _ m z h
  rw [Live, one] at h
  exact ⟨m, z, h⟩

/-- Record this compact bound, also useful for continuous dependence by
a strictly interior argument (at fixed target). -/
lemma Arrival.inReserve [GaugeAPI] {a : Setup} {p : Sample} (h : Arrival a p) (i : Label) :
    Ev (∀ t ∈ Icc 0 (p.z 0), (a.m i).path (foot p.z) t ∈ reserve p.z) := by
  have h' : Ev (∀ s ∈ Seg, here (a.m i) s p.z ∈ reserve p.z) := by
    refine ev_forall.mpr fun s => ev_imp.mpr fun hs =>
      Lives.reserve ⟨⟨h.target, hs⟩, eventually_all.mpr fun j => ?_⟩ i
    filter_upwards [h.runs j, hs] with _ r hs
    exact (Plan.good _).uIcc_life r.lives (Icc_subset_uIcc (segment r.target hs))
  filter_upwards [h'] with _ h t ht
  obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc zero_le_one
    (fun _ _ => (Roll.deriv (z := p.z)).continuousAt.continuousWithinAt)
    (show t ∈ Icc _ _ from by rw [zero, one]; exact ht)
  exact h s hs

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Recolor
