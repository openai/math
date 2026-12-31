module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectExteriorEllTransportVolterra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.TransportRaw
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.ZoomAt
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.PacketBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Finite-order jets with a price per derivative

Similar to `Stat.NiceAt` but importantly truncated at order k. This
matters for estimating top frequencies, where we can have no control
one order higher. Just a few wrappers around `JetAt`, and a lemma
for the Volterra solution.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Transport

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Filter
open scoped Topology ContDiff FastInstances FastInstances.Normed

structure Pitch where
  rate : Hy ℝ
  ge : Ev (1 ≤ rate)

variable {X E F : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- k-jet at a given pitch. -/
def Key (b : Budget) (k : ℕ) (p : Pitch) (A : Hy ℝ) (f : Hy (X → E)) (x : Hy X) : Prop :=
  JetAt b k A (fun y => f (x + (p.rate)⁻¹ • y)) 0

namespace Key
open scoped Ultra.Grow

variable {b : Budget} {k : ℕ} {p q : Pitch} {A B : Hy ℝ}
  {f : Hy (X → E)} {x : Hy X}

theorem jet (h : Key b k p A f x) :
    JetAt b k A (fun y => f (x + (p.rate)⁻¹ • y)) 0 := h

private theorem switch (j : Hy ℕ) :
    ‖iteratedFDeriv ℝ j (fun y => f (x + p.rate⁻¹ • y)) 0‖ ≲[b] A ↔
      ‖iteratedFDeriv ℝ j f x‖ ≲[b] A * p.rate ^ j := by
  have e : Ev (‖iteratedFDeriv ℝ j (fun y => f (x + p.rate⁻¹ • y)) 0‖ =
      |(p.rate ^ j)⁻¹| * ‖iteratedFDeriv ℝ j f x‖) := by
    filter_upwards [p.ge] with i h
    rw [Stat.iter_rescale _ _ _ (by positivity), norm_smul, inv_pow, Real.norm_eq_abs]
  have hp : Ev (0 < p.rate ^ j) := p.ge.mono fun h => by positivity
  constructor <;> intro h <;> ugrow [e, h, hp]

theorem val (h : Key b k p A f x) : ‖f x‖ ≲[b] A := by
  simpa using h.jet.val

theorem iter (h : Key b k p A f x) {j : ℕ} (hj : j ≤ k) :
    ‖iteratedFDeriv ℝ j f x‖ ≲[b] A * p.rate ^ j :=
  (switch j).mp (h.jet.iter (.of_forall hj))

theorem mk (hc : Ev (ContDiffAt ℝ k f x))
    (hi : ∀ j : ℕ, j ≤ k → ‖iteratedFDeriv ℝ j f x‖ ≲[b] A * p.rate ^ j) :
    Key b k p A f x := by
  refine JetAt.of_iter ?_ (fun j hj => (switch j).mpr ?_)
  · refine hc.mono fun h => ?_
    have hg : ContDiffAt ℝ k (fun y => x + p.rate⁻¹ • y) 0 := by fun_prop
    exact h.comp_of_eq 0 hg (by simp) (by simp)
  · obtain ⟨n, hn⟩ := std_zero_iff.mp ((Std.const k).of_le hj)
    have hnk : Ev (n ≤ k) := (hn.and hj).mono fun ⟨e, h⟩ => e ▸ h
    refine .trans (.of_ev_eq ?_) ((hi n (ev_const.mp hnk)).trans (.of_ev_eq ?_))
    all_goals filter_upwards [hn] with _ e; rw [e]

theorem cd (h : Key b k p A f x) : Ev (ContDiffAt ℝ k f x) := by
  filter_upwards [p.ge, h.jet.cd] with i hp h
  have c : ContDiffAt ℝ k (fun y => p.rate • (y - x)) x := by fun_prop
  simpa [contDiffWithinAt_univ, Function.comp_def, inv_smul_smul₀ (show p.rate ≠ 0 by positivity)] using
    h.comp_of_eq x c (by simp) (by simp)

theorem mono (h : Key b k p A f x) (ha : A ≲[b] B) :
    Key b k p B f x := h.jet.mono ha

theorem mono_pitch (h : Key b k p A f x) (hp : p.rate ≲[b] q.rate) :
    Key b k q A f x :=
  mk h.cd fun j hj => (h.iter hj).trans (.mul .rfl (hp.pow j))

theorem of_jet (h : JetAt b k A f x) : Key b k p A f x :=
  mk h.cd fun j hj => (h.iter (.of_forall hj)).trans (by
    have hp : Ev (1 ≤ p.rate ^ j) := p.ge.mono fun e => one_le_pow₀ e
    ugrow [hp])

theorem congr {g : Hy (X → E)} (h : Key b k p A f x) (e : Ev (g =ᶠ[𝓝 x] f)) :
    Key b k p A g x := by
  refine h.jet.congr (e.mono fun h => ?_)
  have c : ContinuousAt (fun y => x + p.rate⁻¹ • y) 0 := by fun_prop
  exact (show Tendsto (fun y => x + p.rate⁻¹ • y) (𝓝 0) (𝓝 x) by
    simpa [ContinuousAt] using c).eventually h

theorem congr_point {x' : Hy X} (h : Key b k p A f x) (e : Ev (x = x')) :
    Key b k p A f x' :=
  h.jet.congr (e.mono fun e => .of_forall fun _ => by rw [e])

theorem const {c : Hy E} (hc : ‖c‖ ≲[b] A) : Key b k p A (fun _ => c) x :=
  JetAt.const hc

theorem zero : Key b k p A (fun _ => (0 : E)) x := JetAt.zero

theorem add {g : Hy (X → E)} (h : Key b k p A f x) (g' : Key b k p A g x) :
    Key b k p A (fun y => f y + g y) x := h.jet.add g'.jet

theorem prod {g : Hy (X → F)} (h : Key b k p A f x) (g' : Key b k p A g x) :
    Key b k p A (fun y => (f y, g y)) x := h.jet.prodMk g'.jet

theorem map (L : E →L[ℝ] F) (h : Key b k p A f x) :
    Key b k p A (fun y => L (f y)) x := h.jet.map L

theorem eval {g : Hy (X → E →L[ℝ] F)} (h : Key b k p A g x)
    (z : Key b k p B f x) :
    Key b k p (A * B) (fun y => g y (f y)) x :=
  h.jet.clm_apply z.jet (.const _)

theorem apply {g : Hy (X → E →L[ℝ] F)} (h : Key b k p 1 g x)
    (z : Key b k p A f x) :
    Key b k p A (fun y => g y (f y)) x := by simpa using h.eval z

theorem smul {g : Hy (X → ℝ)} (h : Key b k p 1 g x) (z : Key b k p A f x) :
    Key b k p A (fun y => g y • f y) x := by
  simpa [Key] using h.jet.smul z.jet (.const _)

theorem fst {f : Hy (X → E × F)} (h : Key b k p A f x) :
    Key b k p A (fun y => (f y).1) x := h.jet.fst

theorem snd {f : Hy (X → E × F)} (h : Key b k p A f x) :
    Key b k p A (fun y => (f y).2) x := h.jet.snd

theorem post {g : Hy (E → F)} (h : Key b k p 1 f x)
    (hg : JetAt b k A g (f x)) :
    Key b k p A (fun y => g (f y)) x :=
  h.jet.comp_left (by simpa using hg) (.const _)

theorem from_zoom {g : Hy (E → F)} (hg : Key b k q A g (f x))
    (h : Key b k p 1 (fun y => q.rate • (f y - f x)) x) :
    Key b k p A (fun y => g (f y)) x := by
  refine (h.jet.comp_left (g := fun z => g (f x + q.rate⁻¹ • z))
    (by simpa using hg.jet) (.const _)).congr ?_
  refine q.ge.mono fun h => .of_forall fun _ => ?_
  beta_reduce
  rw [inv_smul_smul₀ (by positivity), add_sub_cancel]

theorem comp {g : Hy (E → F)} (hg : Key b k p A g (f x)) (h : JetAt b k 1 f x) :
    Key b k p A (fun y => g (f y)) x :=
  hg.from_zoom ((ZoomAt.of_jet h).zoom_jet p.ge)

theorem comp_center {g : Hy (E → F)} (hg : Key b k p A g (f x))
    (h : JetAt b k 1 (fun y => f y - f x) x) :
    Key b k p A (fun y => g (f y)) x := by
  apply hg.from_zoom
  refine ((ZoomAt.of_jet h).zoom_jet p.ge).congr (.of_forall ?_)
  intro; exact .of_forall fun _ => by simp [ZoomAt.zoom]

theorem zoom (h : JetAt b k 1 f x) (p : Pitch) :
    Key b k p 1 (fun y => p.rate • (f y - f x)) x :=
  (ZoomAt.of_jet h).zoom_jet p.ge

open scoped unitInterval

theorem solve [CompleteSpace E]
    {a : Hy (X × ℝ → E →L[ℝ] E)} {g : Hy (X × ℝ → E)}
    (ha : Ev (ContDiff ℝ k a)) (hg : Ev (ContDiff ℝ k g))
    (haj : ∀ t : Hy ℝ, Ev (t ∈ I) → Key b k p 1 (fun y => a (y, t)) x)
    (hgj : ∀ t : Hy ℝ, Ev (t ∈ I) → Key b k p A (fun y => g (y, t)) x)
    (hb : ∀ t : Hy ℝ, Ev (t ∈ I) → Real.exp ‖a (x, t)‖ ≲[b] 1) :
    Key b k p A (fun y => Volterra.solve (fun t => a (y, t)) (fun t => g (y, t)) 1) x := by
  let L : Hy (X × ℝ → X × ℝ) := fun z => (x + p.rate⁻¹ • z.1, z.2)
  have hl : Ev (ContDiff ℝ k L) := .of_forall (by intro; unfold L; fun_prop)
  refine Volterra.jetAt (a := a ∘ L) (g := g ∘ L)
    ((ha.and hl).mono fun h => h.1.comp h.2) ((hg.and hl).mono fun h => h.1.comp h.2)
    haj hgj (fun t ht => ?_)
  simpa [L] using hb t ht

theorem prev (h : Key b (k+1) p A f x) : Key b k p A f x :=
  h.jet.of_le (.of_forall (Nat.le_succ k))

protected theorem fderiv (h : Key b (k+1) p A f x) :
    Key b k p (A * p.rate) (fderiv ℝ f) x := by
  refine mk (h.cd.mono fun h => h.fderiv_right (by simp)) fun j hj => ?_
  simpa only [norm_iteratedFDeriv_fderiv, pow_succ', mul_assoc] using
    h.iter (Nat.add_le_add_right hj 1)

end Key

/-! ## Zoom estimates -/

open ZoomCalc

variable [Zoom] {k : ℕ} {w w' : ℝ}

def note (hw : 0 ≤ w) : Pitch where
  rate := stepR (-w)
  ge := by
    rcases hw.eq_or_lt with h|h
    · exact .of_forall (by simp [← h])
    · simpa using (stepR_lt (neg_lt_zero.mpr h)).mono le_of_lt

lemma note_pow [UIdx] (hw : 0 ≤ w) (j : ℕ) :
    (note hw).rate ^ j = stepR (-j*w) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ih]
    change _ * stepR (-w) = _
    rw [← stepR_add, Nat.cast_succ, neg_add, add_mul, neg_one_mul]

lemma note_mul_pow [UIdx] (hw : 0 ≤ w) (p : ℝ) (j : ℕ) :
    stepR p * (note hw).rate ^ j = stepR (p - j*w) := by
  rw [note_pow, ← stepR_add, neg_mul, ← sub_eq_add_neg]

theorem rate_iff {f : Hy (X → E)} {A : Type} [Reps A X] {U : Set A} {p : ℝ} (hw : 0 ≤ w) :
    RateZ f U p w ↔ ∀ ⦃a⦄, a ∈ U → ∀ ⦃x : Hy X⦄, Reads a x →
      ∀ k, Key thin k (note hw) (stepR p) f x := by
  constructor
  · intro h a ha x hx k
    refine Key.mk (h ha hx k).1 fun j _ => ?_
    simpa only [note_mul_pow] using (h ha hx j).2
  · intro h a ha x hx k
    refine ⟨(h ha hx k).cd, ?_⟩
    simpa only [note_mul_pow] using (h ha hx k).iter le_rfl

theorem fits_iff {f : Hy (V 4 → E)} (hw : 0 ≤ w) (hc : Ev (ContDiff ℝ k f)) :
    Fits k w f ↔ ∀ x : Hy (V 4), Key thin k (note hw) 1 f x := by
  constructor
  · intro h x
    refine Key.mk (hc.mono fun h => h.contDiffAt) fun j hj => ?_
    simpa only [one_mul, note_pow] using h x j hj
  · intro h x j hj
    simpa only [one_mul, note_pow] using (h x).iter hj

theorem Fits.wins {f : Hy (V 4 → E)} (h : Fits k w' f) (hw : w' < w) : Wins k w f := by
  refine ⟨fun x j hj => (h x j hj).trans (stepR_thin_iff.mpr
    (mul_le_mul_of_nonpos_left hw.le (neg_nonpos.mpr j.cast_nonneg))), ?_⟩
  intro x j hj hj' hn
  exact (mul_lt_mul_of_neg_left hw (neg_neg_of_pos (by positivity))).not_ge
    (stepR_thin_iff.mp (hn.trans (h x j hj')))

/-- Uniform slack on a near-worst price. -/
theorem eventually_thin {B : Type} [Nonempty B] {P : Hy (B → Prop)} {f : Hy (B → ℝ)}
    {u : ℝ → ℝ} (hu : ContinuousAt u w)
    (hf : ∀ x : Hy B, Ev (P x) → f x ≺[thin] stepR (u w)) :
    ∀ᶠ v in 𝓝 w, ∀ x : Hy B, Ev (P x) → f x ≲[thin] stepR (u v) := by
  obtain ⟨C, hc, -, h⟩ := thin.uniform_little P f (fun _ => stepR (u w))
    (fun x hx => (hf x hx).little)
  have hc0 : C ≺[thin] stepR 0 := by simpa using hc
  have hc' := (Moderate.of_thin hc0.bound).reads
  obtain ⟨r, hr, hcr⟩ := hc'.high_iff.mpr hc0
  refine (hu.eventually (gt_mem_nhds (lt_add_of_pos_left (u w) hr))).mono fun v hv x hx => ?_
  refine Budget.Bound.trans ?_ (stepR_thin_iff.mpr (le_of_lt hv))
  simp only [stepR_add]
  refine .trans (.of_abs_le ?_) ((hc'.price_iff.mp hcr).mul (.rfl (x := stepR (u w))))
  filter_upwards [h, hx] with i h hx
  rw [abs_mul]
  exact (h _ hx).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _))

theorem Wins.eventually_fits {f : Hy (V 4 → E)} (h : Wins k w f) :
    ∀ᶠ v in 𝓝 w, Fits k v f := by
  have e : ∀ᶠ v in 𝓝 w, ∀ j ∈ Set.Icc 1 k, ∀ x : Hy (V 4), Ev True →
      ‖iteratedFDeriv ℝ j f x‖ ≲[thin] stepR (-j*v) :=
    (eventually_all_finite (Set.finite_Icc ..)).mpr fun j hj =>
      eventually_thin (P := fun _ => True) (f := fun x => ‖iteratedFDeriv ℝ j f x‖)
        (u := fun v => -j*v) (by fun_prop) fun x _ => h.2 x j hj.1 hj.2
  refine e.mono fun v hv x j hj => ?_
  rcases j with _|j
  · simpa using h.1 x 0 hj
  · exact hv _ ⟨Nat.succ_pos _, hj⟩ x (.of_forall trivial)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Transport
