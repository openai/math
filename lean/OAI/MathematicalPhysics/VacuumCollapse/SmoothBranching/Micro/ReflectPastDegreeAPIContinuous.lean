module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierWeight

/-!
# Convergence in weighted norm

`WLimit w f l x` is convergence (`WTendsto`) in the weighted norm including that
`x` is in the space; hence eventually `f a` is as well.
`WContinuousOn w f s` is continuity on a set; likewise includes membership.
These are used in particular for continuity of bootstrap scores as
the control parameters vary (ADS ydegree).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

@[expose] public section

open Filter Topology

variable {I J : Type} {α β : Type*}

/-- Convergence in weighted norm, including membership of limit. -/
def WLimit (w : Wt I) (f : α → Arr I) (l : Filter α) (x : Arr I) : Prop :=
  Fits w x ∧ WTendsto w f l x

/-- Continuity in weighted norm, including membership on `s`. -/
def WContinuousOn [TopologicalSpace α] (w : Wt I) (f : α → Arr I) (s : Set α) : Prop :=
  ∀ a ∈ s, WLimit w f (𝓝[s] a) (f a)

variable {w w' : Wt I} {z : Wt J}
variable {f g : α → Arr I} {x y : Arr I} {l : Filter α}

namespace WLimit

theorem fits (h : WLimit w f l x) : Fits w x := h.1

theorem gauge (h : WLimit w f l x) : (wg w).Tendsto f l x := h.2

theorem unique [l.NeBot] (hx : WLimit w f l x) (hy : WLimit w f l y) : x = y :=
  sub_eq_zero.mp (wg_separated w ((wg_valid w).tendsto_unique hx.gauge hy.gauge))

theorem eventually_fits (h : WLimit w f l x) : ∀ᶠ a in l, Fits w (f a) :=
  (h.2 1 zero_lt_one).mono fun a ha => sub_add_cancel (f a) x ▸ ha.fits.add h.fits

theorem congr (h : WLimit w f l x) (he : f =ᶠ[l] g) : WLimit w g l x :=
  ⟨h.1, fun ε hε => ((h.2 ε hε).and he).mono fun _ ha => ha.2 ▸ ha.1⟩

theorem mono_left {l' : Filter α} (h : WLimit w f l x) (hl : l' ≤ l) :
    WLimit w f l' x :=
  ⟨h.1, fun ε hε => (h.2 ε hε).filter_mono hl⟩

theorem comp {p : β → α} {l' : Filter β} (h : WLimit w f l x) (hp : Tendsto p l' l) :
    WLimit w (fun a => f (p a)) l' x :=
  ⟨h.1, fun ε hε => hp.eventually (h.2 ε hε)⟩

theorem of_seq [l.IsCountablyGenerated] (hx : Fits w x)
    (h : ∀ p : ℕ → α, Tendsto p atTop l → WLimit w (fun n => f (p n)) atTop x) :
    WLimit w f l x :=
  ⟨hx, fun ε hε =>
    eventually_iff_seq_eventually.mpr fun p hp => (h p hp).2 ε hε⟩

theorem const (hx : Fits w x) : WLimit w (fun _ => x) l x :=
  ⟨hx, .const⟩

theorem zero : WLimit w (fun _ => 0) l 0 := const Fits.zero

theorem of_bound {b : α → ℝ} (hx : Fits w x)
    (hb : Tendsto b l (𝓝 0)) (h : ∀ᶠ a in l, Ball w (f a - x) (b a)) :
    WLimit w f l x :=
  ⟨hx, .of_ball hb h⟩

theorem to_zero {b : α → ℝ}
    (hb : Tendsto b l (𝓝 0)) (h : ∀ᶠ a in l, Ball w (f a) (b a)) :
    WLimit w f l 0 :=
  of_bound Fits.zero hb (by simpa only [sub_zero])

theorem add (hf : WLimit w f l x) (hg : WLimit w g l y) :
    WLimit w (fun a => f a + g a) l (x + y) :=
  ⟨hf.1.add hg.1, hf.2.add hg.2⟩

theorem neg (hf : WLimit w f l x) :
    WLimit w (fun a => -f a) l (-x) :=
  ⟨hf.1.neg, hf.2.neg⟩

theorem sub (hf : WLimit w f l x) (hg : WLimit w g l y) :
    WLimit w (fun a => f a - g a) l (x - y) :=
  ⟨hf.1.sub hg.1, hf.2.sub hg.2⟩

theorem sum {ι : Type*} {s : Finset ι} {f : ι → α → Arr I} {x : ι → Arr I}
    (h : ∀ i ∈ s, WLimit w (f i) l (x i)) :
    WLimit w (fun a => ∑ i ∈ s, f i a) l (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem norm_sub (hf : WLimit w f l x) :
    Tendsto (fun a => wnorm w (f a - x)) l (𝓝 0) :=
  tendsto_order.2
    ⟨fun _ hb => Eventually.of_forall fun _ => hb.trans_le (wnorm_nonneg ..),
     fun _ hb => (hf.2 _ (half_pos hb)).mono fun _ ha =>
       ha.wnorm_le.trans_lt (half_lt_self hb)⟩

theorem norm (hf : WLimit w f l x) :
    Tendsto (fun a => wnorm w (f a)) l (𝓝 (wnorm w x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hf.2 _ (half_pos hε), hf.eventually_fits] with a ha ha'
  rw [Real.dist_eq, abs_lt]
  constructor
  · have h := ha'.self.sub ha
    rw [sub_sub_cancel] at h
    linarith only [h.wnorm_le, hε]
  · have h := ha.add hf.1.self
    rw [sub_add_cancel] at h
    linarith only [h.wnorm_le, hε]

theorem coord (hf : WLimit w f l x) (i : I) :
    Tendsto (fun a => f a i) l (𝓝 (x i)) :=
  tendsto_pi_nhds.mp hf.2.tendsto i

theorem smul {p : α → ℂ} {c : ℂ} (hf : WLimit w f l x) (hp : Tendsto p l (𝓝 c)) :
    WLimit w (fun a => p a • f a) l (c • x) := by
  have h : Tendsto (fun a => ‖p a‖ * wnorm w (f a - x) + ‖p a - c‖ * wnorm w x) l (𝓝 0) := by
    simpa only [mul_zero, sub_self, norm_zero, zero_mul, add_zero] using
      (hp.norm.mul hf.norm_sub).add ((hp.sub_const c).norm.mul_const (wnorm w x))
  refine of_bound (hf.1.smul _) h ?_
  filter_upwards [hf.eventually_fits] with a ha
  rw [← sub_add_sub_cancel _ (p a • x) _, ← smul_sub, ← sub_smul]
  exact ((ha.sub hf.1).self.smul _).add (hf.1.self.smul _)

theorem rsmul {p : α → ℝ} {c : ℝ} (hf : WLimit w f l x) (hp : Tendsto p l (𝓝 c)) :
    WLimit w (fun a => p a • f a) l (c • x) := by
  have hpc : Tendsto (fun a => (p a : ℂ)) l (𝓝 (c : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hp
  simpa only [Complex.coe_smul] using hf.smul hpc

/-- Applying a family of operators when uniformly bounded and convergent on
the limit input. -/
theorem map_var {T : α → Op I J} {y : Arr J} {c : ℝ} (hf : WLimit w f l x)
    (hb : ∀ᶠ a in l, Bd w z (T a) c) (ht : WLimit z (fun a => T a x) l y) :
    WLimit z (fun a => T a (f a)) l y := by
  have h : WLimit z (fun a => T a (f a - x)) l 0 := by
    apply to_zero (b := fun a => c * wnorm w (f a - x))
    · simpa only [mul_zero] using hf.norm_sub.const_mul c
    · filter_upwards [hb, hf.eventually_fits] with a ha ha'
      exact ha.ap (ha'.sub hf.1).self
  simpa only [map_sub, sub_add_cancel, zero_add] using h.add ht

theorem map {T : Op I J} (hf : WLimit w f l x) (hT : Maps w z T) :
    WLimit z (fun a => T (f a)) l (T x) :=
  ⟨hT.ap hf.1, hf.2.map hT⟩

theorem wmono (hf : WLimit w f l x) (h : w' ≤ w) : WLimit w' f l x :=
  hf.map (Maps.id.wmono le_rfl h)

end WLimit

namespace WContinuousOn

variable [TopologicalSpace α] {s : Set α}

theorem fits (h : WContinuousOn w f s) {a} (ha : a ∈ s) : Fits w (f a) := (h a ha).fits

theorem const (hx : Fits w x) : WContinuousOn w (fun _ => x) s := fun _ _ => .const hx

theorem zero : WContinuousOn w (fun _ => 0) s := const Fits.zero

theorem mono {t : Set α} (hf : WContinuousOn w f s) (ht : t ⊆ s) :
    WContinuousOn w f t :=
  fun a ha => (hf a (ht ha)).mono_left (nhdsWithin_mono _ ht)

theorem congr (hf : WContinuousOn w f s) (h : s.EqOn g f) :
    WContinuousOn w g s := by
  intro a ha
  rw [h ha]
  exact (hf a ha).congr (eventually_mem_nhdsWithin.mono fun _ hb => (h hb).symm)

theorem comp [TopologicalSpace β] {t : Set β} {p : β → α} (hf : WContinuousOn w f s)
    (hp : ContinuousOn p t) (hm : Set.MapsTo p t s) :
    WContinuousOn w (fun b => f (p b)) t :=
  fun b hb => (hf _ (hm hb)).comp ((hp b hb).tendsto_nhdsWithin hm)

theorem add (hf : WContinuousOn w f s) (hg : WContinuousOn w g s) :
    WContinuousOn w (fun a => f a + g a) s :=
  fun a ha => (hf a ha).add (hg a ha)

theorem neg (hf : WContinuousOn w f s) :
    WContinuousOn w (fun a => -f a) s :=
  fun a ha => (hf a ha).neg

theorem sub (hf : WContinuousOn w f s) (hg : WContinuousOn w g s) :
    WContinuousOn w (fun a => f a - g a) s :=
  fun a ha => (hf a ha).sub (hg a ha)

theorem sum {ι : Type*} {t : Finset ι} {f : ι → α → Arr I}
    (h : ∀ i ∈ t, WContinuousOn w (f i) s) :
    WContinuousOn w (fun a => ∑ i ∈ t, f i a) s :=
  fun a ha => WLimit.sum fun i hi => h i hi a ha

theorem norm (hf : WContinuousOn w f s) :
    ContinuousOn (fun a => wnorm w (f a)) s :=
  fun a ha => (hf a ha).norm

theorem coord (hf : WContinuousOn w f s) (i : I) :
    ContinuousOn (fun a => f a i) s :=
  fun a ha => (hf a ha).coord i

theorem smul {p : α → ℂ} (hf : WContinuousOn w f s) (hp : ContinuousOn p s) :
    WContinuousOn w (fun a => p a • f a) s :=
  fun a ha => (hf a ha).smul (hp a ha)

theorem rsmul {p : α → ℝ} (hf : WContinuousOn w f s) (hp : ContinuousOn p s) :
    WContinuousOn w (fun a => p a • f a) s :=
  fun a ha => (hf a ha).rsmul (hp a ha)

theorem map {T : Op I J} (hf : WContinuousOn w f s) (hT : Maps w z T) :
    WContinuousOn z (fun a => T (f a)) s :=
  fun a ha => (hf a ha).map hT

theorem wmono (hf : WContinuousOn w f s) (h : w' ≤ w) :
    WContinuousOn w' f s :=
  fun a ha => (hf a ha).wmono h

end WContinuousOn

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
