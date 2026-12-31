module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt

/-!
# Tame jet estimates at one zoom scale

`ZoomAt b k R f x` asks that derivatives up to order k cost
`R^(j-1)` at order j (with natural subtraction), on budget b.
Here R is an arbitrary hyperreal ≥ 1; to ease operations, we use
`max 1 R` instead when needed. The order k may also be nonstandard.
No power of R is spent at orders zero or one.

Equivalently, bound the value of f and zoom in by R on both source and
target, centered at x and f(x). Then require all jets through k
of this rescaled germ to stay within budget. Hence in particular
composition, assuming PowClosed as in JetAt. Most signatures
parallel the corresponding JetAt lemmas.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Topology
open scoped FastInstances FastInstances.Normed

variable {E F G H : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]
variable [NormedAddCommGroup H] [NormedSpace ℝ H]

structure ZoomAt (b : Budget) (k : Hy ℕ) (R : Hy ℝ) (f : Hy (E → F)) (x : Hy E) : Prop where
  jet {j : Hy ℕ} : Ev (j ≤ k) → JetAt b j (max 1 R ^ (j - 1)) f x

namespace ZoomAt

def zoom (r : ℝ) (f : E → F) (x : E) (y : E) := r • (f (x + r⁻¹ • y) - f x)

/-! ## Change of scale -/

section

variable {r : ℝ}

private theorem d_mul (hr : r ≠ 0) (f : E → F) (x : E) :
    fderiv ℝ (fun z => r • f z) x = r • fderiv ℝ f x :=
  letI := invertibleOfNonzero hr
  fderiv_const_smul_of_invertible (f := f) r

private theorem d_shift (r : ℝ) (f : E → F) (x y : E) :
    fderiv ℝ (fun z => f (x + r • z)) y = r • fderiv ℝ f (x + r • y) := by
  rw [fderiv_comp_smul r (f := fun z => f (x + z)), fderiv_comp_add_left]

theorem fderiv_zoom (hr : r ≠ 0) (f : E → F) (x y : E) :
    fderiv ℝ (zoom r f x) y = fderiv ℝ f (x + r⁻¹ • y) := by
  unfold zoom
  rw [d_mul hr, fderiv_sub_const, d_shift, smul_inv_smul₀ hr]

private theorem iter_shift (hr : r ≠ 0) (f : E → F) (x : E) (n : ℕ) :
    iteratedFDeriv ℝ n (fun z => f (x + r • z)) =
      fun y => r ^ n • iteratedFDeriv ℝ n f (x + r • y) := by
  induction n with
  | zero => simp only [pow_zero, one_smul]; rfl
  | succ n ih =>
    funext y
    rw [iteratedFDeriv_succ_eq_comp_left, iteratedFDeriv_succ_eq_comp_left,
      Function.comp_apply, ih, d_mul (pow_ne_zero n hr), d_shift]
    rw [Function.comp_apply, pow_succ, ← mul_smul, map_smul]

theorem norm_iter_zoom (hr : 0 < r) (f : E → F) (x y : E) {j : ℕ} (hj : j ≠ 0) :
    ‖iteratedFDeriv ℝ j (zoom r f x) y‖ =
      (r ^ (j - 1))⁻¹ * ‖iteratedFDeriv ℝ j f (x + r⁻¹ • y)‖ := by
  cases j with
  | zero => contradiction
  | succ j =>
    rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right,
      Function.comp_apply, Function.comp_apply, LinearIsometryEquiv.norm_map,
      LinearIsometryEquiv.norm_map]
    simp_rw [fderiv_zoom hr.ne']
    rw [iter_shift (inv_ne_zero hr.ne') (fderiv ℝ f), inv_pow, norm_smul,
      Real.norm_of_nonneg (by positivity), Nat.add_sub_cancel]

variable {f : E → F} {x y : E}

@[simp] theorem zoom_zero : zoom r f x 0 = 0 := by simp [zoom]

open scoped ContDiff in
theorem cd_zoom (hr : r ≠ 0) {n : ℕ∞ω} :
    ContDiffAt ℝ n (zoom r f x) y ↔ ContDiffAt ℝ n f (x + r⁻¹ • y) := by
  refine ⟨fun h => ?_, fun h =>
    ((h.comp (f := fun z => x + r⁻¹ • z) y
      (contDiffAt_const.add (contDiffAt_id.const_smul r⁻¹))).sub
      (contDiffAt_const (c := f x))).const_smul r⟩
  have e : f = fun z => f x + r⁻¹ • zoom r f x (r • (z - x)) := by
    ext z; simp [zoom, inv_smul_smul₀ hr]
  rw [e]
  refine contDiffAt_const.add
    ((?_ : ContDiffAt _ _ (fun z => zoom r f x (r • (z - x))) _).const_smul _)
  exact ContDiffAt.comp (g := zoom r f x) (f := fun z => r • (z - x)) _
    (by simpa [smul_inv_smul₀ hr]) ((contDiffAt_id.sub contDiffAt_const).const_smul _)

end

variable {b : Budget} {R S : Hy ℝ} {j k : Hy ℕ}
variable {f g : Hy (E → F)} {x y : Hy E}

theorem of_le (h : ZoomAt b k R f x) (hj : Ev (j ≤ k)) : ZoomAt b j R f x :=
  ⟨fun h' => h.jet ((h'.and hj).mono fun ⟨hi, hj⟩ => hi.trans hj)⟩

theorem mono_budget {c : Budget} (h : ZoomAt b k R f x) (hb : b ≤ c) :
    ZoomAt c k R f x := ⟨fun hj => (h.jet hj).mono_budget hb⟩

theorem cd (h : ZoomAt b k R f x) : Ev (ContDiffAt ℝ k f x) :=
  (h.jet (.of_forall le_rfl)).cd

theorem val (h : ZoomAt b k R f x) : ‖f x‖ ≲[b] 1 := by
  simpa using (h.jet (j := 0) (.of_forall (Nat.zero_le _))).val

theorem jet_one (h : ZoomAt b k R f x) (hk : Ev (1 ≤ k)) :
    JetAt b 1 1 f x := by simpa using h.jet hk

theorem mono (h : ZoomAt b k R f x) (hle : Ev (max 1 R ≤ max 1 S)) :
    ZoomAt b k S f x := by
  refine ⟨fun hj => (h.jet hj).mono (.of_le (.of_forall ?_) (hle.mono fun hi =>
    pow_le_pow_left₀ (by positivity) hi _))⟩
  intro; positivity

theorem iff_max : ZoomAt b k (max 1 R) f x ↔ ZoomAt b k R f x :=
  ⟨fun h => h.mono (.of_forall (by intro; simp)), fun h => h.mono (.of_forall (by intro; simp))⟩

theorem congr (h : ZoomAt b k R f x) (he : Ev (g =ᶠ[𝓝 x] f)) : ZoomAt b k R g x :=
  ⟨fun hj => (h.jet hj).congr he⟩

theorem congr_point (h : ZoomAt b k R f x) (he : Ev (x = y)) : ZoomAt b k R f y :=
  ⟨fun hj => (h.jet hj).congr_point he⟩

theorem jet' (h : ZoomAt b k R f x) (hR : Ev (1 ≤ R)) (hj : Ev (j ≤ k)) :
    JetAt b j (R ^ (j - 1)) f x :=
  (h.jet hj).mono (.of_ev_eq (hR.mono fun hi => by rw [max_eq_right hi]))

theorem of_iter (h : Ev (ContDiffAt ℝ k f x))
    (hv : ‖f x‖ ≲[b] 1)
    (hi : ∀ j : Hy ℕ, Ev (j ≠ 0 ∧ j ≤ k) →
      ‖iteratedFDeriv ℝ j f x‖ ≲[b] max 1 R ^ (j - 1)) :
    ZoomAt b k R f x := by
  refine ⟨fun {j} hj => .of_iter ?_ ?_⟩
  · exact (h.and hj).mono fun ⟨hc, hj⟩ => hc.of_le (by exact_mod_cast hj)
  intro l hl
  by_cases he : Ev (l = 0)
  · exact .trans (.of_ev_eq (he.mono fun he => by rw [he, norm_iteratedFDeriv_zero]))
      (hv.trans (.of_le (.of_forall zero_le_one)
        (.of_forall (one_le_pow₀ (le_max_left ..)))))
  exact (hi l ((ev_not.mpr he).and ((hl.and hj).mono fun ⟨hl, hj⟩ => hl.trans hj))).trans
    (.of_le (.of_forall (by intro; positivity)) (hl.mono fun hl =>
      pow_le_pow_right₀ (le_max_left ..) (by omega)))

theorem of_jet (h : JetAt b k 1 f x) : ZoomAt b k R f x :=
  ⟨fun hj => (h.of_le hj).mono (.of_le (.of_forall zero_le_one)
    (.of_forall (one_le_pow₀ (le_max_left ..))))⟩

theorem one_iff : ZoomAt b k 1 f x ↔ JetAt b k 1 f x :=
  ⟨fun h => by simpa using h.jet (.of_forall le_rfl), of_jet⟩

theorem jet_zoom (h : ZoomAt b k R f (x + R⁻¹ • y)) (hR : Ev (1 ≤ R))
    (hv : ‖zoom R f x y‖ ≲[b] 1) :
    JetAt b k 1 (zoom R f x) y := by
  have hp : Ev (0 < R) := hR.mono fun hi => zero_lt_one.trans_le hi
  refine .of_iter ((h.cd.and hp).mono fun ⟨hc, hp⟩ => (cd_zoom hp.ne').mpr hc)
    (fun j hj => ?_)
  by_cases he : Ev (j = 0)
  · exact .trans (.of_ev_eq (he.mono fun he => by rw [he, norm_iteratedFDeriv_zero])) hv
  have hb := (h.jet' hR hj).iter (.of_forall le_rfl)
  exact .trans (.of_ev_eq ((hp.and (ev_not.mpr he)).mono fun ⟨hp, hj⟩ =>
    norm_iter_zoom hp _ _ _ hj))
    ((Budget.Bound.mul .rfl hb).trans (.of_ev_eq (hp.mono fun hp =>
      inv_mul_cancel₀ (by positivity))))

theorem of_jet_zoom (hR : Ev (1 ≤ R)) (hv : ‖f (x + R⁻¹ • y)‖ ≲[b] 1)
    (h : JetAt b k 1 (zoom R f x) y) :
    ZoomAt b k R f (x + R⁻¹ • y) := by
  have hp : Ev (0 < R) := hR.mono fun hi => zero_lt_one.trans_le hi
  refine of_iter ((h.cd.and hp).mono fun ⟨hc, hp⟩ => (cd_zoom hp.ne').mp hc)
    hv (fun j hj => .trans (.of_ev_eq ?_) (Budget.Bound.mul_right .rfl (h.iter hj.right)))
  filter_upwards [hp, hR, hj.left] with i hp hi hj
  rw [max_eq_right hi, norm_iter_zoom hp _ _ _ hj, mul_inv_cancel_left₀ (by positivity)]

theorem iff_zoom (hR : Ev (1 ≤ R)) :
    ZoomAt b k R f x ↔ ‖f x‖ ≲[b] 1 ∧ JetAt b k 1 (zoom R f x) 0 := by
  constructor
  · intro h
    refine ⟨h.val, jet_zoom (by simpa) hR ?_⟩
    simp only [zoom_zero, norm_zero]
    exact .zero
  · rintro ⟨hv, h⟩
    simpa using of_jet_zoom hR (x := x) (y := 0) (by simpa) h

theorem zoom_jet (h : ZoomAt b k R f x) (hR : Ev (1 ≤ R)) :
    JetAt b k 1 (zoom R f x) 0 := ((iff_zoom hR).mp h).2

theorem zoom_sub (r : ℝ) (f : E → F) (x y z : E) :
    zoom r f x z - zoom r f x y = zoom r f (x + r⁻¹ • y) (-y + z) := by
  simp [zoom, ← smul_sub, smul_add, ← add_assoc]

theorem jet_zoom_centered (h : ZoomAt b k R f (x + R⁻¹ • y)) (hR : Ev (1 ≤ R)) :
    JetAt b k 1 (fun z => zoom R f x z - zoom R f x y) y := by
  simp only [zoom_sub]
  exact JetAt.comp_add_left _ (by simpa using h.zoom_jet hR)

/-! ## Operations -/

theorem const {c : Hy F} (hc : ‖c‖ ≲[b] 1) : ZoomAt b k R (fun _ => c) x :=
  of_jet (.const hc)

theorem zero : ZoomAt b k R (fun _ => (0 : F)) x :=
  of_jet .zero

theorem add (hf : ZoomAt b k R f x) (hg : ZoomAt b k R g x) :
    ZoomAt b k R (fun y => f y + g y) x :=
  ⟨fun hj => (hf.jet hj).add (hg.jet hj)⟩

theorem neg (hf : ZoomAt b k R f x) :
    ZoomAt b k R (fun y => -f y) x :=
  ⟨fun hj => (hf.jet hj).neg⟩

theorem sub (hf : ZoomAt b k R f x) (hg : ZoomAt b k R g x) :
    ZoomAt b k R (fun y => f y - g y) x :=
  ⟨fun hj => (hf.jet hj).sub (hg.jet hj)⟩

theorem sum {ι : Type*} {s : Finset ι} {f : Hy (ι → E → F)}
    (h : ∀ i ∈ s, ZoomAt b k R (f i) x) : ZoomAt b k R (fun y => ∑ i ∈ s, f i y) x :=
  ⟨fun hj => JetAt.sum (f := f) (fun i hi => (h i hi).jet hj)⟩

protected theorem id (hx : ‖x‖ ≲[b] 1) : ZoomAt b k R (fun y => y) x :=
  of_jet (.id hx)

theorem prodMk {g : Hy (E → G)} (hf : ZoomAt b k R f x) (hg : ZoomAt b k R g x) :
    ZoomAt b k R (fun y => (f y, g y)) x :=
  ⟨fun hj => (hf.jet hj).prodMk (hg.jet hj)⟩

theorem fst {f : Hy (E → F × G)} (hf : ZoomAt b k R f x) :
    ZoomAt b k R (fun y => (f y).1) x :=
  ⟨fun hj => (hf.jet hj).fst⟩

theorem snd {f : Hy (E → F × G)} (hf : ZoomAt b k R f x) :
    ZoomAt b k R (fun y => (f y).2) x :=
  ⟨fun hj => (hf.jet hj).snd⟩

theorem of_clm {L : Hy (E →L[ℝ] F)} (hL : ‖L‖ ≲[b] 1) (hv : ‖L x‖ ≲[b] 1) :
    ZoomAt b k R (fun y => L y) x :=
  of_jet (.of_clm hL hv)

theorem clm_comp {L : Hy (F →L[ℝ] G)} (hf : ZoomAt b k R f x) (hL : ‖L‖ ≲[b] 1) :
    ZoomAt b k R (fun y => L (f y)) x :=
  ⟨fun hj => by simpa only [one_mul] using (hf.jet hj).clm_comp hL⟩

theorem map (L : F →L[ℝ] G) (hf : ZoomAt b k R f x) :
    ZoomAt b k R (fun y => L (f y)) x :=
  hf.clm_comp (L := L) (.const _)

theorem comp_add_left (a : Hy E) (hf : ZoomAt b k R f (a + x)) :
    ZoomAt b k R (fun y => f (a + y)) x :=
  ⟨fun hj => (hf.jet hj).comp_add_left a⟩

section Pi
variable {ι : Type*} [Fintype ι] {W : ι → Type*}
variable [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)]
variable {p : Hy (E → ∀ i, W i)}

theorem apply (hp : ZoomAt b k R p x) (i : ι) : ZoomAt b k R (fun y => p y i) x :=
  ⟨fun hj => (hp.jet hj).apply i⟩

theorem pi (hp : ∀ i, ZoomAt b k R (fun y => p y i) x) : ZoomAt b k R p x :=
  ⟨fun hj => JetAt.pi fun i => (hp i).jet hj⟩

end Pi

theorem const_smul {c : Hy ℝ} (hf : ZoomAt b k R f x) (hc : c ≲[b] 1) :
    ZoomAt b k R (fun y => c • f y) x :=
  ⟨fun hj => by simpa only [one_mul] using (hf.jet hj).const_smul hc⟩

/-! ## Composition -/

theorem zoom_comp {r : ℝ} (hr : r ≠ 0) (f : E → F) (g : F → G) (x y : E) :
    zoom r (g ∘ f) x y = zoom r g (f x) (zoom r f x y) := by
  simp [zoom, inv_smul_smul₀ hr]

private theorem comp_aux (hR : Ev (1 ≤ R)) {g : Hy (F → G)}
    (hf : ZoomAt b k R f x) (hg : ZoomAt b k R g (f x))
    (hk : b.PowClosed k) : ZoomAt b k R (fun y => g (f y)) x := by
  refine (iff_zoom hR).mpr ⟨hg.val, ((hf.zoom_jet hR).comp_left
    ((hg.zoom_jet hR).congr_point (.of_forall (by simp))) hk).congr ?_⟩
  exact hR.mono fun hi => Eventually.of_forall (zoom_comp (by positivity) _ _ _)

theorem comp_left {g : Hy (F → G)} (hf : ZoomAt b k R f x) (hg : ZoomAt b k R g (f x))
    (hk : b.PowClosed k) : ZoomAt b k R (fun y => g (f y)) x :=
  iff_max.mp (comp_aux (.of_forall (le_max_left ..)) (iff_max.mpr hf) (iff_max.mpr hg) hk)

theorem comp_centered {g : Hy (F → G)} (hg : ZoomAt b k R g (f x))
    (hf : ZoomAt b k R (fun y => f y - f x) x) (hk : b.PowClosed k) :
    ZoomAt b k R (fun y => g (f y)) x := by
  have h : ZoomAt b k R (fun z => g (f x + z)) (f x - f x) :=
    comp_add_left _ (hg.congr_point (.of_forall (by simp)))
  simpa only [add_sub_cancel] using hf.comp_left h hk

theorem clm_apply {f : Hy (E → F →L[ℝ] G)} (hf : ZoomAt b k R f x)
    (hg : ZoomAt b k R g x) (hk : b.PowClosed k) :
    ZoomAt b k R (fun y => f y (g y)) x := by
  have h := hf.prodMk hg
  have hi := JetAt.id (k := k) h.val
  refine h.comp_left (g := fun p => p.1 p.2) (of_jet ?_) hk
  simpa only [one_mul] using hi.fst.clm_apply hi.snd hk

theorem bilinear (L : F →L[ℝ] G →L[ℝ] H) {g : Hy (E → G)}
    (hf : ZoomAt b k R f x) (hg : ZoomAt b k R g x)
    (hk : b.PowClosed k) : ZoomAt b k R (fun y => L (f y) (g y)) x :=
  (hf.map L).clm_apply hg hk

theorem smul {f : Hy (E → ℝ)} (hf : ZoomAt b k R f x) (hg : ZoomAt b k R g x)
    (hk : b.PowClosed k) : ZoomAt b k R (fun y => f y • g y) x :=
  hf.bilinear (ContinuousLinearMap.lsmul ℝ ℝ) hg hk

theorem mul {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {f g : Hy (E → A)}
    (hf : ZoomAt b k R f x) (hg : ZoomAt b k R g x)
    (hk : b.PowClosed k) : ZoomAt b k R (fun y => f y * g y) x :=
  hf.bilinear (.mul ℝ A) hg hk

theorem of_near {f : E → F} {k : ℕ} {y : E} (hf : ContDiffAt ℝ k f y)
    (hx : Near (𝓝 y) x) : ZoomAt b k R f x :=
  of_jet (.of_near hf hx)

theorem post {k : ℕ} {y : F} {g : F → G} (hf : ZoomAt b k R f x)
    (hg : ContDiffAt ℝ k g y) (hy : Near (𝓝 y) (f x)) :
    ZoomAt b k R (fun t => g (f t)) x :=
  hf.comp_left (.of_near hg hy) (.const _)

end ZoomAt

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra
