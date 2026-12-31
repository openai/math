module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.U.Stage.Route
import OAI.MathematicalPhysics.NewtonianGravity.ImplicitConv
import OAI.MathematicalPhysics.NewtonianGravity.IntegralConv
import OAI.MathematicalPhysics.NewtonianGravity.Est

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.U.Stage

open Filter Symp Transmit
open scoped ContDiff Topology

variable {a b : Mode} {n N : ℕ} [NeZero n] [NeZero N]

/-! ## A root lemma -/

namespace Rapid

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

private theorem root {f : ℕ → F → F} (h : CConv ω atTop 0 f id) :
    ∃ y : ℕ → F, Tendsto y atTop (𝓝 0) ∧ ∀ᶠ m in atTop, f m (y m) = 0 := by
  have hi := ((cConv_id (x := ((0:ℝ), (0:F)))).snd.post h).implicit le_top rfl (by
    rw [show (fun z : F => id ((0:ℝ), z).2) = id from rfl, fderiv_id]
    exact ⟨ContinuousLinearEquiv.refl ℝ F, rfl⟩)
  have hc := hi.conv.tendsto_center
  rw [hi.center] at hc
  exact ⟨_, hc, (tendsto_id.prodMk tendsto_const_nhds).eventually hi.solves⟩

/-- Regular zeros persist, with error o(1/m). -/
theorem solve {x : E} {f : ℕ → E → F} {g : E → F} (h : Rapid x f g)
    (hx : g x = 0) (hd : Function.Surjective (fderiv ℝ g x))
    {t : ℕ → F} (ht : Tendsto (fun m : ℕ => (m : ℝ) • t m) atTop (𝓝 0)) :
    ∃ y : ℕ → E, Tendsto y atTop (𝓝 x) ∧
      Tendsto (fun m : ℕ => (m : ℝ) • (y m - x)) atTop (𝓝 0) ∧
      ∀ᶠ m in atTop, f m (y m) = t m := by
  obtain ⟨L, hL⟩ := (fderiv ℝ g x).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hd)
  have hr : Tendsto (fun m : ℕ => (m : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have he : ∀ᶠ m : ℕ in atTop, (m : ℝ) ≠ 0 :=
    (eventually_gt_atTop 0).mono fun _ hm => Nat.cast_ne_zero.mpr hm.ne'
  have hc : CConv ω atTop 0 (fun (m : ℕ) z =>
      (m : ℝ) • (f m (x + (m : ℝ)⁻¹ • L z) - t m)) id := by
    have hs := h.conv.slope (x := (0 : F)) (A := fun _ => x) (m := ω) le_top
      (cConv_const tendsto_const_nhds) (cConv_id.clm L) (cConv_const hr)
      (tendsto_fst.eventually (he.mono fun _ hm => inv_ne_zero hm))
    refine (hs.add (cConv_const (h.rate.tendsto_center.sub ht))).congr ?_ ?_
    · exact .of_forall fun _ => by
        simp only [hx, sub_zero, inv_inv, ← smul_sub, ← smul_add, sub_add_sub_cancel]
    · exact .of_forall fun z => by
        simp only [sub_zero, add_zero]
        exact (DFunLike.congr_fun hL z).symm
  obtain ⟨z, hz, hz'⟩ := root hc
  have hLz : Tendsto (fun m => L (z m)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, map_zero] using (L.continuous.tendsto 0).comp hz
  refine ⟨fun m => x + (m : ℝ)⁻¹ • L (z m), ?_, ?_, ?_⟩
  · simpa only [smul_zero, add_zero] using (hr.smul hLz).const_add x
  · exact hLz.congr' (he.mono fun m hm => by
      simp only [add_sub_cancel_left, smul_inv_smul₀ hm])
  · exact (he.and hz').mono fun _ ⟨hm, hz⟩ =>
      sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left hm)

end Rapid

/-! ## Triangular surjectivity -/

section

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem triangular {f : (P × ℝ) × E → ℝ × E × E}
    {x : (P × ℝ) × E} (hf : DifferentiableAt ℝ f x)
    (h₀ : ∀ z, (f z).1 = z.1.2)
    (hr : Function.Surjective (fderiv ℝ (fun p => (f ((p, x.1.2), x.2)).2.1) x.1.1))
    {c : ℝ} (hc : c ≠ 0)
    (he : ∀ e, (dv f x (0, e)).2 = (0, c • e)) :
    Function.Surjective (fderiv ℝ f x) := by
  let L := fderiv ℝ f x
  have first z : (L z).1 = z.1.2 :=
    (Vary.of_diff hf z).fst.match_of_eq (Vary.id x z).fst.snd (.of_forall h₀)
  have onto : Function.Surjective (fun p => (L ((p, 0), 0)).2.1) := by
    intro y
    obtain ⟨p, hp⟩ := hr y
    have v := ((((Vary.id x.1.1 p).prod (.const _ _ x.1.2)).prod
      (.const _ _ x.2)).post hf).snd.fst
    exact ⟨p, v.eq.symm.trans hp⟩
  rintro ⟨a, b, d⟩
  obtain ⟨p, hp⟩ := onto (b - (L ((0, a), 0)).2.1)
  let z : (P × ℝ) × E := ((0, a), 0) + ((p, 0), 0)
  have hz : (L z).2.1 = b := by
    dsimp only at hp
    unfold z
    rw [map_add, Prod.snd_add, Prod.fst_add, hp, add_sub_cancel]
  let e := c⁻¹ • (d - (L z).2.2)
  refine ⟨z + (0, e), Prod.ext ?_ ?_⟩
  · exact (first _).trans (show a + 0 + 0 = a by simp)
  · change (L _).2 = (b, d)
    have he' : (L (0, e)).2 = (0, d - (L z).2.2) := by
      simpa only [e, dv, L, smul_inv_smul₀ hc] using he e
    rw [map_add, Prod.snd_add, he']
    exact Prod.ext ((add_zero _).trans hz) (add_sub_cancel ..)

end

/-! ## Controls and equations -/

open Drive

def coord (i : Fin 2) : Q →L[ℝ] ℝ := EuclideanSpace.proj i

def diagL : ℝ →L[ℝ] Q :=
  LinearMap.toContinuousLinearMap
    { toFun := diag, map_add' := fun _ _ => ext₂ rfl rfl, map_smul' := fun _ _ => ext₂ rfl rfl }

theorem smul_diag (a b : ℝ) : a • diag b = diag (a*b) := ext₂ rfl rfl

/-- Offsets for the independent bases. -/
abbrev Heights (b : Mode) (N : ℕ) := Sites b N → ℝ

/-- Controls: parameters and base offsets. -/
abbrev Controls (n : ℕ) (b : Mode) (N : ℕ) := Par n × Heights b N

abbrev Equations (b : Mode) (N : ℕ) := ℝ × Heights b N × Heights b N

def rep (b : Mode) (i : ZMod N) : Sites b N :=
  if h : b = .mirror then ⟨0, .inr rfl⟩ else ⟨i, .inl h⟩

omit [NeZero N] in
theorem rep_val (i : Sites b N) : rep b i = i := by
  unfold rep
  split
  · next h => exact Subtype.ext (i.2.resolve_left (not_not.mpr h)).symm
  · rfl

namespace Setup

variable (X : Setup a n b N)

/-- Center in control space. -/
def center : Controls n b N := (X.S.p0, 0)

/-- Base position of site i. -/
def pivot (i : ZMod N) (k : Controls n b N) : Q :=
  X.q + diag (k.2 (rep b i))

/-- Pin: head with opposite position frozen at its base. -/
def pin (rev : Bool) (i : ZMod N) (m : ℕ) (k : Controls n b N) (x : Q) : Q :=
  X.head rev i m k.1 x (X.pivot (i + sign rev 1) k)

/-- Site function: sum of the pins. -/
def site (i : ZMod N) (m : ℕ) (k : Controls n b N) (x : Q) : Q :=
  X.pin false i m k x + X.pin true i m k x

private def readout (k : Controls n b N) (f : ZMod N → Q → Q) : Equations b N :=
  (k.1.2, fun i => f i (X.pivot i k) 0,
    fun i => fderiv ℝ (f i) (X.pivot i k) (diag 1) 0)

private def lhs (m) (k) := X.readout k (fun i => X.site i m k)

private def lhsLim (k) := X.readout k (fun i => X.gap i k.1)

/-- Required coupling, relative to scale r. -/
def bias := -(X.g * X.D.c / X.h)

private def rhs (m : ℕ) : Equations b N :=
  (X.r m * X.bias, fun i => -(X.g * X.r m ^ 2 * X.D.A i), 0)

private def tuned (k : ℕ → Controls n b N) : Prop :=
  Tendsto k atTop (𝓝 X.center) ∧
    Tendsto (fun m : ℕ => (m : ℝ) • (k m - X.center)) atTop (𝓝 0) ∧
    ∀ᶠ m in atTop, X.lhs m (k m) = X.rhs m

/-- Our choice of controls. -/
@[no_expose] def setting : ℕ → Controls n b N := Classical.epsilon X.tuned

def params (m : ℕ) := (X.setting m).1

def basePt (i) (m : ℕ) := X.pivot i (X.setting m)

private theorem pivot_eq (i) (p : Par n) : X.pivot i (p, 0) = X.q :=
  (congrArg (X.q + ·) (map_zero diagL)).trans (add_zero _)

theorem pivot_center (i) : X.pivot i X.center = X.q := X.pivot_eq ..

private def liftBase (b : Mode) (i : ZMod N) : Heights b N →L[ℝ] Q :=
  diagL.comp (.proj (rep b i))

theorem pivot_cd (i) : ContDiffAt ℝ ω (X.pivot i) X.center :=
  contDiffAt_const.add ((liftBase b i).contDiff.contDiffAt.comp _ contDiffAt_snd)

private def freeze (rev : Bool) (i) (z : Controls n b N × Q) :=
  (z.1.1, z.2, X.pivot (i + sign rev 1) z.1)

private theorem freeze_cd (rev i) : ContDiffAt ℝ ω (X.freeze rev i) (X.center, X.q) :=
  contDiffAt_fst.fst.prodMk (contDiffAt_snd.prodMk
    ((X.pivot_cd (i + sign rev 1)).comp (f := Prod.fst) (X.center, X.q) contDiffAt_fst : _))

private theorem freeze_center (rev i) : X.freeze rev i (X.center, X.q) = X.joint :=
  Prod.ext rfl (Prod.ext rfl (X.pivot_center _))

namespace Sound
variable {X : Setup a n b N} (h : X.Sound)
include h

theorem rapid_pin (rev i) :
    Rapid (X.center, X.q) (fun m z => X.pin rev i m z.1 z.2)
      (fun z => X.headLim rev i z.1.1 z.2) := by
  have hr := h.rapid_head rev i
  rw [← X.freeze_center rev i] at hr
  exact (hr.pre (X.freeze_cd rev i) : _)

theorem rapid_site (i) :
    Rapid (X.center, X.q) (fun m z => X.site i m z.1 z.2)
      (fun z => X.gap i z.1.1 z.2) :=
  ((h.rapid_pin false i).add (h.rapid_pin true i)).congr (.of_forall fun _ => rfl)
    (.of_forall fun _ => sub_eq_add_neg ..)

theorem rapid_dsite (i) :
    Rapid (X.center, X.q) (fun m z => fderiv ℝ (X.site i m z.1) z.2)
      (fun z => fderiv ℝ (X.gap i z.1.1) z.2) := (h.rapid_site i).right

omit h in
private theorem pre_pivot (X : Setup a n b N) (i)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℕ → Controls n b N × Q → E} {g}
    (hf : Rapid (X.center, X.q) f g) :
    Rapid X.center (fun m k => f m (k, X.pivot i k)) (fun k => g (k, X.pivot i k)) := by
  rw [← X.pivot_center i] at hf
  exact Rapid.pre (p := fun k => (k, X.pivot i k)) hf (contDiffAt_id.prodMk (X.pivot_cd i))

theorem rapid_dsite_pivot (i) :
    Rapid X.center (fun m k => fderiv ℝ (X.site i m k) (X.pivot i k))
      (fun k => fderiv ℝ (X.gap i k.1) (X.pivot i k)) :=
  pre_pivot X i (h.rapid_dsite i)

private theorem rapid_lhs : Rapid X.center X.lhs X.lhsLim := by
  unfold lhs lhsLim readout
  refine .prod (.fixed contDiffAt_fst.snd) (.prod (.pi fun i => ?_) (.pi fun i => ?_))
  · exact (pre_pivot X i (h.rapid_site i)).clm (coord 0)
  · exact ((h.rapid_dsite_pivot i).clm (.apply ℝ Q (diag 1))).clm (coord 0)

theorem coupling_zero : X.S.p0.2 = 0 :=
  congrArg Prod.snd h.contact.p0_eq

private theorem lhs_zero : X.lhsLim X.center = 0 := by
  refine Prod.ext h.coupling_zero (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
  · change X.gap i X.S.p0 (X.pivot i X.center) 0 = 0
    rw [X.pivot_center, h.contact.value]
    rfl
  · change fderiv ℝ (X.gap i X.S.p0) (X.pivot i X.center) _ 0 = 0
    rw [X.pivot_center, h.contact.slope]
    rfl

theorem gap_cd (i) : ContDiffAt ℝ ω (X.gap i X.S.p0) X.q :=
  (h.rapid_site i).conv.contDiffAt.comp (f := fun x => (X.center, x)) X.q
    (contDiffAt_const.prodMk contDiffAt_id)

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

omit h in
private theorem vmap (L : F →L[ℝ] G) {f : E → F} {x u v} (hf : Vary f x u v) :
    Vary (fun x => L (f x)) x u (L v) := by
  rw [← hf.eq]
  exact Vary.of_has (L.hasFDerivAt.comp x hf.diff.hasFDerivAt) _

omit h in
private theorem vpost {f : E → F} {g : F → G} {x u v y}
    (hf : Vary f x u v) (hg : DifferentiableAt ℝ g y) (he : f x = y) :
    Vary (fun x => g (f x)) x u (dv g y v) := by
  subst y
  exact hf.post hg

end

/-- Response to varying the heights (base positions). -/
private theorem response (hf : DifferentiableAt ℝ X.lhsLim X.center) (e) :
    (dv X.lhsLim X.center (0, e)).2 = (0, (2*X.g) • e) := by
  have v := (((Vary.const _ e X.S.p0).prod (Vary.id 0 e)).post hf).snd
  have bas (i : Sites b N) :
      Vary (fun y => X.pivot i (X.S.p0, y)) 0 e ((e i) • diag 1) := by
    have vp : Vary (fun y => X.pivot i (X.S.p0, y)) 0 e (diag (e (rep b i))) :=
      (Vary.of_has (x := 0) ((liftBase b i).hasFDerivAt.const_add X.q) e : _)
    rw [smul_diag, mul_one]
    simpa only [rep_val] using vp
  let π (i) : Heights b N →L[ℝ] ℝ := .proj i
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · have hd := (h.gap_cd i).differentiableAt (by simp)
    have hg := vpost (bas i) hd (X.pivot_center i)
    refine ((vmap (π i) v.fst).eq.symm.trans (vmap (coord 0) hg).eq).trans ?_
    rw [dv, h.contact.slope]
    rfl
  · have hd := ((h.gap_cd i).fderiv_right (m := ω) le_top).differentiableAt (by simp)
    have hg := vmap (.apply ℝ Q (diag 1)) (vpost (bas i) hd (X.pivot_center i))
    refine ((vmap (π i) v.snd).eq.symm.trans (vmap (coord 0) hg).eq).trans ?_
    change fderiv ℝ (fderiv ℝ (X.gap i X.S.p0)) X.q ((e i) • diag 1) (diag 1) 0 =
      2 * X.g * e i
    rw [map_smul, smul_apply, h.contact.quadratic, PiLp.smul_apply, PiLp.smul_apply,
      sqs_apply, diag_apply, smul_eq_mul, smul_eq_mul, one_pow, mul_one, mul_comm]

private theorem lhs_rank : Function.Surjective (fderiv ℝ X.lhsLim X.center) := by
  have hf := h.rapid_lhs.diff.self_of_nhds
  refine triangular hf (fun _ => rfl) ?_ (by est [h.contact.g_pos]) (h.response hf)
  have eq : (fun p => (X.lhsLim ((p, X.center.1.2), X.center.2)).2.1) =
      X.displacements := by
    ext p i
    change X.gap i (p, X.S.p0.2) (X.pivot i ((p, X.S.p0.2), 0)) 0 = _
    rw [X.pivot_eq, h.coupling_zero]
    rfl
  rw [eq]
  exact h.contact.rank

private theorem rhs_decay :
    Tendsto (fun m : ℕ => (m : ℝ) • X.rhs m) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun m : ℕ => (m : ℝ) * (X.r m * X.bias)) atTop (𝓝 0) := by
    simpa only [zero_mul, mul_assoc] using h.r_decay.mul_const X.bias
  have h₂ (i : Sites b N) :
      Tendsto (fun m : ℕ => (m : ℝ) * -(X.g * X.r m ^ 2 * X.D.A i)) atTop (𝓝 0) := by
    have ht := (h.r_decay.mul h.r_tends).mul_const (-X.g * X.D.A i)
    rw [zero_mul, zero_mul] at ht
    exact ht.congr' (.of_forall fun m => by dsimp only; est)
  simp only [rhs, Prod.smul_mk, smul_zero]
  refine h₁.prodMk_nhds ((tendsto_pi_nhds.mpr fun i => ?_).prodMk_nhds tendsto_const_nhds)
  exact h₂ i

private theorem solution : X.tuned X.setting :=
  Classical.epsilon_spec (h.rapid_lhs.solve h.lhs_zero h.lhs_rank h.rhs_decay)

theorem setting : Tendsto X.setting atTop (𝓝 X.center) :=
  h.solution.1

theorem params : Tendsto X.params atTop (𝓝 X.S.p0) :=
  h.setting.fst_nhds

theorem basePt (i) : Tendsto (X.basePt i) atTop (𝓝 X.q) := by
  rw [← X.pivot_center i]
  exact (X.pivot_cd i).continuousAt.tendsto.comp h.setting

theorem slow :
    Tendsto (fun m : ℕ => (m : ℝ) * ‖X.params m - X.S.p0‖) atTop (𝓝 0) := by
  have ht : Tendsto (fun m : ℕ => (m : ℝ) • (X.params m - X.S.p0)) atTop (𝓝 0) :=
    h.solution.2.1.fst_nhds
  simpa only [norm_smul, Real.norm_natCast, norm_zero] using ht.norm

theorem bias_eq :
    ∀ᶠ m in atTop, (X.params m).2 = X.r m * X.bias :=
  h.solution.2.2.mono fun _ he => congrArg Prod.fst he

/-! ## Symmetry of the site functions -/

end Sound

/-- Joint neighborhood for the site functions with variable controls. -/
def localFilter : Filter (ℕ × Controls n b N × Q) := atTop ×ˢ 𝓝 (X.center, X.q)

private theorem freeze_tends (rev i) :
    Tendsto (Prod.map id (X.freeze rev i)) X.localFilter (atTop ×ˢ 𝓝 X.joint) := by
  rw [← X.freeze_center rev i]
  exact tendsto_id.prodMap (X.freeze_cd rev i).continuousAt

namespace Sound
variable {X : Setup a n b N} (h : X.Sound)
include h

theorem pin_good (rev i) :
    ∀ᶠ z in X.localFilter, PinGood z.2.1.1.2 (X.pin rev i z.1 z.2.1) z.2.2 :=
  ((X.freeze_tends rev i).eventually (h.head_good rev i) : _)

theorem site_good (i) :
    ∀ᶠ z in X.localFilter, PinGood z.2.1.1.2 (X.site i z.1 z.2.1) z.2.2 :=
  ((h.pin_good false i).and (h.pin_good true i)).mono fun _ hz => hz.1.add hz.2

private theorem pivot_swap (i k) : swap (X.pivot i k) = X.pivot i k := by
  rw [pivot, swap_add, h.contact.center, swap_diag]

private theorem pin_comm (ha : a ≠ .stagger) (rev i) :
    ∀ᶠ z in X.localFilter,
      X.pin rev i z.1 z.2.1 (swap z.2.2) = swap (X.pin rev i z.1 z.2.1 z.2.2) := by
  refine ((X.freeze_tends rev i).eventually (h.head_comm ha rev i)).mono fun z he => ?_
  simpa only [Prod.map, id_eq, freeze, pin, h.pivot_swap] using he

section
omit h [NeZero n] [NeZero N]

private theorem same_rep (hr : Arrow a n b N) (hb : b ≠ .free) (i j : ZMod N) :
    rep b i = rep b j := by
  cases hr with
  | stagger => rw [Subsingleton.elim i j]
  | sync => simp [rep]
  | _ => exact (hb rfl).elim

private theorem sign_eq (hr : Arrow a n b N) (hb : b ≠ .free) (rev) :
    (sign rev 1 : ZMod N) = 1 := by
  cases hr with
  | stagger => exact Subsingleton.elim ..
  | sync => cases rev <;> decide
  | _ => exact (hb rfl).elim

private theorem stagger_props (hr : Arrow a n b N) (ha : a = .stagger) (i : ZMod N) :
    b ≠ .free ∧ i + 1 = i := by
  subst a
  cases hr
  exact ⟨by decide, Subsingleton.elim ..⟩

private theorem mirror_step (hr : Arrow a n b N) {i : ZMod N} (hi : (rep b i).1 ≠ i) :
    b = .mirror ∧ (rep b i).1 = i+1 := by
  unfold rep at hi ⊢
  split at hi
  · next hb =>
      rw [dite_eq_left hb]
      subst b
      cases hr
      exact ⟨rfl, (by decide : ∀ i : ZMod 2, 0 ≠ i → 0 = i+1) i hi⟩
  · exact (hi rfl).elim

end

private theorem pivot_same (hb : b ≠ .free) (i j k) : X.pivot i k = X.pivot j k := by
  rw [pivot, pivot, same_rep h.arrow hb i j]

private theorem site_reverse (hb : b ≠ .free) (i) :
    ∀ᶠ z in X.localFilter, X.site i z.1 z.2.1 (swap z.2.2) =
      swap (X.site (i+1) z.1 z.2.1 z.2.2) := by
  have e (rev) : ∀ᶠ z in X.localFilter, X.pin rev i z.1 z.2.1 (swap z.2.2) =
      swap (X.pin (!rev) (i+1) z.1 z.2.1 z.2.2) := by
    refine ((X.freeze_tends rev i).eventually (h.head_reverse hb rev i)).mono fun z he => ?_
    simp only [Prod.map, id_eq, freeze, h.pivot_swap, sign_eq h.arrow hb] at he
    rw [pin, pin, sign_eq h.arrow hb, he, h.pivot_same hb _ ((i+1) + sign (!rev) 1)]
  filter_upwards [e false, e true] with z hf hg
  rw [site, site, hf, hg, Bool.not_false, Bool.not_true, swap_add, add_comm]

private theorem site_swap (i) :
    ∀ᶠ z in X.localFilter, X.site i z.1 z.2.1 (swap z.2.2) =
      swap (X.site i z.1 z.2.1 z.2.2) := by
  by_cases ha : a = .stagger
  · obtain ⟨hb, he⟩ := stagger_props h.arrow ha i
    simpa only [he] using h.site_reverse hb i
  · filter_upwards [h.pin_comm ha false i, h.pin_comm ha true i] with z hf hg
    rw [site, site, hf, hg, swap_add]

theorem local_germ {P : ℕ × Controls n b N × Q → Prop} (i)
    (hp : ∀ᶠ z in X.localFilter, P z) :
    ∀ᶠ m in atTop, ∀ᶠ x in 𝓝 (X.basePt i m), P (m, X.setting m, x) := by
  obtain ⟨_, ha, _, hb, he⟩ := eventually_prod_iff.mp hp
  refine (ha.and ((h.setting.prodMk_nhds (h.basePt i)).eventually hb.eventually_nhds)).mono
    fun m ⟨hm, hn⟩ => ?_
  exact ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hn).mono fun _ => he hm

private theorem reduce (i) :
    X.D.A i = X.D.A (rep b i) ∧
    X.basePt i = X.basePt (rep b i) ∧
    ∀ᶠ m in atTop, X.site i m (X.setting m) =ᶠ[𝓝 (X.basePt i m)]
      X.site (rep b i) m (X.setting m) := by
  by_cases hi : (rep b i).1 = i
  · rw [hi]
    exact ⟨rfl, rfl, .of_forall fun _ => .rfl⟩
  obtain ⟨hb, hr⟩ := mirror_step h.arrow hi
  have hf : b ≠ .free := hb ▸ (by decide : Mode.mirror ≠ .free)
  rw [hr]
  refine ⟨(h.admissible.same hb _).trans (h.admissible.same hb _).symm,
    funext fun _ => h.pivot_same hf .., ?_⟩
  exact h.local_germ i (((h.site_swap i).and (h.site_reverse hf i)).mono
    fun _ he => swap.injective (he.1.symm.trans he.2))

end Sound

/-- Site function after tuning. -/
def fitted (i) (m) := X.site i m (X.setting m)

/-- Effective coupling recovered from the off-diagonal. -/
def fit (i) (m) :=
  -(fderiv ℝ (X.fitted i m) (X.basePt i m) e₂ 0) / (X.g * X.r m)

private theorem row (L : Op Q) (h : L (diag 1) 0 = 0) (x : Q) :
    L x 0 = (x 1 - x 0) * L e₂ 0 := by
  have hx : x = (x 0) • diag 1 + (x 1 - x 0) • e₂ := by
    refine ext₂ ?_ ?_
    · change x 0 = x 0 * 1 + _ * 0
      rw [mul_one, mul_zero, add_zero]
    · change x 1 = x 0 * 1 + _ * 1
      rw [mul_one, mul_one, add_sub_cancel]
  conv_lhs => rw [hx]
  rw [map_add, map_smul, map_smul, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, h,
    smul_zero, zero_add, smul_eq_mul]

private theorem shape {f : Q → Q} {x : Q} (hx : swap x = x)
    (hf : DifferentiableAt ℝ f x) (hc : ∀ᶠ y in 𝓝 x, f (swap y) = swap (f y))
    {a r : ℝ} (hv : f x 0 = -(r * a)) (hs : fderiv ℝ f x (diag 1) 0 = 0) :
    f x = (-r) • diag a ∧
    ∀ u, fderiv ℝ f x u = -(fderiv ℝ f x e₂ 0) • (u - swap u) := by
  have h₀ : f x 0 = -r * a := hv.trans (neg_mul ..).symm
  have he := hc.self_of_nhds
  rw [hx] at he
  refine ⟨ext₂ h₀ ((congrArg (coord 1) he).trans h₀), fun u => ?_⟩
  let L := fderiv ℝ f x
  have comm : L (swap u) = swap (L u) :=
    (Sound.vpost (Vary.of_has swapL.hasFDerivAt u) hf hx).match_of_eq
      (Sound.vmap swapL (Vary.of_diff hf u)) hc
  refine ext₂ ?_ ?_
  · change L u 0 = -(L e₂ 0) * (u 0 - u 1)
    est [row L hs u]
  · change swap (L u) 0 = -(L e₂ 0) * (u 1 - u 0)
    rw [← comm, row L hs, swap_one_idx, swap_zero_idx]
    est

namespace Sound
variable {X : Setup a n b N} (h : X.Sound)
include h

theorem fit_shape (i) :
    ∀ᶠ m in atTop, X.fitted i m (X.basePt i m) = (-(X.g * X.r m ^ 2)) • diag (X.D.A i) ∧
      ∀ u, fderiv ℝ (X.fitted i m) (X.basePt i m) u =
        (X.g * X.r m * X.fit i m) • (u - swap u) := by
  obtain ⟨ha, hb, he⟩ := h.reduce i
  filter_upwards [he, h.solution.2.2,
    h.local_germ i (h.site_good i), h.local_germ i (h.site_swap i)] with m he ht hd hs
  have eq : X.g * X.r m * X.fit i m =
      -(fderiv ℝ (X.fitted i m) (X.basePt i m) e₂ 0) :=
    mul_div_cancel₀ _ (mul_pos h.contact.g_pos (h.r_pos m)).ne'
  rw [eq]
  refine shape (x := X.basePt i m) (f := X.fitted i m) (h.pivot_swap ..) hd.self_of_nhds.diff hs ?_ ?_
  · rw [fitted, he.self_of_nhds, hb, ha]
    exact congrArg (fun z => z.2.1 (rep b i)) ht
  · rw [fitted, he.fderiv_eq, hb]
    exact congrArg (fun z => z.2.2 (rep b i)) ht

end Sound

/-! ## The coupling response -/

private def off (i m k) := fderiv ℝ (X.site i m k) (X.pivot i k) e₂ 0

private def dGap (i) (k : Controls n b N) :=
  fderiv ℝ (X.gap i k.1) (X.pivot i k)

private def offLim (i k) := X.dGap i k e₂ 0

private theorem slope {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : ℕ → E → ℝ} {g : E → ℝ} {x v : E} {y : ℕ → E}
    {r : ℕ → ℝ}
    (h : CConv ω atTop x f g)
    (hy : Tendsto y atTop (𝓝 x))
    (hr : Tendsto r atTop (𝓝 0))
    (hne : ∀ m, r m ≠ 0)
    (hz : ∀ᶠ m in atTop, f m (y m + r m • v) = 0) :
    Tendsto (fun m => -(f m (y m)) / r m) atTop (𝓝 (dv g x v)) := by
  have hs := h.slope (x := (0:ℝ)) (A := fun _ => x) (m := ω) le_top
    (cConv_const hy) (cConv_const (tendsto_const_nhds (x := v))) (cConv_const hr)
    (.of_forall fun _ => hne _)
  refine hs.tendsto_center.congr' (hz.mono fun m he => ?_)
  dsimp only
  rw [he, zero_sub, smul_eq_mul, div_eq_inv_mul]

namespace Sound
variable {X : Setup a n b N} (h : X.Sound)
include h

private theorem off_response (i) : dv (X.offLim i) X.center ((0, 1), 0) = X.h := by
  have hd : DifferentiableAt ℝ (X.dGap i) X.center :=
    (h.rapid_dsite_pivot i).diff.self_of_nhds
  have v := vmap (coord 0) (vmap (.apply ℝ Q e₂) (Vary.of_diff hd ((0, 1), 0)))
  have v' := ((Vary.id X.S.p0 (0, 1)).prod (.const _ _ 0)).post hd
  have eq : (fun p => X.dGap i (p, 0)) = (fun p => fderiv ℝ (X.gap i p) X.q) :=
    funext fun p => by rw [dGap, X.pivot_eq]
  rw [eq] at v'
  refine v.eq.trans ?_
  change dv (X.dGap i) X.center _ e₂ 0 = _
  rw [center, ← v'.eq]
  exact h.contact.coupling i

theorem fit (i) : Tendsto (X.fit i) atTop (𝓝 X.D.c) := by
  have hc : CConv ω atTop X.center (X.off i) (X.offLim i) :=
    (((h.rapid_dsite_pivot i).conv.clm (.apply ℝ Q e₂)).clm (coord 0) : _)
  let v : Controls n b N := (X.D.c / X.h) • ((0, 1), 0)
  have hv : dv (X.offLim i) X.center v = X.D.c := by
    unfold v dv
    rw [map_smul, smul_eq_mul]
    change X.D.c / X.h * dv _ _ _ = _
    rw [h.off_response, div_mul_cancel₀ _ h.contact.h_ne]
  have hr : Tendsto (fun m => X.g * X.r m) atTop (𝓝 0) := by
    simpa only [mul_zero] using h.r_tends.const_mul X.g
  let u m := X.setting m + (X.g * X.r m) • v
  have hu : Tendsto u atTop (𝓝 X.center) := by
    have hm := h.setting.add (hr.smul (tendsto_const_nhds (x := v)))
    rw [zero_smul, add_zero] at hm
    exact hm
  have hj : Tendsto (fun m => (m, u m, X.pivot i (u m))) atTop X.localFilter := by
    unfold localFilter
    rw [← X.pivot_center i]
    exact tendsto_id.prodMk (hu.prodMk_nhds ((X.pivot_cd i).continuousAt.tendsto.comp hu))
  rw [← hv]
  refine (slope (v := v) hc h.setting hr (fun m => (mul_pos h.contact.g_pos (h.r_pos m)).ne') ?_ : _)
  filter_upwards [hj.eventually (h.site_good i), h.bias_eq] with m hg he
  refine hg.off ?_
  change (X.params m).2 + X.g * X.r m * (X.D.c / X.h * 1) = 0
  rw [he, bias]
  est

theorem fitted (i) :
    CConv ω atTop X.q (X.fitted i) (X.gap i X.S.p0) :=
  ((cConv_const h.setting).prodMk cConv_id |>.post (h.rapid_site i).conv : _)

end Setup.Sound

end OAI.MathematicalPhysics.NewtonianGravity.Two.U.Stage
