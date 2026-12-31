module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Next.Deck.Cruise
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Next.CableAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.CircleOp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.PanelAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabRegCanonical

/-!
# Linear solvers for exterior continuation

We implement the linear solver step of the `Cruise` argument for Hn.
This file includes:

* Canonical extension from the chamber, via periodization and the
  ball stencil. Lets us work on *open* spacetime chambers throughout,
  with regularity and estimates in terms of ordinary jets on the
  chamber.
* The model system with wave, amplitude transport and phase transport
  parts. Its coefficients are still data (`Rig`). We construct the
  linear solution operator, in particular taking care of periodicity
  and beam support.
* The reduction for `Pilot` to identifying model coefficients
  (`Rigged`) and proving an improved estimate (`Improves`).

Amplitude transport is where we have to separate off the average in
the fast angle. In this channel, the model system makes a contribution
of the form (angle derivative of amplitude transport) to the deleted
wave error. Accordingly we feed a periodic primitive of the error to
the transport solver. Its missing mean term goes into the **slow**
wave equation.

In all three channels we have a matching problem: solve with a
prescribed field on the row (open layer of matching), and with the
right-hand side tapered appropriately. Our solvers are linear, even
totalized on nonsmooth fields, so this will work also for arbitrarily
tiny increments.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Next

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow

open Ha WJ EAlg Ground Ultra Set
open scoped Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open Micro

variable {d : Deck} {q b n : ℕ} {a : Hy ℝ}

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : Hy (Ground E)}

theorem JB.iso (h : JB univ n a u.uncurry) : u ≲g[Iso n univ] a :=
  GBound.iso_univ_of_jet fun x => h x (.of_forall (mem_univ _))

theorem JB.of_iso [CompleteSpace E] (h : u ≲g[Iso (n+1) univ] a) : JB univ n a u.uncurry :=
  fun x _ => h.iso_univ_jet x

theorem JB.of_iso_class (h : u ≲g[Iso n univ] a) (hc : Ev (u.Class n univ)) :
    JB univ n a u.uncurry :=
  fun _ _ => h.iso_jet_class (.of_forall Span.univ) hc (.of_forall (mem_univ _))

end

def Deck.fold (d : Deck) (x : V 3) : V 3 :=
  x + grid (Classical.epsilon fun k => x + grid k ∈ d.center)

/-- Extension from the open chamber, time slice by time slice. -/
def Deck.walk (d : Deck) : TenField →ₗ[ℝ] State where
  toFun f t := d.shop.cut (d.shop.out.indicator (fun x => f (tx t (d.fold x))))
  map_add' _ _ := funext fun _ => (congrArg _ (indicator_add _ _ _)).trans (map_add ..)
  map_smul' a _ := funext fun _ => (congrArg _ (indicator_smul _ (fun _ => a) _)).trans
    (map_smul d.shop.cut a _)

namespace Deck

namespace Walk

variable (hr : d.R ∈ Icc 0.05 0.25)
include hr

theorem narrow {x} (hx : x ∈ d.center) : ‖x‖ < 1/2 :=
  lt_of_le_of_lt (norm_le_rad _) (lt_of_lt_of_le hx (hr.2.trans (by norm_num)))

omit hr in
theorem fold_mem {x} (hx : x ∈ d.shop.out) : d.fold x ∈ d.center :=
  Classical.epsilon_spec (p := fun k => x + grid k ∈ d.center) hx

theorem fold_eq {x k} (hx : x + grid k ∈ d.center) : d.fold x = x + grid k := by
  have hx' : d.fold x ∈ d.center := fold_mem ⟨k, hx⟩
  unfold fold at *
  generalize Classical.epsilon (fun k => x + grid k ∈ d.center) = l at hx' ⊢
  have h := norm_sub_le (x + grid l) (x + grid k)
  rw [add_sub_add_left_eq_sub, ← grid_sub] at h
  have e : l = k := by
    by_contra ne
    linarith only [h, one_le_norm_grid (sub_ne_zero.mpr ne), narrow hr hx, narrow hr hx']
  rw [e]

theorem fold_center {x} (hx : x ∈ d.center) : d.fold x = x := by
  simpa using fold_eq hr (x := x) (k := 0) (by simpa)

def folded (d : Deck) (f : TenField) : State := fun t x => f (tx t (d.fold x))

theorem folded_per (f) : (Per (fun t => d.shop.out.indicator (folded d f t)) univ) := by
  intro t _ x k
  dsimp only
  have e : x + grid k ∈ d.shop.out ↔ x ∈ d.shop.out := add_grid_mem_copies ..
  by_cases hx : x ∈ d.shop.out
  · rw [indicator_of_mem (e.mpr hx), indicator_of_mem hx]
    obtain ⟨l, hl⟩ := hx
    have h : x + grid k + grid (-k+l) = x + grid l := by
      rw [grid_add, grid_neg, add_assoc, add_neg_cancel_left]
    have hs : x + grid k + grid (-k+l) ∈ d.center := by rwa [h]
    unfold folded
    rw [fold_eq hr hs, h, fold_eq hr hl]
  · rw [indicator_of_notMem (e.not.mpr hx), indicator_of_notMem hx]

end Walk

open Walk

theorem walk_congr {f g} (h : EqOn f g d.field) : d.walk f = d.walk g :=
  funext fun _ => congrArg _ (indicator_congr fun _ hx => h (by simpa [field] using fold_mem hx))

theorem tx_sum (t s : ℝ) (x y : V 3) :
    tx (t+s) (x+y) = tx t x + tx s y :=
  map_add (txCLE 3) (t, x) (s, y)

theorem tx_jump (d : Deck) (t x) : tx (t + d.P) x = tx t x + d.jump := by
  simpa using tx_sum t d.P x 0

theorem walk_periodic {f} (h : Shifts d.field d.jump f) :
    Function.Periodic (d.walk f) d.P :=
  fun _ => congrArg d.shop.cut (indicator_congr fun _ hx => by
    rw [tx_jump, h _ (by simpa [field] using fold_mem hx)])

theorem Walk.isoOn (hr : d.R ∈ Icc 0.05 0.25) {f B} (hB : 0 ≤ B)
    (h : ∀ x ∈ d.field, ContDiffAt ℝ n f x ∧ jnorm n f x ≤ B)
    (X) (ho : IsOpen X) (hc : Convex ℝ X) (hX : X ⊆ d.shop.out) :
    IsoOn n univ X (folded d f) B := by
  have hh (x) (hx : x ∈ slabOn univ X) :
      ContDiffAt ℝ n (folded d f).uncurry x ∧ jnorm n (folded d f).uncurry x ≤ B := by
    obtain ⟨k, hk⟩ := hX hx.2
    let v := tx 0 (grid k)
    have spv y : sp (y + v) = sp y + grid k := rfl
    have hf : x + v ∈ d.field := hk
    have he : (folded d f).uncurry =ᶠ[𝓝 x] fun y => f (y+v) := by
      filter_upwards [(d.open_field.preimage (continuous_add_const v)).eventually_mem hf] with y hy
      rw [uncurry_apply, folded, fold_eq hr (show sp y + grid k ∈ d.center from hy),
        ← spv y, show y 0 = (y+v) 0 from (add_zero _).symm, tx_sp]
    exact ⟨((h _ hf).1.comp x (contDiffAt_id.add contDiffAt_const)).congr_of_eventuallyEq he, by
      rw [jnorm_congr he, jnorm_comp_add_right]; exact (h _ hf).2⟩
  exact (IsoOn_jnorm_iff Span.univ ho hc (fun _ ht _ hx =>
    (hh _ (tx_mem_slabOn.mpr ⟨ht, hx⟩)).1)).mpr ⟨hB, fun x hx => (hh x hx).2⟩

theorem walk_bound [PanelAPI] [RegAPI] [ParaPhysAPI]
    (hr : d.R ∈ Icc 0.05 0.25) (n : ℕ) :
    ∃ C > 0, ∀ {f B}, 0 ≤ B →
      (∀ x ∈ d.field, ContDiffAt ℝ (n+10 : ℕ) f x ∧ jnorm (n+10) f x ≤ B) →
      Iso n univ (d.walk f) (C * B) ∧ d.Ext n (d.walk f) ∧
      EqOn (d.walk f).uncurry f d.field := by
  have hi : d.shop.st.Inward d.shop.out := PanelAPI.forBall.2 _ hr
  obtain ⟨C, hC, h⟩ := Tri_extendPhys_intrinsic (E := Ten ℝ) d.shop.st n
  obtain ⟨D, hD, H⟩ := Tri_iso (E := Ten ℝ) n
  refine ⟨_, mul_pos hD hC, fun {f B} hB hf => ?_⟩
  obtain ⟨hv, he⟩ := h hi (folded_per hr f) (isoOn hr hB hf)
  change Tri _ _ _ (d.walk f) _ at hv
  have hb := H (Tri_of_le hv (by linarith) le_rfl)
  rw [mul_assoc]
  refine ⟨hb, ⟨⟨_, hb⟩, Tri_per hv, fun t => ?_⟩, fun x hx => ?_⟩
  · have ht := (WS_zero_iff.mp (Tri_ws_zero hv)).2 t (mem_univ _)
    exact (hi.extendPhys_indicator ht.per ht.continuous).symm.trans
      (congrArg _ (indicator_congr (he _ (mem_univ _))))
  · refine (he (x 0) (mem_univ _) (subset_copies d.center hx)).trans ?_
    rw [folded, fold_center hr hx, tx_sp]

theorem walk_ext [PanelAPI] [ParaPhysAPI] {u} (hr : d.R ∈ Icc 0.05 0.25)
    (hu : d.Ext n u) (hn : 1 ≤ n) : d.walk u.uncurry = u := by
  have hi : d.shop.st.Inward d.shop.out := PanelAPI.forBall.2 _ hr
  obtain ⟨_, hnorm⟩ := hu.iso
  have hc : Continuous u.uncurry := continuous_iff_continuousAt.mpr fun _ =>
    ((Iso_class (k := 0) (Iso_of_le hnorm hn) isOpen_univ).at (mem_univ _)).continuousAt
  funext t
  have ht : Continuous (u t) := by
    simpa only [Function.comp_def, txCLE_apply, uncurry_tx] using hc.comp
      ((txCLE 3).continuous.comp (continuous_const (y := t) |>.prodMk continuous_id'))
  refine Eq.trans (congrArg d.shop.cut (indicator_congr ?_))
    ((hi.extendPhys_indicator (hu.per _ (mem_univ t)) ht).trans (hu.canon t))
  intro x hx
  dsimp only
  rw [uncurry_tx]
  exact hu.per _ (mem_univ _) x _

end Deck

section

variable [PanelAPI] [RegAPI] [ParaPhysAPI]

theorem JB.walk {f : Hy TenField} (h : JB d.field (n+10) a f)
    (hr : d.R ∈ Icc 0.05 0.25) :
    d.walk f ≲g[Iso n univ] a ∧ Ev (d.Ext n (d.walk f)) ∧
    Ev (EqOn (d.walk f).uncurry f d.field) := by
  obtain ⟨C, hC, H⟩ := Deck.walk_bound hr n
  obtain ⟨D, hD, hd⟩ := h.uniform
  have hv := hd.mono fun h => H (mul_nonneg hD.le (abs_nonneg _)) h
  exact ⟨⟨_, hv.mono (·.1), by ugrow []⟩, hv.mono (·.2.1), hv.mono (·.2.2)⟩

theorem JB.iso_canon {u : Hy State} {m} (h : JB d.field (n+10) a u.uncurry)
    (hr : d.R ∈ Icc 0.05 0.25) (hu : Ev (d.Ext m u)) (hm : 1 ≤ m) :
    u ≲g[Iso n univ] a :=
  (h.walk hr).1.congr (hu.mono fun h => Deck.walk_ext hr h hm)

end

/-! ## A low-cost first-jet bound for a canonical field

Using logarithmic tameness, it is possible to retain a power gain on a
first-jet bound with only a qualitative poly bound at higher levels.
-/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem j1_le (u : Ground E) (t x) : ‖u.j1 t x‖ ≤ jnorm 1 u.uncurry (tx t x) := by
  rw [jnorm_succ', jnorm_zero, uncurry_tx]
  refine max_le_max le_rfl ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_)
  simpa only [Ground.j1, grad, pd, Pi.norm_single, norm_one, mul_one] using
    (fderiv ℝ u.uncurry (tx t x)).le_opNorm (Pi.single i 1)

theorem le_j1 (u : Ground E) (t x) : jnorm 1 u.uncurry (tx t x) ≤ 4 * ‖u.j1 t x‖ := by
  rw [jnorm_succ', jnorm_zero, uncurry_tx]
  refine max_le ((norm_fst_le (u.j1 t x)).trans (le_mul_of_one_le_left (norm_nonneg _) (by norm_num)))
    (ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v => ?_))
  rw [fderiv_apply_eq_sum_pd]
  refine (norm_sum_le_of_le (n := fun _ => ‖v‖ * ‖u.j1 t x‖) _ fun i _ =>
    (norm_smul_le ..).trans (mul_le_mul (norm_le_pi_norm _ _)
      ((norm_le_pi_norm _ _).trans (norm_snd_le (u.j1 t x))) (norm_nonneg _) (norm_nonneg _))).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_comm ‖v‖, ← mul_assoc]
  norm_num

end

theorem Deck.low_canon [CanonLogAPI] [RegAPI] [PanelAPI] {ω : Scale} {u : Hy State}
    (hr : d.R ∈ Icc 0.05 0.25) (hu : Ev (d.Ext n u))
    (h : u ≲g[ω.poly, Iso 7 univ] 1)
    (low : ∀ x : Hy Sp, Ev (x ∈ d.field) → jnorm 1 u.uncurry x ≺[ω.sub] 1) :
    u ≺₀g[ω.sub, Iso 1 univ] 1 := by
  have hi : d.shop.st.Inward d.shop.out := PanelAPI.forBall.2 _ hr
  have hc := CanonData.of_iso_univ h (hu.mono (·.per)) (.of_forall hi) (hu.mono (·.canon))
  refine GBound.iso_of_jet_rel (.of_forall Span.univ) (fun x hx =>
    ⟨hc.cd.mono fun h => h.at (mem_univ _), ?_⟩)
  have hj : ‖u.j1 (x 0) (sp x)‖ ≺[ω.sub] 1 := by
    refine hc.jet_small ω.huge.logPair hx (fun z hz => ?_)
    obtain ⟨k, hk⟩ := ev_exists.mp
      (show Ev (z ∈ copies d.center) from hz.mono (·.1))
    have h := low (tx (x 0) (z + grid k)) (by simpa [field] using hk)
    refine fun he => h (he.trans (Budget.Bound.of_le (.of_forall (norm_nonneg _)) ?_))
    exact filter_all _i => by
      rw [← (¡hu).per.j1 ¡hc.cd Span.univ _ (mem_univ _) z k]
      exact j1_le ..
  refine GRel.pre (y := 4 * ‖u.j1 (x 0) (sp x)‖)
    (.of_le (.of_forall (jnorm_nonneg ..)) (.of_forall (?_))) ?_
  · intro _
    simpa only [tx_sp] using le_j1 u (x 0) (sp x)
  · ugrow [hj]

/-! ## Continuing fields and echoes

Here and below we construct the linear solver of the cruise. A voice is
a jet bound, accompanied (optionally) by shift-invariance. In the
transport part we distinguish two channels: in angle (amplitude
transport), and without angle (phase transport).
-/

namespace Deck

variable {k j : ℕ} {flag : Prop} {a' : Hy ℝ}

open Filter

section

variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Voice (flag : Prop) (A : Set X) (w : X) (j : ℕ) (a : Hy ℝ)
    (f : Hy (X → E)) : Prop where
  jb : JB A j a f
  echo : flag → Ev (Shifts A w f)

namespace Voice

variable {A : Set X} {w : X} {f g : Hy (X → E)}

theorem lower (h : Voice flag A w n a f) (le : j ≤ n) :
    Voice flag A w j a f := ⟨h.jb.lower le, h.echo⟩

theorem mono (h : Voice flag A w n a f) (ha : a ≲ a') :
    Voice flag A w n a' f := ⟨h.jb.mono ha, h.echo⟩

theorem restrict (h : Voice flag A w n a f) {B} (hb : B ⊆ A) :
    Voice flag B w n a f :=
  ⟨h.jb.restrict hb, fun p => (h.echo p).mono fun h x hx => h x (hb hx)⟩

theorem add (h : Voice flag A w n a f) (hg : Voice flag A w n a g) :
    Voice flag A w n a (f + g) :=
  ⟨h.jb.add hg.jb, fun p => filter_all _i => (¡(h.echo p)).add ¡(hg.echo p)⟩

theorem sub (h : Voice flag A w n a f) (hg : Voice flag A w n a g) :
    Voice flag A w n a (f - g) :=
  ⟨h.jb.sub hg.jb, fun p => filter_all _i => (¡(h.echo p)).sub ¡(hg.echo p)⟩

theorem smul (h : Voice flag A w n a f) (r : ℝ) :
    Voice flag A w n a (r • f) :=
  ⟨(h.jb.const_smul (.const r)).mono (by ugrow []),
    fun p => (h.echo p).mono fun h => h.comp (r • ·)⟩

theorem clm {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : Hy (X → E →L[ℝ] F)}
    (hg : Voice flag A w n a g) (h : Voice flag A w n a' f) :
    Voice flag A w n (a*a') (fun x => g x (f x)) :=
  ⟨hg.jb.clm_apply h.jb, fun p => filter_all _i => fun x hx =>
    congrArg₂ (fun (l : E →L[ℝ] F) v => l v) ((¡(hg.echo p)) x hx) ((¡(h.echo p)) x hx)⟩

theorem cut {ψ : X → ℝ} {B} (hc : Cut A B ψ) (hp : Function.Periodic ψ w)
    (h : Voice flag A w n a f) :
    Voice flag B w n a (ψ • f) :=
  ⟨hc.bound h.jb, fun p => (h.echo p).mono fun h => hc.shifts hp h⟩

end Voice

/-- Linearized differentiation (totalized on all functions). -/
def Dlin : (X → E) →ₗ[ℝ] (X → X →L[ℝ] E) :=
  .pi fun x => total (DifferentiableAt ℝ · x) (fun f => fderiv ℝ f x)

theorem Dlin_eq {f : X → E} {x} (h : DifferentiableAt ℝ f x) :
    Dlin f x = fderiv ℝ f x := by
  change total (DifferentiableAt ℝ · x) (fun f => fderiv ℝ f x) f = _
  refine total_eq ?_ ?_ h
  · intro _ _ hf hg
    exact ⟨hf.add hg, fderiv_add hf hg⟩
  · intro r _ hf
    exact ⟨hf.const_smul r, fderiv_const_smul hf r⟩

theorem Dlin_congr {f g : X → E} {x} (h : f =ᶠ[𝓝 x] g) : Dlin f x = Dlin g x := by
  have h0 : f - g =ᶠ[𝓝 x] 0 := h.mono fun _ he => sub_eq_zero.mpr he
  have e : Dlin (f-g) x = 0 := by
    rw [Dlin_eq (differentiableAt_const _ |>.congr_of_eventuallyEq h0), h0.fderiv_eq]
    simp
  rw [map_sub, Pi.sub_apply, sub_eq_zero] at e
  exact e

theorem Voice.dlin {A : Set X} {w} {f : Hy (X → E)} (h : Voice flag A w (n+1) a f)
    (ho : IsOpen A) :
    Voice flag A w n a (Dlin f) := by
  have cd : Ev (∀ x ∈ A, DifferentiableAt ℝ f x) :=
    h.jb.cd.mono fun h _ hx => (h _ hx).differentiableAt (by exact_mod_cast Nat.succ_ne_zero n)
  refine ⟨h.jb.fderiv.eqOn ho (cd.mono fun h _ hx => (Dlin_eq (h _ hx)).symm), fun p => ?_⟩
  filter_upwards [cd, h.echo p] with _ hc he x hx
  have hx' := hc x hx
  have eq : (fun y => f (y+w)) =ᶠ[𝓝 x] f := (ho.eventually_mem hx).mono he
  rw [Dlin_eq ((differentiableAt_comp_add_right w).mp (hx'.congr_of_eventuallyEq eq)),
    Dlin_eq hx', ← fderiv_comp_add_right, eq.fderiv_eq]

end

def Boxed (d : Deck) (A : Set Sp) := A = d.active ∨ A = d.collar

variable {A : Set Sp}

theorem Boxed.subset (h : d.Boxed A) : A ⊆ d.active := by
  rcases h with rfl|rfl
  exact subset_rfl
  exact d.collar_active

theorem Firm.open_box (hd : d.Firm q b) (h : d.Boxed A) : IsOpen A := by
  rcases h with rfl|rfl
  exact hd.open_active
  exact hd.open_collar

theorem Firm.ray_voice (hd : d.Firm q b) (h : d.Boxed A) (low : n < q) :
    Voice flag A d.jump n 1 d.ray :=
  ⟨(hd.folds_active.bound hd.ray_periodic (fun _ => hd.ray_cd low)).restrict
      (h.subset.trans subset_closure), fun _ => .of_forall (fun x _ => hd.ray_periodic x)⟩

/-! ### Three-channel linear system

* Slow equation `wave`, also taking dial variations.
* Amplitude transport, with coefficient `B`.
* Phase transport, with coupling through `tilt`.

Normalization of transport here is with vector coefficient one ray.
The model will use corresponding factors ±2.
-/

structure Rig where
  wave : Dial × TenField →ₗ[ℝ] TenField
  B : Sp → Ten ℝ →L[ℝ] Ten ℝ
  tilt : Sp → Ten ℝ →L[ℝ] ℝ

/-- Phase transport term for the model eikonal. -/
def drift (d : Deck) : Scalar →ₗ[ℝ] Scalar where
  toFun f x := (2 : ℝ) • Dlin f x (d.ray x)
  map_add' _ _ := by funext; simp only [map_add, Pi.add_apply,
    add_apply, smul_add]
  map_smul' r _ := by funext; simp only [map_smul, Pi.smul_apply, RingHom.id_apply,
    smul_apply, smul_comm _ r]

/-- Amplitude transport. -/
def breeze (d : Deck) (r : Rig) : Carrier →ₗ[ℝ] Carrier where
  toFun f z := (-2 : ℝ) • (Dlin f z (d.ray z.1, 0) + r.B z.1 (f z))
  map_add' _ _ := by
    funext z
    simp only [map_add, Pi.add_apply, add_apply]
    rw [add_add_add_comm, smul_add]
  map_smul' _ _ := by
    funext z
    simp only [map_smul, Pi.smul_apply, RingHom.id_apply, smul_apply]
    rw [← smul_add, smul_comm]

namespace Rig
def rise (r : Rig) : TenField →ₗ[ℝ] Scalar where
  toFun f z := r.tilt z (f z)
  map_add' _ _ := funext fun _ => map_add ..
  map_smul' a f := funext fun z => map_smul (r.tilt z) a (f z)

def hit (r : Rig) : TenField →ₗ[ℝ] TenField := r.wave.comp (.inr ..)
end Rig

/-- Angle derivative. -/
def twirl : Carrier →ₗ[ℝ] Carrier where
  toFun f z := Dlin f z (0, 1)
  map_add' _ _ := by rw [map_add]; rfl
  map_smul' _ _ := by rw [map_smul]; rfl

/-- Inputs for the model solver. -/
structure Rigged (d : Deck) (r : Rig) (q b : ℕ) : Prop where
  firm : d.Firm q b
  B_periodic : Function.Periodic r.B d.jump
  B_cd {k : ℕ} (room : k + 30 ≤ q) :
    ∀ x ∈ closure d.active, ContDiffAt ℝ k r.B x
  tilt {k : ℕ} {flag : Prop} (room : k + 30 ≤ q) : Voice flag d.active d.jump k 1 r.tilt
  wave {f η} (h : ∀ x ∈ d.active, ContDiffAt ℝ 2 f x) :
    EqOn (r.wave (η, f)) (d.dF d.ξ d.u (curry f) η).uncurry d.active
  wave_voice {flag : Prop} {A : Set Sp} {k : ℕ} {a : Hy ℝ} {f : Hy TenField}
    (ha : d.Boxed A) (room : k + 30 ≤ q) (hf : Voice flag A d.jump (k+2) a f)
    {η : Hy Dial} (cost : η ≲g[slotsGauge] a) (valid : flag → Ev (d.setup.Valid d.P η)) :
    Voice flag A d.jump k a (r.wave (η, f))
  hit_row {f g} (h : EqOn f g d.row) : EqOn (r.hit f) (r.hit g) d.row

variable {r : Rig}

theorem Rigged.hit_voice (h : d.Rigged r q b) {f : Hy TenField}
    (ha : d.Boxed A) (room : n + 30 ≤ q) (hf : Voice flag A d.jump (n+2) a f) :
    Voice flag A d.jump n a (r.hit f) :=
  h.wave_voice ha room hf dial_valid.zero
    (fun _ => .of_forall ⟨fun _ => rfl, fun _ _ _ => rfl⟩)

theorem Rigged.fair (h : d.Rigged r q b) (pos : 1 ≤ n) (room : n + 30 ≤ q) :
    d.Fair r.B n :=
  ⟨⟨_, _, h.firm, by omega⟩, pos, h.B_periodic, fun _ hx => h.B_cd room _ hx.1⟩

theorem Rigged.rise_voice (h : d.Rigged r q b) (ha : d.Boxed A) (room : n+30 ≤ q)
    {f : Hy TenField} (hf : Voice flag A d.jump n a f) :
    Voice flag A d.jump n a (r.rise f) :=
  (((h.tilt room).restrict ha.subset).clm hf).mono (by ugrow [])

/-! ### Linear patching with two inputs

Extend data `f` with operator `L`, tapered across a collar, to solve up
to source `s`. The inverse `R` is used on the residual (which should
vanish on the row); thus it only has to solve with support.
-/

namespace Ramp

variable {X E : Type} [AddCommGroup E] [Module ℝ E]

def mul (m : X → ℝ) : (X → E) →ₗ[ℝ] (X → E) where
  toFun f := m • f
  map_add' f g := funext fun x => smul_add (m x) (f x) (g x)
  map_smul' r f := funext fun x => smul_comm (m x) r (f x)

variable (m : X → ℝ) (L R : (X → E) →ₗ[ℝ] (X → E))

def debt : (X → E) × (X → E) →ₗ[ℝ] (X → E) :=
  LinearMap.snd .. + (((mul m).comp L - L.comp (mul m)).comp (.fst ..))

def patch : (X → E) × (X → E) →ₗ[ℝ] (X → E) :=
  (mul m).comp (.fst ..) + R.comp (debt m L)

/-- Regularity/cost, row agreement and equation in target area. -/
structure Ticket (row target : Set X) (p : Hy (X → E) → Prop)
    (f s u : Hy (X → E)) : Prop where
  cost : p u
  same : Ev (EqOn u f row)
  solve : Ev (EqOn (L u) (m • L f + s) target)

theorem run {row target : Set X} {p : Hy (X → E) → Prop}
    (charge : Hy (X → E) → Prop) {f s : Hy (X → E)}
    (hm : EqOn m 1 row)
    (hL : ∀ {g h}, EqOn g h row → EqOn (L g) (L h) row)
    (h0 : Ev (EqOn s 0 row))
    (pay : charge (s + (m • L f - L (m • f))))
    (add : ∀ g : Hy (X → E), p g → p (m • f + g))
    (fix : ∀ g : Hy (X → E), charge g → Ev (EqOn g 0 row) →
      p (R g) ∧ Ev (EqOn (R g) 0 row) ∧ Ev (EqOn (L (R g)) g target)) :
    Ticket m L row target p f s (patch m L R (f, s)) := by
  have em (g : X → E) : EqOn (m • g) g row := fun _ hx =>
    (congrArg (· • _) (hm hx)).trans (one_smul _ _)
  obtain ⟨h, hz, he⟩ := fix (debt m L (f, s)) pay (h0.mono fun h x hx => by
    change s x + ((m • L f) x - L (m • f) x) = 0
    rw [h hx, em _ hx, hL (em _) hx, sub_self, add_zero]; rfl)
  exact ⟨add _ h, hz.mono (fun h x hx => (congrArg₂ (· + ·) (em _ hx) (h hx)).trans (add_zero _)),
    he.mono fun he x hx => by
      change L (m • f + R _) x = _
      rw [map_add, Pi.add_apply, he hx]
      change _ + (s x + ((m • L f) x - L (m • f) x)) = (m • L f) x + s x
      abel⟩

end Ramp

theorem veil_row (d : Deck) : EqOn d.veil 1 d.row :=
  fun _ hx => veil_shadow hx.2.le

theorem Voice.veil {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (Sp → E)} (hf : Voice flag d.collar d.jump n a f) (hd : d.Firm q b) :
    Voice flag d.active d.jump n a (d.veil • f) :=
  hf.cut hd.cut hd.veil_periodic

/-! ### Phase channel -/

theorem Voice.drift {f : Hy Scalar} (hf : Voice flag A d.jump (n+1) a f)
    (hd : d.Firm q b) (ha : d.Boxed A) (hn : n < q) :
    Voice flag A d.jump n a (d.drift f) :=
  (((hf.dlin (hd.open_box ha)).clm (hd.ray_voice ha hn)).mono (by ugrow [])).smul 2

def phaseInverse (d : Deck) : Scalar →ₗ[ℝ] Scalar :=
  d.slidePhase.comp ((2:ℝ)⁻¹ • LinearMap.id)

def fly (d : Deck) := Ramp.patch d.veil d.drift d.phaseInverse

theorem Firm.drift_row (hd : d.Firm q b) {f g} (he : EqOn f g d.row) :
    EqOn (d.drift f) (d.drift g) d.row :=
  fun _ hx => congrArg (fun (l : Sp →L[ℝ] ℝ) => (2:ℝ) • l _)
    (Dlin_congr (he.eventuallyEq_of_mem (hd.open_row.mem_nhds hx)))

theorem Firm.fly_ok (hd : d.Firm q b) {f s : Hy Scalar} (pos : 0 < n) (hn : n < q)
    (hf : Voice flag d.collar d.jump (n+1) a f) (hs : Voice flag d.active d.jump n a s)
    (h0 : Ev (EqOn s 0 d.row)) :
    Ramp.Ticket d.veil d.drift d.row (d.beam.core d.active)
      (Voice flag d.active d.jump n a) f s (d.fly (f, s)) := by
  have y := hf.veil hd
  refine Ramp.run _ _ _ (Voice flag d.active d.jump n a) d.veil_row hd.drift_row h0
    (hs.add (((hf.drift hd (.inr rfl) hn).veil hd).sub (y.drift hd (.inl rfl) hn)))
    (fun _ => (y.lower (Nat.le_succ _)).add) (fun g hg hz => ?_)
  have cost := hg.smul 2⁻¹
  obtain ⟨jb, e⟩ := hd.phase pos hn cost.jb (hz.mono fun h _ hx =>
    (congrArg ((2:ℝ)⁻¹ • ·) (h hx)).trans (smul_zero _))
  refine ⟨⟨jb, fun p => filter_all _i => (¡e).2.1 ¡(cost.echo p)⟩, e.mono (·.1), ?_⟩
  filter_upwards [e, jb.cd] with _ e cd x hx
  change (2 : ℝ) • Dlin (d.slidePhase ((2:ℝ)⁻¹ • g)) x (d.ray x) = g x
  rw [Dlin_eq ((cd x hx.1).differentiableAt (by exact_mod_cast pos.ne')), e.2.2 x hx,
    Pi.smul_apply, smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

/-! ### Joining to inner fields -/

open Classical in
def stack (d : Deck) : TenField × TenField →ₗ[ℝ] TenField where
  toFun p x := if x ∈ d.active then p.1 x else p.2 x
  map_add' _ _ := funext fun _ => by rw [Pi.add_apply]; split <;> rfl
  map_smul' _ _ := funext fun _ => by rw [Pi.smul_apply]; split <;> rfl

theorem stack_active {f g} : EqOn (d.stack (f, g)) f d.active :=
  fun _ hx => ite_eq_left hx

theorem stack_shadow {f g} (h : EqOn f g d.row) :
    EqOn (d.stack (f, g)) g d.shadow := by
  intro x hx
  by_cases hw : x ∈ d.active
  · exact (stack_active hw).trans (h ⟨hw, hx.2⟩)
  · exact ite_eq_right hw

theorem Vanishes.shadow {u} (hv : d.Vanishes u) : EqOn u.uncurry 0 d.shadow :=
  fun x hx => hv (x 0) (sp x) (show d.h (tx _ _) < 0 by rw [tx_sp]; exact hx.2)

namespace Firm

variable (hd : d.Firm q b)
include hd

theorem of_shadow {u : State} (hp : u.Per univ) (h : EqOn u.uncurry 0 d.shadow) :
    d.Vanishes u := by
  intro t x hx
  change d.h (tx t x) < 0 at hx
  have hsp := hd.inside _ (hx.le.trans (by norm_num))
  rw [sp_tx] at hsp
  obtain ⟨k, hk⟩ := hsp
  rw [← hp _ (mem_univ _) x k, ← uncurry_tx u]
  exact h ⟨by simpa [field, center] using hk, (hd.height.per t x k).trans_lt hx⟩

theorem cover {x} (hx : x ∈ d.field) : x ∈ d.active ∨ x ∈ d.shadow :=
  (lt_or_ge (-d.depth) (d.h x)).imp (fun h => ⟨hx, h⟩) (fun h => ⟨hx, by linarith [hd.deep]⟩)

theorem stack_jb {f g : Hy TenField} (hf : JB d.active n a f) (hg : JB d.shadow n a g)
    (h : Ev (EqOn f g d.row)) :
    JB d.field n a (d.stack (f, g)) := by
  intro x hx
  rcases ev_or.mp (hx.mono (fun h => hd.cover h)) with ha|hs
  · exact hf.eqOn (g := d.stack (f, g)) hd.open_active
      (.of_forall (fun [_] _ hx => (stack_active (g := g) hx).symm)) _ ha
  · exact hg.eqOn hd.open_shadow (h.mono fun h => (stack_shadow h).symm) _ hs

theorem stack_shifts {f g : TenField} (hf : Shifts d.active d.jump f)
    (hg : Shifts d.shadow d.jump g) :
    Shifts d.field d.jump (d.stack (f, g)) := by
  intro x hx
  by_cases ha : x ∈ d.active
  · rw [stack_active ((hd.jump_active x).mpr ha), stack_active ha, hf x ha]
  exact (ite_eq_right ((hd.jump_active x).not.mpr ha)).trans
    ((hg x ((hd.cover hx).resolve_left ha)).trans (ite_eq_right ha).symm)

end Firm

/-! ### Slow channel -/

def supply (d : Deck) : TenField →ₗ[ℝ] State :=
  d.walk.comp (d.stack.comp (.inl ..))

def fixWave (d : Deck) : TenField →ₗ[ℝ] TenField where
  toFun f := (d.rescue (d.supply f)).uncurry
  map_add' _ _ := by rw [map_add, map_add]; rfl
  map_smul' _ _ := by rw [map_smul, map_smul]; rfl

def motor (d : Deck) (r : Rig) := Ramp.patch d.veil r.hit d.fixWave

namespace Rigged

variable [PanelAPI] [RegAPI] [ParaPhysAPI] [BulwarkAPI]

theorem fixWave_ok (h : d.Rigged r q b) (lower : 2 * W ≤ k) (upper : k + W ≤ q)
    (take : n < k - W)
    {g : Hy TenField} (hg : Voice flag d.active d.jump (k+10) a g)
    (hz : Ev (EqOn g 0 d.row)) :
    Voice flag d.active d.jump n a (d.fixWave g) ∧
    Ev (EqOn (d.fixWave g) 0 d.row) ∧ Ev (EqOn (r.hit (d.fixWave g)) g d.active) := by
  obtain ⟨bound, ext, e⟩ := (h.firm.stack_jb hg.jb JB.zero hz).walk h.firm.radius
  change d.supply g ≲g[Iso k univ] a at bound
  have high : Ev (Global k (d.supply g)) := ext.mono fun h => ⟨h.per, h.iso⟩
  have vanish : Ev (d.Vanishes (d.supply g)) :=
    filter_all _i => h.firm.of_shadow (¡high).1
      (fun _ hx => ((¡e) hx.1).trans (stack_shadow ¡hz hx))
  have reserve := BulwarkAPI.rescue h.firm lower upper
  obtain ⟨C, _, hC⟩ := reserve.bound
  have hb : d.rescue (d.supply g) ≲g[Iso (k-W) univ] a :=
    bound.map_constant C (filter_all _i => fun _ => hC _ (¡high).1 ¡vanish _)
  have h2 : JB univ 2 a (d.fixWave g) :=
    JB.of_iso (hb.iso_of_le (by unfold W at *; omega))
  have he : Ev (d.Rescues (k-W) (d.supply g) (d.rescue (d.supply g))) :=
    filter_all _i => reserve.solves _ ¡high ¡vanish
  refine ⟨⟨(JB.of_iso (hb.iso_of_le take)).restrict (subset_univ _),
    fun p => ?_⟩, he.mono (fun h _ hx => h.2.1.shadow ⟨hx.1.1, hx.2⟩), ?_⟩
  · exact filter_all _i => fun x _ => jump_periodic
      (reserve.periodic _ ¡high ¡vanish
        (walk_periodic (h.firm.stack_shifts ¡(hg.echo p) .zero))) x
  filter_upwards [he, h2.cd, e] with _ he cd e x hx
  have eq := h.wave (η := 0) (fun y _ => by simpa using cd y (mem_univ _)) hx
  rw [show curry (d.fixWave g) = _ from curry_uncurry (d.rescue _)] at eq
  exact ((eq.trans (he.2.2 hx.1)).trans (e hx.1)).trans (stack_active hx)

theorem motor_ok (h : d.Rigged r q b) {f s : Hy TenField}
    (room : n + 4 * W ≤ q)
    (hf : Voice flag d.collar d.jump (n + 3 * W) a f)
    (hs : Voice flag d.active d.jump (n + 3 * W) a s)
    (h0 : Ev (EqOn s 0 d.row)) :
    Ramp.Ticket d.veil r.hit d.row d.active
      (Voice flag d.active d.jump n a) f s (d.motor r (f, s)) := by
  let k := n + 2 * W
  have lower : 2 * W ≤ k := Nat.le_add_left ..
  have upper : k + W ≤ q := by omega
  have room' : k + 10 + 30 ≤ q := by unfold W at *; omega
  have le : k + 10 + 2 ≤ n + 3 * W := by unfold k W; omega
  have x := hf.lower le
  have y := x.veil h.firm
  exact Ramp.run _ _ _ (Voice flag d.active d.jump (k+10) a) d.veil_row h.hit_row h0
    ((hs.lower (by omega)).add
      (((h.hit_voice (.inr rfl) room' x).veil h.firm).sub (h.hit_voice (.inl rfl) room' y)))
    (fun _ => (y.lower (by omega)).add)
    (fun _ => h.fixWave_ok lower upper (by unfold k W; omega))

end Rigged

/-! ### Amplitude channel -/

structure Song (d : Deck) (flag : Prop) (A : Set Sp) (n : ℕ) (a : Hy ℝ) (f : Hy Carrier) :
    Prop where
  voice : Voice flag (padded A) (d.jump, 0) n a f
  shape : Ev (Shape d.beam A f)

variable {f g : Hy Carrier}

open scoped Real

theorem Shape.flat_near {u} (hd : d.Firm q b) (ha : d.Boxed A)
    (h : Shape d.beam A u) {x} (hx : x ∈ A) (hi : 1 < d.beam.ρ x) (t) :
    u =ᶠ[𝓝 (x, t)] 0 := by
  have hc := hd.rays.cd_ρ _ (subset_closure (ha.subset hx))
  filter_upwards [continuousAt_fst ((hd.open_box ha).mem_nhds hx),
    continuousAt_fst (hc.continuousAt (lt_mem_nhds hi))] with z hz hρ
  exact h.support _ hz hρ z.2

namespace Song

theorem lower (h : d.Song flag A n a f) (le : k ≤ n) : d.Song flag A k a f :=
  ⟨h.voice.lower le, h.shape⟩

theorem mono (h : d.Song flag A n a f) (ha : a ≲ a') : d.Song flag A n a' f :=
  ⟨h.voice.mono ha, h.shape⟩

theorem add (h : d.Song flag A n a f) (hg : d.Song flag A n a g) :
    d.Song flag A n a (f+g) :=
  ⟨h.voice.add hg.voice, filter_all _i => (¡h.shape).add ¡hg.shape⟩

theorem sub (h : d.Song flag A n a f) (hg : d.Song flag A n a g) :
    d.Song flag A n a (f-g) :=
  ⟨h.voice.sub hg.voice, filter_all _i => (¡h.shape).sub ¡hg.shape⟩

theorem smul (h : d.Song flag A n a f) (s : ℝ) : d.Song flag A n a (s • f) :=
  ⟨h.voice.smul s, h.shape.mono (fun h => h.mul (fun _ => s))⟩

theorem angles (h : d.Song flag A n a f) : Voice True (padded A) (0, 2*π) n a f :=
  ⟨h.voice.jb, fun _ => h.shape.mono (fun h => h.shifts)⟩

theorem veil (h : d.Song flag d.collar n a f) (hd : d.Firm q b) :
    d.Song flag d.active n a (d.curtain • f) := by
  refine ⟨h.voice.cut hd.cut_pad hd.curtain_periodic, h.shape.mono fun sh => ?_⟩
  have off x hx hu := (hd.cut.off x hx hu).eq_of_nhds
  constructor
  · intro x hx t
    change d.veil x • f (x, t+_) = d.veil x • f (x, t)
    by_cases hu : x ∈ d.collar
    · exact congrArg _ (sh.periodic x hu t)
    · rw [off x hx hu, Pi.zero_apply, zero_smul, zero_smul]
  · intro x hx hi t
    change d.veil x • f (x, t) = 0
    by_cases hu : x ∈ d.collar
    · rw [sh.support x hu hi t, smul_zero]
    · rw [off x hx hu, Pi.zero_apply, zero_smul]

theorem apply {L : Carrier →ₗ[ℝ] Carrier} (h : d.Song flag A n a f)
    (hd : d.Firm q b) (ha : d.Boxed A)
    (loc : ∀ {f g z}, f =ᶠ[𝓝 z] g → L f z = L g z)
    (move : ∀ {p : Prop} {w : Pad}, w.1 = 0 ∨ w.1 = d.jump →
      Voice p (padded A) w n a f → Voice p (padded A) w k a (L f)) :
    d.Song flag A k a (L f) := by
  refine ⟨move (.inr rfl) h.voice, ?_⟩
  filter_upwards [(move (.inl rfl) h.angles).echo trivial, h.shape] with _ he hs
  refine ⟨fun x hx t => ?_, fun x hx hi t => ?_⟩
  · simpa only [Prod.mk_add_mk, add_zero] using he (x, t) hx
  · rw [loc (Shape.flat_near hd ha hs hx hi t), map_zero, Pi.zero_apply]

end Song

theorem twirl_congr {f g z} (he : f =ᶠ[𝓝 z] g) : twirl f z = twirl g z :=
  congrArg (fun l : Pad →L[ℝ] Ten ℝ => l _) (Dlin_congr he)

theorem breeze_congr {f g z} (he : f =ᶠ[𝓝 z] g) :
    d.breeze r f z = d.breeze r g z := by
  simp only [breeze, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Dlin_congr he, he.eq_of_nhds]

theorem Song.twist (h : d.Song flag A (n+1) a f) (hd : d.Firm q b) (ha : d.Boxed A) :
    d.Song flag A n a (twirl f) := by
  refine h.apply hd ha twirl_congr (fun {p w} _ hv => ?_)
  have one : Voice p (padded A) w n 1 (fun _ => ((0, 1) : Pad)) :=
    ⟨.const (.const _), fun _ => .of_forall (fun _ _ => rfl)⟩
  exact ((hv.dlin ((hd.open_box ha).preimage continuous_fst)).clm one).mono (by ugrow [])

theorem Song.breeze (h : d.Song flag A (n+1) a f) (hr : d.Rigged r q b)
    (ha : d.Boxed A) (room : n + 30 ≤ q) :
    d.Song flag A n a (d.breeze r f) := by
  have hd := hr.firm
  refine h.apply hd ha breeze_congr (fun {p w} hw hv => ?_)
  have B : Voice p (padded A) w n 1 (fun z => r.B z.1) := by
    refine ⟨((hd.folds_active.bound hr.B_periodic (hr.B_cd room)).restrict
      (ha.subset.trans subset_closure)).pad, fun _ => .of_forall (fun z _ => ?_)⟩
    rcases hw with he|he <;> simp only [Prod.fst_add, he, add_zero, hr.B_periodic z.1]
  have ray : Voice p (padded A) w n 1 (fun z => ((d.ray z.1, 0) : Pad)) := by
    refine ⟨(hd.ray_voice (flag := p) ha (by omega)).jb.pad.prod JB.zero,
      fun _ => .of_forall (fun z _ => ?_)⟩
    rcases hw with he|he <;> simp only [Prod.fst_add, he, add_zero, hd.ray_periodic z.1]
  have dh := hv.dlin ((hd.open_box ha).preimage continuous_fst)
  exact (((dh.clm ray).mono (by ugrow [])).add
    ((B.clm (hv.lower (Nat.le_succ _))).mono (by ugrow []))).smul (-2)

def breezeInverse (d : Deck) (r : Rig) : Carrier →ₗ[ℝ] Carrier :=
  (d.pass r.B).comp ((-2 : ℝ)⁻¹ • LinearMap.id)

def sing (d : Deck) (r : Rig) := Ramp.patch d.curtain (d.breeze r) (d.breezeInverse r)

theorem Rigged.sing_ok (hr : d.Rigged r q b) {s : Hy Carrier}
    (pos : 0 < n) (room : n + 30 ≤ q)
    (hf : d.Song flag d.collar (n+1) a f)
    (hs : d.Song flag d.active n a s)
    (h0 : Ev (EqOn s 0 (padded d.row))) :
    Ramp.Ticket d.curtain (d.breeze r) (padded d.row) (padded d.active)
      (d.Song flag d.active n a) f s (d.sing r (f, s)) := by
  have y := hf.veil hr.firm
  refine Ramp.run _ _ _ (d.Song flag d.active n a) (fun _ hx => d.veil_row hx)
    (fun he _ hx => breeze_congr (he.eventuallyEq_of_mem
      ((hr.firm.open_row.preimage continuous_fst).mem_nhds hx))) h0
    (hs.add (((hf.breeze hr (.inr rfl) room).veil hr.firm).sub
      (y.breeze hr (.inl rfl) room))) (fun _ => (y.lower (Nat.le_succ _)).add) (fun g hg hz => ?_)
  have cost := hg.smul (-2)⁻¹
  obtain ⟨jb, e⟩ := (hr.fair pos room).amplitude pos le_rfl cost.voice.jb cost.shape
    (hz.mono fun h _ hx => (congrArg ((-2:ℝ)⁻¹ • ·) (h hx)).trans (smul_zero _))
  refine ⟨⟨⟨jb, fun p => filter_all _i => (¡e).2.2.1 ¡(cost.voice.echo p)⟩, e.mono (·.1)⟩,
    e.mono (·.2.1), ?_⟩
  filter_upwards [jb.cd, e] with _ cd e x hx
  let w := d.pass r.B ((-2:ℝ)⁻¹ • g)
  change (-2 : ℝ) • (Dlin w x _ + r.B _ (w x)) = _
  have ew : fderiv ℝ w x (d.ray x.1, 0) + r.B _ (w x) = _ := e.2.2.2 x hx
  rw [Dlin_eq ((cd x hx).differentiableAt (by exact_mod_cast pos.ne')), ew,
    Pi.smul_apply, smul_inv_smul₀ (by norm_num : (-2:ℝ) ≠ 0)]

/-! ### Splitting carrier sources

The mean goes into the wave equation; the oscillatory remainder has
a periodic primitive, which lets us solve transport for the amplitude.
-/

def inlet (x : Sp) : Carrier →ₗ[ℝ] (ℝ → Ten ℝ) where
  toFun f t := f (x, t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def melody : Carrier →ₗ[ℝ] Carrier :=
  .pi fun z => (LinearMap.proj z.2).comp ((total Continuous circlePrim).comp (inlet z.1))

def tone : Carrier →ₗ[ℝ] TenField :=
  .pi fun x => (total Continuous circleMean).comp (inlet x)

theorem melody_eq {x f} (hf : Continuous (inlet x f)) :
    inlet x (melody f) = circlePrim (inlet x f) := by
  change total Continuous circlePrim (inlet x f) = _
  refine total_eq ?_ ?_ hf
  · intro f g h k
    exact ⟨h.add k, funext fun _ => circlePrim_add h k _⟩
  · intro c g h
    exact ⟨h.const_smul c, funext (circlePrim_smul c g)⟩

theorem tone_eq {x f} (hf : Continuous (inlet x f)) :
    tone f x = circleMean (inlet x f) := by
  change total Continuous circleMean (inlet x f) = _
  refine total_eq ?_ ?_ hf
  · intro f g h k
    exact ⟨h.add k, circleMean_add h k⟩
  · intro c g h
    exact ⟨h.const_smul c, circleMean_smul c g⟩

theorem inlet_echo {f : Carrier} {x}
    (hf : Shifts (padded A) (d.jump, 0) f) (hx : x ∈ A) :
    inlet (x + d.jump) f = inlet x f :=
  funext fun t => by
    have h := hf (x, t) hx
    rw [Prod.mk_add_mk, add_zero] at h
    exact h

namespace Source

variable {s : Hy Defect} (h : d.Source flag n a s)
include h

theorem cont : Ev (∀ x ∈ d.active, Continuous (inlet x s.1)) :=
  h.del.cd.mono fun h x hx => continuous_iff_continuousAt.mpr fun t =>
    (h (x, t) hx).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)

theorem tone_voice (hd : d.Firm q b) :
    Voice flag d.active d.jump n a (tone s.1) := by
  have m : JB d.active n a (fun x => circleMean (inlet x s.1)) :=
    fun x hx => jetAt_circleMean fun t => h.del (x, t) hx
  refine ⟨m.eqOn hd.open_active (h.cont.mono fun h x hx => (tone_eq (h x hx)).symm),
    fun p => (h.echo p).mono fun h x hx => ?_⟩
  exact congrArg (total Continuous circleMean) (inlet_echo h.1 hx)

theorem tone_dark : Ev (EqOn (tone s.1) 0 d.row) :=
  h.dark.mono fun h x hx =>
    (congrArg (total Continuous circleMean)
      (show inlet x s.1 = 0 from funext fun _ => h.1 hx)).trans (map_zero _)

theorem melody_dark : Ev (EqOn (melody s.1) 0 (padded d.row)) :=
  h.dark.mono fun h ⟨x, t⟩ hx => congrFun
    ((congrArg (total Continuous circlePrim)
      (show inlet x s.1 = 0 from funext fun _ => h.1 hx)).trans (map_zero _)) t

theorem pitches : Ev (∀ x ∈ d.active, Function.Periodic (inlet x s.1) (2 * π)) :=
  h.pattern.mono fun h x hx t => by
    simpa only [Prod.mk_add_mk, add_zero] using! h.periodic (x, t) hx

theorem melody_song (hd : d.Firm q b) :
    d.Song flag d.active n a (melody s.1) := by
  have m : JB (padded d.active) n a (fun z => circlePrim (inlet z.1 s.1) z.2) :=
    fun z hz => jetAt_circlePrim (f := fun x => inlet x s.1) (x := z.1)
      (fun t => h.del (z.1, t) hz) z.2
  refine ⟨⟨m.eqOn (hd.open_active.preimage continuous_fst)
    (h.cont.mono fun hc z hz => congrFun (melody_eq (hc _ hz)).symm z.2), ?_⟩, ?_⟩
  · intro p
    filter_upwards [h.echo p] with _ e ⟨x, t⟩ hx
    rw [Prod.mk_add_mk, add_zero]
    exact congrFun (congrArg (total Continuous circlePrim) (inlet_echo e.1 hx)) t
  filter_upwards [h.cont, h.pattern, h.pitches] with _ hc hs hp
  constructor
  · intro x hx
    change Function.Periodic (inlet x (melody s.1)) _
    rw [melody_eq (hc x hx)]
    exact periodic_circlePrim (hp x hx)
  · intro x hx hi t
    have hi : inlet x s.1 = fun _ => s.1 (x, 0) := funext (hs.flat x hx hi)
    change inlet x (melody s.1) t = _
    rw [melody_eq (hc x hx), hi, circlePrim_const]

end Source

theorem twirl_deriv {f : Carrier} {x t} (hf : DifferentiableAt ℝ f (x, t)) :
    HasDerivAt (inlet x f) (twirl f (x, t)) t := by
  have h : HasFDerivAt f (Dlin f (x, t)) ((fun u => (x, u)) t) := by
    rw [Dlin_eq hf]; exact hf.hasFDerivAt
  exact h.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id' t))

theorem Source.twirl {s : Hy Defect} (h : d.Source flag n a s) (hd : d.Firm q b)
    (hf : JB (padded d.collar) 1 a' f)
    (hg : JB (padded d.active) 1 a' g)
    (e : Ev (EqOn g (d.curtain • f + melody s.1) (padded d.active))) :
    Ev (∀ z ∈ padded d.active,
      Deck.twirl g z = d.veil z.1 • Deck.twirl f z + (s.1 z - tone s.1 z.1)) := by
  filter_upwards [hf.cd, hg.cd, h.pitches, h.cont, e] with _ cf cg hp hc e ⟨x, t⟩ hx
  have eg : inlet x g = d.veil x • inlet x f + circlePrim (inlet x s.1) := by
    rw [← melody_eq (hc x hx)]
    exact funext fun _ => e hx
  have hf : HasDerivAt (d.veil x • inlet x f) (d.veil x • Deck.twirl f (x, t)) t := by
    by_cases hm : x ∈ d.collar
    · exact (twirl_deriv ((cf (x, t) hm).differentiableAt (by norm_num))).const_smul _
    rw [(hd.cut.off _ hx hm).eq_of_nhds, Pi.zero_apply, zero_smul, zero_smul]
    exact hasDerivAt_const t _
  refine (twirl_deriv ((cg _ hx).differentiableAt (by norm_num))).unique ?_
  rw [eg, tone_eq (hc x hx)]
  exact hf.add (hasDerivAt_circlePrim (hp x hx) (hc x hx) _)

/-! ## Model solver -/

def system (d : Deck) (r : Rig) : Cargo →ₗ[ℝ] Defect where
  toFun x :=
    (fun z => r.wave (x.1, x.2.g) z.1 + twirl (d.breeze r x.2.amp) z,
      d.drift x.2.φ + r.rise x.2.g)
  map_add' x y := by
    dsimp only [Prod.fst_add, Prod.snd_add, Rep.g, Rep.φ, Rep.amp]
    rw [← Prod.mk_add_mk, map_add, map_add, map_add, map_add, map_add]
    exact Prod.ext (funext fun _ => add_add_add_comm ..) (add_add_add_comm ..)
  map_smul' s x := by
    dsimp only [Prod.smul_fst, Prod.smul_snd, Rep.g, Rep.φ, Rep.amp, RingHom.id_apply]
    rw [← Prod.smul_mk, map_smul, map_smul, map_smul, map_smul, map_smul, ← smul_add]
    exact Prod.ext (funext fun _ => (smul_add s _ _).symm) rfl

namespace Fit
variable (d : Deck) (r : Rig)

abbrev In := Leap × Defect

def lead : In →ₗ[ℝ] TenField := (LinearMap.snd ..).comp (.fst ..)
def rep : In →ₗ[ℝ] Rep :=
  (LinearMap.snd ..).comp ((LinearMap.fst ..).comp (.fst ..))
def slow : In →ₗ[ℝ] TenField := (LinearMap.fst ..).comp rep
def fast : In →ₗ[ℝ] Carrier := (LinearMap.fst ..).comp ((LinearMap.snd ..).comp rep)
def phase : In →ₗ[ℝ] Scalar := (LinearMap.snd ..).comp ((LinearMap.snd ..).comp rep)
def del : In →ₗ[ℝ] Carrier := (LinearMap.fst ..).comp (.snd ..)
def eik : In →ₗ[ℝ] Scalar := (LinearMap.snd ..).comp (.snd ..)

def wave : In →ₗ[ℝ] TenField :=
  (d.motor r).comp ((slow - lead).prod (tone.comp del)) + lead

def amp : In →ₗ[ℝ] Carrier :=
  (d.sing r).comp (fast.prod (melody.comp del))

def load : In →ₗ[ℝ] Scalar :=
  eik + ((Ramp.mul d.veil).comp (r.rise.comp slow) - r.rise.comp (wave d r))

def orbit : In →ₗ[ℝ] Scalar :=
  d.fly.comp (phase.prod (load d r))

end Fit

def helm (d : Deck) (r : Rig) : Helm where
  wave := r.wave
  base := d.system r
  act := (Fit.wave d r).prod ((Fit.amp d r).prod (Fit.orbit d r))

theorem Packed.slow_voice {c : Hy Cargo} (h : d.Packed flag A n a c) :
    Voice flag A d.jump n a c.2.g :=
  ⟨h.rep.g, fun p => (h.echo p).mono (·.g)⟩

theorem Packed.amp_song {c : Hy Cargo} (h : d.Packed flag A n a c) :
    d.Song flag A n a c.2.amp :=
  ⟨⟨h.rep.amp, fun p => (h.echo p).mono (·.amp)⟩, h.shape⟩

theorem Packed.phase_voice {c : Hy Cargo} (h : d.Packed flag A n a c) :
    Voice flag A d.jump n a c.2.φ :=
  ⟨h.rep.φ, fun p => (h.echo p).mono (·.φ)⟩

namespace Fit

variable {l : Hy Leap} {s : Hy Defect} {μ ν : Hy ℝ}

private theorem identity {x s G A P} (d : Deck) (r : Rig) (l : Leap)
    (hx : x = (l.1, (G + l.2, A, P)))
    (kernel : EqOn (r.wave (l.1.1, l.2)) 0 d.active)
    (wave : EqOn (r.hit G)
      (d.veil • r.hit (l.1.2.g - l.2) + tone s.1) d.active)
    (amp : ∀ z ∈ padded d.active,
      twirl (d.breeze r A) z = d.veil z.1 • twirl (d.breeze r l.1.2.amp) z +
        (s.1 z - tone s.1 z.1))
    (orbit : EqOn (d.drift P)
      (d.veil • d.drift l.1.2.φ + (s.2 + (d.veil • r.rise l.1.2.g - r.rise (G + l.2))))
      (d.beam.core d.active)) :
    d.Clear (d.model (d.helm r) x - s) := by
  subst x
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · have split f : r.wave (l.1.1, f) z.1 = r.hit (f-l.2) z.1 := by
      change _ = r.wave (0, f-l.2) _
      rw [show (0, f-l.2) = (l.1.1, f) - (l.1.1, l.2) from Prod.ext (sub_self _).symm rfl,
        map_sub, Pi.sub_apply, kernel hz, Pi.zero_apply, sub_zero]
    change r.wave (l.1.1, G+l.2) z.1 + twirl (d.breeze r A) z -
      d.veil z.1 • (r.wave (l.1.1, l.1.2.g) z.1 + twirl (d.breeze r l.1.2.amp) z) - s.1 z = 0
    rw [split, split, add_sub_cancel_right, wave hz, amp z hz, Pi.add_apply, smul_add]
    change (d.veil z.1 • r.hit (l.1.2.g-l.2) z.1 + _) + _ - _ - _ = 0
    abel
  · change d.drift P z + r.rise (G+l.2) z - d.veil z •
      (d.drift l.1.2.φ z + r.rise l.1.2.g z) - s.2 z = 0
    rw [orbit hz, Pi.add_apply, Pi.add_apply, Pi.sub_apply, smul_add]
    change d.veil z • d.drift l.1.2.φ z + (_ + (d.veil z • r.rise l.1.2.g z - _))
      + _ - _ - _ = 0
    abel

variable {G : Hy TenField} {amp' : Hy Carrier}

/-- Assemble given solutions in the slow and amplitude channels. -/
private theorem combine (hr : d.Rigged r q b)
    (room : j + loss ≤ q) (small : ν ≲ μ)
    (leap : d.Ticket (d.helm r) flag (j+2) μ ν l) (source : d.Source flag (j+2) ν s)
    (motor : Ramp.Ticket d.veil r.hit d.row d.active (Voice flag d.active d.jump (j+2) ν)
      (l.1.2.g - l.2) (tone s.1) G)
    (fast : Ramp.Ticket d.curtain (d.breeze r) (padded d.row) (padded d.active)
      (d.Song flag d.active (j+2) μ)
      l.1.2.amp (melody s.1) amp') :
    let g : Hy TenField := G + l.2
    let debt : Hy Scalar := s.2 + (d.veil • r.rise l.1.2.g - r.rise g)
    let orbit : Hy Scalar := d.fly (l.1.2.φ, debt)
    let x : Hy SpanPair := (l.1, g, amp', orbit)
    d.Pays flag j μ ν l x ∧ Ev (d.Clear (d.model (d.helm r) x - s)) := by
  intro g debt orbit x
  have hd := hr.firm
  have gv : Voice flag d.active d.jump (j+2) μ g :=
    (motor.cost.mono small).add ⟨leap.lead, leap.echo⟩
  have ge : Ev (EqOn g l.1.2.g d.row) :=
    motor.same.mono fun h _ hx => eq_sub_iff_add_eq.mp (h hx)
  have ok : j + 2 + 30 ≤ q := by unfold loss W at room; omega
  have el : Voice flag d.active d.jump (j+2) μ s.2 :=
    ⟨(source.mono small).eik, fun p => (source.echo p).mono (·.2)⟩
  have dv : Voice flag d.active d.jump (j+2) μ debt :=
    el.add (((hr.rise_voice (.inr rfl) ok leap.first.slow_voice).veil hd).sub
      (hr.rise_voice (.inl rfl) ok gv))
  have hz : Ev (EqOn debt 0 d.row) := by
    filter_upwards [source.dark, ge] with _ hs he z hz
    change s.2 z + (d.veil z • r.tilt z (l.1.2.g z) - r.tilt z (g z)) = 0
    rw [he hz, d.veil_row hz, Pi.one_apply, one_smul, sub_self, add_zero]
    exact hs.2 hz
  have fly := hd.fly_ok (n := j+1) (by omega) (by omega) leap.first.phase_voice
    (dv.lower (by omega)) hz
  have pv : Voice flag d.active d.jump j μ orbit := fly.cost.lower (by omega)
  have aw := source.twirl hd
    ((leap.first.amp_song.breeze hr (.inr rfl) (by omega)).voice.jb.lower (by omega))
    ((fast.cost.breeze hr (.inl rfl) (by omega)).voice.jb.lower (by omega))
    fast.solve
  refine ⟨⟨⟨leap.first.lower (by omega),
    ⟨leap.first.dial, ⟨gv.jb.lower (by omega), fast.cost.voice.jb.lower (by omega), pv.jb⟩,
      fast.cost.shape, leap.first.periodic, fun p => filter_all _i =>
        ⟨¡(gv.echo p), ¡(fast.cost.voice.echo p), ¡(pv.echo p)⟩⟩,
    filter_all _i => ⟨¡ge, ¡fast.same, ¡fly.same⟩⟩,
    (motor.cost.jb.lower (by omega)).congr (.of_forall (add_sub_cancel_right _ _).symm),
    .of_forall rfl⟩, ?_⟩
  exact filter_all _i => identity (G := G) d r l rfl
    ¡leap.kernel ¡motor.solve ¡aw ¡fly.solve

end Fit

theorem Rigged.advance [PanelAPI] [RegAPI] [ParaPhysAPI] [BulwarkAPI]
    (hr : d.Rigged r q b)
    {μ ν : Hy ℝ} {l : Hy Leap} {s : Hy Defect}
    (room : j + loss ≤ q) (small : ν ≲ μ)
    (leap : d.Ticket (d.helm r) flag (j + loss) μ ν l)
    (source : d.Source flag (j + loss) ν s) :
    d.Pays flag j μ ν l (Deck.advance (d.helm r) (l, s)) ∧
    Ev (d.Clear (d.model (d.helm r) (Deck.advance (d.helm r) (l, s)) - s)) := by
  have le : j + 2 + 4 * W ≤ j + loss := by unfold loss W; omega
  have pos : 10 ≤ W := by decide
  have slow : Voice flag d.collar d.jump (j+loss) ν (l.1.2.g - l.2) :=
    ⟨leap.slow, (leap.first.slow_voice.sub ((Voice.restrict ⟨leap.lead, leap.echo⟩)
      d.collar_active)).echo⟩
  have motor := hr.motor_ok (le.trans room)
    (slow.lower (by omega)) ((source.tone_voice hr.firm).lower (by omega)) source.tone_dark
  have amp := hr.sing_ok (n := j+2) (by omega) (by omega)
    (leap.first.amp_song.lower (by omega))
    (((source.mono small).melody_song hr.firm).lower (by omega)) source.melody_dark
  exact Fit.combine hr room small (leap.lower (by omega)) (source.lower (by omega)) motor amp

theorem Rigged.reads (hr : d.Rigged r q b) : d.Reads (d.helm r) := by
  intro c hc
  filter_upwards [hc.equation, (hc.bound.lower (show 2 ≤ W by decide)).cd] with _ he cd x hx
  have hw := hr.wave (f := c.2.uncurry) (η := c.1) (by simpa using cd) hx
  rw [curry_uncurry] at hw
  exact hw.trans (he hx)

/-! ## Structural part of the gain

In addition to a norm bound with gain, we must check shifts and
carrier pattern for the Picard step, and that the row vanishes. We do
this here; as a result it will suffice to prove just the norm bound,
working locally with arbitrary small representatives.
-/

variable {ω : Scale}

/-- Gain input: the discrepancy between the model applied to an
increment and the change in actual WKB bill. -/
def surcharge (d : Deck) (r : Rig) (K : ℝ) (x y : Cargo) : Defect :=
  d.system r y - (d.bill K (x+y) - d.bill K x)

def Improves (d : Deck) (r : Rig) (ω : Scale) (q : ℕ) :=
  ∀ {x y : Hy Cargo} {j : ℕ} {A : Set Sp} {flag : Prop} {μ : Hy ℝ},
    d.Boxed A → j + loss ≤ q → μ ≲ β ω →
    d.Packed flag A (j+loss) (β ω) (x - d.calm) →
    d.Packed flag A (j+loss) μ y →
    let s : Hy Defect := d.surcharge r ω.K x y
    JB (padded A) j (β ω * μ) s.1 ∧ JB A j (β ω * μ) s.2

/-- The pattern and echo requirements. -/
structure Law (d : Deck) (flag : Prop) (A : Set Sp) (s : Hy Defect) : Prop where
  pattern : Ev (d.Pattern A s.1)
  echo : flag → Ev (d.BillEcho A s)

theorem Law.sub {s t : Hy Defect} (hs : d.Law flag A s) (ht : d.Law flag A t) :
    d.Law flag A (s-t) :=
  ⟨filter_all _i => ⟨(¡hs.pattern).periodic.sub (¡ht.pattern).periodic,
    fun x hx hi z => congrArg₂ (· - ·)
      ((¡hs.pattern).flat x hx hi z) ((¡ht.pattern).flat x hx hi z)⟩,
    fun p => ((hs.echo p).and (ht.echo p)).mono fun h =>
      ⟨h.1.1.sub h.2.1, h.1.2.sub h.2.2⟩⟩

theorem Law.veil {s : Hy Defect} (hs : d.Law flag d.collar s) (hd : d.Firm q b) :
    d.Law flag d.active (d.veilDefect s) := by
  refine ⟨hs.pattern.mono (fun h => ⟨?_, fun x hx hi t => ?_⟩),
    fun p => (hs.echo p).mono fun h =>
      ⟨hd.cut_pad.shifts hd.curtain_periodic h.1, hd.cut.shifts hd.veil_periodic h.2⟩⟩
  · exact hd.cut_pad.shifts (fun z => congrArg d.veil (add_zero _)) h.periodic
  · change d.veil x • s.1 (x, t) = d.veil x • s.1 (x, 0)
    by_cases hu : x ∈ d.collar
    · rw [h.flat x hu hi t]
    · rw [(hd.cut.off x hx hu).eq_of_nhds, Pi.zero_apply, zero_smul, zero_smul]

variable {x y : Hy Cargo}

theorem Rigged.system_law (h : d.Rigged r q b) (ha : d.Boxed A)
    (hy : d.Packed flag A 2 a y) : d.Law flag A (d.system r y) := by
  have lo := h.firm.large
  unfold W at lo
  have amp := (hy.amp_song.breeze (n := 1) h ha (by omega)).twist (n := 0) h.firm ha
  refine ⟨amp.shape.mono (fun sh => ⟨?_, ?_⟩), fun p => ?_⟩
  · refine Shifts.add ?_ sh.shifts
    exact fun z _ => congrArg (r.wave (y.1, y.2.g)) (add_zero z.1)
  · intro x hx hi t
    exact congrArg (r.wave (y.1, y.2.g) x + ·)
      ((sh.support x hx hi t).trans (sh.support x hx hi 0).symm)
  · have w := h.wave_voice (k := 0) ha (by omega) hy.slow_voice hy.dial hy.periodic
    have φ := hy.phase_voice.drift (n := 1) h.firm ha (by omega)
    have tilt := h.rise_voice ha (by omega) hy.slow_voice
    exact filter_all _i => ⟨(¡(w.echo p)).pad.add ¡(amp.voice.echo p),
      (¡(φ.echo p)).add ¡(tilt.echo p)⟩

/-- Environment at an evaluated representative. -/
abbrev air (d : Deck) (K : ℝ) (x : Cargo) :=
  (d.env x.1 (curry (x.2.eval K))).uncurry

theorem bill_del (d : Deck) (K : ℝ) (x : Cargo) (z) :
    (d.bill K x).1 z = Reduced.qform.del 1 K⁻¹ (d.air K x z.1)
      (WJ.j2 x.2.g z.1) (jCov x.2.φ z.1) (jFast x.2.amp z) :=
  rfl

theorem bill_eik (d : Deck) (K : ℝ) (x : Cargo) (z) :
    (d.bill K x).2 z = symb (Reduced.qform.a (d.air K x z, x.2.g z)) (jCov x.2.φ z).1 :=
  rfl

namespace Firm

variable (hd : d.Firm q b)
include hd

theorem bill_pattern (ha : d.Boxed A) {x : Cargo} (K)
    (h : Shape d.beam A x.2.amp) : d.Pattern A (d.bill K x).1 := by
  constructor
  · intro z hz
    rw [bill_del, bill_del, Prod.fst_add, add_zero,
      h.shifts.jFast ((hd.open_box ha).preimage continuous_fst) z hz]
  · intro z hz hi t
    have e τ : jFast x.2.amp (z, τ) = 0 :=
      (jFast_congr (Shape.flat_near hd ha h hz hi τ)).trans (reads_jFast.zero _)
    rw [bill_del, bill_del, e, e]

variable [CableAPI]

theorem local_air {z} (hz : z ∈ d.collar) (K) (x y : Cargo) :
    d.air K x z = d.air K y z := by
  have hm : sp z ∈ cube := mem_cube.mpr (Walk.narrow hd.radius hz.1.1).le
  exact (hd.cable.env_collar _ _ hm (.inr hz.2)).trans
    (hd.cable.env_collar _ _ hm (.inr hz.2)).symm

omit [CableAPI] in
theorem calm_echo (A) : Rep.Periodic A d.P d.calm.2 :=
  ⟨fun z _ => jump_periodic hd.base_per z, .zero, fun z _ => hd.rays.per_φ z⟩

theorem bill_echo (ha : d.Boxed A) {x : Cargo} (K)
    (hx : Rep.Periodic A d.P x.2) (v : d.setup.Valid d.P x.1) :
    d.BillEcho A (d.bill K x) := by
  have glob {y : Cargo} (hy : Rep.Periodic d.active d.P y.2)
      (v : d.setup.Valid d.P y.1) : Function.Periodic (d.air K y) d.jump :=
    jump_periodic (hd.cable.env_per v (by rw [uncurry_curry]; exact hy.eval K))
  have sh : Shifts A d.jump (d.air K x) := by
    rcases ha with rfl|rfl
    · exact fun z _ => glob hx v z
    · intro z hz
      rw [hd.local_air ((hd.jump_collar z).mpr hz) K x d.calm,
        glob (hd.calm_echo _) hd.valid, hd.local_air hz K x d.calm]
  have ho := hd.open_box ha
  constructor
  · intro z hz
    rw [bill_del, bill_del, Prod.fst_add, sh _ hz, hx.g.j2 ho _ hz, hx.φ.jCov ho _ hz,
      hx.amp.jFast (ho.preimage continuous_fst) z hz]
  · intro z hz
    rw [bill_eik, bill_eik, sh z hz, hx.g z hz, hx.φ.jCov ho z hz]

theorem bill_law (ha : d.Boxed A) (hx : d.Packed flag A n a (x - d.calm)) (K : Hy ℝ) :
    d.Law flag A (d.bill K x) := by
  refine ⟨hx.shape.mono (fun h => hd.bill_pattern ha K ?_), fun p => ?_⟩
  · change Shape _ _ (x.2.amp - 0) at h
    rwa [sub_zero] at h
  filter_upwards [hx.echo p, hx.periodic p] with _ he hv
  rw [← sub_add_cancel x d.calm]
  exact hd.bill_echo ha K (he.add (hd.calm_echo A)) ⟨hv.1.add hd.valid.1, fun n i hi =>
    (congrArg₂ (· + ·) (hv.2 n i hi) (hd.valid.2 n i hi)).trans (add_zero _)⟩

theorem dark_balance {x} (h : d.Joins x) (K) : d.Dark (d.balance K x) := by
  constructor
  · intro z hz
    change (d.bill K (outside x)).1 z - d.veil z.1 • (d.bill K x.1).1 z = 0
    have nh := hd.open_row.mem_nhds hz
    rw [d.veil_row hz, Pi.one_apply, one_smul, bill_del, bill_del,
      hd.local_air (d.row_collar hz) K (outside x) x.1]
    simp only [outside, j2_congr (h.g.eventuallyEq_of_mem nh), jCov_congr (h.φ.eventuallyEq_of_mem nh),
      jFast_congr (h.amp.eventuallyEq_of_mem
        ((hd.open_row.preimage continuous_fst).mem_nhds hz)), sub_self]
  · intro z hz
    change (d.bill K (outside x)).2 z - d.veil z • (d.bill K x.1).2 z = 0
    rw [d.veil_row hz, Pi.one_apply, one_smul, bill_eik, bill_eik,
      hd.local_air (d.row_collar hz) K (outside x) x.1]
    simp only [outside, h.g hz, jCov_congr
      (h.φ.eventuallyEq_of_mem (hd.open_row.mem_nhds hz)), sub_self]

end Firm

theorem Rigged.dark_model (rdy : d.Rigged r q b) {x} (h : d.Joins x) :
    d.Dark (d.model (d.helm r) x) := by
  rcases x with ⟨⟨η, f⟩, g⟩
  have ha : EqOn (d.breeze r g.amp) (d.breeze r f.amp) (padded d.row) :=
    fun _ hz => breeze_congr (h.amp.eventuallyEq_of_mem
      ((rdy.firm.open_row.preimage continuous_fst).mem_nhds hz))
  constructor
  · intro z hz
    have hw (w) : r.wave (η, w) z.1 = r.wave (η, 0) z.1 + r.hit w z.1 := by
      rw [show (η, w) = (η, 0)+(0, w) from Prod.ext (add_zero _).symm (zero_add _).symm, map_add]
      rfl
    change r.wave (η, g.g) z.1 + twirl (d.breeze r g.amp) z -
      d.veil z.1 • (r.wave (η, f.g) z.1 + twirl (d.breeze r f.amp) z) = 0
    rw [d.veil_row hz, Pi.one_apply, one_smul, hw g.g, hw f.g,
      twirl_congr (ha.eventuallyEq_of_mem ((rdy.firm.open_row.preimage continuous_fst).mem_nhds hz))]
    have hg : r.hit g.g z.1 = r.hit f.g z.1 := rdy.hit_row h.g hz
    rw [hg, sub_self]
  · intro z hz
    change d.drift g.φ z + r.tilt z (g.g z) - d.veil z • (d.drift f.φ z + r.tilt z (f.g z)) = 0
    have hg : g.g z = f.g z := h.g hz
    have he : d.drift g.φ z = d.drift f.φ z := rdy.firm.drift_row h.φ hz
    rw [d.veil_row hz, Pi.one_apply, one_smul, hg, he, sub_self]

theorem Dark.sub {s t} (hs : d.Dark s) (ht : d.Dark t) : d.Dark (s-t) :=
  ⟨fun _ hz => (congrArg₂ (· - ·) (hs.1 hz) (ht.1 hz)).trans (sub_self _),
    fun _ hz => (congrArg₂ (· - ·) (hs.2 hz) (ht.2 hz)).trans (sub_self _)⟩

theorem Anchor.joins {x : Hy SpanPair} (hx : d.Anchor ω flag n x) : Ev (d.Joins x) :=
  hx.3.mono fun h => by
    rw [← sub_add_cancel x d.quiet]
    exact h.add ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

variable [CableAPI]

theorem Rigged.dark (rdy : d.Rigged r q b) {x} (h : d.Joins x) (K) :
    d.Dark (d.residue (d.helm r) K x) :=
  (rdy.dark_model h).sub (rdy.firm.dark_balance h K)

theorem Rigged.law (rdy : d.Rigged r q b) (ha : d.Boxed A) (small : a ≲ β ω)
    (hx : d.Packed flag A (j+loss) (β ω) (x - d.calm))
    (hy : d.Packed flag A (j+loss) a y) :
    d.Law flag A (d.surcharge r ω.K x y) := by
  have both : d.Packed flag A (j+loss) (β ω) (x + y - d.calm) := by
    simpa only [sub_add_eq_add_sub] using hx.add (hy.mono small)
  exact (rdy.system_law ha (hy.lower (by unfold loss W; omega))).sub
    ((rdy.firm.bill_law ha both ω.K).sub (rdy.firm.bill_law ha hx ω.K))

theorem Rigged.pilot [PanelAPI] [RegAPI] [ParaPhysAPI] [BulwarkAPI]
    (rdy : d.Rigged r q b) (hi : d.Improves r ω q) : d.Pilot ω (d.helm r) q := by
  refine ⟨fun room => rdy.advance room, ?_⟩
  intro flag j μ x y room small hx hy
  have hz := (hx.add hy small).joins
  have dark : Ev (d.Dark (d.residue (d.helm r) ω.K (x+y) - d.residue (d.helm r) ω.K x)) :=
    filter_all _i => (rdy.dark ¡hz _).sub (rdy.dark ¡hx.joins _)
  have id (K x y) : d.residue (d.helm r) K (x+y) - d.residue (d.helm r) K x =
      d.surcharge r K (outside x) (outside y) - d.veilDefect (d.surcharge r K x.1 y.1) := by
    rw [residue, residue, sub_sub_sub_comm, ← map_sub, add_sub_cancel_left, balance, balance,
      sub_sub_sub_comm (d.bill K _), ← map_sub, surcharge, surcharge,
      map_sub _ (d.system r _)]
    exact sub_sub_sub_comm (d.system r (outside y)) _ _ _
  have hx' : d.Packed flag d.active (j + loss) (β ω) (outside x - d.calm) := hx.out
  have hx₁ : d.Packed flag d.collar (j + loss) (β ω) (x.1 - d.calm) := hx.first
  obtain ⟨da, ea⟩ := hi (.inl rfl) room small hx' hy.out
  obtain ⟨dc, ec⟩ := hi (.inr rfl) room small hx₁ hy.first
  have law := (rdy.law (.inl rfl) small hx' hy.out).sub
    ((rdy.law (.inr rfl) small hx₁ hy.first).veil rdy.firm)
  simp only [id] at dark ⊢
  exact ⟨da.sub (rdy.firm.cut_pad.bound dc), ea.sub (rdy.firm.cut.bound ec),
    law.pattern, dark, law.echo⟩

end Deck

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Next
