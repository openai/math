module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Deck.Transport
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.CableAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.CircleOp
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ultra.GBound
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Deck.Vault
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegCanonical
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next

open scoped Names

open_stabilization_methods

/-!
# Exterior continuation: canonical extension

* Canonical extension from the chamber, via periodization and the
  ball stencil. Lets us work on *open* spacetime chambers throughout,
  with regularity and estimates in terms of ordinary jets on the
  chamber.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.FilterAll SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Next

open Branching.Ha SmoothBranching.Ha Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Branching.Ground SmoothBranching.Ground Branching.Ultra SmoothBranching.Ultra Set
open scoped Topology Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

open Branching.Micro SmoothBranching.Micro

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
  toFun f t := d.vault.cut (d.vault.out.indicator (fun x => f (tx t (d.fold x))))
  map_add' _ _ := funext fun _ => (congrArg _ (indicator_add _ _ _)).trans (map_add ..)
  map_smul' a _ := funext fun _ => (congrArg _ (indicator_smul _ (fun _ => a) _)).trans
    (map_smul d.vault.cut a _)

namespace Deck

namespace Walk

variable (hr : d.R ∈ Icc 0.05 0.25)
include hr

theorem narrow {x} (hx : x ∈ d.center) : ‖x‖ < 1/2 :=
  lt_of_le_of_lt (norm_le_rad _) (lt_of_lt_of_le hx (hr.2.trans (by norm_num)))

omit hr in
theorem fold_mem {x} (hx : x ∈ d.vault.out) : d.fold x ∈ d.center :=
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

theorem folded_per (f) : (Per (fun t => d.vault.out.indicator (folded d f t)) univ) := by
  intro t _ x k
  dsimp only
  have e : x + grid k ∈ d.vault.out ↔ x ∈ d.vault.out := add_grid_mem_copies ..
  by_cases hx : x ∈ d.vault.out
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
  fun _ => congrArg d.vault.cut (indicator_congr fun _ hx => by
    rw [tx_jump, h _ (by simpa [field] using fold_mem hx)])

theorem Walk.isoOn (hr : d.R ∈ Icc 0.05 0.25) {f B} (hB : 0 ≤ B)
    (h : ∀ x ∈ d.field, ContDiffAt ℝ n f x ∧ jnorm n f x ≤ B)
    (X) (ho : IsOpen X) (hc : Convex ℝ X) (hX : X ⊆ d.vault.out) :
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
  have hi : d.vault.st.Inward d.vault.out := PanelAPI.forBall.2 _ hr
  obtain ⟨C, hC, h⟩ := Tri_extendPhys_intrinsic (E := Ten ℝ) d.vault.st n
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
  have hi : d.vault.st.Inward d.vault.out := PanelAPI.forBall.2 _ hr
  obtain ⟨_, hnorm⟩ := hu.iso
  have hc : Continuous u.uncurry := continuous_iff_continuousAt.mpr fun _ =>
    ((Iso_class (k := 0) (Iso_of_le hnorm hn) isOpen_univ).at (mem_univ _)).continuousAt
  funext t
  have ht : Continuous (u t) := by
    simpa only [Function.comp_def, txCLE_apply, uncurry_tx] using hc.comp
      ((txCLE 3).continuous.comp (continuous_const (y := t) |>.prodMk continuous_id'))
  refine Eq.trans (congrArg d.vault.cut (indicator_congr ?_))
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
  have hi : d.vault.st.Inward d.vault.out := PanelAPI.forBall.2 _ hr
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

namespace Deck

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

end Deck

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next
