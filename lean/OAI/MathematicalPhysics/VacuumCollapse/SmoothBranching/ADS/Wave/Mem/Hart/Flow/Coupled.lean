module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Flow.Diagonal

/-!
# The stabilized pinned system

After stabilization (adding projection along the carrier state),
the system is the identity on parallel directions and is symmetric
in a natural energy form. All unknowns here are at high Galerkin
cutoff and include pin multipliers.

* `A` the system, `D` the block-diagonal part, `S` its inverse;
  `E` the coupling (exchange and pin terms).
* Mapping properties: liftability, periodicity, reversal.
* Real linearity, energy symmetry.
* Perturbation and regularization estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Flow

set_option autoImplicit false

@[expose] public section
noncomputable section

open Pack ZoomCalc
open scoped ComplexConjugate

open scoped OClear OEst ZoomCalc.KGrow

variable [Zoom]

/-- Projection onto transverse directions on fields. No trimming. -/
def tau (w u : States) : States := fun i ψ => perp (w i ψ) (u i ψ)

section
variable (primary : Bool) (p : Pairing) (w : States)

/-- Block diagonal operator. -/
def D (x : FieldPin) : FieldPin :=
  (trimField primary (fun i ψ => truncate (block primary p w i ψ) (x.1 i ψ)), x.2)

/-- Block diagonal inverse. -/
def S (x : FieldPin) : FieldPin :=
  (trimField primary (fun i ψ => undo primary p w i ψ (x.1 i ψ)), x.2)

def hook (x : FieldPin) (i : Species) (ψ : K) :=
  p.exchange primary w (tau w x.1) i ψ + p.pinOp i ψ x.2 (w i ψ)

/-- Coupling operator. -/
def E (x : FieldPin) : FieldPin :=
  (trimField primary (fun i ψ => kProj ceiling (perp (w i ψ) (hook primary p w x i ψ))),
   p.moment w x.1 - x.2)

/-- The stabilized operator. -/
def A (x : FieldPin) : FieldPin := D primary p w x + E primary p w x

end

variable {primary : Bool} {p q : Pairing} {w v u : States} {i : Species}
  {x y : FieldPin} {δ M L : K} {j : ℕ}
variable {α R : Type} [Reps α R] {s : Set α}

section
variable (p w x)

theorem D_at (hi : i ∈ active primary) (ψ) :
    (D primary p w x).1 i ψ = truncate (block primary p w i ψ) (x.1 i ψ) := by
  simp [D, trim_at hi]

theorem S_at (hi : i ∈ active primary) (ψ) :
    (S primary p w x).1 i ψ = undo primary p w i ψ (x.1 i ψ) := by
  simp [S, trim_at hi]

theorem E_at (hi : i ∈ active primary) (ψ) :
    (E primary p w x).1 i ψ = kProj ceiling (perp (w i ψ) (hook primary p w x i ψ)) := by
  simp [E, trim_at hi]

theorem A_at (hi : i ∈ active primary) (ψ) :
    (A primary p w x).1 i ψ =
      kProj ceiling (block primary p w i ψ (x.1 i ψ) + perp (w i ψ) (hook primary p w x i ψ)) := by
  rw [A, Prod.fst_add, Pi.add_apply, Pi.add_apply, D_at _ _ _ hi, E_at _ _ _ hi, proj_add, truncate]

theorem A_pin (primary : Bool) :
    (A primary p w x).2 = p.moment w x.1 := by
  simp [A, D, E]

end

variable [Engine]

-- We carry the Engine assumption through the analysis for convenience,
-- including some elementary lemmas.

set_option linter.unusedSectionVars false

theorem tau_cov {w u : α → States} {r : ℝ}
    (cw : CoveredOn primary r w s) (cu : CoveredOn primary r u s) :
    CoveredOn primary r (fun a => tau (w a) (u a)) s :=
  fun i hi => clear_perp (cw i hi) (cu i hi)

namespace Backdrop
variable (h : Backdrop primary p w)
include h

theorem fiber_tau (hu : Fiber primary u) : Fiber primary (tau w u) where
  off hi := by funext ψ; simp [tau, hu.off hi, perp_zero]
  half hi ψ := by
    rw [tau, tau, hu.half hi, h.half hi, ← perp_reflect _ _ (h.good hi _).soft (hu.soft hi _),
      h.reflect_fixed hi]
  cov i hi := clear_perp (((h.caps 0).cov i hi)) (hu.cov i hi)
  cyclic := ⟨fun hi ψ _ hk => by rw [tau, tau, hu.cyclic.val hi ψ hk, h.cyclic.val hi ψ hk]⟩
  high hi ψ := gal_perp (h.good hi ψ).gal (hu.high hi ψ)

theorem rest_tau (hu : Fiber primary u) (r : Rest primary j M u) :
    Rest primary j M (tau w u) :=
  r.of (h.fiber_tau hu).cov (h.fiber_tau hu).cyclic
    fun _ hi ψ => (h.holds j hi ψ).perp (.self (hu.soft hi ψ) j)

end Backdrop

/-- A joint family of backgrounds with diagonal inverse. -/
structure Patch (primary : Bool) (p : α → Pairing) (w : α → States) (s : Set α) : Prop where
  firm : ∀ a ∈ s, Firm primary (p a) (w a)
  joint : Pairing.Joint p s primary
  cov : CoveredOn primary 0 w s

theorem Firm.const (h : Firm primary p w) :
    Patch primary (fun _ => p) (fun _ => w) s :=
  ⟨fun _ _ => h, h.sound.joint, h.cov.const⟩

namespace Patch
variable {p : α → Pairing} {w : α → States} {x : α → FieldPin}
  (h : Patch primary p w s)
include h

theorem comp {β B : Type} [Reps β B] {t : Set β} {f : β → α}
    (l : LiftsOn f t) (m : Set.MapsTo f t s) :
    Patch primary (fun b => p (f b)) (fun b => w (f b)) t :=
  ⟨fun _ hb => h.firm _ (m hb), h.joint.comp l m, h.cov.comp l m⟩

theorem fst {β B : Type} [Reps β B] {t : Set β} :
    Patch primary (fun z => p z.1) (fun z => w z.1) (s ×ˢ t) :=
  h.comp (by oclear) (fun _ hz => hz.1)

theorem sound : ∀ a ∈ s, (p a).Sound primary := fun _ ha => (h.firm _ ha).sound
theorem ten : CoveredOn primary 10 w s := h.cov.widen (by norm_num)

theorem covTr (hx : DomainOn primary x s) :
    CoveredOn primary 10
      (fun a i ψ => truncate (block primary (p a) (w a) i ψ) ((x a).1 i ψ)) s :=
  fun i hi => (clear_block h.fst.joint h.fst.sound (present_of_active hi)
    (by norm_num) h.fst.ten (by oclear) (h.ten i hi) (hx.cov i hi)).proj (by norm_num) _

theorem covUndo (hx : DomainOn primary x s) :
    CoveredOn primary 10
      (fun a i ψ => undo primary (p a) (w a) i ψ ((x a).1 i ψ)) s :=
  fun i hi => clear_undo h.fst.joint (fun _ hz => (h.firm _ hz.1).ready hi _)
    (present_of_active hi) h.fst.ten (by oclear) (h.ten i hi) (hx.cov i hi)
    (fun _ hz => (hx.dom _ hz.1).high hi _)

theorem covHook (hx : DomainOn primary x s) :
    CoveredOn primary 10 (fun a => hook primary (p a) (w a) (x a)) s := by
  intro i hi
  exact (h.fst.joint.exchange h.fst.sound hi (by norm_num) h.fst.ten
    (tau_cov h.fst.ten hx.fst.cov) (by oclear)).add
      (h.fst.joint.pinOp h.fst.sound (by oclear) (h.ten _ hi) hx.fst.lifts i)

theorem covEdge (hx : DomainOn primary x s) :
    CoveredOn primary 10 (fun a i ψ =>
      kProj ceiling (perp (w a i ψ) (hook primary (p a) (w a) (x a) i ψ))) s :=
  fun i hi => (clear_perp (h.ten i hi) (h.covHook hx i hi)).proj (by norm_num) _

theorem moment (hx : DomainOn primary x s) :
    LiftsOn (fun a => (p a).moment (w a) (x a).1) s := by
  have n : Species.narrow ∈ active primary := by cases primary <;> simp [active]
  have c (k) : ClearOn 10 (fun z : α × K => (p z.1).pin z.2 k (w z.1 .narrow z.2))
      (s ×ˢ Set.univ) :=
    h.fst.joint.pin h.fst.sound (by oclear) (h.ten _ n) _
  unfold Pairing.moment
  oclear (width := 10) [h.joint.mass _ n, c, hx.cov _ n]

end Patch

/-! ## Periodicity and reversal -/

theorem pin_periodic (h : p.Sound primary) : PeriodicAngle p.pin := by
  intro ψ k hk
  unfold Pairing.pin
  rw [h.D_periodic ?_ ψ hk]
  · funext m u
    unfold pinLead
    fin_cases m <;> simp [PeriodicAngle.sin ψ hk, PeriodicAngle.cos ψ hk]
  · cases primary <;> simp [present, active]

namespace Backdrop
variable (h : Backdrop primary p w)
include h

theorem hook_periodic (hx : Domain primary x) (hi : i ∈ active primary) :
    PeriodicAngle (hook primary p w x i) := by
  intro ψ k hk
  have e := (Spun.period h.sound hk).exchange (.period h.cyclic hk) hi
    (.period (h.fiber_tau hx.toFiber).cyclic hk) ψ
  unfold hook Pairing.pinOp
  rw [←e, pin_periodic h.sound ψ hk, h.cyclic.val hi ψ hk]

theorem exchange_half (hu : Fiber primary u) (hi : i ∈ active primary) (ψ) :
    p.exchange primary w u i (ψ+K.pi) =
      reflect i 1 (p.exchange primary w u i ψ) := by
  have wu := fun j (hj : j ∈ active primary) => hu.wave.half_mirror hj
  have ww := fun j (hj : j ∈ active primary) => (h.wave le_rfl).half_mirror hj
  have soft := (h.good hi ψ).soft
  have nz := (Wide.width h.sound hi ψ).nz
  unfold Pairing.exchange reflect
  rw [h.sound.width_half (present_of_active hi), ww i hi, axisParity1,
    Pairing.potential_smul_u, Pairing.potential_smul_u,
    h.sound.potential_half hu.cov h.cov soft nz wu ww,
    h.sound.potential_half h.cov hu.cov soft nz ww wu, mirror_add, smul_add]

theorem pinOp_half (hi : i ∈ active primary) (ψ g) :
    p.pinOp i (ψ+K.pi) g (w i (ψ+K.pi)) =
      reflect i 1 (p.pinOp i ψ g (w i ψ)) := by
  unfold Pairing.pinOp
  split
  · subst i
    have soft := (h.good hi ψ).soft
    rw [(h.wave le_rfl).half_mirror hi ψ]
    unfold Pairing.pin
    rw [reflect, axisParity1, mirror_sum, Finset.smul_sum,
      h.sound.D_half (present_of_active hi)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pinLead_smul _ _ _ _ _ (soft_mirror _ soft),
      pinLead_half _ _ _ _ _ soft, mirror_smul, smul_comm]
  · rw [reflect_zero]

theorem hook_half (hx : Domain primary x) (hi : i ∈ active primary) (ψ) :
    hook primary p w x i (ψ+K.pi) = reflect i 1 (hook primary p w x i ψ) := by
  unfold hook
  rw [h.exchange_half (h.fiber_tau hx.toFiber) hi ψ, h.pinOp_half hi ψ, reflect_add]

end Backdrop

namespace Firm
variable (h : Firm primary p w)
include h

theorem domD (hx : Domain primary x) : Domain primary (D primary p w x) := by
  refine ⟨.of_trim _ ?_ ?_ ?_ ?_⟩
  · exact (h.const.covTr hx.const).covered (Set.mem_univ (0:K))
  · intro i hi ψ k hk
    dsimp only
    rw [h.block_periodic hi ψ hk, hx.cyclic.val hi ψ hk]
  · intro i hi ψ
    rw [h.block_half hi, hx.half hi, h.tr_reflect hi (hx.soft hi _)]
  · exact fun _ hi ψ => (h.strong hi ψ).high (hx.high hi _)

theorem domS (hx : Domain primary x) : Domain primary (S primary p w x) := by
  refine ⟨.of_trim _ ?_ ?_ ?_ ?_⟩
  · exact (h.const.covUndo hx.const).covered (Set.mem_univ (0:K))
  · intro i hi ψ k hk
    unfold undo
    dsimp only
    rw [h.block_periodic hi ψ hk, hx.cyclic.val hi ψ hk]
  · intro i hi ψ
    rw [← h.undo_reflect hi (hx.high hi _), hx.half hi]
    unfold undo
    rw [h.block_half hi]
  · exact fun _ hi ψ => (h.ready hi ψ).high (hx.high hi _)

theorem covHook (hx : Domain primary x) : Covered primary 10 (hook primary p w x) :=
  (h.const.covHook hx.const).covered (Set.mem_univ (0:K))

theorem edge_soft (hx : Domain primary x) (hi : i ∈ active primary) (ψ) :
    SoftZ (perp (w i ψ) (hook primary p w x i ψ)) :=
  soft_perp (h.good hi ψ).soft ((h.covHook hx).soft hi ψ)

theorem domE (hx : Domain primary x) : Domain primary (E primary p w x) := by
  refine ⟨.of_trim _ ?_ ?_ ?_ ?_⟩
  · exact (h.const.covEdge hx.const).covered (Set.mem_univ (0:K))
  · intro i hi ψ k hk
    dsimp only
    rw [h.cyclic.val hi ψ hk, h.hook_periodic hx hi ψ hk]
  · intro i hi ψ
    rw [h.half hi, h.hook_half hx hi,
      ← proj_reflect _ _ (h.edge_soft hx hi _),
      ← perp_reflect _ _ (h.good hi _).soft ((h.covHook hx).soft hi _),
      h.reflect_fixed hi]
  · exact fun _ hi ψ => .kProj _ (h.edge_soft hx hi ψ)

theorem domA (hx : Domain primary x) : Domain primary (A primary p w x) :=
  (h.domD hx).add (h.domE hx)

theorem DS (hx : Domain primary x) :
    D primary p w (S primary p w x) = x := by
  refine (h.domD (h.domS hx)).ext hx (fun i hi ψ => ?_) rfl
  rw [D_at _ _ _ hi, S_at _ _ _ hi, (h.ready hi ψ).right (hx.high hi ψ)]

theorem SD (hx : Domain primary x) :
    S primary p w (D primary p w x) = x := by
  refine (h.domS (h.domD hx)).ext hx (fun i hi ψ => ?_) rfl
  rw [S_at _ _ _ hi, D_at _ _ _ hi, (h.ready hi ψ).left (hx.high hi ψ)]

end Firm

namespace Patch
variable {p : α → Pairing} {w : α → States} {x : α → FieldPin}
  (h : Patch primary p w s) (hx : DomainOn primary x s)
include h hx

theorem domD :
    DomainOn primary (fun a => D primary (p a) (w a) (x a)) s where
  dom a ha := (h.firm a ha).domD (hx.dom a ha)
  cov := trim_cov (h.covTr hx)
  lifts := hx.lifts

theorem domS :
    DomainOn primary (fun a => S primary (p a) (w a) (x a)) s where
  dom a ha := (h.firm a ha).domS (hx.dom a ha)
  cov := trim_cov (h.covUndo hx)
  lifts := hx.lifts

theorem domE :
    DomainOn primary (fun a => E primary (p a) (w a) (x a)) s where
  dom a ha := (h.firm a ha).domE (hx.dom a ha)
  cov := trim_cov (h.covEdge hx)
  lifts := (h.moment hx).sub hx.lifts

theorem domA :
    DomainOn primary (fun a => A primary (p a) (w a) (x a)) s :=
  (h.domD hx).add (h.domE hx)

end Patch

/-! ## Linearity -/

section
omit [Engine]
variable (primary p w x y u v)

theorem moment_add : p.moment w (u+v) = p.moment w u + p.moment w v := by
  funext k
  simp only [Pairing.moment, Pi.add_apply, kip2_add_right]
  simp [mul_add, integralZ_add]

theorem moment_smul (t : K) : p.moment w (t • u) = t • p.moment w u := by
  funext k
  simp only [Pairing.moment, Pi.smul_apply, kip2_real_right]
  simp
  rw [← integralZ_const_mul]
  congr 1
  funext ψ; ring

theorem tau_add : tau w (u+v) = tau w u + tau w v :=
  funext fun _ => funext fun _ => perp_add ..

theorem tau_smul (t : K) : tau w (t • u) = t • tau w u :=
  funext fun _ => funext fun _ => perp_smul ..

theorem exchange_add (i ψ) : p.exchange primary w (u+v) i ψ =
    p.exchange primary w u i ψ + p.exchange primary w v i ψ := by
  unfold Pairing.exchange
  rw [Pairing.potential_add_w, Pairing.potential_add_v]
  abel

theorem exchange_smul (t : K) (i ψ) :
    p.exchange primary w (t • u) i ψ = t • p.exchange primary w u i ψ := by
  unfold Pairing.exchange
  rw [Pairing.potential_smul_w, Pairing.potential_smul_v, smul_add]

theorem hook_add (i ψ) : hook primary p w (x+y) i ψ =
    hook primary p w x i ψ + hook primary p w y i ψ := by
  unfold hook Pairing.pinOp
  rw [Prod.fst_add, Prod.snd_add, tau_add, exchange_add]
  split
  · simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    abel
  · simp

theorem hook_smul (t : K) (i ψ) :
    hook primary p w (t • x) i ψ = t • hook primary p w x i ψ := by
  unfold hook Pairing.pinOp
  rw [Prod.smul_fst, Prod.smul_snd, tau_smul, exchange_smul, smul_add]
  split
  · simp [Finset.smul_sum, mul_smul]
  · rw [smul_zero]

theorem D_add :
    D primary p w (x+y) = D primary p w x + D primary p w y := by
  refine Prod.ext ?_ rfl
  funext i ψ
  by_cases hi : i ∈ active primary
  · simp only [Prod.fst_add, Pi.add_apply, D_at _ _ _ hi, truncate, block_add, proj_add]
  · simp [D, trimField, hi]

theorem D_smul (t : K) :
    D primary p w (t • x) = t • D primary p w x := by
  refine Prod.ext ?_ rfl
  funext i ψ
  by_cases hi : i ∈ active primary
  · simp only [Prod.smul_fst, Pi.smul_apply, D_at _ _ _ hi, truncate, block_smul, proj_smul]
  · simp [D, trimField, hi]

theorem E_add :
    E primary p w (x+y) = E primary p w x + E primary p w y := by
  apply Prod.ext
  · funext i ψ
    by_cases hi : i ∈ active primary
    · simp only [Prod.fst_add, Pi.add_apply, E_at _ _ _ hi, hook_add, perp_add, proj_add]
    · simp [E, trimField, hi]
  · simp only [E, Prod.fst_add, Prod.snd_add, moment_add]
    abel

theorem E_smul (t : K) :
    E primary p w (t • x) = t • E primary p w x := by
  apply Prod.ext
  · funext i ψ
    by_cases hi : i ∈ active primary
    · simp only [Prod.smul_fst, Pi.smul_apply, E_at _ _ _ hi, hook_smul, perp_smul, proj_smul]
    · simp [E, trimField, hi]
  · simp only [E, Prod.smul_fst, Prod.smul_snd, moment_smul, smul_sub]

theorem A_add :
    A primary p w (x+y) = A primary p w x + A primary p w y := by
  unfold A; rw [D_add, E_add]; abel

theorem A_smul (t : K) :
    A primary p w (t • x) = t • A primary p w x := by
  unfold A; rw [D_smul, E_smul, smul_add]

theorem A_sub :
    A primary p w (x-y) = A primary p w x - A primary p w y := by
  rw [eq_sub_iff_add_eq, ←A_add, sub_add_cancel]

theorem A_zero : A primary p w 0 = 0 := by
  simpa using A_smul primary p w 0 0

end

namespace Firm
variable (h : Firm primary p w)
include h

theorem S_add (hx : Domain primary x) (hy : Domain primary y) :
    S primary p w (x+y) = S primary p w x + S primary p w y := by
  rw [← h.SD ((h.domS hx).add (h.domS hy)), D_add, h.DS hx, h.DS hy]

theorem S_smul (hx : Domain primary x) (t : K) :
    S primary p w (t • x) = t • S primary p w x := by
  rw [← h.SD ((h.domS hx).smul t), D_smul, h.DS hx]

end Firm

/-! ## Energy -/

def cell (p : Pairing) (i : Species) (v u : States) :=
  ∫ᶻ ψ, p.m i ψ * (kip2 (v i ψ) (u i ψ)).re ∂circleZ

def pins (a b : Pin) := ∑ k, a k * b k

def field (primary : Bool) (p : Pairing) (v u : States) :=
  ∑ i ∈ active primary, cell p i v u

def dot (primary : Bool) (p : Pairing) (x y : FieldPin) :=
  2 * field primary p x.1 y.1 + pins x.2 y.2

def energy (primary : Bool) (p : Pairing) (x : FieldPin) := dot primary p x x

section
omit [Engine]
variable (primary p v u w x y) (a b c : Pin)

theorem pins_comm : pins a b = pins b a := by simp [pins, mul_comm]
theorem pins_add : pins a (b+c) = pins a b + pins a c := by
  simp [pins, mul_add, Finset.sum_add_distrib]
theorem pins_sub : pins a (b-c) = pins a b - pins a c := by
  simp [pins, mul_sub, Finset.sum_sub_distrib]

theorem field_comm : field primary p v u = field primary p u v := by
  simp [field, cell, kip_re_symm]

theorem field_add : field primary p w (v+u) = field primary p w v + field primary p w u := by
  simp [field, cell, kip2_add_right, mul_add, integralZ_add, Finset.sum_add_distrib]

theorem dot_comm : dot primary p x y = dot primary p y x := by
  rw [dot, dot, field_comm, pins_comm]

theorem dot_add (z) :
    dot primary p x (y+z) = dot primary p x y + dot primary p x z := by
  simp only [dot, Prod.fst_add, Prod.snd_add, field_add, pins_add, mul_add]
  abel

theorem dot_smul (t : K) :
    dot primary p x (t • y) = t * dot primary p x y := by
  have cell_smul (i) : cell p i x.1 (t • y.1) = t * cell p i x.1 y.1 := by
    unfold cell
    rw [← integralZ_const_mul]
    simp [kip2_real_right, mul_left_comm]
  simp [dot, field, cell_smul, pins, mul_add, mul_left_comm, Finset.mul_sum]

theorem field_congr {z} (h : ∀ i ∈ active primary, ∀ ψ,
    (kip2 (v i ψ) (u i ψ)).re = (kip2 (w i ψ) (z i ψ)).re) :
    field primary p v u = field primary p w z :=
  Finset.sum_congr rfl fun _ hi => by simp only [cell, h _ hi]

theorem pins_nn : 0 ≤ pins a a := Finset.sum_nonneg fun _ _ => mul_self_nonneg _

end

section
variable (h : p.Sound primary)
include h

theorem cell_self (hi : i ∈ active primary) (hu : Fiber primary u) :
    cell p i u u = ∫ᶻ ψ, p.m i ψ * sob 0 (u i ψ) ^ 2 ∂circleZ := by
  simp only [cell, kip_re (hu.soft hi _)]

theorem cell_lift (hi : i ∈ active primary) (hu : Fiber primary u) :
    Lifts (fun ψ => p.m i ψ * sob 0 (u i ψ)^2) := by
  oclear (width := 10) [(h.mass hi).lifts, hu.cov i hi]

theorem cell_nn (hi : i ∈ active primary) (hu : Fiber primary u) :
    0 ≤ cell p i u u := by
  rw [cell_self h hi hu]
  exact circle_nonneg (cell_lift h hi hu) fun _ => mul_nonneg (h.mass_pos hi _).le (sq_nonneg _)

theorem field_nn (hu : Fiber primary u) :
    0 ≤ field primary p u u :=
  Finset.sum_nonneg fun _ hi => cell_nn h hi hu

theorem energy_nn (hx : Domain primary x) :
    0 ≤ energy primary p x :=
  add_nonneg (mul_nonneg (by norm_num) (field_nn h hx.toFiber)) (pins_nn _)

theorem MeanBound.energy (hx : MeanBound primary 0 M x) :
    energy primary p x ≲ₖ[haze] M^2 := by
  have c : field primary p x.1 x.1 ≲ₖ[haze] M^2 := by
    refine KBound.sum fun i hi => ?_
    rw [cell_self h hi hx.toFiber]
    refine (circle_bound (cell_lift h hi hx.toFiber) ?_ ?_ ?_).trans (hx.rest.mean hi).sq
    · oclear (width := 10) [hx.cov i hi]
    · exact fun _ => sq_nonneg _
    · intro ψ
      oest [h.m hi ψ]
  unfold Flow.energy dot
  apply KBound.add
  · oest [c]
  · exact KBound.sum fun k _ => by oest [hx.pin.at_index k]

theorem Domain.mean (hx : Domain primary x) (l : energy primary p x ≲ₖ[haze] M^2) :
    MeanBound primary 0 M x := by
  refine ⟨hx,⟨hx.cov,hx.cyclic,?_⟩,⟨?_⟩⟩
  · intro i hi
    have b : cell p i x.1 x.1 ≲ₖ[haze] M^2 := by
      refine (KBound.of_le (cell_nn h hi hx.toFiber) ?_).trans l
      have s : cell p i x.1 x.1 ≤ field primary p x.1 x.1 :=
        Finset.single_le_sum (fun j hj => cell_nn h hj hx.toFiber) hi
      unfold energy dot
      linarith only [s, field_nn h hx.toFiber, pins_nn x.2]
    rw [cell_self h hi hx.toFiber] at b
    refine ⟨(hx.cov i hi).lifts_sob _, (circle_bound ?_ (cell_lift h hi hx.toFiber) ?_ ?_).trans b⟩
    · oclear (width := 10) [hx.cov i hi]
    · exact fun _ => mul_nonneg (h.mass_pos hi _).le (sq_nonneg _)
    · intro ψ
      kgrow [h.m hi ψ]
  · intro k
    have sq : x.2 k * x.2 k ≤ energy primary p x :=
      calc _ ≤ pins x.2 x.2 :=
              Finset.single_le_sum (fun j _ => mul_self_nonneg (x.2 j)) (Finset.mem_univ k)
           _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (by norm_num) (field_nn h hx.toFiber))
    kgrow [l, sq, mul_self_nonneg (x.2 k)]
end

theorem mode_zero {f : K → KC} (l : Lifts f) (p : PeriodicAngle f)
    (z : ∀ k, IntK k → modeZ f k = 0) (ψ) : f ψ = 0 := by
  have e : (fun x => f (2*K.pi*x)) = fun _ => 0 := by
    apply FourierTheory.fourierCoeffZ_inj (by oclear) p.periodicZ (.const _) (fun _ _ _ => rfl)
    intro k hk
    rw [fourierCoeffZ_zero, ←z k (by simpa using hk), fourierCoeffZ_apply, modeZ,
      circleZ_eq_unitZ (by oclear)]
    congr 1; funext x
    have : waveZ (-k) x = KC.phase (-(k*(2*K.pi*x))) := by
      simp [waveZ, KC.wave]; congr 1; ring
    rw [this]
  have r : 2*K.pi ≠ 0 := mul_ne_zero (by norm_num) K.pi_pos.ne'
  simpa [mul_div_cancel₀ _ r] using congrFun e (ψ/(2*K.pi))

theorem real_mode_zero {f : K → K} (l : Lifts f) (p : PeriodicAngle f)
    (c : ∀ k, IntK k → (∫ᶻ x, K.cos (k*x) * f x ∂circleZ) = 0)
    (s : ∀ k, IntK k → (∫ᶻ x, K.sin (k*x) * f x ∂circleZ) = 0)
    (ψ) : f ψ = 0 := by
  suffices (f ψ : KC) = 0 from by simpa using this
  apply mode_zero (f := fun x => f x) (by oclear) (p.post _)
  intro k hk
  apply KC.ext <;> simp [modeZ, re_integralZ, im_integralZ, integralZ_neg, c k hk, s k hk]

theorem Mean.null {f : K → K} (h : Mean 0 f) (p : PeriodicAngle f) (ψ) : f ψ = 0 := by
  have test (g : K → K) (l : Lifts g) (b : ∀ x, g x ≲ₖ[haze] 1) :
      (∫ᶻ x, g x * f x ∂circleZ) = 0 := by
    simpa [kbound_zero_iff] using (of_sup l b).product h
  exact real_mode_zero h.lifts p
    (fun k _ => test _ (by oclear) (fun _ => by oest))
    (fun k _ => test _ (by oclear) (fun _ => by oest)) ψ

theorem MeanBound.null (h : MeanBound primary j 0 x) : x = 0 := by
  apply h.toDomain.ext .zero
  · intro i hi ψ
    exact (sob_eq_zero (h.soft hi ψ) j).mp ((h.rest.mean hi).null ((h.cyclic.val hi).post _) ψ)
  · funext k
    simpa [kbound_zero_iff] using h.pin.at_index k

theorem definite (h : p.Sound primary) (hx : Domain primary x)
    (z : energy primary p x = 0) : x = 0 :=
  (hx.mean (M := 0) h (by rw [z]; exact KBound.zero)).null

theorem lifts_energy {p : α → Pairing}
    (h : Pairing.Joint p s primary) {x : α → FieldPin} (hx : DomainOn primary x s) :
    LiftsOn (fun a => energy primary (p a) (x a)) s := by
  unfold energy dot field cell pins
  oclear (width := 10) [hx.cov.all, hx.lifts, h.mass]

/-! ## Symmetry -/

theorem field_pin (h : Backdrop primary p w) (u : States) (g : Pin) :
    2 * field primary p (tau w u) (fun i ψ => p.pinOp i ψ g (w i ψ)) =
      pins g (p.moment w u) := by
  let i := Species.narrow
  have hi : i ∈ active primary := by cases primary <;> simp [i, active]
  unfold field
  rw [Finset.sum_eq_single_of_mem i hi]
  · unfold cell pins Pairing.moment
    simp only [← integralZ_const_mul, ← integralZ_sum]
    congr 1; funext ψ
    have z : kip2 (w i ψ) (p.pinOp i ψ g (w i ψ)) = 0 :=
      (h.good hi ψ).centered.kip_pinOp (h.good hi ψ).centered
        (h.good hi ψ).soft (h.good hi ψ).soft _ _ _
    rw [tau, ←kip_perp, perp_of z, kip_re_symm, Pairing.pinOp, ite_eq_left rfl, kip2_sum_left]
    simp [kip2_real_left, Finset.mul_sum, mul_left_comm, i]
  · intro k _ ne
    simp [cell, Pairing.pinOp, show k ≠ .narrow from ne, kip2_zero_right]

namespace Firm
variable (h : Firm primary p w)
include h

theorem dotEdge (hx : Domain primary x) (hy : Domain primary y) :
    dot primary p x (E primary p w y) =
      2 * field primary p (tau w x.1) (p.exchange primary w (tau w y.1)) +
      pins y.2 (p.moment w x.1) + (pins x.2 (p.moment w y.1) - pins x.2 y.2) := by
  have e : field primary p x.1 (E primary p w y).1 =
      field primary p (tau w x.1)
        (p.exchange primary w (tau w y.1) + (fun i ψ => p.pinOp i ψ y.2 (w i ψ))) := by
    apply field_congr
    intro i hi ψ
    rw [E_at _ _ _ hi, kip_proj (hx.high hi ψ) (h.edge_soft hy hi ψ), kip_perp]
    rfl
  rw [dot, e, field_add, mul_add, field_pin h.toBackdrop, ←pins_sub]
  rfl

theorem symmE (hx : Domain primary x) (hy : Domain primary y) :
    dot primary p x (E primary p w y) = dot primary p (E primary p w x) y := by
  have e : field primary p (tau w x.1) (p.exchange primary w (tau w y.1)) =
      field primary p (tau w y.1) (p.exchange primary w (tau w x.1)) :=
    h.sound.adj_exchange (by norm_num) (h.wave (by norm_num))
      (h.fiber_tau hy.toFiber).wave (h.fiber_tau hx.toFiber).wave
  rw [h.dotEdge hx hy, dot_comm, h.dotEdge hy hx, e, pins_comm x.2 y.2]
  abel

theorem symmD (hx : Domain primary x) (hy : Domain primary y) :
    dot primary p x (D primary p w y) = dot primary p (D primary p w x) y := by
  have e : field primary p x.1 (D primary p w y).1 =
      field primary p (D primary p w x).1 y.1 := by
    apply field_congr
    intro i hi ψ
    rw [D_at _ _ _ hi, D_at _ _ _ hi,
      (h.strong hi ψ).adj_tr (hx.high hi ψ) (hy.high hi ψ)]
  rw [dot, e]
  rfl

theorem symmA (hx : Domain primary x) (hy : Domain primary y) :
    dot primary p x (A primary p w y) = dot primary p (A primary p w x) y := by
  rw [dot_comm _ _ (A ..), A, A, dot_add, dot_add,
    h.symmD hx hy, h.symmE hx hy, dot_comm _ _ (D ..), dot_comm _ _ (E ..)]

end Firm

/-! ## Estimates -/

namespace Firm
variable (h : Firm primary p w)
include h

theorem holdsHook (hx : MeanBound primary j M x) (hi : i ∈ active primary) (ψ) :
    Holds (j+1) M (hook primary p w x i ψ) :=
  (h.exchange (h.rest_tau hx.toFiber hx.rest) hi ψ).add (h.pinOp hx.pin i ψ _)

theorem topE (hx : MeanBound primary j M x) :
    TopBound primary (j+1) M (E primary p w x) where
  toDomain := h.domE hx.toDomain
  caps := by
    refine ⟨(h.domE hx.toDomain).cov, fun hi ψ => ?_⟩
    rw [E_at _ _ _ hi]
    exact ((h.holds _ hi ψ).perp (h.holdsHook hx hi ψ)).proj
  pin := (h.moment hx.rest).sub hx.pin

theorem meanE (hx : MeanBound primary j M x) :
    MeanBound primary j M (E primary p w x) :=
  (h.topE hx).mean.down (by omega)

theorem meanS (hx : MeanBound primary j M x) :
    MeanBound primary j M (S primary p w x) := by
  have d := h.domS hx.toDomain
  refine ⟨d, hx.rest.of d.cov d.cyclic ?_, hx.pin⟩
  intro i hi ψ
  rw [S_at _ _ _ hi]
  exact h.bound hi (hx.high hi ψ) (.self (hx.soft hi ψ) _) _

theorem topS (hx : TopBound primary j M x) :
    TopBound primary j M (S primary p w x) := by
  have d := h.domS hx.toDomain
  refine ⟨d, ⟨d.cov, ?_⟩, hx.pin⟩
  intro i hi ψ
  rw [S_at _ _ _ hi]
  exact h.bound hi (hx.high hi ψ) (hx.caps.at_angle hi ψ) ψ

theorem lipE (m : Mobile primary p w L) (hx : MeanBound primary 10 M x) :
    LipBound primary 0 M (L*M) (E primary p w x) := by
  refine ⟨(h.topE hx).down (by omega), ?_⟩
  intro i hi ψ φ
  rw [E_at _ _ _ hi, E_at _ _ _ hi, mul_right_comm L]
  apply Holds.proj_sub
  refine (perp_diff (h.holds 0 hi ψ) (h.holds 0 hi φ) (m.move 0 hi ψ φ)
    ((h.holdsHook hx hi ψ).down (by omega))).trans ?_
  rw [←perp_sub, hook, hook, add_sub_add_comm]
  exact (h.holds 0 hi φ).perp
    ((m.exchange (h.rest_tau hx.toFiber hx.rest) hi ψ φ).add (m.pinOp hx.pin i ψ φ 0))

theorem lipS (m : Mobile primary p w L) {N}
    (hx : LipBound primary 0 M N x) (l : L*M ≲ₖ[haze] N) :
    LipBound primary 0 M N (S primary p w x) := by
  refine ⟨h.topS hx.toTopBound, ?_⟩
  intro i hi ψ φ
  rw [S_at _ _ _ hi, S_at _ _ _ hi]
  exact m.undo_diff h hi (hx.high hi ψ) (hx.high hi φ) (hx.caps.at_angle hi φ)
    (hx.lip hi ψ φ) (by rw [mul_right_comm L]; exact l.mul .rfl)

end Firm

namespace Nearby
variable (h : Nearby primary p q w v δ) (l : Firm primary p w) (r : Firm primary q v)
include h

theorem tau_rest (hx : MeanBound primary j M x) :
    Rest primary j (δ*M) (tau w x.1 - tau v x.1) := by
  have d := (h.left.fiber_tau hx.toFiber).sub (h.right.fiber_tau hx.toFiber)
  exact hx.rest.scaleOf d.cov d.cyclic fun _ hi ψ =>
    perp_diff (h.left.holds j hi ψ) (h.right.holds j hi ψ) (h.diff j hi ψ) (.self (hx.soft hi ψ) j)

theorem hook_diff (hx : MeanBound primary j M x) (hi : i ∈ active primary) (ψ) :
    Holds j (δ*M) (hook primary p w x i ψ - hook primary q v x i ψ) := by
  unfold hook
  rw [add_sub_add_comm]
  exact (h.exchange (h.left.rest_tau hx.toFiber hx.rest)
    (h.right.rest_tau hx.toFiber hx.rest) (h.tau_rest hx) hi ψ).add (h.pinOp hx.pin i ψ j)

include l r

theorem topE (hx : MeanBound primary j M x) :
    TopBound primary j (δ*M) (E primary p w x - E primary q v x) := by
  have d := (l.domE hx.toDomain).sub (r.domE hx.toDomain)
  refine ⟨d, ⟨d.cov, ?_⟩, ?_⟩
  · intro i hi ψ
    simp only [Prod.fst_sub, Pi.sub_apply, E_at _ _ _ hi]
    apply Holds.proj_sub
    refine (perp_diff (l.holds j hi ψ) (r.holds j hi ψ) (h.diff j hi ψ)
      ((l.holdsHook hx hi ψ).down (by omega))).trans ?_
    rw [←perp_sub]
    exact (r.holds j hi ψ).perp (h.hook_diff hx hi ψ)
  · simpa [E] using h.moment hx.rest

theorem topD (hx : TopBound primary j M x) :
    TopBound primary j (δ*M) (D primary p w x - D primary q v x) := by
  have d := (l.domD hx.toDomain).sub (r.domD hx.toDomain)
  refine ⟨d, ⟨d.cov, ?_⟩, ?_⟩
  · intro i hi ψ
    simp only [Prod.fst_sub, Pi.sub_apply, D_at _ _ _ hi]
    exact h.tr hi (hx.caps.at_angle hi ψ) ψ
  · simp only [D, Prod.snd_sub, sub_self]
    exact .zero

theorem meanD (hx : MeanBound primary j M x) :
    MeanBound primary j (δ*M) (D primary p w x - D primary q v x) := by
  have d := (l.domD hx.toDomain).sub (r.domD hx.toDomain)
  refine ⟨d, hx.rest.scaleOf d.cov d.cyclic ?_, ?_⟩
  · intro i hi ψ
    simp only [Prod.fst_sub, Pi.sub_apply, D_at _ _ _ hi]
    exact h.tr hi (.self (hx.soft hi ψ) _) ψ
  · simp only [D, Prod.snd_sub, sub_self]
    exact .zero

theorem meanA (hx : MeanBound primary j M x) :
    MeanBound primary j (δ*M) (A primary p w x - A primary q v x) := by
  rw [A, A, add_sub_add_comm]
  exact (h.meanD l r hx).add (h.topE l r hx).mean

theorem topA (hx : TopBound primary j M x) :
    TopBound primary j (δ*M) (A primary p w x - A primary q v x) := by
  rw [A, A, add_sub_add_comm]
  exact (h.topD l r hx).add (h.topE l r hx.mean)

end Nearby

/-! ## The Fredholm structure -/

def crude (j : ℕ) : K := K.sqrt (1 + ceiling)^j

theorem crude_one (j) : (1 : K) ≤ crude j := by
  unfold crude
  apply one_le_pow₀
  have c : 0 ≤ ceiling := (mon_pos _).le
  nlinarith [K.sqrt_nonneg (1+ceiling), K.sq_sqrt (show 0 ≤ 1+ceiling by positivity)]

theorem MeanBound.raise (hx : MeanBound primary 0 M x) (j) :
    MeanBound primary j (crude j*M) x := by
  refine ⟨hx.toDomain,hx.rest.scaleOf hx.cov hx.cyclic ?_,
    hx.pin.weaken (by kgrow [crude_one j])⟩
  intro i hi ψ
  refine ⟨hx.soft hi ψ, .of_le (sob_nonneg ..) ?_⟩
  simpa only [(hx.high hi ψ).proj, zero_add, crude] using
    sob_kProj_le_pow (hx.soft hi ψ) 0 j ceiling

def eNorm (primary : Bool) (p : Pairing) (x : FieldPin) :=
  K.sqrt (energy primary p x)

theorem norm_sq (h : p.Sound primary) (hx : Domain primary x) :
    eNorm primary p x ^ 2 = energy primary p x :=
  K.sq_sqrt (energy_nn h hx)

theorem norm_mean (h : p.Sound primary) (hx : Domain primary x) :
    MeanBound primary 0 (eNorm primary p x) x :=
  hx.mean h (by rw [norm_sq h hx])

theorem energy_vs (h : p.Sound primary) (hx : Domain primary x)
    (hy : MeanBound primary 0 (eNorm primary p x) y) :
    energy primary p y ≲ₖ[haze] energy primary p x :=
  (hy.energy h).trans (by rw [norm_sq h hx])

namespace Firm

def form (h : Firm primary p w) : Form (ambient primary) where
  dot x y := Flow.dot primary p x y
  dot_comm _ _ := dot_comm ..
  dot_add _ _ _ := dot_add ..
  dot_smul _ _ _ := dot_smul ..
  nonneg x := energy_nn h.sound (dom x)
  definite {x} z := Subtype.ext (Flow.definite h.sound (dom x) z)

def linD (h : Firm primary p w) : ambient primary →ₗ[K] ambient primary where
  toFun x := ⟨_,h.domD (dom x)⟩
  map_add' _ _ := Subtype.ext (D_add ..)
  map_smul' _ _ := Subtype.ext (D_smul ..)

def linA (h : Firm primary p w) : ambient primary →ₗ[K] ambient primary where
  toFun x := ⟨_,h.domA (dom x)⟩
  map_add' _ _ := Subtype.ext (A_add ..)
  map_smul' _ _ := Subtype.ext (A_smul ..)

def linE (h : Firm primary p w) : ambient primary →ₗ[K] ambient primary where
  toFun x := ⟨_,h.domE (dom x)⟩
  map_add' _ _ := Subtype.ext (E_add ..)
  map_smul' _ _ := Subtype.ext (E_smul ..)

def linS (h : Firm primary p w) : ambient primary →ₗ[K] ambient primary where
  toFun x := ⟨_,h.domS (dom x)⟩
  map_add' x y := Subtype.ext (h.S_add (dom x) (dom y))
  map_smul' t x := Subtype.ext (h.S_smul (dom x) t)

variable (h : Firm primary p w)

theorem least (m : 0 ≤ M) (l : 0 ≤ L) (b : ambient primary) (t : K) :
    ∃ x ∈ {x : ambient primary | Ball primary 0 M L x},
      ∀ y : ambient primary, Ball primary 0 M L y →
        h.form.obj h.linA b t x ≤ h.form.obj h.linA b t y := by
  obtain ⟨x,hx,o⟩ := ball_min primary 0 m l (fun x =>
    energy primary p (A primary p w x - b) + t * (energy primary p x - 1)^2) (by
      have d := trial_dom primary 0 M L
      have a := lifts_energy h.sound.joint ((h.const.domA d).sub (dom b).const)
      exact a.add ((LiftsOn.const t).mul (((lifts_energy h.sound.joint d).sub (.const _)).pow _)))
  exact ⟨⟨_,hx.toDomain⟩,hx, fun y hy => o y hy⟩

variable (m : Mobile primary p w L) (pos : 0 < M) (large : crude 10 ≺ₖ[haze] M)
include m pos large
theorem fredholm :
    Fredholm h.form h.linA h.linD h.linE h.linS
      {x | Ball primary 0 M (L*M) x} where
  split _ := rfl
  invert x := Subtype.ext (h.DS (dom x))
  left x := Subtype.ext (h.SD (dom x))
  symm x y := h.symmA (dom x) (dom y)
  symm_diag x y := h.symmD (dom x) (dom y)
  exchange x := energy_vs h.sound (dom x) (h.meanE (norm_mean h.sound (dom x)))
  inverse x := energy_vs h.sound (dom x) (h.meanS (norm_mean h.sound (dom x)))
  zero := Ball.zero pos.le (mul_nonneg (le_trans zero_le_one m.large) pos.le)
  mix hx hy t0 t1 := Ball.convex hx hy t0.le t1
  least := h.least pos.le (mul_nonneg (le_trans zero_le_one m.large) pos.le)
  smooth {x} hx := by
    have b : MeanBound primary 0 1 x := (dom x).mean h.sound (by rw [one_pow]; exact hx)
    have d := h.lipS m (h.lipE m (by simpa using b.raise 10 :
      MeanBound primary 10 (crude 10) x)) .rfl
    have l : 0 < L := lt_of_lt_of_le zero_lt_one m.large
    have g : L * crude 10 ≺ₖ[haze] L*M := by kgrow [large,l]
    exact ⟨d.ball large g pos.le (mul_pos l pos).le,
      (h.lipS m d .rfl).ball large g pos.le (mul_pos l pos).le⟩

end Firm

def bigEnough : K := crude 10 * K.logSize

theorem big_pos : 0 < bigEnough :=
  mul_pos (lt_of_lt_of_le zero_lt_one (crude_one _)) K.logSize_pos

theorem big_large : crude 10 ≺ₖ[haze] bigEnough := by
  unfold bigEnough
  kgrow [crude_one 10, haze_logSize]

/-- $L^2$ lower bound. -/
def GapL (primary : Bool) (p : Pairing) (w : States) : Prop :=
  ∀ x, Domain primary x → energy primary p x ≲ₖ[haze] energy primary p (A primary p w x)

namespace Firm
variable (h : Firm primary p w)

theorem gap_iff : h.form.Gap h.linA ↔ GapL primary p w :=
  ⟨fun g _ hx => g ⟨_,hx⟩, fun g x => g x (dom x)⟩

include h

theorem gap (m : Mobile primary p w L)
    (exclude : ∀ x, Domain primary x →
      ∀ e, e ≺ₖ[haze] 1 → A primary p w x = e • x → x = 0) :
    GapL primary p w := by
  rw [← h.gap_iff]
  refine (h.fredholm m big_pos big_large).gap ?_ fun x e t a =>
    Subtype.ext (exclude x (dom x) e t (congrArg Subtype.val a))
  intro x hx d tiny
  have l : 0 < L := lt_of_lt_of_le zero_lt_one m.large
  have k := h.lipS m (h.lipS m (Ball.lipBound hx) .rfl) .rfl
  exact (k.smul d).ball (by kgrow [tiny,big_pos]) (by kgrow [tiny,big_pos,l])
    big_pos.le (mul_pos l big_pos).le
end Firm

theorem Nearby.gap (h : Nearby primary p q w v δ) (tiny : δ ≺ₖ[haze] 1)
    (l : Firm primary p w) (r : Firm primary q v)
    (g : GapL primary p w) : GapL primary q v := by
  rw [←r.gap_iff]
  by_contra bad
  obtain ⟨x,one,ax⟩ := r.form.no_gap bad
  let b := A primary q v x
  change energy primary q x = 1 at one
  change energy primary q b ≺ₖ[haze] 1 at ax
  have bx : MeanBound primary 0 1 x := (dom x).mean r.sound (by rw [one,one_pow])
  have small := h.meanA l r bx
  let N := eNorm primary q b
  have bn : Domain primary b := r.domA (dom x)
  have tn : N ≺ₖ[haze] 1 := by
    have : N^2 ≺ₖ[haze] 1 := by rw [show N^2 = _ from norm_sq r.sound bn]; exact ax
    kgrow [this]
  let M := |N| + |δ|
  have tm : M ≺ₖ[haze] 1 := tn.abs.add tiny.abs
  have am : MeanBound primary 0 M (A primary p w x) := by
    have a := (norm_mean r.sound bn).weaken (L := M) (by unfold M N; kgrow [])
    have d := small.weaken (L := M) (by unfold M; kgrow [])
    simpa only [b, sub_add_cancel] using d.add a
  have xm : MeanBound primary 0 M x :=
    (dom x).mean l.sound ((g x (dom x)).trans (am.energy l.sound))
  have bad1 := xm.energy r.sound
  rw [one] at bad1
  kgrow [tm,bad1]

/-! ## The inverse and its liftability -/

structure Stable (primary : Bool) (p : Pairing) (w : States) : Prop
    extends Firm primary p w where
  mobile : ∃ L, Mobile primary p w L
  gap : GapL primary p w

def solve (primary : Bool) (p : Pairing) (w : States) (b : FieldPin) : FieldPin :=
  Classical.epsilon fun x => Domain primary x ∧ A primary p w x = b

namespace Stable
variable (h : Stable primary p w)
include h

theorem onto (hx : Domain primary x) :
    Domain primary (solve primary p w x) ∧ A primary p w (solve primary p w x) = x := by
  obtain ⟨_,m⟩ := h.mobile
  obtain ⟨y,e⟩ := (h.fredholm m big_pos big_large).onto (h.gap_iff.mpr h.gap) ⟨x,hx⟩
  exact Classical.epsilon_spec (show ∃ z, Domain primary z ∧ A primary p w z = x
    from ⟨y,dom y,congrArg Subtype.val e⟩)

theorem domSolve (hx : Domain primary x) : Domain primary (solve primary p w x) := (h.onto hx).1

theorem right (hx : Domain primary x) : A primary p w (solve primary p w x) = x := (h.onto hx).2

theorem unique (hx : Domain primary x) (hy : Domain primary y)
    (e : A primary p w x = A primary p w y) : x = y :=
  have z : (⟨x-y,hx.sub hy⟩ : ambient primary) = 0 :=
    (h.gap_iff.mpr h.gap).zero (Subtype.ext (by
      change A primary p w (x-y) = 0; rw [A_sub,e,sub_self]))
  sub_eq_zero.mp (congrArg Subtype.val z)

theorem inverse_mean0 (hx : Domain primary x) (l : MeanBound primary 0 M (A primary p w x)) :
    MeanBound primary 0 M x :=
  hx.mean h.sound ((h.gap x hx).trans (l.energy h.sound))

theorem inverse (hx : Domain primary x) (l : TopBound primary j M (A primary p w x)) :
    TopBound primary j M x := by
  induction j with
  | zero =>
      have e := (h.topE (h.inverse_mean0 hx l.mean)).down (k := 0) (by omega)
      have d := l.sub e
      rw [A, add_sub_cancel_right] at d
      rw [←h.SD hx]
      exact h.topS d
  | succ j ih =>
      have d := l.sub (h.topE (ih (l.down (by omega))).mean)
      rw [A, add_sub_cancel_right] at d
      rw [←h.SD hx]
      exact h.topS d

theorem bound (hx : TopBound primary j M x) : TopBound primary j M (solve primary p w x) :=
  h.inverse (h.domSolve hx.toDomain) (by rwa [h.right hx.toDomain])

theorem corrected (hx : Domain primary x) :
    ∃ n, Ball primary 0 (big n) (big n) (S primary p w x - solve primary p w x) := by
  obtain ⟨L,m⟩ := h.mobile
  let y := solve primary p w x
  have hy : Domain primary y := h.domSolve hx
  have eq : S primary p w x - y = S primary p w (E primary p w y) := by
    have e : x = A primary p w y := (h.right hx).symm
    rw [e, A, h.S_add (h.domD hy) (h.domE hy), h.SD hy, add_sub_cancel_left]
  have d := h.lipS m (h.lipE m (hy.top 10).mean) .rfl
  obtain ⟨n,ge⟩ := exists_big ((1+|size primary 10 y| + |L*size primary 10 y|) * K.logSize)
  have pos : 0 ≤ big n := (mon_pos _).le
  refine ⟨n,?_⟩
  rw [eq]
  exact d.ball (by kgrow [ge,haze_logSize,K.logSize_pos])
    (by kgrow [ge,haze_logSize,K.logSize_pos]) pos pos

end Stable

theorem size_zero (primary : Bool) (j : ℕ) : size primary j 0 = 0 := by
  simpa [kbound_zero_iff] using (TopBound.zero (primary := primary) (j := j) (M := 0)).size

/-- Bundle the liftability consequences of a trial space searching for fields. -/
theorem trial_fields {U V : Type} [Reps U V] {T : ℕ → Set U} {err : α → U → K}
    (t : Trials s T err) {x : α → FieldPin} (g : α → U → FieldPin)
    (hx : ∀ a ∈ s, Domain primary (x a))
    (hg : ∀ n, DomainOn primary (Function.uncurry g) (s ×ˢ T n))
    (close : ∀ a ∈ s, ∀ n, ∀ u ∈ T n, TopBound primary 2 (err a u) (g a u - x a)) :
    DomainOn primary x s := by
  refine ⟨hx, fun i hi => ?_, ?_⟩
  · apply t.fst.orbital (fun z u => (g z.1 u).1 i z.2)
        (fun _ hz => (hx _ hz.1).cov.band hi _)
    · intro n
      oclear [(hg n).cov i hi]
    · exact fun z hz n u hu => ((close _ hz.1 n u hu).caps.at_angle hi z.2).bound
  · apply LiftsOn.pi
    intro k
    exact t.scalar (fun a u => (g a u).2 k)
      (fun n => by oclear [(hg n).lifts])
      (fun a ha n u hu => (close a ha n u hu).pin.at_index k)

theorem Patch.domSolve {p : α → Pairing} {w : α → States} {x : α → FieldPin}
    (h : Patch primary p w s) (st : ∀ a ∈ s, Stable primary (p a) (w a))
    (hx : DomainOn primary x s) :
    DomainOn primary (fun a => solve primary (p a) (w a) (x a)) s := by
  let T (n : ℕ) := trialSet 0 (big n) (big n)
  let g (a : α) (z : Trial) := S primary (p a) (w a) (x a) - trial primary z
  let err (a : α) (z : Trial) := size primary 2 (A primary (p a) (w a) (g a z) - x a)
  have hg (n) : DomainOn primary (Function.uncurry g) (s ×ˢ T n) :=
    (h.domS hx).fst.sub ((trial_dom ..).comp (by oclear) (fun _ hz => hz.2))
  have t : Trials s T err := by
    refine ⟨fun _ => compact_trial .., fun n => ((h.fst.domA (hg n)).sub hx.fst).size 2, ?_⟩
    intro a ha
    obtain ⟨n,b⟩ := (st a ha).corrected (hx.dom a ha)
    obtain ⟨z,m,e⟩ := b.from_trial
    refine ⟨n,z,m,?_⟩
    unfold err g
    rw [e, sub_sub_cancel, (st a ha).right (hx.dom a ha), sub_self, size_zero]
  refine trial_fields t g (fun a ha => (st a ha).domSolve (hx.dom a ha)) hg ?_
  intro a ha n z hz
  have d : Domain primary (g a z) := (hg n).dom (a,z) ⟨ha,hz⟩
  apply (st a ha).inverse (d.sub ((st a ha).domSolve (hx.dom a ha)))
  rw [A_sub, (st a ha).right (hx.dom a ha)]
  exact (((h.firm a ha).domA d).sub (hx.dom a ha)).top 2

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Flow
