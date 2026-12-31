module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.HartScale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Basic

/-!
# Transverse Hartree algebra

Reflecting proof, ADS §hmem. Algebra and liftability for the pairing problem.

* Coordinate parity on the orbital space.
* Orthogonality, including for pinned columns.
* Potential: trilinearity with conjugation, regularity, symmetries;
  crossing identity for the exchanges in the linearized system.

See also `Scale` for the pin operators and mirrors, and `Util` for the
`Clear` predicate (joint liftability with fixed bandwidth).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped OClear

open Pack ZoomCalc
open scoped ComplexConjugate

variable [Zoom]

section
/-! ## Centered orbitals -/

variable {i : Species} {u v : Orbital}

theorem centered_iff :
    Centered i u ↔ ∀ j : Fin 2, mirror j u = i.axisParity j • u := by
  constructor
  · intro h j
    funext y
    fin_cases j <;> simp [mirror_apply, axis0, axis1, (h y).1, (h y).2]
  · intro h y
    constructor
    · simpa [mirror_apply, axis0] using congrFun (h 0) y
    · simpa [mirror_apply, axis1] using congrFun (h 1) y

theorem Centered.mirror_eq (h : Centered i u) : ∀ j, mirror j u = i.axisParity j • u :=
  centered_iff.mp h

namespace Centered

theorem mirror0 (h : Centered i u) : mirror 0 u = u := by simpa using h.mirror_eq 0
theorem mirror1 (h : Centered i u) : mirror 1 u = i.parity • u := h.mirror_eq 1

theorem zero : Centered i 0 := centered_iff.mpr fun _ => by simp

theorem add (h : Centered i u) (k : Centered i v) : Centered i (u + v) :=
  centered_iff.mpr fun _ => by rw [mirror_add, h.mirror_eq, k.mirror_eq, smul_add]

theorem sub (h : Centered i u) (k : Centered i v) : Centered i (u - v) :=
  centered_iff.mpr fun _ => by rw [mirror_sub, h.mirror_eq, k.mirror_eq, smul_sub]

theorem neg (h : Centered i u) : Centered i (-u) :=
  centered_iff.mpr fun _ => by rw [mirror_neg, h.mirror_eq, smul_neg]

theorem smul (h : Centered i u) (c : K) : Centered i (c • u) :=
  centered_iff.mpr fun _ => by rw [mirror_smul, h.mirror_eq, smul_comm]

theorem csmul (h : Centered i u) (c : KC) : Centered i (c • u) :=
  centered_iff.mpr fun _ => by rw [mirror_csmul, h.mirror_eq, smul_comm]

theorem star (h : Centered i u) : Centered i (star u) := by
  intro y
  change conj (u _) = _ ∧ conj (u _) = _
  rw [(h y).1, (h y).2, kc_conj_smul]
  exact ⟨rfl,rfl⟩

end Centered

section
variable (u v) (r : K)

theorem proj_zero : kProj r (0 : Orbital) = 0 := map_zero (galMap r)
theorem proj_add : kProj r (u+v) = kProj r u + kProj r v := map_add (galMap r) u v
theorem proj_sub : kProj r (u-v) = kProj r u - kProj r v := map_sub (galMap r) u v
theorem proj_smul (c : K) : kProj r (c • u) = c • kProj r u := (galMap r).map_smul_of_tower c u
theorem proj_csmul (c : KC) : kProj r (c • u) = c • kProj r u := map_smul (galMap r) c u
end

namespace Centered

theorem proj [GalTheory] (h : Centered i u) (hu : SoftZ u) (r : K) :
    Centered i (kProj r u) :=
  centered_iff.mpr fun _ => by rw [← proj_mirror _ hu, h.mirror_eq, proj_smul]

theorem sum {ι : Type} {s : Finset ι} {w : ι → Orbital}
    (h : ∀ j ∈ s, Centered i (w j)) :
    Centered i (∑ j ∈ s, w j) :=
  centered_iff.mpr fun k => by
    rw [mirror_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j hj => (h j hj).mirror_eq k

theorem perp (h : Centered i u) (k : Centered i v) : Centered i (perp u v) :=
  k.sub (h.csmul _)

section
variable [IntegrationTheory] [LinChangeTheory]

theorem kip_zero (h : Centered i u) (hu : SoftZ u) (hv : SoftZ v)
    {j : Fin 2} (odd : mirror j v = -(i.axisParity j • v)) :
    kip2 u v = 0 := by
  have q := kip2_mirror j hu hv
  rw [h.mirror_eq, odd, kip2_neg_right, kip2_real_left,
    kip2_real_right, smul_smul, Species.axisParity_mul, one_smul] at q
  exact neg_eq_self.mp q

variable [ModeTheory] [ArcTheory]

theorem kip_pin (h : Centered i u) (k : Centered i v) (hu : SoftZ u)
    (hv : SoftZ v) (p : Pairing) (ψ : K) (m : Fin 4) :
    kip2 u (p.pin ψ m v) = 0 := by
  unfold Pairing.pin
  apply h.kip_zero hu (soft_pinLead _ _ _ _ _ hv) (j := pinAxis m)
  rw [mirror_pinLead _ _ _ _ _ _ hv, k.mirror_eq, pinLead_smul _ _ _ _ _ hv]
  simp [axisSign]

theorem kip_pinOp (h : Centered i u) (k : Centered i v) (hu : SoftZ u)
    (hv : SoftZ v) (p : Pairing) (ψ : K) (g : Pin) :
    kip2 u (p.pinOp i ψ g v) = 0 := by
  unfold Pairing.pinOp
  split
  · simp only [kip2_sum_right, kip2_real_right, h.kip_pin k hu hv, smul_zero, Finset.sum_const_zero]
  · exact kip2_zero_right _

end
end Centered

/-! ## Perpendicular projections -/

theorem kip_perp (u v w : Orbital) :
    kip2 v (perp u w) = kip2 (perp u v) w := by
  rw [perp, perp, kip2_sub_left, kip2_sub_right, kip2_smul_left, kip2_smul_right,
    kip2_conj_symm, mul_comm]

theorem perp_of (h : kip2 u v = 0) : perp u v = v := by
  rw [perp, h, zero_smul, sub_zero]

theorem kip_perp_zero (h : kip2 u u = 1) (v : Orbital) : kip2 u (perp u v) = 0 := by
  rw [perp, kip2_sub_right, kip2_smul_right, h, mul_one, sub_self]

theorem perp_perp (h : kip2 u u = 1) (v : Orbital) : perp u (perp u v) = perp u v :=
  perp_of (kip_perp_zero h v)

theorem perp_self (h : kip2 u u = 1) : perp u u = 0 := by
  rw [perp, h, one_smul, sub_self]

section
variable (u v) (w : Orbital)

theorem perp_zero : perp u 0 = 0 := perp_of (kip2_zero_right _)
theorem perp_add : perp u (v+w) = perp u v + perp u w := by
  rw [perp, kip2_add_right, add_smul, add_sub_add_comm]; rfl
theorem perp_sub : perp u (v-w) = perp u v - perp u w := by
  rw [perp, kip2_sub_right, sub_smul, sub_sub_sub_comm]; rfl
theorem perp_smul (c : K) : perp u (c • v) = c • perp u v := by
  rw [perp, kip2_real_right, smul_assoc, perp, smul_sub]
theorem perp_csmul (c : KC) : perp u (c • v) = c • perp u v := by
  rw [perp, kip2_smul_right, mul_smul, perp, smul_sub]

theorem perp_phase {z : KC} (hz : conj z * z = 1) :
    perp (z • u) v = perp u v := by
  rw [perp, kip2_smul_left, smul_smul, mul_right_comm, hz, one_mul]; rfl

end

theorem proj_perp [ModeTheory] {r : K} (hu : Gal r u) (hv : SoftZ v) :
    kProj r (perp u v) = perp u (kProj r v) := by
  rw [perp, proj_sub, proj_csmul, perp, kip2_kProj r hu.soft hv, hu.proj]

theorem mirror_perp [IntegrationTheory] [LinChangeTheory]
    (hu : SoftZ u) (hv : SoftZ v) (j : Fin 2) :
    mirror j (perp u v) = perp (mirror j u) (mirror j v) := by
  rw [perp, mirror_sub, mirror_csmul, perp, kip2_mirror _ hu hv]

variable {α A : Type} [Reps α A] {S : Set α} {r q : ℝ}

@[oclear] theorem clear_perp [KIPTheory] {w v : α → Orbital}
    (h : ClearOn r w S) (k : ClearOn r v S) :
    ClearOn r (fun x => perp (w x) (v x)) S := by
  unfold perp
  oclear

theorem gal_perp {M : K} (h : Gal M u) (k : Gal M v) :
    Gal M (perp u v) := k.sub (h.smul _)

theorem soft_perp (hu : SoftZ u) (hv : SoftZ v) :
    SoftZ (perp u v) := hv.sub (o_csmul _ hu)

end

/-! ## From a single species; trilinearity -/

namespace Pairing

variable (p : Pairing) (primary : Bool)

section
variable (j : Species) (w v w' v' : Pattern KC) (s ψ : K) (u u' : Orbital)

/-- Integrand in the crossing formula.
`s` is receiving width, `t` longitude difference, `φ` source longitude. -/
def ray (s t φ : K) (u : Orbital) : Orbital :=
  ((1-K.cos t) * p.m j φ) • logTrapβ [] s (p.width j φ)
    (-j.σ * t/2) (w φ) (v φ) u

theorem fromOne_eq :
    p.fromOne j w v s ψ u = oint circleZ fun t => p.ray j w v s t (ψ-t) u := rfl

theorem fromOne_add_w :
    p.fromOne j (w+w') v s ψ u =
      p.fromOne j w v s ψ u + p.fromOne j w' v s ψ u := by
  simp only [fromOne_eq, ray, Pi.add_apply, logTrapβ_add_w, smul_add, oint_add]

theorem fromOne_smul_w (c : K) :
    p.fromOne j (c • w) v s ψ u =
      c • p.fromOne j w v s ψ u := by
  rw [fromOne_eq, fromOne_eq, ← oint_smul]
  refine oint_congr fun _ _ => ?_
  rw [ray, ray, Pi.smul_apply, logTrapβ_smulK_w, smul_comm]

theorem fromOne_csmul_w (c : KC) :
    p.fromOne j (c • w) v s ψ u =
      c • p.fromOne j w v s ψ u := by
  rw [fromOne_eq, fromOne_eq, ← oint_csmul]
  refine oint_congr fun _ _ => ?_
  rw [ray, ray, Pi.smul_apply, logTrapβ_smul_w, smul_comm]

theorem fromOne_sub_w :
    p.fromOne j (w-w') v s ψ u =
      p.fromOne j w v s ψ u - p.fromOne j w' v s ψ u := by
  rw [eq_sub_iff_add_eq, ← fromOne_add_w, sub_add_cancel]

theorem fromOne_zero_w :
    p.fromOne j 0 v s ψ u =
      0 := by
  rw [← zero_smul K (0 : Pattern KC), fromOne_smul_w, zero_smul]

theorem fromOne_add_v :
    p.fromOne j w (v+v') s ψ u =
      p.fromOne j w v s ψ u + p.fromOne j w v' s ψ u := by
  simp only [fromOne_eq, ray, Pi.add_apply, logTrapβ_add_v, smul_add, oint_add]

theorem fromOne_smul_v (c : K) :
    p.fromOne j w (c • v) s ψ u =
      c • p.fromOne j w v s ψ u := by
  rw [fromOne_eq, fromOne_eq, ← oint_smul]
  refine oint_congr fun _ _ => ?_
  rw [ray, ray, Pi.smul_apply, logTrapβ_smulK_v, smul_comm]

theorem fromOne_csmul_v (c : KC) :
    p.fromOne j w (c • v) s ψ u =
      conj c • p.fromOne j w v s ψ u := by
  rw [fromOne_eq, fromOne_eq, ← oint_csmul]
  refine oint_congr fun _ _ => ?_
  rw [ray, ray, Pi.smul_apply, logTrapβ_smul_v, smul_comm]

theorem fromOne_sub_v :
    p.fromOne j w (v-v') s ψ u =
      p.fromOne j w v s ψ u - p.fromOne j w v' s ψ u := by
  rw [eq_sub_iff_add_eq, ← fromOne_add_v, sub_add_cancel]

theorem fromOne_zero_v :
    p.fromOne j w 0 s ψ u =
      0 := by
  rw [← zero_smul K (0 : Pattern KC), fromOne_smul_v, zero_smul]

theorem fromOne_add_u :
    p.fromOne j w v s ψ (u+u') =
      p.fromOne j w v s ψ u + p.fromOne j w v s ψ u' := by
  simp only [fromOne_eq, ray, logTrapβ_add_u, smul_add, oint_add]

theorem fromOne_smul_u (c : K) :
    p.fromOne j w v s ψ (c • u) =
      c • p.fromOne j w v s ψ u := by
  rw [fromOne_eq, fromOne_eq, ← oint_smul]
  refine oint_congr fun _ _ => ?_
  rw [ray, ray, logTrapβ_smulK_u, smul_comm]

theorem fromOne_csmul_u (c : KC) :
    p.fromOne j w v s ψ (c • u) =
      c • p.fromOne j w v s ψ u := by
  rw [fromOne_eq, fromOne_eq, ← oint_csmul]
  refine oint_congr fun _ _ => ?_
  rw [ray, ray, logTrapβ_smul_u, smul_comm]

theorem fromOne_sub_u :
    p.fromOne j w v s ψ (u-u') =
      p.fromOne j w v s ψ u - p.fromOne j w v s ψ u' := by
  rw [eq_sub_iff_add_eq, ← fromOne_add_u, sub_add_cancel]

theorem fromOne_zero_u :
    p.fromOne j w v s ψ 0 =
      0 := by
  rw [← zero_smul K (0 : Orbital), fromOne_smul_u, zero_smul, zero_smul]

end

section
variable (w v w' v' : States) (b : Bool) (s ψ : K) (u u' : Orbital)

theorem potential_add_w :
    p.potential primary (w+w') v b s ψ u =
      p.potential primary w v b s ψ u + p.potential primary w' v b s ψ u := by
  simp only [potential, Pi.add_apply, fromOne_add_w, Finset.sum_add_distrib]

theorem potential_smul_w (c : K) :
    p.potential primary (c • w) v b s ψ u =
      c • p.potential primary w v b s ψ u := by
  simp only [potential, Pi.smul_apply, fromOne_smul_w, Finset.smul_sum]

theorem potential_csmul_w (c : KC) :
    p.potential primary (c • w) v b s ψ u =
      c • p.potential primary w v b s ψ u := by
  simp only [potential, Pi.smul_apply, fromOne_csmul_w, Finset.smul_sum]

theorem potential_sub_w :
    p.potential primary (w-w') v b s ψ u =
      p.potential primary w v b s ψ u - p.potential primary w' v b s ψ u := by
  rw [eq_sub_iff_add_eq, ← potential_add_w, sub_add_cancel]

theorem potential_zero_w :
    p.potential primary 0 v b s ψ u =
      0 := by
  rw [← zero_smul K (0 : States), potential_smul_w, zero_smul]

theorem potential_add_v :
    p.potential primary w (v+v') b s ψ u =
      p.potential primary w v b s ψ u + p.potential primary w v' b s ψ u := by
  simp only [potential, Pi.add_apply, fromOne_add_v, Finset.sum_add_distrib]

theorem potential_smul_v (c : K) :
    p.potential primary w (c • v) b s ψ u =
      c • p.potential primary w v b s ψ u := by
  simp only [potential, Pi.smul_apply, fromOne_smul_v, Finset.smul_sum]

theorem potential_csmul_v (c : KC) :
    p.potential primary w (c • v) b s ψ u =
      conj c • p.potential primary w v b s ψ u := by
  simp only [potential, Pi.smul_apply, fromOne_csmul_v, Finset.smul_sum]

theorem potential_sub_v :
    p.potential primary w (v-v') b s ψ u =
      p.potential primary w v b s ψ u - p.potential primary w v' b s ψ u := by
  rw [eq_sub_iff_add_eq, ← potential_add_v, sub_add_cancel]

theorem potential_zero_v :
    p.potential primary w 0 b s ψ u =
      0 := by
  rw [← zero_smul K (0 : States), potential_smul_v, zero_smul]

theorem potential_add_u :
    p.potential primary w v b s ψ (u+u') =
      p.potential primary w v b s ψ u + p.potential primary w v b s ψ u' := by
  simp only [potential, fromOne_add_u, Finset.sum_add_distrib]

theorem potential_smul_u (c : K) :
    p.potential primary w v b s ψ (c • u) =
      c • p.potential primary w v b s ψ u := by
  simp only [potential, fromOne_smul_u, Finset.smul_sum]

theorem potential_csmul_u (c : KC) :
    p.potential primary w v b s ψ (c • u) =
      c • p.potential primary w v b s ψ u := by
  simp only [potential, fromOne_csmul_u, Finset.smul_sum]

theorem potential_sub_u :
    p.potential primary w v b s ψ (u-u') =
      p.potential primary w v b s ψ u - p.potential primary w v b s ψ u' := by
  rw [eq_sub_iff_add_eq, ← potential_add_u, sub_add_cancel]

theorem potential_zero_u :
    p.potential primary w v b s ψ 0 =
      0 := by
  rw [← zero_smul K (0 : Orbital), potential_smul_u, zero_smul, zero_smul]

theorem potential_phase
    (a d : Species → K → KC)
    (h : ∀ j ∈ active primary, ∀ φ, a j φ * conj (d j φ) = 1)
    (hw : ∀ j ∈ active primary, ∀ φ, w' j φ = a j φ • w j φ)
    (hv : ∀ j ∈ active primary, ∀ φ, v' j φ = d j φ • v j φ) :
    p.potential primary w' v' b s ψ u = p.potential primary w v b s ψ u := by
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj := (Finset.mem_filter.mp hj).1
  rw [fromOne_eq, fromOne_eq]
  refine oint_congr fun t _ => ?_
  rw [ray, ray, hw j hj, hv j hj, logTrapβ_smul_w, logTrapβ_smul_v,
    smul_smul, h j hj, one_smul]

theorem potential_sign (a : Species → K)
    (h : ∀ j ∈ active primary, a j * a j = 1)
    (hw : ∀ j ∈ active primary, ∀ φ, w' j φ = a j • w j φ)
    (hv : ∀ j ∈ active primary, ∀ φ, v' j φ = a j • v j φ) :
    p.potential primary w' v' b s ψ u = p.potential primary w v b s ψ u :=
  p.potential_phase _ _ _ _ _ _ _ _ _ (fun j _ => a j) (fun j _ => a j)
    (fun j hj _ => by rw [KC.conj_ofK, ← KC.ofK_mul, h j hj, KC.ofK_one])
    (fun j hj φ => by rw [hw j hj, oc_ofK_smul])
    (fun j hj φ => by rw [hv j hj, oc_ofK_smul])

variable {primary w v w' v'}

theorem potential_at_congr {q : Pairing} {θ : K}
    (hm : ∀ j ∈ active primary, ∀ t, p.m j (ψ - t) = q.m j (θ - t))
    (hf : ∀ j ∈ active primary, ∀ t, p.width j (ψ - t) = q.width j (θ - t))
    (hw : ∀ j ∈ active primary, ∀ t, w j (ψ - t) = w' j (θ - t))
    (hv : ∀ j ∈ active primary, ∀ t, v j (ψ - t) = v' j (θ - t)) :
    p.potential primary w v b s ψ u = q.potential primary w' v' b s θ u := by
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj := (Finset.mem_filter.mp hj).1
  rw [fromOne_eq, fromOne_eq]
  refine oint_congr fun t _ => ?_
  rw [ray, ray, hm j hj, hf j hj, hw j hj, hv j hj]

theorem potential_congr
    (hw : ∀ j ∈ active primary, w j = w' j)
    (hv : ∀ j ∈ active primary, v j = v' j) :
    p.potential primary w v b s ψ u = p.potential primary w' v' b s ψ u := by
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj := (Finset.mem_filter.mp hj).1
  rw [hw j hj, hv j hj]

end

end Pairing

/-! ## Orbital families -/

variable {α A : Type} [Reps α A] {primary : Bool} {r q : ℝ}

/-- All active species jointly clear (liftably parameterized, uniformly band-limited). -/
def CoveredOn (primary : Bool) (r : ℝ) (u : α → States) (S : Set α) : Prop :=
  ∀ i ∈ active primary, ClearOn r (fun a : α × K => u a.1 i a.2) (S ×ˢ Set.univ)

def Covered (primary : Bool) (r : ℝ) (u : States) : Prop :=
  ∀ i ∈ active primary, Clear r (u i)

variable {u v : States} {S : Set α}

theorem Covered.all (h : Covered primary r u) : ∀ i ∈ active primary, Clear r (u i) := h

theorem Covered.widen (h : Covered primary r u) (l : r ≤ q) : Covered primary q u :=
  fun i hi => (h i hi).widen l

theorem Covered.band (h : Covered primary r u) {i} (hi : i ∈ active primary) (ψ) :
    Band r (u i ψ) := (h i hi).band ψ trivial

theorem Covered.soft (h : Covered primary r u) {i} (hi : i ∈ active primary) (ψ) :
    SoftZ (u i ψ) := ⟨_, h.band hi ψ⟩

theorem Covered.const (h : Covered primary r u) :
    CoveredOn primary r (fun _ => u) S :=
  fun _ _ => by oclear [h.all]

namespace CoveredOn
variable {w z : α → States}

theorem all (h : CoveredOn primary r w S) :
    ∀ i ∈ active primary, ClearOn r (fun a : α × K => w a.1 i a.2) (S ×ˢ Set.univ) := h

theorem widen (h : CoveredOn primary r w S) (l : r ≤ q) : CoveredOn primary q w S :=
  fun i hi => (h i hi).widen l

theorem covered (h : CoveredOn primary r w S) {x : α} (hx : x ∈ S) :
    Covered primary r (w x) :=
  fun _ _ => by oclear [h.all]

theorem comp {β B : Type} [Reps β B] {T : Set β} {f : β → α}
    (h : CoveredOn primary r w S) (l : LiftsOn f T) (m : Set.MapsTo f T S) :
    CoveredOn primary r (fun x => w (f x)) T :=
  fun _ _ => by oclear [h.all, fun x hx => m (x := x) hx]

end CoveredOn

theorem ActiveWave.covered (h : ActiveWave primary r u) : Covered primary r u :=
  fun i hi => ⟨(h.lifts i hi).mono (Set.subset_univ _), fun ψ _ => h.band i hi ψ⟩

theorem ActiveWave.half_mirror (h : ActiveWave primary r u)
    {i} (hi : i ∈ active primary) (ψ) :
    u i (ψ + K.pi) = i.parity • mirror 1 (u i ψ) :=
  funext fun y => by rw [Pi.smul_apply, mirror_apply, axis1, h.half i hi]

/-! ## Parameterized pairings -/

namespace Pairing

theorem Joint.comp {p : α → Pairing} {β B : Type} [Reps β B] {T : Set β} {g : β → α}
    (h : Joint p S primary) (l : LiftsOn g T) (m : Set.MapsTo g T S) :
    Joint (fun x => p (g x)) T primary where
  radius := h.radius.comp l m
  freq _ _ := by oclear [h.freq, fun x hx => m (x := x) hx]
  mass _ _ := by oclear [h.mass, fun x hx => m (x := x) hx]

theorem Joint.D {p : α → Pairing} (h : Joint p S primary)
    (i) (hi : i ∈ present primary) :
    LiftsOn (fun z : α × K => (p z.1).D i z.2) (S ×ˢ Set.univ) := by
  unfold Pairing.D
  oclear [h.freq, h.radius]

theorem Sound.joint {p : Pairing} (h : p.Sound primary) :
    Joint (fun _ => p) S primary where
  radius := .const _
  freq _ hi := by oclear [(h.freq hi).lifts]
  mass _ hi := by oclear [(h.mass hi).lifts]

theorem clear_trap_cross [QuadTheory]
    {w z a : α → Orbital} {s t θ : α → K}
    (hw : ClearOn r w S) (hz : ClearOn r z S) (ha : ClearOn q a S)
    (ls : LiftsOn s S) (lt : LiftsOn t S) (lθ : LiftsOn θ S)
    (hr : 0 ≤ r) (hq : 0 ≤ q)
    (ns : ∀ x ∈ S, s x ≠ 0) (nt : ∀ x ∈ S, t x ≠ 0)
    (ratio : ∀ x ∈ S, Price (r - q) (s x / t x))
    (d : List TrapD) :
    ClearOn q (fun x => logTrapβ d (s x) (t x) (θ x) (w x) (z x) (a x)) S where
  lifts := liftsOn_logTrapβ hw.lifts hz.lifts ha.lifts ls lt lθ
    (hw.widen (le_max_left r q)).band (hz.widen (le_max_left r q)).band
    (ha.widen (le_max_right r q)).band ns nt ratio d
  band _ hx := band_logTrapβ (hw.band _ hx) (hz.band _ hx) (ha.band _ hx)
    hr hq (ns _ hx) (nt _ hx) (ratio _ hx) _ _

section
variable {p : α → Pairing}
    (h : Joint p S primary) (ok : ∀ x ∈ S, (p x).Sound primary)
include h ok

theorem Joint.width (i) (hi : i ∈ present primary) :
    LiftsOn (fun z : α × K => (p z.1).width i z.2) (S ×ˢ Set.univ) := by
  unfold Pairing.width
  oclear [h.D, h.radius]
  exact ((ok _ (by rename_i hz; exact hz.1)).D_pos hi _).ne'

theorem Joint.pin [ModeTheory] {ψ : α → K} {w : α → Orbital}
    (l : LiftsOn ψ S) (hw : ClearOn r w S) (k) :
    ClearOn r (fun x => (p x).pin (ψ x) k (w x)) S := by
  have hi := present_of_active (narrow_active primary)
  unfold Pairing.pin
  oclear [h.D, h.radius]
  rename_i hx
  exact ((ok _ hx).D_pos hi _).ne'

theorem Joint.pinOp [ModeTheory] {ψ : α → K} {w : α → Orbital} {g : α → Pin}
    (l : LiftsOn ψ S) (hw : ClearOn r w S) (lg : LiftsOn g S) (i) :
    ClearOn r (fun x => (p x).pinOp i (ψ x) (g x) (w x)) S := by
  unfold Pairing.pinOp
  oclear [h.pin ok l hw]

variable [QuadTheory] {s ψ : α → K} {a : α → Orbital}

theorem Joint.ray {t φ : α → K} {j} {w z : α → Pattern KC}
    (hj : j ∈ active primary)
    (hr : 0 ≤ r) (hq : 0 ≤ q)
    (hw : ClearOn r (fun x => w x (φ x)) S) (hz : ClearOn r (fun x => z x (φ x)) S)
    (ha : ClearOn q a S)
    (ls : LiftsOn s S) (lt : LiftsOn t S) (lf : LiftsOn φ S)
    (ns : ∀ x ∈ S, s x ≠ 0) (ps : ∀ x ∈ S, Price (r-q) (s x)) :
    ClearOn q (fun x => (p x).ray j (w x) (z x) (s x) (t x) (φ x) (a x)) S := by
  unfold Pairing.ray
  apply ClearOn.smul (by oclear [h.mass])
  have hi := present_of_active hj
  refine clear_trap_cross hw hz ha ls (by oclear [h.width ok])
    (by oclear [two_ne_zero (α := K)]) hr hq ns (fun _ hx => ((ok _ hx).width_pos hi _).ne') ?_ _
  intro x hx
  simpa using (ps x hx).div ((ok x hx).width_exact hj (φ x)).low

variable [IntegrationTheory] [GenericTheory]

theorem Joint.fromOne {j} {w z : α → Pattern KC}
    (hj : j ∈ active primary)
    (hr : 0 ≤ r) (hq : 0 ≤ q)
    (hw : ClearOn r (Function.uncurry w) (S ×ˢ Set.univ))
    (hz : ClearOn r (Function.uncurry z) (S ×ˢ Set.univ))
    (ha : ClearOn q a S)
    (ls : LiftsOn s S) (lf : LiftsOn ψ S)
    (ns : ∀ x ∈ S, s x ≠ 0) (ps : ∀ x ∈ S, Price (r-q) (s x)) :
    ClearOn q (fun x => (p x).fromOne j (w x) (z x) (s x) (ψ x) (a x)) S := by
  simp_rw [fromOne_eq]
  apply ClearOn.integral
  refine (h.comp LiftsOn.id.fst (fun _ hx => hx.1)).ray
    (fun _ hx => ok _ hx.1) hj hr hq ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> oclear

theorem Joint.potential {w z : α → States}
    (hr : 0 ≤ r) (hq : 0 ≤ q)
    (hw : CoveredOn primary r w S) (hz : CoveredOn primary r z S)
    (ha : ClearOn q a S)
    (ls : LiftsOn s S) (lf : LiftsOn ψ S)
    (ns : ∀ x ∈ S, s x ≠ 0) (ps : ∀ x ∈ S, Price (r-q) (s x))
    (b : Bool) :
    ClearOn q (fun x => (p x).potential primary (w x) (z x) b (s x) (ψ x) (a x)) S := by
  refine ClearOn.sum fun j hj => ?_
  have hj := (Finset.mem_filter.mp hj).1
  exact h.fromOne ok hj hr hq (hw j hj) (hz j hj) ha ls lf ns ps

variable {i : Species} {w z : α → States}

theorem Joint.potential_at (hi : i ∈ present primary)
    (hr : 0 ≤ r)
    (hw : CoveredOn primary r w S) (hz : CoveredOn primary r z S)
    (ha : ClearOn r a S) (lf : LiftsOn ψ S) :
    ClearOn r (fun x =>
      (p x).potential primary (w x) (z x) i.side ((p x).width i (ψ x)) (ψ x) (a x)) S :=
  h.potential ok hr hr hw hz ha (by oclear [h.width ok]) lf
    (fun _ hx => ((ok _ hx).width_pos hi _).ne')
    (fun x hx => by simpa using (ok x hx).width_price hi (ψ x)) _

theorem Joint.op (hi : i ∈ present primary)
    (hr : 0 ≤ r) (hw : CoveredOn primary r w S)
    (ha : ClearOn r a S) (lf : LiftsOn ψ S) :
    ClearOn r (fun x => (p x).op primary (w x) i (ψ x) (a x)) S :=
  h.potential_at ok hi hr hw hw ha lf

theorem Joint.exchange (hi : i ∈ active primary)
    (hr : 0 ≤ r) (hw : CoveredOn primary r w S) (hz : CoveredOn primary r z S)
    (lf : LiftsOn ψ S) :
    ClearOn r (fun x => (p x).exchange primary (w x) (z x) i (ψ x)) S :=
  (h.potential_at ok (present_of_active hi) hr hz hw (by oclear [hw.all]) lf).add
    (h.potential_at ok (present_of_active hi) hr hw hz (by oclear [hw.all]) lf)

variable [KIPTheory]

theorem Joint.cost (hi : i ∈ present primary)
    (hr : 0 ≤ r) (hw : CoveredOn primary r w S)
    (ha : ClearOn r (fun x => w x i (ψ x)) S) (lf : LiftsOn ψ S) :
    LiftsOn (fun x => (p x).cost primary (w x) i (ψ x)) S :=
  (ha.ip (h.op ok hi hr hw ha lf)).re

theorem Joint.diagonal (hi : i ∈ present primary)
    (hr : 0 ≤ r) (hw : CoveredOn primary r w S)
    (ha : ClearOn r a S)
    (hw' : ClearOn r (fun x => w x i (ψ x)) S) (lf : LiftsOn ψ S) :
    ClearOn r (fun x => (p x).diagonal primary (w x) i (ψ x) (a x)) S :=
  (h.op ok hi hr hw ha lf).sub (ha.smul (h.cost ok hi hr hw hw' lf))

end

variable [QuadTheory]

namespace Sound

variable {p : Pairing} {s : K} {i j : Species}
    (h : p.Sound primary)
    {w z : Pattern KC} {q' : ℝ} {a d : Orbital}
include h

theorem clear_ray (hj : j ∈ active primary)
    (hr : 0 ≤ r) (hq : 0 ≤ q)
    (hw : Clear r w) (hz : Clear r z) (ha : Band q a)
    (ns : s ≠ 0) (ps : Price (r-q) s) (ψ) :
    Clear q (fun t => p.ray j w z s t (ψ-t) a) := by
  refine h.joint.ray (fun _ _ => h) hj hr hq ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> oclear

theorem clear_ray_soft (hj : j ∈ active primary)
    (hw : Clear r w) (hz : Clear q z) (ha : SoftZ a) (ns : s ≠ 0) (ψ) :
    ∃ Q, Clear Q (fun t => p.ray j w z s t (ψ-t) a) := by
  obtain ⟨r',ha⟩ := ha
  obtain ⟨t,ps⟩ := PriceFinite.exists_price s
  let R := max 0 (max r q)
  let Q := max (max 0 r') (R-t)
  have l : r' ≤ Q := le_sup_of_le_left le_sup_right
  have l' : R-Q ≤ t := sub_le_comm.mp le_sup_right
  exact ⟨Q,h.clear_ray hj (r := R) le_sup_left (le_sup_of_le_left le_sup_left)
    (hw.widen (le_sup_of_le_right le_sup_left)) (hz.widen (le_sup_of_le_right le_sup_right))
    (ha.mono l l) ns (ps.mono l') ψ⟩

section regularity
variable [IntegrationTheory] [GenericTheory]

theorem band_fromOne (hj : j ∈ active primary)
    (hr : 0 ≤ r) (hq : 0 ≤ q)
    (hw : Clear r w) (hz : Clear r z) (ha : Band q a)
    (ns : s ≠ 0) (ps : Price (r-q) s) (ψ) :
    Band q (p.fromOne j w z s ψ a) :=
  ((h.clear_ray hj hr hq hw hz ha ns ps ψ).mono (Set.subset_univ _)).band_oint

theorem soft_fromOne (hj : j ∈ active primary)
    (hw : Clear r w) (hz : Clear q z) (ha : SoftZ a) (ns : s ≠ 0) (ψ) :
    SoftZ (p.fromOne j w z s ψ a) := by
  obtain ⟨_,k⟩ := h.clear_ray_soft hj hw hz ha ns ψ
  exact ⟨_, (k.mono (Set.subset_univ _)).band_oint⟩

theorem clear_potential
    (hr : 0 ≤ r) (hq : 0 ≤ q)
    (hu : Covered primary r u) (hv : Covered primary r v)
    {s ψ : α → K} {w : α → Orbital}
    (hw : ClearOn q w S) (ls : LiftsOn s S) (lf : LiftsOn ψ S)
    (ns : ∀ x ∈ S, s x ≠ 0) (ps : ∀ x ∈ S, Price (r-q) (s x))
    (b : Bool) :
    ClearOn q (fun x => p.potential primary u v b (s x) (ψ x) (w x)) S :=
  h.joint.potential (fun _ _ => h) hr hq hu.const hv.const hw ls lf ns ps b

theorem band_potential (hr : 0 ≤ r) (hq : 0 ≤ q)
    (hu : Covered primary r u) (hv : Covered primary r v)
    (ha : Band q a) (ns : s ≠ 0) (ps : Price (r-q) s) (b ψ) :
    Band q (p.potential primary u v b s ψ a) :=
  (h.clear_potential (S := (Set.univ : Set K)) hr hq hu hv (.const ha)
    (.const s) (.const ψ) (fun _ _ => ns) (fun _ _ => ps) b).band 0 trivial

theorem soft_potential
    (hu : Covered primary r u) (hv : Covered primary q v)
    (ha : SoftZ a) (ns : s ≠ 0) (b ψ) :
    SoftZ (p.potential primary u v b s ψ a) := by
  refine soft_orb_sum fun j hj => ?_
  have hj := (Finset.mem_filter.mp hj).1
  exact h.soft_fromOne hj (hu j hj) (hv j hj) ha ns _

theorem band_op (hi : i ∈ present primary)
    (hr : 0 ≤ r) (hu : Covered primary r u) (ha : Band r a) (ψ) :
    Band r (p.op primary u i ψ a) :=
  h.band_potential hr hr hu hu ha (h.width_pos hi ψ).ne'
    (by simpa using h.width_price hi ψ) _ _

theorem soft_op (hi : i ∈ present primary)
    (hu : Covered primary r u) (ha : SoftZ a) (ψ) :
    SoftZ (p.op primary u i ψ a) :=
  h.soft_potential hu hu ha (h.width_pos hi ψ).ne' _ _

theorem soft_diagonal (hi : i ∈ present primary)
    (hu : Covered primary r u) (ha : SoftZ a) (ψ) :
    SoftZ (p.diagonal primary u i ψ a) :=
  (h.soft_op hi hu ha ψ).sub (o_smul _ ha)

/-! ### Adjoints -/

variable [KIPTheory]

theorem kip_fromOne (hj : j ∈ active primary)
    (hw : Clear r w) (hz : Clear q z) (ha : SoftZ a) (ld : Lifts d) (ns : s ≠ 0) (ψ) :
    kip2 d (p.fromOne j w z s ψ a) =
      ∫ᶻ t, kip2 d (p.ray j w z s t (ψ-t) a) ∂circleZ := by
  obtain ⟨_,k⟩ := h.clear_ray_soft hj hw hz ha ns ψ
  exact (k.mono (Set.subset_univ _)).kip2_oint ld

theorem adj_fromOne (hj : j ∈ active primary)
    (hw : Clear r w) (hz : Clear q z) (ha : SoftZ a) (hd : SoftZ d) (ns : s ≠ 0) (ψ) :
    kip2 d (p.fromOne j w z s ψ a) = kip2 (p.fromOne j z w s ψ d) a := by
  rw [h.kip_fromOne hj hw hz ha hd.lifts ns, ← kip2_conj_symm _ a,
    h.kip_fromOne hj hz hw hd ha.lifts ns, conj_integralZ]
  refine integralZ_congr fun t _ => ?_
  have w0 : SoftZ (w (ψ-t)) := ⟨_,hw.band _ trivial⟩
  have z0 : SoftZ (z (ψ-t)) := ⟨_,hz.band _ trivial⟩
  rw [kip2_conj_symm, ray, ray, kip2_real_right, kip2_real_left,
    kip2_logTrapβ_adj w0 z0 ha ns (h.width_pos (present_of_active hj) _).ne' hd]

theorem adj_potential
    (hu : Covered primary r u) (hv : Covered primary q v)
    (ha : SoftZ a) (hd : SoftZ d) (ns : s ≠ 0) (b ψ) :
    kip2 d (p.potential primary u v b s ψ a) = kip2 (p.potential primary v u b s ψ d) a := by
  unfold potential
  rw [kip2_sum_right, kip2_sum_left]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj := (Finset.mem_filter.mp hj).1
  exact h.adj_fromOne hj (hu j hj) (hv j hj) ha hd ns ψ

theorem adj_op (hi : i ∈ present primary)
    (hu : Covered primary r u)
    (ha : SoftZ a) (hd : SoftZ d) (ψ) :
    kip2 d (p.op primary u i ψ a) = kip2 (p.op primary u i ψ d) a :=
  h.adj_potential hu hu ha hd (h.width_pos hi ψ).ne' _ _

theorem adj_diagonal (hi : i ∈ present primary)
    (hu : Covered primary r u)
    (ha : SoftZ a) (hd : SoftZ d) (ψ) :
    kip2 d (p.diagonal primary u i ψ a) = kip2 (p.diagonal primary u i ψ d) a := by
  rw [diagonal, diagonal, kip2_sub_right, kip2_sub_left,
    h.adj_op hi hu ha hd, kip2_real_left, kip2_real_right]

theorem real_cost (hi : i ∈ present primary)
    (hu : Covered primary r u)
    {ψ} (ha : SoftZ (u i ψ)) :
    kip2 (u i ψ) (p.op primary u i ψ (u i ψ)) = p.cost primary u i ψ := by
  have eq := h.adj_op hi hu ha ha ψ
  rw [← kip2_conj_symm _ (u i ψ)] at eq
  have := congrArg KC.im eq
  simp at this
  apply KC.ext
  · simp [cost]
  · simp; linarith

end regularity
/-! ### Pullbacks, parity -/

theorem pull_fromOne (hj : j ∈ active primary)
    (hw : Clear r w) (hz : Clear q z) (ha : SoftZ a) (ns : s ≠ 0)
    {e : Y → Y} (he : KOrth e) (ψ) :
    oPull e (p.fromOne j w z s ψ a) =
      p.fromOne j (fun φ => oPull e (w φ)) (fun φ => oPull e (z φ)) s ψ (oPull e a) := by
  rw [fromOne_eq, fromOne_eq]
  funext y
  refine integralZ_congr fun t _ => ?_
  have w0 : SoftZ (w (ψ-t)) := ⟨_,hw.band _ trivial⟩
  have z0 : SoftZ (z (ψ-t)) := ⟨_,hz.band _ trivial⟩
  dsimp only [oPull, ray]
  rw [logTrapβ_orth w0 z0 ha ns (h.width_pos (present_of_active hj) _).ne' he]
  rfl

theorem pull_potential
    (hu : Covered primary r u) (hv : Covered primary q v)
    (ha : SoftZ a) (ns : s ≠ 0)
    {e : Y → Y} (he : KOrth e) (b ψ) :
    oPull e (p.potential primary u v b s ψ a) =
      p.potential primary (fun j φ => oPull e (u j φ)) (fun j φ => oPull e (v j φ))
        b s ψ (oPull e a) := by
  unfold potential
  rw [oPull_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj := (Finset.mem_filter.mp hj).1
  exact h.pull_fromOne hj (hu j hj) (hv j hj) ha ns he ψ

/-- Covariance under signed reflections, same source sign in both slots. -/
theorem mirror_potential_cov
    (hu : Covered primary r u) (hv : Covered primary q v)
    (ha : SoftZ a) (ns : s ≠ 0)
    {u' v' : States} (k : Fin 2)
    (cu : ∀ j ∈ active primary, ∀ φ, mirror k (u j φ) = j.axisParity k • u' j φ)
    (cv : ∀ j ∈ active primary, ∀ φ, mirror k (v j φ) = j.axisParity k • v' j φ)
    (b ψ) :
    mirror k (p.potential primary u v b s ψ a) =
      p.potential primary u' v' b s ψ (mirror k a) :=
  (h.pull_potential hu hv ha ns (orth_axis k) b ψ).trans
    (p.potential_sign _ _ _ _ _ _ _ _ _ (fun j => j.axisParity k)
      (fun j _ => j.axisParity_mul k) cu cv)

theorem mirror_potential
    (hu : Covered primary r u) (hv : Covered primary q v)
    (ha : SoftZ a) (ns : s ≠ 0)
    (cu : ∀ j ∈ active primary, ∀ φ, Centered j (u j φ))
    (cv : ∀ j ∈ active primary, ∀ φ, Centered j (v j φ))
    (k b ψ) :
    mirror k (p.potential primary u v b s ψ a) =
      p.potential primary u v b s ψ (mirror k a) :=
  h.mirror_potential_cov hu hv ha ns k
    (fun j hj φ => (cu j hj φ).mirror_eq k)
    (fun j hj φ => (cv j hj φ).mirror_eq k) b ψ

theorem centered_potential
    (hu : Covered primary r u) (hv : Covered primary q v)
    (ha : SoftZ a) (ns : s ≠ 0)
    (cu : ∀ j ∈ active primary, ∀ φ, Centered j (u j φ))
    (cv : ∀ j ∈ active primary, ∀ φ, Centered j (v j φ))
    (ca : Centered i a) (b ψ) :
    Centered i (p.potential primary u v b s ψ a) := by
  refine centered_iff.mpr fun k => ?_
  rw [h.mirror_potential hu hv ha ns cu cv, ca.mirror_eq, potential_smul_u]

theorem centered_op (hi : i ∈ present primary) (hu : Covered primary r u)
    (ha : SoftZ a)
    (cu : ∀ j ∈ active primary, ∀ φ, Centered j (u j φ))
    (ca : Centered i a) (ψ) :
    Centered i (p.op primary u i ψ a) :=
  h.centered_potential hu hu ha (h.width_pos hi ψ).ne' cu cu ca _ _

omit [QuadTheory] in
theorem potential_periodic
    (up : ∀ j ∈ active primary, PeriodicAngle (u j))
    (vp : ∀ j ∈ active primary, PeriodicAngle (v j))
    (b s) :
    PeriodicAngle (p.potential primary u v b s) := by
  intro ψ k hk
  funext a
  apply potential_at_congr
  · intro j hj t; rw [add_sub_right_comm, (h.mass hj).periodic _ hk]
  · intro j hj t; rw [add_sub_right_comm, h.width_periodic (present_of_active hj) _ hk]
  · intro j hj t; rw [add_sub_right_comm, up j hj _ hk]
  · intro j hj t; rw [add_sub_right_comm, vp j hj _ hk]

theorem potential_half
    (hu : Covered primary r u) (hv : Covered primary q v)
    (ha : SoftZ a) (ns : s ≠ 0)
    (uh : ∀ j ∈ active primary, ∀ φ, u j (φ + K.pi) = j.parity • mirror 1 (u j φ))
    (vh : ∀ j ∈ active primary, ∀ φ, v j (φ + K.pi) = j.parity • mirror 1 (v j φ))
    (b ψ) :
    p.potential primary u v b s (ψ + K.pi) (mirror 1 a) =
      mirror 1 (p.potential primary u v b s ψ a) := by
  rw [h.mirror_potential_cov hu hv ha ns 1
    (u' := fun j φ => u j (φ + K.pi))
    (v' := fun j φ => v j (φ + K.pi)) (by
      intro j hj φ; simp [uh j hj, smul_smul])
    (by intro j hj φ; simp [vh j hj, smul_smul])]
  apply potential_at_congr
  · intro j hj t; rw [add_sub_right_comm, (h.mass hj).half]
  · intro j hj t; rw [add_sub_right_comm, h.width_half (present_of_active hj)]
  · intro j hj t; rw [add_sub_right_comm]
  · intro j hj t; rw [add_sub_right_comm]

/-! ### Integration in source longitude -/

theorem ray_periodic (hj : j ∈ active primary)
    (hw : Clear r w) (hz : Clear q z) (ha : SoftZ a) (ns : s ≠ 0)
    (φ) :
    PeriodicAngle (fun t => p.ray j w z s t φ a) := by
  intro t k hk
  have ik : IntK (-j.σ * k) := by
    unfold Species.σ
    split
    · simpa
    · simpa using hk.neg
  have w0 : SoftZ (w φ) := ⟨_, hw.band _ trivial⟩
  have z0 : SoftZ (z φ) := ⟨_, hz.band _ trivial⟩
  have n := (h.width_pos (present_of_active hj) φ).ne'
  dsimp only [ray]
  rw [PeriodicAngle.cos t hk, show -j.σ * (t + 2 * K.pi * k) / 2 =
    -j.σ * t / 2 + K.pi * (-j.σ * k) by ring,
    periodic_logTrapβ w0 z0 ha ns n _ _ ik]

omit [QuadTheory] in
theorem ray_source_periodic (hj : j ∈ active primary)
    (pw : PeriodicAngle w) (pz : PeriodicAngle z)
    (s t a) :
    PeriodicAngle (fun φ => p.ray j w z s t φ a) := by
  intro φ k hk
  dsimp only [ray]
  rw [(h.mass hj).periodic _ hk, h.width_periodic (present_of_active hj) _ hk,
    pw _ hk, pz _ hk]

variable [IntegrationTheory]

omit h [QuadTheory] in
theorem circleZ_reflectKC {f : K → KC} (p : PeriodicAngle f) (l : Lifts f) (ψ : K) :
    ∫ᶻ x, f (ψ-x) ∂circleZ = integralZ circleZ f := by
  have l' : Lifts (fun x => f (x+ψ)) := by oclear
  calc
    _ = ∫ᶻ x, f (-x+ψ) ∂circleZ := by simp_rw [sub_eq_add_neg, add_comm ψ]
    _ = ∫ᶻ x, f (x+ψ) ∂circleZ := circleZ_neg (p.translate ψ) l'
    _ = _ := circleZ_translate ψ p l

theorem fromOne_source (hj : j ∈ active primary)
    (hw : Clear r w) (hz : Clear q z) (pw : PeriodicAngle w) (pz : PeriodicAngle z)
    (ha : SoftZ a) (ns : s ≠ 0) (ψ) :
    p.fromOne j w z s ψ a = oint circleZ fun φ => p.ray j w z s (ψ-φ) φ a := by
  rw [fromOne_eq]
  obtain ⟨Q,c⟩ := h.clear_ray_soft hj hw hz ha ns ψ
  funext y
  have l : Lifts (fun t => p.ray j w z s t (ψ-t) a y) := by
    exact c.eval (.const _)
  have hp : PeriodicAngle (fun t => p.ray j w z s t (ψ-t) a y) := by
    intro t k hk
    dsimp only
    rw [← sub_sub]
    apply congrFun
    refine (h.ray_periodic hj hw hz ha ns _ t hk).trans ?_
    exact (h.ray_source_periodic hj pw pz s t a).sub_period _ hk
  simpa only [oint_apply, sub_sub_cancel] using (circleZ_reflectKC hp l ψ).symm

/-! ### Crossing identity -/

end Sound

/-- Pairing across longitudes: target test `d` and source test `z`. -/
def cross (p : Pairing) (i j : Species) (a d w z : Pattern KC) : KC :=
  ∫ᶻ ψ, p.m i ψ • kip2 (d ψ) (p.fromOne j w z (p.width i ψ) ψ (a ψ)) ∂circleZ

namespace Sound

variable [IntegrationTheory] [GenericTheory] [KIPTheory]

variable {p : Pairing} {i j : Species} (h : p.Sound primary)
    {w z a d : Pattern KC}
include h

omit [IntegrationTheory] [GenericTheory] [KIPTheory] in
theorem clear_ray_pair (hi : i ∈ present primary) (hj : j ∈ active primary)
    (hr : 0 ≤ r)
    (ha : Clear r a) (hw : Clear r w) (hz : Clear r z) :
    Clear r (fun x : K × K => p.ray j w z (p.width i x.1) (x.1-x.2) x.2 (a x.1)) := by
  have k := h.joint (S := (Set.univ : Set (K × K)))
  have ok := fun (_ : K × K) (_ : True) => h
  refine k.ray ok hj hr hr ?_ ?_ ?_ ?_ ?_ ?_
    (fun _ _ => (h.width_pos hi _).ne')
    (fun x _ => by simpa using h.width_price hi x.1) <;>
      oclear [h.width_lifts hi]

theorem cross_eq (hi : i ∈ active primary) (hj : j ∈ active primary)
    (hr : 0 ≤ r) (ha : Clear r a) (hd : Clear r d) (hw : Clear r w) (hz : Clear r z)
    (pw : PeriodicAngle w) (pz : PeriodicAngle z) :
    p.cross i j a d w z =
      ∫ᶻ ψ, ∫ᶻ φ, p.m i ψ • kip2 (d ψ)
        (p.ray j w z (p.width i ψ) (ψ-φ) φ (a ψ)) ∂circleZ ∂circleZ := by
  unfold cross
  have hi' := present_of_active hi
  refine integralZ_congr fun ψ _ => ?_
  have a0 : SoftZ (a ψ) := ⟨_,ha.band _ trivial⟩
  have c := h.clear_ray_pair hi' hj hr ha hw hz
  rw [h.fromOne_source hj hw hz pw pz a0 (h.width_pos hi' _).ne',
    ClearOn.kip2_oint (p := r) (by oclear) (by oclear (width := r)), integralZ_smul]

theorem swap_fromOne (hi : i ∈ active primary) (hj : j ∈ active primary)
    (sides : i.side ≠ j.side)
    (hr : 0 ≤ r) (ha : Clear r a) (hd : Clear r d) (hw : Clear r w) (hz : Clear r z)
    (pa : PeriodicAngle a) (pd : PeriodicAngle d)
    (pw : PeriodicAngle w) (pz : PeriodicAngle z) :
    p.cross i j a d w z = p.cross j i w z a d := by
  rw [h.cross_eq hi hj hr ha hd hw hz pw pz, h.cross_eq hj hi hr hw hz ha hd pa pd]
  have c := h.clear_ray_pair (present_of_active hi) hj hr ha hw hz
  rw [integralZ_swap_finite (by oclear (width := r) [(h.mass hi).lifts])]
  refine integralZ_congr fun φ _ => integralZ_congr fun ψ _ => ?_
  have a0 : SoftZ (a ψ) := ⟨_,ha.band _ trivial⟩
  have d0 : SoftZ (d ψ) := ⟨_,hd.band _ trivial⟩
  have w0 : SoftZ (w φ) := ⟨_,hw.band _ trivial⟩
  have z0 : SoftZ (z φ) := ⟨_,hz.band _ trivial⟩
  have s : i.σ = -j.σ := by
    unfold Species.σ
    revert sides; cases i.side <;> cases j.side <;> simp
  rw [ray, ray, kip2_real_right, kip2_real_right,
    kip2_logTrapβ_swap w0 z0 a0
      (h.width_pos (present_of_active hi) _).ne' (h.width_pos (present_of_active hj) _).ne' d0,
    List.map_nil, s, show φ-ψ = -(ψ-φ) by ring, K.cos_neg, neg_mul_neg,
    smul_smul, smul_smul]
  congr 1
  ring

theorem cross_conj (hi : i ∈ active primary) (hj : j ∈ active primary)
    (ha : Clear r a) (hd : Clear r d) (hw : Clear r w) (hz : Clear r z) :
    p.cross i j d a z w = conj (p.cross i j a d w z) := by
  unfold cross
  rw [conj_integralZ]
  refine integralZ_congr fun ψ _ => ?_
  have a0 : SoftZ (a ψ) := ⟨_,ha.band _ trivial⟩
  have d0 : SoftZ (d ψ) := ⟨_,hd.band _ trivial⟩
  rw [kc_conj_smul, kip2_conj_symm, h.adj_fromOne hj hz hw d0 a0
    (h.width_pos (present_of_active hi) _).ne']

end Sound

/-- Contribution to the exchange from a single pair of species. Target
reference and test `a,d`, source reference and perturbation `w,z`. -/
def exchangePair (p : Pairing) (i j : Species) (a d w z : Pattern KC) : K :=
  ∫ᶻ ψ, p.m i ψ * (kip2 (d ψ)
    (p.fromOne j z w (p.width i ψ) ψ (a ψ) + p.fromOne j w z (p.width i ψ) ψ (a ψ))).re ∂circleZ

omit [QuadTheory] in
theorem exchangePair_eq (p : Pairing) (i j : Species) (a d w z : Pattern KC) :
    p.exchangePair i j a d w z =
      (p.cross i j a d z w).re + (p.cross i j a d w z).re := by
  unfold exchangePair cross
  rw [re_integralZ, re_integralZ, ← integralZ_add]
  refine integralZ_congr fun _ _ => ?_
  simp [kip2_add_right, mul_add]

omit [QuadTheory] in
theorem kip_exchange_eq (p : Pairing) (primary : Bool) (u v : States) (i : Species)
    (d : Pattern KC) :
    ∫ᶻ ψ, p.m i ψ * (kip2 (d ψ) (p.exchange primary u v i ψ)).re ∂circleZ =
      ∑ j ∈ (active primary).filter (·.side ≠ i.side),
        p.exchangePair i j (u i) d (u j) (v j) := by
  unfold exchangePair exchange potential
  rw [← integralZ_sum]
  refine integralZ_congr fun _ _ => ?_
  rw [← Finset.sum_add_distrib, kip2_sum_right, KC.re_sum, Finset.mul_sum]

namespace Sound

variable [IntegrationTheory] [GenericTheory] [KIPTheory]

variable {p : Pairing} (h : p.Sound primary)
include h

theorem exchange_fromOne {i j} {w z a d : Pattern KC}
    (hi : i ∈ active primary) (hj : j ∈ active primary)
    (sides : i.side ≠ j.side)
    (hr : 0 ≤ r) (ha : Clear r a) (hd : Clear r d) (hw : Clear r w) (hz : Clear r z)
    (pa : PeriodicAngle a) (pd : PeriodicAngle d)
    (pw : PeriodicAngle w) (pz : PeriodicAngle z) :
    p.exchangePair i j a d w z = p.exchangePair j i w z a d := by
  rw [exchangePair_eq, exchangePair_eq,
    h.swap_fromOne hi hj sides hr ha hd hw hz pa pd pw pz,
    h.swap_fromOne hi hj sides hr ha hd hz hw pa pd pz pw,
    h.cross_conj hj hi hw hz hd ha]
  simp
omit h [Zoom] [QuadTheory] [IntegrationTheory] [GenericTheory] [KIPTheory] in
private theorem sum_swapped {G : Type} [AddCommMonoid G] {f g : Species → Species → G}
    (k : ∀ i ∈ active primary, ∀ j ∈ active primary, i.side ≠ j.side → f i j = g j i) :
    ∑ i ∈ active primary, ∑ j ∈ (active primary).filter (·.side ≠ i.side), f i j =
      ∑ i ∈ active primary, ∑ j ∈ (active primary).filter (·.side ≠ i.side), g i j := by
  rw [Finset.sum_comm' (t' := active primary)
    (s' := fun j => (active primary).filter (·.side ≠ j.side))]
  · refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨hi,n⟩ := Finset.mem_filter.mp hi
    exact k i hi j hj n
  · intro i j
    simp only [Finset.mem_filter, ne_comm (a := j.side)]
    exact ⟨fun ⟨a,b,c⟩ => ⟨⟨a,c⟩,b⟩, fun ⟨⟨a,c⟩,b⟩ => ⟨a,b,c⟩⟩

theorem adj_exchange {w : States}
    (hr : 0 ≤ r)
    (hu : ActiveWave primary r u)
    (hv : ActiveWave primary r v)
    (hw : ActiveWave primary r w) :
    ∑ i ∈ active primary, ∫ᶻ ψ, p.m i ψ * (kip2 (w i ψ) (p.exchange primary u v i ψ)).re ∂circleZ =
      ∑ i ∈ active primary, ∫ᶻ ψ, p.m i ψ * (kip2 (v i ψ) (p.exchange primary u w i ψ)).re ∂circleZ := by
  simp_rw [kip_exchange_eq]
  exact sum_swapped fun i hi j hj sides => h.exchange_fromOne hi hj sides hr
    (hu.covered i hi) (hw.covered i hi) (hu.covered j hj) (hv.covered j hj)
    (hu.periodic i hi) (hw.periodic i hi) (hu.periodic j hj) (hv.periodic j hj)

end Sound

end Pairing

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart
