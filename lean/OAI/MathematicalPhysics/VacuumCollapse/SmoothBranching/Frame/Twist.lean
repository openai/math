module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.TwistAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Pulse

/-!
# Complex twisted frame ODE

Scalar variation of constants gives the obstruction at a resonant
multiplier. On a simple mode the pulse contradiction tells us the
control hits the obstruction, so we can kill it by linearity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame

set_option autoImplicit false

@[expose] public section

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter Bichar
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
open scoped FastInstances.Normed
sb_fix_matrix

namespace Scalar

variable {P c : ℝ} {m : ℂ}

/-- Endpoint response to complex forcing. -/
def endResponse (c P : ℝ) (f : Cx (ℝ → ℝ)) (hc : ∀ z, Continuous (f z)) : Cx ℝ := Cx.ofLinear
  { toFun := fun z => response c (f z) P
    map_add' := fun z w => by
      rw [map_add]
      exact response_add (hc z) (hc w) P
    map_smul' := fun r z => by
      rw [map_smul]
      exact response_mul (hc z) r P }

lemma probe_real_mul (x : Cx ℝ) (z : ℂ) (r : ℝ) : x (z * r) = r * x z := by
  rw [mul_comm, ← Complex.real_smul, map_smul, smul_eq_mul]

lemma initial (r : ℝ) (d : Cx ℝ) (he : m = r → d = 0) :
    ∃ x : Cx ℝ, ∀ z, d z + r * x z = x (z * m) := by
  by_cases hm : m = r
  · refine ⟨0, ?_⟩; simp [he hm]
  let x := (m - (r : ℂ))⁻¹ • d
  have e : (m - r) • x = d := smul_inv_smul₀ (sub_ne_zero.mpr hm) _
  refine ⟨x, fun z => ?_⟩
  have h := DFunLike.congr_fun e z
  rw [Cx.smul_apply, mul_sub, map_sub, probe_real_mul] at h
  exact (sub_eq_iff_eq_add.mp h).symm

lemma solveCx (f : Cx (ℝ → ℝ)) (hc : ∀ z, Continuous (f z)) (ht : f.Twist P m)
    (he : m = M c P → ∀ z, response c (f z) P = 0) :
    ∃ y : Cx (ℝ → ℝ), y.Twist P m ∧ ∀ z, Scalar c (f z) (y z) := by
  obtain ⟨x, hx⟩ := initial (M c P) (endResponse c P f hc)
    (fun h => Cx.ext (he h))
  let y : Cx (ℝ → ℝ) := Cx.ofLinear
    { toFun := fun z => ivp c (f z) (x z)
      map_add' := fun z w => by
        rw [map_add, map_add]
        exact (solves c ((hc z).add (hc w)) _).unique
          ((solves c (hc z) _).add (solves c (hc w) _)) (by simp)
      map_smul' := fun r z => by
        rw [map_smul, map_smul]
        exact (solves c (continuous_const.mul (hc z)) _).unique
          ((solves c (hc z) _).scale r) (by simp) }
  have hy (z : ℂ) : Scalar c (f z) (y z) := solves c (hc z) (x z)
  refine ⟨y, fun z => ?_, hy⟩
  have h := (hy z).shift P
  rw [funext (ht z)] at h
  apply congrFun
  apply h.unique (hy _)
  rw [zero_add]
  exact (hx z).trans (ivp_zero ..).symm

lemma kerCx (y : Cx (ℝ → ℝ)) (hy : ∀ z, Scalar c (fun _ => 0) (y z))
    (hb : ∀ z, y z P = y (z * m) 0) (hn : m ≠ M c P) : y = 0 := by
  have e (z : ℂ) (t : ℝ) : y z t = M c t * y z 0 :=
    congrFun ((hy z).unique (homo c (y z 0)) (by simp)) t
  have h (z : ℂ) : y (z * (m - M c P)) 0 = 0 := by
    rw [mul_sub, map_sub, Pi.sub_apply, mul_comm z (M c P : ℂ), ← Complex.real_smul,
      map_smul, Pi.smul_apply, smul_eq_mul, ← hb, e z P, sub_self]
  refine Cx.ext fun z => funext fun t => ?_
  have hz := h (z / (m - M c P))
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hn)] at hz
  rw [e, hz, mul_zero]; rfl

end Scalar

variable {a : ℕ} {P : ℝ} {g : Met} {r : Rates} {s : ℝ → Slot a}
  {m : ℂ}

namespace Floquet

def component (F : Floquet a) (y : Cx (ℝ → Slot a)) (i : Mode a) : Cx (ℝ → ℝ) := Cx.ofLinear
  { toFun := fun z t => F.get t (y z t) i
    map_add' := fun z w => funext fun t => by
      simp only [map_add, Pi.add_apply]
    map_smul' := fun r z => funext fun t => by
      simp only [map_smul, Pi.smul_apply, RingHom.id_apply] }

namespace Valid

variable {F : Floquet a} (h : F.Valid P g r s)

include h

theorem twist_ker {w : Cx (ℝ → Slot a)} (hw : w ≠ 0)
    (hb : ∀ z, w z P = w (z * m) 0)
    (he : ∀ z t, HasDerivAt (w z) (lin g r t (s t) 0 0 (w z t)) t) :
    ∃ i : Mode a, m = (i.mult r P : ℂ) := by
  by_contra! hn
  have hz (i : Mode a) : F.component w i = 0 := by
    refine Scalar.kerCx _ ?_ ?_ (hn i)
    · intro z t
      have hd := (h.diag t (w z) 0 0).mp (by rw [add_zero]; exact he z t) i
      rw [knob_zero, Pi.zero_apply, sub_zero, map_zero, Pi.zero_apply] at hd
      exact hd
    · intro z
      change F.get P (w z P) i = _
      rw [hb, h.periodic_get_zero]
      rfl
  refine hw (Cx.ext fun z => funext fun t => ?_)
  have e : F.get t (w z t) = 0 :=
    funext fun i => congrFun (DFunLike.congr_fun (hz i) z) t
  rw [← h.put_get t (w z t), e, map_zero]
  rfl

variable {f : Cx (ℝ → Slot a)}

lemma continuous_component (hc : ∀ z, Continuous (f z)) (i : Mode a) (z : ℂ) :
    Continuous (F.component f i z) :=
  continuous_pi_iff.mp (h.cd_get.continuous.clm_apply (hc z)) i

lemma twist_component (ht : f.Twist P m) (i : Mode a) :
    (F.component f i).Twist P m := by
  intro z t
  change F.get (t + P) (f z (t + P)) i = _
  rw [ht, h.periodic_get]
  rfl

def defect (h : F.Valid P g r s) (hc : ∀ z, Continuous (f z)) (i : Mode a) : Cx ℝ :=
  Scalar.endResponse (i.rate r) P _ (h.continuous_component hc i)

theorem twisted (hc : ∀ z, Continuous (f z)) (ht : f.Twist P m)
    (hn : ∀ i : Mode a, m = i.mult r P → h.defect hc i = 0) :
    ∃ w : Cx (ℝ → Slot a), w.Twist P m ∧
      ∀ z t, HasDerivAt (w z) (lin g r t (s t) 0 0 (w z t) + f z t) t := by
  choose y hy he using fun i => Scalar.solveCx _ (h.continuous_component hc i)
    (h.twist_component ht i) (fun e => DFunLike.congr_fun (hn i e))
  let v (z : ℂ) (t : ℝ) : Slot a := fun i => y i z t
  let w : Cx (ℝ → Slot a) := Cx.ofLinear
    { toFun := fun z t => F.put t (v z t)
      map_add' := fun z u => funext fun t => by
        have e : v (z+u) t = v z t + v u t := funext fun i => congrFun (map_add (y i) z u) t
        rw [e, map_add]; rfl
      map_smul' := fun r z => funext fun t => by
        have e : v (r • z) t = r • v z t := funext fun i => congrFun (map_smul (y i) r z) t
        rw [e, map_smul]; rfl }
  refine ⟨w, fun z t => ?_, fun z t => h.put_solution (z := v z) ?_ t⟩
  · have ev : v z (t+P) = v (z*m) t := funext fun i => hy i z t
    change F.put (t+P) (v z (t+P)) = _
    rw [h.periodic_put, ev]; rfl
  · intro i
    rw [knob_zero]
    simp only [Pi.zero_apply, neg_zero, zero_add]
    exact he i z

lemma defect_mix {g' : Cx (ℝ → Slot a)} (hc : ∀ z, Continuous (f z))
    (hg : ∀ z, Continuous (g' z)) (α : ℂ)
    (hmix : ∀ z, Continuous ((f + α • g') z)) (i : Mode a) :
    h.defect hmix i = h.defect hc i + α • h.defect hg i := by
  refine Cx.ext fun z => ?_
  have e : F.component (f + α • g') i z =
      fun t => F.component f i z t + F.component g' i (z * α) t :=
    funext fun t => congrFun (map_add (F.get t) (f z t) (g' (z * α) t)) i
  change Scalar.response _ (F.component (f + α • g') i z) _ = _
  rw [e]
  exact Scalar.response_add (h.continuous_component hc i z)
    (h.continuous_component hg i (z*α)) _

end Valid
end Floquet

lemma tape_congr (a : ℕ) {k k' : Met} {z : V 4} (h : k =ᶠ[𝓝 z] k') :
    tape a k z = tape a k' z := by
  have ht : Tendsto (fun x => z + tx 0 x) (𝓝 0) (𝓝 z) := by
    have hc : ContinuousAt (fun x => z + tx 0 x) 0 :=
      continuousAt_const.add (continuousAt_const.tx continuousAt_id)
    simpa using hc.tendsto
  exact Prod.ext (funext fun i => congrFun (Taylor.coeff_congr (h.comp_tendsto ht)) i.val)
    h.pd_eq

lemma Good.lin_congr {t : ℝ} {v : Slot a} (hg : Good g t v) (ha : 1 ≤ a)
    {k k' : Met} (hk : ContDiffAt ℝ a k' (v.pt t)) (h : k =ᶠ[𝓝 (v.pt t)] k')
    (r d : Rates) (w : Slot a) :
    lin g r t v k d w = lin g r t v k' d w := by
  rw [hg.lin_eq ha (hk.congr_of_eventuallyEq h), hg.lin_eq ha hk, dInput, dInput, tape_congr a h]

/-- Forcing from metric variation. -/
def kick (g : Met) (r : Rates) (s : ℝ → Slot a) (k : Met) (t : ℝ) :=
  lin g r t (s t) k 0 0

namespace Control
variable {k : Met} {i : Mode a}
  (h : Control P g r s i k) (hs : Aligned P g r s)
include h

lemma cda (t : ℝ) : ContDiffAt ℝ a k ((s t).pt t) :=
  (h.cd t).of_le (Nat.cast_le.mpr (by omega))

include hs

lemma continuous_real : Continuous (kick g r s k) :=
  hs.continuous_lin_const h.cda 0 0

lemma continuous (z : ℂ) : Continuous (Cx.single (kick g r s k) z) := by
  rw [Cx.single_apply]
  exact continuous_const.smul (h.continuous_real hs)

lemma scale (t c : ℝ) :
    lin g r t (s t) (c • k) 0 0 = c • kick g r s k t := by
  simpa [kick] using (hs.good t).lin_smul hs.one_le (h.cda t) r 0 0 c

lemma lin (t c : ℝ) (v : Slot a) :
    lin g r t (s t) (c • k) 0 v = lin g r t (s t) 0 0 v + c • kick g r s k t := by
  have hk : ContDiffAt ℝ a (c • k) ((s t).pt t) :=
    (contDiffAt_const (c := c)).smul (h.cda t)
  have e := (hs.good t).lin_add hs.one_le (k := 0) contDiffAt_const hk r 0 0 v 0
  rwa [zero_add, add_zero, add_zero, h.scale hs] at e

lemma twist_real (t : ℝ) :
    kick g r s k (t+P) = i.mult r P • kick g r s k t := by
  have hk : ContDiffAt ℝ a (i.mult r P • k) ((s t).pt t) :=
    (contDiffAt_const (c := i.mult r P)).smul (h.cda t)
  rw [kick, hs.lin_shift t (h.cda _), ← h.scale hs]
  exact (hs.good t).lin_congr hs.one_le hk (h.twist t) r 0 0

lemma twist_single : (Cx.single (kick g r s k)).Twist P (i.mult r P) := by
  intro z t
  simp [h.twist_real hs, mul_smul]

end Control

namespace Floquet.Valid
variable {F : Floquet a} (h : F.Valid P g r s) (hs : Aligned P g r s)
  {i : Mode a} (hi : ¬i.neutral)
  {k : Met} (hk : Control P g r s i k)

include hs hi

private lemma simple {j : Mode a} (he : (i.mult r P : ℂ) = (j.mult r P : ℂ)) :
    i = j :=
  Mode.mult_inj hs.valid hs.pos hi (Complex.ofReal_injective he)

include h hk

lemma hits : h.defect (hk.continuous hs) i ≠ 0 := by
  intro hn
  obtain ⟨w, ht, hd⟩ := h.twisted (hk.continuous hs) (hk.twist_single hs)
    (fun j he => by rw [← simple hs hi he]; exact hn)
  apply hs.no_pulse hi hk.toPulse (w := w 1)
  · intro t
    have e := hk.lin hs t 1 (w 1 t)
    rw [one_smul, one_smul] at e
    rw [e]
    simpa using hd 1 t
  · have e := ht 1 0
    rw [zero_add, mul_comm, ← Complex.real_smul, map_smul] at e
    exact e

omit h hk hs hi in
private lemma cancel (d : Cx ℝ) {u : Cx ℝ} (hu : u ≠ 0) :
    ∃ α : ℂ, d + α • u = 0 := by
  let L := Cx.realEquiv.symm
  refine ⟨-L d / L u, L.injective ?_⟩
  have hn : L u ≠ 0 := (map_ne_zero_iff L L.injective).mpr hu
  rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hn, add_neg_cancel, map_zero]

theorem solve_resonant {f : Cx (ℝ → Slot a)} (hc : ∀ z, Continuous (f z))
    (ht : f.Twist P (i.mult r P)) :
    ∃ (α : ℂ) (w : Cx (ℝ → Slot a)), w.Twist P (i.mult r P) ∧
      ∀ z t, HasDerivAt (w z)
        (lin g r t (s t) ((α • Cx.single k) z) 0 (w z t) + f z t) t := by
  let u := Cx.single (kick g r s k)
  obtain ⟨α, e⟩ := cancel (h.defect hc i) (h.hits hs hi hk)
  have cm (z : ℂ) : Continuous ((f + α • u) z) := (hc z).add (hk.continuous hs (z * α))
  have tm : (f + α • u).Twist P (i.mult r P) := by
    have tu : u.Twist P (i.mult r P) := hk.twist_single hs
    intro z t
    simp only [Cx.add_apply, Cx.smul_apply, Pi.add_apply]
    rw [ht, tu, mul_right_comm z α]
  have en : h.defect cm i = 0 := (h.defect_mix hc (hk.continuous hs) α cm i).trans e
  obtain ⟨w, tw, hw⟩ := h.twisted cm tm (fun j he => by rw [← simple hs hi he]; exact en)
  refine ⟨α, w, tw, fun z t => ?_⟩
  rw [Cx.smul_apply, Cx.single_apply, hk.lin hs, add_assoc, add_comm _ (f z t)]
  simpa only [u, Cx.add_apply, Cx.smul_apply, Cx.single_apply, Pi.add_apply,
    Pi.smul_apply] using hw z t

end Floquet.Valid

theorem twistImpl : TwistAPI where
  twist_ker h := h.floquet_valid.twist_ker
  solve_nonresonant h := fun hn => fun hc ht =>
    h.floquet_valid.twisted hc ht (fun i he => (hn i he).elim)
  solve_resonant h := fun hi he => by
    subst_vars
    exact fun hc ht => fun hk => h.floquet_valid.solve_resonant h hi hk hc ht

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Frame.twistImpl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame
