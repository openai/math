module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Hamilton
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Tape
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Spin

/-!
# Frame factory: the finite-dimensional smooth rule for alignment

Only metric Taylor data are needed to evaluate the field. This
formulation allows ambient variation in the metric without symmetry
constraints; formulas are smooth on open sets.

* Locality on tapes: `factory_eq_field`.
* Smoothness of factory.
* Linearization: `lin` expressed by the derivative of the factory.
* Convergence consequences for families.
* Assemble the instantaneous API.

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

variable {a : ℕ}
open Slot Tape

section Jets

/-- Open conditions used to compare with a filled-in tape. -/
structure Probe (s : Slot a) (G : Mat 4 4) : Prop where
  ok : s.OK
  ham : ContDiffAt ℝ a (fun x => Bichar.ham x.1 x.2) (G, s.conormal 0)
  vel : ContDiffAt ℝ a (fun x => Bichar.vel x.1 x.2) (G, s.conormal 0)
  patch : Spin.Patch 0 G (s.conormal 0)

variable {s : Slot a} {G : Mat 4 4}

lemma probe (ho : s.OK) (hg : Sliced G) : Probe s G :=
  ⟨ho, cd_ham hg (s.conormal_ne _), cd_vel hg (s.conormal_ne _), Spin.patch hg one_ne_zero⟩

lemma Probe.eventually (h : Probe s G) : ∀ᶠ x in 𝓝 (s, G), Probe x.1 x.2 := by
  have hc : ContDiffAt ℝ 0 (fun x => (x.2, x.1.conormal 0)) (s, G) :=
    contDiffAt_snd.prodMk (contDiffAt_const.tx (cd_q contDiffAt_fst contDiffAt_const h.ok))
  have ht := hc.continuousAt
  filter_upwards [ht.eventually (h.ham.eventually (by simp)),
    ht.eventually (h.vel.eventually (by simp)), ht.eventually h.patch.eventually,
    continuousAt_fst.eventually h.ok.eventually] with x hh hv hp ho
  exact ⟨ho, hh, hv, hp⟩

lemma hv_zero_eq {g : Met} {t : ℝ} (hg : DifferentiableAt ℝ g (s.pt t))
    (hp : Spin.Patch 0 (g (s.pt t)) (s.conormal 0)) :
    s.hv g t 0 = -Spin.kick (g (s.pt t)) (fderiv ℝ g (s.pt t)) (s.conormal 0) 0 := by
  change -(force g (s.site t 0) (s.conormal 0) 0) = _
  rw [site_zero, Spin.force_eq_kick hg (cdDiff hp.ham)]

variable {g f : Met} {t u : ℝ}

lemma slice_site (s : Slot a) (t : ℝ) (g : Met) (θ : V 2) :
    g (s.site t θ) = slice g (s.pt t) (s.profile θ - s.X 0) := by
  rw [Tape.slice, pt, ← tx_add, add_zero, add_sub_cancel]
  rfl

lemma field_slice (ha : 1 ≤ a) (hg : DifferentiableAt ℝ g (s.pt t))
    (hf : DifferentiableAt ℝ f (s.pt u)) (hp : Probe s (g (s.pt t)))
    (he : EqJet a (slice g (s.pt t)) (slice f (s.pt u)) 0)
    (r : Rates) :
    (field g r t s).X = (field f r u s).X := by
  have e : g (s.pt t) = f (s.pt u) := by simpa only [slice_zero] using he.value
  have ehv : s.hv g t 0 = s.hv f u 0 := by
    rw [hv_zero_eq hg hp.patch, hv_zero_eq hf (e ▸ hp.patch)]
    rw [e]
    unfold Spin.kick
    rw [← tx_single_succ, ← fderiv_slice hg, ← fderiv_slice hf, he.fderiv_eq ha]
  have cd : ContDiffAt ℝ a (fun θ => s.profile θ - s.X 0) 0 :=
    (cd_profile contDiffAt_const contDiffAt_id).sub contDiffAt_const
  have hj : EqJet a (fun θ => g (s.site t θ)) (fun θ => f (s.site u θ)) 0 := by
    simp only [slice_site]
    exact he.comp_of_eq (.refl cd) (by simp)
  have cq := hp.ok.cds_q (k := a) 0
  have cp : ContDiffAt ℝ a s.conormal 0 := contDiffAt_const.tx cq
  have cur := hj.prodMk (.refl cp)
  have ez : (g (s.site t 0), s.conormal 0) = (g (s.pt t), s.conormal 0) := by rw [site_zero]
  have hh : EqJet a (s.h g t) (s.h f u) 0 := by
    have h := (EqJet.refl hp.ham).comp_of_eq cur ez
    exact h
  have hv : EqJet a (s.G g t) (s.G f u) 0 := by
    have h := (EqJet.refl hp.vel.sp).comp_of_eq cur ez
    exact h
  have ej : jacmat (s.G g t) 0 = jacmat (s.G f u) 0 := by
    ext i j
    simp only [jacmat, Matrix.of_apply, pd, hv.fderiv_eq ha]
  have ey : (field g r t s).y = (field f r u s).y := by
    funext θ
    rw [y, field_B, field_A, hv.value, ej, ← field_A, ← field_B]
    rfl
  have ep : (field g r t s).P = (field f r u s).P := by
    have cy : ContDiffAt ℝ a (field f r u s).y 0 :=
      cd_y contDiffAt_const contDiffAt_id
    have ecut := (hh.sub (.refl (cq.dotProduct cy))).cut_eq
    have form (k : Met) (v : ℝ) : (field k r v s).P =
        Taylor.cut a (fun θ => s.h k v θ - s.q θ ⬝ᵥ (field k r v s).y θ) := by
      rw [field, P_mk]
      rfl
    rw [form, form, ey]
    exact ecut
  funext x
  rw [X, X, ep, ey, field_c, field_c, ehv]

lemma field_spin_eq (hg : DifferentiableAt ℝ g (s.pt t))
    (hp : Spin.Patch 0 (g (s.pt t)) (s.conormal 0)) (r : Rates) :
    (field g r t s).spin =
      Spin.turnJet 0 (g (s.pt t)) (fderiv ℝ g (s.pt t)) (s.conormal 0) - r.ω := by
  have h := turnVel_jet (q := s.slope) hg hp
  rw [field_spin, h]; rfl

lemma factory_eq_field (ha : 1 ≤ a) (hg : ContDiffAt ℝ a g (s.pt t))
    (hp : Probe s (g (s.pt t))) (r : Rates) :
    factory (tape a g (s.pt t), r, s) = field g r t s := by
  let f := fill (tape a g (s.pt t)) (s.pt 0)
  change field f r 0 s = _
  have hd := cdDiff (hg.of_le (by exact_mod_cast ha))
  have hf : DifferentiableAt ℝ f (s.pt 0) := cdDiff (cd_fill ..)
  have hj := slice_jet hg (s.pt 0)
  symm
  refine ext_X (field_slice ha hd hf hp hj r) ?_
  have e : g (s.pt t) = f (s.pt 0) := by
    simpa only [slice_zero, f] using hj.value
  rw [field_spin_eq hd hp.patch, field_spin_eq hf (e ▸ hp.patch), ← e]
  dsimp only [f]
  rw [fderiv_fill_tape ha hg]

lemma factory_slice (ha : 1 ≤ a) {T T' : Tape a} (ht : tapeOK T)
    (hs : s.OK) (he : T.1 = T'.1) (r : Rates) :
    (factory (T, r, s)).X = (factory (T', r, s)).X := by
  let y := s.pt 0
  have hp : Probe s (fill T y y) := probe hs (by rw [fill, sub_self]; exact ht)
  have eq : slice (fill T y) y = slice (fill T' y) y := by
    rw [slice_fill, slice_fill, he]
  have hj : EqJet a (slice (fill T y) y) (slice (fill T' y) y) 0 := by
    rw [eq]
    exact .refl (cd_slice (cd_fill ..))
  exact field_slice ha (cdDiff (cd_fill ..)) (cdDiff (cd_fill ..))
    (t := 0) (u := 0) hp hj r

end Jets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise-in-parameter differentiability in the second variable. -/
lemma cd_slice₂ {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {m : ℕ∞ω} {p : E} {q : F}
    {φ : E × F → G} (h : ContDiffAt ℝ m φ (p, q)) :
    ContDiffAt ℝ m (fun y => φ (p, y)) q :=
  h.comp q (contDiffAt_const.prodMk contDiffAt_id)

/-- The two terms accessing metric derivatives at the center. -/
lemma cd_force_turn {g : E → Met} {p : E} {z : E → V 4} {q : E → V 2}
    {m : ℕ∞ω} (hg : ContDiffAt ℝ (m + 1) (Function.uncurry g) (p, z p))
    (hz : ContDiffAt ℝ m z p) (hq : ContDiffAt ℝ m q p) (hs : Sliced (g p (z p))) :
    ContDiffAt ℝ m (fun x => force (g x) (z x) (tx 1 (q x))) p ∧
      ContDiffAt ℝ m (fun x => turnVel (g x) (z x) (q x)) p := by
  have hc : ContDiffAt ℝ m (fun x => g x (z x)) p :=
    (hg.of_le le_self_add).comp p (g := Function.uncurry g) (contDiffAt_id.prodMk hz)
  have hd := hg.fderiv hz le_rfl
  have hq' : ContDiffAt ℝ m (fun x => tx 1 (q x)) p := contDiffAt_const.tx hq
  have hn : tx 1 (q p) 0 ≠ 0 := one_ne_zero
  have hk := (Spin.cd_kick hs (Spin.ne_zero_of_patch hn) _).comp p
    (hc.prodMk (hd.prodMk hq'))
  have ht := (Spin.cd_turnJet hs hn _).comp p (hc.prodMk (hd.prodMk hq'))
  have hp := (hc.prodMk hq').continuousAt.eventually (Spin.patch hs hn).eventually
  have hd' : ∀ᶠ x in 𝓝 p, DifferentiableAt ℝ (g x) (z x) := by
    have h1 := hg.of_le (show 1 ≤ _ from le_add_self)
    filter_upwards [(contDiffAt_id.prodMk hz).continuousAt.eventually (h1.eventually (by simp))]
      with x hx
    exact cdDiff (cd_slice₂ hx)
  exact ⟨hk.congr_of_eventuallyEq
      ((hd'.and hp).mono fun _ h => Spin.force_eq_kick h.1 (cdDiff h.2.ham)),
    ht.congr_of_eventuallyEq ((hd'.and hp).mono fun _ h => turnVel_jet h.1 h.2)⟩

/-- Smooth data give smooth field. -/
lemma smooth_field {p : E} {s : E → Slot a} {t : E → ℝ} {g : E → Met} {r : E → Rates}
    (hg : ContDiffAt ℝ ∞ (Function.uncurry g) (p, (s p).pt (t p)))
    (hr : ContDiffAt ℝ ∞ r p) (ht : ContDiffAt ℝ ∞ t p) (hs : ContDiffAt ℝ ∞ s p)
    (ho : (s p).OK) (hl : Sliced (g p ((s p).pt (t p)))) :
    ContDiffAt ℝ ∞ (fun x => field (g x) (r x) (t x) (s x)) p := by
  let u (x : E) := field (g x) (r x) (t x) (s x)
  have on : OnSheet ∞ (fun x => s x.1) (fun x => g x.1)
      (fun x => t x.1) Prod.snd (p, 0) := by
    rw [← site_zero] at hg hl
    have cs := hs.comp (p, (0 : V 2)) contDiffAt_fst
    have ct := ht.comp (p, (0 : V 2)) contDiffAt_fst
    have cx := contDiffAt_fst.prodMk (ct.tx (cd_profile cs contDiffAt_snd))
    exact ⟨cs, contDiffAt_snd, ho, hg.comp (p, 0) (g := Function.uncurry g) cx, hl⟩
  have cg : ContDiffAt ℝ ∞
      (Function.uncurry (fun x => (s x).G (g x) (t x))) (p, 0) := on.G
  have cb : ContDiffAt ℝ ∞ (fun x => (u x).B) p :=
    cg.comp p (contDiffAt_id.prodMk contDiffAt_const)
  have cj : ContDiffAt ℝ ∞ (fun x => jacmat ((s x).G (g x) (t x)) 0) p := by
    have cd := cg.fderiv (m := ∞) (contDiffAt_const (c := 0)) (by simp)
    exact contDiffAt_matrix.mpr fun i j =>
      contDiffAt_pi.mp (cd.clm_apply (contDiffAt_const (c := Pi.single j 1))) i
  have cm : ContDiffAt ℝ ∞ (fun x => Matrix.diagonal (r x).b) p := by
    refine contDiffAt_matrix.mpr fun i j => ?_
    by_cases h : i = j
    · subst j
      simp only [Matrix.diagonal_apply_eq]
      exact contDiffAt_pi.mp (Rates.contDiff_b.contDiffAt.comp p hr) i
    · simp only [Matrix.diagonal_apply_ne _ h]
      exact contDiffAt_const
  have ca : ContDiffAt ℝ ∞ (fun x => (u x).A) p :=
    cj.sub ((contDiff_A.contDiffAt.comp p hs).matrix_mul cm)
  have cy : ContDiffAt ℝ ∞ (fun x => (u x.1).y x.2) (p, 0) :=
    (cb.comp (p, 0) contDiffAt_fst).add
      ((ca.comp (p, 0) contDiffAt_fst).matrix_mulVec contDiffAt_snd)
  obtain ⟨cf, cw⟩ := cd_force_turn (hg.of_le (by simp)) (cd_pt hs ht)
    (cd_slope hs ho) hl
  have cv : ContDiffAt ℝ ∞ (fun x => (s x).hv (g x) (t x) 0) p := by
    simp only [hv, profile_zero]
    exact (contDiffAt_pi.mp cf 0).neg
  refine contDiffAt_pi.mpr ?_
  intro i
  cases i with
  | ang j =>
      have hh := on.ham.sub (on.q.dotProduct cy)
      exact cd_coeff (k := ∞) hh j.val (by rw [← WithTop.coe_natCast, ← WithTop.coe_add]; simp)
  | scale =>
      exact (contDiff_c.contDiffAt.comp p hs).mul
        (cv.sub (Rates.contDiff_κ.contDiffAt.comp p hr))
  | move j => exact contDiffAt_pi.mp cb j
  | mat i j => exact contDiffAt_matrix.mp ca i j
  | spin => exact cw.sub (Rates.contDiff_ω.contDiffAt.comp p hr)

lemma smooth_factory {T : Tape a} (ht : tapeOK T) (r : Rates) {s : Slot a} (hs : s.OK) :
    ContDiffAt ℝ ∞ factory (T, r, s) := by
  let g (v : Tape a × Rates × Slot a) : Met := fill v.1 (v.2.2.pt 0)
  refine smooth_field (p := (T, r, s)) (g := g) (s := fun x => x.2.2)
    ?_ contDiffAt_snd.fst (contDiffAt_const (c := 0)) contDiffAt_snd.snd hs ?_
  · exact cd_fake contDiffAt_fst.fst
      (contDiffAt_snd.sub (cd_pt contDiffAt_fst.snd.snd contDiffAt_const))
  · change Sliced (fake T (s.pt 0 - s.pt 0))
    rw [sub_self]
    exact ht

/-! ## Linearization on an ambient open set -/

abbrev Input (a : ℕ) := Tape a × Rates × Slot a

structure Active (v : Input a) : Prop where
  probe : Probe v.2.2 (fake v.1 0)
  cd : ContDiffAt ℝ 1 factory v

lemma Active.eventually {v : Input a} (h : Active v) : ∀ᶠ w in 𝓝 v, Active w := by
  have hc : ContDiffAt ℝ 0 (fun w => (w.2.2, fake w.1 0)) v :=
    contDiffAt_snd.snd.prodMk (cd_fake contDiffAt_fst contDiffAt_const)
  filter_upwards [hc.continuousAt.eventually h.probe.eventually, h.cd.eventually (by simp)]
    with w hp hd
  exact ⟨hp, hd⟩

def input (g : Met) (r : Rates) (t : ℝ) (s : Slot a) : Input a :=
  (tape a g (s.pt t), r, s)

def dpt (w : Slot a) : V 4 := tx 0 (w.X 0)

def dInput (g : Met) (t : ℝ) (s : Slot a) (k : Met) (d : Rates) (w : Slot a) : Input a :=
  (tape a k (s.pt t) + fderiv ℝ (tape a g) (s.pt t) (dpt w), d, w)

lemma lin_dpt : IsLinearMap ℝ (dpt (a := a)) where
  map_add w w' := by rw [dpt, dpt, dpt, (lin_X _).map_add, ← tx_add, add_zero]
  map_smul c w := by rw [dpt, dpt, (lin_X _).map_smul, ← tx_smul, mul_zero]

lemma deriv_pt {s : ℝ → Slot a} {w : Slot a} {x : ℝ} (hs : HasDerivAt s w x) (t : ℝ) :
    HasDerivAt (fun y => (s y).pt t) (dpt w) x :=
  (hasDerivAt_const ..).tx (lin_hasDerivAt (lin_X _) hs)

section
variable {s : Slot a} {t : ℝ} {g k : Met} {r : Rates}

lemma smooth_input (hs : s.OK) (hg : Sliced (g (s.pt t))) (r : Rates) :
    ContDiffAt ℝ ∞ factory (input g r t s) :=
  smooth_factory (by rw [tapeOK, fake_zero]; exact hg) r hs

lemma active (hs : s.OK) (hg : Sliced (g (s.pt t))) (r : Rates) :
    Active (input g r t s) :=
  ⟨probe hs (by dsimp only [input]; rwa [fake_zero]),
   (smooth_input hs hg r).of_le (by simp)⟩

lemma Good.active (hg : Good g t s) (r : Rates) : Active (input g r t s) :=
  Frame.active hg.ok hg.reg.sliced r

namespace Active
variable (h : Active (input g r t s)) (ha : 1 ≤ a)
include h ha

lemma field_eq (hg : ContDiffAt ℝ a g (s.pt t)) :
    field g r t s = factory (input g r t s) :=
  (factory_eq_field ha hg (by simpa only [input, fake_zero] using h.probe) r).symm

lemma along_field {g' : ℝ → Met} {t' : ℝ → ℝ} {s' : ℝ → Slot a}
    {r' : ℝ → Rates} {x : ℝ} {v : Input a}
    (hg : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ a (g' y) ((s' y).pt (t' y)))
    (hd : HasDerivAt (fun y => input (g' y) (r' y) (t' y) (s' y)) v x)
    (e : input (g' x) (r' x) (t' x) (s' x) = input g r t s) :
    HasDerivAt (fun y => field (g' y) (r' y) (t' y) (s' y))
      (fderiv ℝ factory (input g r t s) v) x := by
  apply (along (cdDiff h.cd) hd e).congr_of_eventuallyEq
  rw [← e] at h
  filter_upwards [hd.continuousAt.eventually h.eventually, hg] with y hy hcy
  exact hy.field_eq ha hcy

variable (hg : ContDiffAt ℝ (a + 1 : ℕ) g (s.pt t))
  (hk : ContDiffAt ℝ a k (s.pt t)) (d : Rates) (w : Slot a)
include hg hk

lemma line :
    HasDerivAt (fun x : ℝ => field (g + x • k) (r + x • d) t (s + x • w))
      (fderiv ℝ factory (input g r t s) (dInput g t s k d w)) 0 := by
  let l (x : ℝ) : Slot a := s + x • w
  have hl : HasDerivAt l w 0 := by
    simpa only [one_smul, l] using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add s
  have hr : HasDerivAt (fun x : ℝ => r + x • d) d 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add r
  have e : l 0 = s := by simp [l]
  rw [← e] at hg hk
  have hp := deriv_pt hl t
  refine h.along_field ha ?_ ?_ (by simp)
  · filter_upwards [hp.continuousAt.eventually
      ((hg.eventually (by simp)).and (hk.eventually (by simp)))] with x hx
    exact (hx.1.of_le (Nat.cast_le.mpr (by omega))).add
      ((contDiffAt_const (c := x)).smul hx.2)
  · have ht := hd_linear ha hp hg hk
    rw [e] at ht
    exact ht.prodMk (hr.prodMk hl)

lemma lin_eq :
    lin g r t s k d w = fderiv ℝ factory (input g r t s) (dInput g t s k d w) :=
  (h.line ha hg hk d w).deriv

end Active

lemma Good.cd1 (hg : Good g t s) : ContDiffAt ℝ (a + 1 : ℕ) g (s.pt t) :=
  hg.cd.of_le (Nat.cast_le.mpr (by omega))

lemma Good.lin_eq (hg : Good g t s) (ha : 1 ≤ a) (hk : ContDiffAt ℝ a k (s.pt t))
    (r d : Rates) (w : Slot a) :
    lin g r t s k d w = fderiv ℝ factory (input g r t s) (dInput g t s k d w) :=
  (hg.active r).lin_eq ha hg.cd1 hk d w

lemma Good.lin_add (hg : Good g t s) (ha : 1 ≤ a)
    {k' : Met} (hk : ContDiffAt ℝ a k (s.pt t)) (hk' : ContDiffAt ℝ a k' (s.pt t))
    (r d d' : Rates) (w w' : Slot a) :
    lin g r t s (k+k') (d+d') (w+w') = lin g r t s k d w + lin g r t s k' d' w' := by
  rw [hg.lin_eq ha (k := k + k') (hk.add hk'), hg.lin_eq ha hk, hg.lin_eq ha hk', ← map_add]
  unfold dInput
  rw [lin_dpt.map_add, tape_add ha hk hk', map_add, add_add_add_comm]
  rfl

lemma Good.lin_smul (hg : Good g t s) (ha : 1 ≤ a) (hk : ContDiffAt ℝ a k (s.pt t))
    (r d : Rates) (w : Slot a) (c : ℝ) :
    lin g r t s (c • k) (c • d) (c • w) = c • lin g r t s k d w := by
  have hk' : ContDiffAt ℝ a (c • k) (s.pt t) := (contDiffAt_const (c := c)).smul hk
  rw [hg.lin_eq ha hk', hg.lin_eq ha hk, ← map_smul]
  unfold dInput
  rw [lin_dpt.map_smul, tape_smul, map_smul, ← smul_add]
  rfl

end

lemma path_deriv (ha : 1 ≤ a) {g : ℝ → Met} {k : Met} {s : ℝ → Slot a} {r : ℝ → Rates}
    {w : Slot a} {d : Rates} {t y : ℝ} (hg : Good (g y) t (s y))
    (hc : ContDiffAt ℝ (a + 1 : ℕ) (fun x => g x.1 x.2) (y, (s y).pt t))
    (hk : ∀ᶠ z in 𝓝 ((s y).pt t), HasDerivAt (fun x => g x z) (k z) y)
    (hs : HasDerivAt s w y) (hr : HasDerivAt r d y) :
    HasDerivAt (fun x => field (g x) (r x) t (s x)) (lin (g y) (r y) t (s y) k d w) y := by
  have hv : Vary a (fun x => g x.1 x.2) id y k ((s y).pt t) :=
    ⟨hc, differentiableAt_id, hk⟩
  rw [hg.lin_eq ha hv.cd_velocity]
  have hp := deriv_pt hs t
  refine (hg.active _).along_field ha ?_ ((Tape.hd ha hp hv).prodMk (hr.prodMk hs)) rfl
  filter_upwards [(continuousAt_id.prodMk_nhds hp.continuousAt).eventually
    (hc.eventually (by simp))] with x hx
  exact (cd_slice₂ hx).of_le (Nat.cast_le.mpr (by omega))

/-! ## Convergence -/

namespace TC

variable {n : ℕ} {ι : Type*} {l : Filter ι} {x : E}
  {gi : ι → E → Met} {g : E → Met}

lemma ev_cd {m p : ℕ} {zi : ι → E → V 4} {z : E → V 4}
    (hz : TendsCAt n l zi z x)
    (hg : TendsCAt m l (fun i y => gi i y.1 y.2) (fun y => g y.1 y.2) (x, z x)) (hp : p ≤ m) :
    (∀ᶠ y in l ×ˢ 𝓝 x, ContDiffAt ℝ p (gi y.1 y.2) (zi y.1 y.2)) ∧
    (∀ᶠ y in 𝓝 x, ContDiffAt ℝ p (g y) (z y)) := by
  have h := tendsCAt_id.prodMk hz
  have hg' := hg.of_le (Nat.cast_le.mpr hp)
  constructor
  · filter_upwards [(tendsto_fst.prodMk h.tendsto).eventually
      (hg'.eventually_contDiffAt le_rfl (by simp))] with y hy
    exact cd_slice₂ hy
  · filter_upwards [h.contDiffAt.continuousAt.eventually
      (hg'.contDiffAt.eventually (by simp))] with y hy
    exact cd_slice₂ hy

variable (ha : 1 ≤ a)
  {ti : ι → E → ℝ} {t : E → ℝ}
  {ri : ι → E → Rates} {r : E → Rates}
  {si : ι → E → Slot a} {s : E → Slot a}
  (ht : TendsCAt n l ti t x) (hr : TendsCAt n l ri r x) (hs : TendsCAt n l si s x)

include ht hs

lemma pt :
    TendsCAt n l (fun i y => (si i y).pt (ti i y)) (fun y => (s y).pt (t y)) x := by
  have h : ContDiffAt ℝ n (fun z => z.1.pt z.2) (s x, t x) :=
    cd_pt contDiffAt_fst contDiffAt_snd
  exact (hs.prodMk ht).andThen h.tendsCAt

include hr ha

section
variable (hc : TendsCAt (n + a : ℕ) l (fun i y => gi i y.1 y.2)
  (fun y => g y.1 y.2) (x, (s x).pt (t x)))
include hc

lemma tc_input :
    TendsCAt n l (fun i y => input (gi i y) (ri i y) (ti i y) (si i y))
      (fun y => input (g y) (r y) (t y) (s y)) x :=
  ((tendsCAt_id.prodMk (pt ht hs)).andThen (Tape.tc ha hc)).prodMk (hr.prodMk hs)

lemma tc_field (hg : Sliced (g x ((s x).pt (t x)))) (ho : (s x).OK) :
    TendsCAt n l (fun i y => field (gi i y) (ri i y) (ti i y) (si i y))
      (fun y => field (g y) (r y) (t y) (s y)) x := by
  have hz := tc_input ha ht hr hs hc
  have hf := (smooth_input ho hg (r x)).of_le (show (n : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
  obtain ⟨hci, hc₀⟩ := ev_cd (pt ht hs) hc (Nat.le_add_left a n)
  have hp := (active ho hg (r x)).eventually
  apply (hz.andThen hf.tendsCAt).congr
  · filter_upwards [hz.tendsto.eventually hp, hci] with y hy hcy
    exact (hy.field_eq ha hcy).symm
  · filter_upwards [hz.contDiffAt.continuousAt.eventually hp, hc₀] with y hy hcy
    exact (hy.field_eq ha hcy).symm

end

lemma tc_lin
    (hc : TendsCAt (n + a + 1 : ℕ) l (fun i y => gi i y.1 y.2)
      (fun y => g y.1 y.2) (x, (s x).pt (t x)))
    (hg : Sliced (g x ((s x).pt (t x)))) (ho : (s x).OK)
    {ki : ι → E → Met} {k : E → Met}
    {di : ι → E → Rates} {d : E → Rates} {wi : ι → E → Slot a} {w : E → Slot a}
    (hk : TendsCAt (n + a : ℕ) l (fun i y => ki i y.1 y.2)
      (fun y => k y.1 y.2) (x, (s x).pt (t x)))
    (hd : TendsCAt n l di d x) (hw : TendsCAt n l wi w x) :
    TendsCAt n l (fun i y => lin (gi i y) (ri i y) (ti i y) (si i y)
      (ki i y) (di i y) (wi i y))
      (fun y => lin (g y) (r y) (t y) (s y) (k y) (d y) (w y)) x := by
  have hp := pt ht hs
  have hz := tc_input ha ht hr hs (hc.of_le (Nat.cast_le.mpr (Nat.le_succ _)))
  obtain ⟨hci, hc₀⟩ := ev_cd hp hc (show a + 1 ≤ _ by omega)
  obtain ⟨hki, hk₀⟩ := ev_cd hp hk (Nat.le_add_left a n)
  rw [show n + a + 1 = n + 1 + a by omega] at hc
  have hv : TendsCAt n l (fun i y => dInput (gi i y) (ti i y) (si i y)
      (ki i y) (di i y) (wi i y))
      (fun y => dInput (g y) (t y) (s y) (k y) (d y) (w y)) x := by
    have hb := tendsCAt_id.prodMk hp
    have h1 := hb.andThen (Tape.tc ha hk)
    have h2 := hb.andThen ((Tape.tc ha hc).fderiv2 (by simp))
    have h3 := hw.andThen (lin_contDiff lin_dpt).contDiffAt.tendsCAt
    have h4 := (h1.add (h2.clm_apply h3)).prodMk (hd.prodMk hw)
    exact h4
  have hf := (smooth_input ho hg (r x)).fderiv_right
    (show (n : ℕ∞ω) + 1 ≤ ∞ by rw [← Nat.cast_one, ← Nat.cast_add]; exact WithTop.coe_le_coe.mpr le_top)
  have he := (active ho hg (r x)).eventually
  apply ((hz.andThen hf.tendsCAt).clm_apply hv).congr
  · filter_upwards [hz.tendsto.eventually he, hci, hki] with y hy hcy hky
    exact (hy.lin_eq ha hcy hky _ _).symm
  · filter_upwards [hz.contDiffAt.continuousAt.eventually he, hc₀, hk₀] with y hy hcy hky
    exact (hy.lin_eq ha hcy hky _ _).symm

end TC

/-! ## Time translation -/

variable {g : Met} {t P : ℝ} {s : Slot a}

lemma Slot.pt_add (s : Slot a) (t P : ℝ) : s.pt (t + P) = s.pt t + tx P 0 := by
  rw [Slot.pt, Slot.pt, ← tx_add, add_zero]

lemma tape_shift (a : ℕ) (P : ℝ) (g : Met) :
    tape a (shift P g) = shift P (tape a g) :=
  funext fun z => tape_translate a g z _

lemma input_shift (P : ℝ) (g : Met) (r : Rates) (t : ℝ) (s : Slot a) :
    input (shift P g) r t s = input g r (t + P) s := by
  rw [input, input, pt_add, tape_shift]; rfl

lemma cd_shift_pt {m : ℕ∞ω} (hg : ContDiffAt ℝ m g (s.pt (t + P))) :
    ContDiffAt ℝ m (shift P g) (s.pt t) := by
  rw [pt_add] at hg
  exact hg.comp (s.pt t) (contDiffAt_id.add contDiffAt_const)

lemma Good.shifted (hg : Good g (t + P) s) : Good (shift P g) t s :=
  ⟨hg.ok, by rw [regular_shift, ← pt_add]; exact hg.reg, cd_shift_pt hg.cd⟩

lemma Good.cd₀ (hg : Good g t s) : ContDiffAt ℝ a g (s.pt t) :=
  hg.cd.of_le (Nat.cast_le.mpr (by omega))

lemma Good.field_shift (hg : Good g (t + P) s) (ha : 1 ≤ a) (r : Rates) :
    field (shift P g) r t s = field g r (t + P) s := by
  rw [(hg.shifted.active r).field_eq ha hg.shifted.cd₀,
    (hg.active r).field_eq ha hg.cd₀, input_shift]

lemma Good.lin_shift (hg : Good g (t + P) s) (ha : 1 ≤ a)
    {k : Met} (hk : ContDiffAt ℝ a k (s.pt (t + P))) (r d : Rates) (w : Slot a) :
    lin (shift P g) r t s (shift P k) d w = lin g r (t + P) s k d w := by
  rw [hg.shifted.lin_eq ha (cd_shift_pt hk), hg.lin_eq ha hk, input_shift,
    dInput, dInput, tape_shift, tape_shift, pt_add]
  unfold shift
  rw [fderiv_comp_add_right]

/-! ## API -/

private lemma one_le {a : ℕ} (ha : 2 ≤ a) : 1 ≤ a := by omega

theorem instantImpl [CurvatureAPI] [ConformalAPI] : InstantAPI where
  fake_tape := Tape.fake_zero
  cd_factory _ := fun ht => fun r => fun hs => smooth_factory ht r hs
  factory_tape ha := fun hs => fun hg hc => factory_eq_field (one_le ha) hc (probe hs hg)
  factory_X ha := fun hs => fun ht => fun he => factory_slice (one_le ha) ht hs he
  field_addSpin := field_addSpin_eq
  field_dilate ha := fun hg => fun r => fun hd => hg.field_dilate (one_le ha) hd r
  field_conformal ha := fun hg hf he r => by
    refine ext_X (hg.field_conformal_X hf (one_le ha) he r) ?_
    rw [field_spin, field_spin, turnVel_conformal hf.reg hg.reg he]
  field_ham_shift ha := fun hg => fun hf => fun he => hg.field_ham_shift hf (one_le ha) he
  field_shift ha := fun hg => hg.field_shift (one_le ha)
  lin_factory ha := fun hg hk r d w => hg.lin_eq (one_le ha) hk r d w
  lin_add ha := fun hg => hg.lin_add (one_le ha)
  lin_smul ha := fun hg => hg.lin_smul (one_le ha)
  field_hasDerivAt ha := fun hg hk r d w => by
    rw [hg.lin_eq (one_le ha) hk]
    exact (hg.active r).line (one_le ha) hg.cd1 hk d w
  field_path_deriv ha := fun hg => path_deriv (one_le ha) hg
  tendsCAt_tape ha := fun hg => Tape.tc (one_le ha) hg
  tendsCAt_field ha := fun ht hr hs => TC.tc_field (one_le ha) ht hr hs
  tendsCAt_lin ha := fun ht hr hs hc hg ho hk hd hw =>
    TC.tc_lin (one_le ha) ht hr hs hc hg ho hk hd hw
  field_HGood ha := fun hg => fun hu => (hg.law (one_le ha) hu).hgood hg
  targets ha := fun hg => fun hu => fun hc he =>
    (hg.law (one_le ha) hu).targets (one_le ha) hg hc he
  wav_field ha := fun hg => fun hu => (hg.law (one_le ha) hu).wav_ray hg
  kinematic ha := fun hg => fun hs => fun hu => (hg.law (one_le ha) hu).kinematic ha hg hs
  col_fst hs := hs.col_fst
  taut_col hs := hs.taut_col
  dtaut_col hs := hs.dtaut_col

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Frame.instantImpl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame
