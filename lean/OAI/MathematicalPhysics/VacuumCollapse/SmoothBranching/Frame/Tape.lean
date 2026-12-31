module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Profile
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps

/-!
# Parametric jets and frame tape

We use spatial derivatives as a finite-dimensional intermediary
to compute the field. The tape consists of Taylor coefficients on
a spatial slice and the time derivative at one point.

Here are a few tools for differentiating with parameters and for
convergence of such tapes.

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

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma hd_eval {g : ℝ → E →L[ℝ] F} {t : ℝ} {d : E →L[ℝ] F}
    (hg : HasDerivAt g d t) (x : E) : HasDerivAt (fun y => g y x) (d x) t := by
  simpa only [map_zero, add_zero] using hg.clm_apply (hasDerivAt_const _ x)

section Parametric
variable {κ : Type*} [Fintype κ] [DecidableEq κ] {k m : ℕ∞ω}

section
variable {ι : Type*} {l : Filter ι} {fi : ι → E × (κ → ℝ) → F} {f : E × (κ → ℝ) → F}

lemma tc_pds {p : E × (κ → ℝ)} (hf : TendsCAt m l fi f p)
    (s : List κ) (h : k + s.length ≤ m) :
    TendsCAt k l (fun i x => pds s (fun y => fi i (x.1, y)) x.2)
      (fun x => pds s (fun y => f (x.1, y)) x.2) p := by
  induction s generalizing k with
  | nil => exact hf.of_le (by simpa using h)
  | cons i s ih =>
    have h' : k + 1 + s.length ≤ m := by
      rw [add_assoc, add_comm 1, ← Nat.cast_one, ← Nat.cast_add]
      exact h
    exact ((ih h').fderiv2 le_rfl).clm_apply
      (tendsCAt_const (c₀ := Pi.single i 1) tendsto_const_nhds)

lemma tc_coeff {z : E} (hf : TendsCAt m l fi f (z, 0))
    (s : Multiset κ) (h : k + s.card ≤ m) :
    TendsCAt k l (fun i x => Taylor.coeff (fun y => fi i (x, y)) s)
      (fun x => Taylor.coeff (fun y => f (x, y)) s) z := by
  have hk : k + s.toList.length ≤ m := by simpa using h
  exact (tendsCAt_id.prodMk (tendsCAt_const (c₀ := (0 : κ → ℝ)) tendsto_const_nhds)).andThen
    (tc_pds hf s.toList hk)

end

lemma cd_pds {p : E × (κ → ℝ)} {f : E × (κ → ℝ) → F} (hf : ContDiffAt ℝ m f p)
    (s : List κ) (h : k + s.length ≤ m) :
    ContDiffAt ℝ k (fun x => pds s (fun y => f (x.1, y)) x.2) p :=
  (tc_pds (hf.tendsCAt (l := pure ())) s h).contDiffAt

lemma cd_coeff {z : E} {f : E × (κ → ℝ) → F} (hf : ContDiffAt ℝ m f (z, 0))
    (s : Multiset κ) (h : k + s.card ≤ m) :
    ContDiffAt ℝ k (fun x => Taylor.coeff (fun y => f (x, y)) s) z :=
  (tc_coeff (hf.tendsCAt (l := pure ())) s h).contDiffAt

/-- Path of functions, jointly smooth modulo the path parameter.
The path itself only needs a derivative at the given point.
Then spatial differentiation commutes with path differentiation. -/
structure Vary (n : ℕ) (φ : E × (κ → ℝ) → F) (p : ℝ → E) (t : ℝ)
    (w : (κ → ℝ) → F) (x : κ → ℝ) : Prop where
  cd : ContDiffAt ℝ (n + 1 : ℕ) φ (p t, x)
  path : DifferentiableAt ℝ p t
  deriv : ∀ᶠ y in 𝓝 x, HasDerivAt (fun z => φ (p z, y)) (w y) t

namespace Vary

variable {n : ℕ} {φ : E × (κ → ℝ) → F} {p : ℝ → E} {t : ℝ} {w : (κ → ℝ) → F} {x : κ → ℝ}

section
omit [DecidableEq κ]

lemma mono (h : Vary n φ p t w x) {m : ℕ} (hm : m ≤ n) : Vary m φ p t w x :=
  ⟨h.cd.of_le (Nat.cast_le.mpr (by omega)), h.path, h.deriv⟩

lemma eventually (h : Vary n φ p t w x) : ∀ᶠ y in 𝓝 x, Vary n φ p t w y := by
  have ht : Tendsto (fun y => (p t, y)) (𝓝 x) (𝓝 (p t, x)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [ht.eventually (h.cd.eventually (by simp)), h.deriv.eventually_nhds]
    with y hc hd
  exact ⟨hc, h.path, hd⟩

lemma fderiv_eq (h : Vary n φ p t w x) :
    w x = fderiv ℝ φ (p t, x) (_root_.deriv p t, 0) :=
  h.deriv.self_of_nhds.unique
    (along (h.cd.differentiableAt (by simp)) (h.path.hasDerivAt.prodMk (hasDerivAt_const ..)) rfl)

lemma cd_velocity (h : Vary n φ p t w x) : ContDiffAt ℝ n w x := by
  have hf := h.cd.fderiv_right (m := (n : ℕ∞ω)) (by simp)
  exact ((hf.comp _ (contDiffAt_const.prodMk contDiffAt_id)).clm_apply
    contDiffAt_const).congr_of_eventuallyEq (h.eventually.mono fun _ hy => hy.fderiv_eq)

end

lemma hd_pd (h : Vary 1 φ p t w x) (i : κ) :
    HasDerivAt (fun z => pd i (fun y => φ (p z, y)) x) (pd i w x) t := by
  have hf := cdDiff (h.cd.fderiv_right (by exact le_rfl))
  let v : E × (κ → ℝ) := (_root_.deriv p t, 0)
  let u : E × (κ → ℝ) := (0, Pi.single i 1)
  have hw : pd i w x = fderiv ℝ (fderiv ℝ φ) (p t, x) u v := by
    obtain ⟨c, e, hc⟩ := exists_curve x u.2
    have hd := hd_eval (along hf ((hasDerivAt_const _ (p t)).prodMk hc)
      (by rw [← e])) v
    apply (along (h.cd_velocity.differentiableAt (by simp)) hc e.symm).unique
    exact hd.congr_of_eventuallyEq
      ((hc.continuousAt.tendsto.mono_right (le_of_eq (congrArg nhds e.symm))).eventually
        (h.eventually.mono fun _ hy => hy.fderiv_eq))
  rw [hw, h.cd.isSymmSndFDerivAt (by simp) u v]
  have hc := h.path.hasDerivAt.prodMk (hasDerivAt_const t x)
  have hd := hd_eval (along hf hc rfl) u
  apply hd.congr_of_eventuallyEq
  filter_upwards [hc.continuousAt.eventually (h.cd.eventually (by simp))] with z hz
  exact partial_right (hz.differentiableAt (by simp)) _

lemma hd_pds (h : Vary n φ p t w x) {s : List κ} (hs : s.length ≤ n) :
    HasDerivAt (fun z => pds s (fun y => φ (p z, y)) x) (pds s w x) t := by
  induction s generalizing x with
  | nil => exact h.deriv.self_of_nhds
  | cons i s ih =>
    rw [List.length_cons] at hs
    have h' : Vary 1 (fun z => pds s (fun y => φ (z.1, y)) z.2) p t (pds s w) x :=
      ⟨cd_pds h.cd s (by rw [← Nat.cast_add, Nat.cast_le]; omega),
       h.path, h.eventually.mono fun _ hy => ih hy (by omega)⟩
    exact h'.hd_pd i

lemma hd_coeff (h : Vary n φ p t w 0) {s : Multiset κ} (hs : s.card ≤ n) :
    HasDerivAt (fun z => Taylor.coeff (fun y => φ (p z, y)) s) (Taylor.coeff w s) t :=
  h.hd_pds (s := s.toList) (by simpa using hs)

end Vary
end Parametric

namespace Tape
variable {a : ℕ} {g k : Met} {z : V 4} {m : ℕ∞ω}

/-- Spatial slice in recentered coordinates. -/
def slice (g : Met) (z : V 4) (x : V 3) : Mat 4 4 := g (z + tx 0 x)

lemma cd_slice (hg : ContDiffAt ℝ m g z) : ContDiffAt ℝ m (slice g z) 0 := by
  have he : z + tx 0 0 = z := by simp
  exact ContDiffAt.comp _ (he.symm ▸ hg)
    ((contDiffAt_const (c := z)).add ((contDiffAt_const (c := 0)).tx contDiffAt_id))

@[simp]
lemma slice_zero : slice g z 0 = g z := by simp [slice]

lemma fderiv_slice (hg : DifferentiableAt ℝ g z) (v : V 3) :
    fderiv ℝ (slice g z) 0 v = fderiv ℝ g z (tx 0 v) := by
  have e : z + tx 0 0 = z := by simp
  have hi : DifferentiableAt ℝ (fun y => z + tx 0 y) 0 :=
    cdDiff (contDiffAt_const.add (contDiffAt_const.tx contDiffAt_id))
  have hd : DifferentiableAt ℝ (slice g z) 0 :=
    DifferentiableAt.comp _ (by rwa [e]) hi (g := g)
  obtain ⟨c, ec, hc⟩ := exists_curve (0 : V 3) v
  exact (along hd hc ec.symm).unique
    (along hg (((hasDerivAt_const _ 0).tx hc).const_add z) (by rw [← ec, e]))

/-- Realization of tape at center z. -/
def fill (T : Tape a) (z : V 4) : Met := fun y => fake T (y - z)

lemma slice_fill (T : Tape a) (z : V 4) : slice (fill T z) z = Taylor.unpack T.1 := by
  funext x
  simp [slice, fill, fake]

lemma slice_fill_tape (a : ℕ) (g : Met) (z y : V 4) :
    slice (fill (tape a g z) y) y = Taylor.cut a (slice g z) := by
  rw [slice_fill]
  exact Taylor.unpack_pack

lemma fake_zero (a : ℕ) (g : Met) (z : V 4) : fake (tape a g z) 0 = g z := by
  have h := congrFun (slice_fill_tape a g z 0) 0
  simpa only [slice_zero, fill, Taylor.cut_at_zero, sub_zero] using h

lemma slice_jet (hg : ContDiffAt ℝ a g z) (y : V 4) :
    EqJet a (slice g z) (slice (fill (tape a g z) y) y) 0 := by
  rw [slice_fill_tape]
  exact EqJet.cut (cd_slice hg)

lemma cd_fake {T : E → Tape a} {x : E → V 4} {p : E}
    (ht : ContDiffAt ℝ m T p) (hx : ContDiffAt ℝ m x p) :
    ContDiffAt ℝ m (fun u => fake (T u) (x u)) p := by
  have h := Taylor.contDiff_uncurry_unpack.contDiffAt.comp p (ht.fst.prodMk hx.sp)
  exact h.add ((contDiffAt_pi.mp hx 0).smul ht.snd)

lemma cd_fill (T : Tape a) (z y : V 4) : ContDiffAt ℝ m (fill T z) y :=
  cd_fake contDiffAt_const (contDiffAt_id.sub contDiffAt_const)

lemma pd_fill (T : Tape a) (z : V 4) : pd 0 (fill T z) z = T.2 := by
  rw [pd, ← tx_single_zero]
  have hp := ((hasDerivAt_id' 0).tx (n := 3) (hasDerivAt_const _ 0)).const_add z
  apply (along (cdDiff (cd_fill T z z)) hp (by simp)).unique
  simp only [fill, fake, add_sub_cancel_left, sp_tx, tx_zero]
  simpa only [one_smul] using
    ((hasDerivAt_id' (0 : ℝ)).smul_const T.2).const_add (Taylor.unpack T.1 0)

lemma fderiv_fill_tape (ha : 1 ≤ a) (hg : ContDiffAt ℝ a g z) (y : V 4) :
    fderiv ℝ (fill (tape a g z) y) y = fderiv ℝ g z := by
  let f := fill (tape a g z) y
  have ht : pd 0 f y = pd 0 g z := pd_fill _ _
  unfold pd at ht
  have df : DifferentiableAt ℝ f y := cdDiff (cd_fill ..)
  have dg : DifferentiableAt ℝ g z := cdDiff (hg.of_le (by exact_mod_cast ha))
  change fderiv ℝ f y = _
  apply ContinuousLinearMap.ext
  intro v
  have e : v 0 • Pi.single 0 1 + tx 0 (sp v) = v := by
    rw [← tx_single_zero, ← tx_smul, ← tx_add, mul_one, add_zero, smul_zero, zero_add, tx_sp]
  have hs : fderiv ℝ (slice g z) 0 = fderiv ℝ (slice f y) 0 :=
    (slice_jet hg y).fderiv_eq ha
  rw [← e, map_add, map_add, map_smul, map_smul, ht,
    ← fderiv_slice df, ← fderiv_slice dg, hs]

lemma tape_add (ha : 1 ≤ a) (hg : ContDiffAt ℝ a g z) (hk : ContDiffAt ℝ a k z) :
    tape a (g + k) z = tape a g z + tape a k z := by
  apply Prod.ext
  · funext s
    have hs := Nat.cast_le (α := ℕ∞ω) |>.mpr (Taylor.mem_through.mp s.prop)
    exact Taylor.coeff_add ((cd_slice hg).of_le hs) ((cd_slice hk).of_le hs)
  · have h : (a : ℕ∞ω) ≠ 0 := by simp; omega
    exact pd_add (hg.differentiableAt h) (hk.differentiableAt h)

lemma tape_smul (a : ℕ) (b : ℝ) (g : Met) (z : V 4) :
    tape a (b • g) z = b • tape a g z := by
  apply Prod.ext
  · funext s
    exact Taylor.coeff_const_smul (f := slice g z) (s := s.val) b
  · exact pd_const_smul b

lemma tape_translate (a : ℕ) (g : Met) (z b : V 4) :
    tape a (fun x => g (x + b)) z = tape a g (z + b) := by
  unfold tape pd
  rw [fderiv_comp_add_right]
  have e : (fun v => g (z + tx 0 v + b)) = (fun v => g (z + b + tx 0 v)) := by
    funext v
    rw [add_right_comm]
  rw [e]

/-! ## Dependence on parameters -/

lemma tc {n : ℕ} (ha : 1 ≤ a)
    {ι : Type*} {l : Filter ι} {gi : ι → E × V 4 → Mat 4 4} {g : E × V 4 → Mat 4 4}
    {x : E × V 4} (hg : TendsCAt (n + a : ℕ) l gi g x) :
    TendsCAt n l (fun i y => tape a (fun z => gi i (y.1, z)) y.2)
      (fun y => tape a (fun z => g (y.1, z)) y.2) x := by
  let p (z : (E × V 4) × V 3) : E × V 4 := (z.1.1, z.1.2 + tx 0 z.2)
  have hp : ContDiffAt ℝ (n + a : ℕ) p (x, 0) :=
    contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.add (contDiffAt_const.tx contDiffAt_snd))
  have e : p (x, 0) = x := by simp [p]
  have h := hp.tendsCAt.andThen (show TendsCAt _ _ _ _ _ from e.symm ▸ hg)
  unfold tape
  refine TendsCAt.prodMk (TendsCAt.pi fun s => tc_coeff h s.val ?_) ?_
  · rw [← Nat.cast_add, Nat.cast_le]
    exact Nat.add_le_add_left (Taylor.mem_through.mp s.prop) _
  · have hnk : (n : ℕ∞ω) + 1 ≤ (n + a : ℕ) := by
      rw [← Nat.cast_one, ← Nat.cast_add, Nat.cast_le]; omega
    exact (hg.fderiv2 hnk).clm_apply (tendsCAt_const (c₀ := Pi.single 0 1) tendsto_const_nhds)

lemma cd {n : ℕ} (ha : 1 ≤ a) {g : E × V 4 → Mat 4 4}
    {x : E × V 4} (hg : ContDiffAt ℝ (n + a : ℕ) g x) :
    ContDiffAt ℝ n (fun y => tape a (fun z => g (y.1, z)) y.2) x :=
  (tc ha (hg.tendsCAt (l := pure ()))).contDiffAt

lemma cd_tape {n : ℕ} (ha : 1 ≤ a) (hg : ContDiffAt ℝ (n + a : ℕ) g z) :
    ContDiffAt ℝ n (tape a g) z := by
  have h := cd ha (hg.comp ((0 : ℝ), z) contDiffAt_snd)
  exact h.comp z (contDiffAt_const.prodMk contDiffAt_id)

lemma continuousAt_tape (ha : 1 ≤ a) (hg : ContDiffAt ℝ a g z) :
    ContinuousAt (tape a g) z :=
  (cd_tape (n := 0) ha (by simpa using hg)).continuousAt

lemma diff_tape (ha : 1 ≤ a) (hg : ContDiffAt ℝ (a + 1 : ℕ) g z) :
    DifferentiableAt ℝ (tape a g) z := by
  rw [Nat.add_comm] at hg
  exact (cd_tape ha hg).differentiableAt (by simp)

lemma hd_fixed (ha : 1 ≤ a) {φ : E × V 4 → Mat 4 4} {p : ℝ → E} {t : ℝ}
    (h : Vary a φ p t k z) :
    HasDerivAt (fun x => tape a (fun y => φ (p x, y)) z) (tape a k z) t := by
  let q (y : V 3) := z + tx 0 y
  have hq : ContDiffAt ℝ (a + 1 : ℕ) q 0 :=
    contDiffAt_const.add (contDiffAt_const.tx contDiffAt_id)
  have e : q 0 = z := by simp [q]
  have hs : Vary a (fun x => φ (x.1, q x.2)) p t (slice k z) 0 := by
    rw [← e] at h
    have hd := contDiffAt_fst.prodMk (hq.comp (p t, 0) (f := Prod.snd) contDiffAt_snd)
    exact ⟨h.cd.comp (p t, 0) (f := fun x => (x.1, q x.2)) hd, h.path,
      hq.continuousAt.eventually h.deriv⟩
  unfold tape
  refine HasDerivAt.prodMk (hasDerivAt_pi.mpr ?_) ((h.mono ha).hd_pd 0)
  exact fun s => hs.hd_coeff (Taylor.mem_through.mp s.prop)

lemma hd (ha : 1 ≤ a) {φ : E × V 4 → Mat 4 4} {p : ℝ → E} {t : ℝ}
    {q : ℝ → V 4} {v : V 4} (hq : HasDerivAt q v t)
    (h : Vary a φ p t k (q t)) :
    HasDerivAt (fun x => tape a (fun y => φ (p x, y)) (q x))
      (tape a k (q t) + fderiv ℝ (tape a (fun y => φ (p t, y))) (q t) v) t := by
  let f (z : E × V 4) := tape a (fun y => φ (z.1, y)) z.2
  have hc := h.cd
  rw [Nat.add_comm] at hc
  have hf : DifferentiableAt ℝ f (p t, q t) :=
    (cd ha hc).differentiableAt (by simp)
  have hp := h.path.hasDerivAt
  have e := (hd_fixed ha h).unique (along hf (hp.prodMk (hasDerivAt_const t (q t))) rfl)
  have hd := along hf (hp.prodMk hq) rfl
  rw [partials hf, partial_left hf, ← e] at hd
  exact hd

lemma hd_smul {f : ℝ → F} (hf : ContinuousAt f 0) :
    HasDerivAt (fun x => x • f x) (f 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine (hf.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  simp [inv_smul_smul₀ (show x ≠ 0 from hx)]

lemma hd_linear (ha : 1 ≤ a) {q : ℝ → V 4} {v : V 4} (hq : HasDerivAt q v 0)
    (hg : ContDiffAt ℝ (a + 1 : ℕ) g (q 0)) (hk : ContDiffAt ℝ a k (q 0)) :
    HasDerivAt (fun x => tape a (g + x • k) (q x))
      (tape a k (q 0) + fderiv ℝ (tape a g) (q 0) v) 0 := by
  rw [add_comm]
  refine ((along (diff_tape ha hg) hq rfl).add
    (hd_smul ((continuousAt_tape ha hk).comp hq.continuousAt))).congr_of_eventuallyEq ?_
  have hg' := hg.of_le (Nat.cast_le.mpr (Nat.le_succ a))
  filter_upwards [hq.continuousAt.eventually
    ((hg'.eventually (by simp)).and (hk.eventually (by simp)))] with x hx
  rw [tape_add ha hx.1 (k := x • k) ((contDiffAt_const (c := x)).smul hx.2), tape_smul]
  rfl

end Tape

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame
