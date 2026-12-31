module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.DiskBasic
public import OAI.Analysis.AsymptoticField.StandardScale.FlowBounds
public import OAI.Analysis.AsymptoticField.StandardScale.Param

/-!
## Flows and Hamiltonian motions

On limited points, with AV regularity throughout. For motion by
a Hamiltonian of form Ω q + q³ R, the disk equation q evolves by
a linear scalar equation; thus we have an invertible regular factor
(`Sheet.evolve`). This lets us compose such motions.
-/

open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.StandardScale
open OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace HarmonicTransfer.Meridian.Disk

open Analysis.AsymptoticField
open scoped FastNormed FastCol FastAv

variable [Scale]

section

def AreaPath (G : 𝓡 → Plane → Plane) : Prop :=
  ∀ s, Limited s → ∀ x, Limited x → jac (G s) x = 1

/-! ### Area and transport -/

lemma jac_comp_av {f g : Plane → Plane} (hf : AvReg f) (hg : AvReg g)
    {x} (hx : Limited x) :
    jac (fun y => f (g y)) x = jac f (g x) * jac g x :=
  jac_comp (hf.reg (hg.limited hx)).diff (hg.reg hx).diff

variable {t : 𝓡}

attribute [local fun_prop] AvReg.ci

lemma solve_scalar {f r : 𝓡 → 𝓡} (hf : AvReg f) (hr : AvReg r)
    (hd : ∀ s, Limited s → deriv f s = r s * f s)
    (ht : Limited t) :
    Limited (intervalIntegral 0 t r) ∧ f t = f 0 * cexp (intervalIntegral 0 t r) := by
  have ha : AvReg (fun s => intervalIntegral 0 s r) := by disk_av
  refine ⟨ha.limited ht, ?_⟩
  let u s := cexp (-intervalIntegral 0 s r)
  have hu : AvReg u := by unfold u; disk_av
  have e : f t * u t = f 0 * u 0 := by
    refine endpoint (hf.mul hu) limited_zero ht fun s hs => ?_
    have du : deriv u s = u s * (-r s) := by
      have h := (ha.reg hs).diff.hasDerivAt
      rw [der_intervalIntegral hr limited_zero hs] at h
      exact ((hasDerivAt_cexp (ha.limited hs).neg.exp_ok).comp s h.neg).deriv
    disk_cd [hf.reg hs, hu.reg hs]
    rw [← deriv_as_dirDerivWithin, ← deriv_as_dirDerivWithin, hd s hs, du]
    ring
  simp [u] at e
  rw [← e, mul_assoc, ← cexp_add (ha.limited ht).neg.exp_ok (ha.limited ht).exp_ok]
  simp

structure Flows (V F : 𝓡 → Plane → Plane) : Prop where
  field : Av2 V
  av : Av2 F
  start : ∀ x, Limited x → F 0 x = x
  dt : ∀ t, Limited t → ∀ x, Limited x → deriv (fun s => F s x) t = V t (F t x)

namespace Flows

variable {V F : 𝓡 → Plane → Plane} {x : Plane}

lemma start_jac (h : Flows V F) (hx : Limited x) : jac (F 0) x = 1 :=
  (jac_congr ((Asymptotic.Limited.loc hx).mono fun y => h.start y)).trans (jac_id x)

lemma dt_jac (h : Flows V F) (ht : Limited t) (hx : Limited x) :
    deriv (fun s => jac (F s) x) t = div2 (V t) (F t x) * jac (F t) x := by
  rw [← div_rate (h.av.reg₂ ht hx), ← div_adj_comp ((h.av.right ht).reg hx)
    ((h.field.right ht).reg (h.av.lim ht hx))]
  exact div_congr ((Asymptotic.Limited.loc hx).mono fun y hy => congrArg _ (h.dt t ht y hy))

lemma fat_jac (h : Flows V F) (ht : Limited t) (hx : Limited x) : Fat (jac (F t) x) := by
  have hf := h.av
  have hv := h.field
  have hj : AvReg (fun s => jac (F s) x) := by disk_av
  have hd : AvReg (fun s => div2 (V s) (F s x)) := by disk_av
  obtain ⟨hi, he⟩ := solve_scalar hj hd (fun _ hs => h.dt_jac hs hx) ht
  rw [he, h.start_jac hx, one_mul]
  exact fat_exp hi

lemma transport (h : Flows V F) {ρ : 𝓡 → Plane → 𝓡} (hp : Av2 ρ)
    (he : ∀ t, Limited t → ∀ x, Limited x →
      deriv (fun s => ρ s x) t + div2 (fun y => ρ t y • V t y) x = 0)
    (ht : Limited t) (hx : Limited x) :
    ρ t (F t x) * jac (F t) x = ρ 0 x := by
  have := h.av
  have hr : AvReg (fun s => ρ s (F s x)) := by disk_av
  have hj : AvReg (fun s => jac (F s) x) := by disk_av
  rw [endpoint (hr.mul hj) limited_zero ht, h.start_jac hx, h.start x hx, mul_one]
  intro s hs
  disk_cd [hr.reg hs, hj.reg hs]
  rw [← deriv_as_dirDerivWithin, ← deriv_as_dirDerivWithin,
    h.dt_jac hs hx, hp.der_comp (h.av.left hx) hs, h.dt s hs x hx]
  have hy := h.av.lim hs hx
  have e := he s hs _ hy
  rw [div_product ((hp.right hs).reg hy) ((h.field.right hs).reg hy)] at e
  linear_combination jac (F s) x * e

lemma area (h : Flows V F)
    (hd : ∀ t, Limited t → ∀ x, Limited x → div2 (V t) x = 0) :
    AreaPath F := by
  intro t ht x hx
  simpa using h.transport (ρ := fun _ _ => 1) (by disk_av)
    (fun s hs y hy => by simp [hd s hs y hy]) ht hx

end Flows

end

/-! ### Global flow for fields constant outside a disk -/

abbrev Av3 (X : 𝓡 → 𝓡 → Plane → Plane) :=
  AvReg (fun p : 𝓡 × 𝓡 × Plane => X p.1 p.2.1 p.2.2)

structure Inverse (F G : 𝓡 → Plane → Plane) : Prop where
  av : Av2 G
  left : ∀ t, Limited t → ∀ x, Limited x → G t (F t x) = x
  right : ∀ t, Limited t → ∀ x, Limited x → F t (G t x) = x

lemma Av3.slice {F} (h : Av3 F) {s} (hs : Limited s) : Av2 (F s) :=
  h.comp ((AvReg.const hs).prod AvReg.id)

private lemma traj_av {X : 𝓡 → Plane → Plane}
    {a b : 𝓡} (ha : Limited a) (hb : Limited b) {f : 𝓡 → Plane} (hf : AvReg f)
    (df : ∀ t ∈ uIcc a b, Limited t → deriv f t = X t (f t)) :
    CTraj X f (uIcc a b) := by
  refine ⟨hf.regOn.ni.mono (fun _ => ha.uIcc hb), fun t ht => ?_⟩
  have hl := ha.uIcc hb ht
  rw [← df t ht hl]
  exact (hf.reg hl).diff.hasDerivAt.hasDerivWithinAt

lemma grows_const {X : 𝓡 → Plane → Plane} (h : Av2 X)
    {r : 𝓡} (hr : Limited r) {v : Plane} (hv : Limited v)
    (out : ∀ t, Limited t → ∀ x, Limited x → r < rad x → X t x = v) :
    GrowsAv X := by
  intro a b ha hb
  obtain ⟨K, hK, he⟩ := ((aCompact_uIcc ha hb).prod (aCompact_cmag hr)).bound h
  let L := fixed K + cmag v
  have h0 : 0 ≤ fixed K := by simpa using (fixed_lt.mpr hK).le
  have hL : 0 ≤ L := add_nonneg h0 (cmag_nonneg v)
  refine ⟨L, (limited_fixed K).add (limited_cmag.mpr hv), hL, fun t ht x hx => ?_⟩
  apply le_add_of_nonneg_of_le (mul_nonneg hL (cmag_nonneg _))
  rcases lt_or_ge r (rad x) with hx'|hx'
  · rw [out t (ha.uIcc hb ht) x hx hx']
    exact le_add_of_nonneg_left h0
  · exact (he (t, x) ⟨ht, (cmag_le_rad x).trans hx'⟩).le.trans
      (le_add_of_nonneg_right (cmag_nonneg _))

section

theorem traj_unique {X : 𝓡 → Plane → Plane} (h : Av2 X)
    {a b : 𝓡} (ha : Limited a) (hb : Limited b)
    {f g : 𝓡 → Plane} (hf : AvReg f) (hg : AvReg g)
    (df : ∀ t ∈ uIcc a b, Limited t → deriv f t = X t (f t))
    (dg : ∀ t ∈ uIcc a b, Limited t → deriv g t = X t (g t))
    (e : f a = g a) : f b = g b := by
  have t := traj_av ha hb hf df
  have u : HasLimitedTraj _ _ _ _ := ⟨_, t, rfl, fun _ ht => hf.limited (ha.uIcc hb ht)⟩
  have v := (u.av h ha hb).1
  exact (v.eq t rfl right_mem_uIcc).trans
    (v.eq (traj_av ha hb hg dg) e.symm right_mem_uIcc).symm

theorem flow {X : 𝓡 → 𝓡 → Plane → Plane} (h : Av3 X)
    {r : 𝓡} (hr : Limited r) {v : Plane} (hv : Limited v)
    (out : ∀ s, Limited s → ∀ t, Limited t → ∀ x, Limited x → r < rad x → X s t x = v) :
    ∃ F, Av3 F ∧ ∀ s, Limited s → Flows (X s) (F s) ∧ ∃ G, Inverse (F s) G := by
  obtain ⟨hc, ha⟩ := short_growth_param h fun s hs =>
    grows_const (h.slice hs) hr hv (out s hs)
  have f : Av3 (fun s t => cflow (X s) 0 t) :=
    ha.comp (AvReg.id.fst.prod ((AvReg.const limited_zero).prod AvReg.id.snd))
  refine ⟨_, f, fun s hs => ⟨⟨h.slice hs, f.slice hs, fun _ _ => cflow_self, ?_⟩,
    fun t => cflow (X s) t 0, ⟨?_, ?_, ?_⟩⟩⟩
  · intro t ht x hx
    exact ((((hc s hs).traj limited_zero hx).deriv t ht).hasDerivAt (Asymptotic.Limited.loc ht)).deriv
  · exact ha.comp ((AvReg.const hs).prod
      (AvReg.id.fst.prod ((AvReg.const limited_zero).prod AvReg.id.snd)))
  · exact fun _ ht _ hx => ((hc s hs).comp limited_zero ht limited_zero hx).trans cflow_self
  · exact fun _ ht _ hx => ((hc s hs).comp ht limited_zero ht hx).trans cflow_self

namespace Flows

variable {F V : 𝓡 → Plane → Plane} {x : Plane} {s t : 𝓡}

lemma fixed (h : Flows V F) (hx : Limited x) (he : ∀ s, Limited s → V s x = 0) (ht : Limited t) :
    F t x = x :=
  traj_unique h.field limited_zero ht (h.av.left hx) (AvReg.const hx)
    (fun s _ hs => h.dt s hs x hx) (fun s _ hs => by simp [he s hs]) (h.start x hx)

variable {X : Plane → Plane}

lemma group (h : Flows (fun _ => X) F) (hs : Limited s) (ht : Limited t) (hx : Limited x) :
    F (s + t) x = F s (F t x) := by
  have hy := h.av.lim ht hx
  have := h.av
  refine traj_unique h.field limited_zero hs
    (f := fun u => F (u + t) x) (by disk_av) (h.av.left hy)
    (fun u _ hu => ?_) (fun u _ hu => h.dt u hu _ hy) (by rw [zero_add, h.start _ hy])
  rw [deriv_comp_add_const (fun u => F u x) t u]
  exact h.dt _ (hu.add ht) x hx

lemma inverse (h : Flows (fun _ => X) F) : Inverse F (fun t => F (-t)) where
  av := by have := h.av; disk_av
  left t ht x hx := by rw [← h.group ht.neg ht hx, neg_add_cancel, h.start _ hx]
  right t ht x hx := by rw [← h.group ht ht.neg hx, add_neg_cancel, h.start _ hx]

end Flows

end

/-! ### Hamiltonian calculus -/

structure Motion where
  F : 𝓡 → Plane → Plane
  G : 𝓡 → Plane → Plane
  H : 𝓡 → Plane → 𝓡
  avF : Av2 F
  avH : Av2 H
  inv : Inverse F G
  start : ∀ x, Limited x → F 0 x = x
  dt : ∀ t, Limited t → ∀ x, Limited x → deriv (fun s => F s x) t = ham (H t) (F t x)

namespace Motion

variable (m n : Motion) {t : 𝓡} {x : Plane}

lemma avG : Av2 m.G := m.inv.av

@[fun_prop] lemma avF' : AvReg (Function.uncurry m.F) := m.avF
@[fun_prop] lemma avG' : AvReg (Function.uncurry m.G) := m.avG
@[fun_prop] lemma avH' : AvReg (Function.uncurry m.H) := m.avH

lemma flows : Flows (fun t => ham (m.H t)) m.F := ⟨by disk_av, m.avF, m.start, m.dt⟩

lemma area : AreaPath m.F :=
  m.flows.area (fun _ ht _ hx => div2_ham ((m.avH.right ht).reg hx))

lemma push (ht : Limited t) {H : Plane → 𝓡} (h : AvReg H) (hx : Limited x) :
    fderiv 𝓡 (m.F t) x (ham H x) = ham (fun y => H (m.G t y)) (m.F t x) := by
  have e : H =ᶠ[𝓝 x] fun y => H (m.G t (m.F t y)) :=
    (Asymptotic.Limited.loc hx).mono fun y hy => congr_arg H (m.inv.left t ht y hy).symm
  have hd := (h.comp (m.avG.right ht)).reg (m.avF.lim ht hx)
  rw [ham_congr e, ham_pull hd.diff ((m.avF.right ht).reg hx).diff, m.area t ht x hx, one_smul]

def comp : Motion where
  F t x := m.F t (n.F t x)
  G t x := n.G t (m.G t x)
  H t x := m.H t x + n.H t (m.G t x)
  avF := by disk_av
  avH := by disk_av
  inv := {
    av := by disk_av
    left := by
      intro t ht x hx
      rw [m.inv.left t ht _ (n.avF.lim ht hx), n.inv.left t ht x hx]
    right := by
      intro t ht x hx
      rw [n.inv.right t ht _ (m.avG.lim ht hx), m.inv.right t ht x hx]
  }
  start x hx := by rw [n.start x hx, m.start x hx]
  dt t ht x hx := by
    have hy := n.avF.lim ht hx
    have hz := m.avF.lim ht hy
    rw [m.avF.der_comp (n.avF.left hx) ht, m.dt t ht _ hy, n.dt t ht x hx,
      m.push ht (n.avH.right ht) hy]
    refine (ham_add ((m.avH.right ht).reg hz).diff
      (((n.avH.right ht).comp (m.avG.right ht)).reg hz).diff).symm

def retime {u : 𝓡 → 𝓡} (hu : AvReg u) (h0 : u 0 = 0) : Motion where
  F t := m.F (u t)
  G t := m.G (u t)
  H t x := m.H (u t) x * deriv u t
  avF := by disk_av
  avH := by disk_av
  inv := ⟨by disk_av, fun _ ht => m.inv.left _ (hu.limited ht),
    fun _ ht => m.inv.right _ (hu.limited ht)⟩
  start x hx := by rw [h0]; exact m.start x hx
  dt t ht x hx := by
    have h := hu.limited ht
    rw [ham_mul_const ((m.avH.right h).reg (m.avF.lim h hx)).diff,
      ← m.dt _ h x hx]
    exact (((m.avF.left hx).reg h).diff.hasDerivAt.scomp t (hu.reg ht).diff.hasDerivAt).deriv

end Motion

/-! ### Motions with a special Hamiltonian -/

structure Sheet (Ω : 𝓡) extends Motion where
  R : 𝓡 → Plane → 𝓡
  avR : Av2 R
  shape : ∀ t, Limited t → ∀ x, Limited x → H t x = Ω * q x + q x ^ 3 * R t x

namespace Sheet

variable {Ω : 𝓡} (m : Sheet Ω) {t : 𝓡} {x : Plane}

@[fun_prop] lemma avR' : AvReg (Function.uncurry m.R) := m.avR

attribute [local fun_prop] AvReg.ci

def rate (t : 𝓡) (x : Plane) :=
  - q x ^ 2 * fderiv 𝓡 (m.R t) x (ham q x)

def factor (t : 𝓡) (x : Plane) :=
  cexp (intervalIntegral 0 t fun s => m.rate s (m.F s x))

lemma rate_av : Av2 m.rate := by unfold rate; disk_av

lemma factor_av : Av2 m.factor := by
  have := m.rate_av
  unfold factor; disk_av

lemma evolve (ht : Limited t) (hx : Limited x) :
    Fat (m.factor t x) ∧ q (m.F t x) = q x * m.factor t x := by
  have hr : AvReg (fun s => m.rate s (m.F s x)) :=
    by have := m.rate_av; disk_av
  have hd s (hs : Limited s) :
      deriv (fun t => q (m.F t x)) s = m.rate s (m.F s x) * q (m.F s x) := by
    have hy := m.avF.lim hs hx
    have e : m.H s =ᶠ[𝓝 (m.F s x)] fun y => Ω * q y + q y ^ 3 * m.R s y :=
      (Asymptotic.Limited.loc hy).mono fun y => m.shape s hs y
    rw [der_comp av_q (m.avF.left hx) hs, m.dt s hs x hx,
      ← wedge_ham, wedge_comm, wedge_ham, e.fderiv_eq, neg_eq_iff_eq_neg]
    disk_cd [av_q.reg hy, (m.avR.right hs).reg hy]
    rw [dirDerivWithin_univ, ← wedge_ham q, wedge_self, dirDerivWithin_univ, rate]
    ring
  obtain ⟨hl, e⟩ := solve_scalar (av_q.comp (m.avF.left hx)) hr hd ht
  rw [m.start _ hx] at e
  exact ⟨fat_exp hl, e⟩

lemma disk (ht : Limited t) (hx : x ∈ Meridian.disk) : m.F t x ∈ Meridian.disk := by
  obtain ⟨h, e⟩ := m.evolve ht (disk_lim hx)
  rw [← q_nonpos, e]
  exact mul_nonpos_of_nonpos_of_nonneg (q_nonpos.mpr hx) h.pos.le

def back (t : 𝓡) (x : Plane) := (m.factor t (m.G t x))⁻¹

lemma back_av : Av2 m.back := by
  have := m.factor_av
  have h : Av2 (fun t x => m.factor t (m.G t x)) := by disk_av
  exact h.inv fun _ hp => (m.evolve hp.fst (m.avG.lim hp.fst hp.snd)).1.unit

lemma back_q (ht : Limited t) (hx : Limited x) :
    q (m.G t x) = q x * m.back t x := by
  obtain ⟨h, e⟩ := m.evolve ht (m.avG.lim ht hx)
  rw [m.inv.right _ ht _ hx] at e
  rw [e, back, mul_assoc, mul_inv_cancel₀ h.ne, mul_one]

def over (n : Sheet 0) : Sheet Ω where
  toMotion := m.toMotion.comp n.toMotion
  R t x := m.R t x + m.back t x ^ 3 * n.R t (m.G t x)
  avR := by have := m.back_av; disk_av
  shape t ht x hx := by
    change m.H t x + n.H t (m.G t x) = _
    rw [m.shape t ht x hx, n.shape t ht _ (m.avG.lim ht hx), m.back_q ht hx]
    ring

def retime (m : Sheet 0) {u : 𝓡 → 𝓡} (hu : AvReg u) (h0 : u 0 = 0) : Sheet 0 where
  toMotion := m.toMotion.retime hu h0
  R t x := m.R (u t) x * deriv u t
  avR := by disk_av
  shape t ht x hx := by
    change m.H (u t) x * deriv u t = _
    rw [m.shape _ (hu.limited ht) x hx]
    ring

/-- The remainder turns off near the seams. Flow in the stationary frame
there can include a background rotation. -/
structure Models (D : Plane → Plane) : Prop where
  seam : ∀ t, |t| ≤ 1 / 4 → ∀ x, Limited x → m.F (t + 1) x = m.F t (D x)
  off : ∀ t, t ≤ 1 / 4 ∨ 3 / 4 ≤ t → ∀ x, m.R t x = 0

end Sheet

/-! ### Background spin at time seam -/

lemma ham_rot (Ω : 𝓡) (x : Plane) :
    ham (fun y => Ω * q y) x = (2 * Ω) • perp x := by
  have d (v) : fderiv 𝓡 (fun y => Ω * q y) x v = Ω * (2 * dot x v) := by
    unfold q
    disk_cd; simp
  ext <;> simp [ham, d, dot, perp] <;> ring

def spin : Sheet cpi where
  F t := rot t
  G t := rot (-t)
  H _ x := cpi * q x
  avF := by disk_av
  avH := by disk_av
  inv := {
    av := by disk_av
    left := by intros; exact rot_neg_rot ..
    right := by intros; rw [← rot_add, add_neg_cancel, rot_zero]
  }
  start := by simp
  dt t _ x _ := by
    rw [ham_rot]
    disk_cd
    simp
  R _ _ := 0
  avR := by disk_av
  shape := by simp

private def phase (t : 𝓡) := cstep (3 * t - 1)

private lemma av_phase : AvReg phase := by unfold phase; disk_av

private lemma phase_left {t : 𝓡} (ht : t ≤ 1 / 4) : phase =ᶠ[𝓝 t] fun _ => 0 :=
  (gt_mem_nhds (show t < 1 / 3 by linarith)).mono fun _ hy => cstep_zero_of_nonpos (by linarith)

private lemma phase_right {t : 𝓡} (ht : 3 / 4 ≤ t) : phase =ᶠ[𝓝 t] fun _ => 1 :=
  (lt_mem_nhds (show 2 / 3 < t by linarith)).mono fun _ hy => cstep_one_of_one_le (by linarith)

lemma spin_sheet {D} (m : Sheet 0) (hd : AvReg D)
    (he : ∀ x, Limited x → m.F 1 x = D x) :
    ∃ n : Sheet cpi, n.Models D := by
  refine ⟨spin.over (m.retime av_phase (phase_left (by norm_num)).self_of_nhds), ?_, ?_⟩
  · intro t ht x hx
    change rot (t + 1) (m.F (phase (t + 1)) x) =
      rot t (m.F (phase t) (D x))
    have hz := (phase_left (abs_le.mp ht).2).self_of_nhds
    have ho := (phase_right (show 3 / 4 ≤ t + 1 by linarith [(abs_le.mp ht).1])).self_of_nhds
    rw [hz, ho, m.start _ (hd.limited hx), he x hx]
    simp [rot]
  · intro t ht x
    change 0 + spin.back t x ^ 3 * (m.R (phase t) (spin.G t x) * deriv phase t) = 0
    have e : deriv phase t = 0 := by
      rcases ht with hl | hr
      · rw [(phase_left hl).deriv_eq]; simp
      · rw [(phase_right hr).deriv_eq]; simp
    simp [e]

end HarmonicTransfer.Meridian.Disk

end

end OAI.MathematicalPhysics.NavierStokes
