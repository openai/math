module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Stage.Reel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEParam
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic.FieldSimp

/-!
# Double-null coordinates at the seam

PRS I.D. On a uniform collar of the seam, put the pulse into a net
of double-null coordinates using the K-flow. These coordinates will allow
simple gluing of the two pulse views and placement in a common Cartesian
chart.

We also study the low-order behavior on freezing. The K-flow is
`C¹` close to its stationary counterpart despite the lack of
tracking control of `∂₁ q`, as for its Jacobian we need just `q,k`.

In the last part we change variables to a symmetric double-null
system, including using a logarithmic momentum. The equations are
first-order diagonal; a straightforward uniqueness proof will
give the agreement of the two views.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Stage

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped RealArith

open Set Filter Sphere
open scoped Topology ContDiff FastInstances

namespace Strip

/-- Working double-null collar. -/
def band (S : Strip) (x : ℝ × ℝ) : Prop := |x.1 - x.2| < S.η / 100

end Strip

variable {S : Strip} {W : Tape} {n : ℕ} {i : Bool} {x : ℝ × ℝ}

lemma Strip.Valid.diag (h : S.Valid) (t) : S.band (t, t) := by
  have := h.pos
  simp [Strip.band, this]

lemma Strip.band.swap (h : S.band x) : S.band x.swap :=
  (abs_sub_comm x.2 x.1).trans_lt h

lemma Strip.band.square (h : S.band x) {a b}
    (ha : a ∈ uIcc x.2 x.1) (hb : b ∈ uIcc x.2 x.1) : S.band (a, b) := by
  rw [band, ← max_sub_min_eq_abs] at h
  unfold band; dsimp
  rw [← max_sub_min_eq_abs]
  exact (sub_le_sub (max_le hb.2 ha.2) (le_min hb.1 ha.1)).trans_lt h

lemma Strip.band.along (h : S.band x) {a} (ha : a ∈ uIcc x.2 x.1) :
    S.band (a, x.2) := h.square ha left_mem_uIcc

lemma Strip.band.around (h : S.band x) : ∀ᶠ z in 𝓝 x, S.band z :=
  (continuousAt_fst.sub continuousAt_snd).abs.eventually_lt continuousAt_const h

namespace Tape
open SmoothBranching.Extensions

section

variable (W S i)

def current : Evolution ℝ :=
  ode {x | x.2 ∈ S.collar} (W.raw i).q

/-- Second EF coordinate as a function of double-null coordinates. -/
def Y (x : ℝ × ℝ) := (W.current S i).flow x.2 0 x.1

def net (x : ℝ × ℝ) := (x.1, W.Y S i x)

/-- Double-null lapse coefficient, before areal rescaling. -/
def H (x : ℝ × ℝ) := -fderiv ℝ (W.Y S i) x (0, 1)

lemma Y_diag (t) : W.Y S i (t, t) = 0 :=
  (W.current S i).flow_self t 0

lemma net_diag (t) : W.net S i (t, t) = (t, 0) := Prod.ext rfl (W.Y_diag S i t)

end

namespace Ready

variable (h : W.Ready S n)

include h

lemma one_le : 1 ≤ (n : ℕ∞ω) := by have := h.order; norm_cast; omega

lemma good_current (i) : (W.current S i).Good :=
  ode_good_of_contDiffOn (isOpen_Ioo.preimage continuous_snd) fun x hx =>
    ((((h.slice x.1).valid i x.2 (h.strip.sub hx)).regular.cd_q.of_le h.one_le).contDiffWithinAt)

private lemma short (hx : S.band x) (l : (W.current S i).Lives x.2 0 x.1) :
    |W.Y S i x| ≤ S.η / 4 := by
  obtain ⟨γ, dγ, h₁, h₂⟩ := l.exists_sol
  have b t (ht : t ∈ uIcc x.2 x.1) : ‖(W.raw i).q (t, γ t)‖ ≤ 21 := by
    have e := (h.slice t).q i _ (dγ _ ht).1
    rw [Real.norm_eq_abs, abs_of_pos e.1]
    exact e.2.le
  have e := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (dγ t ht).2) b (convex_Icc ..) left_mem_uIcc right_mem_uIcc
  rw [h₂, h₁, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at e
  unfold Strip.band at hx
  exact e.trans (by linarith [h.strip.pos])

lemma survives (i) (hx : S.band x) : (W.current S i).Lives x.2 0 x.1 := by
  have p := h.strip.pos
  have hd : Icc (-(S.η / 4)) (S.η / 4) ⊆ S.collar :=
    Icc_subset_Ioo (by linarith) (by linarith)
  exact (h.good_current i).subset_life_of_isCompact isPreconnected_uIcc left_mem_uIcc
    h.strip.zero isCompact_Icc (fun _ he => hd he.2)
    (fun _ hu l => abs_le.mp (h.short (hx.along hu) l)) right_mem_uIcc

lemma bound_Y (i) (hx : S.band x) : |W.Y S i x| ≤ S.η / 4 :=
  h.short hx (h.survives i hx)

lemma mem_Y (i) (hx : S.band x) : W.Y S i x ∈ S.collar :=
  (h.good_current i).finish (h.survives i hx)

lemma along (i) (hx : S.band x) : At n S.Z (W.raw i) (W.net S i x) :=
  (h.slice x.1).valid i _ (h.strip.sub (h.mem_Y i hx))

lemma deriv_Y (i) (hx : S.band x) :
    HasDerivAt (fun u => W.Y S i (u, x.2)) ((W.raw i).q (W.net S i x)) x.1 :=
  ((h.good_current i).sol_flow _ _ _ (h.survives i hx)).2.hasDerivAt
    (((h.good_current i).isOpen_life _ _).mem_nhds (h.survives i hx))

end Ready

lemma Joint.Y {F : ℝ → Tape} (h : Joint F S n) (i) (z : ℝ) (hx : S.band x) :
    ContDiffAt ℝ n (fun t : ℝ × ℝ × ℝ => (F t.1).Y S i t.2) (z, x) := by
  let D (_ : ℝ) := {v : ℝ × ℝ | v.2 ∈ S.collar}
  let f t := ((F t).raw i).q
  let h₀ := h.ready z
  have mem (u) (hu : u ∈ uIcc x.2 x.1) :
      ∀ᶠ v in 𝓝 (z, u, (F z).Y S i (u, x.2)), v.2 ∈ D v.1 :=
    (isOpen_Ioo.preimage continuous_snd.snd).mem_nhds (h₀.mem_Y i (hx.along hu))
  have cd := (tendsCAt_flowMap_param (D := D) (v := f)
    (l := pure ()) (D' := fun _ => D) (w := fun _ => f)
    (a := z) (h₀.survives i hx)
    (.of_forall fun _ => (h.ready _).good_current i)
    (.of_forall fun _ => (h.ready _).good_current i)
    h₀.one_le (by simp) mem
    (fun u hu => tendsto_snd.eventually (mem u hu))
    (fun u hu => (h.q i _ _ (h₀.strip.sub (h₀.mem_Y i (hx.along hu)))).tendsCAt)
    ).1.contDiffAt
  exact link (x := (z, x)) (contDiffAt_fst.prodMk (contDiffAt_snd.snd.prodMk
    ((contDiffAt_const (c := (0 : ℝ))).prodMk contDiffAt_snd.fst))) cd

lemma Ready.cd_Y (h : W.Ready S n) (i) (hx : S.band x) :
    ContDiffAt ℝ n (W.Y S i) x :=
  link (contDiffAt_const.prodMk contDiffAt_id) (h.joint_const.Y i 0 hx)

end Tape

/-! ## More tangent calculus -/

namespace Fwd

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : E → F} {x u v : E} {y a b : F}

lemma sumdir (h : Fwd f x u y a) (k : Fwd f x v y b) :
    Fwd f x (u + v) y (a + b) :=
  ⟨h.df, h.eq, by rw [map_add, h.fd, k.fd]⟩

lemma adjust (h : Fwd f x u y a) {z} (hx : x = z) (hv : u = v) :
    Fwd f z v y a := hx ▸ hv ▸ h

lemma plane {f : ℝ × ℝ → F} {x}
    (h : Fwd f x (1, 0) y a) (k : Fwd f x (0, 1) y b) (s t : ℝ) :
    Fwd f x (s, t) y (s • a + t • b) :=
  ((h.scale s).sumdir (k.scale t)).adjust rfl (by ext <;> simp)

lemma nested (h : DifferentiableAt ℝ (fderiv ℝ f) x) (u v : E) :
    Fwd (fun z => fderiv ℝ f z v) x u (fderiv ℝ f x v)
      (fderiv ℝ (fderiv ℝ f) x u v) := by
  refine .of_df (h.clm_apply (differentiableAt_const v)) ?_
  rw [fderiv_clm_apply h (differentiableAt_const v)]
  simp

lemma mixed {g j : E → F} (h : ContDiffAt ℝ 2 f x)
    (e : ∀ᶠ z in 𝓝 x, Fwd f z u (f z) (g z))
    (e' : ∀ᶠ z in 𝓝 x, Fwd f z v (f z) (j z))
    (d : Fwd g x v (g x) a) :
    Fwd j x u (j x) a := by
  have df := (h.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have e₁ := (nested df v u).unique (d.congr (e.mono fun _ he => he.fd))
  exact ((nested df u v).congr (g := j) (e'.mono fun _ he => he.fd.symm)).result
    e'.self_of_nhds.fd (by rw [(h.isSymmSndFDerivAt (by simp)).eq, e₁])

end Fwd

/-! ## Evolution of the lapse -/

namespace Tape.Ready

variable (h : W.Ready S n)
include h

lemma Y_dist (i) (hx : S.band x) :
    Fwd (W.Y S i) x (0, 1) (W.Y S i x) (-W.H S i x) :=
  .of_df ((h.cd_Y i hx).differentiableAt h.cast_pos) (by rw [H, neg_neg])

lemma Y_speed (i) (hx : S.band x) :
    Fwd (W.Y S i) x (1, 0) (W.Y S i x) ((W.raw i).q (W.net S i x)) := by
  have d := Fwd.of_df (dx := (1, 0)) (h.Y_dist i hx).df rfl
  exact d.gives ((((Fwd.self x.1 1).prod (Fwd.const x.2)).thenDo d).deriv.unique
    (h.deriv_Y i hx))

lemma net_dist (i) (hx : S.band x) :
    Fwd (W.net S i) x (0, 1) (W.net S i x) (0, -W.H S i x) :=
  (Fwd.self ..).fst.prod (h.Y_dist i hx)

lemma net_speed (i) (hx : S.band x) :
    Fwd (W.net S i) x (1, 0) (W.net S i x) (1, (W.raw i).q (W.net S i x)) :=
  (Fwd.self ..).fst.prod (h.Y_speed i hx)

lemma H_diag (i) (t) : W.H S i (t, t) = (W.raw i).q (t, 0) := by
  have hx := h.strip.diag t
  have d := Fwd.self t (1 : ℝ)
  have e := ((d.prod d).thenDo ((h.Y_speed i hx).plane (h.Y_dist i hx) 1 1)).deriv
  simp only [Y_diag, net_diag, one_smul] at e
  exact (eq_of_sub_eq_zero (e.unique (hasDerivAt_const ..))).symm

lemma three_le : 3 ≤ (n : ℕ∞ω) := by have := h.order; norm_cast; omega

lemma two_le : 2 ≤ (n : ℕ∞ω) := by have := h.order; norm_cast; omega

lemma cd_H (i) (hx : S.band x) : ContDiffAt ℝ 2 (W.H S i) x :=
  (((h.cd_Y i hx).fderiv_right h.three_le).clm_apply contDiffAt_const).neg

lemma dist {f : ℝ × ℝ → ℝ} {d : ℝ} (hx : S.band x)
    (c : ContDiffAt ℝ n f (W.net S i x)) (e : Pulse.dy f (W.net S i x) = d) :
    Fwd (fun z => f (W.net S i z)) x (0, 1) (f (W.net S i x)) (-W.H S i x * d) := by
  apply (h.net_dist i hx).thenDo
  simpa using (Fwd.of_df (c.differentiableAt h.cast_pos)
    (dx := (0, 1)) e).scale (-W.H S i x)

lemma H_speed (i) (hx : S.band x) :
    Fwd (W.H S i) x (1, 0) (W.H S i x) (- (W.raw i).k (W.net S i x) * W.H S i x) := by
  have a := h.along i hx
  have d := Fwd.mixed (j := fun z => -W.H S i z)
    ((h.cd_Y i hx).of_le h.two_le)
    (hx.around.mono fun _ => h.Y_speed i)
    (hx.around.mono fun _ => h.Y_dist i)
    (h.dist hx a.regular.cd_q a.solves.dy_q)
  simpa only [neg_neg, neg_mul_neg, neg_mul, mul_comm] using d.neg

lemma deriv_H (i) (hx : S.band x) :
    HasDerivAt (fun u => W.H S i (u, x.2)) (- (W.raw i).k (W.net S i x) * W.H S i x) x.1 :=
  (((Fwd.self x.1 1).prod (Fwd.const x.2)).thenDo (h.H_speed i hx)).deriv

lemma cd_net (i) (hx : S.band x) : ContDiffAt ℝ n (W.net S i) x :=
  contDiffAt_fst.prodMk (h.cd_Y i hx)

omit h in
private lemma ode_pos {f a : ℝ → ℝ} {t s : ℝ} (p : 0 < f t)
    (d : ∀ u ∈ uIcc t s, HasDerivAt f (a u * f u) u) (c : ContinuousOn a (uIcc t s)) :
    0 < f s := by
  by_contra! l
  have cf : ContinuousOn f (uIcc t s) :=
    fun _ hu => (d _ hu).continuousAt.continuousWithinAt
  obtain ⟨u, hu, e⟩ := isPreconnected_uIcc.intermediate_value
    right_mem_uIcc left_mem_uIcc cf ⟨l, p.le⟩
  exact p.ne' (unique_homogeneous_ode (δ := fun _ => 0) isPreconnected_uIcc
    (c.smul (continuousOn_const (c := ContinuousLinearMap.id ℝ ℝ)))
    (fun _ hu => (d _ hu).hasDerivWithinAt)
    (fun _ _ => by rw [map_zero]; exact hasDerivWithinAt_const ..)
    hu e left_mem_uIcc)

lemma pos_H (i) (hx : S.band x) : 0 < W.H S i x :=
  ode_pos (t := x.2) (s := x.1) (f := fun u => W.H S i (u, x.2))
    (by rw [h.H_diag]; exact ((h.slice x.2).q i 0 h.strip.zero).1)
    (fun _ hu => h.deriv_H i (hx.along hu))
    (fun u hu =>
      have b := hx.along hu
      (link (x := u) (contDiffAt_id.prodMk contDiffAt_const)
        (link (h.cd_net i b) (h.along i b).regular.cd_k.neg)).continuousAt.continuousWithinAt)

lemma window_Y (i T) (hx : S.band x) :
    (W.window T).Y S i x = W.Y S i (x.1 + T, x.2 + T) := by
  have sol : ((W.window T).current S i).Sol (fun u => W.Y S i (u + T, x.2 + T))
      (uIcc x.2 x.1) := by
    intro u hu
    have b := hx.along hu
    have b' : S.band (u + T, x.2 + T) := by simpa [Strip.band] using b
    exact ⟨h.mem_Y i b', ((h.deriv_Y i b').comp_add_const u T).hasDerivWithinAt⟩
  simpa only [Y_diag] using! ((h.window T).good_current i).eq_of_sol
    isPreconnected_uIcc sol left_mem_uIcc right_mem_uIcc

end Tape.Ready

/-! ## Comparison to stationary coordinates

The stationary clock `shift` expresses the difference of the two
null times in terms of the radial coordinate. It can be used as
an *approximate* first integral of the flow. We also compare the
lapse to its expected stationary value via its evolution.
-/

namespace Tape

def shift (p : Pair) (i : Bool) (y : ℝ) :=
  p.w i (y + p.m i) - p.w i (p.m i)

lemma shift_zero (p : Pair) (i) : shift p i 0 = 0 := by simp [shift]

variable {p : Pair} {y : ℝ}

structure Model (p : Pair) (i : Bool) (y : ℝ) : Prop where
  pos : 0 < (p.shift i).q y
  dw : HasDerivAt (shift p i) (1 / (p.shift i).q y) y
  dq : HasDerivAt (p.shift i).q (-(p.shift i).k y) y
  ck : ContinuousAt (p.shift i).k y

lemma model (v : S.Valid) (hp : p.Valid) (i) (hy : y ∈ S.collar) :
    Model p i y := by
  have l : p.c i < y + p.m i := by linarith only [v.small, hp.m_lower i, hy.1]
  have u := (add_lt_add_left (hy.2.trans v.small) _).trans (bulk_top hp i)
  exact ⟨hp.q_pos i _ l u,
    ((hp.matching i _ l u).dw.comp_add_const y _).sub_const _,
    (hp.frozen i _ u).dq.comp_add_const y _,
    ((hp.frozen i _ u).dk.comp_add_const y _).continuousAt⟩

lemma strict_shift (v : S.Valid) (hp : p.Valid) (i) :
    StrictMonoOn (shift p i) S.collar :=
  strictMonoOn_of_deriv_pos (convex_Ioo ..)
    (fun _ hy => (model v hp i hy).dw.continuousAt.continuousWithinAt)
    fun _ hy =>
      have m := model v hp i (interior_subset hy)
      by rw [m.dw.deriv]; exact one_div_pos.mpr m.pos

section

variable (W S p i)

def skew (x : ℝ × ℝ) : ℝ :=
  shift p i (W.Y S i x) - (x.1 - x.2)

def offsetLog (x : ℝ × ℝ) : ℝ :=
  Real.log (W.H S i x) - Real.log ((p.shift i).q (W.Y S i x))

lemma skew_diag (t) : W.skew S i p (t, t) = 0 := by
  simp [skew, Y_diag, shift_zero]

end

namespace Ready

variable (h : W.Ready S n) (hp : p.Valid)
include h hp

lemma dskew (i) (hx : S.band x) :
    HasDerivAt (fun u => W.skew S i p (u, x.2))
      (1 / (p.shift i).q (W.Y S i x) * (W.raw i).q (W.net S i x) - 1) x.1 :=
  ((((Fwd.of_deriv (h.deriv_Y i hx)).chain
    (model h.strip hp i (h.mem_Y i hx)).dw).deriv).sub
    ((hasDerivAt_id' _).sub_const _))

lemma doffset (i) (hx : S.band x) :
    HasDerivAt (fun u => W.offsetLog S i p (u, x.2))
      (- (W.raw i).k (W.net S i x) -
        (- (p.shift i).k (W.Y S i x) * (W.raw i).q (W.net S i x)) /
          (p.shift i).q (W.Y S i x)) x.1 := by
  have m := model h.strip hp i (h.mem_Y i hx)
  have d := ((Fwd.of_deriv (h.deriv_Y i hx)).chain m.dq).deriv
  have dh := (h.deriv_H i hx).log (h.pos_H i hx).ne'
  erw [mul_div_cancel_right₀ _ (h.pos_H i hx).ne'] at dh
  exact dh.sub (d.log m.pos.ne')

/-- Stationary relation holds exactly if following a plateau. -/
lemma predict (hx : S.band x) (plateau : ∀ u ∈ uIcc x.2 x.1, W.Holds S p u)
    (hy : y ∈ S.collar) (ey : shift p i y = x.1 - x.2) :
    W.Y S i x = y := by
  let f u := W.skew S i p (u, x.2)
  have d (u) (hu : u ∈ uIcc x.2 x.1) : HasDerivAt f 0 u := by
    have b := hx.along hu
    have c := h.mem_Y i b
    have e : (W.raw i).q (W.net S i (u, x.2)) = (p.shift i).q (W.Y S i (u, x.2)) :=
      ((plateau _ hu).raw i _ (h.strip.sub c)).q_eq
    have a := h.dskew hp i b
    rwa [e, one_div, inv_mul_cancel₀ (model h.strip hp i c).pos.ne', sub_self] at a
  have e := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => (d _ hu).hasDerivWithinAt) (C := 0) (by simp) (convex_Icc ..)
    left_mem_uIcc right_mem_uIcc
  simp [f, skew_diag] at e
  exact (strict_shift h.strip hp i).injOn (h.mem_Y i hx) hy
    ((sub_eq_zero.mp e).trans ey.symm)

end Ready

open Ultra
open scoped Stage.Notation

namespace Freeze
open Ultra.Extensions

private lemma between {s t u : Hy ℝ} {s₀ t₀ : ℝ} (hs : s ⇒ₒ s₀) (ht : t ⇒ₒ t₀)
    (hu : Ev (u ∈ uIcc s t)) : ∃ v : ℝ, u ⇒ₒ v := by
  obtain ⟨a, ha⟩ := exists_lt (min s₀ t₀)
  obtain ⟨b, hb⟩ := exists_gt (max s₀ t₀)
  have l := lt_min_iff.mp ha
  have r := max_lt_iff.mp hb
  have m : Ev (u ∈ Icc a b) := by
    filter_upwards [hu, hs.ev (Icc_mem_nhds l.1 r.1), ht.ev (Icc_mem_nhds l.2 r.2)]
      with _ vu vs vt
    exact ⟨(le_min vs.1 vt.1).trans vu.1, vu.2.trans (max_le vs.2 vt.2)⟩
  obtain ⟨v, _, hv⟩ := isCompact_Icc.exists_near m
  exact ⟨_, hv⟩

variable {A : Hy Tape} {θ : ℝ} {z : Hy (ℝ × ℝ)} (f : Freeze A S n p θ)
include f

private lemma cluster (i : Bool) (hz : Ev (S.band z)) :
    ∃ y : ℝ, y ∈ S.collar ∧ A.Y S i z ⇒ₒ y := by
  have b : Ev (A.Y S i z ∈ Icc (-(S.η / 4)) (S.η / 4)) :=
    (f.ready.and hz).mono fun h => abs_le.mp (h.1.bound_Y i h.2)
  obtain ⟨y, ⟨l, u⟩, h⟩ := isCompact_Icc.exists_near b
  exact ⟨_, ⟨by rarith [l, f.strip.pos], by rarith [u, f.strip.pos]⟩, h⟩

omit f in
private lemma slope {g : Hy (ℝ → ℝ)} {d t : Hy ℝ}
    (e : Ev (HasDerivAt g d t)) (l : d ⇒ₒ 0) :
    Ev (DifferentiableAt ℝ g t) ∧ deriv g t ⇒ₒ 0 :=
  ⟨e.mono fun h => h.differentiableAt, l.congr (e.mono fun h => h.deriv.symm)⟩

private lemma lag (i : Bool) (hz : Ev (S.band z)) (nz : z ⇒ₒ x) :
    A.skew S i p z ⇒ₒ 0 := by
  refine across (fun u => A.skew S i p (u, z.2)) (nz.fst.sub nz.snd)
    (by simp only [skew_diag]; exact Near.const _) ?_
  intro u hu
  obtain ⟨v, nu⟩ := between nz.snd nz.fst hu
  have b : Ev (S.band (u, z.2)) := (hz.and hu).mono fun h => h.1.along h.2
  obtain ⟨y, c, r⟩ := f.cluster i b
  have q := ((f.beat nu).raw i (f.strip.sub c) r).q
  have m := model f.strip f.valid i c
  have lim := (((Near.const (1 : ℝ)).div (r.map_nhds m.dq.continuousAt) m.pos.ne').mul q).sub
    (Near.const (1 : ℝ))
  exact slope ((f.ready.and b).mono fun h => h.1.dskew f.valid i h.2)
    (also lim (by rw [one_div, inv_mul_cancel₀ m.pos.ne', sub_self]))

private lemma log_err (i : Bool) (hz : Ev (S.band z)) (nz : z ⇒ₒ x) :
    A.offsetLog S i p z ⇒ₒ 0 := by
  refine across (fun u => A.offsetLog S i p (u, z.2)) (nz.fst.sub nz.snd) ?_ ?_
  · simp only [offsetLog, Y_diag]
    have q := ((f.beat nz.snd).raw i (f.strip.sub f.strip.zero) (.const _)).q
    have a : A.H S i (z.2, z.2) ⇒ₒ (p.shift i).q 0 :=
      q.congr (f.ready.mono fun h => (h.H_diag i _).symm)
    have pos := (model f.strip f.valid i f.strip.zero).pos
    exact also ((a.map_nhds (Real.continuousAt_log pos.ne')).sub (.const _)) (sub_self _)
  intro u hu
  obtain ⟨v, nu⟩ := between nz.snd nz.fst hu
  have b : Ev (S.band (u, z.2)) := (hz.and hu).mono fun h => h.1.along h.2
  obtain ⟨y, c, r⟩ := f.cluster i b
  have e := (f.beat nu).raw i (f.strip.sub c) r
  have m := model f.strip f.valid i c
  have lim := e.k.neg.sub (((r.map_nhds m.ck).neg.mul e.q).div
    (r.map_nhds m.dq.continuousAt) m.pos.ne')
  exact slope ((f.ready.and b).mono fun h => h.1.doffset f.valid i h.2)
    (also lim (by rw [mul_div_cancel_right₀ _ m.pos.ne', sub_self]))

/-- Both derivatives of the null coordinate map have stationary predictions,
despite no low-order tracking bound for `∂₁ q`. -/
lemma predict (hz : Ev (S.band z)) (nz : z ⇒ₒ x)
    (hy : y ∈ S.collar) (ey : shift p i y = x.1 - x.2) :
    A.Y S i z ⇒ₒ y ∧
    (A.raw i).q (A.net S i z) ⇒ₒ (p.shift i).q y ∧
    A.H S i z ⇒ₒ (p.shift i).q y := by
  obtain ⟨r, hr, l⟩ := f.cluster i hz
  have m := model f.strip f.valid i hr
  have er := sub_eq_zero.mp
    (((l.map_nhds m.dw.continuousAt).sub (nz.fst.sub nz.snd)).unique (f.lag i hz nz))
  obtain rfl := (strict_shift f.strip f.valid i).injOn hy hr (ey.trans er.symm)
  refine ⟨l, ((f.beat nz.fst).raw i (f.strip.sub hy) l).q, ?_⟩
  have u := (f.log_err i hz nz).add
    ((l.map_nhds m.dq.continuousAt).map_nhds (Real.continuousAt_log m.pos.ne'))
  simp only [offsetLog, sub_add_cancel, zero_add] at u
  exact (also (u.map_nhds Real.continuous_exp.continuousAt) (Real.exp_log m.pos)).congr
    ((f.ready.and hz).mono fun h => Real.exp_log (h.1.pos_H i h.2))

end Freeze
end Tape

/-! ## Symmetric system

In double-null coordinates the physical metric has the form
`(2H ds dt + γ) / R²`. We track

* H and the two derivatives a,b of log H
* R (the physical inverse area radius) and the two derivatives
  L,M of log R
* F (physical square-root brightness with the usual π factor) in
  momentum `z = log(u/(2H))` (u from the gas variable)

Thus switching sides, (s,t) swap, z changes sign, (a,b) and (L,M)
swap, the others are preserved.
-/

open MeasureTheory

structure Double where
  H : ℝ × ℝ → ℝ
  a : ℝ × ℝ → ℝ
  b : ℝ × ℝ → ℝ
  R : ℝ × ℝ → ℝ
  L : ℝ × ℝ → ℝ
  M : ℝ × ℝ → ℝ
  F : (ℝ × ℝ) × ℝ → ℝ

namespace Double

variable (D : Double)

def C (x : ℝ × ℝ) := D.R x ^ 2 * ((∫ z, D.F (x, z) ^ 2) / 2)

def focus (x : ℝ × ℝ) := D.H x * (-2 + 3 * D.C x) + 6 * D.L x * D.M x

def spread (x : ℝ × ℝ) := D.H x * ((D.C x - 1) / 2) + 2 * D.L x * D.M x

def drift (x) (z : ℝ) := D.a x + Real.exp z * D.b x

def wind (x) (z : ℝ) := (((1 : ℝ), -Real.exp z), D.drift x z)

structure Law (x : ℝ × ℝ) : Prop where
  sa : Fwd D.H x (1, 0) (D.H x) (D.a x * D.H x)
  tb : Fwd D.H x (0, 1) (D.H x) (D.b x * D.H x)
  sL : Fwd D.R x (1, 0) (D.R x) (D.L x * D.R x)
  tM : Fwd D.R x (0, 1) (D.R x) (D.M x * D.R x)
  ta : Fwd D.a x (0, 1) (D.a x) (D.focus x)
  sb : Fwd D.b x (1, 0) (D.b x) (D.focus x)
  tL : Fwd D.L x (0, 1) (D.L x) (D.spread x)
  sM : Fwd D.M x (1, 0) (D.M x) (D.spread x)
  move (z : ℝ) : Fwd D.F (x, z) (D.wind x z) (D.F (x, z)) 0
  smooth (z : ℝ) : ContDiffAt ℝ 1 D.F (x, z)

def Limited (K : Set (ℝ × ℝ)) : Prop :=
  ∃ B, ∀ x ∈ K, ∀ z, D.F (x, z) ≠ 0 → |z| ≤ B

def flip : Double where
  H x := D.H x.swap
  a x := D.b x.swap
  b x := D.a x.swap
  R x := D.R x.swap
  L x := D.M x.swap
  M x := D.L x.swap
  F t := D.F (t.1.swap, -t.2)

lemma C_flip (x) : D.flip.C x = D.C x.swap := by
  unfold C
  have e := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun z _ => (hasDerivAt_neg z).hasDerivWithinAt) neg_injective.injOn
    (fun z => D.F (x.swap, z) ^ 2)
  simp only [image_univ, neg_surjective.range_eq, setIntegral_univ, abs_neg, abs_one,
    one_smul] at e
  rw [e]
  rfl

lemma focus_flip (x) : D.focus x.swap = D.flip.focus x := by
  rw [focus, focus, C_flip]; dsimp [flip]; rarith

lemma spread_flip (x) : D.spread x.swap = D.flip.spread x := by
  rw [spread, spread, C_flip]; dsimp [flip]; rarith

variable {D}

lemma Law.flip (h : D.Law x.swap) : D.flip.Law x := by
  have j v : Fwd Prod.swap x v x.swap v.swap :=
    (Fwd.self x v).snd.prod (Fwd.self x v).fst
  have u := j (1, 0)
  have v := j (0, 1)
  refine ⟨u.thenDo h.tb, v.thenDo h.sa, u.thenDo h.tM, v.thenDo h.sL,
    (v.thenDo h.sb).gives (D.focus_flip x), (u.thenDo h.ta).gives (D.focus_flip x),
    (v.thenDo h.sM).gives (D.spread_flip x), (u.thenDo h.tL).gives (D.spread_flip x),
    ?_, ?_⟩
  · intro z
    have a := Fwd.self (x, z) (D.flip.wind x z)
    refine ((a.fst.thenDo (j _)).prod a.snd.neg).thenDo ?_
    exact (((h.move (-z)).scale (-Real.exp z)).gives (smul_zero _)).adjust rfl (by
      ext <;> simp [wind, drift, Double.flip, Real.exp_neg]
      field_simp
      rarith)
  · intro z
    exact link (x := (x, z))
      ((contDiffAt_fst.snd.prodMk contDiffAt_fst.fst).prodMk contDiffAt_snd.neg)
      (h.smooth _)

lemma Limited.flip {K : Set (ℝ × ℝ)} (h : D.Limited K)
    (hk : MapsTo Prod.swap K K) : D.flip.Limited K := by
  obtain ⟨B, h⟩ := h
  exact ⟨B, fun x hx z e => (abs_neg z) ▸ h _ (hk hx) (-z) e⟩

structure Same (D E : Double) (x : ℝ × ℝ) : Prop where
  H : D.H x = E.H x
  a : D.a x = E.a x
  b : D.b x = E.b x
  R : D.R x = E.R x
  L : D.L x = E.L x
  M : D.M x = E.M x
  F : ∀ z, D.F (x, z) = E.F (x, z)

lemma Same.flip {E : Double} (h : D.Same E.flip x) : E.Same D.flip x.swap :=
  ⟨h.H.symm, h.b.symm, h.a.symm, h.R.symm, h.M.symm, h.L.symm,
    fun z => by simpa [Double.flip] using (h.F (-z)).symm⟩

end Double

namespace Tape

/-- Momentum corresponding to a logarithmic coordinate. -/
def mom (h z : ℝ) := 2 * h * Real.exp z

variable {h₀ : ℝ}

lemma mom_pos (h : 0 < h₀) (z) : 0 < mom h₀ z :=
  mul_pos (mul_pos zero_lt_two h) (Real.exp_pos z)

lemma mom_hit (h : 0 < h₀) {u} (hu : 0 < u) : ∃ z, mom h₀ z = u :=
  ⟨Real.log (u / (2 * h₀)), by
    rw [mom, Real.exp_log (div_pos hu (mul_pos zero_lt_two h))]
    field_simp⟩

lemma log_mom (h : 0 < h₀) (z) :
    Real.log (mom h₀ z) = Real.log (2 * h₀) + z := by
  rw [mom, Real.log_mul (mul_pos zero_lt_two h).ne' (Real.exp_pos _).ne', Real.log_exp]

lemma mom_flip {g z} (hg : 0 < g) (h : mom h₀ z = g ^ 2) :
    mom h₀ (-z) = (2 * h₀ / g) ^ 2 := by
  rw [div_pow, eq_div_iff (pow_ne_zero _ hg.ne'), ← h, mom, mom, Real.exp_neg]
  field_simp

private lemma moment (f : ℝ → ℝ) (h : 0 < h₀) (gap : ∀ u ≤ 0, f u = 0) (a : ℝ) :
    (∫ z, (a * mom h₀ z * f (mom h₀ z)) ^ 2) = a ^ 2 * (∫ u, u ^ 1 * f u ^ 2) := by
  have d (z) : HasDerivAt (mom h₀) (mom h₀ z) z :=
    (Real.hasDerivAt_exp _).const_mul _
  have e := integral_image_eq_integral_deriv_smul_of_monotoneOn MeasurableSet.univ
    (fun z _ => (d z).hasDerivWithinAt)
    (fun _ _ _ _ l => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr l)
      (mul_pos zero_lt_two h).le)
    (fun u => u ^ 1 * f u ^ 2)
  rw [image_univ, setIntegral_univ, setIntegral_eq_integral_of_forall_compl_eq_zero] at e
  · rw [e, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z => ?_)
    dsimp; rarith
  · intro u hu
    simp [gap u (le_of_not_gt (fun p => hu (mom_hit h p)))]

section
variable (W S i)

/-- Variables for the symmetric double-null system. -/
def double : Double where
  H := W.H S i
  a x := - (W.raw i).k (W.net S i x)
  b x := fderiv ℝ (fun z => Real.log (W.H S i z)) x (0, 1)
  R x := Real.exp x.1 * (W.raw i).R (W.net S i x)
  L x := (W.raw i).P (W.net S i x)
  M x := W.H S i x * (W.raw i).l (W.net S i x)
  F t :=
    let u := mom (W.H S i t.1) t.2
    Real.exp (-t.1.1) * u * (W.raw i).gas (W.net S i t.1, u)

lemma packet {z g} (hg : 0 < g) (hu : mom (W.H S i x) z = g ^ 2) :
    (W.double S i).F (x, z) = Real.exp (-x.1) * (W.raw i).f (W.net S i x) g := by
  simp [double, Pulse.f, hu, hg, mul_assoc]

end

namespace Ready
variable (h : W.Ready S n) (i) (hx : S.band x)
include h hx

local notation "D" => W.double S i
local notation "j" => W.net S i x
local notation "p" => W.raw i

private lemma C : (D).C x = (p).C j := by
  have e := moment (fun u => (p).gas (j, u)) (h.pos_H i hx)
    (fun u hu => (h.slice x.1).gap i _ (h.mem_Y i hx) u (hu.trans h.strip.pos.le))
    (Real.exp (-x.1))
  dsimp only [Double.C, double, Pulse.C, Pulse.μ, Pulse.moment]
  rw [e, Real.exp_neg]
  field_simp

private lemma ta : Fwd (D).a x (0, 1) ((D).a x) ((D).focus x) := by
  have a := h.along i hx
  refine (h.dist hx a.regular.cd_k a.solves.dy_k).neg.gives ?_
  rw [Double.focus, h.C i hx]
  dsimp only [double, Pulse.A]; rarith

private lemma tL : Fwd (D).L x (0, 1) ((D).L x) ((D).spread x) := by
  have a := h.along i hx
  refine (h.dist hx a.regular.cd_P a.solves.dy_P).gives ?_
  rw [Double.spread, h.C i hx]
  dsimp only [double, Pulse.A]; rarith

private lemma sM : Fwd (D).M x (1, 0) ((D).M x) ((D).spread x) := by
  have a := h.along i hx
  have d := (h.net_speed i hx).thenDo
    (.of_df (a.regular.cd_l.differentiableAt h.cast_pos) a.solves.K_l)
  refine ((h.H_speed i hx).mul d).gives ?_
  rw [Double.spread, h.C i hx]
  dsimp only [double, Pulse.A]; rarith

private lemma sL : Fwd (D).R x (1, 0) ((D).R x) ((D).L x * (D).R x) := by
  have a := h.along i hx
  have d := (h.net_speed i hx).thenDo
    (.of_df (a.regular.cd_R.differentiableAt h.cast_pos) a.solves.K_R)
  refine ((Fwd.self ..).fst.exp.mul d).gives ?_
  dsimp only [double]; rarith

private lemma tM : Fwd (D).R x (0, 1) ((D).R x) ((D).M x * (D).R x) := by
  have a := h.along i hx
  have d := h.dist hx a.regular.cd_R a.solves.dy_R
  refine ((Fwd.self ..).fst.exp.mul d).gives ?_
  dsimp only [double]; rarith

private lemma cd_log : ContDiffAt ℝ 2 (fun z => Real.log (W.H S i z)) x :=
  (h.cd_H i hx).log (h.pos_H i hx).ne'

private lemma log_s :
    Fwd (fun z => Real.log (W.H S i z)) x (1, 0) (Real.log (W.H S i x)) ((D).a x) := by
  have pos := h.pos_H i hx
  refine ((h.H_speed i hx).log pos.ne').gives ?_
  dsimp only [double]; field_simp

private lemma log_t :
    Fwd (fun z => Real.log (W.H S i z)) x (0, 1) (Real.log (W.H S i x)) ((D).b x) :=
  .of_df ((h.cd_log i hx).differentiableAt (by norm_num)) rfl

private lemma sb : Fwd (D).b x (1, 0) ((D).b x) ((D).focus x) :=
  Fwd.mixed (h.cd_log i hx) (hx.around.mono fun _ => h.log_s i)
    (hx.around.mono fun _ => h.log_t i) (h.ta i hx)

private lemma tb :
    Fwd (W.H S i) x (0, 1) (W.H S i x) ((D).b x * W.H S i x) := by
  have d := (h.log_t i hx).exp
  rw [Real.exp_log (h.pos_H i hx), mul_comm] at d
  exact d.congr (hx.around.mono fun _ hz => (Real.exp_log (h.pos_H i hz)).symm)

local notation "μ" => (fun t : (ℝ × ℝ) × ℝ => mom (W.H S i (Prod.fst t)) (Prod.snd t))

private lemma arc_mom (z) :
    Fwd μ (x, z) ((D).wind x z) (μ (x, z)) (-2 * (p).k j * μ (x, z)) := by
  have a := Fwd.self (x, z) ((D).wind x z)
  have b := a.fst.thenDo ((h.H_speed i hx).plane (h.tb i hx) 1 (-Real.exp z))
  refine (((Fwd.const 2).mul b).mul a.snd.exp).gives ?_
  dsimp [Double.wind, Double.drift, mom, double]; rarith

private lemma move (z) :
    Fwd (D).F (x, z) ((D).wind x z) ((D).F (x, z)) 0 := by
  have a := Fwd.self (x, z) ((D).wind x z)
  have u := h.arc_mom i hx z
  have v := (h.net_speed i hx).plane (h.net_dist i hx) 1 (-Real.exp z)
  have w := a.fst.thenDo (v.gives (dy' := (1, (p).q j + μ (x, z) / 2))
    (by ext <;> dsimp [mom] <;> rarith))
  have b := h.along i hx
  have g := (w.prod u).thenDo (.of_df ((b.regular.cd_gas _).differentiableAt h.cast_pos)
    (b.solves.transport _))
  refine ((a.fst.fst.neg.exp.mul u).mul g).gives ?_
  dsimp only [Double.wind]; rarith

/-- The converted radial solution solves the symmetric system. -/
lemma law : (D).Law x where
  sa := h.H_speed i hx
  tb := h.tb i hx
  sL := h.sL i hx
  tM := h.tM i hx
  ta := h.ta i hx
  sb := h.sb i hx
  tL := h.tL i hx
  sM := h.sM i hx
  move := h.move i hx
  smooth z := by
    have a := contDiffAt_id (𝕜 := ℝ) (n := 1) (x := (x, z))
    have u : ContDiffAt ℝ 1 μ (x, z) :=
      (contDiffAt_const.mul
        (link a.fst ((h.cd_H i hx).of_le (by norm_num)))).mul a.snd.exp
    exact (a.fst.fst.neg.exp.mul u).mul
      (link ((link a.fst ((h.cd_net i hx).of_le h.one_le)).prodMk u)
        (((h.along i hx).regular.cd_gas _).of_le h.one_le))

private lemma range_packet {z} (nz : (D).F (x, z) ≠ 0) :
    μ (x, z) ∈ Ioo S.η S.Z := by
  have b : (p).gas (j, μ (x, z)) ≠ 0 :=
    (mul_ne_zero_iff.mp nz).2
  exact ⟨lt_of_not_ge fun l => b ((h.slice x.1).gap i _ (h.mem_Y i hx) _ l),
    ((h.along i hx).support _ b).2⟩

omit hx

lemma limited {K : Set (ℝ × ℝ)} (c : IsCompact K) (b : ∀ x ∈ K, S.band x) :
    (D).Limited K := by
  have pos x (hx : x ∈ K) := h.pos_H i (b x hx)
  have l : ContinuousOn (fun x => Real.log (2 * W.H S i x)) K :=
    fun x hx => ((continuousAt_const.mul (h.cd_H i (b _ hx)).continuousAt).log
      (mul_pos zero_lt_two (pos x hx)).ne').continuousWithinAt
  obtain ⟨B, hB⟩ := c.exists_bound_of_continuousOn l
  refine ⟨max (-Real.log S.η) (Real.log S.Z) + B, ?_⟩
  intro x hx z nz
  have e := h.range_packet i (b _ hx) nz
  have u := Real.log_le_log h.strip.pos e.1.le
  have v := Real.log_le_log (h.strip.pos.trans e.1) e.2.le
  have d := hB x hx
  rw [Real.norm_eq_abs, abs_le] at d
  rw [log_mom (pos x hx)] at u v
  exact abs_le.mpr
    ⟨by rarith [d.2, u, le_max_left (-Real.log S.η) (Real.log S.Z)],
     by rarith [d.1, v, le_max_right (-Real.log S.η) (Real.log S.Z)]⟩

private lemma initial_b (t) :
    (D).b (t, t) = (W.double S (!i)).a (t, t) := by
  have hx := h.strip.diag t
  have g := h.pos_H i hx
  have v := h.law i hx
  have u := Fwd.self t (1 : ℝ)
  have δ := ((u.prod u).thenDo (v.sa.plane v.tb 1 1)).deriv.deriv
  have e : deriv (fun t => (p).q (t, 0)) t =
      - (p).k (t, 0) * (p).q (t, 0) + (D).b (t, t) * (p).q (t, 0) := by
    simpa only [double, h.H_diag, net_diag, one_smul] using δ
  rw [h.H_diag] at g
  have m := (h.slice t).seam i
  have k := (eq_div_iff g.ne').mp m.k
  change _ = - (W.raw (!i)).k (W.net S (!i) (t, t))
  rw [net_diag]
  exact mul_right_cancel₀ g.ne' (by rarith [e, k])

private lemma initial_L (t) :
    (D).L (t, t) = (W.double S (!i)).M (t, t) := by
  have m := (h.slice t).seam i
  have g := ((h.slice t).q i 0 h.strip.zero).1
  simp only [double, h.H_diag, net_diag, m.q, m.l]
  field_simp

private lemma initial_F (t z) :
    (D).F ((t, t), z) = (W.double S (!i)).F ((t, t), -z) := by
  have m := (h.slice t).seam i
  have g := ((h.slice t).q i 0 h.strip.zero).1
  obtain ⟨r, hr, er⟩ : ∃ r, 0 < r ∧ mom ((p).q (t, 0)) z = r ^ 2 :=
    ⟨_, Real.sqrt_pos.mpr (mom_pos g z), (Real.sq_sqrt (mom_pos g z).le).symm⟩
  rw [W.packet S i hr (by rw [h.H_diag, er]),
    W.packet S (!i) (div_pos (mul_pos zero_lt_two g) hr)
      (by rw [h.H_diag, m.q]; exact mom_flip hr er),
    net_diag, net_diag, m.f _ hr]

/-- Matching, translated into symmetric variables. -/
lemma initial (t) : (D).Same (W.double S (!i)).flip (t, t) where
  H := by simp [double, Double.flip, h.H_diag, ((h.slice t).seam i).q]
  b := h.initial_b i t
  a := by simpa [Double.flip] using (h.initial_b (!i) t).symm
  L := h.initial_L i t
  M := by simpa [Double.flip] using (h.initial_L (!i) t).symm
  R := by simp [double, Double.flip, net_diag, ((h.slice t).seam i).R]
  F := h.initial_F i t

end Ready

end Tape

/-! ## Double-null uniqueness

For two solutions with the same data on the diagonal, compare on a compact
coordinate triangle with `x.2 ≤ x.1`. We take an absolute maximum over
all components and variables, weighting by `exp (-N * (x.1 - x.2))`.
Each component has a controlled outward derivative which makes a nonzero
maximum impossible when `N` is sufficiently large.

The coefficients are Lipschitz here, using compactness and bounded
momentum support. We include some lightweight algebra of estimates.
-/

namespace Double
namespace Comparison

abbrev Site := (ℝ × ℝ) × ℝ

set_option backward.isDefEq.respectTransparency.types false in
inductive Field
  | H | R | a | b | L | M | F
  deriving Fintype

abbrev Var := Double → Site → ℝ

def readout : Field → Var
  | .H => fun d t => d.H t.1
  | .R => fun d t => d.R t.1
  | .a => fun d t => d.a t.1
  | .b => fun d t => d.b t.1
  | .L => fun d t => d.L t.1
  | .M => fun d t => d.M t.1
  | .F => Double.F

lemma smooth {d : Double} {t : Site} (h : d.Law t.1) (i : Field) :
    ContinuousAt (readout i d) t := by
  cases i
  · exact h.sa.df.continuousAt.comp continuousAt_fst
  · exact h.sL.df.continuousAt.comp continuousAt_fst
  · exact h.ta.df.continuousAt.comp continuousAt_fst
  · exact h.sb.df.continuousAt.comp continuousAt_fst
  · exact h.tL.df.continuousAt.comp continuousAt_fst
  · exact h.sM.df.continuousAt.comp continuousAt_fst
  · exact (h.smooth _).continuousAt

def triangle (a b : ℝ) : Set (ℝ × ℝ) :=
  (Icc a b ×ˢ Icc a b) ∩ {x | x.2 ≤ x.1}

structure Problem where
  a : ℝ
  b : ℝ
  d : Double
  e : Double
  B : ℝ
  nonneg : 0 ≤ B
  left : ∀ x ∈ triangle a b, d.Law x
  right : ∀ x ∈ triangle a b, e.Law x
  edge : ∀ t ∈ Icc a b, d.Same e (t, t)
  support : ∀ x ∈ triangle a b, ∀ z, z ∉ Icc (-B) B → d.F (x, z) = 0 ∧ e.F (x, z) = 0

namespace Problem

variable (r : Problem)

abbrev T := triangle r.a r.b
abbrev I := Icc (-r.B) r.B

lemma compact : IsCompact r.T :=
  (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le continuous_snd continuous_fst)

lemma prism : IsCompact (r.T ×ˢ r.I) := r.compact.prod isCompact_Icc

lemma zero : 0 ∈ r.I := ⟨neg_nonpos.mpr r.nonneg, r.nonneg⟩

def diff (f : Var) (t : Site) := f r.d t - f r.e t

def gap (i : Field) := r.diff (readout i)

structure Scale (x : ℝ × ℝ) (δ : ℝ) : Prop where
  mem : x ∈ r.T
  nonneg : 0 ≤ δ
  bound : ∀ i z, |r.gap i (x, z)| ≤ δ

/-- Expression `f` has Lipschitz cost between the two solutions at each
spacetime point `x` (momentum sup norm for the gas input, output
tested in a fixed compact momentum interval). -/
structure Lip (f : Var) : Prop where
  left : ContinuousOn (f r.d) (r.T ×ˢ univ)
  right : ContinuousOn (f r.e) (r.T ×ˢ univ)
  cost : ∃ C, ∀ x δ, r.Scale x δ → ∀ z ∈ r.I, |r.diff f (x, z)| ≤ C * δ

lemma lip (i) : r.Lip (readout i) where
  left _ ht := (smooth (r.left _ ht.1) i).continuousWithinAt
  right _ ht := (smooth (r.right _ ht.1) i).continuousWithinAt
  cost := ⟨1, fun _ _ e z _ => by rw [one_mul]; exact e.bound i z⟩

lemma fixed {f : Site → ℝ} (h : ContinuousOn f (r.T ×ˢ univ)) :
    r.Lip (fun _ => f) :=
  ⟨h, h, 0, fun _ _ _ _ _ => by simp [diff]⟩

lemma const (a : ℝ) : r.Lip (fun _ _ => a) := r.fixed continuousOn_const

lemma sup {f : Site → ℝ} (h : ContinuousOn f (r.T ×ˢ univ)) :
    ∃ C, ∀ x ∈ r.T, ∀ z ∈ r.I, |f (x, z)| ≤ C := by
  obtain ⟨C, b⟩ := r.prism.exists_bound_of_continuousOn (h.mono (by gcongr; exact subset_univ _))
  exact ⟨C, fun x hx z hz => b (x, z) ⟨hx, hz⟩⟩

namespace Lip

variable {r} {f g : Var}

lemma neg (h : r.Lip f) : r.Lip (fun d t => -f d t) := by
  obtain ⟨C, b⟩ := h.cost
  refine ⟨h.left.neg, h.right.neg, C, fun x δ e z hz => ?_⟩
  simpa only [diff, ← neg_sub', abs_neg] using b x δ e z hz

lemma add (h : r.Lip f) (k : r.Lip g) : r.Lip (fun d t => f d t + g d t) := by
  obtain ⟨A, a⟩ := h.cost
  obtain ⟨B, b⟩ := k.cost
  refine ⟨h.left.add k.left, h.right.add k.right, A + B, fun x δ e z hz => ?_⟩
  rw [diff, add_sub_add_comm, add_mul]
  exact (abs_add_le ..).trans (add_le_add (a x δ e z hz) (b x δ e z hz))

lemma sub (h : r.Lip f) (k : r.Lip g) : r.Lip (fun d t => f d t - g d t) := by
  simp only [sub_eq_add_neg]; exact h.add k.neg

lemma mul (h : r.Lip f) (k : r.Lip g) : r.Lip (fun d t => f d t * g d t) := by
  obtain ⟨A, a⟩ := h.cost
  obtain ⟨B, b⟩ := k.cost
  obtain ⟨P, u⟩ := r.sup h.left
  obtain ⟨Q, v⟩ := r.sup k.right
  refine ⟨h.left.mul k.left, h.right.mul k.right, P * B + Q * A, fun x δ e z hz => ?_⟩
  rw [add_mul, mul_assoc, mul_assoc]
  have l := u x e.mem z hz
  have n := v x e.mem z hz
  have ht : r.diff (fun d t => f d t * g d t) (x, z) =
      f r.d (x, z) * r.diff g (x, z) + g r.e (x, z) * r.diff f (x, z) := by
    unfold diff; rarith
  rw [ht]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add
    (mul_le_mul l (b _ _ e z hz) (abs_nonneg _) ((abs_nonneg _).trans l))
    (mul_le_mul n (a _ _ e z hz) (abs_nonneg _) ((abs_nonneg _).trans n))

lemma sq (h : r.Lip f) : r.Lip (fun d t => f d t ^ 2) := by
  simp only [pow_two]; exact h.mul h

lemma half (h : r.Lip f) : r.Lip (fun d t => f d t / 2) := by
  simp only [div_eq_mul_inv]; exact h.mul (r.const _)

lemma integrate (h : r.Lip f)
    (s : ∀ x ∈ r.T, ∀ z, z ∉ r.I → f r.d (x, z) = 0 ∧ f r.e (x, z) = 0) :
    r.Lip (fun d t => ∫ z, f d (t.1, z)) := by
  have aux (d) (c : ContinuousOn (f d) (r.T ×ˢ univ))
      (hs : ∀ x z, x ∈ r.T → z ∉ r.I → f d (x, z) = 0) :
      ContinuousOn (fun t : Site => ∫ z, f d (t.1, z)) (r.T ×ˢ univ) :=
    (continuousOn_integral_of_compact_support (f := fun x z => f d (x, z))
      isCompact_Icc c hs).comp continuousOn_fst fun _ ht => ht.1
  obtain ⟨C, b⟩ := h.cost
  refine ⟨aux _ h.left (fun _ _ hx hz => (s _ hx _ hz).1),
    aux _ h.right (fun _ _ hx hz => (s _ hx _ hz).2),
    C * volume.real r.I, fun x δ e _ _ => ?_⟩
  have int (d) (c : ContinuousOn (f d) (r.T ×ˢ univ)) :
      IntegrableOn (fun z => f d (x, z)) r.I :=
    (c.comp (continuousOn_const.prodMk continuousOn_id)
      (fun _ _ => ⟨e.mem, trivial⟩)).integrableOn_compact isCompact_Icc
  dsimp only [diff]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => (s _ e.mem z hz).1),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => (s _ e.mem z hz).2),
    ← integral_sub (int _ h.left) (int _ h.right), ← Real.norm_eq_abs, mul_right_comm]
  exact norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top
    (fun z hz => b x δ e z hz)

end Lip

lemma moment : r.Lip (fun d t => d.C t.1) :=
  (r.lip .R).sq.mul (((r.lip .F).sq.integrate (by
    intro x hx z hz
    obtain ⟨u, v⟩ := r.support x hx z hz
    simp [readout, u, v])).half)

lemma focus : r.Lip (fun d t => d.focus t.1) :=
  ((r.lip .H).mul ((r.const (-2)).add ((r.const 3).mul r.moment))).add
    (((r.const 6).mul (r.lip .L)).mul (r.lip .M))

lemma spread : r.Lip (fun d t => d.spread t.1) :=
  ((r.lip .H).mul (r.moment.sub (r.const 1)).half).add
    (((r.const 2).mul (r.lip .L)).mul (r.lip .M))

/-- In this field the difference has an outward derivative of
Lipschitz cost. -/
def Pays (i : Field) : Prop :=
  ∃ f : Var, r.Lip f ∧ ∀ t : Site, t.1 ∈ r.T →
    ∃ v : Site, 0 ≤ v.1.1 ∧ v.1.2 ≤ 0 ∧ 1 ≤ v.1.1 - v.1.2 ∧
      Fwd (r.gap i) t v (r.gap i t) (r.diff f t)

/-- For gas, follow the first solution's wind, paying the drift
difference times the second solution's momentum derivative. -/
lemma gas : r.Pays .F := by
  let dz : Site := ((0, 0), 1)
  let slope t := fderiv ℝ r.e.F t dz
  have p : r.Lip (fun _ => slope) := by
    apply r.fixed
    rintro ⟨x, z⟩ hz
    exact (((r.right _ hz.1).smooth z).continuousAt_fderiv one_ne_zero).clm_apply
      continuousAt_const |>.continuousWithinAt
  have d : r.Lip (fun d t => d.drift t.1 t.2) :=
    (r.lip .a).add ((r.fixed continuousOn_snd.rexp).mul (r.lip .b))
  refine ⟨_, d.neg.mul p, ?_⟩
  rintro ⟨x, z⟩ hx
  have e := Real.exp_pos z
  refine ⟨r.d.wind x z, zero_le_one, neg_nonpos.mpr e.le,
    show 1 ≤ 1 - -Real.exp z by rarith [e], ?_⟩
  have m := (r.right x hx).move z
  have t : Fwd r.e.F (x, z) dz (r.e.F (x, z)) (slope (x, z)) :=
    .of_df m.df rfl
  have k : r.e.wind x z + (r.d.drift x z - r.e.drift x z) • dz = r.d.wind x z := by
    ext <;> simp [dz, wind]
  exact (((r.left x hx).move z).sub ((m.sumdir (t.scale _)).adjust rfl k)).gives
    (by dsimp [diff]; rarith)

lemma pays (i : Field) : r.Pays i := by
  have first (i) (v : Double → ℝ × ℝ → ℝ)
      (read : readout i = fun d t => v d t.1)
      {f} (c : r.Lip f)
      (d : ∀ u x z, u.Law x → Fwd (v u) x (1, 0) (v u x) (f u (x, z))) :
      r.Pays i := by
    refine ⟨_, c, fun t ht => ⟨((1, 0), 0), zero_le_one, le_rfl, by simp, ?_⟩⟩
    rw [gap, read]
    exact (Fwd.self t ((1, 0), 0)).fst.thenDo
      ((d r.d _ t.2 (r.left _ ht)).sub (d r.e _ t.2 (r.right _ ht)))
  have second (i) (v : Double → ℝ × ℝ → ℝ)
      (read : readout i = fun d t => v d t.1)
      {f} (c : r.Lip f)
      (d : ∀ u x z, u.Law x → Fwd (v u) x (0, 1) (v u x) (f u (x, z))) :
      r.Pays i := by
    refine ⟨_, c.neg, fun t ht => ⟨((0, -1), 0), le_rfl, by simp, by simp, ?_⟩⟩
    rw [gap, read]
    have h := ((d r.d _ t.2 (r.left _ ht)).sub (d r.e _ t.2 (r.right _ ht))).scale (-1)
    exact ((Fwd.self t ((0, -1), 0)).fst.thenDo
      (h.adjust rfl (by ext <;> simp))).gives (by dsimp [diff]; rarith)
  cases i
  · exact first .H H rfl ((r.lip .a).mul (r.lip .H)) (fun _ _ _ => Law.sa)
  · exact first .R R rfl ((r.lip .L).mul (r.lip .R)) (fun _ _ _ => Law.sL)
  · exact second .a Double.a rfl r.focus (fun _ _ _ => Law.ta)
  · exact first .b Double.b rfl r.focus (fun _ _ _ => Law.sb)
  · exact second .L L rfl r.spread (fun _ _ _ => Law.tL)
  · exact first .M M rfl r.spread (fun _ _ _ => Law.sM)
  · exact r.gas

lemma point_inward {t v : Site} (ht : t.1 ∈ r.T) (hx : t.1.2 < t.1.1)
    (hp : 0 ≤ v.1.1) (hm : v.1.2 ≤ 0) :
    -v ∈ posTangentConeAt (r.T ×ˢ univ) t := by
  have a : ContinuousAt (fun s : ℝ => t + s • -v) 0 :=
    continuousAt_const.add (continuousAt_id.smul continuousAt_const)
  apply mem_posTangentConeAt_of_frequently_mem
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin,
    (a.fst.snd.eventually_lt a.fst.fst (by simpa using hx)).filter_mono nhdsWithin_le_nhds]
    with s hs l
  have p : 0 < s := hs
  have u : (t + s • -v).1.1 ≤ t.1.1 :=
    add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos p.le (neg_nonpos.mpr hp))
  have y : t.1.2 ≤ (t + s • -v).1.2 :=
    le_add_of_nonneg_right (mul_nonneg p.le (neg_nonneg.mpr hm))
  have g := ht.1.2.1.trans y
  have k := u.trans ht.1.1.2
  exact ⟨⟨⟨⟨g.trans l.le, k⟩, ⟨g, l.le.trans k⟩⟩, l.le⟩, trivial⟩

def weight (N : ℝ) (x : ℝ × ℝ) := Real.exp (-N * (x.1 - x.2))

def score (N : ℝ) (i : Field) (t : Site) := weight N t.1 * |r.gap i t|

lemma diag (i) (s z) (hs : s ∈ Icc r.a r.b) : r.gap i ((s, s), z) = 0 := by
  apply sub_eq_zero.mpr
  have h := r.edge s hs
  cases i
  · exact h.H
  · exact h.R
  · exact h.a
  · exact h.b
  · exact h.L
  · exact h.M
  · exact h.F _

structure Peak (N : ℝ) (i : Field) (t : Site) : Prop where
  mem : t ∈ r.T ×ˢ r.I
  high : ∀ j, ∀ u : Site, u.1 ∈ r.T → r.score N j u ≤ r.score N i t

private lemma absolute {f : Site → ℝ} {t v} {a}
    (d : Fwd f t v (f t) a) (h : f t ≠ 0) :
    ∃ b, b ≤ |a| ∧ Fwd (fun u => |f u|) t v |f t| b := by
  rcases lt_or_gt_of_ne h with l|l
  · rw [abs_of_neg l]
    exact ⟨_, neg_le_abs a,
      d.neg.congr ((d.df.continuousAt.eventually_lt continuousAt_const l).mono
        fun _ => abs_of_neg)⟩
  · rw [abs_of_pos l]
    exact ⟨_, le_abs_self a,
      d.congr ((continuousAt_const.eventually_lt d.df.continuousAt l).mono
        fun _ => abs_of_pos)⟩

private lemma d_weight (N : ℝ) (t v : Site) :
    Fwd (fun u : Site => weight N u.1) t v (weight N t.1)
      (weight N t.1 * (-N * (v.1.1 - v.1.2))) := by
  have x := (Fwd.self t v).fst
  simpa only [zero_mul, zero_add] using! ((Fwd.const (-N)).mul (x.fst.sub x.snd)).exp

lemma no_peak (i) :
    ∀ᶠ N in atTop, ∀ t, r.Peak N i t → r.gap i t = 0 := by
  obtain ⟨f, c, d⟩ := r.pays i
  obtain ⟨C, b⟩ := c.cost
  filter_upwards [eventually_gt_atTop C, eventually_ge_atTop 0] with N k p t h
  by_contra nz
  have ht := h.mem.1
  have xt : t.1.2 < t.1.1 := by
    refine ht.2.lt_of_ne fun e => nz ?_
    rw [show t = ((t.1.1, t.1.1), t.2) from Prod.ext (Prod.ext rfl e) rfl]
    exact r.diag i t.1.1 t.2 ht.1.1
  obtain ⟨v, u, l, w, e⟩ := d t ht
  obtain ⟨s, m, F⟩ := absolute e nz
  have pos : 0 < weight N t.1 := Real.exp_pos _
  have scale : r.Scale t.1 |r.gap i t| :=
    ⟨ht, abs_nonneg _, fun j z =>
      le_of_mul_le_mul_left (h.high j (t.1, z) ht) pos⟩
  have small : s < N * (v.1.1 - v.1.2) * |r.gap i t| :=
    (m.trans (b _ _ scale _ h.mem.2)).trans_lt
      (mul_lt_mul_of_pos_right (k.trans_le (le_mul_of_one_le_right p w)) (abs_pos.mpr nz))
  have maxx : IsMaxOn (r.score N i) (r.T ×ˢ univ) t := fun _ hu => h.high _ _ hu.1
  have one : Fwd (r.score N i) t v (r.score N i t)
      (weight N t.1 * (s - N * (v.1.1 - v.1.2) * |r.gap i t|)) :=
    ((d_weight N t v).mul F).gives (by rarith)
  have z := maxx.isLocalMaxOn.hasFDerivWithinAt_nonpos
    one.df.hasFDerivAt.hasFDerivWithinAt (r.point_inward ht xt u l)
  rw [map_neg, one.fd, neg_nonpos] at z
  exact (mul_neg_of_pos_of_neg pos (sub_neg.mpr small)).not_ge z

lemma peak (N) (nt : r.T.Nonempty) : ∃ i t, r.Peak N i t := by
  have cs (i) : ContinuousOn (r.score N i) (r.T ×ˢ r.I) := by
    intro t ht
    have u := smooth (t := t) (r.left _ ht.1) i
    have v := smooth (t := t) (r.right _ ht.1) i
    exact ((d_weight N t 0).df.continuousAt.mul (u.sub v).abs).continuousWithinAt
  choose t ht m using fun i =>
    r.prism.exists_isMaxOn (nt.prod ⟨_, r.zero⟩) (cs i)
  obtain ⟨i, -, hi⟩ := Finset.univ.exists_max_image (fun j => r.score N j (t j))
    ⟨.H, Finset.mem_univ _⟩
  refine ⟨i, t i, ht i, ?_⟩
  rintro j ⟨x, z⟩ hx
  refine le_trans ?_ (hi j (Finset.mem_univ _))
  by_cases hz : z ∈ r.I
  · exact m j ⟨hx, hz⟩
  refine le_trans ?_ (m j (a := (x, 0)) ⟨hx, r.zero⟩)
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  cases j <;> try exact le_rfl
  obtain ⟨u, v⟩ := r.support x hx z hz
  simp [gap, diff, readout, u, v]

lemma unique (hx : x ∈ r.T) : r.d.Same r.e x := by
  obtain ⟨N, hN⟩ := (eventually_all.mpr r.no_peak).exists
  obtain ⟨i, t, p⟩ := r.peak N ⟨x, hx⟩
  have e (j z) : readout j r.d (x, z) = readout j r.e (x, z) := by
    have h := p.high j (x, z) hx
    rw [score, score, hN i t p, abs_zero, mul_zero] at h
    exact sub_eq_zero.mp (abs_nonpos_iff.mp
      (nonpos_of_mul_nonpos_right h (Real.exp_pos _)))
  exact ⟨e .H 0, e .a 0, e .b 0, e .R 0, e .L 0, e .M 0, e .F⟩

end Problem

lemma apex {d e : Double} (hx : x.2 ≤ x.1)
    {K : Set (ℝ × ℝ)} (sub : triangle x.2 x.1 ⊆ K)
    (h : ∀ z ∈ K, d.Law z) (k : ∀ z ∈ K, e.Law z)
    (hd : d.Limited K) (he : e.Limited K)
    (edge : ∀ t, d.Same e (t, t)) :
    d.Same e x := by
  obtain ⟨A, ha⟩ := hd
  obtain ⟨B, hb⟩ := he
  let C := max (max A B) 0
  have s (y) (hy : y ∈ triangle x.2 x.1) (z) (hz : z ∉ Icc (-C) C) :
      d.F (y, z) = 0 ∧ e.F (y, z) = 0 := by
    have a : A ≤ C := le_max_of_le_left (le_max_left ..)
    have b : B ≤ C := le_max_of_le_left (le_max_right ..)
    constructor
    · by_contra u
      exact hz (abs_le.mp ((ha y (sub hy) z u).trans a))
    · by_contra u
      exact hz (abs_le.mp ((hb y (sub hy) z u).trans b))
  let r : Problem := ⟨x.2, x.1, d, e, C, le_max_right ..,
    fun z hz => h z (sub hz), fun z hz => k z (sub hz), fun t _ => edge t, s⟩
  exact r.unique ⟨⟨⟨hx, le_rfl⟩, ⟨le_rfl, hx⟩⟩, hx⟩

end Comparison
end Double

namespace Tape.Ready

variable (h : W.Ready S n)
include h

private lemma lower (i) (hx : S.band x) (l : x.2 ≤ x.1) :
    (W.double S i).Same (W.double S (!i)).flip x := by
  let K := Icc x.2 x.1 ×ˢ Icc x.2 x.1
  have c : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have b : ∀ z ∈ K, S.band z :=
    fun z hz => hx.square (Icc_subset_uIcc hz.1) (Icc_subset_uIcc hz.2)
  exact Double.Comparison.apex l (K := K) (fun _ hz => hz.1)
    (fun z hz => h.law i (b z hz))
    (fun z hz => (h.law _ (b z hz).swap).flip)
    (h.limited i c b) ((h.limited _ c b).flip fun _ hz => ⟨hz.2, hz.1⟩)
    (h.initial i)

/-- Exact matching in the whole band! -/
lemma same (i) (hx : S.band x) :
    (W.double S i).Same (W.double S (!i)).flip x := by
  rcases le_total x.2 x.1 with l|l
  · exact h.lower i hx l
  · simpa using (h.lower (!i) hx.swap l).flip

/-- Lapse matching across the double-null collar. -/
lemma across_H (i) (hx : S.band x) : W.H S (!i) x.swap = W.H S i x :=
  (h.same i hx).H.symm

/-- Areal factor matching across the collar. -/
lemma across_R (i) (hx : S.band x) :
    Real.exp x.2 * (W.raw (!i)).R (W.net S (!i) x.swap) =
      Real.exp x.1 * (W.raw i).R (W.net S i x) :=
  (h.same i hx).R.symm

/-- Brightness matching across the collar. -/
lemma across_f (i) (hx : S.band x) {g} (hg : 0 < g) :
    Real.exp (-x.2) * (W.raw (!i)).f (W.net S (!i) x.swap) (2 * W.H S i x / g) =
      Real.exp (-x.1) * (W.raw i).f (W.net S i x) g := by
  have p := h.pos_H i hx
  obtain ⟨z, ez⟩ := mom_hit p (pow_pos hg 2)
  have e := (h.same i hx).F z
  change _ = (W.double S (!i)).F (x.swap, -z) at e
  rw [W.packet S i hg ez, W.packet S (!i) (div_pos (mul_pos zero_lt_two p) hg)
    (by rw [h.across_H i hx]; exact mom_flip hg ez)] at e
  exact e.symm

end Tape.Ready

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Stage
