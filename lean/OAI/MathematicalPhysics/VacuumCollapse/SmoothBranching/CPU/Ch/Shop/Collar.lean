module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ChBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CbJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.LC.WaveTransportAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.WKB.Transport
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEBanach
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSignatureTopology

/-!
# Basic estimates under a coefficient envelope

We work on slabs of arbitrary limited width, under low-jet
estimates at year level and with symbols close to a good compactum.

* A `Pool` stores a compact symbol range and low-order bound;
  `Fresh` is an event test allowing infinitesimal slack.
* `FrameKey` packages all coefficients needed for ray and
  transport generators.
* We prove completeness and basic estimates for the flows.
* Assuming also low derivative bounds (discharged later), we
  derive all the `Medium` estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Shop

set_option autoImplicit false

@[expose] public section

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow

open Bichar EAlg Param Ultra
open scoped _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open WJ _root_.Filter _root_.Set
open scoped _root_.ContDiff Topology

local notation "sm" => Budget.level YY

/-! ## A few generalities about estimates -/

lemma lim_of_arbitrary {x : Hy ℝ} (h : ∀ [Scale], Scale.Ok → x ≲[sub] 1) :
    x ≲[sm] 1 := by
  by_contra he
  let : Scale := ⟨|x|⁻¹⟩
  have a : Ev (hh = |x|⁻¹) := .of_forall rfl
  have ok : Scale.Ok := huge_iff.mpr (by ugrow [a,he])
  apply ok.strict
  ugrow [a,h ok,ok.pos]

section
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]

lemma locally {P : Hy (E → Prop)} {x : Hy E} (b : Budget)
    (h : ∀ y : Hy E, ‖y - x‖ ≺[b] 1 → Ev (P y)) :
    Ev (∀ᶠ y in 𝓝 x, P y) := by
  obtain ⟨d,hd⟩ := b.proper
  have pos : Ev (0 < |d|⁻¹) := by ugrow [hd]
  have ha : Ev (∀ y, ‖y-x‖ < |d|⁻¹ → P y) :=
    ev_forall.mpr fun y => ev_imp.mpr fun hy => h y (by ugrow [hy, hd])
  exact filter_all _ => Metric.eventually_nhds_iff.mpr
    ⟨_, ¡pos, fun {y} hy => (¡ha) y (by simpa only [dist_eq_norm] using hy)⟩

variable {x : Hy E} {P : Hy (E → Prop)}

lemma warm_map {Q : F → Prop} (f : E → F) (h : Warm P x)
    (e : Ev (∀ z, P z → Q (f z) ∧ ContinuousAt f z)) :
    Warm Q (f x) :=
  h.image (.const f) e

lemma warm_ne (h : Warm (· ≠ 0) x) : ‖x‖ ≐[sm] 1 := by
  have hp : Ev (x ≠ 0) := h.of_isOpen (.const _) (.of_forall (isOpen_ne_fun continuous_id continuous_const))
  have h₁ : ‖x‖ ≲[sm] 1 := h.lim
  have h₂ : ‖‖x‖⁻¹‖ ≲[sm] 1 := h.limited (.const (fun y => ‖y‖⁻¹))
    (.of_forall (fun y hy => continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hy)))
  ugrow [h₁,h₂, show Ev (‖x‖ ≠ 0) from hp.mono fun hx => norm_ne_zero_iff.mpr hx]

lemma warm_ne_iff [ProperSpace E] : Warm (· ≠ 0) x ↔ ‖x‖ ≐[sm] 1 := by
  refine ⟨warm_ne,fun h => ?_⟩
  obtain ⟨y,sy,_,hy⟩ := Warm.of_lim h.1
  refine ⟨y,sy,?_,hy⟩
  have e : Ev (‖y‖ ≠ 0) := by vgrow! [hy,h]
  exact e.mono fun hy => norm_ne_zero_iff.mp hy

end

/-! ## Coefficient envelopes -/

structure Pool where
  K : Set (Mat 4 4)
  B : ℝ

structure Pool.Ok (C : Hy Pool) : Prop where
  std : Std YY C
  compact : Ev (IsCompact C.K)
  good : Ev (∀ a ∈ C.K, GoodA a)

/-- Internally testable. Allows for a small amount of imprecision.
Exact symmetry and normalization are retained. -/
structure Safe (C : Pool) (δ : ℝ) (l : Coeff) (z : V 4) : Prop where
  symm : (l z).a.IsSymm
  normalized : (l z).a 0 0 = -1
  close : ∃ a ∈ C.K, ‖(l z).a - a‖ ≤ δ
  cd : ContDiffAt ℝ 7 l z
  bound : jnorm 7 l z ≤ C.B + δ

/-- Infinitesimal imprecision. -/
def Fresh (C : Hy Pool) (l : Hy Coeff) (z : Hy (V 4)) : Prop :=
  ∃ δ : Hy ℝ, δ ≺[sm] 1 ∧ Ev (Safe C δ l z)

/-- Local low-order control. -/
structure First (l : Hy Coeff) (z : Hy (V 4)) : Prop where
  good : Ev (GoodA (l z).a)
  warm : Warm GoodA (l z).a
  low : JetAt sm 7 1 l z

variable {C : Hy Pool} {l : Hy Coeff} {z : Hy (V 4)} {δ : Hy ℝ}

lemma Safe.mono {C : Pool} {l : Coeff} {z : V 4} {d e : ℝ}
    (h : Safe C d l z) (he : d ≤ e) : Safe C e l z := by
  obtain ⟨a,u,v⟩ := h.close
  exact { h with close := ⟨a,u,v.trans he⟩, bound := h.bound.trans (by gcongr) }

lemma Fresh.safe (h : Fresh C l z) (s : Std YY δ) (p : Ev (0 < δ)) : Ev (Safe C δ l z) := by
  obtain ⟨_,u,v⟩ := h
  exact filter_all _ => (¡v).mono ((le_abs_self _).trans
    (¡(Budget.infinitesimal_level_iff.mp u δ s p)).le)

lemma Fresh.first (h : Fresh C l z) (ok : Pool.Ok C) : First l z := by
  obtain ⟨d,u,v⟩ := h
  obtain ⟨a,e⟩ := ev_exists.mp (v.mono fun h => h.close)
  have w := (Warm.of_compact (ok.std.map _) ok.compact e.left).mono ok.good
  have w' : Warm GoodA (l z).a := w.perturb (by ugrow [u,e.right])
  refine ⟨?_, w', ?_⟩
  · have hl := w'.ev (.const (fun a => a.IsSymm → Lorentz a))
      (.of_forall (fun _ h => h.1.eventually_symm))
    exact filter_all _ => ⟨(¡hl) (¡v).symm, (¡v).normalized⟩
  · exact JetAt.of_bound (B := C.B + d) (by ugrow [u,(ok.std.map Pool.B).level_bound])
      (v.mono fun h => ⟨h.cd,h.bound⟩)

/-! ## Smooth functions of pointwise data -/

open WJ.LC
abbrev Core := Mat 4 4 × V 3
abbrev FrameKey := Core × (V 4 →L[ℝ] Mat 4 4) × (Fin 4 → Matrix SymIx SymIx ℝ)

def core (l : Coeff) (z : V 4) (p : V 3) : Core :=
  ((l z).a,p)

def key (l : Coeff) (z : V 4) (p : V 3) : FrameKey :=
  (core l z p, fderiv ℝ (fun z => (l z).a) z, (l z).b)

namespace Core

def Nice (q : Core) := GoodA q.1 ∧ q.2 ≠ 0

def cv (q : Core) := wav q.1⁻¹ q.2
def ham0 (q : Core) := ham q.1⁻¹ q.2
def spd (q : Core) := -(q.1 *ᵥ q.cv) 0

lemma sliced {g : Mat 4 4} (h : GoodA g) : Sliced g⁻¹ :=
  ⟨h.1.inv, by rw [mat_inv_inv h.1.det_ne,h.2]; norm_num⟩

namespace Nice
variable {q : Core} (h : q.Nice) {n : ℕ∞ω}
include h

lemma pos : 0 < q.spd := by
  have e := (wav_spec (sliced h.1) h.2).neg
  rw [mat_inv_inv h.1.1.det_ne] at e
  exact neg_pos.mpr e

lemma open_cd :
    ContDiffAt ℝ n (fun x : Core => (x.1⁻¹,x.2)) q :=
  (contDiffAt_fst.matrix_inv h.1.1.det_ne).prodMk contDiffAt_snd

lemma cd_cv : ContDiffAt ℝ n cv q :=
  (cd_wav (sliced h.1) h.2).comp q h.open_cd

lemma cd_ham : ContDiffAt ℝ n ham0 q :=
  (Bichar.cd_ham (sliced h.1) h.2).comp q h.open_cd

lemma cd_vel : ContDiffAt ℝ n (fun x : Core => Bichar.vel x.1⁻¹ x.2) q := by
  have e := (Bichar.cd_vel (n := n) (sliced h.1) h.2).comp q h.open_cd
  exact e

lemma cd_spd : ContDiffAt ℝ n spd q :=
  (contDiffAt_pi.mp (contDiffAt_fst.matrix_mulVec h.cd_cv) 0).neg

end Nice
end Core

namespace FrameKey
open Micro.Extensions

def drive (q : FrameKey) : Phase :=
  (Bichar.vel q.1.1⁻¹ q.1.2,
    -sp (fun i => fderiv ℝ Core.ham0 q.1 (q.2.1 (Pi.single i 1), 0)))

def fee (q : FrameKey) : Matrix SymIx SymIx ℝ :=
  rate q.1.1 (fun j => ∑ i, q.2.1 (Pi.single i 1) i j) q.2.2 q.1.cv

variable {q : FrameKey} (h : q.1.Nice) {n : ℕ∞ω}
include h

lemma cd_drive : ContDiffAt ℝ n drive q := by
  refine (h.cd_vel.comp q contDiffAt_fst).prodMk
    ((contDiffAt_pi.mpr fun i => ?_).sp.neg)
  exact ((h.cd_ham.fderiv_right le_rfl).comp q contDiffAt_fst).clm_apply
    ((contDiffAt_snd.fst.clm_apply contDiffAt_const).prodMk contDiffAt_const)

lemma cd_fee : ContDiffAt ℝ n fee q := by
  have d : ContDiffAt ℝ n (fun x : FrameKey => fun j => ∑ i, x.2.1 (Pi.single i 1) i j) q :=
    contDiffAt_pi.mpr fun j => ContDiffAt.sum fun i _ =>
      (contDiffAt_snd.fst.clm_apply contDiffAt_const).cmat_entry i j
  have u := contDiffAt_fst.fst.prodMk (d.prodMk
    (contDiffAt_snd.snd.prodMk (h.cd_cv.comp q contDiffAt_fst)))
  have e := (rate_cd (I := SymIx) ((neg_pos.mp h.pos).ne)).comp q u
  exact e

end FrameKey

lemma key_fee {l : Coeff} {s : ℝ} {e : Phase} :
    (key l (tx s e.1) e.2).fee = fiberRate l s e := by
  rfl

lemma key_drive {l : Coeff} {z : V 4} {p : V 3}
    (hd : DifferentiableAt ℝ l z) (ha : GoodA (l z).a) (hp : p ≠ 0) :
    (key l z p).drive = (Bichar.vel (met l z) p, force (met l) z p) := by
  have h : (core l z p).Nice := ⟨ha,hp⟩
  have g : fderiv ℝ (fun z => ham (met l z) p) z =
      fderiv ℝ Core.ham0 (core l z p) ∘L (fderiv ℝ (fun z => (l z).a) z).prod 0 :=
    ((h.cd_ham (n := 1)).differentiableAt (by decide)).hasFDerivAt.comp z
      (f := fun z => core l z p) (hd.fst.hasFDerivAt.prodMk (hasFDerivAt_const ..)) |>.fderiv
  unfold force grad pd
  rw [g]
  rfl

attribute [irreducible] Core.cv Core.spd FrameKey.drive FrameKey.fee

variable {p : Hy (V 3)}

lemma norm_ne {E : Type} [NormedAddCommGroup E] {x : Hy E} (h : ‖x‖ ≐[sm] 1) : Ev (x ≠ 0) := by
  have e : Ev (‖x‖ ≠ 0) := by ugrow [h]
  exact e.mono fun he => norm_ne_zero_iff.mp he

namespace First
variable (h : First l z)
include h

lemma warm_core (hp : ‖p‖ ≐[sm] 1) : Warm Core.Nice (core l z p) :=
  h.warm.prodMk (warm_ne_iff.mpr hp)

lemma warm_key (hp : ‖p‖ ≐[sm] 1) :
    Warm (fun q : FrameKey => q.1.Nice) (key l z p) := by
  have w := (h.warm_core hp).prodMk
    ((Warm.of_lim (h.low.fst.fderiv (k := 6)).val).prodMk (Warm.of_lim h.low.snd.fst.val))
  exact w.mono (.of_forall fun _ h => h.1)

lemma drive (hp : Ev (p ≠ 0)) :
    Ev ((key l z p).drive = (Bichar.vel (met l z) p, force (met l) z p)) :=
  filter_all _ => key_drive ((¡h.low.cd).differentiableAt (by decide)) (¡h.good) (¡hp)

lemma flow_unit (hp : ‖p‖ ≐[sm] 1) :
    ‖Bichar.vel (met l z) p‖ ≲[sm] 1 ∧ ‖force (met l) z p‖ ≲[sm] 1 := by
  have w := (h.warm_key hp).limited (.const FrameKey.drive)
    (.of_forall (fun _ hh => (FrameKey.cd_drive (n := 0) hh).continuousAt))
  unfold Lim at w
  vgrow [w,h.drive (norm_ne hp)]

lemma wav_unit (hp : ‖p‖ ≐[sm] 1) :
    Warm (· ≠ 0) (wav (met l z) p) := by
  have w := warm_map (Q := (· ≠ 0)) Core.cv (h.warm_core hp)
    (.of_forall fun q h => ⟨fun e => h.2 (by
      simpa [Core.cv,wav] using congrArg sp e), (h.cd_cv (n := 0)).continuousAt⟩)
  unfold Core.cv at w
  exact w

lemma spd_unit (hp : ‖p‖ ≐[sm] 1) :
    Warm (0 < ·) (core l z p).spd :=
  warm_map Core.spd (h.warm_core hp)
    (.of_forall fun _ h => ⟨h.pos, (h.cd_spd (n := 0)).continuousAt⟩)

end First

lemma normalize {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : Hy E} (hx : Ev (x ≠ 0)) :
    ∃ r : Hy ℝ, Ev (0 < r) ∧ ‖r • x‖ ≐[sm] 1 ∧ r * ‖x‖ ≐[sm] 1 := by
  refine ⟨‖x‖⁻¹, ?_⟩
  vgrow [show Ev (0 < ‖x‖) from hx.mono fun h => norm_pos_iff.mpr h]

namespace First
variable (h : First l z)
include h

lemma vel (hp : Ev (p ≠ 0)) : ‖Bichar.vel (met l z) p‖ ≲[sm] 1 := by
  obtain ⟨r,hr,u,_⟩ := normalize hp
  vgrow [(h.flow_unit u).1,
    show Ev (Bichar.vel (met l z) (r • p) = _) from hr.mono fun pr => vel_smul _ _ pr]

lemma force_bound (hp : Ev (p ≠ 0)) : ‖force (met l) z p‖ ≲[sm] ‖p‖ := by
  obtain ⟨r,hr,u,v⟩ := normalize hp
  vgrow [hr,v,(h.flow_unit u).2,
    show Ev (force (met l) z (r • p) = _) from hr.mono fun pr => force_smul _ _ _ pr.le]

lemma norm_wav (hp : Ev (p ≠ 0)) : ‖wav (met l z) p‖ ≐[sm] ‖p‖ := by
  obtain ⟨r,hr,u,v⟩ := normalize hp
  vgrow [hr,v,warm_ne (h.wav_unit u),
    show Ev (wav (met l z) (r • p) = _) from hr.mono fun pr => wav_smul _ _ pr.le]

end First

variable {s t : Hy ℝ} {e : Hy Phase}

lemma speed_core {l : Coeff} {s : ℝ} {e : Phase} :
    speed l s e = (core l (tx s e.1) e.2).spd := by
  rw [Core.spd,Core.cv]; rfl

lemma First.speed_unit (h : First l (tx s e.1)) (hp : ‖e.2‖ ≐[sm] 1) :
    Warm (0 < ·) (speed l s e) := by
  simp only [speed_core]
  exact h.spd_unit hp

lemma First.speed_same (h : First l (tx s e.1)) (hp : Ev (e.2 ≠ 0)) :
    speed l s e ≐[sm] ‖e.2‖ := by
  obtain ⟨r,hr,u,v⟩ := normalize hp
  have w := warm_ne ((First.speed_unit (e := rescale r e) h u).mono (.of_forall fun _ h => h.ne'))
  ugrow [w,hr,v, show Ev (speed l s (rescale r e) = _) from hr.mono fun pr => speed_rescale pr]

lemma First.rate (h : First l (tx s e.1)) (hp : Ev (e.2 ≠ 0)) :
    ‖fiberRate l s e‖ ≲[sm] 1 := by
  obtain ⟨r,hr,u,_⟩ := normalize hp
  have w := (h.warm_key u).limited (.const FrameKey.fee)
    (.of_forall (fun _ hh => (FrameKey.cd_fee (n := 0) hh).continuousAt))
  unfold Lim at w
  vgrow [w, show Ev ((key l (tx s e.1) (r • e.2)).fee = fiberRate l s e)
    from hr.mono fun pr => (key_fee (e := rescale r e)).trans (fiberRate_rescale pr)]

/-! ## Extending on a slab -/

def mulR : Matrix SymIx SymIx ℝ →L[ℝ] Matrix SymIx SymIx ℝ →L[ℝ] Matrix SymIx SymIx ℝ :=
  bundle₂ (· * ·) add_mul (fun _ _ _ => smul_mul_assoc ..)
    mul_add (fun _ _ _ => mul_smul_comm ..)

section
variable {g : Met} {s t : ℝ} {e : Phase}

private lemma ray_d1 (h : Lives g s e t) :
    HasDerivAt (fun u => (ray g s e u).1) (field g (t,ray g s e t)).1 t := by
  have d := hasFDerivAt_fst.comp_hasDerivAt t h.deriv
  exact d

private lemma ray_d2 (h : Lives g s e t) :
    HasDerivAt (fun u => (ray g s e u).2) (field g (t,ray g s e t)).2 t := by
  have d := hasFDerivAt_snd.comp_hasDerivAt t h.deriv
  exact d
end

private lemma cover {l : Coeff} {s t : ℝ} {e : Phase} {B : ℝ} (pos : 0 < B)
    (h : ∀ z : V 4, z 0 ∈ uIcc s t →
       Bichar.Regular (met l) z ∧ ContinuousAt (fun x => (l x).b) z)
    (v : ∀ z : V 4, z 0 ∈ uIcc s t → ∀ p, p ≠ 0 → ‖Bichar.vel (met l z) p‖ ≤ B)
    (he : e.2 ≠ 0) : Along l s e t := by
  let f := ray (met l) s e
  let K := uIcc s t ×ˢ Metric.closedBall e.1 (B * |t-s|)
  have kc : IsCompact ((txCLE 3) '' K) :=
    (isCompact_uIcc.prod (isCompact_closedBall ..)).image (txCLE 3).continuous
  refine ⟨?_, fun u hu => (h _ (by simpa)).2⟩
  refine (trap_compact kc ?_ isOpen_univ (subset_univ _)
    (convex_uIcc s t).isPreconnected left_mem_uIcc right_mem_uIcc
    ⟨(h _ (by simp)).1, he⟩ (mem_univ _) ?_).lives
  · rintro _ ⟨⟨u,x⟩,hw,rfl⟩
    exact (h (tx u x) (by simpa using hw.1)).1
  intro u hu hv
  refine ⟨(u,(f u).1),⟨hu,?_⟩,rfl⟩
  have a := (convex_uIcc s u).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => (f t).1) (f' := fun t => (field (met l) (t,f t)).1)
    (fun _ ht => (ray_d1 (hv.lives.sub ht)).hasDerivWithinAt)
    (fun t ht => v (tx t (f t).1) (by simpa using (uIcc_subset_uIcc_left hu ht))
      _ (hv.lives.sub ht).finish.2) left_mem_uIcc right_mem_uIcc
  rw [Metric.mem_closedBall, dist_eq_norm]
  apply le_trans _ (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hu) pos.le)
  simpa [f] using a

/-- All events at limited time separation from o satisfy the low envelope. -/
def Deck (l : Hy Coeff) (o : Hy ℝ) : Prop :=
  ∀ z : Hy (V 4), z 0 - o ≲[sm] 1 → First l z

variable {o u : Hy ℝ}

lemma triangle (a : s - o ≲[sm] 1) (b : t - s ≲[sm] 1) : t - o ≲[sm] 1 := by
  ugrow [a,b,show Ev (t - s + (s - o) = t - o) from .of_forall (sub_add_sub_cancel ..)]

lemma between (b : t - s ≲[sm] 1) (hu : Ev (u ∈ uIcc s t)) : u - s ≲[sm] 1 := by
  ugrow [b,show Ev (|u-s| ≤ |t-s|) from hu.mono fun h => abs_sub_left_of_mem_uIcc h]

namespace Deck

lemma shift (h : Deck l o) (hs : s - o ≲[sm] 1) : Deck l s :=
  fun z hz => h z (triangle hs hz)

lemma now (h : Deck l (z 0)) : First l z :=
  h z (by simp only [sub_self]; ugrow [])

lemma tx_at (h : Deck l s) (ht : t - s ≲[sm] 1) {x : Hy (V 3)} : First l (tx t x) :=
  h _ (by simpa using ht)

lemma tx_now (h : Deck l s) {x : Hy (V 3)} : First l (tx s x) :=
  h.tx_at (by simp only [sub_self]; ugrow [])

lemma regular (h : Deck l (z 0)) : Ev (Bichar.Regular (met l) z) := by
  have sn : Ev (∀ᶠ w in 𝓝 z, Sliced (met l w)) := locally sm fun w hw => by
    have f := h w (by vgrow [hw,show Ev ((w-z : V 4) 0 = w 0 - z 0) from .of_forall rfl])
    exact f.good.mono fun g => Core.sliced g
  filter_upwards [sn,h.now.low.cd,h.now.good] with i s c a
  exact ⟨(c.fst.of_le (by decide)).matrix_inv a.1.det_ne,s⟩

lemma along_any (h : ∀ u : Hy ℝ, Ev (u ∈ uIcc s t) → Deck l u) (he : Ev (e.2 ≠ 0)) :
    Ev (Along l s e t) := by
  obtain ⟨B,_,bp,b⟩ := (sm).uniform
    (fun y : V 4 × V 3 => y.1 0 ∈ uIcc s t ∧ y.2 ≠ 0)
    (fun y => ‖Bichar.vel (met l y.1) y.2‖) (fun _ => 1)
    (fun y hy => (h _ hy.left).now.vel hy.right)
  have a : Ev (∀ z, z 0 ∈ uIcc s t →
      Bichar.Regular (met l) z ∧ ContinuousAt (fun x => (l x).b) z) :=
    ev_forall.mpr fun z => ev_imp.mpr fun hz =>
      (h _ hz).regular.and ((h _ hz).now.low.cd.mono fun c => c.snd.fst.continuousAt)
  filter_upwards [he,bp,b,a] with i he bp b a
  exact cover bp a (fun z hz p hp => by simpa using b (z,p) ⟨hz,hp⟩) he

lemma along (h : Deck l s) (ht : t - s ≲[sm] 1) (he : Ev (e.2 ≠ 0)) :
    Ev (Along l s e t) :=
  along_any (fun _ hu => h.shift (between ht hu)) he

end Deck

/-! ## Derivative bounds on intervals -/

lemma lim_exp (h : s ≲[sm] 1) : Real.exp s ≲[sm] 1 := by
  have w := Warm.of_lim (x := s) (by unfold Lim; ugrow [h])
  have d := w.limited (.const Real.exp) (.of_forall fun _ _ => Real.continuous_exp.continuousAt)
  unfold Lim at d
  ugrow [d]

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f f' : Hy (ℝ → E)}

lemma gron (ht : t - s ≲[sm] 1)
    (h : ∀ u : Hy ℝ, Ev (u ∈ uIcc s t) →
      Ev (HasDerivAt f (f' u) u) ∧ ‖f' u‖ ≲[sm] ‖f u‖) : ‖f t‖ ≲[sm] ‖f s‖ := by
  obtain ⟨K,hk,_,g⟩ := (sm).uniform (· ∈ uIcc s t) (fun u => ‖f' u‖) (fun u => ‖f u‖)
    (fun u hu => (h u hu).2)
  have a : Ev (∀ u ∈ uIcc s t, HasDerivAt f (f' u) u) :=
    ev_forall.mpr fun u => ev_imp.mpr fun hu => (h u hu).1
  have e : Ev (‖f t‖ ≤ ‖f s‖ * Real.exp (K * |t-s|)) := by
    filter_upwards [g,a] with i g a
    rw [← gronwallBound_ε0]
    exact norm_le_gronwall (fun u hu => (a u hu).hasDerivWithinAt)
      le_rfl (fun u hu => by simpa using g u hu)
  ugrow [e,lim_exp (s := K * |t-s|) (by ugrow [hk,ht])]

lemma slope {b : Budget} {A : Hy ℝ}
    (h : ∀ u : Hy ℝ, Ev (u ∈ uIcc s t) →
      Ev (HasDerivAt f (f' u) u) ∧ ‖f' u‖ ≲[b] A) :
    ‖f t - f s‖ ≲[b] (t-s)*A := by
  obtain ⟨K,hk,_,g⟩ := b.uniform (· ∈ uIcc s t) (fun u => ‖f' u‖) (fun _ => A)
    (fun u hu => (h u hu).2)
  have a : Ev (∀ u ∈ uIcc s t, HasDerivAt f (f' u) u) :=
    ev_forall.mpr fun u => ev_imp.mpr fun hu => (h u hu).1
  have e : Ev (‖f t - f s‖ ≤ (K * |A|) * ‖t-s‖) := by
    filter_upwards [g,a] with i g a
    exact (convex_uIcc s t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu => (a u hu).hasDerivWithinAt)
      (fun u hu => (le_abs_self _).trans (g u hu)) left_mem_uIcc right_mem_uIcc
  ugrow [e,hk]

end

/-! ## Limited-time control -/

namespace Deck

variable (h : Deck l s) (he : Ev (e.2 ≠ 0)) (ht : t - s ≲[sm] 1)
include h he ht
local notation "q" => ray (met l) s e

lemma freq_ne : Ev ((q t).2 ≠ 0) :=
  (h.along ht he).mono fun k => k.lives.finish.2

private lemma force_ray :
    Ev (HasDerivAt (fun u => (q u).2) (field (met l) (t,q t)).2 t) ∧
    ‖(field (met l) (t,q t)).2‖ ≲[sm] ‖(q t).2‖ :=
  ⟨(h.along ht he).mono fun k => ray_d2 k.lives,
    (h.tx_at ht).force_bound (h.freq_ne he ht)⟩

lemma freq : ‖(q t).2‖ ≐[sm] ‖e.2‖ := by
  have a := gron (f := fun u => (q u).2) (f' := fun u => (field (met l) (u,q u)).2) ht
    (fun _ hu => h.force_ray he (between ht hu))
  have b := gron (f := fun u => (q u).2) (f' := fun u => (field (met l) (u,q u)).2)
    (show s - t ≲[sm] 1 by
      ugrow [ht,show Ev (s - t = -(t - s)) from .of_forall (neg_sub ..).symm])
    (fun _ hu => h.force_ray he (between ht (hu.mono fun hu => by rwa [uIcc_comm])))
  simp only [ray_self] at a b
  exact ⟨a,b⟩

lemma move_fst : ‖(q t).1 - e.1‖ ≲[sm] t-s := by
  have a := slope (s := s) (t := t) (f := fun u => (q u).1)
    (f' := fun u => (field (met l) (u,q u)).1) (b := sm) (A := 1)
    (fun _ hu =>
      have d := between ht hu
      ⟨(h.along d he).mono fun k => ray_d1 k.lives,
        (h.tx_at d).vel (h.freq_ne he d)⟩)
  simpa only [ray_self, mul_one] using a

lemma move_snd : ‖(q t).2 - e.2‖ ≲[sm] (t-s) * ‖e.2‖ := by
  have a := slope (s := s) (t := t) (f := fun u => (q u).2)
    (f' := fun u => (field (met l) (u,q u)).2) (b := sm) (A := ‖e.2‖)
    (fun _ hu =>
      have d := between ht hu
      ⟨(h.force_ray he d).1, (h.force_ray he d).2.trans (h.freq he d).1⟩)
  simpa only [ray_self] using a

lemma along_ev : Ev (∀ᶠ u in 𝓝 t, Along l s e u) :=
  locally sm fun _ hu => h.along (triangle ht (by ugrow [hu])) he

lemma transport : ‖transportHalf l s e t‖ ≲[sm] 1 := by
  refine (gron (f' := fun u => fiberRate l u (q u) * transportHalf l s e u) ht ?_).trans ?_
  swap
  · simp only [transportHalf_self]
    exact (Ultra.Std.const _).level_bound
  intro u hu
  have d := between ht hu
  have m := (h.tx_at d).rate (h.freq_ne he d)
  refine ⟨(h.along_ev he d).mono fun a => Along.deriv a, ?_⟩
  change ‖mulR (fiberRate l u (q u)) (transportHalf l s e u)‖ ≲[sm] _
  vgrow [m]

lemma speed_ratio :
    speed l s e / speed l t (q t) ≐[sm] 1 := by
  have a := h.tx_now.speed_same he
  have b := (h.tx_at ht).speed_same (h.freq_ne he ht)
  ugrow [a,b,h.freq he ht,show Ev (‖e.2‖ ≠ 0) from he.mono fun h => norm_ne_zero_iff.mpr h]

lemma transport0_lim : ‖transport0 l s e t‖ ≲[sm] 1 := by
  unfold transport0
  vgrow [h.speed_ratio he ht,h.transport he ht]

end Deck

lemma warm_closed {E : Type} [NormedAddCommGroup E] [ProperSpace E]
    {x : Hy E} {P : E → Prop}
    (h : ‖x‖ ≲[sm] 1) (e : Ev (P x)) (hp : IsClosed {y | P y}) :
    Warm P x := by
  obtain ⟨B,bs,a⟩ := Budget.ok_level_iff.mp ((Budget.bound_one _).mp h)
  have m : Ev (x ∈ Metric.closedBall 0 B ∩ {y | P y}) :=
    (a.and e).mono fun h => ⟨by simpa using h.1,h.2⟩
  exact (Warm.of_compact (bs.map fun r => Metric.closedBall 0 r ∩ {y | P y})
    (.of_forall (by intro; exact (isCompact_closedBall ..).inter_right hp)) m).mono
      (.of_forall (fun _ h => h.2))

private lemma warm_unit {E : Type} [NormedAddCommGroup E] [ProperSpace E]
    [Monoid E] [ContinuousMul E] [IsDedekindFiniteMonoid E]
    {x y : Hy E} (hx : ‖x‖ ≲[sm] 1) (hy : ‖y‖ ≲[sm] 1) (e : Ev (y*x = 1)) :
    Warm IsUnit x := by
  have w : Warm (fun z => z.2 * z.1 = 1) (x,y) :=
    warm_closed (by vgrow [hx,hy]) e
      (isClosed_eq (continuous_snd.mul continuous_fst) continuous_const)
  have a := warm_map (Q := IsUnit) Prod.fst w (.of_forall fun _ h =>
    ⟨⟨⟨_,_,mul_eq_one_comm.mp h,h⟩,rfl⟩,continuousAt_fst⟩)
  exact a

lemma Deck.transport0_warm (h : Deck l s) (he : Ev (e.2 ≠ 0)) (ht : t-s ≲[sm] 1) :
    Warm IsUnit (transport0 l s e t) := by
  have a := h.along ht he
  have b := h.transport0_lim he ht
  have c := (h.shift ht).transport0_lim (h.freq_ne he ht) (t := s) (by
    ugrow [ht,show Ev (s-t = -(t-s)) from .of_forall (neg_sub ..).symm])
  exact warm_unit b c
    (a.mono fun h => (Along.cocycle0 h (h.sub left_mem_uIcc)).trans (transport0_self h.lives.start))

/-! ## Lipschitz estimates and Medium from low derivative bounds -/

section
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {b : Budget} {a : Hy ℝ} {x y : Hy E} {u : Hy F} {z : Hy (E × F)}

lemma vbAdd (h : ‖x‖ ≲[b] a) (g : ‖y‖ ≲[b] a) :
    ‖x+y‖ ≲[b] a := by vgrow [h,g]

lemma vbSub (h : ‖x‖ ≲[b] a) (g : ‖y‖ ≲[b] a) :
    ‖x-y‖ ≲[b] a := by vgrow [h,g]

lemma vbPair (h : ‖x‖ ≲[b] a) (g : ‖u‖ ≲[b] a) :
    ‖(x,u)‖ ≲[b] a := by vgrow [h,g]

lemma vbSplit (h : ‖z‖ ≲[b] a) :
    ‖z.1‖ ≲[b] a ∧ ‖z.2‖ ≲[b] a := by vgrow [h]

lemma vbTiny (h : ‖z‖ ≺[b] a) :
    ‖z.1‖ ≺[b] a ∧ ‖z.2‖ ≺[b] a := by vgrow [h]

end

lemma mini_lip {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x y : Hy E} {f : Hy (E → F)}
    (h : ∀ z : Hy E, ‖z-x‖ ≺[sm] 1 →
      Ev (DifferentiableAt ℝ f z) ∧ ‖fderiv ℝ f z‖ ≲[sm] 1)
    (e : ‖x-y‖ ≺[sm] 1) :
    ‖f x - f y‖ ≲[sm] ‖x-y‖ := by
  let K : Hy (Set E) := Metric.closedBall x ‖y-x‖
  have k (z : Hy E) (hz : Ev (z ∈ K)) : ‖z-x‖ ≺[sm] 1 := by
    ugrow [e,show Ev (‖z-x‖ ≤ ‖x-y‖) by simpa [K,dist_eq_norm,norm_sub_rev] using hz]
  have a : Ev (∀ z ∈ K, DifferentiableAt ℝ f z) :=
    ev_forall.mpr fun z => ev_imp.mpr fun hz => (h z (k z hz)).1
  obtain ⟨C,hc,_,b⟩ := (sm).uniform (· ∈ K) (fun z => ‖fderiv ℝ f z‖) (fun _ => 1)
    (fun z hz => (h z (k z hz)).2)
  have d : Ev (‖f x - f y‖ ≤ C * ‖x-y‖) := by
    filter_upwards [a,b] with i a b
    exact (convex_closedBall ..).norm_image_sub_le_of_norm_fderiv_le a (by simpa using b)
      (by simp [K,dist_eq_norm]) (by simp [K])
  ugrow [hc,d]

def push (l : Coeff) (d : ℝ × ℝ × Phase) : Phase :=
  ray (met l) d.1 d.2.2 d.2.1
def pushCov (l : Coeff) (d : ℝ × ℝ × Phase) : V 4 :=
  cov (met l) d.1 d.2.2

/-- Hypothesis to be discharged together with the higher estimates. -/
structure Mild (l : Hy Coeff) : Prop where
  ray {s t : Hy ℝ} {e : Hy Phase} :
    Deck l s → t-s ≲[sm] 1 → ‖e.2‖ ≐[sm] 1 →
      Ev (DifferentiableAt ℝ (push l) (s,t,e)) ∧
        ‖fderiv ℝ (push l) (s,t,e)‖ ≲[sm] 1
  cov {s t : Hy ℝ} {e : Hy Phase} :
    Deck l s → t-s ≲[sm] 1 → ‖e.2‖ ≐[sm] 1 →
      Ev (DifferentiableAt ℝ (pushCov l) (s,t,e)) ∧
        ‖fderiv ℝ (pushCov l) (s,t,e)‖ ≲[sm] 1

namespace Deck

lemma norm_cov (h : Deck l s) (he : Ev (e.2 ≠ 0)) :
    ‖cov (met l) s e‖ ≐[sm] ‖e.2‖ :=
  h.tx_now.norm_wav he

section
variable {s' t' : Hy ℝ} {f : Hy Phase}

local notation "D" => (s,t,e)
local notation "D'" => (s',t',f)
local notation "Δ" => ‖(s,t,e)-(s',t',f)‖
local notation "R" => ray (met l) s e t
local notation "R'" => ray (met l) s' f t'
local notation "c" => cov (met l) s e
local notation "c'" => cov (met l) s' f

private lemma lip_unit (m : Mild l) (h : Deck l s) (h' : Deck l s')
    (ht : t-s ≲[sm] 1) (ht' : t'-s' ≲[sm] 1)
    (p : ‖e.2‖ ≐[sm] 1) (hf : Ev (f.2 ≠ 0)) :
    ‖R-R'‖ ≲[sm] Δ ∧ ‖c-c'‖ ≲[sm] Δ := by
  by_cases hd : Δ ≺[sm] 1
  · have near (z : Hy (ℝ × ℝ × Phase)) (hz : ‖z-D‖ ≺[sm] 1) :
        Deck l z.1 ∧ z.2.1-z.1 ≲[sm] 1 ∧ ‖z.2.2.2‖ ≐[sm] 1 := by
      have v := vbTiny hz
      have a : z.1-s ≲[sm] 1 := by
        have g : ‖z.1-s‖ ≺[sm] 1 := v.1; ugrow [g]
      have b : z.2.1-t ≲[sm] 1 := by
        have g : ‖z.2.1-t‖ ≺[sm] 1 := (vbTiny v.2).1; ugrow [g]
      have e1 : ‖z.2.2.2-e.2‖ ≺[sm] 1 := (vbTiny (vbTiny v.2).2).2
      refine ⟨h.shift a, triangle ?_ (triangle ht b), ?_⟩
      · ugrow [a,show Ev (s-z.1 = -(z.1-s)) from .of_forall (neg_sub ..).symm]
      · vgrow! [e1,p]
    exact ⟨mini_lip (x := D) (y := D') (f := push l) (fun z hz =>
      let ⟨ha,hb,hp⟩ := near z hz
      m.ray (e := z.2.2) ha hb hp) hd,
      mini_lip (x := D) (y := D') (f := pushCov l) (fun z hz =>
        let ⟨ha,hb,hp⟩ := near z hz
        m.cov (e := z.2.2) ha hb hp) hd⟩
  have he := norm_ne p
  have B := not_not.mp hd
  obtain ⟨u,v⟩ := vbSplit (vbSplit
    (vbSplit (show Δ ≲[sm] Δ from .rfl)).2).2
  change ‖e.1-f.1‖ ≲[sm] _ at u
  change ‖e.2-f.2‖ ≲[sm] _ at v
  have a := p.1.trans B
  have b : ‖f.2‖ ≲[sm] Δ := by simpa only [sub_sub_cancel] using vbSub a v
  have x := vbSub (vbAdd ((h.move_fst he ht).trans (ht.trans B)) u)
    ((h'.move_fst hf ht').trans (ht'.trans B))
  simp only [sub_add_sub_cancel,sub_sub_sub_cancel_right] at x
  have y := vbSub ((h.freq he ht).1.trans a) ((h'.freq hf ht').1.trans b)
  have z := vbSub ((h.norm_cov he).1.trans a) ((h'.norm_cov hf).1.trans b)
  exact ⟨vbPair x y, z⟩

lemma cv_rescale {g : Met} {s r : ℝ} {e : Phase} (hr : 0 < r) :
    cov g s (rescale r e) = r • cov g s e :=
  wav_smul _ _ hr.le

lemma phaseErr_same {b : Budget} {k r : Hy ℝ} (hk : Ev (0 < k)) (hr : r*k ≐[b] 1) :
    phaseErr k e f ≐[b] ‖rescale r e - rescale r f‖ := by
  simp only [phaseErr,rescale,Prod.mk_sub_mk,← smul_sub]
  vgrow [hk,hr]

lemma phaseErr_ge {k : Hy ℝ} (hk : Ev (0 < k)) : Ev (0 ≤ phaseErr k e f) := by
  unfold phaseErr; ugrow [hk]

local notation "P" => |s-s'| + |t-t'| + phaseErr ‖Prod.snd e‖ e f

lemma lip (m : Mild l) (h : Deck l s) (h' : Deck l s')
    (ht : t-s ≲[sm] 1) (ht' : t'-s' ≲[sm] 1)
    (he : Ev (e.2 ≠ 0)) (hf : Ev (f.2 ≠ 0)) :
    phaseErr ‖e.2‖ R R' ≲[sm] P ∧ ‖c-c'‖ / ‖e.2‖ ≲[sm] P := by
  have hk : Ev (0 < ‖e.2‖) := he.mono fun h => norm_pos_iff.mpr h
  obtain ⟨r,rp,u,v⟩ := normalize he
  have hn : Ev ((rescale r f).2 ≠ 0) := filter_all _ => smul_ne_zero (¡rp).ne' (¡hf)
  obtain ⟨a,b⟩ := lip_unit (e := rescale r e) m h h' ht ht' u hn
  have d : ‖(s,t,rescale r e)-(s',t',rescale r f)‖ ≲[sm] P := by
    simp only [Prod.mk_sub_mk]
    vgrow [phaseErr_same (e := e) (f := f) hk v,phaseErr_ge (e := e) (f := f) hk]
  constructor
  · apply (phaseErr_same hk v).1.trans
    vgrow [a.trans d,
      show Ev (rescale r R - rescale r R' =
          ray (met l) s (rescale r e) t - ray (met l) s' (rescale r f) t') from
        rp.mono fun p => by rw [ray_rescale p, ray_rescale p]]
  · vgrow [b.trans d,v,
      show Ev (cov (met l) s (rescale r e) - cov (met l) s' (rescale r f) = r • (c-c')) from
        rp.mono fun p => by rw [cv_rescale p,cv_rescale p,smul_sub]]

lemma lip_cov (m : Mild l) (h : Deck l s) (h' : Deck l s')
    (he : Ev (e.2 ≠ 0)) (hf : Ev (f.2 ≠ 0)) :
    ‖c-c'‖ / ‖e.2‖ ≲[sm] |s-s'| + phaseErr ‖e.2‖ e f := by
  apply (h.lip (t := s) (t' := s') m h'
    (by simp only [sub_self]; ugrow []) (by simp only [sub_self]; ugrow []) he hf).2.trans
  ugrow [phaseErr_ge (e := e) (f := f)
    (show Ev (0 < ‖e.2‖) from he.mono fun h => norm_pos_iff.mpr h)]

lemma domain (h : Deck l s) (he : Ev (e.2 ≠ 0)) :
    Ev ((s,e) ∈ Bichar.domain (met l)) :=
  (h.along (t := s) (by simp only [sub_self]; ugrow []) he).mono fun h => h.lives.start

local notation "b" => cov (met l) s (Prod.fst e, -Prod.snd e)

lemma apart (h : Deck l s) (he : Ev (e.2 ≠ 0)) : ‖e.2‖ ≲[sm] ‖c+b‖ := by
  have a : Ev ((c+b : V 4) 0 = 2 * speed l s e) :=
    filter_all _ => (WKB.roots (¡(h.domain he)) (¡(h.tx_now (x := e.1)).good).2).1
  vgrow [a,h.tx_now.speed_same he]

lemma sep (m : Mild l) (h : Deck l s)
    (d : |s-s'| + ‖e.1-f.1‖ ≺[sm] 1) (he : Ev (e.2 ≠ 0)) (hf : Ev (f.2 ≠ 0)) :
    ‖e.2‖ ≲[sm] ‖c+c'‖ := by
  have h' := h.shift (s := s') (by
    ugrow [d,show Ev (s'-s = -(s-s')) from .of_forall (neg_sub ..).symm])
  have lip := h.lip_cov m h' (e := (e.1,-e.2))
    (he.mono fun h => neg_ne_zero.mpr h) hf
  simp only [phaseErr, norm_neg, show ∀ a d : V 3, -a-d = -(a+d) from fun _ _ => by abel] at lip
  have sp_le : Ev (‖e.2+f.2‖ ≤ ‖c+c'‖) := .of_forall (by
    intro; simpa [sp_add,cov] using norm_sp_le (c+c'))
  have tri : Ev (‖c+b‖ ≤ ‖c+c'‖ + ‖b-c'‖) := .of_forall (by
    intro
    conv_lhs => rw [show c+b = c+c' + (b-c') by abel]
    exact norm_add_le ..)
  ugrow [d,h.apart he,lip,sp_le,tri]

end

private lemma vertical {z : V 4} (h : sp z = 0) : ‖z‖ = |z 0| := by
  conv_lhs => rw [← tx_sp z, norm_tx,h]
  simp

/-- Inverse characteristic gap. -/
lemma gap {k : Hy (V 4)}
    (h : Deck l (z 0)) (hk : Ev (sp k ≠ 0)) :
    ∃ σ : Hy ℝ, Ev (σ = 1 ∨ σ = -1) ∧
      ‖σ • k - cov (met l) (z 0) (sp z, σ • sp k)‖ ≲[sm] bil (l z).a k k / ‖k‖ := by
  let a : Hy (V 4) := cov (met l) (z 0) (sp z,sp k)
  let b : Hy (V 4) := cov (met l) (z 0) (sp z,-sp k)
  have big : ‖k‖ ≲[sm] ‖k-a‖ + ‖-k-b‖ := by
    have ha : ‖a‖ ≲[sm] ‖a+b‖ := (h.norm_cov (e := (sp z, sp k)) hk).1.trans (h.apart hk)
    have e : Ev (k-a+(-k-b) = -(a+b)) := .of_forall (by intro; abel)
    vgrow! [ha,e]
  have d := h.domain (e := (sp z,sp k)) hk
  have n := (h.tx_now (x := sp z)).good
  have eq : Ev (|bil (l z).a k k| = ‖k-a‖ * ‖-k-b‖) := by
    filter_upwards [d,n] with i d n
    have e : bil (l (tx (z 0) (sp z))).a k k = -(k 0-a 0) * (k 0 + b 0) :=
      WKB.characteristic d n.2 rfl
    rw [tx_sp] at e
    rw [e, show -k-b = -(k+b) by abel, norm_neg, vertical (z := k-a),
      vertical (z := k+b), abs_mul, abs_neg]
    · rfl
    · simp [sp_add,b,cov]
    · simp [sp_sub,a,cov]
  have p : Ev (‖k‖ ≠ 0) := hk.mono fun h => norm_ne_zero_iff.mpr fun e => h (by simp [e])
  by_cases small : ‖k-a‖ ≲[sm] ‖-k-b‖
  · refine ⟨1, .of_forall (.inl rfl), ?_⟩
    simp only [one_smul]
    ugrow [eq,p,big,small]
  · refine ⟨-1, .of_forall (.inr rfl), ?_⟩
    simp only [neg_one_smul]
    ugrow [eq,p,big,small]

end Deck

section
variable [Scale]

lemma medium (m : Mild l) (ok : Scale.Ok)
    (h : ∀ s : Hy ℝ, NearTime o s → Deck l s) : Medium o (met l) where
  ok := ok
  regular hs := (h _ hs).regular
  lives {s t e} hs ht he := by
    have a := Deck.along_any (l := l) (s := s) (t := t) ?_ he
    · exact a.mono fun a => a.lives
    intro u hu
    apply h
    unfold NearTime at *
    ugrow [hs,ht,
      show Ev (|u-s| ≤ |t-s|) from hu.mono fun hu => abs_sub_left_of_mem_uIcc hu,
      show Ev (t-s + (s-o) = t-o) from .of_forall (sub_add_sub_cancel ..),
      show Ev (u-s + (s-o) = u-o) from .of_forall (sub_add_sub_cancel ..)]
  vel hs hp := (h _ hs).now.vel hp
  norm_cov hs := (h _ hs).norm_cov
  lip_cov hs ht := (h _ hs).lip_cov m (h _ ht)
  sep_cov hs := (h _ hs).sep m
  freq hs ht he := (h _ hs).freq he ht
  disp hs ht he := by
    have a := h _ hs
    unfold phaseErr
    ugrow [a.move_fst he ht, a.move_snd he ht]
  lip_ray hs ht ht' d he hf := ((h _ hs).lip m ((h _ hs).shift d) ht ht' he hf).1

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Shop
