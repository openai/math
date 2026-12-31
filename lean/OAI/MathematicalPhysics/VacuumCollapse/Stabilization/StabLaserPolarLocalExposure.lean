module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Reef.Stars
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetInterpolation
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization

/-!
# Jet estimates for the physical field

The `Joint` estimates are a parametrized version of three basic snapshot
bounds. We follow the argument of the wave under joint parameter and
spacetime differentiation. This gives polynomial estimates on all
physical jets (including of the residuals).

We restore the masked pole term and show that the all-orders
condition on windowed WKB residuals really does imply negligible
equation and linearized equation for the rapidly oscillating fields.
See `makeSnapshot`. There's also a compatibility result `beside` for
revisiting linear responses in negligibly different backgrounds.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

namespace Branching.Stab.Laser.Polar.Reef
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Polar

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.Ultra.Grow

open Shop Filter SmoothBranching.Ultra SmoothBranching.Stab.Laser.Ray SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Branching.Stab.Laser.GlobalK SmoothBranching.Stab.Laser.GlobalK
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

open Cove hiding diamond

variable {E F X P : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {β : Budget} {x : Hy X} {f : Hy (X → E)} {s : Hy ℝ}

/-! ### Smooth jet helpers -/

def Center (β : Budget) (f : Hy (X → E)) (x : Hy X) : Prop :=
  TameAt β (fun y ↦ f y - f x) x

namespace Center

lemma run {g : Hy (E → F)} (h : Center β f x) (k : SmoothJetAt β s g (f x)) :
    SmoothJetAt β s (fun y ↦ g (f y)) x :=
  k.comp_centered (f:=@f) h

lemma of_jet (h : TameAt β f x) : Center β f x :=
  h.sub (.const h.val)

lemma const {c : Hy E} : Center β (fun _ ↦ c) x := by
  simp [Center]; exact .zero

lemma self : Center β (fun y ↦ y) x := JAt.id_center

lemma fst {f : Hy (X → E × F)} (h : Center β f x) :
    Center β (fun y ↦ (f y).1) x := JAt.fst h

lemma snd {f : Hy (X → E × F)} (h : Center β f x) :
    Center β (fun y ↦ (f y).2) x := JAt.snd h

lemma pair {g : Hy (X → F)} (h : Center β f x) (k : Center β g x) :
    Center β (fun y ↦ (f y,g y)) x := JAt.prodMk h k

lemma comp {g : Hy (E → F)} (h : Center β f x) (k : Center β g (f x)) :
    Center β (fun y ↦ g (f y)) x := h.run k

lemma add {g : Hy (X → E)} (h : Center β f x) (k : Center β g x) :
    Center β (fun y ↦ f y + g y) x := by
  simpa only [Center, add_sub_add_comm] using JAt.add h k

end Center

lemma prep (t : Hy P) (h : SmoothJetAt β s f x) :
    SmoothJetAt β s (fun y ↦ f y.2) (t,x) :=
  (Center.self (x:=(t,x))).snd.run h

lemma append (t : Hy P) (h : SmoothJetAt β s f x) :
    SmoothJetAt β s (fun y ↦ f y.1) (x,t) :=
  (Center.self (x:=(x,t))).fst.run h

lemma readJet {op : (X → E) → X → F} (r : ReadsJet op) (h : SmoothJetAt β s f x) :
    SmoothJetAt β s (op f) x :=
  ⟨r.allJetAt h.jet, fun _ ↦ h.sm.mono (fun a ↦ r.cd a)⟩

lemma quasilinear {I : Type} [Fintype I] {q : QForm P I}
    {j : Hy (X → P × Jet2 (I → ℝ))} (h : TameAt β j x)
    {u : P × (I → ℝ)} (hn : Near (𝓝 u) ((j x).1,(j x).2.1.1))
    (hq : ∀ᶠ y in 𝓝 u, q.Smooth y) :
    TameAt β (fun y ↦ (q.form 1).resid (j y)) x := by
  have m := h.fst.prodMk h.snd.fst.fst
  have a := m.comp_left (.of_near (hq.mono fun _ k ↦ k.1) hn)
  have c := m.comp_left (.of_near (hq.mono fun _ k ↦ k.2.1) hn)
  have b := m.comp_left (.of_near (hq.mono fun _ k ↦ k.2.2.1) hn)
  have r := m.comp_left (.of_near (hq.mono fun _ k ↦ k.2.2.2) hn)
  have d := h.snd.fst.snd
  simp only [Form.resid, QForm.form, one_pow, one_smul, ← boxJetL_apply]
  exact ((a.bilinear1 _ h.snd.snd).sub ((c.add (b.clm_apply1 d)).add
    ((r.clm_apply1 d).clm_apply1 d))).neg

def Warm (u : Hy (Ten ℝ)) := ∃ y, Near (𝓝 y) u ∧ Reduced.Good y

lemma Warm.good {u : Hy (Ten ℝ)} (h : Warm u) : Ev (Reduced.Good u) :=
  let ⟨_,hn,k⟩ := h
  hn (Reduced.isOpen_good.mem_nhds k)

lemma Warm.add {u v : Hy (Ten ℝ)} (h : Warm u) (hv : ‖v‖ ≺ 1) : Warm (u+v) := by
  obtain ⟨y,hy,k⟩ := h
  have r : Near (𝓝 0) v := by simpa [near_nhds_iff] using hv
  exact ⟨y,by simpa using hy.add r,k⟩

lemma resid_tame [Reduced.ReducedAPI]
    {j : Hy (X → Reduced.Param × Jet2 (Ten ℝ))} (h : TameAt β j x)
    (h₀ : ∃ a, Near (𝓝 a) (j x).1) (h₁ : Warm (j x).2.1.1) :
    TameAt β (fun y ↦ Reduced.form.resid (j y)) x := by
  obtain ⟨a,ha⟩ := h₀
  obtain ⟨v,hv,k⟩ := h₁
  rw [← Reduced.qform_one]
  exact quasilinear h (ha.prodMk hv)
    (((continuousAt_snd (p:=(a,v))).eventually (Reduced.isOpen_good.mem_nhds k)).mono
      fun _ k ↦ Reduced.qform_smooth k)

lemma symb_tame {u : Hy (X → Ten ℝ)} {φ : Hy (X → V 4)}
    (h : TameAt β u x) (w : Warm (u x)) (k : TameAt β φ x) :
    TameAt β (fun y ↦ symb (Reduced.psym (u y)) (φ y)) x := by
  obtain ⟨v,hv,m⟩ := w
  have ng : ∀ᶠ y in 𝓝 v, Reduced.Good y := Reduced.isOpen_good.mem_nhds m
  have a := h.comp_left (g:=Reduced.psym)
    (.of_near (ng.mono fun _ e ↦ Reduced.psym_cd contDiffAt_id e) hv)
  simp only [symb, ← boxJetL_apply]
  exact a.bilinear1 _ (.pi fun i ↦ .pi fun j ↦ (k.apply i).mul1 (k.apply j))

namespace Pier

variable {p : Pier} {t : Hy P} {H K : Hy (P → State)}
  {z : Hy (V 4)} {d : ℝ} {θ : Hy ℝ}

abbrev pool (p : Pier) := p.ω.poly

abbrev seat (p : Pier) (z : Hy (V 4)) : Hy (V 4) := p.c.chart z

/-- Regularity also in parameters. -/
structure Joint (p : Pier) (d : ℝ) (t : Hy P) (H : Hy (P → State)) : Prop where
  mean (z : Hy (V 4)) : Ev (Polar.diamond d z) →
    SmoothJetAt p.cost (p.a^2) (fun y ↦ (H y.1).1 (sh (rho p.a z) y.2))
      (t, Polar.base p.a z)
  phase (h : Half) (z : Hy (V 4)) : Ev (Polar.diamond d z) →
    SmoothJetAt p.cost (rho p.a z) (fun y ↦ (H y.1).2.1 h (sh (rho p.a z) y.2))
      (t, Polar.base p.a z)
  wave (z : Hy (V 4)) (θ : Hy ℝ) : Ev (Polar.diamond d z) →
    SmoothJetAt p.cost (p.a / rho p.a z) (fun y ↦ (H y.1).2.2 (sh (rho p.a z) y.2.1, y.2.2))
      (t, Polar.base p.a z, θ)

abbrev Mild (p : Pier) (d : ℝ) (u : Hy State) := p.Mark d 2 0 1 u

variable {u v : Hy State}

lemma Stamp.mild {j : ℕ} (s : p.Stamp d j u) : p.Mild d u :=
  ⟨s.mean,fun h z hz ↦ (s.phase h z hz).weaken (by ugrow [p.a_small.bound.pow j]),
    fun z θ hz ↦ by simpa using s.wave z θ hz⟩

namespace Joint

lemma const (h : p.Mild d u) : p.Joint d t (fun _ ↦ u) where
  mean z hz := prep t (h.mean z hz)
  phase i z hz := by
    have j := h.phase i z hz
    simp only [pow_zero, one_mul] at j
    exact prep t j
  wave z θ hz := by
    have j := h.wave z θ hz
    simp only [pow_one] at j
    exact prep t j

lemma zero : p.Joint d t 0 :=
  ⟨fun _ _ ↦ .zero,fun _ _ _ ↦ .zero,fun _ _ _ ↦ .zero⟩

lemma add (h : p.Joint d t H) (k : p.Joint d t K) : p.Joint d t (H+K) :=
  ⟨fun _ hz ↦ (h.mean _ hz).add (k.mean _ hz),
    fun _ _ hz ↦ (h.phase _ _ hz).add (k.phase _ _ hz),
    fun _ _ hz ↦ (h.wave _ _ hz).add (k.wave _ _ hz)⟩

lemma scale (h : p.Joint d t H) {f : Hy (P → ℝ)} (k : TameAt p.cost f t) :
    p.Joint d t (fun y ↦ f y • H y) where
  mean z hz := ((append _ k).smul (h.mean z hz)).mono (by ugrow [])
  phase i z hz := ((append _ k).smul (h.phase i z hz)).mono (by ugrow [])
  wave z θ hz := ((append _ k).smul (h.wave z θ hz)).mono (by ugrow [])

end Joint

lemma protects (p : Pier) (z : Hy (V 4)) (β : Budget) : p.a^4 ≲[β] rho p.a z :=
  .of_le (.of_forall (by intro; positivity)) (.of_forall (le_rho ..))

lemma paid (p : Pier) (hz : Ev (Polar.diamond d z)) : rho p.a z ≐[p.pool] 1 := by
  have l : 1 ≲[p.pool] rho p.a z :=
    (by simpa using p.ω.a_poly.2.pow 4 : 1 ≲[p.pool] p.a^4).trans (p.protects z _)
  have j : TameAt p.pool (fun _ ↦ p.a) z := .const (by ugrow [p.ω.a_poly])
  exact ⟨(j.rho1 (.id (diamond_bound hz)) l).val1,l⟩

structure Seat (p : Pier) (d : ℝ) (z : Hy (V 4)) : Prop where
  hall : p.Hall d
  dia : Ev (Polar.diamond d z)

namespace Seat

variable (g : p.Seat d z)
include g

lemma here : Ev (p.seat z ∈ p.c.diamond (15*p.L)) := g.hall.chart g.dia

lemma loc : TameAt p.pool p.c.toChart (p.seat z) := g.hall.loc_tame g.dia

lemma left : Ev (z = p.c.toChart (p.seat z)) := (g.hall.left g.dia).mono Eq.symm

lemma at_base : Ev (Polar.base p.a z = sh (rho p.a z)⁻¹ (p.c.toChart (p.seat z))) := by
  filter_upwards [g.left] with _ h
  rw [← h]
  rfl

lemma zoom : Center p.pool (fun y ↦ sh (rho p.a z)⁻¹ (p.c.toChart y)) (p.seat z) :=
  .of_jet ((JAt.const (c:=(rho p.a z)⁻¹) (by ugrow [p.paid g.dia])).sh1 g.loc)

lemma from_con {f : Hy (V 4 → E)} (h : p.Con z s f) (hs : s ≲[p.pool] 1) :
    TameAt p.pool (f ∘ p.c.toChart) (p.seat z) :=
  g.hall.through g.dia (tame_of_sh (((JAt.mono_budget h p.ω.sub_le)).mono hs)
    (p.paid g.dia).2)

lemma from_joint {f : Hy (P → V 4 → E)}
    (h : SmoothJetAt p.cost s (fun y ↦ f y.1 (sh (rho p.a z) y.2)) (t, Polar.base p.a z))
    (hs : s ≲[p.pool] 1) :
    TameAt p.pool (fun y ↦ f y.1 (p.c.toChart y.2)) (t,p.seat z) := by
  have c := (Center.self (x:=(t,p.seat z)) (β:=p.pool))
  apply ((c.fst.pair (c.snd.comp g.zoom)).run (((h.mono_budget p.ω.sub_le).mono hs).congr_point
    (g.at_base.mono fun k ↦ Prod.ext rfl k))).congr
  filter_upwards [p.a_ok] with _ b
  exact .of_forall fun y ↦ by simp [sh_sh_inv (rho_pos b.1 z).ne']

lemma mixer (i : Half) : TameAt p.pool
    (fun y ↦ mix i (frac p.a (p.c.toChart y)) (sp (p.c.toChart y))) (p.seat z) :=
  g.from_con (Con.of_B (Clean.mixer i).bclass g.dia) .rfl

lemma fringe (i : Half) : TameAt p.pool
    (fun y ↦ Shop.fringe (frac p.a (p.c.toChart y)) * (p.c.φ i y - p.c.toChart y 0))
    (p.seat z) := by
  apply (g.from_con ((Con.radius p g.dia).scale
    (Con.of_B (g.hall.clean_lag i).bclass g.dia)) (by ugrow [p.paid g.dia])).congr
  filter_upwards [g.hall.shell,g.dia,p.a_ok] with _ g hz b
  filter_upwards [g.core.right_germ (g.dia hz)] with y e
  simp at e
  simp [offset,mul_div_cancel₀ _ (rho_pos b.1 _).ne',e]

end Seat

structure Sitting (p : Pier) (d : ℝ) (z : Hy (V 4)) (t : Hy P)
    (H : Hy (P → State)) : Prop where
  site : p.Seat d z
  joint : p.Joint d t H

namespace Sitting

variable (h : p.Sitting d z t H)
include h

lemma media : TameAt p.pool (fun y ↦ p.c.media (H y.1) y.2) (t,p.seat z) :=
  (prep t ((h.site.hall.core.base h.site.here).mono_budget (Budget.base_le _))).add
    (h.site.from_joint (f:=fun y ↦ (H y).1) (h.joint.mean _ h.site.dia)
      (by ugrow [p.ω.a_poly.1.pow 2]))

lemma offset (i : Half) :
    TameAt p.pool (fun y ↦ p.c.offset p.a (H y.1) i y.2) (t,p.seat z) :=
  (prep t (h.site.fringe i)).add
    (h.site.from_joint (f:=fun y ↦ (H y).2.1 i) (h.joint.phase i _ h.site.dia)
      (p.paid h.site.dia).1)

lemma branch (i : Half) :
    TameAt p.pool (fun y ↦ p.c.branch p.a (H y.1) i y.2) (t,p.seat z) :=
  (prep t (h.site.loc.apply 0)).add (h.offset i)

lemma phase : TameAt p.pool (fun y ↦ p.c.phase p.a (H y.1) y.2) (t,p.seat z) := by
  have v (i) := (prep t (h.site.mixer i)).mul1 (h.offset i)
  exact (prep t (h.site.loc.apply 0)).add ((v .out).add (v .back))

lemma wave (θ : Hy ℝ) : TameAt p.pool (fun y ↦ p.c.wave (H y.1) y.2) (t,p.seat z,θ) := by
  have m := (h.joint.wave _ θ h.site.dia).mono_budget p.ω.sub_le
  have c := Center.self (x:=(t,p.seat z,θ)) (β:=p.pool)
  have u := c.fst.pair ((c.snd.fst.comp h.site.zoom).pair c.snd.snd)
  apply (((u.run (m.congr_point
    (h.site.at_base.mono fun k ↦ Prod.ext rfl (Prod.ext k rfl))))).mono
      (by ugrow [p.paid h.site.dia,p.ω.a_poly])).congr
  filter_upwards [p.a_ok] with _ b
  exact .of_forall fun y ↦ by simp [Cove.wave, sh_sh_inv (rho_pos b.1 z).ne']

lemma inc : ‖p.c.slow (H t) (p.seat z)‖ ≺ 1 := by
  have n : ‖p.c.slow (H t) (p.seat z)‖ ≲[p.cost] p.a^2 :=
    .trans (.of_ev_eq (h.site.at_base.and p.a_ok |>.mono fun ⟨e,b⟩ ↦ by
      rw [e,sh_sh_inv (rho_pos b.1 z).ne']
      rfl)) (h.joint.mean _ h.site.dia).val
  ugrow [n,p.a_small]

lemma crest (θ : Hy ℝ) : ‖p.a^4 • p.c.wave (H t) (p.seat z,θ)‖ ≺ 1 := by
  have n : ‖p.c.wave (H t) (p.seat z,θ)‖ ≲[p.cost] p.a / rho p.a z :=
    .trans (.of_ev_eq (h.site.at_base.and p.a_ok |>.mono fun ⟨e,b⟩ ↦ by
      rw [e,sh_sh_inv (rho_pos b.1 z).ne']
      rfl)) (h.joint.wave _ θ h.site.dia).val
  simp only [norm_smul,Real.norm_eq_abs]
  ugrow [n,p.a_small,p.protects z p.cost]

lemma warm : Warm (p.c.media (H t) (p.seat z)) :=
  Warm.add (h.site.hall.core.base_good h.site.here) h.inc

lemma warm_cam (θ : Hy ℝ) : Warm (p.c.cam p.a (H t) θ (p.seat z)) :=
  h.warm.add (h.crest _)

variable {Θ : Hy (P → ℝ)}

lemma rotation :
    TameAt p.pool (fun y ↦ p.c.phase p.a (H y.1) y.2 / p.a^4) (t,p.seat z) := by
  simp only [div_eq_mul_inv]
  exact h.phase.mul1 (.const (by ugrow [p.ω.a_poly]))

lemma cam (k : Center p.pool Θ t) :
    TameAt p.pool (fun y ↦ p.c.cam p.a (H y.1) (Θ y.1) y.2) (t,p.seat z) := by
  have c := Center.self (x:=(t,p.seat z)) (β:=p.pool)
  have v := (Center.of_jet h.rotation).add (c.fst.comp k)
  have w := (c.fst.pair (c.snd.pair v)).run (h.wave _)
  exact h.media.add (JAt.smul1 (.const (by ugrow [p.ω.a_poly])) w)

lemma equation [Reduced.ReducedAPI] (k : Center p.pool Θ t) :
    TameAt p.pool (fun y ↦ p.c.equation (p.c.cam p.a (H y.1) (Θ y.1)) y.2) (t,p.seat z) := by
  have j := h.site.hall.core.param h.site.here
  exact resid_tame (((prep t j).mono_budget (Budget.base_le _)).prodMk
    (readJet reads_j2.family (h.cam k))) (shadow (f:=p.c.param) j) (h.warm_cam _)

lemma eik (i : Half) :
    TameAt p.pool (fun y ↦ p.c.eik p.a (H y) i z) t := by
  have s := symb_tame h.media h.warm
    (readJet reads_jCov.family (h.branch i)).fst
  exact ((Center.self (x:=t)).pair (Center.const (c:=p.seat z))).run s

end Sitting

end Pier

/-! ### Restoring the optical pole -/

namespace Cove

variable (c : Cove) (b : ℝ) (z : V 4) (θ : ℝ)

def debt (u : State) :=
  mask (frac b z) (sp z) *
    symb (Reduced.psym (c.media u (c.chart z))) (grad (c.phase b u) (c.chart z))

def pang (u : State) :=
  (b^4)⁻¹ • (jFast (c.wave u) (c.chart z,θ)).2.2

def turn (u : State) : ℝ := θ - c.phase b u (c.chart z) / b^4

def pinned (u : State) := c.equation (c.cam b u (c.turn b z θ u)) (c.chart z)

variable {c b z θ}

lemma restored {u : State} (hb : b ≠ 0)
    (hm : ContDiffAt ℝ 2 (c.media u) (c.chart z))
    (hp : ContDiffAt ℝ 2 (c.phase b u) (c.chart z))
    (hw : ContDiffAt ℝ 2 (c.wave u) (c.chart z,θ)) :
    c.defect b u (z,θ) = c.pinned b z θ u + c.debt b z u • c.pang b z θ u := by
  have r : c.cam b u (c.turn b z θ u) =
      c.media u + b^4 • (c.wave u ∘ turnTo (c.phase b u) (b^4) (c.chart z) θ) := by
    funext y
    simp only [cam,turn,turnTo,Pi.add_apply, Pi.smul_apply, Function.comp_apply,div_eq_inv_mul,mul_sub]
    rw [sub_eq_add_neg,sub_eq_add_neg,add_left_comm]
  unfold pinned equation defect
  rw [r,jet_modulated_turn (pow_ne_zero _ hb) hm hp hw,pang,debt,
    smul_smul, mul_right_comm _ _ ((b^4)⁻¹)]
  rfl

end Cove

lemma slices {f : Hy (P → X → E)} {t : Hy P}
    (h : SmoothJetAt β s (fun y ↦ f y.1 y.2) (t,x)) :
    Ev (∀ᶠ r in 𝓝 t, ContDiffAt ℝ 2 (f r) x) := by
  filter_upwards [h.sm] with _ c
  exact ((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually
    ((c.of_le (m:=2) (by decide)).eventually (by decide))).mono fun _ d ↦
      d.comp x (contDiffAt_const.prodMk contDiffAt_id)

lemma evalFixed {f : Hy (P × X → E)} {t : Hy P}
    (h : SmoothJetAt β s f (t,x)) : SmoothJetAt β s (fun y ↦ f (y,x)) t :=
  ((Center.self (x:=t)).pair (Center.const (c:=x))).run h

lemma sliceFixed {f : Hy (P × X → E)} {t : Hy P}
    (h : SmoothJetAt β s f (t,x)) : SmoothJetAt β s (fun y ↦ f (t,y)) x :=
  ((Center.const (c:=t)).pair (Center.self (x:=x))).run h

lemma curtainBound (p : Pier) (z : Hy (V 4)) :
    mask (frac p.a z) (sp z) ≲[p.pool] 1 :=
  .of_abs_le (.of_forall (by
    intro
    rw [mask,abs_mul,abs_one,abs_of_nonneg (Real.smoothTransition.nonneg _),
      abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
      (Real.smoothTransition.le_one _)))

namespace Pier

variable {p : Pier} {z : Hy (V 4)} {d : ℝ} (θ : Hy ℝ)

namespace Sitting

variable {t : Hy P} {H : Hy (P → State)} (h : p.Sitting d z t H)
include h

lemma restore : Ev (∀ᶠ r in 𝓝 t,
    p.c.defect p.a (H r) (z,θ) =
      p.c.pinned p.a z θ (H r) + p.c.debt p.a z (H r) • p.c.pang p.a z θ (H r)) := by
  filter_upwards [p.a_ok,slices (f:=fun r ↦ p.c.media (H r)) h.media,
    slices (f:=fun r ↦ p.c.phase p.a (H r)) h.phase,
    slices (f:=fun r ↦ p.c.wave (H r)) (h.wave θ)] with _ b m φ v
  filter_upwards [m,φ,v] with r mr kr vr using restored b.1 mr kr vr

lemma debt : TameAt p.pool (fun r ↦ p.c.debt p.a z (H r)) t := by
  have j := evalFixed (symb_tame h.media h.warm (readJet reads_jCov.family h.phase).fst)
  exact JAt.mul1 (.const (by ugrow [curtainBound p z])) j

lemma pang : TameAt p.pool (fun r ↦ p.c.pang p.a z θ (H r)) t :=
  JAt.smul1 (.const (by ugrow [p.ω.a_poly]))
    (evalFixed (readJet reads_jFast.family (h.wave θ))).snd.snd

variable [Reduced.ReducedAPI]

lemma pinned : TameAt p.pool (fun r ↦ p.c.pinned p.a z θ (H r)) t := by
  have c : Center p.pool (fun r ↦ p.c.turn p.a z θ (H r)) t := by
    simp only [turn, sub_eq_add_neg]
    exact Center.const.add (.of_jet (evalFixed h.rotation).neg)
  exact evalFixed (h.equation c)

lemma defect : TameAt p.pool (fun r ↦ p.c.defect p.a (H r) (z,θ)) t :=
  ((h.pinned θ).add (h.debt.smul1 (h.pang θ))).congr (h.restore θ)

end Sitting
end Pier

/-! ### Physical variations -/

lemma derivSlice {f : Hy (ℝ × X → E)}
    (h : TameAt β f (0,x)) : TameAt β (fun y ↦ deriv (fun t ↦ f (t,y)) 0) x := by
  apply ((sliceFixed h.fderiv).clm_apply1 (.const (c:=(1,0)) (.const _))).congr
  filter_upwards [h.sm] with _ c
  filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
    ((c.of_le (m:=1) (by decide)).eventually (by decide))] with y d
  have m := (hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const _ y)
  exact ((d.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt 0 m).deriv

namespace Cove

variable {c : Cove} {x : V 4} {b θ : ℝ} {u v : State}

lemma eq_path {f : ℝ × V 4 → Ten ℝ} (h : ContDiffAt ℝ 3 f (0,x))
    (g : Reduced.Good (f (0,x))) :
    HasDerivAt (fun t ↦ c.equation (fun y ↦ f (t,y)) x)
      (c.dEquation (fun y ↦ f (0,y)) (fun y ↦ deriv (fun t ↦ f (t,y)) 0) x) 0 := by
  have p := (hasDerivAt_const 0 (c.param x)).prodMk (reads_j2.param h)
  have r := Reduced.form_smoothAt (w:=(c.param x,f (0,x))) g
  unfold dEquation
  rw [Form.smoothAt.lin_resid r]
  exact (r.resid.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt 0 p

lemma cam_path (h : ContDiffAt ℝ 3 (fun y : ℝ × V 4 ↦ c.cam b (u + y.1 • v) θ y.2) (0,x))
    (g : Reduced.Good (c.cam b u θ x)) :
    ∀ᶠ y in 𝓝 x,
      HasDerivAt (fun t : ℝ ↦ c.equation (c.cam b (u + t • v) θ) y)
        (c.dEquation (c.cam b u θ) (c.camD b u v θ) y) 0 := by
  filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
    ((h.eventually (by decide)).and (h.continuousAt.eventually
      (Reduced.isOpen_good.mem_nhds (by simpa using g))))] with y ⟨h,g⟩
  simpa only [zero_smul,add_zero] using! (eq_path (c:=c) h g)

end Cove

namespace Pier.Seat

variable {p : Pier} {z : Hy (V 4)} {d : ℝ}
  (g : p.Seat d z) {u v : Hy State} (hu : p.Mild d u) (hv : p.Mild d v) (θ : Hy ℝ)

include g hu

lemma still : p.Sitting (P:=ℝ) d z 0 (fun _ ↦ u) :=
  ⟨g,.const hu⟩

lemma cam : TameAt p.pool (p.c.cam p.a u θ) (p.seat z) :=
  sliceFixed ((g.still hu).cam (Center.const (c:=θ)))

include hv

lemma line : p.Sitting (P:=ℝ) d z 0 (fun t ↦ u + t • v) :=
  ⟨g,(Joint.const hu).add ((Joint.const hv).scale (.id (.const _)))⟩

lemma camD : TameAt p.pool (p.c.camD p.a u v θ) (p.seat z) :=
  derivSlice ((g.line hu hv).cam (Center.const (c:=θ)))

lemma path : Ev (∀ᶠ y in 𝓝 (p.seat z),
    HasDerivAt (fun t : ℝ ↦ p.c.equation (p.c.cam p.a (u + t • v) θ) y)
      (p.c.dEquation (p.c.cam p.a u θ) (p.c.camD p.a u v θ) y) 0) := by
  filter_upwards [((g.line hu hv).cam (Center.const (c:=θ))).sm,
    ((g.still hu).warm_cam θ).good] with _ h k using cam_path (h.of_le (by decide)) k

lemma dEquation [Reduced.ReducedAPI] : TameAt p.pool
    (p.c.dEquation (p.c.cam p.a u θ) (p.c.camD p.a u v θ)) (p.seat z) :=
  (derivSlice ((g.line hu hv).equation (Center.const (c:=θ)))).congr
    ((g.path hu hv θ).mono fun h ↦ h.mono fun _ i ↦ i.deriv.symm)

end Pier.Seat

/-! ### Residual to all orders -/

def Mote (β : Budget) (a : Hy E) := ‖a‖ ≺[β] 1

namespace Mote

variable {a b : Hy E}
section
omit [NormedSpace ℝ E]

lemma congr (h : Mote β a) (e : Ev (b = a)) : Mote β b :=
  fun k ↦ h (k.trans (.of_ev_eq (e.mono (congrArg norm))))

lemma zero : Mote (E:=E) β 0 := by
  unfold Mote
  simp; ugrow []

lemma add (h : Mote β a) (k : Mote β b) : Mote β (a+b) := by
  unfold Mote at *
  have m : ‖a‖+‖b‖ ≺[β] 1 := by ugrow [h,k]
  exact fun e ↦ m (e.trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_add_le ..))))

lemma sub (h : Mote β a) (k : Mote β b) : Mote β (a-b) := by
  simp only [sub_eq_add_neg]
  exact h.add (by simpa [Mote] using k)

end

lemma scale (h : Mote β a) (hs : s ≲[β] 1) : Mote β (s • a) := by
  simp only [Mote,norm_smul,Real.norm_eq_abs] at *
  ugrow [h,hs]

lemma smul (h : Mote β s) (ha : ‖a‖ ≲[β] 1) : Mote β (s • a) := by
  simp only [Mote,norm_smul,Real.norm_eq_abs] at *
  ugrow [h,ha]

end Mote

lemma vanish {s : Hy (Set X)} (c : InterpCone β (fun y ↦ Ev (y ∈ s)) x 1)
    (h : ∀ y : Hy X, Ev (y ∈ s) → Mote β (f y))
    (k : ∀ y : Hy X, Ev (y ∈ s) → AllJetAt β 1 f y) (j : ℕ) :
    jnorm j f x ≺[β] 1 := by
  have l := c.jnorm_little (j:=j) (.const (j+1))
    (fun y m ↦ .inr (h y m)) (fun y m ↦ k y m _)
    (.of_forall (Nat.lt_succ_self _))
  ugrow [l]

lemma vanish_slope {f : Hy (ℝ → E)} (h : ∀ y : Hy ℝ, Mote β (f y))
    (k : ∀ y : Hy ℝ, TameAt β f y) : Mote β (deriv f 0) := by
  have m : jnorm 1 f 0 ≺[β] 1 :=
    vanish (s:=Set.univ) (InterpCone.halo.mono fun _ _ ↦ .of_forall trivial)
      (fun _ _ ↦ h _) (fun _ _ ↦ (k _).jet) 1
  simp only [Mote, norm_deriv_eq_norm_fderiv]
  exact fun e ↦ m (e.trans (.of_le (.of_forall (norm_nonneg _))
    (.of_forall (fderiv_le_jnorm le_rfl))))

lemma slope {f : Hy (ℝ → E)} (h : TameAt β f 0) :
    ‖deriv f 0‖ ≲[β] 1 := by
  simp only [norm_deriv_eq_norm_fderiv]
  exact h.fderiv.val

lemma tangent {f : Hy (ℝ → E)} (h : TameAt β f 0) :
    Ev (HasDerivAt f (deriv f 0) 0) :=
  h.sm.mono fun c ↦ (c.differentiableAt (by decide)).hasDerivAt

namespace Pier

lemma fades {p : Pier} (h : ∀ n : ℕ, s ≲[p.cost] p.a^n) : s ≺[p.pool] 1 := by
  rw [pool,p.ω.negl_iff]
  intro n
  have e : p.ω.K^n * s ≺[p.cost] 1 := by
    have u : p.ω.K^n * p.a^(4*n+1) ≺[p.cost] 1 := by
      simp only [pow_succ _ (4*n),pow_mul,← mul_assoc,← mul_pow]
      have r : p.ω.K * p.a^4 ≲[p.cost] 1 := .of_ev_eq
        ((p.ω.K_pos.and p.ω.a_pow).mono fun ⟨k,w⟩ ↦ by rw [w,mul_inv_cancel₀ k.ne'])
      have v : (p.ω.K * p.a^4)^n ≲[p.cost] 1 := by simpa using r.pow n
      ugrow [v,p.a_small]
    ugrow [u,h (4*n+1)]
  ugrow [e]

structure Exact (p : Pier) (d : ℝ) (r : Hy Res) : Prop where
  eik (i : Half) (z : Hy (V 4)) : Ev (Polar.diamond d z) → Ev (frac p.a z ≤ 1/2) →
    Mote p.pool (r.1 i z)
  wave (z : Hy (V 4)) (θ : Hy ℝ) : Ev (Polar.diamond d z) → Mote p.pool (r.2 (z,θ))

variable {p : Pier} {d : ℝ} {z : Hy (V 4)} {r : Hy Res}

lemma exact_iff : p.Exact d r ↔ ∀ n, p.Focus d n r := by
  constructor
  · intro h n
    have l : 1 ≲[p.pool] p.a^n := by simpa using p.ω.a_poly.2.pow n
    refine ⟨fun i z hz hk ↦ ?_,fun z θ hz ↦ ?_⟩
    · have m := h.eik i z hz hk
      simp only [Mote,Real.norm_eq_abs] at m
      ugrow [l,m]
    · have m := h.wave z θ hz
      unfold Mote at m
      simp only [norm_smul,Real.norm_eq_abs]
      ugrow [p.paid hz,l,m]
  · intro h
    refine ⟨fun i z hz hk ↦ ?_,fun z θ hz ↦ ?_⟩
    · have m := fades fun n ↦ (h n).eik i z hz hk
      simp only [Mote,Real.norm_eq_abs]
      ugrow [m]
    · have m := fades fun n ↦ (h n).wave z θ hz
      simp only [norm_smul,Real.norm_eq_abs] at m
      unfold Mote
      ugrow [m,p.paid hz]

namespace Seat

variable (g : p.Seat d z) {u v : Hy State} {f : Hy MeanFn}
include g

lemma crossed (m : ¬Ev (mask (frac p.a z) (sp z) = 0)) :
    Ev (frac p.a z ≤ 1/2) ∧ ∃ i : Half,
      Ev (∀ w, p.c.debt p.a z w = mask (frac p.a z) (sp z) * p.c.eik p.a w i z) := by
  have a := ev_not.mpr m
  refine ⟨a.mono fun h ↦ (of_mask h).1.le.trans (by norm_num),?_⟩
  let P : Hy (Half → Prop) := fun i ↦
    ∀ w, p.c.debt p.a z w = mask (frac p.a z) (sp z) * p.c.eik p.a w i z
  have r : Ev (P .out ∨ P .back) := by
    filter_upwards [a,g.hall.shell,g.dia,p.a_ok] with _ a g hz b
    obtain ⟨i,h⟩ := g.core.active_mask (g.dia hz) b.1 a
    have w : P i := fun w ↦ by rw [Cove.debt,h w]
    cases i
    · exact .inl w
    · exact .inr w
  rcases ev_or.mp r with h|h <;> exact ⟨_,h⟩

lemma debt (ku : p.Exact d (p.c.error p.a u)) : Mote p.pool (p.c.debt p.a z u) := by
  by_cases m : Ev (mask (frac p.a z) (sp z) = 0)
  · exact Mote.zero.congr (m.mono fun h ↦ by simp [Cove.debt,h])
  obtain ⟨r,i,k⟩ := g.crossed m
  exact ((ku.eik i z g.dia r).scale (curtainBound p z)).congr (k.mono fun h ↦ h _)

lemma debtD (kv : p.Exact d (p.c.dError f p.a u v)) :
    Mote p.pool (deriv (fun t : ℝ ↦ p.c.debt p.a z (u + t • v)) 0) := by
  by_cases m : Ev (mask (frac p.a z) (sp z) = 0)
  · exact Mote.zero.congr (m.mono fun h ↦ by simp [Cove.debt,h])
  obtain ⟨r,i,k⟩ := g.crossed m
  apply ((kv.eik i z g.dia r).scale (curtainBound p z)).congr
  filter_upwards [k] with _ h
  simp only [h,deriv_const_mul_field]
  rfl

variable (θ : Hy ℝ)
  (hu : p.Mild d u) (ku : p.Exact d (p.c.error p.a u))
  (hv : p.Mild d v) (kv : p.Exact d (p.c.dError f p.a u v))
include hu ku

lemma pinned : Mote p.pool (p.c.pinned p.a z θ u) := by
  have l := g.still hu
  apply ((ku.wave z θ g.dia).sub ((g.debt ku).smul (l.pang θ).val)).congr
  exact (l.restore θ).mono fun e ↦ eq_sub_of_add_eq e.self_of_nhds.symm

lemma accurate : Mote p.pool (p.c.equation (p.c.cam p.a u θ) (p.seat z)) := by
  apply (g.pinned (θ:=θ + p.c.phase p.a u (p.c.chart z) / p.a^4) hu ku).congr
  exact .of_forall (by intro; simp [Cove.pinned,Cove.turn,seat])

include hv kv

lemma pinnedD [Reduced.ReducedAPI] : Mote p.pool (deriv (fun t : ℝ ↦ p.c.pinned p.a z θ (u + t • v)) 0 -
    p.a^4 • f (p.seat z)) := by
  have l := g.line hu hv
  apply ((kv.wave z θ g.dia).sub (((g.debt ku).smul (slope (l.pang θ))).add
    ((g.debtD kv).smul (l.pang θ).val))).congr
  filter_upwards [l.restore θ,tangent (l.pinned θ),tangent (l.pang θ),tangent l.debt]
    with _ e a b c
  have m := ((a.add (c.smul b)).congr_of_eventuallyEq e).deriv
  simp only [dError, m, zero_smul, add_zero]
  rw [add_sub_right_comm,add_sub_cancel_right]

end Seat
end Pier

lemma swing {f : ℝ × ℝ → E} {δ : ℝ → ℝ} {Y : E}
    (hf : DifferentiableAt ℝ f (0,0))
    (hd : DifferentiableAt ℝ δ 0) (e : δ 0 = 0)
    (hy : HasDerivAt (fun t ↦ f (t,0)) Y 0) :
    Y = deriv (fun t ↦ f (t,δ t)) 0 - deriv δ 0 • deriv (fun s ↦ f (0,s)) 0 := by
  have a := hf.hasFDerivAt.comp_hasDerivAt 0 (f:=fun t ↦ (t,0))
    ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const _ 0))
  have b := hf.hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_const _ 0).prodMk (hasDerivAt_id' (0:ℝ)))
  have c := (show HasFDerivAt f (fderiv ℝ f (0,0)) (0,δ 0) by rw [e]; exact hf.hasFDerivAt)
    |>.comp_hasDerivAt 0 (f:=fun t ↦ (t,δ t)) ((hasDerivAt_id' (0:ℝ)).prodMk hd.hasDerivAt)
  simp only [Function.comp_def] at b c
  rw [hy.unique a,b.deriv,c.deriv,← map_smul,← map_sub]
  simp

namespace Cove

variable (c : Cove) (b : ℝ) (z : V 4) (θ : ℝ) (u v : State)

def balance : ℝ × ℝ → Ten ℝ :=
  fun y ↦ c.equation (c.cam b (u + y.1 • v) (θ + y.2)) (c.chart z)

def rewind : ℝ → ℝ :=
  fun t ↦ c.phase b u (c.chart z) / b^4 - c.phase b (u + t • v) (c.chart z) / b^4

lemma sweep {Y : Ten ℝ}
    (h : HasDerivAt (fun t : ℝ ↦ c.equation (c.cam b (u + t • v) θ) (c.chart z)) Y 0)
    (hf : DifferentiableAt ℝ (c.balance b z θ u v) (0,0))
    (hd : DifferentiableAt ℝ (c.rewind b z u v) 0) :
    Y =
      deriv (fun t : ℝ ↦ c.pinned b z (θ + c.phase b u (c.chart z) / b^4) (u + t • v)) 0 -
      deriv (c.rewind b z u v) 0 • deriv (fun s ↦ c.equation (c.cam b u (θ + s)) (c.chart z)) 0 := by
  rw [swing (Y:=Y) hf hd (by simp [rewind]) (by simpa [balance] using h)]
  simp [balance,rewind,pinned,turn,add_sub_assoc]

end Cove

namespace Pier

variable [Reduced.ReducedAPI] {p : Pier} {d : ℝ} {z : Hy (V 4)}
  {u v : Hy State} {f : Hy MeanFn}

lemma Seat.accurateD (g : p.Seat d z) (θ : Hy ℝ)
    (hu : p.Mild d u) (ku : p.Exact d (p.c.error p.a u))
    (hv : p.Mild d v) (kv : p.Exact d (p.c.dError f p.a u v)) :
    Mote p.pool (p.c.dEquation (p.c.cam p.a u θ) (p.c.camD p.a u v θ) (p.seat z) -
      p.a^4 • f (p.seat z)) := by
  have w : Mote p.pool (deriv (fun s ↦ p.c.equation (p.c.cam p.a u (θ+s)) (p.seat z)) 0) := by
    apply vanish_slope
    · exact fun _ ↦ g.accurate _ hu ku
    intro y
    exact evalFixed ((show p.Sitting d z y (fun _ ↦ u) from ⟨g,.const hu⟩).equation
      ((Center.const (c:=θ)).add Center.self))
  have l : p.Sitting d z (0,0) (fun y : ℝ × ℝ ↦ u + y.1 • v) :=
    ⟨g,(Joint.const hu).add ((Joint.const hv).scale
      (JAt.fst (JAt.id (.const _))))⟩
  have b : TameAt p.pool (p.c.balance p.a z θ u v) (0,0) :=
    evalFixed (l.equation ((Center.const (c:=θ)).add Center.self.snd))
  have r : TameAt p.pool (p.c.rewind p.a z u v) 0 :=
    (evalFixed (g.still hu).rotation).sub (evalFixed (g.line hu hv).rotation)
  have o := slope r
  simp only [Real.norm_eq_abs] at o
  apply ((g.pinnedD (θ + p.c.phase p.a u (p.seat z) / p.a^4) hu ku hv kv).sub
    (w.scale (s:=deriv (p.c.rewind p.a z u v) 0) (by ugrow [o]))).congr
  filter_upwards [g.path hu hv θ,b.sm,r.sm] with _ h b r
  rw [p.c.sweep p.a z θ u v h.self_of_nhds (b.differentiableAt (by decide))
    (r.differentiableAt (by decide)),sub_right_comm]

omit [Reduced.ReducedAPI] in
lemma Hall.seated (g : p.Hall d) {x : Hy (V 4)} (hx : Ev (x ∈ p.c.diamond d)) :
    ∃ z : Hy (V 4), p.Seat d z ∧ Ev (p.seat z = x) := by
  obtain ⟨z,hz⟩ := ev_exists.mp (show Ev (∃ z, Polar.diamond d z ∧ p.c.chart z = x) from hx)
  obtain ⟨k,l⟩ := ev_and.mp hz
  exact ⟨z,⟨g,k⟩,l⟩

end Pier

/-- The snapshots give all-orders small residuals at every phase shift. -/
theorem makeSnapshot [Reduced.ReducedAPI] : SnapshotAPI where
  lag g h := h.lag g
  cam g hu ku θ x hx := by
    obtain ⟨z,g,e⟩ := g.seated hx
    exact (g.accurate θ hu.mild (Pier.exact_iff.mpr ku)).congr (e.mono fun e ↦ by rw [e])
  camD g hu hv ku kv θ x hx := by
    obtain ⟨z,g,e⟩ := g.seated hx
    exact (g.accurateD θ hu.mild (Pier.exact_iff.mpr ku)
      hv.mild (Pier.exact_iff.mpr kv)).congr (e.mono fun e ↦ by rw [e])

/-! ### Stability when revisiting saturated backgrounds

The neighborhood system on snapshots will include smallness through
all fixed conormal derivatives (`Mark`). Thus after a further diagonal
choice one may divide a negligible perturbation by a negligible
scalar and still work in the same basic class. Along the resulting
short segment, transfer all-orders accuracy of variations using only
first principles (smooth operations with polynomial bounds on the relevant jets).
-/

namespace Pier

attribute [mk_iff _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.mark_iff] Mark
attribute [mk_iff _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.joint_iff] Joint

local macro "bounds_plateau" : tactic =>
  `(tactic| repeat' first
    | with_reducible apply Plateau.and
    | with_reducible apply Plateau.all
    | with_reducible apply Plateau.imp
      · apply Pl.nev'; rfl
    | with_reducible apply Plateau.countable; intro i
    | apply Pl.jet' <;> rfl)

lemma Mark.plateau (p : Pier) (d : ℝ) (i j k : ℕ) :
    Plateau (p.Mark d i j k) := by
  conv => arg 1; ext; rw [mark_iff]
  bounds_plateau

lemma Joint.plateau (p : Pier) (d : ℝ) :
    Plateau (fun x : Hy (P × (P → State)) ↦ p.Joint d x.1 x.2) := by
  simp only [joint_iff]
  bounds_plateau

variable {p : Pier} {d : ℝ} {u v w : Hy State} {i j k n : ℕ}

namespace Mark

lemma congr (h : p.Mark d i j k u) (e : Ev (u = v)) : p.Mark d i j k v :=
  ((plateau ..).ev_congr e).mp h

lemma zero : p.Mark d i j k 0 :=
  ⟨fun _ _ ↦ .zero,fun _ _ _ ↦ .zero,fun _ _ _ ↦ .zero⟩

lemma add (h : p.Mark d i j k u) (g : p.Mark d i j k v) : p.Mark d i j k (u+v) :=
  ⟨fun _ hz ↦ (h.mean _ hz).plus (g.mean _ hz),
    fun _ _ hz ↦ (h.phase _ _ hz).plus (g.phase _ _ hz),
    fun _ _ hz ↦ JAt.add (h.wave _ _ hz) (g.wave _ _ hz)⟩

lemma neg (h : p.Mark d i j k u) : p.Mark d i j k (-u) :=
  ⟨fun _ hz ↦ JAt.neg (h.mean _ hz),
    fun _ _ hz ↦ JAt.neg (h.phase _ _ hz),
    fun _ _ hz ↦ JAt.neg (h.wave _ _ hz)⟩

lemma scale {i' j' k' : ℕ} (h : p.Mark d i j k u)
    (hi : s * p.a^i ≲[p.cost] p.a^i')
    (hj : s * p.a^j ≲[p.cost] p.a^j')
    (hk : s * p.a^k ≲[p.cost] p.a^k') : p.Mark d i' j' k' (s • u) where
  mean _ hz := ((Con.number s).scale (h.mean _ hz)).weaken hi
  phase _ _ hz := ((Con.number s).scale (h.phase _ _ hz)).weaken (by ugrow [hj])
  wave _ _ hz := ((JAt.const' s).smul (h.wave _ _ hz)).mono (by ugrow [hk])

lemma down (h : p.Mark d n n n u) (l : i ≤ n) : p.Mark d i i i u := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  have a : 1 * p.a^(i+k) ≲[p.cost] p.a^i := by
    simp only [one_mul,pow_add]
    simpa using (Budget.Bound.rfl (x:=p.a^i)).mul (p.a_small.bound.pow k)
  simpa using h.scale a a a

lemma divide (h : ∀ n, p.Mark d n n n u) :
    ∃ (ε : Hy ℝ) (r : Hy State), Mote p.pool ε ∧ p.Mild d r ∧ Ev (u = ε • r) := by
  have c := (plateau p d 2 0 1).pull (fun n : ℕ ↦ (p.a^n)⁻¹ • u)
  obtain ⟨n,hn,k⟩ := c.overspill (Eventually.of_forall (fun n ↦ by
    apply (h (n+2)).scale <;> simp only [pow_add] <;> ugrow [p.a_small])).frequently
  refine ⟨p.a^n,_,?_,k,p.a_ok.mono fun b ↦ (smul_inv_smul₀ (pow_ne_zero _ b.1) _).symm⟩
  unfold Mote
  apply fades
  intro m
  apply Budget.Bound.of_abs_le
  filter_upwards [p.ω.a_pos, show Ev (p.a ≤ 1) by ugrow [p.a_small],
    hn (eventually_ge_atTop m)] with _ a b n
  rw [Real.norm_eq_abs,abs_abs,abs_of_pos (pow_pos a _),abs_of_pos (pow_pos a _)]
  exact pow_le_pow_of_le_one a.le b n

end Mark

private lemma besideSlope (m : Mote β s) (h : Hy (ℝ × ℝ → E))
    (k : ∀ x : Hy ℝ, Ev (x ∈ segment ℝ 0 s) → TameAt β h (0,x)) :
    Mote β (deriv (fun t ↦ h (t,s)) 0 - deriv (fun t ↦ h (t,0)) 0) := by
  have a := jet_jump (fun x hx ↦ derivSlice (k x hx))
  simp only [sub_zero,one_mul] at a
  exact fun e ↦ m (e.trans a)

lemma beside [Reduced.ReducedAPI] {f : Hy MeanFn} (g : p.Hall d)
    (hu : p.Mild d u) (hv : p.Mild d v) (h : ∀ n, p.Mark d n n n (w-u))
    (k : p.Exact d (p.c.dError f p.a u v)) : p.Exact d (p.c.dError f p.a w v) := by
  obtain ⟨ε,r,m,t,e⟩ := Mark.divide h
  let H : Hy (ℝ × ℝ → State) := fun y ↦ u + y.2 • r + y.1 • v
  have j (x : Hy ℝ) (l : ‖x‖ ≲[p.cost] 1) : p.Joint d (0,x) H := by
    have a := prep (0 : Hy ℝ) (JAt.id (s:=True) l)
    have b : TameAt p.cost (fun y ↦ y.1) ((0:ℝ),x) := append x (JAt.id (.const _))
    exact ((Joint.const hu).add ((Joint.const t).scale a)).add ((Joint.const hv).scale b)
  have l (x : Hy ℝ) (hx : Ev (x ∈ segment ℝ 0 ε)) : ‖x‖ ≲[p.cost] 1 := by
    have y : Ev (‖x‖ ≤ ‖ε‖) := hx.mono fun hx ↦ by
      obtain ⟨a,b,ha,hb,e,r⟩ := hx
      rw [← r, smul_zero, zero_add, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    exact .trans (.of_le (.of_forall (norm_nonneg _)) y) (by unfold Mote at m; ugrow [m])
  have S (z : Hy (V 4)) (hz : Ev (Polar.diamond d z)) (x : Hy ℝ) (hx : Ev (x ∈ segment ℝ 0 ε)) :
      p.Sitting d z (0,x) H := ⟨⟨g,hz⟩,j x (l x hx)⟩
  have ee : Ev (u + ε • r = w) := e.mono fun e ↦ by rw [← e,add_sub_cancel]
  constructor
  · intro i z hz hc
    have b := besideSlope m (fun a ↦ p.c.eik p.a (H a) i z)
      (fun _ hx ↦ (S z hz _ hx).eik i)
    apply (b.add (k.eik i z hz hc)).congr
    exact ee.mono fun e ↦ by simp only [dError,H,e,zero_smul,add_zero,sub_add_cancel]
  · intro z θ hz
    have b := besideSlope m (fun a ↦ p.c.defect p.a (H a) (z,θ))
      (fun _ hx ↦ (S z hz _ hx).defect θ)
    apply (b.add (k.wave z θ hz)).congr
    exact ee.mono fun e ↦ by simp only [dError,H,e,zero_smul,add_zero,sub_add_sub_cancel]

end Pier

end

end Branching.Stab.Laser.Polar.Reef

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Polar.Reef.makeSnapshot

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization
