module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Oscillation of a jet

This file collects the pointwise calculus for comparing jet oscillations
along flow. We work at finite order, using a slightly refined comparison
for differences: the zeroth-order error gains an oscillation factor.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace Rig.Optic
open scoped Ultra.Grow

open Ultra Filter Set Topology
open scoped FastInstances FastInstances.Normed ContDiff

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Jet size without its constant term. -/
def osc (k : ℕ) (f : E → F) (x : E) : ℝ :=
  jnorm k (fun y => f y - f x) x

lemma osc_nonneg (k : ℕ) (f : E → F) (x : E) : 0 ≤ osc k f x :=
  jnorm_nonneg ..

variable {k : ℕ}

section Elementary

variable {f g : E → F} {x : E}

lemma osc_zero : osc 0 f x = 0 := by rw [osc, jnorm_zero, sub_self, norm_zero]

lemma fder_shift (f : E → F) (c : F) : fderiv ℝ (fun y => f y - c) = fderiv ℝ f :=
  funext fun _ => fderiv_sub_const _

lemma osc_succ : osc (k+1) f x = jnorm k (fderiv ℝ f) x := by
  rw [osc, jnorm_succ', sub_self, norm_zero, max_eq_right (jnorm_nonneg ..)]
  rw [fder_shift]

lemma jnorm_eq : jnorm k f x = max ‖f x‖ (osc k f x) := by
  cases k
  · rw [jnorm_zero, osc_zero, max_eq_left (norm_nonneg _)]
  rw [jnorm_succ', osc_succ]

lemma osc_le : osc k f x ≤ jnorm k f x := by rw [jnorm_eq]; exact le_max_right ..

lemma osc_congr (h : f =ᶠ[𝓝 x] g) : osc k f x = osc k g x :=
  jnorm_congr (h.sub (by rw [h.self_of_nhds]))

lemma osc_add (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g x) :
    osc k (fun y => f y + g y) x ≤ osc k f x + osc k g x := by
  unfold osc
  simp_rw [add_sub_add_comm]
  exact jnorm_add (hf.sub contDiffAt_const) (hg.sub contDiffAt_const)

lemma osc_const_smul (a : ℝ) (hf : ContDiffAt ℝ k f x) :
    osc k (fun y => a • f y) x = |a| * osc k f x := by
  unfold osc
  simp_rw [← smul_sub]
  exact jnorm_const_smul _ (hf.sub contDiffAt_const)

lemma osc_prod {f : E → F × G} (hf : ContDiffAt ℝ k f x) :
    osc k f x = max (osc k (fun y => (f y).1) x) (osc k (fun y => (f y).2) x) :=
  jnorm_prodMk (hf.fst.sub contDiffAt_const) (hf.snd.sub contDiffAt_const)

end Elementary

structure OJet (β : Budget) (k : ℕ) (A : Hy ℝ) (f : Hy (E → F)) (x : Hy E) : Prop where
  cd : Ev (ContDiffAt ℝ k f x)
  cost : osc k f x ≲[β] A

variable {β : Budget} {A B : Hy ℝ} {x : Hy E}

namespace OJet

variable {f g : Hy (E → F)}

lemma center (h : OJet β k A f x) : JetAt β k A (fun y => f y - f x) x :=
  ⟨h.cd.mono (·.sub contDiffAt_const), h.cost⟩

lemma of_center (h : JetAt β k A (fun y => f y - f x) x) : OJet β k A f x :=
  ⟨h.cd.mono fun h => by
    simpa using h.add (contDiffAt_const (c := f x)), h.bound⟩

lemma jet (h : OJet β k A f x) (hx : ‖f x‖ ≲[β] A) : JetAt β k A f x := by
  simpa using h.center.add (.const hx)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt.osc (h : JetAt β k A f x) : OJet β k A f x :=
  of_center (h.sub (.const h.val))

lemma exact_cost (β : Budget) (h : Ev (ContDiffAt ℝ k f x)) :
    OJet β k (osc k f x) f x :=
  ⟨h,.rfl⟩

lemma fder (h : OJet β (k+1) A f x) : JetAt β k A (fderiv ℝ f) x := by
  simpa only [fder_shift] using h.center.fderiv

lemma deriv_value (h : OJet β 1 A f x) : ‖fderiv ℝ f x‖ ≲[β] A :=
  (fder (k := 0) h).val

lemma of_fder (h : Ev (ContDiffAt ℝ (k+1 : ℕ) f x)) (hd : JetAt β k A (fderiv ℝ f) x) :
    OJet β (k+1) A f x :=
  ⟨h, by simp_rw [osc_succ]; exact hd.bound⟩

lemma at_zero (h : Ev (ContDiffAt ℝ (0 : ℕ) f x)) : OJet β 0 A f x :=
  ⟨h, by simp_rw [osc_zero]; exact .zero⟩

lemma mono (h : OJet β k A f x) (ha : A ≲[β] B) : OJet β k B f x :=
  ⟨h.cd,h.cost.trans ha⟩

lemma mono_budget {γ : Budget} (h : OJet β k A f x) (hb : β ≤ γ) :
    OJet γ k A f x :=
  ⟨h.cd,h.cost.mono hb⟩

lemma of_le {i : ℕ} (h : OJet β k A f x) (hi : i ≤ k) : OJet β i A f x :=
  of_center (h.center.of_le (.of_forall hi))

lemma congr (h : OJet β k A f x) (he : Ev (g =ᶠ[𝓝 x] f)) : OJet β k A g x :=
  of_center (h.center.congr (he.mono fun he => he.sub (by rw [he.self_of_nhds])))

lemma congr_point {y : Hy E} (h : OJet β k A f x) (he : Ev (x = y)) :
    OJet β k A f y :=
  of_center ((h.center.congr_point he).congr (he.mono fun h => by rw [h]))

lemma const (c : Hy F) : OJet β k A (fun _ => c) x :=
  of_center (by simp only [sub_self]; exact .zero)

lemma add (hf : OJet β k A f x) (hg : OJet β k A g x) :
    OJet β k A (fun y => f y + g y) x :=
  of_center (by simp_rw [add_sub_add_comm]; exact hf.center.add hg.center)

lemma neg (h : OJet β k A f x) : OJet β k A (fun y => -f y) x :=
  of_center (by simpa only [neg_sub_neg,neg_sub] using h.center.neg)

lemma sub (hf : OJet β k A f x) (hg : OJet β k A g x) :
    OJet β k A (fun y => f y - g y) x := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma const_smul {c : Hy ℝ} (hf : OJet β k A f x) (hc : c ≲[β] B) :
    OJet β k (B * A) (fun y => c • f y) x :=
  of_center (by simpa only [smul_sub] using hf.center.const_smul hc)

lemma map (hf : OJet β k A f x) (L : F →L[ℝ] G) :
    OJet β k A (fun y => L (f y)) x :=
  of_center (by simpa only [map_sub] using hf.center.map L)

lemma prodMk {g : Hy (E → G)} (hf : OJet β k A f x) (hg : OJet β k A g x) :
    OJet β k A (fun y => (f y, g y)) x :=
  of_center (hf.center.prodMk hg.center)

lemma fst {f : Hy (E → F × G)} (h : OJet β k A f x) :
    OJet β k A (fun y => (f y).1) x := of_center h.center.fst

lemma snd {f : Hy (E → F × G)} (h : OJet β k A f x) :
    OJet β k A (fun y => (f y).2) x := of_center h.center.snd

lemma of_clm {L : Hy (E →L[ℝ] F)} (h : ‖L‖ ≲[β] A) :
    OJet β k A (fun y => L y) x := by
  have hcd : Ev (ContDiffAt ℝ k (fun y => L y) x) := .of_forall L.contDiff.contDiffAt
  cases k with
  | zero => exact at_zero hcd
  | succ _ =>
    refine of_fder hcd ((JetAt.const h).congr ?_)
    exact .of_forall (Eventually.of_forall fun _ => L.hasFDerivAt.fderiv)

protected lemma id : OJet β k 1 (fun y => y) x :=
  of_clm (L := .id ℝ E) (.const _)

end OJet

section Chain
open scoped FilterAll

variable {f g : Hy (E → F)} {h : Hy (F → G)}

@[elab_without_expected_type]
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt.after (hf : OJet β k 1 f x) (hh : JetAt β k A h (f x)) :
    JetAt β k A (fun y => h (f y)) x :=
  hh.comp_centered hf.center (.const _)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt.compL_mul {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {p : Hy (E → G →L[ℝ] H)} {q : Hy (E → F →L[ℝ] G)}
    (hp : JetAt β k A p x) (hq : JetAt β k B q x) :
    JetAt β k (A*B) (fun y => p y ∘L q y) x :=
  hp.bilinear (ContinuousLinearMap.compL ℝ F G H) hq (.const _)

lemma around_diff {f : E → F} {x : E} (hf : ContDiffAt ℝ (k + 1 : ℕ) f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
  (hf.eventually (by simp)).mono fun _ h => h.differentiableAt (by simp)

lemma around_chain {f : E → F} {h : F → G} {x : E}
    (hh : ContDiffAt ℝ (k+1 : ℕ) h (f x)) (hf : ContDiffAt ℝ (k+1 : ℕ) f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ h (f y) ∧ DifferentiableAt ℝ f y :=
  (hf.continuousAt.eventually (around_diff hh)).and (around_diff hf)

@[elab_without_expected_type]
lemma OJet.chain (hf : OJet β k B f x) (hh : OJet β k A h (f x)) (hb : B ≲[β] 1) :
    OJet β k (A*B) (fun y => h (f y)) x := by
  have hcd : Ev (ContDiffAt ℝ k (fun y => h (f y)) x) :=
    filter_all _ => (¡(hh.cd)).comp x ¡(hf.cd)
  cases k with
  | zero => exact at_zero hcd
  | succ k =>
    refine of_fder hcd (((hh.fder.after ((hf.mono hb).of_le (Nat.le_succ k))).compL_mul
      hf.fder).congr ?_)
    exact filter_all _ =>
      (around_chain ¡(hh.cd) ¡(hf.cd)).mono fun y hd => fderiv_comp y hd.1 hd.2

@[elab_without_expected_type]
lemma OJet.thenOsc (hf : OJet β k 1 f x) (hh : OJet β k A h (f x)) :
    OJet β k A (fun y => h (f y)) x := by
  simpa only [mul_one] using hf.chain hh .rfl

/-- Oscillation of a difference of compositions. Zeroth-order mismatch
only pays for oscillations times its size. In fact we only need the
oscillation of `g` in that term. -/
lemma osc_diff [CompleteSpace G]
    (hf : OJet β k 1 f x) (hg : OJet β k 1 g x)
    (hh : ∀ z : Hy F, Ev (z ∈ segment ℝ (f x) (g x)) → OJet β (k+1) 1 h z) :
    osc k (fun y => h (f y) - h (g y)) x ≲[β]
      (osc k (fun y => f y - g y) x + osc k g x * ‖f x - g x‖) := by
  have hf' := (hh _ (.of_forall (left_mem_segment ..))).of_le (Nat.le_succ k)
  have hg' := (hh _ (.of_forall (right_mem_segment ..))).of_le (Nat.le_succ k)
  cases k with
  | zero => simp_rw [osc_zero]; exact .zero
  | succ k =>
    let d : Hy ℝ := osc (k+1) (fun y => f y - g y) x
    let b : Hy ℝ := osc (k+1) g x
    have pos : Ev (0 ≤ d ∧ 0 ≤ b) := .of_forall ⟨osc_nonneg ..,osc_nonneg ..⟩
    have hb : b ≲[β] 1 := hg.cost
    have he : OJet β (k+1) d (fun y => f y - g y) x :=
      OJet.exact_cost _ (hf.sub hg).cd
    have hd : JetAt β k (d + ‖f x - g x‖) (fun y => f y - g y) x :=
      ((he.of_le (Nat.le_succ k)).mono (by ugrow [pos])).jet (by ugrow [pos])
    have ff := hf.of_le (Nat.le_succ k)
    have gg := hg.of_le (Nat.le_succ k)
    have gd : JetAt β k b (fderiv ℝ g) x := (OJet.exact_cost β hg.cd).fder
    have j₁ := (hf'.fder.after ff).compL_mul he.fder
    have j₂ := (hd.comp_sub_centered ff.center gg.center
      (fun _ hz => (hh _ hz).fder) (.const _)).compL_mul gd

    suffices H : JetAt β k (d + b * ‖f x - g x‖)
        (fderiv ℝ (fun y => h (f y) - h (g y))) x from
      by simpa only [d,b,osc_succ] using H.bound
    refine ((j₁.mono ?_).add (j₂.mono ?_)).congr ?_
    · ugrow [pos]
    · ugrow [hb,pos]
    filter_upwards [hf'.cd,hg'.cd,hf.cd,hg.cd] with i hf' hg' hf hg
    filter_upwards [around_chain hf' hf,around_chain hg' hg] with y f g
    refine (fderiv_fun_sub (f.1.comp y f.2) (g.1.comp y g.2)).trans ?_
    rw [fderiv_comp y f.1 f.2,
      fderiv_comp y g.1 g.2, fderiv_fun_sub f.2 g.2, ContinuousLinearMap.sub_comp,
      ContinuousLinearMap.comp_sub, sub_add_sub_cancel]

end Chain

/-! ## Change of increment scale -/

def probe (s : ℝ) (f : E → F) (x : E) : E → F := fun t => f (x + s • t)

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
lemma probe_zero (s : ℝ) (f : E → F) (x : E) : probe s f x 0 = f x := by simp [probe]

lemma probe_fder (s : ℝ) (f : E → F) (x : E) :
    fderiv ℝ (probe s f x) = s • probe s (fderiv ℝ f) x := by
  funext t
  unfold probe
  rw [fderiv_comp_smul (f := fun u => f (x + u)), fderiv_comp_add_left]; rfl

lemma probe_nhds {s : ℝ} {x : E} :
    Tendsto (fun t => x + s • t) (𝓝 0) (𝓝 x) := by
  simpa using (show Continuous (fun t => x + s • t) by fun_prop).tendsto 0

abbrev PJet (β : Budget) (k : ℕ) (A s : Hy ℝ) (f : Hy (E → F)) (x : Hy E) :=
  JetAt β k A (probe s f x) 0

variable {s t : Hy ℝ} {f g : Hy (E → F)} {h : Hy (F → G)}

lemma OJet.affine (x : Hy E) (s : Hy ℝ) {y : Hy E} :
    OJet β k s (fun t => x + s • t) y := by
  apply (OJet.const _).add
  simpa only [mul_one] using (OJet.id (x := y) (k := k) (β := β)).const_smul
    (c := s) .rfl

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
lemma probe_subst {s : ℝ} (hs : s ≠ 0) (x y : E) (f : E → F) :
    f y = probe s f x (s⁻¹ • (y - x)) := by rw [probe, smul_inv_smul₀ hs, add_sub_cancel]

lemma OJet.relative_center (hf : OJet β k s f x) :
    JetAt β k 1 (fun y => s⁻¹ • (f y - f x)) x :=
  (hf.center.const_smul .rfl).mono (by ugrow [])

@[elab_without_expected_type]
lemma OJet.probe_chain (hf : OJet β k t f x)
    (hh : OJet β k A (probe s h (f x)) 0)
    (hs : Ev (s ≠ 0)) (hb : t ≲[β] s) :
    OJet β k (A * (s⁻¹*t)) (fun y => h (f y)) x := by
  have he := (hf.sub (.const (f x))).const_smul (c := s⁻¹) .rfl
  refine (he.chain (hh.congr_point ?_) (by ugrow [hb])).congr ?_
  · exact .of_forall fun [_i : UIdx] => by rw [sub_self,smul_zero]
  · exact hs.mono fun hs => Eventually.of_forall fun _ => probe_subst hs ..

@[elab_without_expected_type]
lemma OJet.probe_after (hf : OJet β k s f x)
    (hh : OJet β k A (probe s h (f x)) 0)
    (hs : Ev (s ≠ 0)) :
    OJet β k A (fun y => h (f y)) x :=
  (hf.probe_chain hh hs .rfl).mono (by ugrow [])

namespace PJet

@[elab_without_expected_type]
lemma plot (hs : Ev (s ≠ 0)) (hf : OJet β k s f x) (hh : PJet β k A s h (f x)) :
    JetAt β k A (fun y => h (f y)) x := by
  refine ((hh.congr_point ?_).after hf.relative_center.osc).congr ?_
  · exact .of_forall fun [_i : UIdx] => by rw [sub_self,smul_zero]
  · exact hs.mono fun hs => Eventually.of_forall fun _ => probe_subst hs ..

lemma value (hf : PJet β k A s f x) : ‖f x‖ ≲[β] A := by simpa only [probe_zero] using hf.val

lemma regular (hf : PJet β k A s f x) (hs : Ev (s ≠ 0)) : Ev (ContDiffAt ℝ k f x) := by
  filter_upwards [hf.cd,hs] with i hf hs
  rw [show f = fun y => probe s f x (s⁻¹ • (y - x)) from funext fun _ => probe_subst hs ..]
  exact ContDiffAt.comp x (f := fun y => s⁻¹ • (y-x))
    (by rwa [sub_self,smul_zero]) (by fun_prop)

lemma congr_center {y : Hy E} (hf : PJet β k A s f x) (he : Ev (x = y)) :
    PJet β k A s f y :=
  hf.congr (he.mono fun h => by change probe s f y =ᶠ[_] probe s f x; rw [h])

lemma congr_f (hf : PJet β k A s f x) (he : Ev (g =ᶠ[𝓝 x] f)) :
    PJet β k A s g x :=
  hf.congr (he.mono fun h => probe_nhds.eventually h)

lemma restrict (hf : PJet β k A s f x) (hs : Ev (s ≠ 0)) (ht : t ≲[β] s) :
    PJet β k A t f x :=
  (hf.congr_center (.of_forall fun [_i : UIdx] => by rw [smul_zero,add_zero])).plot hs
    ((OJet.affine x t).mono ht)

lemma back (hf : PJet β k A s f x) (hs : 1 ≲[β] s) :
    JetAt β k A f x :=
  hf.plot (by ugrow [hs]) (OJet.id.mono hs)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt.probe_at (hf : JetAt β k A f x) (hs : s ≲[β] 1) :
    PJet β k A s f x :=
  (hf.congr_point (.of_forall fun [_i : UIdx] => by rw [smul_zero,add_zero])).after
    ((OJet.affine x s).mono hs)

lemma fder (hf : PJet β (k+1) A s f x) (hs : Ev (s ≠ 0)) :
    PJet β k (s⁻¹*A) s (fderiv ℝ f) x :=
  (hf.fderiv.const_smul .rfl).congr (hs.mono fun hs => Eventually.of_forall fun _ => by
    simp only [probe_fder, Pi.smul_apply, inv_smul_smul₀ hs])

lemma oscillate_of_fder (hd : PJet β k A s (fderiv ℝ f) x)
    (hc : Ev (ContDiffAt ℝ (k+1 : ℕ) f x)) :
    OJet β (k+1) (s*A) (probe s f x) 0 := by
  refine .of_fder (hc.mono fun hc => ?_) ?_
  · unfold probe
    exact ContDiffAt.comp 0 (f := fun y => x + s • y) (by rwa [smul_zero, add_zero]) (by fun_prop)
  simp only [probe_fder]
  exact hd.const_smul .rfl

end PJet

/-- Oscillation bounds through standard orders. -/
def AllOsc (β : Budget) (A : Hy ℝ) (f : Hy (E → F)) (x : Hy E) : Prop :=
  ∀ k : ℕ, OJet β k A f x

/-- Boosted jet bound through standard orders. -/
abbrev BJet (β : Budget) (A s : Hy ℝ) (f : Hy (E → F)) (x : Hy E) :=
  AllJetAt β A (probe s f x) 0

lemma AllOsc.center (h : AllOsc β A f x) : AllJetAt β A (fun y => f y - f x) x :=
  fun k => OJet.center (h k)

lemma AllOsc.of_center (h : AllJetAt β A (fun y => f y - f x) x) : AllOsc β A f x :=
  fun k => OJet.of_center (h k)

lemma AllOsc.jet (h : AllOsc β A f x) (hx : ‖f x‖ ≲[β] A) : AllJetAt β A f x :=
  fun k => OJet.jet (h k) hx

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.AllJetAt.osc (h : AllJetAt β A f x) : AllOsc β A f x :=
  fun k => JetAt.osc (h k)

lemma AllOsc.fder (h : AllOsc β A f x) : AllJetAt β A (fderiv ℝ f) x :=
  fun k => OJet.fder (h (k+1))

lemma AllOsc.mono (h : AllOsc β A f x) (ha : A ≲[β] B) : AllOsc β B f x :=
  fun k => OJet.mono (h k) ha

lemma AllOsc.mono_budget {γ : Budget} (h : AllOsc β A f x) (hb : β ≤ γ) :
    AllOsc γ A f x :=
  fun k => OJet.mono_budget (h k) hb

lemma AllOsc.congr (h : AllOsc β A f x) (he : Ev (g =ᶠ[𝓝 x] f)) : AllOsc β A g x :=
  fun k => OJet.congr (h k) he

lemma AllOsc.congr_point {y : Hy E} (h : AllOsc β A f x) (he : Ev (x = y)) :
    AllOsc β A f y :=
  fun k => OJet.congr_point (h k) he

lemma AllOsc.const (c : Hy F) : AllOsc β A (fun _ => c) x :=
  fun _ => OJet.const c

lemma AllOsc.add (hf : AllOsc β A f x) (hg : AllOsc β A g x) :
    AllOsc β A (fun y => f y + g y) x :=
  fun k => OJet.add (hf k) (hg k)

lemma AllOsc.neg (h : AllOsc β A f x) : AllOsc β A (fun y => -f y) x :=
  fun k => OJet.neg (h k)

lemma AllOsc.sub (hf : AllOsc β A f x) (hg : AllOsc β A g x) :
    AllOsc β A (fun y => f y - g y) x :=
  fun k => OJet.sub (hf k) (hg k)

lemma AllOsc.const_smul {c : Hy ℝ} (hf : AllOsc β A f x) (hc : c ≲[β] B) :
    AllOsc β (B * A) (fun y => c • f y) x :=
  fun k => OJet.const_smul (hf k) hc

lemma AllOsc.map (hf : AllOsc β A f x) (L : F →L[ℝ] G) :
    AllOsc β A (fun y => L (f y)) x :=
  fun k => OJet.map (hf k) L

lemma AllOsc.prodMk {g : Hy (E → G)} (hf : AllOsc β A f x) (hg : AllOsc β A g x) :
    AllOsc β A (fun y => (f y, g y)) x :=
  fun k => OJet.prodMk (hf k) (hg k)

lemma AllOsc.fst {f : Hy (E → F × G)} (h : AllOsc β A f x) :
    AllOsc β A (fun y => (f y).1) x :=
  fun k => OJet.fst (h k)

lemma AllOsc.snd {f : Hy (E → F × G)} (h : AllOsc β A f x) :
    AllOsc β A (fun y => (f y).2) x :=
  fun k => OJet.snd (h k)

lemma AllOsc.of_clm {L : Hy (E →L[ℝ] F)} (h : ‖L‖ ≲[β] A) :
    AllOsc β A (fun y => L y) x :=
  fun _ => OJet.of_clm h

protected lemma AllOsc.id : AllOsc β 1 (fun y => y) x :=
  fun _ => OJet.id

@[elab_without_expected_type]
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.AllJetAt.after (hf : AllOsc β 1 f x) (hh : AllJetAt β A h (f x)) :
    AllJetAt β A (fun y => h (f y)) x :=
  fun k => JetAt.after (hf k) (hh k)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.AllJetAt.compL_mul {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {p : Hy (E → G →L[ℝ] H)} {q : Hy (E → F →L[ℝ] G)}
    (hp : AllJetAt β A p x) (hq : AllJetAt β B q x) :
    AllJetAt β (A*B) (fun y => p y ∘L q y) x :=
  fun k => JetAt.compL_mul (hp k) (hq k)

@[elab_without_expected_type]
lemma AllOsc.chain (hf : AllOsc β B f x) (hh : AllOsc β A h (f x)) (hb : B ≲[β] 1) :
    AllOsc β (A*B) (fun y => h (f y)) x :=
  fun k => OJet.chain (hf k) (hh k) hb

@[elab_without_expected_type]
lemma AllOsc.thenOsc (hf : AllOsc β 1 f x) (hh : AllOsc β A h (f x)) :
    AllOsc β A (fun y => h (f y)) x :=
  fun k => OJet.thenOsc (hf k) (hh k)

lemma AllOsc.affine (x : Hy E) (s : Hy ℝ) {y : Hy E} :
    AllOsc β s (fun t => x + s • t) y :=
  fun _ => OJet.affine x s

lemma AllOsc.relative_center (hf : AllOsc β s f x) :
    AllJetAt β 1 (fun y => s⁻¹ • (f y - f x)) x :=
  fun k => OJet.relative_center (hf k)

@[elab_without_expected_type]
lemma AllOsc.probe_chain (hf : AllOsc β t f x)
    (hh : AllOsc β A (probe s h (f x)) 0)
    (hs : Ev (s ≠ 0)) (hb : t ≲[β] s) :
    AllOsc β (A * (s⁻¹*t)) (fun y => h (f y)) x :=
  fun k => OJet.probe_chain (hf k) (hh k) hs hb

@[elab_without_expected_type]
lemma AllOsc.probe_after (hf : AllOsc β s f x)
    (hh : AllOsc β A (probe s h (f x)) 0)
    (hs : Ev (s ≠ 0)) :
    AllOsc β A (fun y => h (f y)) x :=
  fun k => OJet.probe_after (hf k) (hh k) hs

@[elab_without_expected_type]
lemma BJet.plot (hs : Ev (s ≠ 0)) (hf : AllOsc β s f x) (hh : BJet β A s h (f x)) :
    AllJetAt β A (fun y => h (f y)) x :=
  fun k => PJet.plot hs (hf k) (hh k)

lemma BJet.congr_center {y : Hy E} (hf : BJet β A s f x) (he : Ev (x = y)) :
    BJet β A s f y :=
  fun k => PJet.congr_center (hf k) he

lemma BJet.congr_f (hf : BJet β A s f x) (he : Ev (g =ᶠ[𝓝 x] f)) :
    BJet β A s g x :=
  fun k => PJet.congr_f (hf k) he

lemma BJet.restrict (hf : BJet β A s f x) (hs : Ev (s ≠ 0)) (ht : t ≲[β] s) :
    BJet β A t f x :=
  fun k => PJet.restrict (hf k) hs ht

lemma BJet.back (hf : BJet β A s f x) (hs : 1 ≲[β] s) :
    AllJetAt β A f x :=
  fun k => PJet.back (hf k) hs

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.AllJetAt.probe_at (hf : AllJetAt β A f x) (hs : s ≲[β] 1) :
    BJet β A s f x :=
  fun k => JetAt.probe_at (hf k) hs

lemma BJet.fder (hf : BJet β A s f x) (hs : Ev (s ≠ 0)) :
    BJet β (s⁻¹*A) s (fderiv ℝ f) x :=
  fun k => PJet.fder (hf (k+1)) hs

lemma AllOsc.deriv_value (h : AllOsc β A f x) : ‖fderiv ℝ f x‖ ≲[β] A :=
  (h 1).deriv_value

lemma AllOsc.of_fder (h : ∀ k : ℕ, Ev (ContDiffAt ℝ k f x))
    (hd : AllJetAt β A (fderiv ℝ f) x) : AllOsc β A f x
  | 0 => OJet.at_zero (h 0)
  | _+1 => OJet.of_fder (h _) (hd _)

lemma BJet.value (hf : BJet β A s f x) : ‖f x‖ ≲[β] A :=
  PJet.value (hf 0)

lemma BJet.regular (hf : BJet β A s f x) (hs : Ev (s ≠ 0)) (k : ℕ) :
    Ev (ContDiffAt ℝ k f x) :=
  PJet.regular (hf k) hs

lemma BJet.oscillate_of_fder (hd : BJet β A s (fderiv ℝ f) x)
    (hc : ∀ k : ℕ, Ev (ContDiffAt ℝ k f x)) :
    AllOsc β (s*A) (probe s f x) 0 := by
  intro k
  exact (PJet.oscillate_of_fder (hd k) (hc _)).of_le (Nat.le_succ k)

end Rig.Optic

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
