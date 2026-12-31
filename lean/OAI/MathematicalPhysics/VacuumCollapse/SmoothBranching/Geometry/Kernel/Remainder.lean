module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel.Tame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel.Extra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel.Curvature
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.BudgetScale

/-!
# Nonlinear remainder and pointwise estimates

Estimate the difference between the two Riccis minus the
linearization. We use box scaling to a wavelength-sized box,
then the quadratic Taylor remainder of Ricci as an expression
in jets. Also, a Ricci estimate for cutting off an oscillatory
increment.

We use this for the cutoff API and to derive the pointwise estimates
from the basic device guarantee.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

open Bichar Ultra Filter
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise
sb_fix_matrix

local notation "X" => V 4

variable {E F G S : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  {B : Budget} {n : ℕ} {a b r : Hy ℝ}

/-! ## Divided differences -/

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma Touch.fst {p q : Hy (E × F)} (h : Touch B p q) :
    Touch B p.1 q.1 :=
  ⟨show ‖(p-q).1‖ ≺[B] 1 by vgrow [h.small]⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma Touch.snd {p q : Hy (E × F)} (h : Touch B p q) :
    Touch B p.2 q.2 :=
  ⟨show ‖(p-q).2‖ ≺[B] 1 by vgrow [h.small]⟩

lemma Touch.on {x y z : Hy E} (h : Touch B y x) (hz : Ev (z ∈ segment ℝ x y)) :
    Touch B z x :=
  ⟨by ugrow [h.small, hz.mono norm_sub_le_of_mem_segment]⟩

namespace Tame

variable {f : Hy (E → F)} {x y : Hy E}

lemma segment_cd (hf : Tame B f x) (hy : Touch B y x) :
    Ev (∀ z ∈ segment ℝ x y, ContDiffAt ℝ ∞ f z) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun hz => (hf.move (hy.on hz)).cd

lemma chord_diag (hf : Tame B f x) : Tame B (chord f) (x,x) where
  around {p} hp := by
    have h := hf.move hp.fst
    have ht := hp.snd.trans hp.fst.symm
    refine ⟨fun n => JetAt.chord fun z hz => (h.move (ht.on hz)).jet _, ?_⟩
    intro _
    exact (h.segment_cd ht).mono fun h => contDiffAt_chord (by simpa) (by decide)

lemma chord_expansion [CompleteSpace F] (hf : Tame B f x) (hy : Touch B y x) :
    Ev (∀ᶠ p : E × E in 𝓝 (y,x), chord f p (p.1 - p.2) = f p.1 - f p.2) :=
  ((hf.move hy).segment_cd hy.symm).mono fun h =>
    eventually_chord_apply_sub (fun z hz => (h z hz).of_le (by decide))

lemma taylor [CompleteSpace F] (hf : Tame B f x) (hy : Touch B y x) :
    Ev (∀ᶠ p : E × E in 𝓝 (y,x),
      f p.1 - f p.2 - fderiv ℝ f p.2 (p.1-p.2) =
        chord (chord f) (p,(p.2,p.2)) (p.1-p.2,0) (p.1-p.2)) := by
  have h := hf.chord_diag.chord_expansion (hy.prod .rfl)
  filter_upwards [hf.chord_expansion hy,h] with i h₁ h₂
  filter_upwards [h₁,(continuousAt_id.prodMk (continuousAt_snd.prodMk continuousAt_snd)
    (x := (y,x))).eventually h₂] with p h₁ h₂
  change chord (chord f) (p,(p.2,p.2)) (p-(p.2,p.2)) =
    chord f p - chord f (p.2,p.2) at h₂
  rw [show (p.1-p.2,0) = p-(p.2,p.2) from Prod.ext rfl (sub_self _).symm,
    h₂, sub_apply, h₁, SmoothBranching.chord_diag]

lemma taylor_jet [CompleteSpace F] {u v : Hy (S → E)} {z : Hy S}
    (hf : Tame B f (u z)) (hu : JetAt B n 1 u z)
    (hv : JetAt B n 1 v z) (hd : JetAt B n a (fun w => v w - u w) z) (ha : a ≺[B] 1) :
    JetAt B n (a ^ 2) (fun w => f (v w) - f (u w) - fderiv ℝ f (u w) (v w - u w)) z := by
  have ht : Touch B (v z) (u z) := ⟨by ugrow [hd.val,ha]⟩
  have h := hf.chord_diag.chord_diag.move ((ht.prod .rfl).prod .rfl)
  have j := ((hv.prodMk hu).prodMk (hu.prodMk hu)).comp_left (h.jet n) (.const _)
  have j := (j.clm_apply (hd.prodMk .zero) (.const _)).clm_apply hd (.const _)
  refine (j.mono (by ugrow [])).congr ?_
  filter_upwards [hf.taylor ht, (hv.prodMk hu).cd] with i he j using j.continuousAt.eventually he

end Tame

/-! ## Jet operations -/

open Coord

lemma ricci_tame {v : Hy (G2 4)} (hv : ‖v‖ ≲[B] 1) (hd : 1 ≲[B] v.1.1.det) :
    Tame B ricciExpr v := by
  have h := Tame.id hv
  have i := h.fst.fst.minv hd
  have g := i.bilin christL h.fst.snd
  exact (i.bilin ricContract ((h.snd.map riem2).add (g.bilin riemPair h.fst.snd)) :)

lemma jcut {f : Hy (E → F)} {x : Hy E} (h : JetAt B n a f x) {m : ℕ} (hm : m ≤ n) :
    JetAt B m a f x := h.of_le (.of_forall hm)

lemma jet_pd {f : Hy (X → F)} {x : Hy X} (h : JetAt B (n+1) a f x) (i : Fin 4) :
    JetAt B n a (pd i f) x :=
  h.fderiv.map (ContinuousLinearMap.apply ℝ F (Pi.single i 1))

lemma jet_jet2 {g : Hy Met} {x : Hy X} (h : JetAt B (n+2) a g x) :
    JetAt B n a (jet2 g) x :=
  ((jcut h (by omega)).prodMk (.pi fun i => jet_pd (jcut h (by omega)) i)).prodMk
    (.pi fun i => .pi fun j => jet_pd (jet_pd h j) i)

namespace BoostJet

variable {f g : Hy (E → F)} {x : Hy E}

lemma mono (h : BoostJet B n r a f x) (hab : a ≲[B] b) :
    BoostJet B n r b f x := h.jet.mono hab

lemma congr (h : BoostJet B n r a f x) (he : Ev (g =ᶠ[𝓝 x] f)) :
    BoostJet B n r a g x := by
  refine h.jet.congr ?_
  filter_upwards [he] with i e
  have ht : Tendsto (fun y => x + r • y) (𝓝 0) (𝓝 x) := by
    have c : Continuous (fun y => x + r • y) := by fun_prop
    simpa using c.tendsto 0
  exact e.comp_tendsto ht

lemma add (hf : BoostJet B n r a f x) (hg : BoostJet B n r a g x) :
    BoostJet B n r a (f + g) x :=
  hf.jet.add hg.jet

lemma sub (hf : BoostJet B n r a f x) (hg : BoostJet B n r a g x) :
    BoostJet B n r a (f - g) x :=
  hf.jet.sub hg.jet

lemma smul {f : Hy (E → ℝ)}
    (hf : BoostJet B n r a f x) (hg : BoostJet B n r b g x) :
    BoostJet B n r (a*b) (fun y => f y • g y) x :=
  hf.jet.smul hg.jet (.const _)

lemma clm_apply {f : Hy (E → F →L[ℝ] G)}
    (hf : BoostJet B n r a f x) (hg : BoostJet B n r b g x) :
    BoostJet B n r (a*b) (fun y => f y (g y)) x :=
  hf.jet.clm_apply hg.jet (.const _)

lemma pi {ι : Type} [Fintype ι] {f : Hy (E → ι → F)}
    (h : ∀ i, BoostJet B n r a (fun y => f y i) x) :
    BoostJet B n r a f x :=
  JetAt.pi fun i => (h i).jet

lemma prodMk {g : Hy (E → G)}
    (hf : BoostJet B n r a f x) (hg : BoostJet B n r a g x) :
    BoostJet B n r a (fun y => (f y,g y)) x :=
  hf.jet.prodMk hg.jet

lemma of_jet (h : JetAt B n a f x) (hr : r ≲[B] 1) :
    BoostJet B n r a f x := by
  refine JetAt.comp_centered (f := fun y => x + r • y) (by simpa using h) ?_ (.const _)
  simp only [smul_zero, add_zero, add_sub_cancel_left]
  exact ((JetAt.id (.const _)).const_smul hr).mono (by ugrow [])

lemma of_jnorm (he : Ev (r ≠ 0)) (hc : Ev (ContDiffAt ℝ n f x))
    (hj : jnorm n (boost r f x) 0 ≲[B] a) :
    BoostJet B n r a f x :=
  ⟨(he.and hc).mono (fun ⟨he,hc⟩ => (boost_cd he _).mpr hc), hj⟩

lemma of_scaled {c : Hy ℝ} (hc : Ev (c ≠ 0))
    (h : BoostJet B n r b (fun y => c • f y) x) (hb : b ≲[B] c*a) :
    BoostJet B n r a f x := by
  refine ((h.jet.const_smul (c := c⁻¹) .rfl).mono (by ugrow [hb])).congr ?_
  filter_upwards [hc] with i c
  exact .of_forall fun y => (inv_smul_smul₀ c _).symm

lemma pd {f : Hy (X → F)} {x : Hy X}
    (h : BoostJet B (n+1) r (a*r) f x) (he : Ev (r ≠ 0)) (i : Fin 4) :
    BoostJet B n r a (pd i f) x :=
  of_scaled (b := a*r) he
    (h.deriv.jet.map (ContinuousLinearMap.apply ℝ F (Pi.single i 1)) :) (by ugrow [])

end BoostJet

/-! ## Remainder estimate -/

def ricErr (g₀ g₁ : Met) : Met := ricDiff g₀ g₁ - source g₀ g₁

section

variable {g₀ g₁ : Met} {x : X}

lemma jet2_sub (h₀ : IsMetricAt 2 g₀ x) (h₁ : IsMetricAt 2 g₁ x) :
    jet2 (g₁ - g₀) x = jet2 g₁ x - jet2 g₀ x := by
  apply eq_sub_of_add_eq
  rw [← jet2_add (g := g₁ - g₀)
    (h₁.contDiffAt.sub h₀.contDiffAt) h₀.contDiffAt, sub_add_cancel]

lemma symm_sub (h₀ : IsMetricAt 2 g₀ x) (h₁ : IsMetricAt 2 g₁ x) :
    ∀ᶠ y in 𝓝 x, ((g₁ - g₀) y).IsSymm := by
  filter_upwards [h₁.eventually_isSymm,h₀.eventually_isSymm] with y a b using a.sub b

lemma ricErr_jet (h₀ : IsMetricAt 2 g₀ x) (h₁ : IsMetricAt 2 g₁ x) :
    ricErr g₀ g₁ x =
      ricciExpr (jet2 g₁ x) - ricciExpr (jet2 g₀ x) -
      fderiv ℝ ricciExpr (jet2 g₀ x) (jet2 g₁ x - jet2 g₀ x) := by
  rw [ricErr, ricDiff, Pi.sub_apply, Pi.sub_apply, h₀.ricci_eq_expr, h₁.ricci_eq_expr, source,
    linRic_jet (h := g₁ - g₀) h₀ (h₁.contDiffAt.sub h₀.contDiffAt) (symm_sub h₀ h₁),
    jet2_sub h₀ h₁]

end

lemma Box.ricErr_box (g₀ g₁ : Met) (z : X) (r : ℝ) (x : X) :
    ricErr (box g₀ z r) (box g₁ z r) x =
      r^2 • ricErr g₀ g₁ (z + r • x) := by
  simp only [ricErr, Pi.sub_apply, Box.ricDiff_box, Box.src, smul_sub]

lemma metric_box {g : Met} {x : X} {r : ℝ} (hr : r ≠ 0) {n : ℕ∞ω}
    (h : IsMetricAt n g x) : IsMetricAt n (box g x r) 0 := by
  refine ⟨(boost_cd hr _).mpr h.contDiffAt, ?_, by simpa [box] using h.det_ne⟩
  have c : Continuous (fun y => x + r • y) := by fun_prop
  have ht : Tendsto (fun y => x + r • y) (𝓝 0) (𝓝 x) := by simpa using c.tendsto 0
  exact ht.eventually h.eventually_isSymm

/-- Two local metrics at high regularity. -/
structure Duo (B : Budget) (n : ℕ) (r a : Hy ℝ) (g₀ g₁ : Hy Met) (x : Hy X) : Prop where
  nonzero : Ev (r ≠ 0)
  small : a*r ≺[B] 1
  sym₀ : Ev (∀ᶠ y in 𝓝 x, (g₀ y).IsSymm)
  sym₁ : Ev (∀ᶠ y in 𝓝 x, (g₁ y).IsSymm)
  det : 1 ≲[B] (g₀ x).det
  reg : BoostJet B (n+2) r 1 g₀ x
  diff : BoostJet B (n+2) r (a*r) (g₁ - g₀) x

namespace Duo

variable {g₀ g₁ : Hy Met} {x : Hy X} (h : Duo B n r a g₀ g₁ x)
include h

lemma reg₁ : BoostJet B (n+2) r 1 g₁ x := by
  simpa only [sub_add_cancel] using (h.diff.mono (by ugrow [h.small])).add h.reg

lemma touch : Touch B (g₁ x) (g₀ x) := by
  have := h.diff.val
  simp only [Pi.sub_apply] at this
  exact ⟨by ugrow [this,h.small]⟩

lemma metrics :
    Ev (IsMetricAt (n+2 : ℕ) g₀ x ∧ IsMetricAt (n+2 : ℕ) g₁ x) := by
  have ht := ((Tame.id h.reg.val).det.touch h.touch).scalar
  have h₀ : Ev ((g₀ x).det ≠ 0) := by ugrow [h.det]
  have h₁ : Ev ((g₁ x).det ≠ 0) := by ugrow [ht,h.det]
  filter_upwards [h.reg.cd h.nonzero, h.reg₁.cd h.nonzero, h.sym₀,h.sym₁,h₀,h₁]
    with i c d a b e f using ⟨⟨c,a,e⟩,⟨d,b,f⟩⟩

lemma metrics_two : Ev (IsMetricAt 2 g₀ x ∧ IsMetricAt 2 g₁ x) :=
  h.metrics.mono fun ⟨a,b⟩ =>
    ⟨a.of_le (by simp), b.of_le (by simp)⟩

lemma metrics_box :
    Ev (IsMetricAt 2 (box g₀ x r) 0 ∧ IsMetricAt 2 (box g₁ x r) 0) :=
  (h.metrics_two.and h.nonzero).mono fun ⟨⟨a,b⟩,e⟩ => ⟨metric_box e a, metric_box e b⟩

lemma ric_cd : Ev (ContDiffAt ℝ n (ricDiff g₀ g₁) x) :=
  h.metrics.mono fun ⟨a,b⟩ =>
    (b.ricci_contDiffAt (by simp)).sub (a.ricci_contDiffAt (by simp))

lemma box_tame : Tame B ricciExpr (jet2 (box g₀ x r) 0) := by
  refine ricci_tame (jet_jet2 (n := n) h.reg.jet).val ?_
  simpa only [jet2, box, smul_zero, add_zero] using h.det

lemma remainder : BoostJet B n r (a^2) (ricErr g₀ g₁) x := by
  have j₀ : JetAt B n 1 (jet2 (box g₀ x r)) 0 := jet_jet2 h.reg.jet
  have j₁ : JetAt B n 1 (jet2 (box g₁ x r)) 0 := jet_jet2 h.reg₁.jet
  have hd : JetAt B n (a*r)
      (fun y => jet2 (box g₁ x r) y - jet2 (box g₀ x r) y) 0 := by
    refine (jet_jet2 h.diff.jet).congr ?_
    filter_upwards [h.metrics_box] with i ⟨a,b⟩
    filter_upwards [a.eventually (by decide), b.eventually (by decide)] with y a b
      using (jet2_sub a b).symm
  refine BoostJet.of_scaled (b := (a*r)^2) (c := r^2) (by ugrow [h.nonzero]) ?_ (by ugrow [])
  refine (h.box_tame.taylor_jet j₀ j₁ hd h.small).congr ?_
  filter_upwards [h.metrics_box] with i ⟨a,b⟩
  filter_upwards [a.eventually (by decide), b.eventually (by decide)] with y a b
  exact (Box.ricErr_box ..).symm.trans (ricErr_jet a b)

lemma exchange (hb : a^2 ≲[B] b) :
    BoostJet B n r b (ricDiff g₀ g₁) x ↔ BoostJet B n r b (source g₀ g₁) x := by
  have hr := h.remainder.mono hb
  constructor
  · intro hj
    simpa only [ricErr, sub_sub_cancel] using hj.sub hr
  · intro hj
    simpa only [ricErr, sub_add_cancel] using hr.add hj

lemma of_ric (hb : a^2 ≲[B] b) (hj : jnorm n (boost r (ricDiff g₀ g₁) x) 0 ≲[B] b) :
    BoostJet B n r b (source g₀ g₁) x :=
  (h.exchange hb).mp (.of_jnorm h.nonzero h.ric_cd hj)

end Duo

/-! ## Cutoff estimate -/

lemma BoostJet.one_smul {x : Hy E} {u : Hy (E → ℝ)} {v : Hy (E → F)}
    (hu : BoostJet B n r 1 u x) (hv : BoostJet B n r a v x) :
    BoostJet B n r a (fun y => u y • v y) x :=
  (hu.smul hv).mono (by ugrow [])

section

variable {x : Hy X} {g₀ g₁ : Hy Met} {χ : Hy (X → ℝ)}

lemma Duo.mul (h : Duo B n r a g₀ g₁ x) (hc : BoostJet B (n+2) r 1 χ x) :
    Duo B n r a g₀ (g₀ + χ • (g₁-g₀)) x := by
  refine { h with sym₁ := ?_, diff := ?_ }
  · filter_upwards [h.sym₀,h.sym₁] with i h₀ h₁
    filter_upwards [h₀,h₁] with y u v using u.add ((v.sub u).smul (χ y))
  · simp only [add_sub_cancel_left]
    exact hc.one_smul h.diff

lemma comm_boost (he : Ev (r ≠ 0)) (hr : r ≲[B] 1)
    (hc : JetAt B (n+2) 1 χ x) {h : Hy Met} (hh : BoostJet B (n+1) r (a*r) h x) :
    BoostJet B n r a (commJet χ h) x := by
  have p (i) := BoostJet.of_jet (jcut (jet_pd hc i) (show n ≤ _ by omega)) hr
  have q (i j) := BoostJet.of_jet (jet_pd (jet_pd hc j) i) hr
  have f (i) := hh.pd he i
  have g := (hh.cut (show n ≤ _ by omega)).mono (show a*r ≲[B] a by ugrow [hr])
  unfold commJet
  refine .prodMk (.prodMk (.of_jet .zero hr) (.pi fun i => (p i).one_smul g)) ?_
  refine .pi fun i => .pi fun j => ?_
  exact ((((p i).one_smul (f j)).add ((p j).one_smul (f i))).add ((q i j).one_smul g) :)

lemma Duo.cutoff (h : Duo B n r a g₀ g₁ x)
    (hr : r ≲[B] 1) (ha : a ≲[B] 1) (hj : JetAt B (n+2) 1 g₀ x)
    (hc : JetAt B (n+2) 1 χ x) (hs : BoostJet B n r a (source g₀ g₁) x) :
    BoostJet B n r a (ricDiff g₀ (g₀ + χ • (g₁-g₀))) x := by
  have c := BoostJet.of_jet hc hr
  refine ((h.mul c).exchange (by ugrow [ha])).mpr ?_
  have t := comm_boost h.nonzero hr hc (h.diff.cut (by omega))
  have u := jet_jet2 hj
  have v := u.comp_left ((ricci_tame u.val h.det).deriv.jet n) (.const _)
  have w := ((BoostJet.of_jet v hr).clm_apply t).mono (show 1*a ≲[B] a by ugrow [])
  refine (((c.cut (by omega)).one_smul hs).add w).congr ?_
  filter_upwards [h.metrics_two,hc.cd] with i ⟨u,v⟩ c
  have c := c.of_le (show 2 ≤ _ by simp)
  filter_upwards [u.eventually (by decide), v.eventually (by decide), c.eventually (by decide)]
    with y u v c
  rw [source, add_sub_cancel_left]
  exact linRic_cut (h := g₁-g₀) u (v.contDiffAt.sub u.contDiffAt) (symm_sub u v) c

end

theorem cutoffProvider : CutoffAPI where
  cutoff {B n r a g₀ g₁ g₂ χ x} hp hr ha hs hd hj hc hg hi hric he := by
    have hb : r ≲[B] 1 := by ugrow [hr]
    have hn := hp.mono (fun e => e.ne')
    have h : Duo B n r a g₀ g₁ x := by
      refine ⟨hn, by ugrow [ha,hr], ?_, ?_, hd.2, .of_jet hj hb, .of_jnorm hn ?_ hi⟩
      · exact hs.mono fun h => h.mono fun _ => And.left
      · exact hs.mono fun h => h.mono fun _ => And.right
      · exact (hg.and hj.cd).mono fun ⟨g,j⟩ => g.sub j
    have hv := h.of_ric (by ugrow [ha]) hric
    refine (h.cutoff hb ha hj hc hv).congr ?_
    filter_upwards [he] with i e
    have e : g₂ =ᶠ[𝓝 x] g₀ + χ • (g₁-g₀) := e
    filter_upwards [e.eventuallyEq_nhds] with y e
    simp only [ricDiff, Pi.sub_apply, Coord.ricci_congr e]

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Geometry.Kernel.cutoffProvider

/-! ## Quantitative pointwise consequence -/

/-- Scale in the contradiction argument about a sufficiently high power.
We are free to require K to be beyond some fixed threshold.
We budget any standard power of K. -/
structure Rich (s : Hy Scale) (m : Hy ℕ) : Prop where
  growing : Near atTop m
  enough : Ev ((m : ℝ) ≤ s.K)
  good : Ev (s.Good m)

def fund (s : Hy Scale) : Budget :=
  Budget.poly 0 s.K

namespace Rich

variable {s : Hy Scale} {m : Hy ℕ} (h : Rich s m)
include h

lemma lower (x : Hy ℝ) (hx : Std 0 x) : Ev (x < m) := by
  obtain ⟨x₀,h₀⟩ := std_zero_iff.mp hx
  obtain ⟨n,hn⟩ := exists_nat_gt x₀
  filter_upwards [h₀,near_atTop.mp h.growing n] with i he hl
  exact he.trans_lt (hn.trans_le (by exact_mod_cast hl))

lemma huge : Huge 0 s.K := by
  intro x hx
  filter_upwards [h.lower x hx,h.enough] with i a b using a.trans_le b

lemma K_bound : s.K ≐[fund s] 1 := h.huge.same_poly

lemma K_pos : Ev (0 < s.K) := h.good.mono Scale.Good.K_pos
lemma r_pos : Ev (0 < s.r) := h.good.mono Scale.Good.r_pos
lemma η_pos : Ev (0 < s.η) := h.good.mono Scale.Good.η_pos

lemma high : 1 ≺[fund s] (s.K ^ m) := by
  refine h.huge.strict_poly_iff.mpr fun d hd => ?_
  filter_upwards [h.good,h.lower d hd] with i h hd
  rw [abs_one, mul_one, abs_of_pos (pow_pos h.K_pos _), ← Real.rpow_natCast]
  exact Real.rpow_lt_rpow_of_exponent_lt h.K_gt hd

lemma power_pos : Ev (0 < s.K ^ m) := h.K_pos.mono fun h => pow_pos h _

lemma gap : s.r ≺[fund s] s.η := by
  ugrow [h.good.mono Scale.Good.gap,h.high,h.power_pos,h.r_pos]

lemma η_le : s.η ≲[fund s] s.r ^ (0.99 : ℝ) := by
  ugrow [h.good.mono Scale.Good.η_le,h.η_pos]

lemma small : s.r ≺[fund s] 1 := by
  ugrow [h.r_pos,h.gap,h.η_le]

lemma gain : s.e ≺[fund s] 1 := by
  ugrow [h.power_pos,h.high,h.good.mono Scale.Good.e_pos,h.good.mono Scale.Good.gain]

lemma log : Real.log s.r ≲[fund s] 1 := by
  ugrow [h.K_bound,h.good.mono Scale.Good.log]

lemma j_of_le {f : Hy (E → F)} {x : Hy E} (hc : Ev (ContDiffAt ℝ n f x))
    (hj : Ev (jnorm n f x ≤ s.K)) : JetAt (fund s) n 1 f x :=
  ⟨hc, .trans (.of_le (.of_forall (jnorm_nonneg ..)) hj) h.K_bound.1⟩

variable {g₀ g₁ : Hy Met} {D : Hy (X → ℝ)} {x : Hy X}

lemma point_incr (hp : Ev (PointData s g₀ g₁ D x)) :
    BoostJet (fund s) 50 s.r (1*s.r) (g₁-g₀) x := by
  have he := h.r_pos.mono (fun e => e.ne')
  refine BoostJet.of_scaled (c := s.r⁻¹) (b := 1)
    (he.mono inv_ne_zero) (h.j_of_le ?_ (hp.mono PointData.osc)) (by ugrow [he])
  filter_upwards [hp,he] with i p e
  apply (boost_cd e _).mpr
  exact ((p.cd₁.sub p.cd₀).const_smul _).of_le (by decide)

lemma point_data (hp : Ev (∀ᶠ y in 𝓝 x, PointData s g₀ g₁ D y)) :
    Data (fund s) 48 s.r 1 (Real.sqrt s.r) g₀ g₁ D (fun _ => s.r) x := by
  have p := hp.mono fun p => p.self_of_nhds
  have g : JetAt (fund s) 60 1 g₀ x :=
    h.j_of_le (p.mono PointData.cd₀) (p.mono PointData.jet)
  have d : JetAt (fund s) 60 1 D x :=
    h.j_of_le (p.mono PointData.D_cd) (p.mono PointData.D_jet)
  have hd : 1 ≲[fund s] (g₀ x).det := by
    ugrow [h.K_bound,h.K_pos,p.mono PointData.det]
  have u := Tame.id g.val
  have duo : Duo (fund s) 48 s.r 1 g₀ g₁ x :=
    ⟨h.r_pos.mono (fun e => e.ne'), by simpa using h.small,
      hp.mono (fun p => p.mono fun _ p => p.sliced₀.isSymm),
      hp.mono (fun p => p.mono fun _ p => p.sliced₁.isSymm),
      hd, .of_jet (jcut g (by decide)) (by ugrow [h.small]), h.point_incr p⟩
  have lo := p.mono PointData.D_lower
  refine {
    sliced₀ := p.mono PointData.sliced₀
    sliced₁ := p.mono PointData.sliced₁
    det := ⟨u.det.scalar, hd⟩
    inv := ⟨((u.minv hd).entry 0 0).scalar, by ugrow [h.K_bound,h.K_pos,p.mono PointData.inv]⟩
    reg := jcut g (by decide)
    incr := duo.diff.cut (by decide)
    src := ?_
    D_pos := by ugrow [h.K_pos,lo]
    D_size := by vgrow [d.val,lo,h.K_bound,h.K_pos]
    D_jet := jcut d (by decide)
    e_pos := h.r_pos
    e_size := ⟨.rfl,.rfl⟩
    e_jet := .const (by vgrow []) }
  apply duo.of_ric (by ugrow [h.r_pos])
  have h50 := p.mono PointData.ric
  apply Budget.Bound.trans (y := s.K) _ (by ugrow [h.K_bound,h.r_pos])
  exact .of_le (.of_forall (jnorm_nonneg ..)) (h50.mono fun h =>
    (jnorm_mono (by decide)).trans h)

lemma point_input (hlocal : Ev (LocalData s g₀ g₁ D x)) :
    Input (fund s) 16 s.r 1 (Real.sqrt s.r) g₀ g₁ D (fun _ => s.r) x where
  ε_pos := h.r_pos
  small := h.small
  log := h.log
  A_pos := .of_forall zero_lt_one
  amp := by ugrow [h.r_pos,h.small]
  τ_pos := h.r_pos.mono (Real.sqrt_pos.mpr ·)
  lo := by ugrow [h.r_pos,h.small]
  hi := .rfl
  data y hy := by
    apply h.point_data
    filter_upwards [hlocal,hy,h.r_pos] with i hl hy he
    have hp : 0 < s.r ^ (0.09 : ℝ) := Real.rpow_pos_of_pos he _
    have lt : ‖y - x‖ < 2 * s.r ^ (0.09 : ℝ) := hy.trans_lt (by linarith)
    filter_upwards [(continuousAt_id.sub_const x).norm.eventually (gt_mem_nhds lt)]
      with z hz using hl z hz.le

end Rich

lemma regular_of_le {c : Corr} {m n : ℕ∞ω} {x : X}
    (h : c.Regular n x) (hle : m ≤ n) : c.Regular m x :=
  h.mono fun _ h =>
    ⟨h.1, fun p hp => ⟨(h.2 p hp).1.of_le hle, (h.2 p hp).2.of_le hle⟩⟩

lemma radial_bounds {c : Corr} {x : X} {u : ℝ} (hf : c.Fiber x)
    (hu : 0 ≤ u) (hs : u ≤ 1)
    (h : ∀ p : V 3, ‖p‖ = 1 → ‖c.bwd x p - p‖ ≤ u/2) :
    (∀ p, ‖c.fwd x p - p‖ ≤ u * ‖p‖) ∧ (∀ p, ‖c.bwd x p - p‖ ≤ u * ‖p‖) := by
  have sm (p : V 3) {r : ℝ} (hr : 0 ≤ r) : c.bwd x (r • p) = r • c.bwd x p :=
    hf.left.injective (by rw [hf.right, hf.smul hr, hf.right])
  have hb (p : V 3) : ‖c.bwd x p - p‖ ≤ u/2 * ‖p‖ := by
    by_cases h0 : p = 0
    · have := sm p (le_refl (0:ℝ))
      rw [zero_smul, zero_smul] at this
      simp [h0,this]
    have hp := norm_pos_iff.mpr h0
    have hn : ‖‖p‖⁻¹ • p‖ = 1 := by rw [norm_smul, Real.norm_of_nonneg (by positivity),
        inv_mul_cancel₀ hp.ne']
    have := h _ hn
    rwa [sm _ (by positivity), ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ hp, mul_comm] at this
  refine ⟨fun p => ?_, fun p => (hb p).trans (by gcongr; linarith)⟩
  have := hb (c.fwd x p)
  rw [hf.left, norm_sub_rev] at this
  have hl : ‖c.fwd x p‖ ≤ 2 * ‖p‖ := by
    nlinarith [norm_le_norm_sub_add (c.fwd x p) p, norm_nonneg (c.fwd x p)]
  nlinarith [mul_le_mul_of_nonneg_left hl hu]

lemma Rich.point_bounds {s : Hy Scale} {m : Hy ℕ} (h : Rich s m)
    {d : Device} (hd : d.Basic)
    {g₀ g₁ : Hy Met} {D : Hy (X → ℝ)} {x : Hy X}
    (hl : Ev (LocalData s g₀ g₁ D x)) :
    Ev (PointBounds m s g₀ g₁ D (d.statCorr g₀ g₁ s D) x) := by
  have hin := h.point_input hl
  let c : Hy Corr := d.statCorr g₀ g₁ s D
  have hreg : Ev (c.Regular 2 x) :=
    (hd.reg hin).mono fun h => regular_of_le h (by decide)
  have hh : Ev (∀ k : ℕ,
      (∀ y, ‖y - x‖ ≤ 2 * s.r ^ (0.09 : ℝ) → High k g₀ g₁ D (fun _ => s.r) y) →
      c.Regular k x) := by
    refine ev_forall.mpr fun k => ev_imp.mpr fun hk => hd.high hin fun y hy => ?_
    filter_upwards [hk,hy] with i hk hy
    exact hk y (by linarith [norm_nonneg (y-x)])
  have hb : Ev (∀ p : V 3, ‖p‖ = 1 → ‖c.bwd x p - p‖ ≤ s.K⁻¹/2) := by
    refine ev_forall.mpr fun p => ev_imp.mpr fun hp => ?_
    have : ‖c.bwd x p - p‖ ≲[fund s] 1 * s.r :=
      (hd.bounds hin (p := p) (by ugrow [hp])).small.val
    ugrow [this,h.small,h.K_pos,h.K_bound]
  have he : Ev (∀ p : V 3, s.K⁻¹ ≤ ‖p‖ → ‖p‖ ≤ s.K →
      ‖fieldError g₀ g₁ c (atPhase x p)‖ ≤ s.K⁻¹ ∧
      ‖fderiv ℝ (fieldError g₀ g₁ c) (atPhase x p)‖ ≤ s.K ^ m) := by
    refine ev_forall.mpr fun p => ev_imp.mpr fun a => ev_imp.mpr fun b => ?_
    have hp : ‖p‖ ≐[fund s] 1 := by ugrow [a,b,h.K_bound,h.K_pos]
    have hq : Bounds (fund s) 16 s.r 1 (Real.sqrt s.r) g₀ g₁ c x p := hd.bounds hin hp
    refine Ev.and ?_ ?_
    · ugrow [hq.value.val,h.small,h.r_pos,h.K_bound,h.K_pos]
    · ugrow [hq.deriv.val,h.high,h.power_pos]
  filter_upwards [hreg,hh,hb,he,h.good] with i hr hh hb he hg
  obtain ⟨hf,hb⟩ := radial_bounds hr.self_of_nhds.1
    (inv_nonneg.mpr hg.K_pos.le) (inv_le_one_of_one_le₀ hg.K_gt.le) hb
  exact ⟨hr,fun {k} => hh k,hf,hb,fun a b => (he _ a b).1, fun a b => (he _ a b).2⟩

lemma Device.Basic.point {d : Device} (hd : d.Basic) :
    ∀ᶠ m in atTop, Pointwise d m := by
  refine eventually_iff_near.mpr fun m hm => ?_
  have : Ev (∀ s g₀ g₁ D x, Scale.Good s m → (m : ℝ) ≤ s.K → LocalData s g₀ g₁ D x →
      PointBounds m s g₀ g₁ D (d.statCorr g₀ g₁ s D) x) := by
    simp only [ev_forall, ev_imp]
    intro s g₀ g₁ D x hg hk hl
    exact (Rich.point_bounds ⟨hm,hk,hg⟩ hd hl)
  exact this.mono fun h => ⟨fun {_ _ _ _ _} => h _ _ _ _ _⟩

theorem pointProvider [API] : PointAPI where
  exists_order := basic.point.exists

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Geometry.Kernel.pointProvider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel
