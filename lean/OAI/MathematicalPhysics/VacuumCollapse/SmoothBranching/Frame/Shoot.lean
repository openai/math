module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Fill
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Persist
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEParam

/-!
# Shooting for periodic alignments

At an alignment, the shooting residual uses initial slot and rates
as unknowns. It has invertible derivative by the linear frame result
(on the kernel / neutral dials). It, and the shot at any finite time,
vary smoothly over plotting tests.

Here we also prove the variation result for periodic families, using
the same linearization.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Bichar
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
open scoped FastInstances.Normed
sb_fix_matrix

variable {a : ℕ} {P : ℝ}

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℝ → E} {y t : ℝ} {v : E}

private lemma swap (hf : ContDiffAt ℝ 2 (Function.uncurry f) (y, t))
    (h : HasDerivAt (fun z => deriv (f z) t) v y) :
    HasDerivAt (fun u => deriv (fun z => f z u) y) v t := by
  have hd := cdDiff (hf.fderiv_right le_rfl)
  have h₁ := (along hd ((hasDerivAt_id' y).prodMk (hasDerivAt_const y t)) rfl).clm_apply
    (hasDerivAt_const y (0, 1))
  have h₂ := (along hd ((hasDerivAt_const t y).prodMk (hasDerivAt_id' t)) rfl).clm_apply
    (hasDerivAt_const t (1, 0))
  rw [map_zero, add_zero] at h₁ h₂
  have he : ∀ᶠ z in 𝓝 (y,t), DifferentiableAt ℝ (Function.uncurry f) z :=
    (hf.eventually (by simp)).mono fun _ hz => hz.differentiableAt (by decide)
  have hv : v = fderiv ℝ (fderiv ℝ (Function.uncurry f)) (y,t) (1,0) (0,1) := by
    refine h.unique (h₁.congr_of_eventuallyEq ?_)
    filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually he] with z hz
    exact (along hz ((hasDerivAt_const t z).prodMk (hasDerivAt_id' t)) rfl).deriv
  rw [hv, hf.isSymmSndFDerivAt (by simp)]
  refine h₂.congr_of_eventuallyEq ?_
  filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually he] with u hu
  exact (along hu ((hasDerivAt_id' y).prodMk (hasDerivAt_const y u)) rfl).deriv

end

lemma variation_deriv {g : ℝ → Met} {r : ℝ → Rates} {s : ℝ → ℝ → Slot a}
    {t y : ℝ} {k : Met} {d : Rates} (ha : 1 ≤ a) (h : Good (g y) t (s y t))
    (he : ∀ᶠ z in 𝓝 y, HasDerivAt (s z) (field (g z) (r z) t (s z t)) t)
    (hs : ContDiffAt ℝ 2 (fun p => s p.1 p.2) (y, t))
    (hg : ContDiffAt ℝ (a + 1 : ℕ) (fun p => g p.1 p.2) (y, (s y t).pt t))
    (hk : ∀ᶠ p in 𝓝 ((s y t).pt t), HasDerivAt (fun z => g z p) (k p) y)
    (hd : HasDerivAt r d y) :
    HasDerivAt (fun u => deriv (fun z => s z u) y)
      (lin (g y) (r y) t (s y t) k d (deriv (fun z => s z t) y)) t := by
  have hw : DifferentiableAt ℝ (fun z => s z t) y :=
    (hs.comp (f := fun z => (z, t)) y (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
      (by decide)
  exact swap hs ((path_deriv (s := fun z => s z t) ha h hg hk hw.hasDerivAt hd).congr_of_eventuallyEq
    (he.mono fun _ hz => hz.deriv))

section

variable {g : Met} {r : Rates} {s : ℝ → Slot a}

lemma Aligned.kernel (h : Aligned P g r s) {d : Rates} {w : ℝ → Slot a}
    (hw : ∀ t, HasDerivAt w (lin g r t (s t) 0 d (w t)) t) (he : w P = w 0) :
    d = 0 ∧ ((w 0).norms = 0 → w = 0) := by
  obtain ⟨hd, c, rfl⟩ := h.floquet_valid.ker h hw he
  refine ⟨hd, fun hc => ?_⟩
  have hz : c = 0 := (h.ok 0).norms_dial_bijective.injective (by
    simpa [Slot.dial, Slot.lin_norms.map_zero] using hc)
  subst c
  funext t; simp [Slot.dial]

lemma Aligned.response (h : Aligned P g r s) {d : Rates} {k : Met} {w : ℝ → Slot a}
    (hk : ∀ t, ContDiffAt ℝ a k ((s t).pt t))
    (hp : Function.Periodic w P)
    (hw : ∀ t, HasDerivAt w (lin g r t (s t) k d (w t)) t) :
    Response P g r s k d w := by
  have uniq {v : ℝ → Slot a} {d' : Rates} (he : v P = v 0)
      (hv : ∀ t, HasDerivAt v (lin g r t (s t) k d' (v t)) t) :
      d' = d ∧ ((v 0).norms = (w 0).norms → v = w) := by
    have hz (t) : HasDerivAt (v - w) (lin g r t (s t) 0 (d'-d) ((v-w) t)) t := by
      have heq := (h.good t).lin_add (k := 0) h.one_le contDiffAt_const
        (hk t) r (d'-d) d ((v-w) t) (w t)
      rw [zero_add, sub_add_cancel, Pi.sub_apply, sub_add_cancel] at heq
      exact ((hv t).sub (hw t)).congr_deriv (sub_eq_iff_eq_add.mpr heq)
    have hp0 : w P = w 0 := by simpa using hp 0
    obtain ⟨hd, hu⟩ := h.kernel hz (by simp [he, hp0])
    refine ⟨sub_eq_zero.mp hd, fun hn => sub_eq_zero.mp (hu ?_)⟩
    rw [Pi.sub_apply, Slot.lin_norms.map_sub, hn, sub_self]
  exact ⟨hp, hw, fun he hv => (uniq he hv).1, fun he hv => (uniq he hv).2⟩

end

lemma response {g : ℝ → Met} {r : ℝ → Rates} {s : ℝ → ℝ → Slot a} {y : ℝ}
    {k : Met} {d : Rates}
    (ha : ∀ᶠ z in 𝓝 y, Aligned P (g z) (r z) (s z))
    (hs : ∀ t, ContDiffAt ℝ 2 (fun p => s p.1 p.2) (y, t))
    (hg : ∀ t, ContDiffAt ℝ (a + 1 : ℕ) (fun p => g p.1 p.2) (y, (s y t).pt t))
    (hk : ∀ t, ∀ᶠ p in 𝓝 ((s y t).pt t), HasDerivAt (fun z => g z p) (k p) y)
    (hd : HasDerivAt r d y) :
    Response P (g y) (r y) (s y) k d (fun t => deriv (fun z => s z t) y) := by
  have h := ha.self_of_nhds
  apply h.response
  · intro t
    have hv : Vary a (fun x => g x.1 x.2) id y k ((s y t).pt t) :=
      ⟨hg t, differentiableAt_id, hk t⟩
    exact hv.cd_velocity
  · intro t
    exact EventuallyEq.deriv_eq (ha.mono fun _ hz => hz.periodic t)
  · exact fun t => variation_deriv h.one_le (h.good t) (ha.mono fun _ hz => hz.hasDerivAt t)
      (hs t) (hg t) (hk t) hd

/-- Unknowns of the shooting problem. -/
abbrev Shot (a : ℕ) := Slot a × Rates

def arcOf (g : Met) (p : Shot a) : ℝ → Slot a :=
  (evo a g p.2).flow 0 p.1

def existsTo (g : Met) (p : Shot a) : Set ℝ :=
  (evo a g p.2).life 0 p.1

def residualOf (P : ℝ) (g : Met) (d : Rates) (p : Shot a) : Shot a :=
  (arcOf g p P - p.1, p.1.norms - d)

variable {g : Met}

lemma arcOf_zero (g : Met) (p : Shot a) : arcOf g p 0 = p.1 :=
  Evolution.flow_self ..

lemma arcOf_arc (ha : 2 ≤ a) (g : Met) (p : Shot a) :
    Arc g p.2 (existsTo g p) (arcOf g p) := arc_flow ha g p.2 0 p.1

private lemma arc_shift {r : Rates} (ha : 2 ≤ a) {s t : ℝ} {x : Slot a}
    (hg : Function.Periodic g (tx P 0))
    (hl : (evo a g r).Lives (s + P) x (t + P)) :
    (evo a g r).Lives s x t ∧
    (evo a g r).flow s x t = (evo a g r).flow (s + P) x (t + P) := by
  have ha' : 1 ≤ a := by omega
  have h := evo_good ha' g r
  have h₀ := arc_flow ha g r (s+P) x
  have hm : Monotone (· + P) := fun _ _ h => add_le_add_left h _
  have he : shift P g = g := funext hg
  have hc : (evo a g r).Sol (fun u => (evo a g r).flow (s+P) x (u+P)) (uIcc s t) := by
    intro u hu
    have hv := h.uIcc_life hl (hm.mapsTo_uIcc hu)
    have ho := h₀.good _ hv
    have hu' := ho.shifted
    have hd := (h₀.deriv _ hv).scomp u ((hasDerivAt_id' u).add_const P)
    rw [one_smul, ← ho.field_shift ha', he] at hd
    rw [he] at hu'
    exact ⟨hu', hd.hasDerivWithinAt⟩
  have hv := h.lives_of_sol isPreconnected_uIcc hc left_mem_uIcc right_mem_uIcc
  have heq := h.eq_of_sol isPreconnected_uIcc hc left_mem_uIcc right_mem_uIcc
  simp only [Evolution.flow_self] at hv heq
  exact ⟨hv, heq⟩

lemma aligned_of_root {p : Shot a} (hp : 0 < P) (hg : Function.Periodic g (tx P 0))
    (hr : p.2.Valid a) (hl : P ∈ existsTo g p) {d : Rates} (he : residualOf P g d p = 0) :
    Aligned P g p.2 (arcOf g p) ∧ (arcOf g p 0).norms = d := by
  have ha := evo_good hr.one_le g p.2
  have e : (evo a g p.2).flow 0 p.1 P = p.1 := sub_eq_zero.mp (congrArg Prod.fst he)
  have hl' : (evo a g p.2).Lives 0 p.1 P := hl
  have el (t) : (evo a g p.2).Lives P p.1 t ↔ t ∈ existsTo g p := by
    simpa only [e] using! (ha.lives_flow (u := t) hl')
  have f (t) (ht : t+P ∈ existsTo g p) :
      t ∈ existsTo g p ∧ arcOf g p (t+P) = arcOf g p t := by
    obtain ⟨hv, heq⟩ := arc_shift (r := p.2) (s := 0) (x := p.1) (t := t) hr.two_le hg
      (by rw [zero_add]; exact (el _).mpr ht)
    have hh := ha.flow_flow hl' ht
    rw [zero_add] at heq
    rw [e, ← heq] at hh
    exact ⟨hv, hh.symm⟩
  have all : ∀ t, t ∈ existsTo g p := by
    refine all_periodic hp _ (fun t => ⟨fun h => (f t h).1, fun ht => (el _).mp ?_⟩)
      (fun t ht => ha.uIcc_life hl' (Icc_subset_uIcc ht))
    have hg' : Function.Periodic g (tx (-P) 0) := by
      simpa only [← tx_neg, neg_zero] using hg.neg
    exact (arc_shift hr.two_le hg' (by rw [add_neg_cancel, add_neg_cancel_right]; exact ht)).1
  have h := arcOf_arc hr.two_le g p
  exact ⟨⟨hp, hg, hr, fun t => (f t (all _)).2,
    fun t => h.good t (all t), fun t => h.deriv t (all t)⟩,
    by rw [arcOf_zero]; exact sub_eq_zero.mp (congrArg Prod.snd he)⟩

/-! ## Convergence of shots -/

section Param

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Anchor ι) {x : E} {k : ℕ}

/-- Convenience wrapper for ode convergence with all inputs depending on the parameter. -/
lemma Anchor.run {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace E] [CompleteSpace F]
    (D : ι → E → Set (ℝ × F)) (v : ι → E → ℝ × F → F)
    {s t : ι → E → ℝ} {p : ι → E → F}
    (hk : 1 ≤ k) (hs : A.T k s x) (ht : A.T k t x) (hp : A.T k p x) :
    let Q i y := ode (D i y) (v i y)
    let q u := (x, u, (Q A.o x).flow (s A.o x) (p A.o x) u)
    (Q A.o x).Lives (s A.o x) (p A.o x) (t A.o x) →
    (∀ᶠ z in A.l ×ˢ 𝓝 x, (Q z.1 z.2).Good) →
    (∀ u ∈ uIcc (s A.o x) (t A.o x),
      (∀ᶠ z in A.l ×ˢ 𝓝 (q u), z.2.2 ∈ D z.1 z.2.1) ∧
      A.T k (fun i => Function.uncurry (v i)) (q u)) →
    A.T k (fun i y => (Q i y).flow (s i y) (p i y) (t i y)) x ∧
      ∀ᶠ z in A.l ×ˢ 𝓝 x, (Q z.1 z.2).Lives (s z.1 z.2) (p z.1 z.2) (t z.1 z.2) := by
  intro Q q hl hg h
  obtain ⟨hf, he, -⟩ := tendsCAt_flowMap_param
    (D := D A.o) (v := v A.o) (D' := D) (w := v) (a := x)
    hl (A.at_limit hg) hg (by exact_mod_cast hk : 1 ≤ (k : ℕ∞ω)) (by simp)
    (fun u hu => A.at_limit (h u hu).1) (fun u hu => (h u hu).1) (fun u hu => (h u hu).2)
  have hz := tendsCAt_id.prodMk (hs.prodMk (hp.prodMk ht))
  exact ⟨hz.andThen hf, (tendsto_fst.prodMk hz.tendsto).eventually he⟩

variable {g' : ι → E → Met} {m : ℕ}

lemma evo_local {s : Slot a} {t : ℝ} {r : ι → E → Rates}
    (ha : 1 ≤ a) (hk : k + a ≤ m) (hm : a + 2 ≤ m)
    (hg : PlotAt m A.l g' (g' A.o) (x, s.pt t))
    (hr : A.T k r x) (ho : s.OK) :
    (∀ᶠ z in A.l ×ˢ 𝓝 (x, t, s), Good (g' z.1 z.2.1) z.2.2.1 z.2.2.2) ∧
      A.T k (fun i y => field (g' i y.1) (r i y.1) y.2.1 y.2.2) (x,t,s) := by
  constructor
  · have hz : Tendsto (fun z => (z.1, z.2.1, z.2.2.2.pt z.2.2.1))
        (A.l ×ˢ 𝓝 (x,t,s)) (A.l ×ˢ 𝓝 (x,s.pt t)) :=
      tendsto_fst.prodMk ((continuousAt_fst.prodMk (Slot.cd_pt (k := 0)
        contDiffAt_snd.snd contDiffAt_snd.fst).continuousAt).tendsto.comp tendsto_snd)
    filter_upwards [hz.eventually hg.eventually_regular,
      hz.eventually (hg.tends.eventually_contDiffAt (Nat.cast_le.mpr hm)
        (by generalize a + 2 = n; simp)), tendsto_snd.snd_nhds.snd_nhds.eventually ho.eventually]
      with z h₁ h₂ h₃
    exact ⟨h₃, h₁, h₂.comp (f := fun y => (z.2.1, y)) _
      (contDiffAt_const.prodMk contDiffAt_id)⟩
  · have hz := tendsCAt_id (x := (x,t,s)) (l := A.l) (n := k)
    have hz₂ := tendsCAt_id (x := ((x,t,s), s.pt t)) (l := A.l) (n := (k+a : ℕ))
    have hg₂ := (hz₂.fst.fst.prodMk hz₂.snd).andThen (hg.tends.of_le (Nat.cast_le.mpr hk))
    have hh := TC.tc_field (x := (x,t,s))
      (gi := fun i y => g' i y.1) (g := fun y => g' A.o y.1)
      ha hz.snd.fst (hz.fst.andThen hr) hz.snd.snd hg₂ hg.regular.self_of_nhds.sliced ho
    exact hh

variable [CompleteSpace E] {p : ι → E → Shot a} {t : ι → E → ℝ}

lemma Aligned.base_arc {r : Rates} {s : ℝ → Slot a} (h : Aligned P g r s) (u : ℝ) :
    u ∈ existsTo g (s 0, r) ∧ arcOf g (s 0, r) u = s u := by
  have hs : (evo a g r).Sol s univ :=
    fun t _ => ⟨h.good t, (h.hasDerivAt t).hasDerivWithinAt⟩
  have ha := evo_good h.one_le g r
  exact ⟨ha.lives_of_sol isPreconnected_univ hs trivial trivial,
    ha.eq_of_sol isPreconnected_univ hs trivial trivial⟩

lemma shot_tends {r : Rates} {s : ℝ → Slot a}
    (h : Aligned P (g' A.o x) r s)
    (hg : ∀ u, PlotAt m A.l g' (g' A.o) (x, (s u).pt u))
    (hk : 1 ≤ k) (hm : a + max k 2 ≤ m)
    (hp : A.T k p x) (he : p A.o x = (s 0, r)) (ht : A.T k t x) :
    A.T k (fun i y => arcOf (g' i y) (p i y) (t i y)) x ∧
      ∀ᶠ z in A.l ×ˢ 𝓝 x, t z.1 z.2 ∈ existsTo (g' z.1 z.2) (p z.1 z.2) := by
  refine A.run (fun i y => {q | Good (g' i y) q.1 q.2})
    (fun i y => Function.uncurry (field (g' i y) (p i y).2))
    (s := fun _ _ => 0) hk tendsCAt_fixed ht hp.fst ?_ ?_ ?_
  · change t A.o x ∈ existsTo (g' A.o x) (p A.o x)
    rw [he]
    exact (h.base_arc _).1
  · exact .of_forall fun _ => evo_good h.one_le _ _
  · intro u _
    have hu : arcOf (g' A.o x) (p A.o x) u = s u := he ▸ (h.base_arc u).2
    have hj := evo_local A h.one_le (by omega) (by omega) (hg u) hp.snd (h.ok u)
    rw [← hu] at hj
    exact hj

end Param

namespace Aligned

variable {r : Rates} {s : ℝ → Slot a} (h : Aligned P g r s)
include h

lemma shot_cd (t : ℝ) :
    ContDiffAt ℝ 2 (fun p => arcOf g p.1 p.2) ((s 0, r), t) ∧
    ∀ᶠ p in 𝓝 ((s 0, r), t), p.2 ∈ existsTo g p.1 := by
  let A : Anchor Unit := ⟨pure (), (), le_rfl⟩
  have hz := tendsCAt_id (x := ((s 0, r), t)) (n := (2 : ℕ)) (l := A.l)
  obtain ⟨hd, hl⟩ := shot_tends (g' := fun _ _ => g) (x := ((s 0, r), t))
    (k := 2) A h (fun u => plotAt_const
      ((h.good u).cd.comp (f := Prod.snd) _ contDiffAt_snd)
      (by exact_mod_cast Nat.le_add_left 2 a)
      ((continuousAt_snd.eventually (h.good u).reg.eventually).mono fun _ hh => hh.sliced))
    (by decide) le_rfl hz.fst rfl hz.snd
  exact ⟨by simpa using hd.contDiffAt, A.at_limit hl⟩

lemma shot_zero : residualOf P g (s 0).norms (s 0, r) = 0 := by
  simp [residualOf, (h.base_arc P).2, h.zeroP]

lemma residual_diff (d : Rates) :
    DifferentiableAt ℝ (residualOf P g d) (s 0, r) := by
  refine cdDiff ((?_ : ContDiffAt ℝ 2 (residualOf P g d) (s 0, r)).of_le (by decide))
  exact ((((h.shot_cd P).1.comp (s 0, r) (f := fun z => (z,P)) (contDiffAt_id.prodMk contDiffAt_const)).sub
    contDiffAt_fst).prodMk ((Slot.contDiff_norms.contDiffAt.comp _ contDiffAt_fst).sub contDiffAt_const))

lemma invertible (d : Rates) :
    (fderiv ℝ (residualOf P g d) (s 0, r)).IsInvertible := by
  apply invertible_endo
  intro v hv
  let p := line (s 0, r) v
  have hp := hd_line (s 0, r) v
  have hp₀ : p 0 = (s 0, r) := line_zero _ _
  let b z := arcOf g (p z)
  have hb (t) : b 0 t = s t := by unfold b; rw [hp₀]; exact (h.base_arc _).2
  let w t := deriv (fun z => b z t) 0
  have hs (t) : ContDiffAt ℝ 2 (fun y => b y.1 y.2) (0, t) :=
    ((show ContDiffAt ℝ 2 (fun q => arcOf g q.1 q.2) (p 0, t) from
      hp₀ ▸ (h.shot_cd t).1).comp (0,t) (f := fun y => (p y.1, y.2))
      (((cd_line _ _).contDiffAt.comp (0,t) (f := Prod.fst) contDiffAt_fst).prodMk contDiffAt_snd))
  have hw (t) : HasDerivAt (fun z => b z t) (w t) 0 :=
    (((hs t).comp 0 (f := fun z => (z,t)) (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
      (by decide)).hasDerivAt
  have hw₀ : w 0 = v.1 := (hw 0).unique (HasDerivAt.congr_of_eventuallyEq hp.fst
    (.of_forall fun _ => arcOf_zero ..))
  have hw' (t) : HasDerivAt w (lin g r t (s t) 0 v.2 (w t)) t := by
    have hc : Tendsto (fun z => (p z, t)) (𝓝 0) (𝓝 ((s 0, r), t)) :=
      (show Tendsto p (𝓝 0) (𝓝 (s 0, r)) from hp₀ ▸ hp.continuousAt).prodMk_nhds tendsto_const_nhds
    have hg : Good g t (b 0 t) := by rw [hb]; exact h.good t
    have hh := variation_deriv (g := fun _ => g) (r := fun z => (p z).2) (k := 0)
      h.one_le hg
      ((hc.eventually (h.shot_cd t).2).mono fun z hz =>
        (arcOf_arc h.valid.two_le g (p z)).deriv t hz)
      (hs t) (hg.cd1.comp (f := Prod.snd) _ contDiffAt_snd) (.of_forall fun _ =>
        hasDerivAt_const ..) (d := v.2) hp.snd
    rw [hp₀, hb] at hh
    exact hh
  have h₁ : HasDerivAt (fun z => residualOf P g d (p z)) (w P - v.1, v.1.norms) 0 :=
    ((hw P).sub hp.fst).prodMk ((lin_hasDerivAt Slot.lin_norms hp.fst).sub_const d)
  have h₂ := along (h.residual_diff d) hp hp₀
  have he := (h₁.unique h₂).trans hv
  rw [← hw₀] at he
  obtain ⟨hz, hu⟩ := h.kernel hw' (sub_eq_zero.mp (congrArg Prod.fst he))
  exact Prod.ext (hw₀ ▸ congrFun (hu (congrArg Prod.snd he)) 0) hz

end Aligned

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame
