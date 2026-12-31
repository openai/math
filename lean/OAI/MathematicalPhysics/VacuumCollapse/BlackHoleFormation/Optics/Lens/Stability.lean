module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Lens.View
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Lens.API
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# A criterion for stable births

We give a sufficient condition on templates to have transitions of the
desired type, including their persistence in perturbations: every middle
state (neither Clear nor Gap) should be Single with a local certificate
of birth.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Lens

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Set Topology Function
open scoped ContDiff

open SmoothBranching SmoothBranching.Extensions

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

section

/-!
## Local to global logic for crossings
-/

variable {ι : Type} {l : Filter ι} {b : ℝ}
variable {a c : ℝ} {F : ℝ → Lens}

def Middle (L : Lens) : Prop := ¬ L.Clear ∧ ¬ L.Gap

lemma Middle.singular {L : Lens} (m : L.Middle) (d : L.Sound) (g : L.Single) :
    ∃ z, L.Singular z := by
  by_contra! reg
  exact m.1 ⟨g, fun y z w => d.hit y z w ▸ not_not.mp (reg z)⟩

structure Approach (l : Filter ι) (R : ι → Lens) (L : Lens) : Prop where
  near : Near l R L
  sound : ∀ᶠ i in l, (R i).Sound

structure Last (F : ℝ → Lens) (a b c : ℝ) : Prop where
  mem : b ∈ Ioo a c
  middle : (F b).Middle
  gap : ∀ w ∈ Ioc b c, (F w).Gap

lemma PathOn.approach (p : PathOn F a c) (hb : b ∈ Icc a c) :
    Approach (𝓝[Icc a c] b) F (F b) :=
  ⟨(p.near b hb).mono nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall p.sound⟩

lemma at_right_mem (ab : a ≤ b) (bc : b < c) :
    ∀ᶠ w in 𝓝[>] b, w ∈ Icc a c := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ge_mem_nhds bc)]
    with w low up
  exact ⟨ab.trans (le_of_lt low), up⟩

lemma PathOn.last (p : PathOn F a c) (ac : a < c) (lft : (F a).Clear) (rgt : (F c).Gap) :
    ∃ b, Last F a b c := by
  let S := {w ∈ Icc a c | ¬ (F w).Gap}
  have ne : S.Nonempty :=
    ⟨a, ⟨le_rfl, ac.le⟩, fun e => e.not_single lft.1⟩
  have cp : IsCompact S := by
    refine isCompact_Icc.of_isClosed_subset ?_ (fun _ hw => hw.1)
    rw [isClosed_iff_frequently]
    intro w hw
    have m := isClosed_iff_frequently.mp isClosed_Icc w (hw.mono fun _ h => h.1)
    have app := p.approach m
    refine ⟨m, fun e => hw ?_⟩
    exact (eventually_nhdsWithin_iff.mp
      (app.near.gap app.sound (p.sound w m) e)).mono fun _ h h' => h'.2 (h h'.1)
  obtain ⟨b, ⟨m, nb⟩, mx⟩ := cp.exists_isMaxOn ne continuousOn_id
  have bc := m.2.lt_of_ne (by rintro rfl; exact nb rgt)
  have after : ∀ w ∈ Ioc b c, (F w).Gap := by
    intro w h
    by_contra e
    exact h.1.not_ge (mx (show w ∈ S from ⟨⟨m.1.trans h.1.le, h.2⟩, e⟩))
  have nc : ¬ (F b).Clear := by
    intro e
    have app := p.approach m
    have cl := eventually_nhdsWithin_iff.mp (app.near.clear app.sound (p.sound b m) e)
    obtain ⟨w, ⟨mw, cw⟩, bw⟩ := (((at_right_mem m.1 bc).and
      (cl.filter_mono nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
    exact (after w ⟨bw, mw.2⟩).not_single (cw mw).1
  have ab := m.1.lt_of_ne (by rintro rfl; exact nc lft)
  exact ⟨b, ⟨ab, bc⟩, ⟨nc, nb⟩, after⟩

lemma Crossing.threshold {G : ι → ℝ → Lens} {B : ι → ℝ}
    (d : ∀ w ∈ Ioo a c, (F w).Sound)
    (g : ∀ w ∈ Ioo a c, ∀ᶠ i in l, (G i w).Sound)
    (n : ∀ w ∈ Ioo a c, Near l (fun i => G i w) (F w))
    (h : Crossing F a b c) (q : ∀ᶠ i in l, Crossing (G i) a (B i) c) :
    Tendsto B l (𝓝 b) := by
  apply tendsto_order.2
  constructor
  · intro x hx
    obtain ⟨w, m, lt⟩ := exists_between (max_lt h.left hx)
    obtain ⟨aw, xw⟩ := max_lt_iff.mp m
    have mw : w ∈ Ioo a c := ⟨aw, lt.trans h.right⟩
    filter_upwards [q, (n w mw).clear (g w mw) (d w mw) (h.clear w ⟨aw.le, lt⟩)] with i qi cl
    by_contra! e
    exact (qi.gap w ⟨e.trans_lt xw, mw.2.le⟩).not_single cl.1
  · intro x hx
    obtain ⟨w, lt, m⟩ := exists_between (lt_min h.right hx)
    obtain ⟨wc, wx⟩ := lt_min_iff.mp m
    have mw : w ∈ Ioo a c := ⟨h.left.trans lt, wc⟩
    filter_upwards [q, (n w mw).gap (g w mw) (d w mw) (h.gap w ⟨lt, wc.le⟩)] with i qi gap
    by_contra! e
    exact gap.not_single (qi.clear w ⟨mw.1.le, wx.trans_le e⟩).1

/-! ### Capture criterion for stability

A crossing persists if at its birth:
* There's a score (system of three scalar equations, variables amplitude and
  source angle); it's smooth in the amplitude, source angle and arrival angle jets;
  and there's a transverse zero.
* In sufficiently close lenses with nearby amplitude: any middle state is Single,
  with every singular source captured by a nearby zero.

Indeed, for good enough approximants, there can be at most one such zero.
Since far from birth Clear/Gap persist, this unique middle singularity carries
the transition from Clear to Gap.
-/

def Score.Capture (D : Score) (U : Set (ℝ × Plane)) (b : ℝ) (L : Lens) :=
  L.Middle → L.Single ∧ ∀ z, L.Singular z →
    ∃ x, (b, x) ∈ U ∧ (chart D.s).symm x = z ∧ L.Winner D.s D.t x ∧ D.val b L x = 0

lemma PathOn.mono {u v} (p : PathOn F a c) (sub : Icc u v ⊆ Icc a c) : PathOn F u v :=
  ⟨fun _ m => p.sound _ (sub m), fun _ m => p.near _ (sub m)⟩

lemma PathOn.crossing (p : PathOn F a c) (ac : a < c) (lft : (F a).Clear) (rgt : (F c).Gap)
    {D : Score} {U : Set (ℝ × Plane)}
    (cap : ∀ w ∈ Icc a c, D.Capture U w (F w))
    (inj : InjOn (D.eval F) U)
    (smooth : ∀ z ∈ U, ContDiffAt ℝ 1 D.d (D.arg z.1 (F z.1) z.2) ∧
      (fderiv ℝ (D.eval F) z).IsInvertible) :
    ∃ b, Crossing F a b c ∧ ∃ x, D.Mark F b x := by
  obtain ⟨b, last⟩ := p.last ac lft rgt
  have m := Ioo_subset_Icc_self last.mem
  obtain ⟨sg, capture⟩ := cap b m last.middle
  obtain ⟨z, sing⟩ := last.middle.singular (p.sound _ m) sg
  obtain ⟨x, mem, rfl, win, hx⟩ := capture z sing
  have only : ∀ w ∈ Icc a c, (F w).Middle → w = b := by
    intro w mw mid
    obtain ⟨sg, cp⟩ := cap w mw mid
    obtain ⟨_, s⟩ := mid.singular (p.sound _ mw) sg
    obtain ⟨y, my, _, _, hy⟩ := cp _ s
    exact congrArg Prod.fst (inj my mem (hy.trans hx.symm))
  obtain ⟨cd, inv⟩ := smooth _ mem
  refine ⟨b, ⟨last.mem.1, last.mem.2, ?_, sg, ⟨_, sing, ?_⟩, last.gap⟩, x, sing, win, hx, cd, inv⟩
  · intro w hw
    by_contra nc
    have lt : a < w := hw.1.lt_of_ne (by rintro rfl; exact nc lft)
    have sub : Icc a w ⊆ Icc a c := Icc_subset_Icc_right (hw.2.le.trans m.2)
    by_cases g : (F w).Gap
    · obtain ⟨r, lr⟩ := (p.mono sub).last lt lft g
      exact (lr.mem.2.trans hw.2).ne (only _ (sub (Ioo_subset_Icc_self lr.mem)) lr.middle)
    · exact hw.2.ne (only _ (sub ⟨lt.le, le_rfl⟩) ⟨nc, g⟩)
  · intro z s; obtain ⟨y, my, rfl, _, hy⟩ := capture _ s
    exact congrArg (chart D.s).symm (congrArg Prod.snd (inj my mem (hy.trans hx.symm)))

lemma Crossing.stable (h : Crossing F a b c) (p : PathOn F a c)
    {D : Score} {x : Plane} (win : (F b).Winner D.s D.t x)
    (cd : ContDiffAt ℝ 1 D.d (D.arg b (F b) x))
    (inv : (fderiv ℝ (D.eval F) (b, x)).IsInvertible)
    (cap : ∀ {κ : Type} {l : Filter κ} {R : κ → Lens} {r : κ → ℝ},
      Approach l R (F b) → Tendsto r l (𝓝 b) →
      ∀ U ∈ 𝓝 (b, x), ∀ᶠ i in l, D.Capture U (r i) (R i)) :
    StableCrossing F a b c := by
  refine ⟨h, ?_⟩
  intro ι l G path conv jet
  have arg := tendsCAt_id.prodMk (jet _ _ _ win)
  have val : TendsCAt 1 l (fun i => D.eval (G i)) (D.eval F) (b, x) :=
    arg.andThen cd.tendsCAt
  obtain ⟨U, mU, inj⟩ := val.eventually_injOn le_rfl inv
  obtain ⟨I, mI, V, mV, smooth⟩ := mem_prod_iff.mp
    ((arg.tendsto.eventually (cd.eventually (by decide))).and
      (val.eventually_invertible le_rfl inv))
  have cp : ∀ᶠ i in l, ∀ w ∈ Icc a c, D.Capture (U ∩ V) w (G i w) := by
    refine ev_all_ultra fun u hu r => Ultrafilter.eventually_imp.mpr fun mr => ?_
    obtain ⟨w, mw, tr⟩ := compact_lim isCompact_Icc mr
    have n := (conv w mw).reindex ((tendsto_id.mono_left hu).prodMk tr)
    have d : ∀ᶠ i in u, (G i (r i)).Sound := by
      filter_upwards [path.filter_mono hu, mr] with i hi m using hi.sound _ m
    rcases lt_trichotomy w b with lt | rfl | gt
    · exact (n.clear d (p.sound w mw) (h.clear _ ⟨mw.1, lt⟩)).mono
        fun _ cl mid => False.elim (mid.1 cl)
    · exact cap ⟨n, d⟩ tr _ (inter_mem mU mV)
    · exact (n.gap d (p.sound w mw) (h.gap _ ⟨gt, mw.2⟩)).mono
        fun _ gap mid => False.elim (mid.2 gap)
  have ac := h.left.trans h.right
  have ma : a ∈ Icc a c := ⟨le_rfl, ac.le⟩
  have mc : c ∈ Icc a c := ⟨ac.le, le_rfl⟩
  have n {w} mw := (conv w mw).reindex (tendsto_id.prodMk tendsto_const_nhds)
  have d {w} mw := path.mono fun _ s => s.sound w mw
  refine ⟨D, ?_⟩
  filter_upwards [cp, inj, mI, path,
    (n ma).clear (d ma) (p.sound _ ma) (h.clear _ ⟨le_rfl, h.left⟩),
    (n mc).gap (d mc) (p.sound _ mc) (h.gap _ ⟨h.right, le_rfl⟩)]
    with i cap inj mi path cl gap
  exact path.crossing ac cl gap cap (inj.mono inter_subset_left)
    (fun z m => @smooth (i, z) ⟨mi, m.2⟩)

end

/-!
## A score in source coordinates

Compute the phase triple from jets of X and pitch. The phase itself is
the ratio test from the mixed-coordinate calculation. For its gradient
(in mixed coordinates), differentiate the ratio formula.
-/

section
namespace View

def pair (z : Jet × Jet) : MatPair := (z.1.1, z.2.1)

def score (j : Fin 2) (z : Jet × Jet) : ℝ × Plane :=
  (ratio j (pair z), fun k =>
    let u := (spliced j (pair z)).inverse (axis k)
    fderiv ℝ (ratio j) (pair z) (z.1.2 u, z.2.2 u))

variable {s t : Bool} {j : Fin 2} {L : Lens} {v : View L s t j} {q : Plane}

lemma score_cd (z) (h : (spliced j (pair z)).IsInvertible) :
    ContDiffAt ℝ 1 (score j) z := by
  have p : ContDiffAt ℝ 1 pair z := contDiffAt_fst.fst.prodMk contDiffAt_snd.fst
  have dr : ContDiffAt ℝ 1 (fderiv ℝ (ratio j)) (pair z) :=
    (ratio_smooth _ h 2).fderiv_right (by decide)
  refine ((ratio_smooth _ h 1).comp z p).prodMk (contDiffAt_pi.mpr fun k => ?_)
  have u := ((matrix_inv _ h 1).comp z p).clm_apply (contDiffAt_const (c := axis k))
  exact (dr.comp z p).clm_apply ((contDiffAt_fst.snd.clm_apply u).prodMk
    (contDiffAt_snd.snd.clm_apply u))

lemma score_eq (h : ∀ᶠ r in 𝓝 q, v.Here r) :
    v.triple q = score j (L.J s t (v.back q), jet v.pitch (v.back q)) := by
  have a := h.self_of_nhds
  have inv := a.mix_deriv ▸ a.inv
  have d := ((a.X.fderiv_right (m := 1) (by decide)).differentiableAt
    (by decide)).hasFDerivAt.prodMk
    ((a.pitch.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)).hasFDerivAt
  have dt := ((ratio_smooth _ inv 1).differentiableAt (by decide)).hasFDerivAt.comp _ d
  have e : v.phase =ᶠ[𝓝 q] v.test ∘ v.back := h.mono fun _ ha => ha.phase_test
  have dp := (dt.comp q (a.back.differentiableAt (by decide)).hasFDerivAt).congr_of_eventuallyEq e
  refine Prod.ext a.phase_test (funext fun k => ?_)
  have eq := a.inv.inverse_apply_eq.mpr (a.jac (axis k)).symm
  rw [a.mix_deriv] at eq
  change fderiv ℝ v.phase q (axis k) = _
  rw [dp.fderiv, ContinuousLinearMap.comp_apply, ← eq]
  rfl

end View
end

/-!
## A certificate for a stable birth

At a middle state with just one possible singularity, we ask for mixed
coordinates in which
* the phase (vertical derivative) vanishes with gradient zero;
* phase and gradient together cut out an isolated event, transversely;
* the vertical second derivative of phase is nonzero.
-/

variable {s t : Bool} {j : Fin 2} {q : Plane}
variable {F : ℝ → Lens} {b : ℝ} {v : (w : ℝ) → View (F w) s t j}

/-- Mixed-coordinate certificate for a stepped transition. -/
structure Certificate (v : (w : ℝ) → View (F w) s t j) (b : ℝ) (q : Plane) : Prop where
  sound : (F b).Sound
  single : (F b).Single
  zero : (v b).phase q = 0
  rest : ∀ z, z ≠ (v b).edge q → (F b).Regular ((F b).hit z) z
  bend : (v b).bend q ≠ 0
  here : ∀ᶠ z in 𝓝 (b, q), (v z.1).Here z.2
  X : ContDiffAt ℝ 3 (uncurry fun w => (F w).X s t) (b, (v b).back q)
  pitch : ContDiffAt ℝ 3 (uncurry fun w => (v w).pitch) (b, (v b).back q)
  left : ∀ᶠ z in 𝓝 (b, (v b).back q), (v z.1).back ((v z.1).mix z.2) = z.2
  cd : ContDiffAt ℝ 1 (fun z => (v z.1).triple z.2) (b, q)
  transverse : (fderiv ℝ (fun z => (v z.1).triple z.2) (b, q)).IsInvertible

namespace Certificate

/-- If the triple is transverse and its scalar coordinate g has one
weak sign with a zero at amplitude b, that coordinate doesn't vanish
at all for amplitude on one side. -/
private lemma side {f : ℝ × Plane → ℝ × Plane}
    (cd : ContDiffAt ℝ 1 f (b, q)) (h : (fderiv ℝ f (b, q)).IsInvertible)
    (z : (f (b,q)).1 = 0)
    (sg : (∀ᶠ r in 𝓝 q, 0 ≤ (f (b,r)).1) ∨ ∀ᶠ r in 𝓝 q, (f (b,r)).1 ≤ 0) :
    (∀ᶠ p in 𝓝[<] b ×ˢ 𝓝 q, (f p).1 ≠ 0) ∨ (∀ᶠ p in 𝓝[>] b ×ˢ 𝓝 q, (f p).1 ≠ 0) := by
  let D p := fderiv ℝ f p
  let k := (D (b,q) (1,0)).1
  have ne : k ≠ 0 := by
    have crit : fderiv ℝ (fun r => (f (b,r)).1) q = 0 := by
      rcases sg with s|s
      · exact IsLocalMin.fderiv_eq_zero (s.mono fun _ e => z.trans_le e)
      · exact IsLocalMax.fderiv_eq_zero (s.mono fun _ e => e.trans_eq z.symm)
    obtain ⟨⟨v,r⟩, e : D (b,q) _ = _⟩ := h.surjective (1, 0)
    have sl := (cd.differentiableAt (by decide)).hasFDerivAt.fst.comp _ (hasFDerivAt_prodMk_right b q)
    have n : (D (b,q) (0, r)).1 = 0 := DFunLike.congr_fun (sl.fderiv.symm.trans crit) r
    have one : v * k + 0 = 1 := by
      rw [show (v,r) = v • (1,0) + ((0,r) : ℝ × Plane) by ext <;> simp, map_add, map_smul] at e
      rw [← n]; exact congrArg Prod.fst e
    exact right_ne_zero_of_mul ((add_zero _).symm.trans one ▸ one_ne_zero)
  have cont := ((cd.continuousAt_fderiv (by decide)).clm_apply
    (continuousAt_const (y := (1,0)))).fst
  have pos := (tendsto_const_nhds.mul cont).eventually (lt_mem_nhds (mul_self_pos.mpr ne))
  obtain ⟨A, mA, B, mB, hp⟩ := mem_nhds_prod_iff.mp ((cd.eventually (by decide)).and pos)
  obtain ⟨u, v, m, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp mA
  have mono {r} (mr : r ∈ B) : StrictMonoOn (fun w => k * (f (w,r)).1) (Ioo u v) := by
    have df (w) (mw : w ∈ Ioo u v) :=
      (((@hp (w,r) ⟨sub mw, mr⟩).1.differentiableAt (by decide)).hasFDerivAt.fst.comp_hasDerivAt w
        ((hasDerivAt_id' w).prodMk (hasDerivAt_const w r))).const_mul k
    refine strictMonoOn_of_deriv_pos (convex_Ioo ..)
      (fun w mw => (df w mw).continuousAt.continuousWithinAt) (fun w mw => ?_)
    exact (@hp (w,r) ⟨sub (interior_subset mw), mr⟩).2.trans_eq
      (df w (interior_subset mw)).deriv.symm
  have sg' : (∀ᶠ r in 𝓝 q, 0 ≤ k * (f (b,r)).1) ∨ (∀ᶠ r in 𝓝 q, k * (f (b,r)).1 ≤ 0) := by
    rcases le_total 0 k with a|a <;> rcases sg with s|s
    · exact .inl (s.mono fun _ => mul_nonneg a)
    · exact .inr (s.mono fun _ => mul_nonpos_of_nonneg_of_nonpos a)
    · exact .inr (s.mono fun _ => mul_nonpos_of_nonpos_of_nonneg a)
    · exact .inl (s.mono fun _ => mul_nonneg_of_nonpos_of_nonpos a)
  have nb := isOpen_Ioo.mem_nhds m
  rcases sg' with s|s
  · right
    filter_upwards [tendsto_fst.eventually (mem_nhdsWithin_of_mem_nhds nb),
      tendsto_fst.eventually self_mem_nhdsWithin, tendsto_snd.eventually (s.and mB)]
      with p mw lt r
    exact right_ne_zero_of_mul (r.1.trans_lt (mono r.2 m mw lt)).ne'
  · left
    filter_upwards [tendsto_fst.eventually (mem_nhdsWithin_of_mem_nhds nb),
      tendsto_fst.eventually self_mem_nhdsWithin, tendsto_snd.eventually (s.and mB)]
      with p mw lt r
    exact right_ne_zero_of_mul ((mono r.2 mw m lt).trans_le r.1).ne

variable (h : Certificate v b q)
include h

lemma here0 : (v b).Here q := h.here.self_of_nhds

lemma mix : ContDiffAt ℝ 3 (fun z => (v z.1).mix z.2) (b, (v b).back q) :=
  (splice {j}).contDiff.comp_contDiffAt _ (h.X.prodMk h.pitch)

/-- Uniform phase nonvanishing gives local injectivity and regularity. -/
lemma clean {l} (le : l ≤ 𝓝 b)
    (ne : ∀ᶠ p in l ×ˢ 𝓝 q, (v p.1).phase p.2 ≠ 0) :
    Clean l F (F b) ((v b).edge q) := by
  refine ⟨s, t, chart_mem s ((v b).back q), h.here0.target, ?_⟩
  rw [View.edge, chart_right]
  have ub (x : Plane) : l ×ˢ 𝓝 x ≤ 𝓝 (b, x) := by
    rw [nhds_prod_eq]; exact prod_mono le le_rfl
  have mix := h.mix.continuousAt.tendsto.mono_left (ub _)
  rw [h.here0.center] at mix
  have left := h.left.filter_mono (ub _)
  have good := (h.here.filter_mono (ub q)).and ne
  constructor
  · filter_upwards [(tendsto_fst.prodMk mix).eventually good, left] with z g le
    have i := g.1.inj_of_ne g.2
    rwa [le] at i
  · obtain ⟨A, mA, B, mB, sub⟩ := mem_prod_iff.mp good
    obtain ⟨r, pos, ball⟩ := Metric.mem_nhds_iff.mp mB
    have inball := (mix.eventually (Metric.ball_mem_nhds q pos)).and left
    rw [nhds_prod_eq]
    filter_upwards [tendsto_fst.eventually mA,
      (tendsto_id.prodMap tendsto_fst).eventually inball,
      (tendsto_id.prodMap tendsto_snd).eventually inball] with ⟨i, x, y⟩ mi mx my
    dsimp only [Prod.map, id_eq] at mx my ⊢
    have here : ∀ r' ∈ Metric.ball q r, (v i).Here r' :=
      fun z m => (@sub (i, z) ⟨mi, ball m⟩).1
    have pn : ∀ r' ∈ Metric.ball q r, (v i).phase r' ≠ 0 :=
      fun z m => (@sub (i, z) ⟨mi, ball m⟩).2
    rw [← mx.2, ← my.2]
    exact fun e => congrArg _ (View.inj_of_phase here (convex_ball ..) pn mx.1 my.1 e)

lemma crossing {u c} (p : PathOn F u c) (last : Last F u b c) :
    ∃ a ∈ Ioo u c, Crossing F a b c := by
  have cl {l} (le : l ≤ 𝓝 b) (ne : ∀ᶠ z in l ×ˢ 𝓝 q, (v z.1).phase z.2 ≠ 0) :
      ∀ᶠ w in l, (F w).Clear := by
    have n := (p.near _ (Ioo_subset_Icc_self last.mem)).mono le
    have nb := le (Icc_mem_nhds last.mem.1 last.mem.2)
    refine n.clear_of_clean (Eventually.mono nb p.sound) h.sound h.single fun z => ?_
    by_cases e : z = (v b).edge q
    · rw [e]; exact h.clean le ne
    · exact n.clean (h.sound.all_winners h.single z) (h.rest z e)
  have sg : (∀ᶠ r in 𝓝 q, 0 ≤ (v b).phase r) ∨ (∀ᶠ r in 𝓝 q, (v b).phase r ≤ 0) := by
    have ev : ∀ᶠ r in 𝓝 q, (v b).Here r :=
      (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually h.here
    obtain ⟨r, pos, ball⟩ := Metric.mem_nhds_iff.mp ev
    have vi := View.vertInj (fun _ m => ball m) h.sound h.single
    have nb := Metric.ball_mem_nhds q pos
    exact (vi.sign (convex_ball ..) Metric.isOpen_ball
      (fun _ m => (ball m).shape.differentiableAt (by decide))).imp
      (Eventually.mono nb) (Eventually.mono nb)
  rcases side h.cd h.transverse h.zero sg with ne|ne
  · have m : ∀ᶠ w in 𝓝[<] b, w ∈ Ioo u c :=
      mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds last.mem)
    obtain ⟨a, ab, e⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp
      (m.and (cl nhdsWithin_le_nhds ne))
    refine ⟨a, (e ⟨le_rfl, ab⟩).1, ab, last.mem.2, fun _ m => (e m).2, h.single, ?_, last.gap⟩
    obtain ⟨z, hz⟩ := last.middle.singular h.sound h.single
    have eq {y} (hy : (F b).Singular y) := not_not.mp (mt (h.rest y) hy)
    exact ⟨z, hz, fun _ y => (eq y).trans (eq hz).symm⟩
  · obtain ⟨w, cw, m⟩ := ((cl nhdsWithin_le_nhds ne).and
      (Ioc_mem_nhdsGT last.mem.2)).exists
    exact False.elim ((last.gap w m).not_single cw.1)

/-- Use the template pitch for all perturbations. -/
def score (v : (w : ℝ) → View (F w) s t j) : Score :=
  ⟨s, t, fun z => View.score j (z.2, jet (v z.1.1).pitch z.1.2)⟩

lemma winner : (F b).Winner s t ((v b).back q) :=
  ⟨_, h.here0.target, h.sound.all_winners h.single ((v b).edge q)⟩

lemma smooth : ContDiffAt ℝ 1 (score v).d ((score v).arg b (F b) ((v b).back q)) := by
  have d := (h.pitch.tendsCAt (l := pure ())).fderiv2 (m := 2) (by decide)
  have dd := d.fderiv2 (m := 1) (by decide)
  have jet : ContDiffAt ℝ 1 (fun z => jet (v z.1).pitch z.2) (b, (v b).back q) :=
    (d.contDiffAt.of_le (by decide)).prodMk dd.contDiffAt
  have inv := h.here0.mix_deriv ▸ h.here0.inv
  let z := (score v).arg b (F b) ((v b).back q)
  have jet' := jet.comp (f := Prod.fst) z contDiffAt_fst
  refine ContDiffAt.comp (g := View.score j) z ?_ (contDiffAt_snd.prodMk jet')
  exact View.score_cd _ inv

lemma transverse_score :
    (fderiv ℝ ((score v).eval F) (b, (v b).back q)).IsInvertible := by
  let x := (v b).back q
  let f (z : ℝ × Plane) := (z.1, (v z.1).mix z.2)
  have m := (h.mix.differentiableAt (by decide)).hasFDerivAt
  have d : HasFDerivAt f _ (b, x) := hasFDerivAt_fst.prodMk m
  have e : f (b, x) = (b, q) := Prod.ext rfl h.here0.center
  let g (z : ℝ × Plane) := (v z.1).triple z.2
  have eq : (score v).eval F =ᶠ[𝓝 (b, x)] g ∘ f := by
    have t := d.continuousAt.tendsto
    rw [e] at t
    filter_upwards [t.eventually h.here.eventually_nhds, h.left] with z here left
    have here' : ∀ᶠ r in 𝓝 ((v z.1).mix z.2), (v z.1).Here r :=
      (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually here
    change _ = (v z.1).triple ((v z.1).mix z.2)
    rw [View.score_eq here', left]; rfl
  have dg : DifferentiableAt ℝ g (f (b, x)) := e.symm ▸ h.cd.differentiableAt (by decide)
  rw [eq.fderiv_eq, (dg.hasFDerivAt.comp _ d).fderiv, e]
  refine h.transverse.comp (inv_of_inj ((injective_iff_map_eq_zero _).mpr ?_))
  rintro ⟨w, r⟩ ker
  obtain rfl : w = 0 := congrArg Prod.fst ker
  refine Prod.ext rfl (h.here0.inv.injective ?_)
  have mix : fderiv ℝ (v b).mix x = _ := (m.comp x (hasFDerivAt_prodMk_right b x)).fderiv
  rw [mix, Prod.snd_zero, map_zero]
  exact congrArg Prod.snd ker

variable {ι : Type} {l : Filter ι} {R : ι → Lens} {r : ι → ℝ}
  {U : Set (ℝ × Plane)}

/-- Under perturbation, use mixed charts again, with pitch from the template.
By convergence with three derivatives we can cover every singularity, in a chart
where the bend is nonzero (preventing accumulation in fibers). -/
lemma cover (a : Approach l R (F b)) (tr : Tendsto r l (𝓝 b))
    (hu : U ∈ 𝓝 (b, (v b).back q)) :
    ∀ᶠ i in l, ∀ z, (R i).Singular z →
      ∃ w : View (R i) s t j, ∃ y, z = w.edge y ∧
        (∀ᶠ z in 𝓝 y, w.Here z) ∧ w.bend y ≠ 0 ∧ (r i, w.back y) ∈ U ∧
        w.pitch = (v (r i)).pitch := by
  let P (i) := (v (r i)).pitch
  have p : TendsCAt 3 l P (v b).pitch ((v b).back q) :=
    ((tendsCAt_const tr).prodMk tendsCAt_id).andThen h.pitch.tendsCAt
  have x := a.near.X _ _ _ h.winner
  have mix : TendsCAt 3 l (fun i y => splice {j} ((R i).X s t y, P i y)) (v b).mix ((v b).back q) :=
    (x.prodMk p).clm _
  have m := mix.tendsto
  rw [h.here0.center] at m
  obtain ⟨back, _, _, left, _, right, _⟩ := mix.exists_inverse (by decide) h.here0.inv
  have tb := mix.inverse (by decide) h.here0.inv left h.here0.left
  rw [h.here0.center] at right tb
  let W : (i : ι) → View (R i) s t j := fun i => ⟨P i, back i⟩
  have shape : TendsCAt 3 l (fun i => (W i).shape) (v b).shape q :=
    (tb.andThen x).clm (row j)
  have here : ∀ᶠ z in l ×ˢ 𝓝 q, (W z.1).Here z.2 := by
    have move := tendsto_fst.prodMk tb.tendsto
    have target := (a.near.hit _ _ (h.sound.all_winners h.single ((v b).edge q))).comp
      (tendsto_fst.prodMk (((sph.continuous_stereo_symm s).tendsto _).comp tb.tendsto))
    have ne : (3 : ℕ∞ω) ≠ ∞ := by decide
    filter_upwards [move.eventually (x.eventually_contDiffAt le_rfl ne),
      move.eventually (p.eventually_contDiffAt le_rfl ne), tb.eventually_contDiffAt le_rfl ne,
      right.eventually_snd, move.eventually left.eventually_snd,
      target.eventually ((chart t).open_source.eventually_mem h.here0.target)] with _ hx hp hb r l m
    exact ⟨hx, hp, hb, r, l, m⟩
  have bend : TendsCAt 0 l (fun i => (W i).bend) (v b).bend q :=
    tends_pd 0 (tends_pd 1 (tends_pd 2 shape j) j) j
  have ev := here.eventually_snd.and ((bend.tendsto.eventually_ne h.bend).and
    (((tr.comp tendsto_fst).prodMk_nhds tb.tendsto).eventually hu))
  refine ev_all_ultra fun u le Z => Ultrafilter.eventually_imp.mpr fun sg => ?_
  have hz := (a.near.mono le).singular (a.sound.filter_mono le) h.sound h.single _ h.rest Z sg
  have m₀ := chart_mem s ((v b).back q)
  have tx := ((chart s).continuousAt m₀).tendsto.comp hz
  rw [chart_right] at tx
  have ti := tendsto_id.mono_left le
  filter_upwards [hz.eventually ((chart s).open_source.eventually_mem m₀),
    (ti.prodMk (m.comp (ti.prodMk tx))).eventually ev,
    (ti.prodMk tx).eventually left] with i mi good eq
  change (W i).back ((W i).mix (chart s (Z i))) = _ at eq
  refine ⟨W i, (W i).mix (chart s (Z i)), ?_, good.1, good.2.1, good.2.2, rfl⟩
  rw [View.edge, eq]
  exact ((chart s).left_inv mi).symm

lemma capture (a : Approach l R (F b)) (tr : Tendsto r l (𝓝 b))
    (hu : U ∈ 𝓝 (b, (v b).back q)) :
    ∀ᶠ i in l, (score v).Capture U (r i) (R i) := by
  filter_upwards [h.cover a tr hu, a.sound] with i cov d mid
  have sg : (R i).Single := by
    refine (d.single_or_gap (fun y => (d.countable_isolated y).mono ?_)).resolve_right mid.2
    intro z win
    refine ⟨win, ?_⟩
    by_cases reg : (R i).Regular ((R i).hit z) z
    · exact reg.isolated d (by rw [d.hit y z win]; exact win)
    obtain ⟨w, x, rfl, here, ne, _⟩ := cov z reg
    exact View.isolated here fun acc => ne (acc.third here.self_of_nhds.shape).2.2.1
  refine ⟨sg, fun z sing => ?_⟩
  obtain ⟨w, x, rfl, here, _, m, eq⟩ := cov z sing
  refine ⟨_, m, rfl, ⟨_, here.self_of_nhds.target, d.all_winners sg (w.edge x)⟩, ?_⟩
  have e := View.triple_zero here d sg sing
  rw [View.score_eq here, eq] at e
  exact e

end Certificate

lemma goodPath_of_certificate {region : Set ℝ}
    (d : ∀ b ∈ region, (F b).Sound)
    (n : ∀ b ∈ region, Near (𝓝 b) F (F b))
    (cert : ∀ b ∈ region, (F b).Middle →
      ∃ s t j, ∃ v : (w : ℝ) → View (F w) s t j, ∃ q, Certificate v b q) :
    GoodPath F region := by
  intro u c lt sub cl gap
  have p : PathOn F u c := ⟨fun _ m => d _ (sub m), fun _ m => n _ (sub m)⟩
  obtain ⟨b, last⟩ := p.last lt cl gap
  obtain ⟨_, _, _, v, q, h⟩ := cert b (sub (Ioo_subset_Icc_self last.mem)) last.middle
  obtain ⟨a, ha, cross⟩ := h.crossing p last
  exact ⟨a, ha, b, cross.stable (p.mono (Icc_subset_Icc_left ha.1.le))
    h.winner h.smooth h.transverse_score (fun app tr _ => h.capture app tr)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Lens
