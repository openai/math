module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Gate.Leg
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Spec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Spec
import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.TailAPI
import OAI.MathematicalPhysics.NewtonianGravity.TriplePass
import OAI.MathematicalPhysics.NewtonianGravity.Two.Escape
import OAI.MathematicalPhysics.NewtonianGravity.Two.Action
import OAI.MathematicalPhysics.NewtonianGravity.Orthogonal
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.CAt.AutoCAt
import Mathlib.Topology.DerivedSet
import Mathlib.Analysis.Analytic.IsolatedZeros

noncomputable section

/-!
# Leg construction

We use the slice continuation theorem in both directions: to a port and
from that port. The resulting pair of maps has reflection symmetry by
local uniqueness. The forward and backward maps are mutually inverse.
The backward one is useful at parabolicity because if the launching slice
is analytic we can project onto it analytically; thus the backward map
has good QA properties when we relabel the port.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Gate.Shore

open Filter Set Triple Euler Hol
open scoped Topology ContDiff Matrix.Norms.Operator FastNormed FastBox

abbrev Q := ℝ × JSect

/-- Symmetric slice, varying energy. -/
structure DeckAt (n : ℕ∞ω) (m : M) (A : ℝ → Deck) (h : ℝ) (p : Plane) : Prop where
  order : ∞ ≤ n
  joint : CAt n (Function.uncurry A) (h, onCol p)
  ev : ∀ᶠ x in 𝓝 (h, onCol p), ∃ Ω, SliceAt n m x.1 Ω (A x.1) x.2
  mirror : ∀ᶠ x in 𝓝 (h, onCol p),
    A x.1 (Leg.mirror x.2) = mapR (flipAxis 2 1) (A x.1 x.2)

variable {n : ℕ∞ω} {m : M} {A B : ℝ → Deck} {h : ℝ} {p q : Plane}

lemma DeckAt.slice (a : DeckAt n m A h p) :
    ∃ Ω, SliceAt n m h Ω (A h) (onCol p) :=
  a.ev.self_of_nhds

lemma DeckAt.pos (a : DeckAt n m A h p) : m.Pos := a.slice.choose_spec.pos

lemma DeckAt.lower (a : DeckAt n m A h p) : DeckAt ∞ m A h p :=
  ⟨le_rfl, a.joint.of_le a.order, a.ev.mono fun _ ⟨Ω, s⟩ => ⟨Ω, s.mono (by decide) a.order⟩, a.mirror⟩

/-- An aim at a symmetric slice. -/
lemma DeckAt.aim (a : DeckAt n m A h p) (q : Plane) :
    AimAt n (fun _ : Q => m) Prod.fst (fun x => x.2.1) (fun x => A x.1)
      (h, onCol q) (0, p) := by
  let g (x : Q × Sect) : Q := (x.1.1, x.1.2.1, x.2)
  have hg : CAt n g ((h, onCol q), (0, p)) := by unfold g; cd
  exact ⟨by cd, by cd, by cd, hg.chainTo a.joint, hg.continuousAt.eventually a.ev⟩

private lemma leg (a : DeckAt n m A h p) (b : DeckAt n m B h q)
    {t : ℝ} (s : Pass m h (A h (onCol p)) (B h (onCol q)) t) :
    ∃ L : ℝ → Leg, (L h).even p = q ∧ (L h).fee (onCol p) = (t, 0) ∧
      CAt n (fun x : Q => (L x.1).f x.2) (h, onCol p) ∧
      ∀ᶠ x in 𝓝 (h, p), IsLeg m x.1 (A x.1) (B x.1) (L x.1) x.2 := by
  obtain ⟨f, e, f0, e0, hf, he, hop⟩ := (b.aim p).exists_continuation a.joint
    (a.ev.mono fun _ ⟨_, g⟩ => ⟨g.good, g.regJ_eq⟩) s.hop
  -- Compare with mirror.
  let mx (x : Q) : Q := (x.1, Leg.mirror x.2)
  let l := 𝓝 (h, onCol p)
  have tm : Tendsto mx l l := by
    have c : CAt ∞ mx (h, onCol p) := by unfold mx Leg.mirror; cd
    simpa only [mx, Leg.mirror_col] using c.continuousAt.tendsto
  have tf : Tendsto f l (𝓝 (0, q)) := f0 ▸ hf.continuousAt
  have te : Tendsto e l (𝓝 (t, 0)) := e0 ▸ he.continuousAt
  have mf : Tendsto (fun x => (-(f x).1, (f x).2)) l (𝓝 (0, q)) := by
    simpa only [neg_zero] using tf.fst_nhds.neg.prodMk_nhds tf.snd_nhds
  have me : Tendsto (fun x => e (mx x) - ((e x).1, -(e x).2)) l (𝓝 0) := by
    simpa only [neg_zero, sub_self] using! (te.comp tm).sub (te.fst_nhds.prodMk_nhds te.snd_nhds.neg)
  have mirrored : ∀ᶠ x in l, Hop m (mx x).1 (A (mx x).1 (mx x).2)
      (B (mx x).1 ((mx x).2.1, -(f x).1, (f x).2)) ((e x).1, -(e x).2) := by
    have t : Tendsto (fun x => (x.1, x.2.1, f x)) l (𝓝 (h, onCol q)) :=
      tendsto_id.fst_nhds.prodMk_nhds (tendsto_id.snd_nhds.fst_nhds.prodMk_nhds tf)
    filter_upwards [hop, a.mirror, t.eventually b.mirror] with x s a' b'
    have k := s.meridian a.pos (.inl rfl)
    change Hop _ _ _ (B x.1 (Leg.mirror (x.2.1, f x))) _
    rw [a', b']
    exact k
  have both := (b.aim p).unique tm (tf.comp tm) mf me (tm.eventually hop) mirrored

  -- Restrict to each energy.
  let L (h : ℝ) : Leg := ⟨fun x => f (h, x), fun x => e (h, x)⟩
  refine ⟨L, congrArg Prod.snd f0, e0, hf, ?_⟩
  have col : Tendsto (fun x => (x.1, onCol x.2)) (𝓝 (h, p)) l :=
    (continuous_fst.prodMk (onCol.continuous.comp continuous_snd)).continuousAt
  filter_upwards [col.eventually hf.eventually, col.eventually he.eventually,
    col.eventually hop.eventually_nhds, col.eventually both.1.eventually_nhds,
    col.eventually both.2.eventually_nhds] with x hf he ho mf me
  have c : CAt n (fun y => (x.1, y)) (onCol x.2) := by cd
  refine ⟨(c.chainTo hf).of_le a.order, (c.chainTo he).of_le a.order,
    c.continuousAt.eventually ho, c.continuousAt.eventually mf, ?_⟩
  filter_upwards [onCol.continuous.continuousAt.eventually (c.continuousAt.eventually me)] with y eq
  simp only [mx, Leg.mirror_col] at eq
  change (e _).2 = 0
  vector [eq]

private lemma inverse (a : DeckAt n m A h p)
    {L K : Leg} (l : IsLeg m h (A h) (B h) L p)
    (k : IsLeg m h (B h) (A h) K q) (pq : L.even p = q) (qp : K.even q = p)
    (fee : K.fee (onCol q) = -L.fee (onCol p)) :
    ∀ᶠ x in 𝓝 (onCol p), K.f (keepSpin L.f x) = x.2 ∧ K.fee (keepSpin L.f x) = -L.fee x := by
  have t := pq ▸ l.tendsto
  have g : Tendsto (fun x => K.f (keepSpin L.f x)) (𝓝 (onCol p)) (𝓝 (onCol p).2) :=
    ((qp ▸ k.tendsto).comp t).snd_nhds
  have te : Tendsto (fun x => K.fee (keepSpin L.f x) - -L.fee x) (𝓝 (onCol p)) (𝓝 0) := by
    simpa only [fee, sub_self] using!
      (k.smoothFee.continuousAt.tendsto.comp t).sub l.smoothFee.continuousAt.tendsto.neg
  have e := a.slice.choose_spec.unique (continuous_fst.continuousAt (x := onCol p))
    g continuous_snd.continuousAt te (t.eventually k.hop)
    (l.hop.mono fun _ s => s.symm a.pos (.inl rfl))
  exact e.1.and e.2

lemma safe_ev {H : Harbor} {x} (s : H.safe 2 m h x) :
    ∀ᶠ y in 𝓝 (h, x), H.safe 2 m y.1 y.2 :=
  ((tendsto_const_nhds (x := m)).prodMk_nhds (tendsto_id (x := 𝓝 (h, x)))).eventually
    ((H.isOpen_safe 2).eventually_mem s)

private lemma family_deck {F : Vars Sect → RPt 2} {Ω}
    (g : SliceFamilyAt n Ω F (m, h, onCol p))
    (hn : ∞ ≤ n)
    (r : ∀ᶠ x in 𝓝 (h, onCol p),
      F (m, x.1, Leg.mirror x.2) = mapR (flipAxis 2 1) (F (m, x))) :
    DeckAt n m (fun h x => F (m, h, x)) h p := by
  have c : CAt n (fun x => (m, x)) (h, onCol p) := by cd
  exact ⟨hn, c.chainTo g.cAt, (c.continuousAt.eventually g.eventually_slice).mono
    (fun _ s => ⟨_, s⟩), r⟩

lemma middle_deck (mid : MiddleSpec) {m : Wedge} (hm : m.Pos) (M : Wall) (h : ℝ)
    (hp : 0 < p.1) : DeckAt ω m (m.middle M) h p := by
  apply family_deck (mid.family hm M h 0 p hp) le_top
  have c : ContinuousAt (fun x => (m, x)) (h, onCol p) :=
    continuousAt_const.prodMk continuousAt_id
  exact (c.eventually (mid.valid hm M h 0 p hp)).mono fun _ s => mid.mirror s

variable {H : Harbor}

private lemma shore_refl (s : H.safe 2 m h (onCol q)) :
    ∀ᶠ x in 𝓝 (h, onCol q), shore H m x.1 (Leg.mirror x.2) =
      mapR (flipAxis 2 1) (shore H m x.1 x.2) :=
  (safe_ev s).mono fun _ g => H.shore_meridian g .future

theorem toShore (a : DeckAt ω m A h p)
    {t} (s : Pass m h (A h (onCol p)) (shore H m h (onCol q)) t)
    (safe : H.safe 2 m h (onCol q)) :
    ∃ L K, ToShore m h (A h) H L K p ∧ L.even p = q ∧ L.time p = t := by
  have b : DeckAt ∞ m (shore H m) h q :=
    family_deck (H.family safe .future) le_rfl (shore_refl safe)
  obtain ⟨L, pq, f, _, l⟩ := leg a.lower b s
  obtain ⟨K, qp, e, _, k⟩ := leg b a.lower (s.symm)
  have l := l.self_of_nhds
  have k := k.self_of_nhds
  have fee : (K h).fee (onCol q) = -(L h).fee (onCol p) := by
    rw [e, f]; exact Prod.ext rfl (neg_zero.symm)
  subst q
  refine ⟨L h, K h, ⟨l, k, ?_, inverse a l k rfl qp fee, ?_⟩, rfl, congrArg Prod.fst f⟩
  · exact (tendsto_const_nhds.prodMk_nhds l.tendsto).eventually (safe_ev safe)
  · exact (inverse b k l qp rfl (neg_eq_iff_eq_neg.mpr fee).symm).mono fun _ x => x.1

theorem hyper_leg (a : DeckAt ω m A h p)
    {t} (s : Pass m h (A h (onCol p)) (shore H m h (onCol q)) t)
    (safe : H.safe 2 m h (onCol q)) (w : H.IsWave) :
    ∃ L : ℝ → Leg, AnalyticAt ℝ (fun x : Q => (L x.1).f x.2) (h, onCol p) ∧
      ∀ᶠ x in 𝓝 (h, p),
        IsLeg m x.1 (A x.1) (shore H m x.1) (L x.1) x.2 ∧
        ∀ᶠ y in 𝓝 (onCol x.2), H.safe 2 m x.1 (keepSpin (L x.1).f y) := by
  have b : DeckAt ω m (shore H m) h q :=
    family_deck (w.family safe .future) le_top (shore_refl safe)
  obtain ⟨L, pq, _, hf, l⟩ := leg a b s
  refine ⟨L, hf.self_of_nhds.analyticAt, ?_⟩
  have e := l.self_of_nhds.keep.trans (congrArg onCol pq)
  have ev : ∀ᶠ x in 𝓝 (h, onCol p), H.safe 2 m x.1 (keepSpin (L x.1).f x.2) :=
    (continuous_fst.continuousAt.prodMk
      (continuous_snd.fst.continuousAt.prodMk hf.continuousAt)).eventually
      (safe_ev (show H.safe 2 m h (keepSpin (L h).f (onCol p)) from e.symm ▸ safe))
  filter_upwards [l, (continuousAt_fst.prodMk (onCol.continuous.continuousAt.comp
    continuousAt_snd)).eventually ev.eventually_nhds] with x a b
  exact ⟨a, (continuousAt_const.prodMk continuousAt_id).eventually b⟩

variable {L K : Leg}

private lemma qa_slice [QALaws] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E}
    {A : Deck} {b : ℝ × E → RPt 2} {j : ℝ × E → ℝ} {x : ℝ × E → Sect} {e : ℝ × E → Plane} {Ω}
    (a : SliceAt ω m h Ω A (j (0, p), x (0, p))) (hb : QA 3 b p) (hj : QA 3 j p)
    (hx : ContinuousAt x (0, p)) (he : ContinuousAt e (0, p))
    (hp : ∀ᶠ t in 𝓝 (0, p), Hop m h (b t) (A (j t, x t)) (e t)) :
    QA 3 (fun t => (j t, x t)) p := by
  have i : CAt ω id (j (0, p)) := by cd
  obtain ⟨T, _, hT, _, hu⟩ := (a.aim i).projection hp.self_of_nhds
  have tq := QA.prodMk hj hb
  have ta := QA.continuousWithinAt tq
  have tx := (hx.prodMk he).tendsto.mono_left
    (show qaNhds p ≤ 𝓝 (0, p) from nhdsWithin_le_nhds)
  refine QA.prodMk hj (QA.congr
    (QA.analytic_comp (g := fun u => (T u).1) tq (by cd [hT])) ?_)
  filter_upwards [(ta.tendsto.prodMk_nhds tx).eventually hu, hp.filter_mono nhdsWithin_le_nhds]
    with t u v
  exact congrArg Prod.fst (u v)

lemma label0 {r} (w : H.FromEnd m h .future r) (β : ℝ) :
    r.label (0, 0, 0, β) = onCol (0, β) := by
  obtain ⟨c, s, _⟩ := w.zero.self_of_nhds rfl
  change (0, r.center 0, -(0 ^ 2), β + r.shift 0) = _
  rw [c, s, add_zero, sq, zero_mul, neg_zero]
  rfl

/-- QA property for a leg from port to launching slice. -/
theorem backward_qa [QALaws] (a : DeckAt ω m A h p) (l : ToShore m h (A h) H L K p)
    {r} (w : H.FromEnd m h .future r) (b : (L.even p).1 = 0) :
    QA 3 (keepSpin K.f ∘ r.label) (0, 0, (L.even p).2) := by
  let t : Harbor.EndLabel := (0, 0, 0, (L.even p).2)
  have c : r.label t = onCol (L.even p) := (label0 w _).trans (congrArg _ (Prod.ext b.symm rfl))
  have c' : keepSpin K.f (r.label t) = onCol p := by rw [c, l.back.keep, l.back_even.1]
  have args : CAt ∞ Harbor.Relabel.args t := by unfold Harbor.Relabel.args; cd
  have lab : CAt ∞ r.label t := by
    unfold Harbor.Relabel.label
    cd [args, show CAt ∞ r.center _ from w.center, show CAt ∞ r.shift _ from w.shift]
    rfl
  let e (u : Harbor.EndLabel) :=
    ((K.fee (r.label u)).1, (K.fee (r.label u)).2 + r.yaw (Harbor.Relabel.args u))
  obtain ⟨_, sa⟩ := a.slice
  rw [← c'] at sa
  refine qa_slice (x := K.f ∘ r.label) (j := fun u => u.2.1) (e := e)
    sa (w.qa (L.even p).2) (QA.of_analyticAt (by decide) (by cd)) ?_ ?_ ?_
  · exact (lab.chainTo (c.symm ▸ l.back.smooth)).continuousAt
  · suffices CAt ∞ e t from this.continuousAt
    unfold e; cd [lab, args, l.back.smoothFee, show CAt ∞ r.yaw _ from w.yaw]
    · exact c
    · rfl
  · have t' : Tendsto r.label (𝓝 t) (𝓝 (onCol (L.even p))) := c ▸ lab.continuousAt
    exact (t'.eventually l.back.hop).mono fun _ s => s.rotate_left a.pos (.inl rfl) _

/-- Seam curve analyticity on a parabolic port. -/
theorem para_curve [QALaws] (a : DeckAt ω m A h p) (l : ToShore m h (A h) H L K p)
    (hp : H.ParaAt m h) (b : (L.even p).1 = 0) :
    AnalyticAt ℝ (fun y => K.even (0, y)) (L.even p).2 := by
  obtain ⟨r, w⟩ := hp.relabel .future
  let f (y : ℝ × Plane × ℝ) := keepSpin K.f (r.label (0, y))
  have g : AnalyticAt ℝ f (0, 0, (L.even p).2) := QA.analyticAt (backward_qa a l w b)
  have f' : AnalyticAt ℝ (fun y => (f (0, 0, y)).2.2) (L.even p).2 := by cd [g]
  simp only [f, label0 w] at f'
  exact f'

/-- Seam curve analyticity on a wave port. -/
theorem wave_curve (a : DeckAt ω m A h p) (l : ToShore m h (A h) H L K p)
    (hp : H.IsWave) :
    AnalyticAt ℝ (fun y => K.even ((L.even p).1, y)) (L.even p).2 := by
  have c : keepSpin K.f (onCol (L.even p)) = onCol p := by rw [l.back.keep, l.back_even.1]
  obtain ⟨_, sa⟩ := a.slice
  rw [← c] at sa
  have i : CAt ω Prod.fst (onCol (L.even p)) := by cd
  have k := ((sa.aim i).cAt (hp.family l.safeCol .future).slice.cAt
    l.back.smooth.continuousAt l.back.smoothFee.continuousAt l.back.hop).1
  unfold Leg.even
  cd [k]
  rfl

/-! ## Analytic defining function up to a smooth unit

An elementary consequence of the curve analyticity just proved.
Solve for phase by linear projection of the launch point onto the
curve, in the tangent frame. Then the other projected coordinate (g)
of the difference is our analytic function.
-/

private lemma dcomp {F G : Plane → Plane} {p q : Plane}
    (hf : CAt ∞ F p) (hg : CAt ∞ G q) (gq : G q = p)
    (fg : (fun x => F (G x)) =ᶠ[𝓝 q] id) (v : Plane) :
    fderiv ℝ F p (fderiv ℝ G q v) = v := by
  subst p
  have h : fderiv ℝ (fun x => F (G x)) q v = v := by rw [fg.fderiv_eq, fderiv_id]; rfl
  fd [hf, hg] at h
  exact h

private lemma proxy_aux {F G : Plane → Plane} {p q : Plane}
    (hf : CAt ∞ F p) (hg : CAt ∞ G q) (fp : F p = q) (gq : G q = p)
    (fg : ∀ᶠ y in 𝓝 q, F (G y) = y)
    (gf : ∀ᶠ x in 𝓝 p, G (F x) = x)
    (hy : AnalyticAt ℝ (fun y => G (q.1, y)) q.2) :
    ∃ g u : Plane → ℝ, AnalyticAt ℝ g p ∧ CAt ∞ u p ∧ u p = 1 ∧
      ∀ᶠ x in 𝓝 p, (F x).1 - q.1 = g x * u x := by
  let D := fderiv ℝ F p
  let R := fderiv ℝ G q
  have DR (v) : D (R v) = v := dcomp hf hg gq fg v
  have RD (v) : R (D v) = v := dcomp hg hf fp gf v

  let C (y : ℝ) := G (q.1, y)
  let eqn (z : Plane × ℝ) := (D (C z.2 - z.1)).2
  have d : fderiv ℝ (fun y => eqn (p, y)) q.2 = ContinuousLinearMap.id ℝ ℝ := by
    apply ContinuousLinearMap.ext
    intro v
    unfold eqn C
    fd [hg]
    simp only [ContinuousLinearMap.id_apply]
    exact congrArg Prod.snd (DR (0, v))
  have e : CAt ω eqn (p, q.2) := by unfold eqn; cd [show AnalyticAt ℝ C q.2 from hy]
  obtain ⟨Y, yp, Yc, ye, _⟩ := e.exists_implicit (by decide)
    (by simp [eqn, C, gq]) (by rw [d]; exact ⟨ContinuousLinearEquiv.refl _ _, rfl⟩)

  let X x := C (Y x)
  have Xc : CAt ω X p := by
    unfold X; cd [Yc, show AnalyticAt ℝ C q.2 from hy]; exact yp
  have xp : X p = p := by unfold X; rw [yp]; exact gq
  let S (z : Plane × Plane) := secantL F z.1 z.2
  have Sc : CAt ∞ S (p, p) := hf.secantL (by decide)
  refine ⟨fun x => (D (x - X x)).1,
    fun x => (S (X x, x) (R (1, 0))).1, by cd [Xc], ?_, ?_, ?_⟩
  · cd [Sc, Xc]
    exact Prod.ext xp rfl
  · simp only [xp, S, secantL_self]
    exact congrArg Prod.fst (DR (1, 0))
  · have t : Tendsto (fun x => (X x, x)) (𝓝 p) (𝓝 (p, p)) :=
      (show Tendsto X (𝓝 p) (𝓝 p) from by
        simpa only [xp] using Xc.continuousAt.tendsto).prodMk_nhds tendsto_id
    have ty : Tendsto Y (𝓝 p) (𝓝 q.2) := yp ▸ Yc.continuousAt
    filter_upwards [t.eventually (ContDiffAt.eventually_secantL_apply hf.self_of_nhds (by decide)), ye,
      (tendsto_const_nhds.prodMk_nhds ty).eventually fg] with x s y f
    change S (X x, x) (x - X x) = _ at s
    change F (X x) = _ at f
    change (D (X x - x)).2 = 0 at y
    vector [f, s, y, RD (x - X x)]

theorem proxy {A : Deck} (l : ToShore m h A H L K p) {r}
    (b : (L.even p).1 = r) (hy : AnalyticAt ℝ (fun y => K.even (r, y)) (L.even p).2) :
    ∃ g u : Plane → ℝ, AnalyticAt ℝ g p ∧ CAt ∞ u p ∧ u p = 1 ∧
      ∀ᶠ x in 𝓝 p, (L.even x).1 - r = g x * u x := by
  subst r
  exact proxy_aux l.leg.even l.back.even rfl l.back_even.1 l.right_even
    (l.eventually.mono fun _ k => k.back_even.1) hy

end OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Gate.Shore

/-!
# Detecting escape ports on a collinear trajectory

We use two descriptions:

* wedge dynamics with compactly marked contacts, monotone outer
  radius on direct tails;
* port coordinates with escapes and winding rule.

By the wedge theorem the trajectory can be tested against actual
passages in either direction. A direct tail with elliptic binary has
a sequence of probes, hence a hit on a shore for its limiting speed. At
parabolicity we must moreover track near misses. The test distinguishing
outcomes uses monotonicity: on a direct tail the winding rule
cannot return the radius to a bounded value after we are sufficiently far out.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Gate.Shore

open Filter Set Triple Euler Hol
open scoped Topology ContDiff Matrix.Norms.Operator FastNormed FastBox

variable {m : Wedge} {D : Wall} {H : Harbor} {h ρ : ℝ} {z : State}

/-- Data at the indicated energy. -/
structure Here (m : Wedge) (h ρ : ℝ) (z : State) : Prop where
  r : 0 < ρ
  valid : m.Valid z
  q : z.q = h * ρ ^ 2

/-- Shore hit with signed time. -/
structure Hit (m : Wedge) (h : ℝ) (H : Harbor) (ρ : ℝ) (z : State) (q : Plane) (t : ℝ) :
    Prop where
  safe : H.safe 2 m h (onCol q)
  pass : Pass m h (m.toPhys ρ z) (shore H m h (onCol q)) t

lemma neg_bound (hh : h < 0) (w : ℝ) : 0 < w ^ 2 - 2 * h :=
  sub_pos.mpr ((mul_neg_of_pos_of_neg two_pos hh).trans_le (sq_nonneg w))

namespace Here
variable (u : Here m h ρ z)
include u

lemma pos : m.Pos := u.valid.pos

lemma energy : z.q / ρ ^ 2 = h :=
  (div_eq_iff (pow_ne_zero _ u.r.ne')).mpr u.q

lemma qneg (hh : h < 0) : z.q < 0 :=
  u.q.trans_lt (mul_neg_of_neg_of_pos hh (pow_pos u.r _))

lemma bound :
    0 < m.speed D ρ z ^ 2 - 2 * h ↔ 2 * z.q < m.speed D 1 z ^ 2 := by
  rw [sub_pos, ← u.energy, m.lt_speed_sq_iff D z u.r]

lemma hyper (hh : h < 0) (d : m.Escape D z) :
    m.Hyper D z ↔ 0 < m.speed D ρ z := by
  rw [m.speed_pos_iff D z u.r]
  exact ⟨fun g => g.pos, fun e => ⟨d, e, u.bound.mp (neg_bound hh _)⟩⟩

lemma mono : StrictMono (m.clock ρ z) := u.valid.strictMono_clock u.r

section Limits

variable {ι : Type*} {l : Filter ι} {R T : ι → ℝ} {Z : ι → State} {t : ℝ}

lemma clock (hr : Tendsto R l (𝓝 ρ)) (hz : Tendsto Z l (𝓝 z)) (ht : Tendsto T l (𝓝 t)) :
    Tendsto (fun i => m.clock (R i) (Z i) (T i)) l (𝓝 (m.clock ρ z t)) :=
  (hr.pow 3).mul (u.valid.tendsto_T tendsto_const_nhds hz ht)

lemma x (D) (hr : Tendsto R l (𝓝 ρ)) (hz : Tendsto Z l (𝓝 z)) (ht : Tendsto T l (𝓝 t)) :
    Tendsto (fun i => m.X D (R i) (Z i) (T i)) l (𝓝 (m.X D ρ z t)) :=
  (u.pos.analyticAt_x D _ _).continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds
    ((hr.mul (u.valid.tendsto_R tendsto_const_nhds hz ht)).prodMk_nhds
      (u.valid.tendsto_flow tendsto_const_nhds hz ht)))

end Limits

lemma radius_pos (t) : 0 < ρ * m.R z t := mul_pos u.r (m.R_pos z t)

variable (E : Euler.Spec)
include E

lemma limits (d : m.Escape D z) : m.EscapesTo D ρ z := E.collinear.tail.limits u.valid d u.r

lemma pass_iff {y t} :
    Pass m h (m.toPhys ρ z) y t ↔ ∃ s, y = m.along ρ z s ∧ t = m.clock ρ z s :=
  E.physical.pass_iff u.valid u.r u.q

lemma pass (s) : Pass m h (m.toPhys ρ z) (m.along ρ z s) (m.clock ρ z s) :=
  E.physical.pass u.valid u.r u.q s

lemma position_along (D : Wall) (s) :
    position D.split m (m.along ρ z s) =
      (m.X D ρ z s • axis 2 0, m.Y D ρ z s • axis 2 0) :=
  E.physical.position D (u.valid.flow s) (u.radius_pos s)

lemma norm_along (D : Wall) (s) :
    ‖(position D.split m (m.along ρ z s)).1‖ = m.X D ρ z s := by
  rw [u.position_along E D]
  simp only [norm_smul, norm_axis (show 0 < 2 by decide), mul_one,
    Real.norm_of_nonneg (u.valid.X_pos u.r D s).le]

lemma zero_iff (D : Wall) (s) :
    (position D.split m (m.along ρ z s)).2 = 0 ↔ m.Contact D (m.flow z s) := by
  rw [← norm_eq_zero, u.position_along E D]
  simp only [norm_smul, norm_axis (show 0 < 2 by decide), mul_one, norm_eq_zero]
  exact ⟨fun e => by_contra fun n => (u.valid.Y_pos u.r n).ne' e, fun c => c.y_eq _⟩

lemma clear_remote {s} (r : Remote D.split m (m.along ρ z s)) :
    ¬ m.Contact D.other (m.flow z s) := by
  intro c
  have h := r.other D.other.split (fun e => (show D.other ≠ D by cases D <;> nofun)
    (Wall.split_injective e))
  rw [(u.zero_iff E _ _).mpr c, norm_zero] at h
  exact not_le_of_gt one_pos h

lemma along_of_ord {y t}
    (dom : y ∈ D.split.dom m)
    (g : Pass m h (m.toPhys ρ z) (D.split.ord m y) t) :
    ∃ s, t = m.clock ρ z s ∧ ‖y.1.1‖ = m.X D ρ z s ∧ ‖y.2.1‖ = |m.X' D ρ z s| := by
  obtain ⟨s, _, rfl, rfl⟩ := (E.physical.pass_ord D u.valid u.r u.q).mp ⟨dom, g⟩
  refine ⟨s, rfl, ?_⟩
  simp only [Wedge.ordinary, norm_smul, norm_axis (show 0 < 2 by decide), mul_one]
  exact ⟨Real.norm_of_nonneg (u.valid.X_pos u.r D s).le, rfl⟩

lemma speed_unique {w r}
    (g : Escape D.split m h (m.toPhys ρ z) .future w r) (d : m.Escape D z) :
    m.speed D ρ z = w := by
  have := g.tail_neBot
  refine tendsto_nhds_unique ?_ g.speed
  have l := u.limits E d
  have v := l.tendsto_X'.abs
  rw [abs_of_nonneg l.nonneg] at v
  intro p hp
  obtain ⟨s₀, f⟩ := eventually_atTop.mp (v.eventually hp)
  apply eventually_tailFilter.mpr
  filter_upwards [eventually_ge_atTop (m.clock ρ z s₀)] with t e y hy hop
  obtain ⟨s, eq, _, norm⟩ := u.along_of_ord E hy hop
  rw [norm]
  exact f s (u.mono.le_iff_le.mp (e.trans_eq eq))

lemma direct {w r} (g : Escape D.split m h (m.toPhys ρ z) .future w r)
    {s} (c : m.Clear D z s) : m.Direct D z s := by
  refine E.collinear.tail.of_unbounded u.valid c u.r fun C => frequently_atTop.mpr fun t => ?_
  obtain ⟨s₀, spec⟩ := eventually_atTop.mp (eventually_tailFilter.mp
    (g.outer_radius.eventually (eventually_gt_atTop C)))
  obtain ⟨t', e, y, hy, hop⟩ := g.exists_apo (max (m.clock ρ z t) s₀)
  obtain ⟨a, eq, norm, _⟩ := u.along_of_ord E hy.dom hop
  obtain ⟨ev, es⟩ := max_le_iff.mp e
  exact ⟨a, u.mono.le_iff_le.mp (ev.trans_eq eq), (spec t' es y hy.dom hop).trans_eq norm⟩

/-! ### Probe test along direct tails -/

lemma probe (d : m.Escape D z) (b : 0 < m.speed D ρ z ^ 2 - 2 * h)
    {P : Probe → Prop} (e : ∀ᶠ v in Probe.filter 2 D.split m h (m.speed D ρ z), P v) :
    ∃ᶠ s in atTop, ∃ v, P v ∧ Pass m h (m.toPhys ρ z)
      (D.split.ord m (Probe.pt 2 v)) (m.clock ρ z s) := by
  obtain ⟨t, tt, ti, ty⟩ := (E.collinear.tail.binary u.valid d (u.bound.mp b) u.r).apo
  have k0 : m.K0 D = D.split.k m := by
    rw [Split.k, Split.yMode_red]
    cases D
    · rfl
    · rw [mul_comm (m _) (m _), add_comm (m _) (m _)]
      rfl
  have a := u.limits E d
  let v i := (m.X D ρ z (t i), m.X' D ρ z (t i), m.Y D ρ z (t i))
  have hop (i) : Pass m h (m.toPhys ρ z)
      (D.split.ord m (Probe.pt 2 (v i))) (m.clock ρ z (t i)) := by
    refine ((E.physical.pass_ord D u.valid u.r u.q).mpr ⟨_, (ti i).1, ?_, rfl⟩).2
    have e := (ti i).2
    rw [Wedge.Y'] at e
    rw [Wedge.ordinary, e, zero_smul]
    rfl
  have tv : Tendsto v atTop (Probe.filter 2 D.split m h (m.speed D ρ z)) := by
    refine tendsto_inf.2 ⟨(a.tendsto_X.comp tt).prodMk
      ((a.tendsto_X'.comp tt).prodMk_nhds ?_), tendsto_principal.2 ?_⟩
    · rw [u.energy, k0] at ty
      refine ty.mono_right (le_of_eq (congrArg _ ?_))
      vector [b]
    · obtain ⟨s, d⟩ := d
      filter_upwards [tt.eventually (eventually_gt_atTop s)] with i h
      exact ⟨(m.X'_nonneg_iff D z _ u.r).mpr (d.nonneg _ h),
        (D.split.good_ord u.pos).mp (hop i).good_right⟩
  refine frequently_atTop.mpr fun s => ?_
  obtain ⟨i, p, q⟩ := ((tv.eventually e).and (tt.eventually (eventually_ge_atTop s))).exists
  exact ⟨t i, q, v i, p, hop i⟩

/-! ### Hyperbolic ports -/

lemma wave_detect {w} (d : m.Escape D z) (b : 0 < w ^ 2 - 2 * h)
    (a : m.speed D ρ z = w) (hs : H.split = D.split) (g : H.WaveAt m h w) :
    ∃ q t, Hit m h H ρ z q t := by
  subst w
  have e := g.probe.detect
  rw [hs] at e
  obtain ⟨s, v, ⟨L, β, t, safe, _, e⟩, hp⟩ := (u.probe E d b e).exists
  exact ⟨(L, β), _, safe, hp.trans e.symm u.pos⟩

lemma wave_action (d : m.Escape D z) (hs : H.split = D.split) (g : H.IsWave)
    {q t} (s : Hit m h H ρ z q t) :
    q.1 = binaryAction D.split m h (m.speed D ρ z) := by
  have a := (g.escape s.safe .future).pass s.pass.symm
  have e := g.action_escapeSpeed s.safe
  rw [hs] at a e
  rw [u.speed_unique E a d]
  exact e.symm

omit u E in
lemma wave_late {w} (hs : H.split = D.split) (g : H.WaveAt m h w)
    {q t} (s : Hit m h H ρ z q t) (n : ¬ Remote D.split m (m.toPhys ρ z)) :
    0 < t := by
  rw [← hs] at n
  exact lt_of_not_ge fun h => n (g.probe.remote s.safe _ (neg_nonneg.mpr h) _ s.pass.symm)

/-! ### Parabolic seam -/

variable (hs : H.split = D.split) (g : H.ParaAt m h)

def Bounded (m : Wedge) (H : Harbor) (h C : ℝ) : Prop :=
  ∀ x, H.safe 2 m h x → ∀ dir, ‖(position H.split m (H.shore 2 dir m h x)).1‖ ≤ C

omit u E in
lemma bounded (g : H.ParaAt m h) : ∃ C, Bounded m H h C := g.probe.radius_bound

include hs

lemma early {s C} (b : Bounded m H h C) (far : C < m.X D ρ z s)
    (d : m.Direct D z s)
    {x dir t} (safe : H.safe 2 m h x)
    (hp : Pass m h (m.toPhys ρ z) (H.shore 2 dir m h x) t) :
    t < m.clock ρ z s := by
  obtain ⟨y, p, rfl⟩ := (u.pass_iff E).mp hp
  have e := b x safe dir
  rw [p, hs, u.norm_along E] at e
  apply u.mono
  by_contra! ge
  have f := (E.collinear.tail.strictMono u.valid d u.r).monotoneOn
    (mem_Ici.mpr (le_refl s)) ge ge
  exact (far.trans_le f).not_ge e

include g

lemma nonpos {s C} (b : Bounded m H h C) (far : C < m.X D ρ z s)
    (d : m.Direct D z s)
    {q t} (hp : Hit m h H ρ z q t)
    (wait : 0 < q.1 → m.clock ρ z s - t < H.duration 2 (m, h, onCol q)) :
    q.1 ≤ 0 := by
  by_contra! pos
  have d' := hp.pass.trans (g.wind hp.safe pos) u.pos
  have e := u.early E hs b far d (g.safe_phase hp.safe _) d'
  exact (sub_lt_iff_lt_add'.mp (wait pos)).not_ge e.le

omit u E in
lemma para_escape {q t} (hp : Hit m h H ρ z q t) (n : q.1 ≤ 0) :
    ∃ w r, Escape D.split m h (m.toPhys ρ z) .future w r ∧
      binaryAction D.split m h w = q.1 + binaryAction D.split m h 0 := by
  obtain ⟨w, r, a, b⟩ := g.binding hp.safe n .future
  rw [← hs, add_comm]
  exact ⟨w, r, a.pass hp.pass.symm, b⟩

lemma para_action (d : m.Escape D z)
    {q t} (hp : Hit m h H ρ z q t) (n : q.1 ≤ 0) :
    binaryAction D.split m h (m.speed D ρ z) = q.1 + binaryAction D.split m h 0 := by
  obtain ⟨w, r, a, b⟩ := para_escape hs g hp n
  rwa [u.speed_unique E a d]

lemma para_neg (hh : h < 0) (d : m.Escape D z)
    {q t} (hp : Hit m h H ρ z q t) (n : q.1 ≤ 0) :
    q.1 < 0 ↔ m.Hyper D z := by
  have k := binaryAction_lt_iff D.split u.pos (u.limits E d).nonneg
    (show 0 ≤ (0:ℝ) from le_rfl) (neg_bound hh _) (neg_bound hh _)
  rw [u.para_action E hs g d hp n, add_lt_iff_neg_right] at k
  rwa [u.hyper hh d]

lemma para_detect (hh : h < 0) (d : m.Escape D z) (v : m.speed D ρ z = 0) :
    ∃ β t, Hit m h H ρ z (0, β) t := by
  obtain ⟨C, b⟩ := bounded g
  have e := g.probe.detect
  rw [hs, ← congrArg (Probe.filter 2 D.split m h) v] at e
  have p := u.probe E d (neg_bound hh _) e
  have f := (u.limits E d).tendsto_X.eventually (eventually_gt_atTop C)
  obtain ⟨s, d0⟩ := d
  obtain ⟨s', ⟨_, ⟨b', β, t, g0, _, wait, hp⟩, pass⟩, far, ge⟩ :=
    (p.and_eventually (f.and (eventually_ge_atTop s))).exists
  have hit : Hit m h H ρ z (b', β) (m.clock ρ z s' + -t) :=
    ⟨g0, pass.trans hp.symm u.pos⟩
  have n := u.nonpos E hs g b far (d0.mono ge) hit (by
    intro pos
    simpa only [sub_add_eq_sub_sub, sub_self, zero_sub, neg_neg] using! wait pos)
  have eq := u.para_action E hs g d0.escape hit n
  rw [v] at eq
  have : b' = 0 := by vector [eq]
  exact ⟨β, _, this ▸ hit⟩

lemma remote {q t} (hp : Hit m h H ρ z q t) (n : q.1 ≤ 0)
    {s} (ge : t ≤ m.clock ρ z s) : Remote D.split m (m.along ρ z s) := by
  rw [← hs]
  exact g.probe.remote hp.safe (-t + m.clock ρ z s)
    (by rw [add_comm, ← sub_eq_add_neg]; exact sub_nonneg.mpr ge)
    (fun h => (n.not_gt h).elim) _ (hp.pass.symm.trans (u.pass E s) u.pos)

lemma para_late {q t} (hp : Hit m h H ρ z q t) (n : q.1 ≤ 0)
    (nr : ¬ Remote D.split m (m.toPhys ρ z)) : 0 < t := by
  by_contra! neg
  have r := u.remote E hs g hp n (neg.trans_eq (m.clock_zero ρ z).symm)
  rw [Wedge.along_zero] at r
  exact nr r

/-- Local dichotomy for any varying hit near a seam crossing.

The cut s is chosen after the last mark with strict inequality, or
on the arm. Choose also S much larger than s for the test against
a possible return. -/
theorem classify {s} (d : m.Direct D z s)
    (n : ¬ m.Contact D.other (m.flow z s))
    {β t} (a : H.safe 2 m h (onCol (0, β)))
    {ι : Type*} {l : Filter ι} {R T : ι → ℝ} {Z : ι → State} {P : ι → Plane}
    (hr : Tendsto R l (𝓝 ρ)) (hz : Tendsto Z l (𝓝 z))
    (hp : Tendsto P l (𝓝 (0, β))) (ht : Tendsto T l (𝓝 t)) :
    ∀ᶠ i in l, Here m h (R i) (Z i) → Hit m h H (R i) (Z i) (P i) (T i) →
      (m.Direct D (Z i) s ↔ (P i).1 ≤ 0) := by
  obtain ⟨C, b⟩ := bounded g
  have a0 := u.limits E d.escape
  obtain ⟨S, far, late, ge⟩ := ((a0.tendsto_X.eventually (eventually_gt_atTop C)).and
    ((a0.tendsto_clock.eventually (eventually_gt_atTop t)).and (eventually_ge_atTop s))).exists
  have clear : ∀ᶠ y in 𝓝 z, ∀ t ∈ Icc s S, ¬ m.Contact D.other (m.flow y t) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t e => ?_
    exact (u.valid.tendsto_flow tendsto_const_nhds (continuous_fst.continuousAt (x := (z, t)))
      continuousAt_snd).eventually
      ((m.isClosed_contact D.other).isOpen_compl.eventually_mem (show ¬ _ by
        rcases e.1.eq_or_lt with rfl | g
        exact n
        exact d.clear _ g))
  obtain ⟨B, hB⟩ := exists_gt (m.clock ρ z S - t)
  have w := eventually_nhdsWithin_iff.mp ((g.tends a rfl).eventually (eventually_gt_atTop B))
  have dur : ∀ᶠ i in l, 0 < (P i).1 → B < H.duration 2 (m, h, onCol (P i)) :=
    ((tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds
      (onCol.continuous.continuousAt.tendsto.comp hp))).eventually w)
  have ct := u.clock hr hz (tendsto_const_nhds (x := S))
  filter_upwards [(u.x D hr hz tendsto_const_nhds).eventually (lt_mem_nhds far),
    ht.eventually_lt ct late, hz.eventually clear, dur, (ct.sub ht).eventually (gt_mem_nhds hB)]
    with i far late clear dur e v hit
  constructor
  · intro yes
    exact v.nonpos E hs g b far (yes.mono ge) hit (fun p => e.trans (dur p))
  · intro neg
    obtain ⟨_, _, esc, _⟩ := para_escape hs g hit neg
    refine v.direct E esc fun t gt => ?_
    rcases le_total t S with le | ge
    · exact clear t ⟨gt.le, le⟩
    exact v.clear_remote E (v.remote E hs g hit neg (late.le.trans (v.mono.monotone ge)))

end Here

end OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Gate.Shore

/-!
# Gates: shore sampling, and isolation of double parabolic gates

At each half-parabolic gate there is a leg to the future shore; the
signed binding there controls hyperbolic and parabolic marks locally.
Locally the half-parabolic locus has analytic parametrization by
phase and analytic defining function.

Follow a simultaneous arc of two such loci, if any. The corresponding
set of phases on the outgoing port is open and closed. But this would
include a phase reached on a trajectory that never had a marked contact,
the phase of an ejection. We formalize this assuming a missed phase,
which will be obtained from a direct ejection.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Gate.Shore

open Filter Set Triple Euler Hol
open scoped Topology ContDiff Matrix.Norms.Operator FastNormed FastBox

variable {m : Wedge} {D M : Wall} {H : Harbor} {h : ℝ} {p : Plane}

lemma base (hm : m.Pos) (hp : 0 < p.1) :
    Here m h (rad m p) (start m M h p) :=
  ⟨rad_pos hm hp, valid_start hm, rfl⟩

variable (E : Euler.Spec) (hm : m.Pos)
include E hm

lemma axis (hp : 0 < p.1) :
    m.middle M h (onCol p) = m.toPhys (rad m p) (start m M h p) := by
  have a := E.middle.axis hm M h _ p.2 (rad_pos hm hp)
  rw [mul_rad hm] at a
  exact a

/-! ### Launches with a hyperbolic end -/

theorem hyper (B : Base.Spec) (g : Hyper m D M h p) :
    ∃ (H : Harbor) (L : ℝ → Leg), H.split = D.split ∧ H.IsWave ∧
      AnalyticAt ℝ (fun u : ℝ × JSect => (L u.1).f u.2) (h, onCol p) ∧
      ∀ᶠ x in 𝓝 (h, p),
        IsLeg m x.1 (m.middle M x.1) (shore H m x.1) (L x.1) x.2 ∧
        (∀ᶠ y in 𝓝 (onCol x.2), H.safe 2 m x.1 (keepSpin (L x.1).f y)) ∧
        ((L x.1).even x.2).1 = action m D M x.1 x.2 := by
  have u := base (h := h) (M := M) hm g.pos
  have s := (m.speed_pos_iff D _ u.r).mpr g.hyper.pos
  have b := u.bound.mpr g.hyper.sq
  obtain ⟨H, hs, w⟩ := B.wave D.split hm s b
  obtain ⟨q, t, a⟩ := u.wave_detect E g.hyper.escape b rfl hs w
  obtain ⟨L, hl, hf⟩ := hyper_leg (middle_deck E.middle hm M h g.pos)
    (axis E hm g.pos ▸ a.pass) a.safe w.toIsWave
  refine ⟨H, L, hs, w.toIsWave, hl, ?_⟩
  filter_upwards [g.eventually hm E.collinear.tail, hf] with x g f
  have u := base (h := x.1) (M := M) hm g.pos
  refine ⟨f.1, f.2, u.wave_action E g.hyper.escape hs w.toIsWave
    ⟨f.1.keep ▸ f.2.self_of_nhds, axis E hm g.pos ▸ f.1.pass⟩⟩

/-! ### Parabolic half-gates -/

def Portal (m : Wedge) (M : Wall) (h : ℝ) (H : Harbor) (p : Plane) (β : ℝ) : Prop :=
  ∃ t, Hit m h H (rad m p) (start m M h p) (0, β) t

private lemma mark (g : Marked m D M h p) :
    ∃ s, m.Direct D (start m M h p) s ∧
      (¬ m.Contact D.other (m.flow (start m M h p) s)) ∧
      ∀ᶠ q in 𝓝 p,
        Marked m D M h q ↔ m.Direct D (start m M h q) s := by
  obtain ⟨pos, t, mk, d⟩ := g
  obtain ⟨s, gt⟩ := exists_gt t
  refine ⟨s, d.mono gt.le, d.clear _ gt, ?_⟩
  filter_upwards [continuousAt_fst.eventually (lt_mem_nhds pos),
    (continuous_shape m h).continuousAt.eventually
      (E.collinear.gates.local_test hm mk d gt)] with q pos e
  exact (and_iff_right pos).trans e

omit E hm in
lemma tendsto_start (m : Wedge) (M : Wall) (h : ℝ) (p : Plane) :
    ContinuousAt (start m M h) p :=
  (continuous_start m M).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)

variable (hh : h < 0) (hs : H.split = D.split) (w : H.ParaAt m h)
include hh hs w

lemma exists_portal (g : HalfPara m D M h p) :
    ∃ β, Portal m M h H p β := by
  have u := base (h := h) (M := M) hm g.1.1
  have d := g.1.2.escape
  exact u.para_detect E hs w hh d (E.collinear.tail.speed_zero u.valid d
    (fun h => g.2 ⟨g.1.1, h⟩) (u.qneg hh).le _)

omit hh in
lemma hit_pos (g : Marked m D M h p) {β t}
    (hp : Hit m h H (rad m p) (start m M h p) (0, β) t) : 0 < t := by
  have u := base (h := h) (M := M) hm g.1
  obtain ⟨s, mk, _⟩ := g.2
  by_contra! n
  have e := n.trans ((m.clock_zero ..).symm.trans_le (u.mono.monotone mk.nonneg))
  exact u.clear_remote E (u.remote E hs w hp (le_refl 0) e) mk.contact

variable [QALaws]

lemma paraLeg (g : Marked m D M h p) {β} (hp : Portal m M h H p β) :
    ∃ L K, ParaLeg m D M h H L K p ∧ L.even p = (0, β) := by
  have a := middle_deck E.middle hm M h g.1
  obtain ⟨t, hp⟩ := hp
  obtain ⟨L, K, l, pq, time⟩ := toShore a (axis E hm g.1 ▸ hp.pass) hp.safe
  have b := congrArg Prod.fst pq
  refine ⟨L, K, ⟨l, b, time.symm ▸ hit_pos E hm hs w g hp, ?_, fun _ k => backward_qa a l k b⟩, pq⟩
  obtain ⟨s, d, n, em⟩ := mark E hm g
  have u := base (h := h) (M := M) hm g.1
  have c := u.classify E hs w d n hp.safe
    ((smooth_rad m).continuous.continuousAt) (tendsto_start m M h p)
    (show Tendsto L.even (𝓝 p) (𝓝 (0, β)) from pq ▸ l.leg.even.continuousAt)
    l.leg.time.continuousAt
  filter_upwards [em, c, continuousAt_fst.eventually (lt_mem_nhds g.1), l.eventually]
    with q em c pos l
  have u := base (h := h) (M := M) hm pos
  have hp : Hit m h H (rad m q) (start m M h q) (L.even q) (L.time q) :=
    ⟨l.safeCol, axis E hm pos ▸ l.leg.pass⟩
  have e := em.trans (c u hp)
  have neg (n : (L.even q).1 ≤ 0) : (L.even q).1 < 0 ↔ Hyper m D M h q := by
    rw [u.para_neg E hs w hh (e.mpr n).2.escape hp n]
    exact ⟨fun d => ⟨pos, d⟩, fun g => g.hyper⟩
  refine ⟨e, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨g, ng⟩
    have n := e.mp g
    exact le_antisymm n (not_lt.mp fun h => ng ((neg n).mp h))
  · intro z
    exact ⟨e.mpr z.le, fun g => z.not_lt ((neg z.le).mpr g)⟩
  · intro n
    exact ⟨(neg n.le).mp n, u.para_action E hs w (e.mpr n.le).2.escape hp n.le⟩

lemma para (g : HalfPara m D M h p) :
    ∃ L K, ParaLeg m D M h H L K p := by
  obtain ⟨_, hp⟩ := exists_portal E hm hh hs w g
  obtain ⟨L, K, l, _⟩ := paraLeg E hm hh hs w g.1 hp
  exact ⟨L, K, l⟩

private lemma zero_locus (g : HalfPara m D M h p) :
    ∃ f : Plane → ℝ, AnalyticAt ℝ f p ∧
      ∀ᶠ q in 𝓝 p, HalfPara m D M h q ↔ f q = 0 := by
  obtain ⟨L, K, l⟩ := para E hm hh hs w g
  obtain ⟨f, u, hf, hu, one, eq⟩ := proxy l.toToShore l.binding
    (para_curve (middle_deck E.middle hm M h g.1.1) l.toToShore w l.binding)
  refine ⟨f, hf, ?_⟩
  filter_upwards [l.classify, eq, hu.continuousAt.eventually_ne
    (show u p ≠ 0 from one.symm ▸ one_ne_zero)] with q c eq ne
  rw [sub_zero] at eq
  rw [c.2.1, eq, mul_eq_zero, or_iff_left ne]

/-! ### Propagation along the seam -/

private lemma propagate (gd : p ∈ doubles m D M h)
    (ga : AccPt p (𝓟 (doubles m D M h)))
    {β} (hp : Portal m M h H p β) :
    ∀ᶠ y in 𝓝 β, ∃ q, AccPt q (𝓟 (doubles m D M h)) ∧ Portal m M h H q y := by
  obtain ⟨f, hf, e⟩ := zero_locus E hm hh hs w gd.2
  obtain ⟨L, K, l, c⟩ := paraLeg E hm hh hs w gd.1.1 hp
  let rise (y : ℝ) := K.even (0, y)
  have a : AnalyticAt ℝ rise β := by
    have t := para_curve (middle_deck E.middle hm M h gd.1.1.1) l.toToShore w l.binding
    rw [c] at t
    exact t
  have r : rise β = p := by unfold rise; rw [← c]; exact l.back_even.1
  have t : Tendsto rise (𝓝 β) (𝓝 p) := r ▸ a.continuousAt
  let d (y : ℝ) := f (reverse (rise y))
  have hd : AnalyticAt ℝ d β := by unfold d; cd [hf, a, smooth_reverse]; rw [r]
  have phase : Tendsto (fun x => (L.even x).2) (𝓝 p) (𝓝 β) :=
    (show Tendsto L.even (𝓝 p) (𝓝 (0, β)) from c ▸ l.leg.even.continuousAt).snd_nhds

  -- Every nearby double lies on the curve and witnesses a zero.
  have zeros : ∀ᶠ y in 𝓝 β, d y = 0 := by
    apply hd.frequently_zero_iff_eventually_zero.mp
    intro neg
    have er := smooth_reverse.continuous.continuousAt.eventually e
    apply accPt_iff_frequently.mp ga
    filter_upwards [phase.eventually (eventually_nhdsWithin_iff.mp neg),
      l.classify, l.eventually, er] with x neg hx k e ⟨ne, g, g'⟩
    have z := hx.2.1.mp g
    have eq : rise (L.even x).2 = x := by unfold rise; rw [← z]; exact k.back_even.1
    have n : (L.even x).2 ≠ β := fun b => ne (eq.symm.trans ((congrArg rise b).trans r))
    exact neg n (by unfold d; rw [eq]; exact e.mp g')

  have right := l.right_even
  rw [c] at right
  have right : ∀ᶠ y in 𝓝 β, L.even (rise y) = (0, y) :=
    (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually right
  have ev : ∀ᶠ y in 𝓝 β, rise y ∈ doubles m D M h ∧ Portal m M h H (rise y) y := by
    filter_upwards [t.eventually l.classify,
      (smooth_reverse.continuous.continuousAt.tendsto.comp t).eventually e,
      right, zeros, t.eventually l.eventually] with y c e k z a
    have g := c.2.1.mpr (congrArg Prod.fst k)
    refine ⟨⟨g, e.mpr z⟩, ?_⟩
    exact ⟨_, k ▸ a.safeCol, k ▸ (axis E hm g.1.1 ▸ a.leg.pass)⟩
  have cr : CAt ω rise β :=
    (show ContDiffAt ℝ ω rise β from a.contDiffAt).eventually (by decide)
  filter_upwards [ev.eventually_nhds, right.eventually_nhds, cr] with y ev right a
  refine ⟨rise y, accPt_iff_frequently.mpr ?_, ev.self_of_nhds.2⟩
  intro n
  have e := (a.continuousAt.eventually n).and (ev.and right)
  obtain ⟨z, ne, nz, ez, k⟩ := ((show ∀ᶠ z in 𝓝[≠] y, z ≠ y from
    eventually_mem_nhdsWithin).and (e.filter_mono nhdsWithin_le_nhds)).exists
  exact nz ⟨fun h => ne (congrArg Prod.snd (k.symm.trans
    ((congrArg L.even h).trans right.self_of_nhds))), ez.1⟩

/-! ### Relative closedness for portal hits -/

def track (m : Wedge) (M : Wall) (h : ℝ) (p : Plane) (s : ℝ) :=
  m.along (rad m p) (start m M h p) s

omit hh hs w [QALaws] in
lemma continuous_track (hp : 0 < p.1) (s : ℝ) :
    ContinuousAt (Function.uncurry (track m M h)) (p, s) := by
  have u := base (M := M) (h := h) hm hp
  let F (x : Plane × ℝ) := (m, rad m x.1 * m.R (start m M h x.1) x.2, m.flow (start m M h x.1) x.2)
  have t : Tendsto (fun x => start m M h x.1) (𝓝 (p, s)) (𝓝 (start m M h p)) :=
    (tendsto_start m M h p).tendsto.comp continuousAt_fst
  have ts := continuous_snd.continuousAt (x := (p, s))
  have c : ContinuousAt F (p, s) :=
    tendsto_const_nhds.prodMk_nhds
      ((((smooth_rad m).continuous.comp continuous_fst).continuousAt.tendsto.mul
        (u.valid.tendsto_R tendsto_const_nhds t ts)).prodMk_nhds
        (u.valid.tendsto_flow tendsto_const_nhds t ts))
  refine (E.physical.continuous (F (p, s)) ⟨u.valid.flow s, u.radius_pos s⟩).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨c, ?_⟩)
  filter_upwards [continuous_fst.fst.continuousAt.eventually (lt_mem_nhds hp)] with x hx
  have v := base (M := M) (h := h) hm hx
  exact ⟨v.valid.flow _, v.radius_pos _⟩

omit hh [QALaws] in
private lemma noPortal_near (gd : Marked m D M h p)
    {β} (n : ¬Portal m M h H p β) :
    ∀ᶠ x in 𝓝 (β, p), Marked m D M h x.2 → ¬Portal m M h H x.2 x.1 := by
  obtain ⟨s, d, _, mk⟩ := mark E hm gd
  have u := base (M := M) (h := h) hm gd.1
  obtain ⟨C, b⟩ := Here.bounded w
  obtain ⟨S, far, ge⟩ := (((u.limits E d.escape).tendsto_X.eventually
    (eventually_gt_atTop C)).and (eventually_ge_atTop s)).exists

  let point (y : ℝ) := shore H m h (onCol (0, y))
  have safe : H.safe 2 m h (onCol (0, β)) := w.safe_phase w.safe_zero β
  have pt : ContinuousAt point β := (H.slice safe .future).contDiffAt.continuousAt.tendsto.comp
    (onCol.continuous.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds tendsto_id))
  have clear : ∀ᶠ x in 𝓝 (β, p), ∀ s ∈ Icc 0 S, point x.1 ≠ track m M h x.2 s := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => ?_
    have ne : point β ≠ track m M h p s := fun e =>
      n ⟨_, safe, (u.pass_iff E).mpr ⟨s, e, rfl⟩⟩
    have c1 := continuous_fst.fst.continuousAt (x := ((β, p), s))
    have t := (pt.tendsto.comp c1).prodMk_nhds
      ((continuous_track (M := M) (h := h) E hm gd.1 s).tendsto.comp
        ((continuous_fst.snd.continuousAt (x := ((β, p), s))).prodMk continuous_snd.continuousAt))
    exact t.eventually ((isOpen_ne_fun continuous_fst continuous_snd).eventually_mem ne)

  have f := (u.x D (smooth_rad m).continuous.continuousAt (tendsto_start m M h p)
    tendsto_const_nhds).eventually (lt_mem_nhds far)
  filter_upwards [continuousAt_snd.eventually f, continuousAt_snd.eventually mk, clear]
    with x far mk clear g
  have v := base (M := M) (h := h) hm g.1
  rintro ⟨t, r⟩
  have pos := hit_pos E hm hs w g r
  have es := v.early E hs b far ((mk.mp g).mono ge) r.safe r.pass
  obtain ⟨y, a, rfl⟩ := (v.pass_iff E).mp r.pass
  have ypos := v.mono.lt_iff_lt.mp ((m.clock_zero ..).trans_lt pos)
  exact clear y ⟨ypos.le, (v.mono.lt_iff_lt.mp es).le⟩ a

theorem isolated (hc : IsCompact (doubles m D M h))
    (missing : ∃ β, ∀ p ∈ doubles m D M h, ¬Portal m M h H p β)
    (gd : p ∈ doubles m D M h) : ∀ᶠ q in 𝓝 p, q ∈ doubles m D M h → q = p := by
  by_contra! e
  let S := derivedSet (doubles m D M h)
  let T := {β | ∃ p ∈ S, Portal m M h H p β}
  have ga : p ∈ S := accPt_iff_frequently.mpr (e.mono fun _ h => h.symm)
  have sub : S ⊆ doubles m D M h := (isClosed_iff_derivedSet_subset _).mp hc.isClosed
  have c : IsCompact S := hc.of_isClosed_subset (isClosed_derivedSet _) sub
  have op : IsOpen T := isOpen_iff_mem_nhds.mpr fun _ ⟨p, g, a⟩ =>
    propagate E hm hh hs w (sub g) g a
  have cl : IsClosed T := by
    refine ⟨isOpen_iff_mem_nhds.mpr ?_⟩
    intro β b
    have e : ∀ᶠ y in 𝓝 β, ∀ p ∈ S, Marked m D M h p → ¬Portal m M h H p y :=
      c.eventually_forall_of_forall_eventually fun p g =>
        noPortal_near E hm hs w (sub g).1.1 (fun a => b ⟨p, g, a⟩)
    exact e.mono fun _ h ⟨p, g, a⟩ => h p g (sub g).1.1 a
  obtain ⟨β, g⟩ := exists_portal E hm hh hs w gd.1
  have all : T = univ := (show IsClopen T from ⟨cl, op⟩).eq_univ ⟨β, p, ga, g⟩
  obtain ⟨y, n⟩ := missing
  obtain ⟨p, g, a⟩ := (show y ∈ T from all ▸ mem_univ _)
  exact n p (sub g) a

end OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Gate.Shore

/-!
# The direct ejection crossing

On the Euler ejection curve choose a suitable amplitude on the
boundary of direct escapes of at least the target speed. This is
itself a direct escape at the target speed, so we detect a
port hit there. In view of our tests it's a sign-changing crossing of
the binding level; we use the analytic defining function to see finite
odd order.

To get analyticity it's convenient to start the leg to the port at a
small Euler cut, while doing the actual escape tests at the reference
departure point.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Gate.Shore

open Filter Set Triple Euler Hol
open scoped Topology ContDiff Matrix.Norms.Operator FastNormed FastBox

variable {m : Wedge} {D : Wall} {h r : ℝ}
  (E : Euler.Spec)

structure Leaving (m : Wedge) (r h a : ℝ) : Prop where
  pos : 0 < r
  lt : r < 1
  small : arms.Small .near m (h * r ^ 2) (a * r ^ (m.p - 1))

def succeeds (m : Wedge) (D : Wall) (h r w : ℝ) : Set ℝ :=
  {a | m.Direct D (m.armOut r h a) 0 ∧ w ≤ m.speed D r (m.armOut r h a)}

namespace Leaving
variable {a : ℝ} (g : Leaving m r h a)
include E g

lemma here : Here m h r (m.armOut r h a) :=
  ⟨g.pos, E.ejection.valid g.small, E.ejection.q_eq g.small⟩

lemma eventually : ∀ᶠ b in 𝓝 a, Leaving m r h b :=
  ((continuousAt_const.prodMk (continuousAt_const.prodMk
    (continuousAt_id.mul continuousAt_const))).eventually
    (E.ejection.eventually_small g.small)).mono fun _ e => ⟨g.pos, g.lt, e⟩

lemma continuous : ContinuousAt (m.armOut r h) a :=
  (E.ejection.analytic g.small).continuousAt.tendsto.comp
    (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds
      (tendsto_id.mul tendsto_const_nhds)))

lemma no (D : Wall) {t} (ht : t ≤ 0) :
    ¬ m.Contact D (m.flow (m.armOut r h a) t) := by
  rw [Wedge.armOut, E.ejection.flow g.small ht]
  exact (E.ejection.interior (E.ejection.small_mul g.small
    ⟨m.R_pos _ _, E.ejection.factor_le g.small ht⟩)).not_contact D

lemma near (D : Wall) : ¬ Remote D.split m (m.toPhys r (m.armOut r h a)) := by
  intro c
  have e := (g.here E).norm_along E D 0
  rw [Wedge.along_zero, Wedge.X_zero, Wedge.x] at e
  exact (c.far.trans_eq e).not_gt ((mul_le_of_le_one_right (sq_nonneg _)
    (Real.cos_le_one _)).trans_lt (pow_lt_one₀ g.pos.le g.lt (by decide)))

lemma closed {w} (hx : a ∈ closure (succeeds m D h r w)) :
    a ∈ succeeds m D h r w := by
  have := mem_closure_iff_nhdsWithin_neBot.mp hx
  exact (E.collinear.tail.limit_direct_ge (l := 𝓝[succeeds m D h r w] a)
    (g.continuous E).continuousWithinAt.tendsto g.pos
    tendsto_const_nhds
    (eventually_nhdsWithin_iff.mpr ((g.eventually E).mono fun _ ga d =>
      ⟨(ga.here E).valid, d⟩))).2

lemma hyper_stable (hh : h < 0) (d : m.Direct D (m.armOut r h a) 0)
    (s : 0 < m.speed D r (m.armOut r h a)) :
    (∀ᶠ x in 𝓝 a, m.Direct D (m.armOut r h x) 0) ∧
      ContinuousAt (fun x => m.speed D r (m.armOut r h x)) a := by
  have t := E.collinear.tail
  have u := g.here E
  have v := (u.hyper hh d.escape).mpr s
  refine ⟨?_, ?_⟩
  · filter_upwards [g.eventually E, (g.continuous E).eventually
      (t.open_direct u.valid v d.clear (g.no E _ le_rfl))] with _ g d
    exact d (g.here E).valid
  · conv => lhs; ext; rw [m.speed_eq]
    exact ((t.continuous_speed u.valid v).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨g.continuous E,
        (g.eventually E).mono fun _ g => (g.here E).valid⟩)).div_const _

lemma interior_success (hh : h < 0) {w} (hw : 0 ≤ w)
    (d : m.Direct D (m.armOut r h a) 0)
    (gt : w < m.speed D r (m.armOut r h a)) : a ∈ interior (succeeds m D h r w) :=
  let ⟨ev, c⟩ := g.hyper_stable E hh d (hw.trans_lt gt)
  mem_interior_iff_mem_nhds.mpr ((ev.and (c.eventually (lt_mem_nhds gt))).mono
    fun _ ⟨d, k⟩ => ⟨d, k.le⟩)

end Leaving

private lemma boundary {J S : Set ℝ} (h : IsPreconnected J) (hn : (J ∩ Sᶜ).Nonempty)
    (hp : (J ∩ interior S).Nonempty) :
    ∃ a ∈ J, a ∈ closure S ∧ a ∉ interior S ∧ (∃ᶠ x in 𝓝 a, x ∉ S) ∧
      (∃ᶠ x in 𝓝 a, x ≠ a ∧ x ∈ S) := by
  have c : J ⊆ closure Sᶜ ∪ closure (interior S) := by
    rw [closure_compl]
    intro x _
    exact (em (x ∈ interior S)).elim (fun y => .inr (subset_closure y)) (fun y => .inl y)
  obtain ⟨a, j, n, p⟩ := isPreconnected_closed_iff.mp h _ _ isClosed_closure isClosed_closure c
    (hn.mono (inter_subset_inter_right _ subset_closure))
    (hp.mono (inter_subset_inter_right _ subset_closure))
  have neg : a ∈ (interior S)ᶜ := (closure_compl (s := S)) ▸ n
  exact ⟨a, j, closure_mono interior_subset p, neg, mem_closure_iff_frequently.mp n,
    (mem_closure_iff_frequently.mp p).mono fun x e =>
      ⟨by rintro rfl; exact neg e, interior_subset e⟩⟩

structure Edge (m : Wedge) (D : Wall) (h r w a : ℝ) : Prop extends Leaving m r h a where
  sign : 0 < D.sgn * a
  direct : m.Direct D (m.armOut r h a) 0
  speed : m.speed D r (m.armOut r h a) = w
  fail : ∃ᶠ x in 𝓝 a, x ∉ succeeds m D h r w
  yes : ∃ᶠ x in 𝓝 a, x ≠ a ∧ x ∈ succeeds m D h r w

include E

lemma edge (hm : m.Pos) (D : Wall) (hh : h < 0) {w} (hw : 0 ≤ w) :
    ∃ r a, Edge m D h r w a := by
  obtain ⟨r, hr, P, hP, g, n, d, _, gt⟩ := E.collinear.arms_reach hm D hh w one_pos
  have l {x} (hx : x ∈ Icc 0 P) : Leaving m r h (D.sgn * x) := ⟨hr.1, hr.2, g _ hx⟩
  let J := (D.sgn * ·) '' Icc 0 P
  have c : IsPreconnected J := isPreconnected_Icc.image _
    (continuous_const.mul continuous_id).continuousOn
  have z := left_mem_Icc.mpr hP.le
  have p := right_mem_Icc.mpr hP.le
  obtain ⟨_, ⟨x, hx, rfl⟩, a, ni, f, y⟩ := boundary (S := succeeds m D h r w) c
    ⟨_, mem_image_of_mem _ z, fun h => n h.1⟩
    ⟨_, mem_image_of_mem _ p, (l p).interior_success E hh hw d gt⟩
  obtain ⟨d, s⟩ := (l hx).closed E a
  have sign : 0 < D.sgn * (D.sgn * x) := by
    rw [← mul_assoc, ← sq, D.sgn_sq, one_mul]
    exact hx.1.lt_of_ne (by rintro rfl; exact n d)
  exact ⟨r, D.sgn * x, l hx, sign, d, (s.eq_or_lt.resolve_right
    (fun k => ni ((l hx).interior_success E hh hw d k))).symm, f, y⟩

/-- Missing portal used to rule out arcs of double-parabolic gates. -/
lemma missing (hm : m.Pos) (hh : h < 0) {H : Harbor} (hs : H.split = D.split)
    (g : H.ParaAt m h) (M : Wall) :
    ∃ β, ∀ p ∈ doubles m D M h, ¬Portal m M h H p β := by
  obtain ⟨r, a, e⟩ := edge E hm D hh (le_refl 0)
  have u := e.toLeaving.here E
  obtain ⟨β, t, hp⟩ := u.para_detect E hs g hh e.direct.escape e.speed
  refine ⟨β, ?_⟩
  rintro p gd ⟨t', hp'⟩
  have v := base (h := h) (M := M) hm gd.1.1.1
  obtain ⟨s, mk, _⟩ := gd.1.1.2
  -- A passage to an opposite contact can't be on the ejection orbit.
  obtain ⟨y, f, _⟩ := (u.pass_iff E).mp
    ((hp.pass.trans hp'.pass.symm hm).trans (v.pass E s) hm)
  have opp := (v.zero_iff E _ _).mpr mk.contact
  rw [f, u.zero_iff E] at opp
  rcases le_or_gt y 0 with n | p
  · exact e.toLeaving.no E _ n opp
  · exact e.direct.clear _ p opp

/-! ### Two kinds of target port -/

def Target (m : Wedge) (D : Wall) (h : ℝ) (H : Harbor) (w ℓ : ℝ) : Prop :=
  (w = 0 ∧ ℓ = 0 ∧ H.ParaAt m h) ∨
  (0 < w ∧ ℓ = binaryAction D.split m h w ∧ H.WaveAt m h w)

variable {a w ℓ : ℝ} {H : Harbor}

lemma target_hit (hh : h < 0) (hs : H.split = D.split) (g : Target m D h H w ℓ)
    (e : Edge m D h r w a) :
    ∃ q t, Hit m h H r (m.armOut r h a) q t ∧ q.1 = ℓ ∧ 0 < t := by
  have u := e.toLeaving.here E
  have near := e.toLeaving.near E D
  rcases g with ⟨rfl, rfl, g⟩ | ⟨_, rfl, g⟩
  · obtain ⟨β, t, f⟩ := u.para_detect E hs g hh e.direct.escape e.speed
    exact ⟨_, _, f, rfl, u.para_late E hs g f (le_refl 0) near⟩
  · obtain ⟨q, t, f⟩ := u.wave_detect E e.direct.escape (neg_bound hh _) e.speed hs g
    refine ⟨q, t, f, ?_, Here.wave_late hs g f near⟩
    rw [u.wave_action E e.direct.escape hs g.toIsWave f, e.speed]

lemma target_level (hh : h < 0) (hs : H.split = D.split) (g : Target m D h H w ℓ)
    (e : Edge m D h r w a) {z : ℝ → Plane} {t : ℝ → ℝ}
    (c : ContinuousAt z a) (ca : (z a).1 = ℓ) (ct : ContinuousAt t a)
    (s : ∀ᶠ b in 𝓝 a, Hit m h H r (m.armOut r h b) (z b) (t b)) :
    ∀ᶠ b in 𝓝 a, b ∈ succeeds m D h r w ↔ (z b).1 ≤ ℓ := by
  have u := e.toLeaving.here E
  rcases g with ⟨rfl, rfl, g⟩ | ⟨w, rfl, g⟩
  · have y : z a = (0, (z a).2) := Prod.ext ca rfl
    have k := u.classify E hs g e.direct (e.toLeaving.no E _ le_rfl)
      (show H.safe 2 m h (onCol (0, (z a).2)) by rw [← y]; exact s.self_of_nhds.safe)
      tendsto_const_nhds (e.toLeaving.continuous E) (by rw [← y]; exact c) ct
    filter_upwards [e.toLeaving.eventually E, k, s] with b p k h
    have v := p.here E
    exact ((and_iff_left_of_imp fun d => (v.limits E d.escape).nonneg)).trans (k v h)
  · filter_upwards [e.toLeaving.eventually E, s, (e.toLeaving.hyper_stable E hh e.direct
      (e.speed.symm ▸ w)).1] with b p s d
    have v := p.here E
    rw [v.wave_action E d.escape hs g.toIsWave s, ← not_lt,
      binaryAction_lt_iff _ v.pos w.le (v.limits E d.escape).nonneg
        (neg_bound hh _) (neg_bound hh _), not_lt]
    exact and_iff_right d

/-! ### Finite odd order -/

omit E in
private lemma crossing {b f u : ℝ → ℝ}
    (hf : AnalyticAt ℝ f a) (hu : CAt ∞ u a) (ha : u a ≠ 0)
    (h : ∀ᶠ x in 𝓝 a, b x = f x * u x)
    (p : ∃ᶠ x in 𝓝 a, 0 < b x)
    (q : ∃ᶠ x in 𝓝 a, x ≠ a ∧ b x ≤ 0) : OddZero b a := by
  have n : ¬ ∀ᶠ x in 𝓝 a, f x = 0 := by
    intro g
    apply p
    filter_upwards [h, g] with x e g
    simp [e, g]
  obtain ⟨d, g, hg, g0, e⟩ := hf.exists_eventuallyEq_pow_smul_nonzero_iff.mpr n
  let v x := g x * u x
  have v0 : v a ≠ 0 := mul_ne_zero g0 ha
  have hc : CAt ∞ v a := by unfold v; cd [hg, hu]
  have k : ∀ᶠ x in 𝓝 a, b x = (x - a) ^ d * v x := by
    filter_upwards [h, e] with x h e
    rw [h, e, smul_eq_mul, mul_assoc]
  refine ⟨d, ?_, v, v0, hc.and k⟩
  by_contra n
  have ev := Nat.not_odd_iff_even.mp n
  rcases v0.lt_or_gt with l | l
  · apply p
    filter_upwards [k, hc.continuousAt.eventually (gt_mem_nhds l)] with x k v
    rw [k]
    exact not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (ev.pow_nonneg _) v.le)
  · apply q
    filter_upwards [k, hc.continuousAt.eventually (lt_mem_nhds l)] with x k v
    rw [k]
    rintro ⟨ne, n⟩
    exact n.not_gt (mul_pos (ev.pow_pos (sub_ne_zero.mpr ne)) v)

/-! ### Leg variation starting at a small Euler slice -/

abbrev cut (m : Wedge) (ρ : ℝ) : ℝ → Deck := m.frame.slice .future ρ

lemma cut_deck (hm : m.Pos) {ρ : ℝ} {p : Plane}
    (k : m.frame.On ρ h 0 (0, p)) :
    DeckAt ω m (cut m ρ) h p := by
  have g := E.frame.frame hm
  have c : CAt ω (fun x : Q => (ρ, x)) (h, onCol p) := by cd
  have ev := c.continuousAt.eventually (g.eventually_on k)
  exact ⟨le_top, c.chainTo ((g.analytic_slice .future k).contDiffAt.eventually (by decide)),
    ev.mono (fun _ t => ⟨_, g.sliceAt _ t⟩),
    ev.mono (fun _ t => g.slice_mirror .future m.frame_real t)⟩

lemma vary [QALaws] (g : Target m D h H w ℓ) (e : Leaving m r h a)
    {q t₀} (hp : Hit m h H r (m.armOut r h a) q t₀) (q0 : q.1 = ℓ) :
    ∃ (z : ℝ → Plane) (t f u : ℝ → ℝ), z a = q ∧ t a = t₀ ∧ CAt ∞ z a ∧
      AnalyticAt ℝ f a ∧ CAt ∞ u a ∧ u a = 1 ∧
      ∀ᶠ x in 𝓝 a, Hit m h H r (m.armOut r h x) (z x) (t x) ∧
        ContinuousAt t x ∧ (z x).1 - ℓ = f x * u x := by
  have hm := (e.here E).pos
  -- Insert an earlier cut between ejection and reference point.
  have c := E.armCut
  obtain ⟨ρ, ⟨k, cutPass⟩, ev⟩ := ((c.to_ref e.pos e.small).and
    (c.eventually_small hm h a).curry).exists
  let P (x : ℝ) := (armCuts.armAt .future m ρ h x).2
  have cp : CAt ω P a := by
    unfold P
    cd [c.analyticAt .future ev.self_of_nhds]
  have col : ∀ᶠ x in 𝓝 a, armCuts.armAt .future m ρ h x = (0, P x) :=
    ev.mono fun x s => Prod.ext (c.center_zero .future s.2) rfl
  have ac := cut_deck E hm (col.self_of_nhds ▸ c.on_cut .future ev.self_of_nhds)
  have link : ∀ᶠ x in 𝓝 a, Pass m h (cut m ρ h (onCol (P x)))
      (m.toPhys r (m.armOut r h x)) (k x) := by
    filter_upwards [col, cutPass] with x col g
    rw [col] at g
    exact g.2.2
  obtain ⟨L, K, l, z0, t0⟩ := toShore ac (link.self_of_nhds.trans hp.pass hm) hp.safe
  have b : (L.even (P a)).1 = ℓ := (congrArg Prod.fst z0).trans q0
  have curve : AnalyticAt ℝ (fun y => K.even (ℓ, y)) (L.even (P a)).2 := by
    rcases g with ⟨_, rfl, g⟩ | ⟨_, _, g⟩
    · exact para_curve ac l g b
    · rw [← b]
      exact wave_curve ac l g.toIsWave
  obtain ⟨f, u, hf, hu, ua, eq⟩ := proxy l b curve
  have cp' := cp.of_le (show ∞ ≤ ω from le_top)
  refine ⟨L.even ∘ P, fun x => -k x + L.time (P x), f ∘ P, u ∘ P, z0,
    by simp only [t0, neg_add_cancel_left], cp'.chainTo l.leg.even,
    hf.comp cp.self_of_nhds.analyticAt, cp'.chainTo hu, ua, ?_⟩
  filter_upwards [link, cutPass, cp.continuousAt.eventually (l.eventually.and eq),
    cp] with x hp s cpx cx
  exact ⟨⟨cpx.1.safeCol, hp.symm.trans cpx.1.leg.pass hm⟩,
    s.1.neg.add (cpx.1.leg.time.continuousAt.comp cx.continuousAt), cpx.2⟩

theorem arm [QALaws] (hm : m.Pos) (hh : h < 0) (hs : H.split = D.split)
    (g : Target m D h H w ℓ) :
    ∃ a z, 0 < D.sgn * a ∧ OnArm m h H ℓ a z := by
  have n : 0 ≤ w := g.elim (fun h => h.1.ge) (fun h => h.1.le)
  obtain ⟨r, a, e⟩ := edge E hm D hh n
  obtain ⟨q, t₀, hp, q0, pos⟩ := target_hit E hh hs g e
  obtain ⟨z, t, f, u, z0, t0, c, hf, hu, ua, v⟩ := vary E g e.toLeaving hp q0
  have eq : (z a).1 = ℓ := by rw [z0, q0]
  have ct := v.self_of_nhds.2.1
  refine ⟨a, z, e.sign, eq, ?_, c, v.mono (fun _ h => h.1.safe), ?_⟩
  · have d := target_level E hh hs g e c.continuousAt eq ct (v.mono fun _ h => h.1)
    exact crossing hf hu (ua.symm ▸ one_ne_zero) (v.mono fun _ h => h.2.2)
      ((e.fail.and_eventually d).mono fun _ h =>
        sub_pos.mpr (not_le.mp (h.2.not.mp h.1)))
      ((e.yes.and_eventually d).mono fun _ h =>
        ⟨h.1.1, sub_nonpos.mpr (h.2.mp h.1.2)⟩)
  · have p := ct.eventually (lt_mem_nhds (pos.trans_eq t0.symm))
    filter_upwards [v.eventually_nhds, p.eventually_nhds, e.toLeaving.eventually E] with b v p g
    filter_upwards [E.armCut.to_ref g.pos g.small, (E.armCut.eventually_small hm h b).curry]
      with ρ k s
    obtain ⟨t', t'v⟩ := k
    refine ⟨fun x => t' x + t x, ?_⟩
    filter_upwards [v, p, t'v, s] with c v p k s
    exact ⟨k.1.add v.2.1, add_pos k.2.1 p, s, k.2.2.trans v.1.pass hm⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Gate.Shore

/-! # Assembly -/

public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Gate

theorem shoreSpec (E : Euler.Spec) (B : Base.Spec) : ShoreSpec := by
  let := B.qa
  constructor
  · intro m D M h p hm g
    exact Shore.hyper E hm B g
  · intro m D M h p hm hh H hs w g
    exact Shore.para E hm hh hs w g
  · intro m D M h p hm hh hc g
    obtain ⟨H, hs, w⟩ := B.para D.split hm hh
    exact Shore.isolated E hm hh hs w hc (Shore.missing E hm hh hs w M) g

theorem directSpec (E : Euler.Spec) (B : Base.Spec) : DirectSpec := by
  let := B.qa
  constructor
  · intro m hm h hh D H hs w
    exact Shore.arm E hm hh hs (w := 0) (.inl ⟨rfl, rfl, w⟩)
  · intro m hm h v hh hv D H hs w
    exact Shore.arm E hm hh hs (.inr ⟨hv, rfl, w⟩)

end OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Gate
