module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Orr.Span
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RunOps
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Orr.SmoothBiases
import OAI.Analysis.AsymptoticField.RawContraction


open OAI.Analysis.AsymptoticField GaugeSpace
open OAI.Analysis.NormEstimates
open scoped MovingDomain

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.Orr

open Analysis.AsymptoticField MovingDomain Set Matrix Filter
open scoped FastNormed FastCol Matrix.Norms.Elementwise FastMatrix Topology

section

-- Private helpers all used with the same analytic hypotheses; keep them uniform.

variable [Scale]
variable {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {X₀ : ℕ → Type} [Model X X₀]
  [FiniteDimensional 𝓡 X] [ModelVectorSpace X X₀]
variable {k : Run X} {p : 𝓡 × X}

namespace Clearance

/-! ### Transmission of a signal through one clearance -/

/-- Silences through at least `a`. D may start well before the active
window; to solve on D we will extend by zero to earlier times. -/
structure Stage (k : Run X) (a : 𝓡) (D : Set 𝓡) (V : 𝓡 × X → AsymptoticMatrix3) (H : ℝ) : Prop where
  run : k.Good
  start : a ∈ k.time.dom
  active : k.time.dom ⊆ D
  tail : ∀ t ∈ D, a ≤ t → t ∈ k.time.dom
  old : 1 < H
  dom : ∀ x ∈ k.land.dom, IsOpen D ∧ D.OrdConnected
  quiet : ∀ x ∈ k.land.dom, Silent k V x a

variable {a t : 𝓡} {D : Set 𝓡} {V : 𝓡 × X → AsymptoticMatrix3} {H : ℝ}
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  {Y₀ : ℕ → Type} [Model Y Y₀]

/-- Active price plus causality: if the target vanishes on active times
through t, then `f` vanishes at t. In particular it's zero before the
active window. Applied at each label separately. -/
structure Signal (_st : Stage k a D V H) (f : 𝓡 × X → Y) (A : ℝ) : Prop where
  fee : MovingDomain.LineExtensionBound k.sheet f A
  silent : ∀ x ∈ k.land.dom, ∀ t ∈ D, Silent k V x t → f (t, x) = 0

variable {st : Stage k a D V H} {A B : ℝ} {f : 𝓡 × X → Y}
variable {x : X}

omit [FiniteDimensional 𝓡 X] in
lemma Stage.before (st : Stage k a D V H) (hx : x ∈ k.land.dom) (hl : t ≤ a) :
    Silent k V x t :=
  fun _ hu h => st.quiet x hx _ hu (h.trans hl)

variable [FiniteDimensional 𝓡 Y] [ModelVectorSpace Y Y₀]

omit [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X] in
/-- Regular even outside the active window: glue at the silent interior point a. -/
lemma Signal.row (hf : Signal st f A) (hx : x ∈ k.land.dom) :
    RegularOn (fun t => f (t, x)) D := by
  obtain ⟨l, r, ⟨hl, hr⟩, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (st.run.time.open_dom.mem_nhds st.start)
  refine regularOn_split (st.dom x hx).1.uniqueDiffOn NearlyInternalOn.id continuousOn_id hl ?_ ?_
  · exact (RegularOn.const 0).congr (fun _ ht => hf.silent x hx _ ht.1 (st.before hx ht.2.le))
  · apply ((hf.fee.comp (k.row hx)).reg st.run.time).mono
    rintro t ⟨ht, lt⟩
    exact (lt_or_ge t a).elim (fun ta => sub ⟨lt, ta.trans hr⟩) (st.tail t ht)

omit [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X] in
/-- Contract in `LineExtensionBound` on the active window. Signal silence persists
pointwise under iteration and limit, so the equation also holds on D. -/
lemma picard [CompleteSpace Y] (ha : 0 ≤ A) {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (T : (𝓡 × X → Y) → (𝓡 × X → Y))
    (stay : ∀ {f}, Signal st f A → Signal st (T f) A)
    (shrink : ∀ {f g B}, Signal st f A → Signal st g A →
      MovingDomain.LineExtensionBound k.sheet (f - g) B →
      MovingDomain.LineExtensionBound k.sheet (T f - T g) (B * q)) :
    ∃ w, Signal st w A ∧ ∀ x ∈ k.land.dom, ∀ t ∈ D, w (t, x) = T w (t, x) := by
  have stat : ∃ w, Signal st w A ∧
    MovingDomain.LineExtensionBound k.sheet w A ∧ EqOn (T w) w k.sheet.dom := by
    have start : Signal st (0 : 𝓡 × X → Y) A :=
      ⟨(LineExtensionBound.zero _).mono ha, fun _ _ _ _ _ => rfl⟩
    refine raw_contraction (P := fun f => Signal st f A)
      (B := MovingDomain.LineExtensionBound k.sheet) (C := 1)
      (fun _ _ _ _ x y le => x.sub_same (y.mono le))
      (fun _ _ _ l _ hp => (l.bound hp).trans_eq (one_mul _).symm)
      (fun _ _ _ fees lim => LineExtensionBound.uniform_seq fees lim tendsto_const_nhds)
      start (fun _ x => stay x) ?_ ha (stay start).fee hq hq1
      (fun _ _ _ x y _ => shrink x y)
    intro u hu fees _ w lim
    refine ⟨LineExtensionBound.uniform_seq fees lim tendsto_const_nhds, ?_⟩
    intro x hx t ht z
    simp [w, (hu _).silent x hx t ht z]
    exact tendsto_const_nhds.limUnder_eq
  obtain ⟨w, sw, _, fix⟩ := stat
  refine ⟨w, sw, fun x hx t ht => ?_⟩
  rcases le_total t a with l | l
  · have z := st.before hx l
    rw [sw.silent x hx t ht z, (stay sw).silent x hx t ht z]
  exact (fix ⟨st.tail t ht l, hx⟩).symm

variable {c : Clearance X} {S : 𝓡 × X → AsymptoticMatrix3} {w : 𝓡 × X → AsymptoticVector3}

/-- Passage of a stress through the clearance stroke. -/
def pass (c : Clearance X) (S : 𝓡 × X → AsymptoticMatrix3) (p : 𝓡 × X) :=
  c.send p.2 (fun t => S (t, p.2)) p.1

def bar (a : 𝓡) (f : 𝓡 × X → Y) (p : 𝓡 × X) :=
  intervalIntegral a p.1 fun t => f (t, p.2)

lemma Signal.bar_timed (hf : Signal st f A) :
    MovingDomain.Duty st.run.ok {fun _ => (1, 0)} (bar a f) A :=
  st.run.prim_duty st.start hf.fee

omit [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 Y] [FiniteDimensional 𝓡 X] in
lemma Signal.bar_zero (hf : Signal st f A) (hx : x ∈ k.land.dom)
    (ht : t ∈ D) (z : Silent k V x t) : bar a f (t, x) = 0 := by
  have e : EqOn (fun u => f (u, x)) (fun _ => 0) (uIcc a t) := by
    refine fun u hu => hf.silent x hx u ((st.dom x hx).2.uIcc_subset (st.active st.start) ht hu) ?_
    exact (le_max_iff.mp hu.2).elim (st.before hx) (fun l _ hv hl => z _ hv (hl.trans l))
  simp [bar, intervalIntegral_congr e]

omit [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X] in
lemma Signal.bar_launch (hf : Signal st f A)
    (h : c.Light k a D H) (hx : x ∈ k.land.dom)
    (ht : t ∈ D) : bar a f (t, x) = intervalIntegral c.launch t (fun u => f (u, x)) := by
  have n := (hf.row hx).ni
  have o := (st.dom x hx).2
  have e := intervalIntegral_add_adjacent (n.mono (o.uIcc_subset (st.active st.start) h.launch))
    (n.mono (o.uIcc_subset h.launch ht))
  change bar a f (c.launch, x) + _ = bar a f (t, x) at e
  rw [← e, hf.bar_zero hx h.launch (st.before hx h.start), zero_add]

/-- Forcing column with an extra tangential projection. -/
def source (c : Clearance X) (S : 𝓡 × X → AsymptoticMatrix3) (p) :=
  (c.tangents p)ᵀ *ᵥ (S p *ᵥ (c.stroke p.2).K p.1)

/-- Clearance velocity iteration. All costs are on tangents;
`tangents` (in the source) and `coupling` include projections.
For signal data we can take primitives starting at a
(priced by `Signal.bar_timed`; cf. `bar_launch` for the change
back to the launch time as required for the stroke). -/
def step (c : Clearance X) (S : 𝓡 × X → AsymptoticMatrix3) (a : 𝓡) (w : 𝓡 × X → AsymptoticVector3)
    (p : 𝓡 × X) :=
  (c.stroke p.2).L p.1 *ᵥ
    (bar a (c.source S) p - c.coupling p *ᵥ bar a w p)

namespace Light

variable (h : c.Light k a D H)
include h

omit [FiniteDimensional 𝓡 X] [ModelVectorSpace X X₀] in
lemma src (hs : Signal st S A) : Signal st (c.source S) (A * H^2) := by
  refine ⟨(h.area.bill.transpose.mulVec (hs.fee.mulVec h.K)).mono
    (by trop [hs.fee.nonneg, st.old]), fun x hx t ht z => ?_⟩
  simp [source, hs.silent x hx t ht z]

lemma timed (hs : Signal st S A) (hw : Signal st w (A * H^3)) :
    MovingDomain.Duty st.run.ok {fun _ => (1, 0)} (c.step S a w) (A * H^3) :=
  ((h.L.bridge _).mulVec ((h.src hs).bar_timed.sub ((h.small.bridge _).mulVec hw.bar_timed))).mono
    (by trop [st.old, hs.fee.nonneg])

lemma solved (hs : Signal st S A) :
    ∃ w, Signal st w (A * H^3) ∧
      ∀ x ∈ k.land.dom, ∀ t ∈ D, w (t, x) = c.step S a w (t, x) := by
  -- Stay in the price ball; contract using the smallness of the coupling.
  refine picard (q := H⁻¹) (by trop [st.old, hs.fee.nonneg]) (by trop [st.old])
    (by trop [st.old]) _ ?_ ?_
  · exact fun hw => ⟨(h.timed hs hw).loan, fun x hx t ht z => by
      simp [step, (h.src hs).bar_zero hx ht z, hw.bar_zero hx ht z]⟩
  · intro f g B hf hg d
    refine (((h.L.bill.mulVec (h.small.bill.mulVec (st.run.prim st.start d))).neg).mono
      (by trop [st.old, d.nonneg])).congr ?_
    rintro ⟨t, x⟩ hp
    have sub := (st.dom x hp.2).2.uIcc_subset (st.active st.start) (st.active hp.1)
    simp only [Pi.sub_apply, step, bar]
    rw [intervalIntegral_sub ((hf.row hp.2).ni.mono sub) ((hg.row hp.2).ni.mono sub), ← mulVec_sub,
      sub_sub_sub_cancel_left, ← mulVec_sub, ← mulVec_neg, ← mulVec_neg, neg_sub]

omit [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X] in
lemma feed_test (hs : Signal st S A) (hx : x ∈ k.land.dom)
    (ht : t ∈ D) {u : AsymptoticVector3} (hu : (c.stroke x).k ⬝ᵥ u = 0) :
    u ⬝ᵥ bar a (c.source S) (t, x) =
      u ⬝ᵥ (c.stroke x).feed c.launch (fun t => S (t, x)) t := by
  have sub := (st.dom x hx).2.uIcc_subset h.launch ht
  rw [(h.src hs).bar_launch h hx ht, Stroke.feed,
    Stroke.dot_intervalIntegral _ (((h.src hs).row hx).ni.mono sub),
    Stroke.dot_intervalIntegral _ (((h.good x hx).column_reg (hs.row hx)).ni.mono sub)]
  refine intervalIntegral_congr (fun _ _ => ?_)
  simp only [source, tangents, plaque, Stroke.column, dotProduct_transpose_mulVec, ← mulVec_mulVec,
    Stroke.projector_fix hu]

omit h [NormedAddCommGroup X] [NormedSpace 𝓡 X] [FiniteDimensional 𝓡 X] in
lemma coupling_test {u z : AsymptoticVector3} (hu : (c.stroke x).k ⬝ᵥ u = 0)
    (hz : (c.stroke x).k ⬝ᵥ z = 0) :
    u ⬝ᵥ (c.coupling (t, x) *ᵥ z) = u ⬝ᵥ ((c.stroke x).B (c.ν x) t *ᵥ z) := by
  have e : (c.plaque x)ᵀ = c.plaque x := by simp [plaque, Stroke.projector]
  rw [coupling, ← mulVec_mulVec, ← mulVec_mulVec, plaque, Stroke.projector_fix hz, ← plaque,
    ← e, dotProduct_transpose_mulVec, plaque, Stroke.projector_fix hu, dotProduct_comm]

omit [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X] in
/-- At the fixed point we get a solution on D: testing against
tangents eliminates the extra projection in the source and
both extra projections in the coupling. -/
lemma tangent (hs : Signal st S A) (hw : Signal st w (A * H^3)) (hx : x ∈ k.land.dom)
    (fix : ∀ t ∈ D, w (t, x) = c.step S a w (t, x)) :
    (c.stroke x).Tangent D c.launch (c.ν x)
      ((c.stroke x).feed c.launch (fun t => S (t, x))) (fun t => w (t, x)) := by
  have tan (t) (ht : t ∈ D) : (c.stroke x).k ⬝ᵥ w (t, x) = 0 := by
    rw [fix t ht, step, Stroke.L_tan]
  refine ⟨hw.row hx, tan, fun t ht u hu => ?_⟩
  have hz := (h.good x hx).intervalIntegral_tan h.launch ht (hw.row hx).ni tan
  rw [fix t ht, step, dotProduct_add, Stroke.test_L ((h.good x hx).det t ht) hu,
    dotProduct_sub, h.feed_test hs hx ht hu, hw.bar_launch h hx ht,
    coupling_test hu hz, sub_add_cancel]

omit [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X] in
/-- Correction stress in the *actual* passage, by uniqueness in D
and tangentiality. -/
lemma corr (hs : Signal st S A) (hw : Signal st w (A * H^3)) (hx : x ∈ k.land.dom)
    (fix : ∀ t ∈ D, w (t, x) = c.step S a w (t, x)) (ht : t ∈ D) :
    (c.pass S - S) (t, x) =
      DifferentialLayer.odot ((c.stroke x).N t) (c.tangents (t, x) *ᵥ w (t, x)) := by
  have tng := h.tangent hs hw hx fix
  have eq := (h.solver x hx).uniq
    ((h.solver x hx).force (h.good x hx) h.launch (hs.row hx)) tng ht
  rw [Pi.sub_apply, pass, send, Stroke.via, eq, tangents, ← mulVec_mulVec,
    plaque, Stroke.projector_fix (tng.tan t ht), add_sub_cancel_left]

/-- Pass a signal forward. In fact the correction stress
isn't just priced, it's priced with a derivative.
First recover a derivative on velocity via the fixed point equation
(in which the original stress only enters under a primitive);
then use the derivative prices on both `N` and the tangential area map. -/
lemma bound (hs : Signal st S A) :
    Signal st (c.pass S) (A * H^5) ∧ Timed k (c.pass S - S) (A * H^5) := by
  obtain ⟨w, hw, fix⟩ := h.solved hs
  have eq (x) (hx : x ∈ k.land.dom) (t) (ht : t ∈ D) :=
    h.corr hs hw hx (fix x hx) ht
  have v : MovingDomain.Duty st.run.ok {fun _ => (1, 0)}
    (fun p => c.tangents p *ᵥ w p) (H * (A * H^3)) :=
    (h.area.bridge _).mulVec ((h.timed hs hw).congr
      (fun _ hp => fix _ hp.2 _ (st.active hp.1)))
  have n := h.N.bridge st.run.ok
  have rate : Timed k (c.pass S - S) (A * H^5) :=
    MovingDomain.Duty.timed
      ((((n.vecMulVec v).add (v.vecMulVec n)).mono (by trop [st.old, hs.fee.nonneg])).congr
      (fun _ hp => eq _ hp.2 _ (st.active hp.1)))
  refine ⟨⟨?_, fun x hx t ht z => ?_⟩, rate⟩
  · rw [← sub_add_cancel (c.pass S) S]
    exact (rate.bill.add hs.fee).mono (by trop [st.old, hs.fee.nonneg])
  · simpa [hs.silent x hx t ht z, hw.silent x hx t ht z, DifferentialLayer.odot] using eq x hx t ht

end Light

/-! ### Pullback of the target -/

/-- Request for stress S, answered up to isotropic stress. -/
structure Ask (st : Stage k a D V H) (S : 𝓡 × X → AsymptoticMatrix3) (A : ℝ) : Prop where
  sig : Signal st S A
  rate : MovingDomain.LineExtensionBound k.sheet (dirDerivWithin univ (1, 0) S) A
  symm : ∀ p ∈ k.sheet.dom, (S p)ᵀ = S p

/-- Stress R answers S with some error. -/
structure Reply (st : Stage k a D V H) (R S : 𝓡 × X → AsymptoticMatrix3) (B E : ℝ) : Prop where
  sig : Signal st R B
  symm : ∀ p ∈ k.sheet.dom, (R p)ᵀ = R p
  error : ∃ e, Signal st e E ∧
    ∀ p ∈ k.sheet.dom, BundleEq (R p) (S p + e p)

/-- Pullback (inverse of passage, for signals). -/
def lift (c : Clearance X) (S : 𝓡 × X → AsymptoticMatrix3) := S - (c.pass S - S)

namespace Light

variable (h : c.Light k a D H)
include h

omit h [NormedAddCommGroup X] [NormedSpace 𝓡 X] [FiniteDimensional 𝓡 X] in
lemma sym (hs : (S p)ᵀ = S p) : (c.pass S p)ᵀ = c.pass S p :=
  (c.stroke p.2).via_symm (S := fun t => S (t, p.2)) (t := p.1) (c.solve p.2) c.launch hs

lemma lift_ask (hs : Ask st S A) : Ask st (c.lift S) (A * H^5) := by
  obtain ⟨s, t⟩ := h.bound hs.sig
  have d := Timed.bridge ⟨hs.sig.fee, hs.rate⟩ st.run.ok
  have f : Timed k (c.lift S) (A * H^5) :=
    MovingDomain.Duty.timed ((d.sub (t.bridge _)).mono (by trop [hs.rate.nonneg, st.old]))
  refine ⟨⟨f.bill, fun x hx t ht z => ?_⟩, f.rate, fun p hp => ?_⟩
  · simp [lift, s.silent x hx t ht z, hs.sig.silent x hx t ht z]
  · have m : (c.pass S p)ᵀ = _ := sym (hs.symm p hp)
    simp [lift, m, hs.symm p hp]

omit h in
/-- Transmission respects the equivalence modulo isotropic stress
(which passes unchanged). -/
lemma via_bundle {s : Stroke} {T ν} (so : s.Solver D a ν T) (ok : s.Good D)
    (ha : a ∈ D) (ht : t ∈ D) {R L : 𝓡 → AsymptoticMatrix3} (hr : RegularOn R D) (hl : RegularOn L D)
    (e : ∀ u ∈ D, BundleEq (R u) (L u)) :
    BundleEq (s.via T a R t) (s.via T a L t) := by
  let g u := R u - L u
  have hg : RegularOn g D := hr.sub hl
  have sum := so.via_add ok ha hg ht hl
  rw [show (fun u => g u + L u) = R from funext fun _ => sub_add_cancel ..] at sum
  unfold BundleEq
  rw [sum, add_sub_cancel_right, so.via_eq_of_normal ok ha hg ht]
  · exact e t ht
  · intro u hu
    obtain ⟨q, eq⟩ := e u hu
    exact ⟨q, by rw [show g u = _ from eq, smul_mulVec, one_mulVec]⟩

/-- To get a reply, pass forward any reply to the pullback. Crucially,
the error budget increases only by a power of H.
Uses linearity and invertibility of passage (see `Solver.via_inverse`). -/
lemma pass_reply (hs : Ask st S A) {R E} (hr : Reply st R (c.lift S) B E) :
    Reply st (c.pass R) S (B * H^5) (E * H^5) := by
  obtain ⟨e, he, hiso⟩ := hr.error
  refine ⟨(h.bound hr.sig).1, fun _ hp => sym (hr.symm _ hp),
    c.pass e, (h.bound he).1, ?_⟩
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  have l := (h.lift_ask hs).sig
  have so := h.solver x hx
  have ok := h.good x hx
  have td := st.active ht
  have inv := so.via_inverse ok h.launch (hs.sig.row hx) td
  change (c.stroke x).via _ _ (fun u => c.lift S (u, x)) t = S (t, x) at inv
  unfold pass send
  rw [← inv, ← so.via_add ok h.launch (l.row hx) td (he.row hx)]
  refine via_bundle so ok h.launch td (hr.sig.row hx) ((l.row hx).add (he.row hx))
    (fun u hu => ?_)
  -- The match extends back in time since all three vanish through a.
  rcases le_total u a with j | j
  · have z := st.before hx j
    exact ⟨0, by simp [l.silent x hx u hu z, he.silent x hx u hu z,
      hr.sig.silent x hx u hu z]⟩
  exact hiso _ ⟨st.tail u hu j, hx⟩

end Light

end Clearance

namespace Pier

/-! ### Answering using the three seats -/

open Clearance

variable {H P A B : ℝ} {D : Set 𝓡}
  {V W S : 𝓡 × X → AsymptoticMatrix3} {x : X} {a t : 𝓡} {st : Stage k a D V H}

/- When a stress is silent in the sense of a signal but only on the
active window (`Still`), pad it by zero to get full silence. -/
def Still (_st : Stage k a D V H) (S : 𝓡 × X → AsymptoticMatrix3) : Prop :=
  ∀ p ∈ k.sheet.dom, Silent k V p.2 p.1 → S p = 0

omit [FiniteDimensional 𝓡 X] [ModelVectorSpace X X₀] in
lemma still (h : Signal st S A) : Still st S :=
  fun _ hp => h.silent _ hp.2 _ (st.active hp.1)

omit [FiniteDimensional 𝓡 X] in
lemma Still.silent (h : Still st S) (hx : x ∈ k.land.dom) (z : Silent k V x t) :
    Silent k S x t :=
  fun _ hu l => h _ ⟨hu, hx⟩ (fun _ hv m => z _ hv (m.trans l))

omit [FiniteDimensional 𝓡 X] in
lemma Still.early (h : Still st S) (x) (hx : x ∈ k.land.dom) : Silent k S x a :=
  h.silent hx (st.quiet x hx)

open Classical in
def pad (k : Run X) (S : 𝓡 × X → AsymptoticMatrix3) (p : 𝓡 × X) :=
  if p ∈ k.sheet.dom then S p else 0

omit [NormedSpace 𝓡 X] [FiniteDimensional 𝓡 X] in
lemma here (hp : p ∈ k.sheet.dom) : pad k S p = S p := ite_eq_left hp

omit [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X] in
lemma signal (h : Still st S)
    (fee : MovingDomain.LineExtensionBound k.sheet S A) : Signal st (pad k S) A :=
  ⟨fee.congr (fun _ hp => here hp), fun _ _ _ _ z => by
    rw [pad]
    split
    · exact h _ ‹_› z
    · rfl⟩

omit [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X] in
lemma request (st : Stage k a D V H) (h : Timed k V A)
    (sym : ∀ p ∈ k.sheet.dom, (V p)ᵀ = V p) : Ask st (pad k V) A :=
  ⟨signal (fun _ hp z => z _ hp.1 le_rfl) h.bill,
    (MovingDomain.Duty.timed ((h.bridge st.run.ok).congr (fun _ hp => here hp))).rate,
    fun _ hp => by rw [here hp]; exact sym _ hp⟩

lemma dev (R S e : AsymptoticMatrix3) (he : BundleEq R (S + e)) :
    R - S - ((R - S).trace / 3) • (1 : AsymptoticMatrix3) =
      e - (e.trace / 3) • (1 : AsymptoticMatrix3) := by
  obtain ⟨q, h⟩ := he
  rw [← sub_sub] at h
  rw [sub_eq_iff_eq_add.mp h]
  rw [trace_add, trace_smul, trace_one, Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul, add_div,
    mul_div_cancel_right₀ _ (NeZero.ne (3 : 𝓡)), add_smul, add_sub_add_left_eq_sub]

omit [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X] in
/-- Read off a small discrepancy in the deviatoric part. -/
lemma deviator (h : Reply st W (pad k V) A B) :
    MovingDomain.LineExtensionBound k.sheet
      (fun p => W p - V p - ((W p - V p).trace / 3) • (1 : AsymptoticMatrix3)) B := by
  obtain ⟨e, s, i⟩ := h.error
  refine LineExtensionBound.congr ?_
    (fun p hp => dev _ _ (e p) (here (S := V) hp ▸ i p hp))
  simp only [div_eq_mul_inv]
  exact s.fee.sub_same (((s.fee.trace.mul (.const _ _)).smul (.const _ _)).mono (by simp))

/-- Densities, depending on label, clock and slope. -/
abbrev Ink (X : Type) := X → 𝓡 → 𝓡 → 𝓡

def spot (w : Pier X) (i : Fin 3) (f : Ink X) :=
  rise (w.seat i) w.mesh (fun _ => w.scroll.beats) f

variable {w : Pier X} {i : Fin 3} {st : Stage k w.scroll.a D V H}

/-- Admissibility and support condition as required in final statement. -/
structure Sold (_st : Stage k w.scroll.a D V H) (i : Fin 3) (f : Ink X) (A : ℝ) : Prop where
  supply : Supply k.land w.scroll.beats.keys
    (fun x => w.scroll.licenses (w.seat i x)) f (w.scroll.price H A)
  silent : ∀ x ∈ k.land.dom, (∀ t ∈ k.time.dom, V (t, x) = 0) → f x = 0

omit [FiniteDimensional 𝓡 X] [ModelVectorSpace X X₀] in
lemma symm (g : w.Green k D P H) {f} (sale : Sold (w := w) st i f A)
    (hp : p ∈ k.sheet.dom) : (w.spot i f p)ᵀ = w.spot i f p := by
  unfold spot rise
  rw [((g.stamp i).scene _ hp.2).deliver (c := w.scroll.beats) (f := f p.2) (ni_slowBeats _)
    (sale.supply.ni.comp ((NearlyInternalOn.const p.2).prod NearlyInternalOn.id)
      (fun _ hz => ⟨hp.2, hz⟩))
    (st.active hp.1)]
  have aux (s : Seat) (t col tr) : (s.tensor t col tr)ᵀ = s.tensor t col tr := by
    simp only [Seat.tensor, transpose_add, transpose_smul, transpose_vecMulVec]
    rw [add_comm (vecMulVec _ _)]
  exact aux ..

/-- Buy one piece S (axis condition, exact balance) via `buySlow`.
Actual stress `spot` is a signal, close to S on active times. -/
lemma one (g : w.Green k D P H)
    (h : Timed k S A) (z : Still st S)
    (shape : ∀ p ∈ k.sheet.dom,
      (S p)ᵀ = S p ∧ S p *ᵥ w.flag.axis i p = 0 ∧
      Stroke.bill k.time.dom (fun t => w.flag.grad (t, p.2)) (fun t => S (t, p.2)) p.1 = 0) :
    ∃ f, Sold (w := w) st i f (H^100 * A) ∧
      Signal st (w.spot i f) (H^1000 * A) ∧
      MovingDomain.LineExtensionBound k.sheet (w.spot i f - S) (H^1000 * (‖w.scroll.delay‖ * A)) := by
  have G := g.stamp i
  have off : MovingDomain.LineExtensionBound k.sheet (offAxis (w.seat i) S) 0 := by
    refine (LineExtensionBound.zero _).congr (fun p hp => ?_)
    have v := (G.scene _ hp.2).valid _ (st.active hp.1)
    exact Seat.plane_read v (by rw [g.axis i p hp]; exact (shape p hp).2.1)
  have money : MovingDomain.LineExtensionBound k.sheet (deficit (w.seat i) k S) 0 := by
    refine (LineExtensionBound.zero _).congr (fun p hp => ?_)
    rw [deficit, Stroke.bill, g.grad i p hp]
    exact (shape p hp).2.2
  obtain ⟨f, sale, e⟩ :=
    buySlow G h.bill h.rate (fun p hp => (shape p hp).1) z.early off money
  have ha := h.bill.nonneg
  rw [max_eq_left (mul_nonneg (norm_nonneg _) ha)] at e
  -- Silence of the input column gives vanishing, both of the
  -- density and of the delivery (even before active times).
  have c {p} (hp : p ∈ k.sheet.dom) (l : Silent k V p.2 p.1) :
      column (w.seat i) S p = 0 := by simp [column, z p hp l, Seat.read_zero]
  refine ⟨f, ⟨sale.volume, fun x hx l => sale.silent x hx (fun _ ht =>
    c ⟨ht, hx⟩ (fun _ hu _ => l _ hu))⟩,
    ⟨?_, fun x hx t ht l => sale.causal x hx t ht (fun _ hu a =>
      c ⟨hu, hx⟩ (fun _ hv b => l _ hv (b.trans a)))⟩, e⟩
  -- If land is nonempty we have delay of norm at most one,
  -- so the overall price follows from the error price.
  by_cases ne : k.land.dom.Nonempty
  · obtain ⟨x, hx⟩ := ne
    rw [← sub_add_cancel (w.spot i f) S]
    exact (e.add h.bill).mono (by trop [ha, st.old, (G.shape x hx).sizes.1])
  · exact ((LineExtensionBound.zero k.sheet).congr
      (fun _ hp => (ne ⟨_, hp.2⟩).elim)).mono
      (by trop [ha, st.old])

/-- Answer before both passages. Split the target into pieces,
respond to each piece, sum; use the sum of errors (padded by zero)
as witness in `Reply`. -/
lemma answer (g : w.Green k D P H)
    (h : Ask st S A) :
    let T := A * H^1000
    ∃ f : Fin 3 → Ink X, (∀ i, Sold (w := w) st i (f i) (H^100 * T)) ∧
      Reply st (fun p => ∑ i, w.spot i (f i) p) S (H^1000 * T) (H^1000 * (‖w.scroll.delay‖ * T)) := by
  intro T
  have z := still h.sig
  obtain ⟨U, iso, good⟩ := spanSlow st.run st.start g.clears
    ⟨h.sig.fee, fun _ l => l.elim⟩ h.rate le_rfl h.symm z.early
  have q (i) : Still st (U i) := fun _ hp l => ((good i).2.2 _ hp).1 (z.silent hp.2 l)
  choose f sold fwd err using fun i =>
    one (i := i) g ⟨(good i).1.bill, (good i).2.1⟩ (q i) (fun _ hp => ((good i).2.2 _ hp).2)
  let e (p) := ∑ i, (w.spot i (f i) p - U i p)
  have se : Still st e := fun _ hp l => Finset.sum_eq_zero fun i _ => by
    rw [still (fwd i) _ hp l, q i _ hp l, sub_self]

  refine ⟨f, sold, ⟨LineExtensionBound.sum (fwd 0).fee.nonneg (fun i _ => (fwd i).fee),
    fun _ hx _ ht l => Finset.sum_eq_zero fun i _ => (fwd i).silent _ hx _ ht l⟩,
    fun _ hp => ?_, pad k e,
    signal se (LineExtensionBound.sum (err 0).nonneg (fun i _ => err i)), fun p hp => ?_⟩
  · rw [transpose_sum]
    exact Finset.sum_congr rfl fun i _ => symm g (sold i) hp
  · obtain ⟨r, E⟩ := iso p hp
    refine ⟨r, ?_⟩
    rw [here hp, ← E]
    unfold e
    rw [Finset.sum_sub_distrib]
    abel

end Pier

/-! ### Ordinary slow prescription -/

open Pier Clearance in
/-- Sale at a price fixed before the slope density meshes. -/
public theorem buyPier {D : Set 𝓡} {p : Pier X} {P H R : ℝ} {V : 𝓡 × X → AsymptoticMatrix3}
    (g : p.Green k D P H)
    (h : Timed k V R)
    (sym : ∀ y ∈ k.sheet.dom, (V y)ᵀ = V y)
    (z : ∀ x ∈ k.land.dom, Silent k V x p.scroll.a) :
    let B := H ^ 10000 * R
    ∃ f, p.Sale k D V f (p.scroll.price H B) B (p.scroll.error H B) := by
  intro B
  have G := g.stamp 0
  have st : Stage k p.scroll.a D V H :=
    ⟨G.run, G.start, G.active, G.tail, G.old.one_lt,
      fun _ hx => ⟨(G.scene _ hx).open', (G.scene _ hx).ord⟩, z⟩
  have t := request st h sym
  have u := g.first.lift_ask t
  obtain ⟨f, sales, r⟩ := answer g (g.next.lift_ask u)
  have v := g.first.pass_reply t (g.next.pass_reply u r)
  have hr := h.bill.nonneg
  refine ⟨f, ?_, fun _ hx l i => (sales i).silent _ hx l, v.sig.silent,
    v.sig.fee.mono (by unfold B; trop [st.old, hr]), v.symm,
    (deviator v).mono (by unfold Scroll.error B; trop [st.old, hr])⟩
  intro i
  have s := (sales i).supply
  exact ⟨s.ni, fun _ hj t => (s.lanes _ hj t).mono
    (by unfold Scroll.price B; trop [st.old, hr]), s.license⟩

end

end PressureFeedback.Orr

end

end OAI.MathematicalPhysics.NavierStokes
