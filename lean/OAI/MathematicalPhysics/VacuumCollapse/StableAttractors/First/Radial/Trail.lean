module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Radial.Shot
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Variation
import Mathlib.Analysis.Calculus.FDeriv.Partial

/-!
# Regularity across the horizons

Glue radial arcs at matching states, in regular radial variable `y`.
Bootstrap to high joint regularity in `y,v` using transport and moment
equations. We lose one power of the horizon-defining function `z` per
horizontal derivative, none per vertical. The only needed matching at
endpoints is of undifferentiated states. In particular the horizon
clock can have zero derivative.

* `Trail`: arc of solutions with minimal horizontal regularity;
  it survives splicing and changes of clock and orientation.
* `CompleteTrail`: upgrade to high regularity on open sets.
* Final assembly: apply this to solvers glued by shooting.
  Get two charts satisfying the exact equations through both
  horizons (`Shot.Fine.inside`, `Shot.Fine.outside`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Radial

set_option autoImplicit false
open scoped Accelerate FastAdditive
@[expose] public section
noncomputable section
open scoped Price

section

open Set Filter Real
open scoped Topology

namespace State

/-- Wave divided by powers of z; we get regularity to finite depth. -/
def wave (s : State) (j : ℕ) (v : ℝ) := s.W v / s.z v ^ j

lemma wave_zero (s : State) : s.wave 0 = s.W := by ext; simp [wave]

lemma wave_dead {s : State} (j) {v} (h : s.B v = 0) : s.wave j v = 0 := by
  simp [wave, W, h]

lemma wave_shift (s : State) (j : ℕ) (v) : s.wave j v = s.z v * s.wave (j+1) v := by
  by_cases h : s.z v = 0
  · simp [wave, W, h]
  simp only [wave, pow_succ]
  field_simp

lemma Physical.wave_one {s : State} (h : s.Physical) :
    s.wave 1 = s.B := by
  ext v
  rw [wave, pow_one, h.W_div]

/-- Transport RHS solving for the horizontal derivative (`v ≠ 0`). -/
def rate (s : State) (v : ℝ) :=
  (s.B v - s.l * v * s.W v + s.k * deriv s.W v) / v

end State

/-! ## Minimal regularity -/

variable {P P' : Type} [TopologicalSpace P] [TopologicalSpace P'] {d : ℕ}

/-- A continuous family of states, including all velocity derivatives
and deep division. -/
structure Strong (d : ℕ) (s : P → State) : Prop extends Series s where
  wave (p v j) (hj : j ≤ d) : Joint ⊤ (fun p => (s p).wave j) p v

lemma Strong.comp {s : P → State} (hs : Strong d s) {g : P' → P} (hg : Continuous g) :
    Strong d (fun p => s (g p)) :=
  ⟨hs.toSeries.comp hg, fun p v j hj => (hs.wave (g p) v j hj).param' hg⟩

namespace Series

variable {s : P → State}

lemma W (hs : Series s) (p v) : Joint ⊤ (fun p => (s p).W) p v :=
  (hs.reg p v).W joint_id

lemma strong (hs : Series s) (hp : ∀ p, (s p).Physical)
    (hq : ∀ p, (s p).q ≠ 0) : Strong d s := by
  refine ⟨hs, fun p v j _ => ?_⟩
  by_cases hm : (s p).μ v < 2
  · refine (joint_const (y := 0)).congr ?_
    filter_upwards [((hs.reg p v).μ joint_id).continuousAt.eventually (gt_mem_nhds hm)]
      with x hx
    exact State.wave_dead j ((hp x.1).dead hx)
  · have hz : (s p).z v ≠ 0 := by
      price only [hq p, (s p).z_prod (show 1 ≤ (s p).μ v by price)]
    exact JointEst.div (hs.W p v) (JointEst.pow ((hs.reg p v).z joint_id) j)
      (pow_ne_zero _ hz)

end Series

/-- Index for rate equations. -/
inductive Probe
  | q | l | k
  | W (v : ℝ) (hv : v ≠ 0)

namespace Probe

def val : Probe → State → ℝ
  | .q => State.q
  | .l => State.l
  | .k => State.k
  | .W v _ => fun s => s.W v

def rhs : Probe → State → ℝ
  | .q => fun s => -s.k
  | .l => State.dl
  | .k => State.dk
  | .W v _ => fun s => s.rate v

lemma continuous_rhs {s : P → State} (hs : Series s) (i : Probe) :
    Continuous (fun p => i.rhs (s p)) := by
  cases i
  · exact hs.k.neg
  · exact hs.test (fun _ _ _ h => h.dl)
  · exact hs.test (fun _ _ _ h => h.dk)
  case W v _ =>
    have b := continuous_sample hs.field (continuous_const (y := v))
    have w := continuous_sample hs.W (continuous_const (y := v))
    have dw := continuous_sample
      (fun p y => JointEst.deriv (k := ⊤) ((hs.W p y).of_le le_top))
      (continuous_const (y := v))
    exact ((b.sub ((hs.l.mul continuous_const).mul w)).add (hs.k.mul dw)).div_const _

end Probe

lemma Evol.probe {s : ℝ → State} {x a} (h : Evol s x a) (i : Probe) :
    HasDerivAt (fun y => i.val (s y)) (a * i.rhs (s x)) x := by
  cases i
  · simpa [Probe.rhs, Probe.val] using h.dq
  · exact h.dl
  · exact h.dk
  case W v hv =>
    apply (split_move (h.tr v).diff hv ?_).mp (h.tr v)
    dsimp [Probe.rhs, State.rate]
    price +ideal +defeq

def fiber (S : Set (P × ℝ)) (p : P) := {y | (p, y) ∈ S}

/-- A trail of solutions: continuity (including high vertical derivatives)
and the radial equations in y (first derivatives, not asking transport at
`v=0`). Glues across closed covers. -/
structure Trail (d : ℕ) (s : P → ℝ → State) (S : Set (P × ℝ)) : Prop where
  strong : Strong d (fun z : S => s z.1.1 z.1.2)
  exact' {p y} (h : (p, y) ∈ S) : (s p y).Exact
  bounded {p y} (h : (p, y) ∈ S) : (s p y).q ≤ 32
  probe {p y} (h : (p, y) ∈ S) (i : Probe) :
    HasDerivWithinAt (fun z => i.val (s p z)) (i.rhs (s p y)) (fiber S p) y

namespace Trail
variable {s s' : P → ℝ → State} {S S' : Set (P × ℝ)}

lemma series (t : Trail d s S) : Series (fun z : S => s z.1.1 z.1.2) := t.strong.toSeries

lemma mono (t : Trail d s S) (h : S' ⊆ S) : Trail d s S' :=
  ⟨t.strong.comp (continuous_inclusion h), fun hp => t.exact' (h hp),
    fun hp => t.bounded (h hp),
    fun hp i => (t.probe (h hp) i).mono (fun _ hz => h hz)⟩

lemma congr (t : Trail d s S) (e : ∀ p y, (p, y) ∈ S → s' p y = s p y) :
    Trail d s' S where
  strong := by
    rw [show (fun z : S => s' z.1.1 z.1.2) = (fun z : S => s z.1.1 z.1.2) from
      funext fun z => e _ _ z.2]
    exact t.strong
  exact' h := by rw [e _ _ h]; exact t.exact' h
  bounded h := by rw [e _ _ h]; exact t.bounded h
  probe h i := by
    rw [e _ _ h]
    exact (t.probe h i).congr (fun _ hz => congrArg i.val (e _ _ hz))
      (congrArg i.val (e _ _ h))

end Trail

/-! ### Concatenation -/

section
variable {A B : Set P}

private lemma glue_cont {f : P → P'} (ha : IsClosed A) (hb : IsClosed B)
    (hc : ∀ p, p ∈ A ∨ p ∈ B) (fa : Continuous (A.domRestrict f))
    (fb : Continuous (B.domRestrict f)) : Continuous f := by
  rw [← continuousOn_iff_continuous_domRestrict] at fa fb
  exact continuousOn_univ.mp ((fa.union_of_isClosed fb ha hb).mono (fun p _ => hc p))

private lemma glue_joint {f : P → ℝ → ℝ} (ha : IsClosed A) (hb : IsClosed B)
    (hc : ∀ p, p ∈ A ∨ p ∈ B) (fa : ∀ p v, Joint ⊤ (A.domRestrict f) p v)
    (fb : ∀ p v, Joint ⊤ (B.domRestrict f) p v) (p v) : Joint ⊤ f p v := by
  intro j hj
  refine Eventually.of_forall fun z => ⟨?_, Continuous.continuousAt ?_⟩
  · rcases hc z.1 with h | h
    · exact (fa ⟨_, h⟩ z.2 j hj).self_of_nhds.1
    · exact (fb ⟨_, h⟩ z.2 j hj).self_of_nhds.1
  have side (C : Set P) (fc : ∀ p v, Joint ⊤ (C.domRestrict f) p v) :
      Continuous (fun z : ↥((@Prod.fst P ℝ) ⁻¹' C) =>
        iteratedFDeriv ℝ j (f z.1.1) z.1.2) := by
    have hs : Continuous (fun z : C × ℝ => iteratedFDeriv ℝ j (f z.1) z.2) :=
      continuous_iff_continuousAt.mpr fun z => (fc z.1 z.2).continuousAt_iteratedFDeriv hj
    exact hs.comp (f := fun z : ↥((@Prod.fst P ℝ) ⁻¹' C) =>
      (⟨z.1.1, z.2⟩, z.1.2)) (by fun_prop)
  exact glue_cont (ha.preimage continuous_fst) (hb.preimage continuous_fst)
    (fun z => hc z.1) (side A fa) (side B fb)

lemma Strong.glue {s : P → State} (ha : IsClosed A) (hb : IsClosed B)
    (hc : ∀ p, p ∈ A ∨ p ∈ B) (fa : Strong d (A.domRestrict s))
    (fb : Strong d (B.domRestrict s)) : Strong d s where
  q := glue_cont ha hb hc fa.q fb.q
  l := glue_cont ha hb hc fa.l fb.l
  k := glue_cont ha hb hc fa.k fb.k
  field := glue_joint ha hb hc fa.field fb.field
  wave p v j hj := glue_joint (f := fun p => (s p).wave j) ha hb hc
    (fun _ _ => fa.wave _ _ j hj)
    (fun _ _ => fb.wave _ _ j hj) p v

end

variable {s : P → ℝ → State} {S : Set (P × ℝ)}

private lemma Trail.glue {A B : Set (P × ℝ)} (ha : IsClosed A) (hb : IsClosed B)
    (hc : ∀ z, z ∈ A ∨ z ∈ B) (ta : Trail d s (S ∩ A))
    (tb : Trail d s (S ∩ B)) : Trail d s S where
  exact' {p y} h := (hc (p, y)).elim (fun hy => ta.exact' ⟨h, hy⟩)
    (fun hy => tb.exact' ⟨h, hy⟩)
  bounded {p y} h := (hc (p, y)).elim (fun hy => ta.bounded ⟨h, hy⟩)
    (fun hy => tb.bounded ⟨h, hy⟩)
  strong := by
    have part (C : Set (P × ℝ)) (t : Trail d s (S ∩ C)) :
        Strong d (fun z : ↥((Subtype.val : S → _) ⁻¹' C) =>
          s z.1.1.1 z.1.1.2) :=
      t.strong.comp (g := fun z : ↥((Subtype.val : S → _) ⁻¹' C) =>
        ⟨z.1.1, z.1.2, z.2⟩) (by fun_prop)
    exact Strong.glue (ha.preimage continuous_subtype_val)
      (hb.preimage continuous_subtype_val) (fun z => hc z.1) (part A ta) (part B tb)
  probe {p y} h i := by
    have part (C : Set (P × ℝ)) (cls : IsClosed C) (t : Trail d s (S ∩ C)) :
        HasDerivWithinAt (fun z => i.val (s p z)) (i.rhs (s p y)) (fiber (S ∩ C) p) y := by
      by_cases hy : (p, y) ∈ C
      · exact t.probe ⟨h, hy⟩ i
      have closed : IsClosed (fiber C p) :=
        cls.preimage (continuous_const.prodMk continuous_id')
      have no : y ∉ closure (fiber (S ∩ C) p) :=
        fun e => hy (closure_minimal (fun _ hm => hm.2) closed e)
      exact HasFDerivWithinAt.of_notMem_closure no
    exact ((part A ha ta).union (part B hb tb)).mono
      (fun x hx => (hc (p, x)).imp (fun hm => ⟨hx, hm⟩) (fun hm => ⟨hx, hm⟩))

def splice (a : ℝ) (l r : ℝ → State) (x : ℝ) :=
  if x ≤ a then l x else r x

lemma splice_left {l r : ℝ → State} {x a : ℝ} (h : x ≤ a) :
    splice a l r x = l x := ite_eq_left h

lemma splice_right {l r : ℝ → State} {x a : ℝ} (he : l a = r a) (h : a ≤ x) :
    splice a l r x = r x := by
  rcases h.eq_or_lt with rfl | h
  · exact (splice_left le_rfl).trans he
  · exact ite_eq_right h.not_ge

lemma Trail.splice {t : P → ℝ → State} {a : P → ℝ} {L R : Set (P × ℝ)}
    (tl : Trail d s L) (tr : Trail d t R) (ha : Continuous a)
    (he : ∀ p, s p (a p) = t p (a p))
    (hl : ∀ p x, (p, x) ∈ S → x ≤ a p → (p, x) ∈ L)
    (hr : ∀ p x, (p, x) ∈ S → a p ≤ x → (p, x) ∈ R) :
    Trail d (fun p => splice (a p) (s p) (t p)) S := by
  apply glue (isClosed_le continuous_snd (ha.comp continuous_fst))
    (isClosed_le (ha.comp continuous_fst) continuous_snd) (fun z => le_total z.2 (a z.1))
  · exact (tl.mono (fun z h => hl _ _ h.1 h.2)).congr (fun _ _ h => splice_left h.2)
  · exact (tr.mono (fun z h => hr _ _ h.1 h.2)).congr
      (fun p _ h => splice_right (he p) h.2)

/-! ### Reversal -/

lemma State.Physical.rev_rate {s : State} (hs : s.Physical) (hq : 0 < s.q) (v) :
    s.rev.rate (-v) = -s.rate v := by
  have db : s.rev.B (-v) - s.rev.l * -v * s.W v = s.B v - s.l * v * s.W v := by
    rw [rev_B, rev_l, s.W_eq, s.p_eq]
    by_cases hb : s.B v = 0
    · simp [hb]
    · price +ideal only [hs.data hb, hq]
  have dw : deriv s.rev.W (-v) = -deriv s.W v := by
    rw [show s.rev.W = fun w => s.W (-w) by
      ext w; simpa using hs.rev_W hq (-w)]
    rw [deriv_comp_neg, neg_neg]
  rw [rate, rate, hs.rev_W hq, rev_k, dw, db]
  rw [neg_mul_neg, div_neg]

lemma Trail.rev {R : Set (P × ℝ)} (t : Trail d s S)
    (m : ∀ p y, (p, y) ∈ R → (p, -y) ∈ S)
    (q : ∀ p y, (p, y) ∈ R → 0 < (s p (-y)).q) :
    Trail d (fun p y => (s p (-y)).rev) R where
  exact' h := (t.exact' (m _ _ h)).rev_exact (q _ _ h)
  bounded h := t.bounded (m _ _ h)
  strong := by
    let g (z : R) : S := ⟨(z.1.1, -z.1.2), m _ _ z.2⟩
    exact ((t.series.comp (g := g) (by unfold g; fun_prop)).rev
      (fun z => q _ _ z.2)).strong
      (fun z => (t.exact' (g z).2).toPhysical.rev_physical (q _ _ z.2))
      (fun z => (q _ _ z.2).ne')
  probe {p y} h i := by
    have step (j : Probe) :
        HasDerivWithinAt (fun z => j.val (s p (-z))) (-j.rhs (s p (-y))) (fiber R p) y :=
      ((t.probe (m p y h) j).comp y ((hasDerivAt_id' y).neg.hasDerivWithinAt)
        (fun _ hz => m _ _ hz)).congr_deriv (mul_neg_one _)
    have hs := t.exact' (m p y h)
    have hq := q p y h
    cases i
    · exact step .q
    · have dp : HasDerivWithinAt (fun z => (s p (-z)).p) (-(s p (-y)).dp) (fiber R p) y :=
        (((step .q).mul (step .l)).const_sub 1).congr_deriv (by
          dsimp [Probe.val, Probe.rhs, State.dp]; ring)
      exact (dp.div (step .q) hq.ne').congr_deriv (by
        dsimp [Probe.val, Probe.rhs]; rw [hs.rev_dl hq]; ring)
    · exact (step .k).neg.congr_deriv (by
        dsimp [Probe.rhs]; rw [neg_neg, hs.rev_dk hq])
    case W v hv =>
      have e (z) (hz : (p, z) ∈ R) : (s p (-z)).rev.W v = (s p (-z)).W (-v) := by
        simpa using (t.exact' (m p z hz)).toPhysical.rev_W (q p z hz) (-v)
      exact ((step (.W (-v) (neg_ne_zero.mpr hv))).congr e (e y h)).congr_deriv (by
        simpa [Probe.rhs] using (hs.toPhysical.rev_rate hq (-v)).symm)

/-! ### Arcs and clocks -/

open Function

/-- Read solver output on the clock scale. -/
def arc (Y : ℝ → ℝ) (s : ℝ → State) (y : ℝ) := s (invFun Y y)

lemma read {Y : ℝ → ℝ} (inc : StrictMono Y) (s : ℝ → State) (x) :
    arc Y s (Y x) = s x := by rw [arc, leftInverse_invFun inc.injective x]

lemma clock_surj {Y : ℝ → ℝ} (inc : StrictMono Y) (hc : Continuous Y) {a b} :
    SurjOn Y (Icc a b) (Icc (Y a) (Y b)) :=
  fun _ hy => intermediate_value_Icc (inc.le_iff_le.mp (hy.1.trans hy.2)) hc.continuousOn hy

-- Integrate in y. Compare values by differentiating in x;
-- thus no trouble with speed vanishing.

private lemma clock_der {Y s f g : ℝ → ℝ} {a b y}
    (inc : StrictMono Y) (dc : ∀ x, HasDerivAt Y (s x) x)
    (df : ∀ x ∈ Icc a b, HasDerivAt (fun x => f (Y x)) (s x * g (Y x)) x)
    (cg : Continuous ((Icc (Y a) (Y b)).domRestrict g))
    (hy : y ∈ Icc (Y a) (Y b)) :
    HasDerivWithinAt f (g y) (Icc (Y a) (Y b)) y := by
  have c := cg.comp (continuous_projIcc (h := hy.1.trans hy.2))
  let G z := f (Y a) + ∫ w in Y a..z, IccExtend (hy.1.trans hy.2) (Set.domRestrict _ g) w
  have d z (hz : z ∈ Icc (Y a) (Y b)) : HasDerivAt G (g z) z :=
    ((c.integral_hasStrictDerivAt _ z).hasDerivAt.const_add _).congr_deriv
      (IccExtend_of_mem _ _ hz)
  refine (d y hy).hasDerivWithinAt.congr_of_mem ?_ hy
  intro z hz
  obtain ⟨x, hx, rfl⟩ := clock_surj inc
    (continuous_iff_continuousAt.mpr fun x => (dc x).continuousAt) hz
  refine sub_eq_zero.mp (transport_zero (f := fun x => f (Y x) - G (Y x)) (a := a)
    (by simp [G]) (fun w hw => ?_))
  rw [uIcc_of_le hx.1] at hw
  have hm : w ∈ Icc a b := ⟨hw.1, hw.2.trans hx.2⟩
  have hm' := d (Y w) ⟨inc.monotone hm.1, inc.monotone hm.2⟩
  exact ((df w hm).sub (hm'.comp w (dc w))).congr_deriv (by ring)

/-- A trail from a family of solver arcs. -/
lemma trail_arc {Y speed : P → ℝ → ℝ} {a b : P → ℝ}
    (inc : ∀ p, StrictMono (Y p)) (hc : Continuous (uncurry Y))
    (dc : ∀ p x, HasDerivAt (Y p) (speed p x) x)
    (he : ∀ p, ∀ x ∈ Icc (a p) (b p), Evol (s p) x (speed p x) ∧ (s p x).Exact)
    (hs : Strong d ({z | z.2 ∈ Icc (a z.1) (b z.1)}.domRestrict (uncurry s))) :
    Trail d (fun p => arc (Y p) (s p))
      {z | z.2 ∈ Icc (Y z.1 (a z.1)) (Y z.1 (b z.1))} := by
  let I p := Icc (Y p (a p)) (Y p (b p))
  let D : Set (P × ℝ) := {z | z.2 ∈ I z.1}
  have inv {p y} (hy : y ∈ I p) : invFun (Y p) y ∈ Icc (a p) (b p) ∧ Y p (invFun (Y p) y) = y := by
    obtain ⟨x, hx, rfl⟩ := clock_surj (inc p)
      (hc.comp (continuous_const.prodMk continuous_id')) hy
    rw [leftInverse_invFun (inc p).injective]; exact ⟨hx, rfl⟩
  let X (z : D) := invFun (Y z.1.1) z.1.2
  have cx : Continuous X := by
    -- Inverse continuity even where the clock speed vanishes
    have d : Continuous (fun z : D => Y z.1.1 (X z)) :=
      continuous_subtype_val.snd.congr (fun z => (inv z.2).2.symm)
    refine OrderTopology.continuous_iff.mpr fun x => ?_
    have e : Continuous (fun z : D => Y z.1.1 x) :=
      hc.comp (continuous_subtype_val.fst.prodMk continuous_const)
    simpa only [(inc _).lt_iff_lt] using! And.intro (isOpen_lt e d) (isOpen_lt d e)
  have hr : Strong d (fun z : D => arc (Y z.1.1) (s z.1.1) z.1.2) :=
    hs.comp ((continuous_subtype_val.fst.prodMk cx).subtype_mk (fun z => (inv z.2).1))
  refine ⟨hr, fun hy => (he _ _ (inv hy).1).2, fun hy => (he _ _ (inv hy).1).1.bounded,
    fun {p y} hy i => ?_⟩
  change HasDerivWithinAt _ _ (Icc (Y p (a p)) (Y p (b p))) y
  refine clock_der (g := fun y => i.rhs (arc (Y p) (s p) y))
    (inc p) (dc p) (fun x hx => ?_) ?_ hy
  · simp only [read (inc p)]
    exact (he p _ hx).1.probe i
  · exact (i.continuous_rhs hr.toSeries).comp
      (f := fun y : I p => ⟨(p, y), y.2⟩) (by fun_prop)

/-! ## Bootstrap

We must recover high joint regularity in y, v, even though horizon
solver clocks can vanish to infinite order. For this we have the
horizontal (y) derivative from transport. Work away from v=0
(where in that equation we'd have to divide by zero); separately,
to include v=0, we'll use the turn solver.

### Vertical jets

Transport feeds back a vertical derivative. So at each regularity
level we keep track of arbitrarily high vertical derivatives. The
key calculus lemma is `Tall.succ`.
-/

section
open ContinuousLinearMap

private lemma joint_partial {n : ℕ∞} {f g h : P → ℝ × ℝ → ℝ} {p : P} {x : ℝ × ℝ}
    (hf : Joint 0 f p x) (hg : Joint n g p x) (hh : Joint n h p x)
    (hd : ∀ᶠ z in 𝓝 (p, x),
      HasDerivAt (fun y => f z.1 (y, z.2.2)) (g z.1 z.2) z.2.1 ∧
      HasDerivAt (fun v => f z.1 (z.2.1, v)) (h z.1 z.2) z.2.2) :
    Joint (n+1) f p x := by
  let L := smulRightL ℝ ℝ ℝ (.id ℝ ℝ)
  let D (a b : ℝ) := (L a).coprod (L b)
  have j : Joint n (fun p z => D (g p z) (h p z)) p x := by
    let L₁ := smulRightL ℝ (ℝ × ℝ) ℝ (.fst ℝ ℝ ℝ)
    let L₂ := smulRightL ℝ (ℝ × ℝ) ℝ (.snd ℝ ℝ ℝ)
    -- D a b = L₁ a + L₂ b
    exact ((hg.post' L₁.contDiff).add (hh.post' L₂.contDiff) :)
  have d : ∀ᶠ z in 𝓝 (p, x), HasFDerivAt (f z.1) (D (g z.1 z.2) (h z.1 z.2)) z.2 := by
    filter_upwards [eventually_eventually_nhds.mpr hd,
      joint_zero_iff.mp (hg.of_le (by simp)), joint_zero_iff.mp (hh.of_le (by simp))]
      with z hz cg ch
    have cc : ContinuousAt (fun y => (z.1, y)) z.2 :=
      continuousAt_const.prodMk continuousAt_id
    have hz' := cc.eventually hz
    exact (hasStrictFDerivAt_uncurry_coprod (f := fun y v => f z.1 (y, v))
      (f₁ := fun y v => L (g z.1 (y, v))) (f₂ := fun y v => L (h z.1 (y, v)))
      (hz'.mono fun _ h => h.1.hasFDerivAt)
      (hz'.mono fun _ h => h.2.hasFDerivAt)
      (L.continuous.continuousAt.comp (cg.comp_of_eq cc rfl))
      (L.continuous.continuousAt.comp (ch.comp_of_eq cc rfl))).hasFDerivAt
  exact joint_succ_iff.mpr ⟨hf, d.mono (fun _ h => h.differentiableAt),
    j.congr (d.mono fun _ h => h.fderiv)⟩

end

variable {p : P} {x v : ℝ}

lemma ev_pair (ho : IsOpen S) (hx : (p, x) ∈ S) (v : ℝ) :
    ∀ᶠ z in 𝓝 (p, x, v), (z.1, z.2.1) ∈ S :=
  (continuousAt_fst.prodMk continuousAt_snd.fst).eventually (ho.mem_nhds hx)

lemma ev_away (ho : IsOpen S) (hx : (p, x) ∈ S) (hv : v ≠ 0) :
    ∀ᶠ z in 𝓝 (p, x, v), (z.1, z.2.1) ∈ S ∧ z.2.2 ≠ 0 :=
  (ev_pair ho hx v).and (continuousAt_snd.snd.eventually (eventually_ne_nhds hv))

lemma vert_jet {f : P → ℝ → ℝ} (hf : Joint ⊤ f p v) (i : ℕ) :
    Joint ⊤ (fun p => iteratedDeriv i (f p)) p v := by
  induction i with
  | zero => simpa using hf
  | succ i ih =>
    simp only [iteratedDeriv_succ]
    exact JointEst.deriv (ih.of_le le_top)

/-- Infinitely regular vertically and jointly regular all the way up the
vertical jet, on the open set `v ≠ 0`. -/
structure Tall (S : Set (P × ℝ)) (n : ℕ∞) (f : P → ℝ → ℝ → ℝ) : Prop where
  op : IsOpen S
  vert {p : P} {x v : ℝ} (hx : (p, x) ∈ S) (hv : v ≠ 0) : Joint ⊤ (uncurry f) (p, x) v
  jet {p : P} {x v : ℝ} (hx : (p, x) ∈ S) (hv : v ≠ 0) (i : ℕ) :
    Joint n (fun p (z : ℝ × ℝ) => iteratedDeriv i (f p z.1) z.2) p (x, v)

namespace Tall
variable {f g : P → ℝ → ℝ → ℝ} {n : ℕ∞}

lemma cd (hf : Tall S n f) (hx : (p, x) ∈ S) (hv : v ≠ 0) (i : ℕ) :
    ContDiffAt ℝ i (f p x) v := (hf.vert hx hv i le_top).self_of_nhds.1

lemma joint (hf : Tall S n f) (hx : (p, x) ∈ S) (hv : v ≠ 0) :
    Joint n (fun p (z : ℝ × ℝ) => f p z.1 z.2) p (x, v) := by
  simpa using hf.jet hx hv 0

lemma add (hf : Tall S n f) (hg : Tall S n g) :
    Tall S n (fun p x v => f p x v + g p x v) where
  op := hf.op
  vert hx hv := (hf.vert hx hv).add (hg.vert hx hv)
  jet hx hv i := ((hf.jet hx hv i).add (hg.jet hx hv i)).congr
    ((ev_away hf.op hx hv).mono fun _ h =>
      iteratedDeriv_add (hf.cd h.1 h.2 i) (hg.cd h.1 h.2 i))

lemma mul (hf : Tall S n f) (hg : Tall S n g) :
    Tall S n (fun p x v => f p x v * g p x v) where
  op := hf.op
  vert hx hv := (hf.vert hx hv).mul (hg.vert hx hv)
  jet hx hv i := by
    let r j p (z : ℝ × ℝ) := (i.choose j : ℝ) * iteratedDeriv j (f p z.1) z.2 *
      iteratedDeriv (i-j) (g p z.1) z.2
    exact (joint_sum (s := Finset.range (i+1)) (f := r) (fun j _ =>
      (joint_const.mul (hf.jet hx hv j)).mul (hg.jet hx hv (i-j)))).congr
        ((ev_away hf.op hx hv).mono fun _ h =>
          iteratedDeriv_mul (hf.cd h.1 h.2 i) (hg.cd h.1 h.2 i))

lemma dv (hf : Tall S n f) : Tall S n (fun p x => deriv (f p x)) where
  op := hf.op
  vert hx hv := JointEst.deriv ((hf.vert hx hv).of_le le_top)
  jet hx hv i := by simpa only [iteratedDeriv_succ'] using hf.jet hx hv (i+1)

lemma horiz {a : P → ℝ → ℝ} (ho : IsOpen S)
    (ha : ∀ p x, (p, x) ∈ S → Joint n a p x) :
    Tall S n (fun p x _ => a p x) where
  op := ho
  vert hx _ := joint_const_space ((ho.eventually_mem hx).mono (fun _ h => (ha _ _ h).continuousAt))
  jet hx _ i := by
    simp only [iteratedDeriv_const]
    by_cases h : i = 0
    · simp only [ite_eq_left h]
      exact (ha _ _ hx).comp joint_id.fst
    · simp only [ite_eq_right h]
      exact joint_const

lemma pure {b : ℝ → ℝ} (ho : IsOpen S)
    (hb : ∀ v, v ≠ 0 → ContDiffAt ℝ (⊤ : ℕ∞) b v) :
    Tall S n (fun _ _ => b) where
  op := ho
  vert _ hv := joint_const_param (hb _ hv)
  jet {p _ _} _ hv i :=
    ((vert_jet (joint_const_param (p := p) (hb _ hv)) i).of_le le_top).comp joint_id.snd

lemma zero (ho : IsOpen S)
    (hf : ∀ p x v, (p, x) ∈ S → v ≠ 0 → Joint ⊤ (uncurry f) (p, x) v) :
    Tall S 0 f where
  op := ho
  vert hx hv := hf _ _ _ hx hv
  jet hx hv i := joint_zero_iff.mpr ((ev_away ho hx hv).mono fun _ h =>
    ((vert_jet (hf _ _ _ h.1 h.2) i).continuousAt.comp_of_eq
      ((continuousAt_fst.prodMk continuousAt_snd.fst).prodMk continuousAt_snd.snd) rfl :))

/-- Improve joint regularity by one derivative, on the whole vertical jet. -/
lemma succ (hf : Tall S n f) (hg : Tall S n g)
    (h : ∀ p x v, (p, x) ∈ S → v ≠ 0 → HasDerivAt (fun y => f p y v) (g p x v) x) :
    Tall S (n+1) f := by
  refine ⟨hf.op, @hf.vert, fun hx hv i =>
    joint_partial ((hf.jet hx hv i).of_le (by simp)) (hg.jet hx hv i) (hf.jet hx hv (i+1)) ?_⟩
  filter_upwards [ev_away hf.op hx hv] with z hz
  rcases z with ⟨p, x, v⟩
  constructor
  · -- Commute ∂x past ∂v to any order, by integration in x.
    have cp : Continuous fun y : ℝ => (p, y) := continuous_const.prodMk continuous_id'
    have e : ContinuousAt (fun w => (p, w)) (x, v) := continuousAt_const.prodMk continuousAt_id
    have d := Ode.hasDerivAt_iteratedFDeriv (f := f p) (g := g p) (n := i)
      (((hf.vert hz.1 hz.2).param' cp).of_le le_top)
      (((hg.vert hz.1 hz.2).param' cp).of_le le_top)
      ((e.eventually (ev_away hf.op hz.1 hz.2)).mono fun _ hu => h p _ _ hu.1 hu.2)
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin i => ℝ) ℝ (fun _ => 1)).hasFDerivAt
      |>.comp_hasDerivAt x d
  · rw [iteratedDeriv_succ]
    exact ((vert_jet (hf.vert hz.1 hz.2) i).contDiffAt.differentiableAt
      (by simp)).hasDerivAt

end Tall

/-! ### Complete trails -/

/-- A trail on an open set with agreement with a turning template.
We now prove joint regularity up to order d−1. -/
structure CompleteTrail (d : ℕ) (s : P → ℝ → State) (S : Set (P × ℝ)) : Prop
    extends Trail d s S where
  op : IsOpen S
  /-- In the region of photon turning, `B` has a smooth representation
  as a function of `q,v`. -/
  turn : ∃ f : P → ℝ × ℝ → ℝ, (∀ p z, Joint ⊤ f p z) ∧
    ∀ p x, (p, x) ∈ S → (s p x).q < -(1/2) → ∀ v, (s p x).B v = f p ((s p x).q, v)

private lemma vert_open {U : Set P} {f : P → ℝ → ℝ} (ho : IsOpen U) (hp : p ∈ U)
    (hf : Joint ⊤ (U.domRestrict f) ⟨p, hp⟩ v) :
    Joint ⊤ f p v := by
  classical
  let g (z : P) : U := if h : z ∈ U then ⟨z, h⟩ else ⟨p, hp⟩
  have cg : ∀ᶠ z in 𝓝 p, ContinuousAt g z := by
    filter_upwards [ho.mem_nhds hp] with z hz
    apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
    exact continuousAt_id.congr ((ho.eventually_mem hz).mono fun y hy => by simp [g, hy])
  rw [show (⟨p, hp⟩ : U) = g p by simp [g, hp]] at hf
  refine (hf.param cg).congr ?_
  filter_upwards [continuousAt_fst.eventually (ho.eventually_mem hp)] with z hz
  simp [uncurry, g, hz]

/-- RHS for horizontal derivative of waves. -/
def State.grow (s : State) (j : ℕ) (v : ℝ) :=
  (((1 + j * s.k) * s.wave (j+1) v + (-s.l) * v * s.wave j v) +
    s.k * deriv (s.wave j) v) * v⁻¹

namespace CompleteTrail

variable {j : ℕ}

lemma physical (t : CompleteTrail d s S) (hx : (p, x) ∈ S) : (s p x).Physical :=
  (t.exact' hx).toPhysical

lemma der (t : CompleteTrail d s S) (hx : (p, x) ∈ S) (i : Probe) :
    HasDerivAt (fun y => i.val (s p y)) (i.rhs (s p x)) x :=
  (t.probe hx i).hasDerivAt ((continuousAt_const.prodMk continuousAt_id).eventually
    (t.op.eventually_mem hx))

lemma dq (t : CompleteTrail d s S) (hx : (p, x) ∈ S) :
    HasDerivAt (fun y => (s p y).q) (-(s p x).k) x := t.der hx .q

lemma vert (t : CompleteTrail d s S) (hx : (p, x) ∈ S) (hj : j ≤ d) (v) :
    Joint ⊤ (fun z : P × ℝ => (s z.1 z.2).wave j) (p, x) v :=
  vert_open t.op hx (t.strong.wave _ _ _ hj)

lemma dv (t : CompleteTrail d s S) (hx : (p, x) ∈ S) (hj : j ≤ d) (v) :
    DifferentiableAt ℝ ((s p x).wave j) v :=
  (t.vert hx hj v).contDiffAt.differentiableAt (by simp)

-- Passing derivatives down a chain of divisions. At a zero of z
-- use continuity one level further, *multiplying* instead.

private lemma chain {f : ℕ → ℝ → ℝ} {g : ℕ → ℝ} {z : ℝ → ℝ} {a : ℝ}
    (dz : HasDerivAt z a x)
    (shift : ∀ i y, f i y = z y * f (i+1) y)
    (step : ∀ i ≤ j, g i = a * f (i+1) x + z x * g (i+1))
    (init : HasDerivAt (f 0) (g 0) x)
    (top : ContinuousAt (f (j+1)) x) :
    HasDerivAt (f j) (g j) x := by
  by_cases hz : z x = 0
  · rw [funext (shift j), step j le_rfl, hz, zero_mul, add_zero]
    rw [hasDerivAt_iff_tendsto_slope] at dz ⊢
    refine (dz.mul (top.tendsto.mono_left nhdsWithin_le_nhds)).congr (fun y => ?_)
    simp [slope, hz, mul_assoc]
  clear top
  induction j with
  | zero => exact init
  | succ j ih =>
    refine (((ih (fun i h => step i (by omega))).div dz hz).congr_deriv ?_).congr_of_eventuallyEq ?_
    · rw [step j (by omega), shift j x]
      price +ideal only [hz]
    · filter_upwards [dz.continuousAt.eventually_ne hz] with y hy
      rw [Pi.div_apply, shift j y, mul_div_cancel_left₀ _ hy]

/-- Horizontal wave derivative loses one power, directly from transport. -/
lemma grow (t : CompleteTrail d s S) (hx : (p, x) ∈ S) (hj : j + 1 ≤ d) (hv : v ≠ 0) :
    HasDerivAt (fun y => (s p y).wave j v) ((s p x).grow j v) x := by
  let r := s p x
  have h := move_z (a := 1) (s := s p) (by simpa using t.dq hx) v
  have dz : HasDerivAt (fun y => (s p y).z v) ((-r.k + r.k * deriv r.z v) * v⁻¹) x :=
    (split_move h.diff hv (by dsimp [r]; price +defeq +ideal)).mp h
  have hz : DifferentiableAt ℝ r.z v :=
    (h.diff.comp (f := fun y => (x, y)) v (by fun_prop) :)
  refine chain (f := fun i y => (s p y).wave i v) (g := fun i => r.grow i v)
    dz (fun i y => (s p y).wave_shift i v) (fun i hi => ?_) ?_ ?_
  · have hw : DifferentiableAt ℝ (r.wave (i+1)) v := t.dv hx (by omega) v
    rw [State.grow, State.grow, funext (r.wave_shift i),
      (hz.hasDerivAt.fun_mul hw.hasDerivAt).deriv]
    dsimp only
    rw [r.wave_shift (i+1)]
    push_cast
    ring
  · simp only [r, State.grow, State.wave_zero, Nat.zero_add, (t.physical hx).wave_one]
    have d : HasDerivAt (fun y => (s p y).W v) ((s p x).rate v) x := t.der hx (.W v hv)
    exact d.congr_deriv (by unfold State.rate; push_cast; ring)
  · exact ((t.vert hx hj v).continuousAt.comp_of_eq
      ((continuousAt_const.prodMk continuousAt_id).prodMk continuousAt_const) rfl :)

-- Near v=0 get the needed wave regularity from q alone.

private lemma wave_center (t : CompleteTrail d s S) (hx : (p, x) ∈ S) (i : ℕ)
    {n : ℕ∞} (hq : Joint n (fun p y => (s p y).q) p x) :
    Joint n (fun p (z : ℝ × ℝ) => (s p z.1).wave i z.2) p (x, 0) := by
  have hq' : Joint n (fun p (z : ℝ × ℝ) => (s p z.1).q) p (x, 0) :=
    hq.comp (g := fun p y => (s p y).q) (f := fun _ (z : ℝ × ℝ) => z.1) joint_id.fst
  have hm : Joint n (fun p (z : ℝ × ℝ) => (s p z.1).μ z.2) p (x, 0) :=
    (JointEst.pow joint_id.snd 2).sub (joint_const.mul hq')
  have hz := joint_id.snd.add (joint_sqr hm)
  have nz : (s p x).z 0 ≠ 0 := by rw [State.z, zero_add]; exact ((s p x).e_pos 0).ne'
  suffices hb : Joint n (fun p (z : ℝ × ℝ) => (s p z.1).B z.2) p (x, 0) from
    JointEst.div (hz.mul hb) (JointEst.pow hz i) (pow_ne_zero _ nz)
  by_cases h : (s p x).q < -(1/2)
  · obtain ⟨f, hf, he⟩ := t.turn
    refine (((hf p ((s p x).q, 0)).of_le le_top).comp (hq'.prodMk joint_id.snd)).congr ?_
    filter_upwards [ev_pair t.op hx 0, hq'.continuousAt.eventually (gt_mem_nhds h)]
      with z hz' hz''
    exact he _ _ hz' hz'' _
  · refine (joint_const (y := 0)).congr ?_
    have hz' : (s p x).μ 0 < 2 := by unfold State.μ; price
    filter_upwards [ev_pair t.op hx 0, hm.continuousAt.eventually (gt_mem_nhds hz')]
      with z h1 h2
    exact (t.physical h1).dead h2

/-! ### Joint regularity -/

-- Waves to depth d−n. From the field (wave 1) we have the
-- regularity of the moment RHSs, closing the induction.

private structure Level (t : CompleteTrail d s S) (n : ℕ) : Prop where
  room : n + 1 ≤ d
  q {p : P} {x : ℝ} (hx : (p, x) ∈ S) : Joint n (fun p y => (s p y).q) p x
  k {p : P} {x : ℝ} (hx : (p, x) ∈ S) : Joint n (fun p y => (s p y).k) p x
  l {p : P} {x : ℝ} (hx : (p, x) ∈ S) : Joint n (fun p y => (s p y).l) p x
  tall (i : ℕ) (hi : n + i ≤ d) : Tall S n (fun p x => (s p x).wave i)

namespace Level
variable {t : CompleteTrail d s S} {n : ℕ}

private lemma wave (h : Level t n) (hx : (p, x) ∈ S) (hj : n+j ≤ d) (v) :
    Joint n (fun p (z : ℝ × ℝ) => (s p z.1).wave j z.2) p (x, v) := by
  by_cases hv : v = 0
  · subst v
    exact t.wave_center hx j (h.q hx)
  · exact (h.tall j hj).joint hx hv

private lemma reg (h : Level t n) (hx : (p, x) ∈ S) : Reg n s p x :=
  ⟨h.q hx, h.k hx, h.l hx, fun v => (h.wave hx h.room v).congr
    ((ev_pair t.op hx v).mono fun _ hz => congrFun (t.physical hz).wave_one.symm _)⟩

private lemma succ (h : Level t n) (hn : n+1+1 ≤ d) : Level t (n+1) where
  room := hn
  q hx := by
    push_cast
    exact Joint.succ_of_deriv ((h.q hx).of_le (by simp)) (h.k hx).neg
      ((t.op.eventually_mem hx).mono fun _ hz => t.der hz .q)
  k hx := by
    push_cast
    exact Joint.succ_of_deriv ((h.k hx).of_le (by simp)) (h.reg hx).dk
      ((t.op.eventually_mem hx).mono fun _ hz => t.der hz .k)
  l hx := by
    push_cast
    exact Joint.succ_of_deriv ((h.l hx).of_le (by simp)) (h.reg hx).dl
      ((t.op.eventually_mem hx).mono fun _ hz => t.der hz .l)
  tall i hi := by
    push_cast
    have a := h.tall i (by omega)
    refine a.succ (g := fun p x => (s p x).grow i) ?_
      (fun _ _ _ hx hv => t.grow hx (by omega) hv)
    unfold State.grow
    apply Tall.mul _ (Tall.pure t.op (fun _ hv => contDiffAt_id.inv hv))
    apply Tall.add _ ((Tall.horiz t.op (fun _ _ hx => h.k hx)).mul a.dv)
    apply Tall.add
    · apply Tall.mul (Tall.horiz t.op _) (h.tall (i+1) (by omega))
      exact fun _ _ hx => joint_const.add (joint_const.mul (h.k hx))
    · exact ((Tall.horiz t.op (fun _ _ hx => (h.l hx).neg)).mul
        (Tall.pure t.op (fun _ _ => contDiffAt_id))).mul a

private lemma start {f : P → ℝ → ℝ} (ho : IsOpen S)
    (hf : Continuous (S.domRestrict (uncurry f))) (hx : (p, x) ∈ S) :
    Joint (0 : ℕ) f p x := by
  rw [← continuousOn_iff_continuous_domRestrict] at hf
  exact joint_zero_iff.mpr ((ho.eventually_mem hx).mono fun _ hz =>
    hf.continuousAt (ho.mem_nhds hz))

private lemma build (t : CompleteTrail d s S) (hn : n+1 ≤ d) : Level t n := by
  induction n with
  | zero =>
    refine ⟨hn, fun hx => start t.op t.series.q hx,
      fun hx => start t.op t.series.k hx, fun hx => start t.op t.series.l hx,
      fun i hi => Tall.zero t.op (fun _ _ _ hx _ => t.vert hx (by omega) _)⟩
  | succ n ih => exact (ih (by omega)).succ hn

end Level

theorem reg (t : CompleteTrail d s S) (hx : (p, x) ∈ S) {n : ℕ} (hn : n+1 ≤ d) :
    Reg n s p x := (Level.build t hn).reg hx

theorem wave (t : CompleteTrail d s S) (hx : (p, x) ∈ S)
    {n : ℕ} (hn : n+1 ≤ d) (hj : n+j ≤ d) (v) :
    Joint n (fun p (z : ℝ × ℝ) => (s p z.1).wave j z.2) p (x, v) :=
  (Level.build t hn).wave hx hj v

/-- Transport extends to v=0 by continuity. -/
theorem transport (t : CompleteTrail d s S) (hx : (p, x) ∈ S) (hd : 2 ≤ d) :
    Transport (s p) x 1 := by
  have reg : Reg 1 s p x := by simpa using t.reg hx (n := 1) hd
  let f (z : ℝ × ℝ) := (s p z.1).W z.2
  have cd v : ContDiffAt ℝ 1 f (x, v) :=
    ((reg.comp (g := fun _ (z : ℝ × ℝ) => z.1) joint_id.fst).W joint_id.snd).contDiffAt
  let F v := fderiv ℝ f (x, v) (v, -1*(s p x).k)
  let G v := 1 * ((s p x).B v - (s p x).l * v * (s p x).W v)
  have cF : Continuous F := continuous_iff_continuousAt.mpr fun v =>
    (((cd v).continuousAt_fderiv (by simp)).comp_of_eq
      (continuousAt_const.prodMk continuousAt_id) rfl).clm_apply
        (continuousAt_id.prodMk continuousAt_const)
  have cG : Continuous G := continuous_const.mul ((t.physical hx).cont.sub
    ((continuous_const.mul continuous_id').mul (t.physical hx).contW))
  have h v (hv : v ≠ 0) : F v = G v := by
    have e : Moves f (x, v) (v, -1*(s p x).k) (f (x, v)) (G v) := by
      apply (split_move ((cd v).differentiableAt (by simp)) hv ?_).mpr (t.der hx (.W v hv))
      dsimp [Probe.rhs, f, G, State.rate]
      price +ideal +defeq
    exact e.velocity
  intro v
  refine ⟨(cd v).differentiableAt (by simp), rfl, ?_⟩
  exact closure_minimal (fun w hw => h w hw) (isClosed_eq cF cG)
    (dense_compl_singleton 0 v)

end CompleteTrail
end

/-! ## Assembling the arcs -/

open Set Filter Real
open scoped Topology
variable {P : Type} [TopologicalSpace P] {n : ℕ}

/-- Behavior relative to a horizon at c. -/
structure Signs (c y : ℝ) (s : State) : Prop where
  p : 0 < s.p
  l : 0 < s.l
  right : 0 < s.q ↔ c < y
  zero : s.q = 0 ↔ y = c
  slope : y ≤ c → s.k < 0

lemma Signs.left {c y : ℝ} {s : State} (h : Signs c y s) : s.q < 0 ↔ y < c := by
  rw [← not_le, le_iff_eq_or_lt, eq_comm, h.zero, h.right, eq_comm,
      ← le_iff_eq_or_lt, not_le]

lemma Signs.of_left {c y : ℝ} {s : State} (hy : y < c) (hq : s.q < 0)
    (hl : 0 < s.l) (hk : s.k < 0) : Signs c y s :=
  ⟨by rw [State.p]; price, hl,
    iff_of_false hq.not_gt hy.not_gt, iff_of_false hq.ne hy.ne, fun _ => hk⟩

/-- With a template for turning. -/
structure Tagged (param : Turn.Param) (c y : ℝ) (s : State) : Prop extends Signs c y s where
  turn : s.q < -(1/2) → ∀ v, s.B v = (Turn.st param s.q).B v

/-- Away from the turning region, so any template works. -/
structure NoTurn (c y : ℝ) (s : State) : Prop extends Signs c y s where
  lower : -(1/2) ≤ s.q

lemma NoTurn.tag {s : State} {c y : ℝ} (h : NoTurn c y s) (p) : Tagged p c y s :=
  ⟨h.toSigns, fun hq => (h.lower.not_gt hq).elim⟩

lemma Signs.rev {s : State} {c y c' y' : ℝ}
    (h : Signs c y s) (hy : c < y) (hy' : c' < y') :
    NoTurn c' y' s.rev := by
  have hq := h.right.mpr hy
  have hp : 0 < s.rev.p := by
    rw [State.rev_p hq, s.p_eq]
    price only [hq, h.l]
  have hl := div_pos h.p hq
  have qp : 0 < s.rev.q := hq
  exact ⟨⟨hp, hl, iff_of_true qp hy', iff_of_false qp.ne' hy'.ne', fun hc => (hy'.not_ge hc).elim⟩,
    by price only [qp]⟩

/-! ### Flat past -/

namespace Flat
variable {y : ℝ}

lemma dq (y) : HasDerivAt (fun z => (flat z).q) (-(flat y).k) y := by
  have d := hasDerivAt_id' y
  exact ((d.neg.mul (d.add_const 2)).div_const 2).congr_deriv (by rw [k, Pi.neg_apply]; ring)

lemma dk (hy : y ≠ 0) : (flat y).dk = 1 := by
  rw [(exact' hy).dk_eq, p hy, l, (flat y).has_c.empty (B y)]
  price +ideal

lemma dl (y) : (flat y).dl = 1 / y^2 := by
  rw [State.dl, l, (flat y).has_D.empty (B y), sub_zero, div_pow]; ring

lemma W (y) : (flat y).W = fun _ => 0 := by ext; simp [State.W, flat]

lemma der (hy : y ≤ -3) (i : Probe) :
    HasDerivAt (fun z => i.val (flat z)) (i.rhs (flat y)) y := by
  have d := hasDerivAt_id' y
  cases i
  · exact dq y
  · exact ((hasDerivAt_const y (-1 : ℝ)).div d (by price)).congr_deriv
      (by rw [Probe.rhs, dl]; ring)
  · rw [Probe.rhs, dk (by price)]; exact d.add_const 1
  case W =>
    simp only [Probe.val, Probe.rhs, State.rate, W]
    simpa [flat] using hasDerivAt_const y (0:ℝ)

lemma q_low (hy : y ≤ -3) : (flat y).q ≤ -1.5 := by rw [q]; price

lemma tagged (hy : y ≤ -3) {c : ℝ} (hc : y < c) (t : Turn.Param) :
    Tagged t c y (flat y) := by
  have hq := q_low hy
  exact ⟨Signs.of_left hc (by price) (by rw [l]; price) (by rw [k]; price),
    fun _ v => (Turn.pre _ hq v).symm⟩

lemma trail : Trail n (fun _ : P => flat) {z | z.2 ≤ -3} where
  exact' {p y} h := exact' (by change y ≤ -3 at h; price)
  probe h i := (der h i).hasDerivWithinAt
  bounded {p y} h := (q_low h).trans (by norm_num)
  strong := by
    let A := {z : P × ℝ | z.2 ≤ -3}
    have mem (z : A) : z.1.2 ≤ -3 := z.2
    have s : Series (fun z : A => flat z.1.2) := by
      refine ⟨?_, ?_, ?_, fun _ _ => joint_const⟩
      · dsimp [flat]; fun_prop
      · exact continuous_const.div continuous_subtype_val.snd (fun z => by price only [mem z])
      · dsimp [flat]; fun_prop
    exact s.strong (fun _ => empty _) (fun z => by price only [q_low (mem z)])

end Flat

/-! ### Turn profile -/

namespace Turn

def profile (p : Param) := arc (clock p) (st p)

lemma profile_eq (p x) : profile p (clock p x) = st p x :=
  read (clock_inc p) _ x

lemma negative {p : Param} {x} (hx : x ∈ Icc start (stop p)) :
    (st p x).q < 0 := hx.2.trans_lt (neg_lt_zero.mpr p.1.h_pos)

lemma Hit.tag {p} (h : Hit p) {c y} (hy : y ∈ Icc (-3) (clock p (stop p))) (hc : y < c) :
    Tagged p c y (profile p y) := by
  rw [← clock_start p] at hy
  obtain ⟨x, hx, rfl⟩ := clock_surj (clock_inc p) (continuous_slice (clock_reg p)) hy
  rw [profile_eq]
  have hn := h.safe.primary hx
  have hq := negative hx
  exact ⟨Signs.of_left hc hq hn.inner.1.1 hn.k.2, fun _ _ => rfl⟩

lemma trail {f : P → Param} (hf : Continuous f) (hit : ∀ p, Hit (f p)) :
    Trail n (fun p => profile (f p))
      {z | z.2 ∈ Icc (-3) (clock (f z.1) (stop (f z.1)))} := by
  let A := {z : P × ℝ | z.2 ∈ Icc start (stop (f z.1))}
  have hs : Strong n (fun z : A => st (f z.1.1) z.1.2) := by
    have cf : Continuous (fun z : A => f z.1.1) := hf.comp continuous_subtype_val.fst
    have s := Series.sample (fun z x => (reg _ x).param (t' := z) cf) continuous_subtype_val.snd
    exact s.strong (fun z => ((hit _).safe.evol z.2).physical)
      (fun z => (negative z.2).ne)
  have c : Continuous (fun z : P × ℝ => clock (f z.1) z.2) :=
    continuous_sample (fun z x => (clock_reg _ x).param' (q := z) (hf.comp continuous_fst))
      continuous_snd
  simpa only [profile, clock_start] using
    trail_arc (Y := fun p => clock (f p)) (s := fun p => st (f p))
      (fun p => clock_inc _) c (fun p => dc _) (a := fun _ => start) (b := fun p => stop (f p))
      (fun p _ hx => ⟨(hit p).safe.evol hx, ((hit p).safe.primary hx).toExact⟩) hs

end Turn

/-! ### Horizon profiles -/

namespace Horizon

def y (r : Horizon) (offset x : ℝ) := offset + r.clock x
def profile (r : Horizon) (offset : ℝ) := arc (r.y offset) r.st

variable {r : Horizon} {x : ℝ}

lemma Valid.inc (hr : r.Valid) (o) : StrictMono (r.y o) :=
  fun _ _ h => add_lt_add_right (hr.clock_inc h) _

lemma Valid.dc_y (hr : r.Valid) (o x) : HasDerivAt (r.y o) (r.speed x) x :=
  (hr.dc x).const_add _

lemma Valid.read (hr : r.Valid) (o x) : r.profile o (r.y o x) = r.st x :=
  Radial.read (hr.inc o) _ x

lemma Valid.wave_formula (hr : r.Valid) (ha : r.Active x) (hn : r.t.Thin n) (v) :
    (r.st x).wave n v = r.wave n x v := by
  induction n with
  | zero => rw [State.wave_zero, hr.W_eq ha]
  | succ n ih =>
    by_cases hz : (r.st x).z v = 0
    · rw [hr.wave_z_zero ha hz hn,
        State.wave_dead _ ((hr.physical ha).z_zero hz)]
    · have hn' := hn.lower (Nat.le_succ n)
      apply mul_left_cancel₀ hz
      rw [← State.wave_shift, ih hn', hr.wave_succ ha hn']

structure Fit (r : Horizon) (x : ℝ) : Prop where
  active : r.Active x
  exact' : (r.st x).Exact
  p : 0 < (r.st x).p
  l : 0 < (r.st x).l
  k : x ≤ 0 → r.k x < 0

lemma Near.fit (h : r.Near x) (hl : 0 < r.l x) : r.Fit x :=
  ⟨h.active, h.exact, lt_trans (by norm_num) h.toCore.p.1, hl, fun _ => h.k_neg⟩

lemma Return.fit (h : r.Return) (hx : x ∈ Icc (-1) 1) : r.Fit x :=
  (h.near (abs_le.mpr hx)).fit (h.l_pos (abs_le.mpr hx))

lemma Selected.fit (h : r.Selected) (hx : x ∈ Icc (-1) r.stop) : r.Fit x := by
  rcases le_or_gt x 0 with hl | hl
  · exact (h.toRun.left ⟨hx.1, hl⟩).fit (h.toRun.l_pos ⟨hx.1, hl⟩)
  · have g := h.toLive.cut ⟨hl.le, hx.2⟩
    exact ⟨g.active, g.constrained, g.outer.p.1, h.right_pos ⟨hl.le, hx.2⟩,
      fun he => (hl.not_ge he).elim⟩

lemma Valid.tag (hr : r.Valid) {b o y} (fit : ∀ x ∈ Icc (-1) b, r.Fit x)
    (hy : y ∈ Icc (r.y o (-1)) (r.y o b)) :
    NoTurn (r.y o 0) y (r.profile o y) := by
  obtain ⟨x, hx, rfl⟩ := clock_surj (hr.inc o)
    (continuous_iff_continuousAt.mpr fun x => (hr.dc_y o x).continuousAt) hy
  rw [hr.read]
  have h := fit x hx
  refine ⟨⟨h.p, h.l, ?_, ?_, fun hc => h.k ((hr.inc o).le_iff_le.mp hc)⟩,
    by price only [r.coords x, h.active.q]⟩
  · rw [(hr.inc o).lt_iff_lt]
    constructor <;> intro hc <;> price only [r.coords x, r.q_sign x, hc]
  · rw [(hr.inc o).injective.eq_iff]
    constructor <;> intro hc <;> price only [r.coords x, r.q_sign x, hc]

lemma Smooth.trail {g : P → Horizon} (hg : Smooth g ⊤)
    {o b : P → ℝ} (ho : Continuous o)
    (valid : ∀ p, (g p).Valid) (fit : ∀ p, ∀ x ∈ Icc (-1) (b p), (g p).Fit x)
    (thin : ∀ p, (g p).t.Thin n) :
    Trail n (fun p => (g p).profile (o p))
      {z | z.2 ∈ Icc ((g z.1).y (o z.1) (-1)) ((g z.1).y (o z.1) (b z.1))} := by
  have c : Continuous (fun z : P × ℝ => (g z.1).clock z.2) :=
    continuous_iff_continuousAt.mpr fun z => (hg.clock z.1 z.2).continuousAt
  refine trail_arc (a := fun _ => -1) (b := b)
    (fun p => (valid p).inc _) ((ho.comp continuous_fst).add c)
    (fun p => (valid p).dc_y _) (fun p _ hx =>
      ⟨(valid p).evol (fit p _ hx).active, (fit p _ hx).exact'⟩) ?_
  let A := {z : P × ℝ | z.2 ∈ Icc (-1) (b z.1)}
  have hs := hg.comp (g := fun z : A => z.1.1) continuous_subtype_val.fst
  refine ⟨hs.sample continuous_subtype_val.snd, fun z v i hi => ?_⟩
  refine (hs.wave i (JointEst.param continuous_subtype_val.snd) joint_id).congr ?_
  exact .of_forall fun w =>
    (valid _).wave_formula (fit _ _ w.1.2).active ((thin _).lower hi) _

end Horizon

/-! ### Finished profiles

Assemble the shots using y coordinates that increase to the future
in the first chart, to the past in the second. Here `pre` and `post`
meet at the entry section for the second chart.
-/

namespace Shot
variable (s : Shot)

/-- Upper edge in y (first orientation), a little beyond the second horizon. -/
def edge := -(s.back.y (-s.entry) (-1))

def warm := splice (-3) flat (Turn.profile s.turn)
def pre := splice s.joint s.warm (s.middle.profile s.joint)
def post := s.back.profile (-s.entry)

/-- Inner-chart state up to the second horizon. -/
def inside := splice s.entry s.pre (fun y => (s.post (-y)).rev)

/-- Outer-chart state up to the first horizon. -/
def outside := splice (-s.entry) s.post (fun y => (s.pre (-y)).rev)

namespace Good
variable {s} {y : ℝ}

lemma front (h : s.Good) : s.middle.y s.joint (-1) = s.joint := by
  have e : s.middle.clock (-1) = 0 := h.middle.toStart.clock
  rw [Horizon.y, e, add_zero]

lemma rear (h : s.Good) : s.back.y (-s.entry) 1 = -s.entry := by
  have e : s.back.clock 1 = 0 := h.back.toStart.clock
  rw [Horizon.y, e, add_zero]

lemma edge_neg : -s.edge = s.back.y (-s.entry) (-1) := neg_neg _

lemma d_neg : -s.d = s.back.y (-s.entry) 0 := by rw [Shot.d, Horizon.y]; ring

lemma order (h : s.Good) :
    -3 < s.joint ∧ s.joint < s.c ∧ s.c < s.entry ∧ s.entry < s.d ∧ s.d < s.edge := by
  have hm := h.middle.toValid.inc s.joint
  have hb := h.back.toValid.inc (-s.entry)
  refine ⟨lt_trans (by norm_num) h.hit.long, h.front.symm.trans_lt (hm (by norm_num)),
    hm h.middle.valid_time, neg_lt_neg_iff.mp ?_, neg_lt_neg_iff.mp ?_⟩
  · exact (d_neg.trans_lt (hb (by norm_num : (0:ℝ) < 1))).trans_eq h.rear
  · rw [d_neg, edge_neg]
    exact hb (by norm_num)

lemma turn_start : flat (-3) = Turn.profile s.turn (-3) := by
  simpa only [Turn.clock_start, Turn.st_start] using (Turn.profile_eq s.turn Turn.start).symm

lemma warm_top (h : s.Good) : s.warm s.joint = s.middle.profile s.joint s.joint := by
  have e := h.middle.toValid.read s.joint (-1)
  rw [h.front, h.launch.seam] at e
  exact (splice_right turn_start h.order.1.le).trans ((Turn.profile_eq _ _).trans e.symm)

lemma pre_top (h : s.Good) : s.pre s.entry = s.middle.st s.middle.stop :=
  (splice_right h.warm_top (by price only [h.order])).trans (h.middle.toValid.read ..)

lemma post_top (h : s.Good) : s.post (-s.entry) = (s.middle.st s.middle.stop).rev := by
  simpa only [h.rear, post, h.link.seam] using h.back.toValid.read (-s.entry) 1

lemma seam_in (h : s.Good) : s.pre s.entry = (s.post (-s.entry)).rev := by
  rw [h.pre_top, h.post_top, h.middle.toLive.outer.toPhysical.rev_rev h.middle.endpos]

lemma seam_out (h : s.Good) : s.post (-s.entry) = (s.pre (- -s.entry)).rev := by
  rw [h.post_top, neg_neg, h.pre_top]

lemma tag_pre (h : s.Good) (hy : y ≤ s.entry) : Tagged s.turn s.c y (s.pre y) := by
  unfold pre warm splice
  have := h.order
  split
  · split
    · exact Flat.tagged ‹_› (by price) _
    · exact h.hit.tag (show y ∈ Icc (-3) s.joint by price) (by price)
  · exact (h.middle.toValid.tag (fun _ => h.middle.fit)
      (by rw [h.front]; exact ⟨by price, hy⟩)).tag _

lemma tag_post (h : s.Good) (hy : y ∈ Icc (-s.edge) (-s.entry)) :
    NoTurn (-s.d) y (s.post y) := by
  rw [d_neg]
  exact h.back.toValid.tag (fun _ => h.back.fit)
    (by rw [← edge_neg, h.rear]; exact hy)

lemma tag_in (h : s.Good) (hy : y < s.d) : Tagged s.turn s.c y (s.inside y) := by
  have := h.order
  unfold inside splice
  split
  · exact h.tag_pre ‹_›
  · exact ((h.tag_post (by price)).rev (by price) (by price)).tag _

lemma tag_out (h : s.Good) (hy : y ∈ Ioo (-s.edge) (-s.c)) :
    NoTurn (-s.d) y (s.outside y) := by
  have := h.order
  unfold outside splice
  split
  · exact h.tag_post (by price)
  · exact (h.tag_pre (by price)).rev (by price) (by price)

lemma past (h : s.Good) (hy : y ≤ -3) : s.inside y = flat y := by
  have := h.order
  rw [inside, splice_left, pre, splice_left, warm, splice_left]
  all_goals price

lemma apex (h : s.Good) : s.inside s.c = s.middle.st 0 := by
  rw [inside, splice_left h.order.2.2.1.le, pre, splice_right h.warm_top h.order.2.1.le]
  exact h.middle.toValid.read ..

lemma second (h : s.Good) : s.outside (-s.d) = s.back.st 0 := by
  rw [outside, splice_left (neg_le_neg h.order.2.2.2.1.le), d_neg]
  exact h.back.toValid.read ..

end Good

/-- Family of shots with parameters small enough for the desired wave depth n. -/
structure Fine (n : ℕ) (f : P → Shot) : Prop extends Family f where
  thin (p) : (f p).t.Thin n

def domIn (f : P → Shot) : Set (P × ℝ) := {z | z.2 < (f z.1).d}

def domOut (f : P → Shot) : Set (P × ℝ) := {z | z.2 ∈ Ioo (-(f z.1).edge) (-(f z.1).c)}

variable {s} {f : P → Shot}

lemma Family.edge (h : Family f) : Continuous (fun p => (f p).edge) :=
  (h.entry.neg.add (continuous_sample h.back.clock continuous_const)).neg

namespace Fine

lemma warm (h : Fine n f) : Trail n (fun p => (f p).warm) {z | z.2 ≤ (f z.1).joint} :=
  Flat.trail.splice (Turn.trail h.turn (fun p => (h.good p).hit)) continuous_const
    (fun _ => Good.turn_start) (fun _ _ _ hm => hm) (fun _ _ hu hm => ⟨hm, hu⟩)

lemma middle_thin (h : Fine n f) (p) : (f p).middle.t.Thin n := by
  rw [(h.good p).launch.target]; exact h.thin p

lemma pre (h : Fine n f) : Trail n (fun p => (f p).pre) {z | z.2 ≤ (f z.1).entry} :=
  h.warm.splice (h.middle.trail h.joint (fun p => (h.good p).middle.toValid)
      (fun p _ => (h.good p).middle.fit) h.middle_thin)
    h.joint (fun p => (h.good p).warm_top) (fun _ _ _ hm => hm)
    (fun p _ hu hm => ⟨(h.good p).front.trans_le hm, hu⟩)

lemma post (h : Fine n f) :
    Trail n (fun p => (f p).post) {z | z.2 ∈ Icc (-(f z.1).edge) (-(f z.1).entry)} :=
  (h.back.trail h.entry.neg (fun p => (h.good p).back.toValid)
    (fun p _ => (h.good p).back.fit)
    (fun p => by rw [(h.good p).link.target]; exact (h.middle_thin p).half)).mono
    fun _ hz => ⟨Good.edge_neg.symm.trans_le hz.1, hz.2.trans_eq (h.good _).rear.symm⟩

lemma template (h : Fine n f) (p : P) (z : ℝ × ℝ) :
    Joint ⊤ (fun p (z : ℝ × ℝ) => (Turn.st (f p).turn z.1).B z.2) p z :=
  ((Turn.reg _ z.1).field z.2).param' h.turn

theorem inside (h : Fine n f) :
    CompleteTrail n (fun p => (f p).inside) (domIn f) := by
  let R : Set (P × ℝ) := {z | z.2 ∈ Ico (f z.1).entry (f z.1).d}
  have m (p y) (hy : (p, y) ∈ R) : -y ∈ Icc (-(f p).edge) (-(f p).entry) := by
    change y ∈ Ico (f p).entry (f p).d at hy
    price only [hy, (h.good p).order]
  have r := h.post.rev (R := R) m (fun p y hy =>
    ((h.good p).tag_post (m p y hy)).right.mpr (neg_lt_neg hy.2))
  exact ⟨h.pre.splice r h.entry (fun p => (h.good p).seam_in)
      (fun _ _ _ hm => hm) (fun _ _ hu hm => ⟨hm, hu⟩),
    isOpen_lt continuous_snd (h.d.comp continuous_fst),
    _, h.template, (fun p _ hy => ((h.good p).tag_in hy).turn)⟩

theorem outside (h : Fine n f) :
    CompleteTrail n (fun p => (f p).outside) (domOut f) := by
  let R : Set (P × ℝ) := {z | z.2 ∈ Ico (-(f z.1).entry) (-(f z.1).c)}
  have m (p y) (hy : (p, y) ∈ R) : -y ≤ (f p).entry := neg_le.mp hy.1
  have r := h.pre.rev (R := R) m (fun p y hy =>
    ((h.good p).tag_pre (m p y hy)).right.mpr (lt_neg.mp hy.2))
  exact ⟨h.post.splice r h.entry.neg (fun p => (h.good p).seam_out)
      (fun _ _ hu hm => ⟨hu.1.le, hm⟩) (fun _ _ hu hm => ⟨hm, hu.2⟩),
    (isOpen_lt (h.edge.neg.comp continuous_fst) continuous_snd).inter
      (isOpen_lt continuous_snd (h.c.neg.comp continuous_fst)),
    _, h.template, (fun p _ hy => (((h.good p).tag_out hy).tag _).turn)⟩

lemma overlap (h : Fine n f) {p y} (hy : y ∈ Ioo (f p).c (f p).d) :
    (f p).outside (-y) = ((f p).inside y).rev := by
  rw [Shot.inside, Shot.outside]
  rcases le_total y (f p).entry with hi | hi
  · rw [splice_left hi, splice_right (h.good p).seam_out (neg_le_neg hi), neg_neg]
  · rw [splice_left (neg_le_neg hi), splice_right (h.good p).seam_in hi]
    have hr : -y ∈ Icc (-(f p).edge) (-(f p).entry) := by
      price only [hy, hi, (h.good p).order]
    exact ((h.post.exact' (p := p) (y := -y) hr).toPhysical.rev_rev
      (((h.good p).tag_post hr).right.mpr (neg_lt_neg hy.2))).symm

end Fine

theorem build_fine (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : ℝ → Shot, Fine n f ∧ (∀ p, (f p).κ < ε) ∧ ∀ δ > 0, ∃ p, (f p).κ < δ := by
  obtain ⟨f, hf, b, i⟩ := build (ε := min (ε/2) (1/(4*n+1))) (by price)
  refine ⟨f, ⟨hf, fun p => ?_⟩, fun p => ?_, i⟩
  · unfold Target.Thin
    price only [b p]
  · price only [(hf.good p).rate, b p, hε]

end Shot

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Radial
