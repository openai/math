module
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.Game
import OAI.NumberTheory.BSD.RADCOM.C06.Split.CellGame

/-!
# Conditioning in the two-anchor game

Duel slicing lets us represent arbitrary rectangular pieces by further duels; cutting the full
rectangle at slope thresholds proves regularity of the contest. Then the conditioning estimate
for represented rectangles, not just whole duels, uses additivity of represented label measure
under rectangular refinement.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Split
open Sheet Ob Cut Coh Label MeasureTheory TopologicalSpace OAI.NumberTheory.HeckeWeil.AR Set

variable {W : Coh} {G : Type} [MeasurableSpace G] [Group G] {o : Root W G}
  {d : Duel o} {E : Set G} {s : Shore o} {x x' y y' : W.G.Cut}

local notation:max "F(" t ")" => Ob.full (gen (Shore.B t))

omit [Group G] in
lemma Shore.Window.trans {z} (a : s.Window x y) (b : s.Window y z) : s.Window x z :=
  ⟨a.lo, b.hi, a.le.trans b.le⟩

lemma Shore.Valid.low (v : s.Valid) (k : s.Inv x) : s.Window ⊥ x :=
  ⟨v.inv_bot, k, bot_le⟩

lemma Shore.Valid.high (v : s.Valid) (k : s.Inv x) : s.Window x F(s) :=
  ⟨k, v.inv_full, k.reg.le⟩

namespace Duel.Valid

omit [Group G] in
lemma cut_le (d : Duel o) (E : Set G) : d.V.cut E ≤ F(d.l) * F(d.r) := by
  rw [← full_mul]
  exact d.V.cut_le_full E

lemma len_event (d : Duel o) (hE : MeasurableSet E) :
    len (d.V.cut E) = (o.game.law d E : ℝ) :=
  d.V.len_proj hE

lemma law_add {d e f : Duel o}
    (k : ∀ E, MeasurableSet E → (o.game.law d E : ℝ) = o.game.law e E + o.game.law f E) :
    o.game.law d = o.game.law e + o.game.law f := by
  refine FiniteMeasure.eq_of_forall_apply_eq _ _ fun E hE => ?_
  apply NNReal.eq
  change _ = ((o.game.law e : Measure G) + (o.game.law f : Measure G)).real E
  rw [measureReal_add_apply]
  exact k E hE

variable [W.Metric]

lemma part_mass (h : d.Valid) (hE : MeasurableSet E) :
    (o.game.part d E).mass = (o.game.law d E : ℝ) :=
  (mass_low (h.integral.reg E)).trans (len_event d hE)

lemma mass (h : d.Valid) :
    o.game.mass d = (o.game.left d).mass * (o.game.right d).mass := by
  change (o.game.law d univ : ℝ) = (W.slope d.l.B).mass * (W.slope d.r.B).mass
  rw [← len_event d .univ, cut_univ, full_mul, len_mul le_rfl le_rfl, ← cellLaw_full h.left.bundle,
    ← cellLaw_full h.right.bundle, mass_low h.left.bundle.reg_full,
    mass_low h.right.bundle.reg_full]

lemma part_compl [W.TensorCompat] (h : d.Valid) (hE : MeasurableSet E) :
    o.game.part d E + o.game.part d Eᶜ = o.game.total d := by
  have b := Box.full h.integral.bundle
  have l : d.V.Stable (gen (d.l.B*d.r.B)).full := by
    change d.V.Stable (W.η.ob _).full
    rw [← h.integral.obj]
    exact d.V.stable_full
  have r := b.split h.integral d.V.stable_bot l hE
  rw [bot_inf_eq, bot_inf_eq, inf_eq_right.mpr (h.integral.reg E).le,
    inf_eq_right.mpr (h.integral.reg Eᶜ).le, cellLaw_full h.integral.bundle,
    W.slope_mul h.left.bundle h.right.bundle] at r
  exact r

structure Rep (d : Duel o) (x x' y y' : W.G.Cut) where
  state : Duel o
  valid : state.Valid
  left : o.game.left state = cellLaw d.l.B x x'
  right : o.game.right state = cellLaw d.r.B y y'
  part {E : Set G} : MeasurableSet E → o.game.part state E = d.region x x' y y' E

omit [W.Metric] in
lemma region_full (d : Duel o) (E) :
    d.region ⊥ F(d.l) ⊥ F(d.r) E = o.game.part d E := by
  rw [region, bot_mul_cut, mul_bot_cut, sup_idem, bot_inf_eq, inf_eq_right.mpr (cut_le d E)]
  rfl

variable [W.Strict] [MeasurableMul₂ G] [MeasurableInv G]

noncomputable def rep (h : d.Valid) (i : d.l.Window x x') (j : d.r.Window y y') :
    Rep d x x' y y' := Classical.choice (by
  obtain ⟨e, he, l, r, v⟩ := h.slice i j
  refine ⟨e, he, (congrArg W.slope l).trans i.box.slope, (congrArg W.slope r).trans j.box.slope, ?_⟩
  intro E hE
  have a := cellLaw_slice (i.sat.mul j.sat) h.integral v hE
  rw [windows_low i j, windows_high i j] at a
  change cellLaw (e.l.B * e.r.B) _ _ = _
  rw [congrArg₂ (· * ·) l r]
  exact a)

section Regular
variable [W.TensorCompat]

omit [W.Strict] [MeasurableMul₂ G] [MeasurableInv G] in
lemma mkFork (h : d.Valid) {e f : Duel o} (he : e.Valid) (hf : f.Valid)
    (tot : o.game.total d = o.game.total e + o.game.total f)
    (sub : ∀ E, MeasurableSet E → ∀ t,
      (o.game.part d E).call t ≤ (o.game.part e E).call t + (o.game.part f E).call t) :
    o.game.Fork d e f := by
  have add {E} (hE : MeasurableSet E) : o.game.part d E = o.game.part e E + o.game.part f E := by
    rw [← h.part_compl hE, ← he.part_compl hE, ← hf.part_compl hE] at tot
    apply SLaw.call_ext
    intro t
    rw [SLaw.call_add]
    have a := congrArg (fun u : SLaw => u.call t) tot
    simp only [SLaw.call_add] at a
    exact (sub E hE t).antisymm (by linarith only [a, sub _ hE.compl t])
  refine ⟨he, hf, law_add (fun E hE => ?_), add⟩
  rw [← h.part_mass hE, ← he.part_mass hE, ← hf.part_mass hE, add hE, SLaw.mass_add]

omit [W.TensorCompat] [MeasurableMul₂ G] [MeasurableInv G] in
lemma sub (h : d.Valid) (k : W.Reg (d.l.B*d.r.B) x) (E t) :
    (o.game.part d E).call t ≤
      (cellLaw (d.l.B*d.r.B) ⊥ (x ⊓ d.V.cut E)).call t +
      (cellLaw (d.l.B*d.r.B) (x ⊓ d.V.cut E) (F(d.l)*F(d.r) ⊓ d.V.cut E)).call t := by
  rw [inf_eq_right.mpr (cut_le d E)]
  have a := h.integral.reg E
  have b := k.inf a
  exact b.leftSeg.call_subadd (b.segment a inf_le_right) t

omit [MeasurableMul₂ G] [MeasurableInv G] in
lemma cutting (h : s.Valid) (t) :
    ∃ x, s.Inv x ∧
      cellLaw s.B ⊥ x = (W.slope s.B).restrict (Ici t) ∧
      cellLaw s.B x F(s) = (W.slope s.B).restrict (Iio t) := by
  refine ⟨_, h.inv_peak h.window t, ?_⟩
  rw [← cellLaw_full h.bundle, h.window.box.peak_hi]
  exact h.window.box.seg.split_hi t

lemma regular : o.game.Regular where
  mass := mass
  part_mass := part_mass
  part_compl := part_compl
  cut_left {d} hd t := by
    have h : d.Valid := hd
    obtain ⟨x, k, l, r⟩ := cutting h.left t
    let a := h.rep (h.left.low k) h.right.window
    let b := h.rep (h.left.high k) h.right.window
    have w := cellLaw_full h.right.bundle
    refine ⟨_, _, ?_, a.left.trans l, b.left.trans r, a.right.trans w, b.right.trans w⟩
    apply h.mkFork a.valid b.valid
    · unfold Contest.total
      rw [a.left, a.right, b.left, b.right, l, r, w, ← add_mul,
        ← compl_Ici, SLaw.restrict_add_compl _ measurableSet_Ici]
      rfl
    · intro E hE t
      rw [a.part hE, b.part hE]
      simp only [region, bot_mul_cut, mul_bot_cut, sup_bot_eq, bot_inf_eq]
      exact h.sub (k.reg.mul h.right.bundle.reg_full) E t
  cut_right {d} hd t := by
    have h : d.Valid := hd
    obtain ⟨x, k, l, r⟩ := cutting h.right t
    let a := h.rep h.left.window (h.right.low k)
    let b := h.rep h.left.window (h.right.high k)
    have w := cellLaw_full h.left.bundle
    refine ⟨_, _, ?_, a.right.trans l, b.right.trans r, a.left.trans w, b.left.trans w⟩
    apply h.mkFork a.valid b.valid
    · unfold Contest.total
      rw [a.right, a.left, b.right, b.left, l, r, w, ← mul_add,
        ← compl_Ici, SLaw.restrict_add_compl _ measurableSet_Ici]
      rfl
    · intro E hE t
      rw [a.part hE, b.part hE]
      simp only [region, bot_mul_cut, mul_bot_cut, bot_sup_eq, bot_inf_eq]
      exact h.sub (h.left.bundle.reg_full.mul k.reg) E t

end Regular

/-! Inheritance of matching: rectangular additivity. -/

lemma law_rep (h : d.Valid) (i : d.l.Window x x') (j : d.r.Window y y')
    (hE : MeasurableSet E) :
    (o.game.law (h.rep i j).state E : ℝ) =
      len (x'*y' ⊓ d.V.cut E) - len (x*y' ⊓ d.V.cut E) -
      len (x'*y ⊓ d.V.cut E) + len (x*y ⊓ d.V.cut E) := by
  have b : Box (d.l.B*d.r.B) (x*y' ⊔ x'*y) (x'*y') :=
    ⟨(i.lo.reg.mul j.hi.reg).sup (i.hi.reg.mul j.lo.reg), i.hi.reg.mul j.hi.reg,
      sup_le (mul_le_mul' i.le le_rfl) (mul_le_mul' le_rfl j.le)⟩
  rw [← (h.rep i j).valid.part_mass hE, (h.rep i j).part hE, region,
    (b.inf (h.integral.reg E)).mass,
    sup_inf_cut (h.stable i.lo j.hi) (h.stable i.hi j.lo)]
  have v := len_val (x*y' ⊓ d.V.cut E) (x'*y ⊓ d.V.cut E)
  rw [inf_inf_inf_comm, inf_idem,
    mul_inf_mul_cut i.lo.reg.le i.hi.reg.le j.hi.reg.le j.lo.reg.le,
    inf_eq_left.mpr i.le, inf_eq_right.mpr j.le] at v
  linarith only [v]

lemma law_rep_full (h : d.Valid) :
    o.game.law (h.rep h.left.window h.right.window).state = o.game.law d := by
  refine FiniteMeasure.eq_of_forall_apply_eq _ _ fun E hE => NNReal.eq ?_
  rw [← (h.rep _ _).valid.part_mass hE, (h.rep _ _).part hE, region_full, h.part_mass hE]

variable [TopologicalSpace G] [CompactSpace G] [MetrizableSpace G] [BorelSpace G]
  {p : ProbabilityMeasure G}

omit [W.Metric] [W.Strict] [MeasurableMul₂ G] [MeasurableInv G] in
lemma descend (hp : o.game.MaxLaw p) (v : s.Valid)
    (f : {x y : W.G.Cut} → s.Window x y → Duel o)
    (valid : ∀ {x y} (i : s.Window x y), (f i).Valid)
    (add : ∀ {x y z} (i : s.Window x y) (j : s.Window y z),
      o.game.law (f (i.trans j)) = o.game.law (f i) + o.game.law (f j))
    (m : o.game.Matches p (f v.window))
    (i : s.Window x y) :
    o.game.Matches p (f i) :=
  have l := v.low i.lo
  have a := hp.matches_left m (valid _) (valid _) (add (l.trans i) (v.high i.hi))
  (hp.matches_add a (valid _) (valid _) (add l i)).2

lemma matches_rep (hp : o.game.MaxLaw p) (h : d.Valid) (m : o.game.Matches p d)
    (i : d.l.Window x x') (j : d.r.Window y y') :
    o.game.Matches p (h.rep i j).state := by
  refine descend hp h.left (fun a => (h.rep a j).state)
    (fun a => (h.rep a j).valid) ?_ ?_ i
  · intro x y z a b
    refine law_add fun E hE => ?_
    rw [h.law_rep _ _ hE, h.law_rep _ _ hE, h.law_rep _ _ hE]
    ring
  refine descend hp h.right (fun a => (h.rep h.left.window a).state)
    (fun a => (h.rep _ a).valid) ?_ ?_ j
  · intro x y z a b
    refine law_add fun E hE => ?_
    rw [h.law_rep _ _ hE, h.law_rep _ _ hE, h.law_rep _ _ hE]
    ring
  · rw [Contest.Matches, h.law_rep_full]
    exact m

lemma conditioning [W.TensorCompat] (hp : o.game.MaxLaw p)
    (h : d.Valid) (m : o.game.Matches p d)
    (i : d.l.Window x x') (j : d.r.Window y y') (hE : MeasurableSet E) :
    d.region x x' y y' E =
      p E • (cellLaw d.l.B x x' * cellLaw d.r.B y y') := by
  rw [← (h.rep i j).part hE,
    regular.part_eq hp (h.rep i j).valid (h.matches_rep hp m i j) hE,
    Contest.total, (h.rep i j).left, (h.rep i j).right]

end Duel.Valid

public theorem gameTheory : GameTheory where
  play _ := {
    regular := Duel.Valid.regular
    pad h p q := ⟨h.pad p q, Duel.law_pad ..⟩
    region hp h m x x' i y y' j := h.conditioning hp m ⟨x, x', i⟩ ⟨y, y', j⟩
  }

end OAI.NumberTheory.BSD.RADCOM.Split
