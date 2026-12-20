module

public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Cross
public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Subst

/-!
# The pure inequality: reversal and extension

First suppose the pure inequality holds with *first* test a probe. We
show this implies the reversed, hence all pure inequalities. We use a
scalar optimizer argument (near optimizers so closedness not required).

We then prove `ProbeOpt.ei`: EI follows from the optimizer bound for
probe pairs.

Lastly we record stability under substitutions.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open Filter Topology OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Energy

variable {B : Blocks} {v : Dims B} {ι : Type*}

namespace Energy.Side

/-- PSD side induction by splitting the test as a sum of rank-one
probes; charges may be assigned to one summand. -/
@[elab_as_elim]
theorem psd_induction {motive : ∀ a : Side v ι, 0 ≤ a → Prop}
    (a : Side v ι) (ha : 0 ≤ a)
    (probe : ∀ (p : Probe v) (m : ι → ℝ) (hm : 0 ≤ m), motive (p.sq, m) ⟨p.sq_nonneg, hm⟩)
    (add : ∀ b c (hb : 0 ≤ b) (hc : 0 ≤ c), motive b hb → motive c hc →
      motive (b+c) (add_nonneg hb hc)) :
    motive a ha := by
  obtain ⟨X, m⟩ := a
  obtain ⟨hX, hm⟩ : 0 ≤ X ∧ 0 ≤ m := ha
  change motive (X, m) ⟨hX, hm⟩
  induction X, hX using Form.psd_induction generalizing m with
  | probe p => exact probe p m hm
  | add X Y hX hY ihx ihy =>
    simpa only [Prod.mk_add_mk, add_zero] using
      add (X, m) (Y, 0) _ _ (ihx m hm) (ihy 0 le_rfl)

end Energy.Side

namespace Deg

variable {L : Type*} [RankLat L]

section ReversalScalar

variable {d g : Deg L ℝ}

/-- Suppose the first variation in direction d at g charged by x is
at least J + d(x) for every simple x. Then the gain on adding g to d
is at least J. -/
theorem EFin.reverse (hd : d.EFin) (hg : g.EFin) {J : ℝ}
    (h : ∀ x, d.FinReg x →
      ∀ t : ℝ, 0 < t →
        (g.charge x 1).s + t * (J + d.fd x) ≤ (g.charge x 1 + t • d).s) :
    d.s + J ≤ (d+g).s := by
  refine (le_sub_iff_add_le).mp (hd.s_le_iff.mpr ?_)
  intro x hx
  let c := g.charge x 1
  have hc : c.EFin := hg.charge _ zero_le_one
  obtain ⟨u, hu, huc, r, hr, hud⟩ := (hc.direction_iff hd _).mp (h _ hx)
  have hcf := hc.tendsto_fd (Eventually.of_forall fun n => hc.adm (hu n).1) huc
  -- 2 c.s - 2 c.s cancels; charge term estimated by Young.
  have step (n) :
      d.fd (u n) + ((c.obj (u n) + c.obj (u n)) - c.fd (u n)) ≤
        (d+g).s + size x ^ 2 / 2 := by
    have du := hd.adm (hu n).2
    have gu := hg.adm (show g.FinReg (u n) from (hu n).1)
    have bound := (hd.add hg).obj_le (du.add gu)
    rw [obj, fd_add du gu] at bound
    rw [obj, gu.fd_charge, smul_eq_mul, mul_one, pair]
    linarith [sq_nonneg (dist x (u n))]
  have hr' := le_of_tendsto (hud.add ((huc.add huc).sub hcf)) (Eventually.of_forall step)
  rw [obj]
  linarith

end ReversalScalar

variable {d : Deg L (Form v)} {e : Euler v}
variable [Fintype ι] {f : ι → F L} {a b : Side v ι}

/-- Pure bound on one list, in real-valued form.
Use when `EGrowth`. -/
@[expose] def Pure (d : Deg L (Form v)) (e : Euler v) (f : ι → F L)
    (a b : Side v ι) : Prop :=
  (d.side f a).s + d.cross e f a b ≤ (d.side f (a+b)).s

/-- Pure bound with first test a probe. -/
@[expose] def Forward (d : Deg L (Form v)) (e : Euler v) (f : ι → F L) : Prop :=
  ∀ (p : Probe v) {m : ι → ℝ}, 0 ≤ m → ∀ {b}, 0 ≤ b → d.Pure e f (p.sq, m) b

theorem EGrowth.pure_iff (hd : d.EGrowth) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    d.Pure e f a b ↔
      (d.side f a).energy + (d.cross e f a b : EReal) ≤ (d.side f (a+b)).energy := by
  rw [← (hd.side f ha).coe_s, ← (hd.side f (add_nonneg ha hb)).coe_s,
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  exact Iff.rfl

private theorem pure_rev (hd : d.EGrowth) (he : e.IsSymm)
    (h : ∀ ⦃x⦄, d.FinReg x → d.Forward e (prepend x f))
    (ha : 0 ≤ a) (p : Probe v) (m : ι → ℝ) (hm : 0 ≤ m) :
    d.Pure e f a (p.sq, m) := by
  let b : Side v ι := (p.sq, m)
  change d.Pure e f a b
  rw [Pure, side_add]
  refine (hd.side f ha).reverse (hd.side f (show 0 ≤ b from ⟨p.sq_nonneg, hm⟩)) ?_
  intro x hx t ht
  have step : d.Pure e (prepend x f) (b.cons 1) (t • a.cons 0) :=
    h (show d.FinReg x from hx) p (prepend_nonneg zero_le_one hm)
      (smul_nonneg ht.le <| Side.cons_nonneg le_rfl ha)
  simpa only [Pure, side_add, side_smul, map_smul, smul_eq_mul, cross_cons (hx := hd.adm hx),
    side_cons, charge_zero, one_mul, zero_mul, mul_zero, add_zero,
    d.cross_comm f b a he] using step

/-- Removing a quadratic error by convexity at zero, for PSD sides. -/
theorem EGrowth.remove_error (hd : d.EGrowth) (ha : 0 ≤ a) (hb : 0 ≤ b) (C : ℝ) {r : ℝ}
    (h : ∀ t ∈ Set.Ioc (0:ℝ) 1,
      (d.side f a).s + (t*r - t^2*C) ≤ (d.side f (a + t • b)).s) :
    (d.side f a).s + r ≤ (d.side f (a + b)).s := by
  refine real_euler_of_error C fun t ht => (h t ht).trans ?_
  rw [show a + t • b = (1-t) • a + t • (a+b) by
    rw [sub_smul, one_smul, smul_add, ← add_assoc, sub_add_cancel]]
  exact (hd.convexOn_side f).2 (x := a) (y := a+b) ha (add_nonneg ha hb)
    (sub_nonneg.mpr ht.2) ht.1.le (sub_add_cancel 1 t)

private def PureRight (d : Deg L (Form v)) (e : Euler v) (f : ι → F L)
    (b : Side v ι) : Prop :=
  ∀ ⦃a⦄, 0 ≤ a → ∀ t : ℝ, 0 ≤ t → d.Pure e f a (t • b)

private theorem PureRight.combine (hd : d.EGrowth)
    {c : Side v ι} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : PureRight d e f b) (h' : PureRight d e f c) :
    PureRight d e f (b+c) := by
  intro a ha t ht
  refine hd.remove_error ha (smul_nonneg ht (add_nonneg hb hc))
    (-(t^2 * d.cross e f b c)) fun s hs => ?_
  rw [smul_smul, smul_add (s*t), ← add_assoc]
  have hst := mul_nonneg hs.1.le ht
  refine le_trans ?_ (h' (add_nonneg ha (smul_nonneg hst hb)) (s*t) hst)
  refine le_trans ?_ (add_le_add_left (h ha (s*t) hst) _)
  exact le_of_eq (by
    simp only [map_smul, map_add, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    ring)

/-- From the probe-first inequalities to all pure inequalities.
Note the extra charge; no assumptions on the list f provided
`Forward` is available for each enlarged list. -/
theorem EGrowth.reversal (hd : d.EGrowth) (he : e.IsSymm)
    (h : ∀ ⦃x⦄, d.FinReg x → d.Forward e (prepend x f))
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    d.Pure e f a b := by
  suffices PureRight d e f b by
    simpa only [one_smul] using this ha 1 zero_le_one
  induction b, hb using Side.psd_induction with
  | probe p m hm =>
    intro a ha t ht
    simpa only [Prod.smul_mk, Probe.sq_smul, Real.sq_sqrt ht] using
      pure_rev hd he h ha (√t • p) (t • m) (smul_nonneg ht hm)
  | add b c hb hc ih ih' => exact PureRight.combine hd hb hc ih ih'

/-- Mixed inequalities on probe pairs. -/
@[expose] def Mixed (d : Deg L (Form v)) (e : Euler v) (f : ι → F L) : Prop :=
  ∀ (p q : Probe v) {m n z : ι → ℝ}, Coeff m n z →
    (d.side f (p.sq, m)).s + d.adjust e f (p.sq, m) (q.sq, n) (p.xy q, z) (p.k q) ≤
      (d.side f ((p.sq, m) + (q.sq, n))).s

theorem Mixed.pure (h : d.Mixed e f) (p q : Probe v)
    {m n : ι → ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) :
    d.Pure e f (p.sq, m) (q.sq, n) := by
  simpa only [adjust_test, Pure] using h p q (.pure hm hn)

/-- Construct EI from forward and mixed inequalities. -/
theorem EGrowth.ei_of_forward (hd : d.EGrowth) (he : e.IsSymm)
    (h : ∀ {ι : Type} [Fintype ι] {f : ι → F L}, (∀ i, d.FinReg (f i)) →
      d.Forward e f ∧ d.Mixed e f) :
    d.EI e := by
  refine ⟨hd, he, ?_⟩
  intro ι _ f hf a b z k hc
  rw [← (hd.side f hc.left).coe_s, ← (hd.side f (add_nonneg hc.left hc.right)).coe_s,
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  cases hc with
  | pure ha hb =>
    rw [adjust_pure]
    exact hd.reversal he (fun _ hx => (h (prepend_all hx hf)).1) ha hb
  | mixed p q h' => exact (h hf).2 p q h'

theorem EGrowth.s_ge_of_opt (hd : d.EGrowth) (hb : 0 ≤ b) (ha : 0 ≤ a) {x : F L}
    (hx : d.Adm x) (ho : (d.side f a).IsOpt x) :
    (d.side f a).s + (d.side f b).fd x ≤ (d.side f (a+b)).s := by
  apply le_trans _ ((hd.side f (add_nonneg ha hb)).obj_le (hx.side _ _))
  rw [← ho.obj_eq, obj, obj, hx.fd_side_add]
  exact le_of_eq (by ring)

/-- Forward inequality from the optimizer bound on probes. -/
theorem EGrowth.forward_of_opt (hd : d.EGrowth)
    (h : ∀ (p q : Probe v) {m n : ι → ℝ}, 0 ≤ m → 0 ≤ n →
        ∃ u : F L, d.Adm u ∧ (d.side f (p.sq, m)).IsOpt u ∧
          d.cross e f (p.sq, m) (q.sq, n) ≤ (d.side f (q.sq, n)).fd u) :
    d.Forward e f := by
  intro p m hm b hb
  let a : Side v ι := (p.sq, m)
  have ha : 0 ≤ a := ⟨p.sq_nonneg, hm⟩
  have ha' := hd.side f ha
  obtain ⟨x, hx, ho, -⟩ := h p p hm hm
  refine le_trans ?_ (hd.s_ge_of_opt hb ha hx ho)
  refine add_le_add le_rfl ?_
  change d.cross e f a b ≤ (d.side f b).fd x
  induction b, hb using Side.psd_induction with
  | probe q n hn =>
    obtain ⟨u, -, ho', h'⟩ := h p q hm hn
    rw [← ha'.opt_eq ho, ha'.opt_eq ho']
    exact h'
  | add b c _ _ ih ih' =>
    rw [map_add, hx.fd_side_add]
    exact add_le_add ih ih'

theorem ProbeOpt.ei (h : d.ProbeOpt e) (hd : d.EGrowth) (he : e.IsSymm) :
    d.EI e := by
  refine hd.ei_of_forward he fun {ι} _ {f} hf => ⟨hd.forward_of_opt ?_, ?_⟩
  · intro p q m n hm hn
    simpa only [adjust_test] using h hf p q (.pure hm hn)
  · intro p q m n z hc
    obtain ⟨x, hx, ho, hle⟩ := h hf p q hc
    have hle' := hd.s_ge_of_opt (b := (q.sq, n)) (a := (p.sq, m))
      ⟨q.sq_nonneg, hc.right⟩ ⟨p.sq_nonneg, hc.left⟩ hx ho
    exact (add_le_add le_rfl hle).trans hle'

theorem ESystem.of_probeOpt (hd : d.ESystem) (he : e.IsSymm) (h : d.ProbeOpt e) :
    d.EIGood e :=
  ⟨ProbeOpt.ei h hd.toEGrowth he, hd.closed⟩

end Deg

/-! ## Substitution

EI and growth are stable under substitutions. If surjective on
vectors this also preserves the closed hypograph of an ESystem;
otherwise we do not assume closedness is preserved. -/

variable {w : Dims B} (S : Subst v w)

namespace Energy

@[expose] def Subst.pushSide : Side w ι →ₗ[ℝ] Side v ι where
  toFun a := (S.push a.1, a.2)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

@[simp] theorem Subst.pushSide_fst (a : Side w ι) :
    (S.pushSide a).1 = S.push a.1 := rfl

@[simp] theorem Subst.pushSide_snd (a : Side w ι) :
    (S.pushSide a).2 = a.2 := rfl

theorem Subst.pushSide_nonneg {a : Side w ι} (ha : 0 ≤ a) :
    0 ≤ S.pushSide a := ⟨S.push_nonneg ha.1, ha.2⟩

theorem Subst.pull_one_le : S.pull 1 ≤ ‖S‖^2 • (1 : Form w) := by
  refine Form.le_iff_probe.mpr fun p => ?_
  have norm_sq {v : Dims B} (p : Probe v) : ‖p.sq‖ = p.sq.dot 1 := Form.norm_sq_eq_dot _ _
  rw [map_smul, smul_eq_mul, ← norm_sq, dot_pull, push_probe_sq, ← norm_sq,
    ← push_probe_sq]
  exact S.norm_push_le _

theorem Compatible.pushSide {a b z : Side w ι} {k : ℝ} (h : Compatible a b z k) :
    Compatible (S.pushSide a) (S.pushSide b) (S.pushSide z) k := by
  cases h with
  | pure ha hb => rw [map_zero]; exact .pure (S.pushSide_nonneg ha) (S.pushSide_nonneg hb)
  | mixed p q hc =>
    have u := Compatible.mixed (S.probe p) (S.probe q) hc
    rw [← Subst.push_probe_sq, ← Subst.push_probe_sq, ← Subst.push_probe_xy, Subst.k_probe] at u
    exact u

end Energy

namespace Deg

variable {L : Type*} {d : Deg L (Form v)} {e : Euler v}

theorem pull_test (d : Deg L (Form v)) (X : Form w) :
    (d.map S.pull).test X = d.test (S.push X) :=
  Deg.ext (fun _ => Iff.rfl) fun _ => S.dot_pull X _

variable [RankLat L] {x : F L} [Fintype ι] {f : ι → F L}

theorem Adm.pull (hx : d.Adm x) : (d.map S.pull).Adm x :=
  hx.map S.pull.toContinuousLinearMap

theorem Adm.fd_pull (hx : d.Adm x) :
    (d.map S.pull).fd x = S.pull (d.fd x) :=
  hx.fd_map S.pull.toContinuousLinearMap

theorem pull_side (d : Deg L (Form v)) (f : ι → F L) (a : Side w ι) :
    (d.map S.pull).side f a = d.side f (S.pushSide a) := by
  simp only [side, pull_test, Subst.pushSide_fst, Subst.pushSide_snd]

theorem pull_cross (e : Euler v) (hf : ∀ i, d.Adm (f i)) (a b : Side w ι) :
    (d.map S.pull).cross (S.euler e) f a b = d.cross e f (S.pushSide a) (S.pushSide b) := by
  simp only [cross_apply, fun i => (hf i).fd_pull S, Subst.euler_apply,
    Subst.pushSide_fst, Subst.pushSide_snd, Subst.dot_pull]

theorem pull_adjust (e : Euler v) (hf : ∀ i, d.Adm (f i)) (a b z : Side w ι) (k : ℝ) :
    (d.map S.pull).adjust (S.euler e) f a b z k =
      d.adjust e f (S.pushSide a) (S.pushSide b) (S.pushSide z) k := by
  rw [adjust, adjust, pull_cross S e hf, ← pull_cross S 0 hf, map_zero]

theorem EBase.pull (h : d.EBase) :
    (d.map S.pull).EBase :=
  h.map _ (map_zero S.pull) (map_add S.pull) S.pull_mono

theorem EBound.pull {c : ℝ} (h : d.EBound c) :
    (d.map S.pull).EBound (c * ‖S‖^2) :=
  h.map S.pull.toContinuousLinearMap S.pull_mono (sq_nonneg _) S.pull_one_le

theorem EGrowth.pull (h : d.EGrowth) :
    (d.map S.pull).EGrowth := by
  obtain ⟨_, hc⟩ := h.bound
  exact (hc.pull S).eGrowth

theorem ESystem.pull {S : Subst v w} (h : d.ESystem) (hs : S.Surj) :
    (d.map S.pull).ESystem := by
  refine ⟨h.toEGrowth.pull S, eClosed_of_tests fun X hX => ?_⟩
  rw [pull_test]
  exact (h.testPD (hs.push_PD hX)).closed

theorem Ineq.pull (h : d.Ineq e) (hd : d.EBase) :
    (d.map S.pull).Ineq (S.euler e) := by
  intro ι _ f hf a b z k hc
  replace hf : ∀ i, d.FinReg (f i) := hf
  rw [pull_side, pull_side, map_add, pull_adjust S e (fun i => hd.adm (hf i))]
  exact h hf (hc.pushSide S)

theorem EI.pull (h : d.EI e) :
    (d.map S.pull).EI (S.euler e) :=
  ⟨h.toEGrowth.pull S, S.euler_symm h.symm, Ineq.pull S h.ineq h.toEBase⟩

theorem EIGood.pull {S : Subst v w} (h : d.EIGood e) (hs : S.Surj) :
    (d.map S.pull).EIGood (S.euler e) :=
  ⟨h.toEI.pull S, (h.toESystem.pull hs).closed⟩

end Deg
end OAI.NumberTheory.BSD.RADCOM
