module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm.Dock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm.FloorAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm.CliffAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.StabS2Low
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.StabWorkshopGridAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm.CanyonIn

/-!
# Low-order propagation in perturbed chambers (PRS III.G1)

We feed the canyon version of microlocal stability to the low-regularity
periodic stability engine. This gives persistence of the `freeze`
condition and uniform-in-perturbation exponential stability at the level
of energy. Exponential stability is for the homogeneous solver in the
chamber, without an assumption on trapped-ray decay in the perturbed
medium, only in the reference medium. Smoothness is assumed at high
but finite order; constants are not allowed to depend on high norms
of the perturbation.

Rates for exponential stability are expressed at the standardness level
of the reference. We first argue at standardness level zero and then lift
the conclusion to arbitrary levels by an ordinary formulation.

We also import and lift a weighted local propagation estimate
on a single period (free operator on the torus), at tiny power cost.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm

set_option autoImplicit false

noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix

open Set Ultra WJ Ha Micro
open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

variable {I : Type} [Fintype I] {back : Bool}

section

variable {n : ℕ} {K r P : Hy ℝ} {R : Hy (V 4 → ℝ)}
  {L₀ L : Hy (Ground (LC I ℝ))}

theorem tiny_le {ε δ : Hy ℝ} (he : ε ≺[Budget.level n] 1) (sd : Std n δ) (hd : Ev (0 < δ)) :
    Ev (ε ≤ δ) :=
  (Budget.infinitesimal_level_iff.mp he δ sd hd).mono fun h => (le_abs_self _).trans h.le

theorem actual [GeometryAPI] (h : Harbor n K back r P L₀ L R) : Ev (Coast back r P L) := by
  obtain ⟨ε, s, a⟩ := (Std.ev_exists (k := n) (by ustd [h.std_L, h.std_r, h.std_P])).mp
    (h.raw.mono (·.persist))
  obtain ⟨pos, a⟩ := ev_and.mp a
  have b : Ev (∀ y, ‖canyonA L y - canyonA L₀ y‖ ≤ ε) :=
    ev_forall.mpr fun y => tiny_le (h.across.a.close y) s pos
  filter_upwards [a, h.sea, b] with _ a hl b
  refine a hl fun t x => ?_
  simpa only [canyonA, Ground.uncurry_tx] using b (tx t x)

variable [DecidableEq I] {M : Hy ℝ}

theorem bolt_uncurry (m : ℝ) (l : Ground (LC I ℝ)) (x : V 4) :
    (bolt m l).uncurry x = boltMap m (l.uncurry x, j1 (canyonA l) x) := by
  change _ = boltMap m (_, j1 (topA l).uncurry x)
  rw [← Ground.uncurry_j1]
  rfl

theorem bolt_pass (h : Across n K R L₀ L) (hm : Std n M) : Across n K R (bolt M L₀) (bolt M L) := by
  have whole : Slips n K R (bolt M L₀).uncurry (bolt M L).uncurry := by
    refine (h.slips.prod (h.a.slips.prod h.a.grad)).dom fun x =>
      Budget.of_at _ (Budget.ok_level (hm.map (fun m => ‖boltMap (I := I) m‖))) ?_
    refine .of_forall ?_
    intro
    rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _),
      bolt_uncurry, bolt_uncurry, ← map_sub]
    exact (boltMap (I := I) M).le_opNorm _
  refine ⟨⟨h.a, whole.dom fun x => ?_⟩, whole.dom fun x => ?_⟩
  all_goals
    refine Budget.of_bound _ (.of_abs_le (.of_forall ?_))
    intro
    rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
  · exact (le_max_left ..).trans (le_max_right ..)
  · exact (le_max_right ..).trans (le_max_right ..)

theorem lifted (h : Harbor n K back r P L₀ L R) (hm : Std n M) :
    Harbor n K back r P (bolt M L₀) (bolt M L) R where
  huge := h.huge
  std_r := h.std_r
  std_P := h.std_P
  std_L := by ustd [hm, h.std_L]
  raw := h.raw.mono fun h => h.bolt _
  sea := h.sea.mono fun h => h.bolt _
  weight := h.weight
  across := bolt_pass h.across hm

end

open Stab Stab.Laser

theorem bulk_of {P C : ℝ} {L : Ground (LC I ℝ)} {R : V 4 → ℝ}
    (h : MorCell P R L C) : Bulk P L R C := by
  intro u hu per d hd hf
  refine h u hu per d hd (le_trans (le_of_eq ?_) hf)
  unfold dn
  congr 1
  refine MeasureTheory.setIntegral_congr_fun (compact_cell P).measurableSet fun x hx => ?_
  rw [wc, ← Ground.uncurry_j2, Ground.uncurry_apply ((mach L .off).op u), mach_off L hu hx.1]
  rfl

theorem Sea.reg {P : ℝ} {L : Ground (LC I ℝ)} {k : ℕ}
    (h : Sea P L) (hk : k ≤ base) : Core.Regular k P L.uncurry where
  cd x _ := by
    rw [← tx_sp x]
    exact h.smooth.of_le hk _ (mem_univ _) _
  per t _ x z := by simpa only [Ground.uncurry_tx] using h.per t (mem_univ _) x z
  good _ _ := h.good _ _

/-!
## Internal and external tails

A tail is an internal form of an admissible perturbation. Parameter
`J` is a *lower bound* on scale; `J⁻¹` controls the small (not power-small)
errors. Parameters `B σ` remain fixed. At any external standardness level:

* tail at a huge `J` gives admissibility;
* admissibility gives membership in tails at *all* positive standard `J`
  (for suitable fixed parameters).
-/

structure Tail (P : ℝ) (L₀ : Ground (LC I ℝ))
    (B σ J K : ℝ) (R : V 4 → ℝ) (L : Ground (LC I ℝ)) : Prop where
  le : J ≤ K
  sea : Sea P L
  weight : Weight P R
  canyon : Canyon K R L₀ L B J⁻¹ (K ^ (-σ))

section

variable {n : ℕ} {P r B σ J K : Hy ℝ} {R : Hy (V 4 → ℝ)}
  {L₀ L : Hy (Ground (LC I ℝ))}

theorem reciprocal (hj : Huge n J) : J⁻¹ ≺[Budget.level n] 1 := by
  refine Budget.infinitesimal_level_iff.mpr fun ε s p => ?_
  filter_upwards [hj _ (s.map Inv.inv), hj.pos, p] with _ h j e
  rw [abs_of_pos (inv_pos.mpr j)]
  exact (inv_lt_comm₀ j e).mpr h

theorem inwards (sb : Std n B) (ss : Std n σ) (hs : Ev (0 < σ)) (hj : Huge n J)
    (h : Ev (Tail P L₀ B σ J K R L)) :
    Huge n K ∧ Across n K R L₀ L := by
  have hk := hj.mono (h.mono (·.le))
  refine ⟨hk, across_iff.mpr ⟨B, J⁻¹, K ^ (-σ), sb, reciprocal hj, ?_, h.mono (·.canyon)⟩⟩
  simpa only [Real.rpow_zero] using
    (hk.rpow_lt_rpow (ss.map Neg.neg) (.const 0)).mpr (hs.mono neg_neg_of_pos)

theorem outwards (h : Harbor n K back r P L₀ L R) :
    ∃ B σ : Hy ℝ, Std n B ∧ Std n σ ∧ Ev (0 < σ) ∧
      ∀ J : Hy ℝ, Std n J → Ev (0 < J) → Ev (Tail P L₀ B σ J K R L) := by
  obtain ⟨B, ε, δ, sb, he, hd, c⟩ := across_iff.mp h.across
  obtain ⟨σ, ss, hs, d⟩ := h.huge.strict_subpow_iff.mp hd
  refine ⟨B, σ, sb, ss, hs, fun J sj j => ?_⟩
  have e := tiny_le he (sj.map Inv.inv) (j.mono inv_pos.mpr)
  filter_upwards [h.huge J sj, h.sea, h.weight, c, e, d, h.huge.pos]
    with _ jk sea w c e d k
  refine ⟨jk.le, sea, w, c.mono le_rfl e ((le_abs_self _).trans ?_)⟩
  rw [Real.rpow_neg k.le, inv_eq_one_div, le_div_iff₀' (Real.rpow_pos_of_pos k σ)]
  simpa only [abs_one] using d.le

end

theorem extract {p : ℝ → Prop} (h : ∀ J : Hy ℝ, Huge 0 J → Ev (p J)) :
    ∃ J > 0, p J :=
  let ⟨_, hj, e⟩ := ((huge_fresh (k := 0)).pos.and (h _ huge_fresh)).exists_point
  ⟨_, hj, e⟩

/-! ### Lifting the bulk estimate -/

section

variable [CliffAPI]

theorem mor_tail {P : ℝ} {L₀ : Ground (LC I ℝ)}
    (h₀ : Sea P L₀) (B : ℝ) {σ τ : ℝ} (hs : 0 < σ) (ht : 0 < τ) :
    ∃ J > 0, ∀ K R L, Tail P L₀ B σ J K R L → MorCell P R L (K ^ τ) := by
  classical
  refine extract fun J hj => ev_forall.mpr fun K => ev_forall.mpr fun R =>
    ev_forall.mpr fun L => ev_imp.mpr fun h => ?_
  obtain ⟨hk, g⟩ := inwards (.const B) (.const σ) (.of_forall hs) hj h
  obtain ⟨C, hc, a⟩ := (CliffAPI.low h₀.period hk (h.mono (·.weight))
    (h₀.reg (by decide)) (h.mono fun h => h.sea.reg (by decide)) g).2.2.2
  filter_upwards [a, hk.bound_subpow_iff.mp hc τ (.const _) (.of_forall ht)] with _ a le
  exact a.2.mono ((le_abs_self _).trans (by simpa only [abs_one, mul_one] using le))

variable {n : ℕ} {K r P : Hy ℝ} {R : Hy (V 4 → ℝ)}
  {L₀ L : Hy (Ground (LC I ℝ))}

theorem mor_power (h : Harbor n K back r P L₀ L R)
    {τ : Hy ℝ} (st : Std n τ) (ht : Ev (0 < τ)) :
    Ev (MorCell P R L (K ^ τ)) := by
  obtain ⟨B, σ, sb, ss, hs, go⟩ := outwards h
  have v : Ev (∃ J > 0, ∀ k r l, Tail P L₀ B σ J k r l → MorCell P r l (k ^ τ)) := by
    filter_upwards [h.raw, hs, ht] with _ c hs ht using mor_tail c.toSea B hs ht
  obtain ⟨J, sj, e⟩ := (Std.ev_exists (k := n)
    (by ustd [h.std_P, h.std_L, sb, ss, st])).mp v
  filter_upwards [e, go J sj e.left] with _ e t using e.2 _ _ _ t

theorem bulk (h : Harbor n K back r P L₀ L R) :
    ∃ C : Hy ℝ, C ≲[Budget.subpow n K] 1 ∧ Ev (0 < C) ∧ Ev (Bulk P L R C) := by
  let A : Hy (Set ℝ) := {p | 0 ≤ p ∧ MorCell P R L p}
  have test {τ : Hy ℝ} (st : Std n τ) (ht : Ev (0 < τ)) : Ev (K ^ τ ∈ A) := by
    filter_upwards [mor_power h st ht, h.huge.rpow_pos τ] with _ hp pos using ⟨pos.le, hp⟩
  have ne : Ev A.Nonempty :=
    (test (.const 1) (.of_forall one_pos)).mono fun hx => ⟨_, hx⟩
  have nn : Ev (0 ≤ sInf A) := ne.mono fun g => le_csInf g fun _ hx => hx.1
  have bound : sInf A ≲[Budget.subpow n K] 1 := by
    refine (Budget.bound_one _).mpr (h.huge.subpow_ok_iff.mpr fun τ st ht => ?_)
    filter_upwards [nn, test st ht] with _ nn mem
    rw [abs_of_nonneg nn]
    exact csInf_le ⟨0, fun _ hy => hy.1⟩ mem
  refine ⟨sInf A + 1, bound.add (.refl _),
    nn.mono (fun g => add_pos_of_nonneg_of_pos g one_pos), ?_⟩
  filter_upwards [ne] with _ ne
  obtain ⟨p, hp, lt⟩ := exists_lt_of_csInf_lt ne (lt_add_one _)
  exact bulk_of (hp.2.mono lt.le)

end

/-!
## Feeding the stability engine

We use the low version of the stability engine.
For a perturbation at standardness level zero it needs:

* spatial L² closeness of *all* coefficients (uniformly in time);
* closeness of delay;
* per slab, uniform wellposedness for the bare wave equation and
  a near-wave propagation condition relative to the reference,
  at the level of translation of quadratic observables.

The difficult near-wave condition even at the axes, along with
uniform wellposedness and the L² closeness, comes from `CliffAPI`.
The engine takes care of exploiting this control of the propagation
of microlocal energy, together with level-one ray estimates at the
reference. It also takes care of the low frequencies (with the
help of level-32 decay and ancient-solution assumptions at the reference).
-/

open Ground

theorem WS_all {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P r : ℝ} {f : Ground E} (hp : 0 < P) (hf : Function.Periodic f P)
    (h : WS 0 0 (Icc 0 P) f r) : WS 0 0 univ f r := by
  obtain ⟨hr, h⟩ := WS_zero_iff.mp h
  refine WS_zero_iff.mpr ⟨hr, fun t _ => ?_⟩
  obtain ⟨z, hz, -⟩ := existsUnique_add_zsmul_mem_Ico hp t 0
  rw [← hf.zsmul z t]
  exact h _ (Ico_subset_Icc_self (by simpa only [zero_add] using hz))

theorem across_eq {K : Hy ℝ} {R : Hy (V 4 → ℝ)}
    {L₀ L L' : Hy (Ground (LC I ℝ))}
    (h : Across 0 K R L₀ L) (e : Ev ((L' : Ground (LC I ℝ)) = L)) :
    Across 0 K R L₀ L' := by
  obtain ⟨_, _, _, b, a, d, c⟩ := across_iff.mp h
  exact across_iff.mpr ⟨_, _, _, b, a, d, (c.and e).mono fun ⟨c, e⟩ => by rw [e]; exact c⟩

omit [Fintype I] in
theorem w (l : Machine I) : Core.medium l.lc.uncurry = l.w := by
  funext t x
  rw [Core.medium, Ground.uncurry_tx]
  rfl

section

variable [DecidableEq I]

open Ha.Machine

theorem lower [CliffAPI] {K : Hy ℝ} {R : Hy (V 4 → ℝ)}
    {c : Shop} {P : ℝ} {l : Machine I} {m : Hy (Machine I)}
    (hk : Huge 0 K) (hw : Ev (Weight P R))
    (hl : Sea P l.lc) (hm : Ev (Sea P m.lc)) (g : Across 0 K R l.lc m.lc)
    (h : l.Post c P threshold) (hn : Ev (m.Post c P threshold))
    (closer : l.delay.Closer m.delay 0 univ) : Lower l c P m univ where
  ready := hn.mono (·.ready)
  change := by
    refine ⟨hn.mono (·.bare), closer, ?_⟩
    obtain ⟨s, hs, b⟩ := (CliffAPI.low h.period hk hw (hl.reg (by decide))
      (hm.mono fun hm => hm.reg (by decide)) g).2.1
    exact ⟨s, (hm.and hs).mono (fun ⟨hm, hs⟩ =>
      WS_all (one_pos.trans_le h.period) (hm.time.sub hl.time) hs), b⟩
  tor i _ := by
    let j : Hy (Machine I) := m.advance (i * P)
    have e : Ev ((j.lc : Ground (LC I ℝ)) = m.lc) :=
      hn.mono fun q => congrArg Machine.lc (q.periodic.int_mul i).advance
    have rj : Ev (Core.Regular 100000 P j.lc.uncurry) :=
      (hm.and e).mono fun ⟨hm, e⟩ => by rw [e]; exact hm.reg (by decide)
    obtain ⟨a, -, b, -⟩ := CliffAPI.low h.period hk hw (hl.reg (by decide)) rj (across_eq g e)
    unfold Core.Priced at a
    unfold Core.onePeriod at b
    simp only [w] at a b
    exact ⟨a, b h.regular⟩

/-!
## Persistence

Choose cost `J` huge and gap `J⁻¹`; these work because the engine
gives decay at an ordinary cost and with an ordinary rate gap.
In particular the energy estimate rules out ancient solutions of
the higher class.

By transfer there is an *ordinary* `J` working on the `J`-tail.
This formulation allows us to use the same conclusion when the
reference is standard only at level `n`.
-/

structure Frozen (back : Bool) (r P α : ℝ) (L₀ : Ground (LC I ℝ)) (d₀ : FIR I) : Prop where
  coast : Coast back r P L₀
  firm : d₀.Firm r P
  lo : Icicle back r P L₀ 1 α
  hi : Icicle back r P L₀ 32 α
  zero : freeze back r P L₀ d₀ α

def Secure (back : Bool) (r P α J : ℝ) (L : Ground (LC I ℝ)) (d : FIR I) : Prop :=
  freeze back r P L d α ∧
    (mach L (d.toDelay P)).Grid (shop back r) P 1 univ (α - J⁻¹) J

variable [GeometryAPI] [PanelAPI] [CliffAPI] [StabilityAPI] [GridAPI]
  [FloorAPI] [LowStabilityAPI]

theorem secure {r P α : ℝ} {L₀ : Ground (LC I ℝ)} {d₀ : FIR I}
    (f : Frozen back r P α L₀ d₀)
    {J K : Hy ℝ} {L : Hy (Ground (LC I ℝ))} {R : Hy (V 4 → ℝ)} {d : Hy (FIR I)}
    (hj : Huge 0 J) (h : Harbor 0 K back r P L₀ L R)
    (hf : Ev (d.Firm r P)) (hc : Ev (d₀.Close d J⁻¹)) :
    Ev (Secure back r P α J L d) := by
  have a := FloorAPI.post f.coast f.firm
  have b : Ev ((mach L (d.toDelay P)).Post (shop back r) P threshold) :=
    ((actual h).and hf).mono fun ⟨g, k⟩ => FloorAPI.post g k
  have c := FloorAPI.closer f.firm hf hc (reciprocal hj).strict
  have g := lower h.huge h.weight f.coast.toSea h.sea h.across a b c
  obtain ⟨β, lt, C, hg⟩ := g.brisk a (shop_accepts f.coast.radius).tight f.lo f.hi f.zero
  have l := tiny_le (reciprocal hj) (Std.const (α - β)) (.of_forall (sub_pos.mpr lt))
  filter_upwards [hg, b, hj.const_lt C, l] with _ g b j l
  constructor
  · exact (b.zero_iff (by norm_num) (by norm_num [threshold])).mpr
      (g.noTrail lt (by norm_num) (by norm_num) (subset_univ _))
  · exact (g.mono j.le).rate (le_sub_comm.mp l)

def Covers (back : Bool) (r P α : ℝ) (L₀ : Ground (LC I ℝ)) (d₀ : FIR I)
    (B σ J : ℝ) : Prop :=
  ∀ K R L (d : FIR I), Tail P L₀ B σ J K R L → d.Firm r P → d₀.Close d J⁻¹ →
    Secure back r P α J L d

theorem secure_tail {r P α : ℝ} {L₀ : Ground (LC I ℝ)} {d₀ : FIR I}
    (f : Frozen back r P α L₀ d₀) (B : ℝ) {σ : ℝ} (hs : 0 < σ) :
    ∃ J > 0, Covers back r P α L₀ d₀ B σ J := by
  refine extract fun J hj => ev_forall.mpr fun K => ev_forall.mpr fun R =>
    ev_forall.mpr fun L => ev_forall.mpr fun d =>
    ev_imp.mpr fun t => ev_imp.mpr fun hf => ev_imp.mpr fun hc => ?_
  obtain ⟨hk, g⟩ := inwards (.const B) (.const σ) (.of_forall hs) hj t
  have h : Harbor 0 K back r P L₀ L R :=
    ⟨hk, .const _, .const _, .const _, .of_forall f.coast,
     t.mono (·.sea), t.mono (·.weight), g⟩
  exact secure f hj h hf hc

theorem persist {n : ℕ} {K r P α : Hy ℝ} {R : Hy (V 4 → ℝ)}
    {L₀ L : Hy (Ground (LC I ℝ))} {d₀ d : Hy (FIR I)}
    (h : Harbor n K back r P L₀ L R) (w : Wire n r P d₀ d)
    (sa : Std n α) (f : Ev (Frozen back r P α L₀ d₀)) :
    ∃ J : Hy ℝ, Std n J ∧ Ev (0 < J) ∧ Ev (Secure back r P α J L d) := by
  obtain ⟨B, σ, sb, ss, hs, t⟩ := outwards h
  obtain ⟨J, sj, e⟩ := (Std.ev_exists (k := n)
    (by ustd [h.std_r, h.std_P, sa, h.std_L, w.std, sb, ss])).mp
    ((f.and hs).mono fun ⟨f, hs⟩ => secure_tail f B hs)
  obtain ⟨j, e⟩ := ev_and.mp e
  refine ⟨J, sj, j, ?_⟩
  obtain ⟨ε, he, c⟩ := w.close
  have le := tiny_le he (sj.map Inv.inv) (j.mono inv_pos.mpr)
  filter_upwards [e, t J sj j, w.firm, c, le] with _ a t hf c g
  exact a K R L d t hf ⟨c.count, fun i t x => (c.sensor i t x).trans g,
    fun i t x => (c.sender i t x).trans g⟩

end

/-! ## Ordinary openness -/

theorem Sea.once {P : ℝ} {L : Ground (LC I ℝ)} (h : Sea P L) (x : V 4) :
    ContDiffAt ℝ 1 L.uncurry x := by
  rw [← tx_sp x]
  exact (h.smooth _ (mem_univ _) _).of_le (by norm_num [base])

theorem Sea.pd {P : ℝ} {L : Ground (LC I ℝ)} (h : Sea P L) (x : V 4) (i : Fin 4) :
    grad (canyonA L) x i = (grad L.uncurry x i).1 :=
  pd_fst ((h.once x).differentiableAt one_ne_zero)

theorem slide {E : Type} [SeminormedAddCommGroup E]
    {ε : ℝ} (he : 0 ≤ ε) {f₀ f : V 4 → E} (h : ∀ x, ‖f x - f₀ x‖ ≤ ε) :
    Slide 1 f₀ f ε ε :=
  ⟨f, fun x => ⟨h x, by simpa only [sub_self, norm_zero, mul_zero, abs_zero] using he⟩⟩

theorem tail_small {P J : ℝ} {L₀ L : Ground (LC I ℝ)} (hj : 0 < J)
    (h₀ : Sea P L₀) (h : Sea P L) (e : ∀ t x, ‖L.j1 t x - L₀.j1 t x‖ ≤ J⁻¹) :
    Tail P L₀ 1 1 J J 1 L := by
  have pos := (inv_pos.mpr hj).le
  have dj (x : V 4) : ‖WJ.j1 L.uncurry x - WJ.j1 L₀.uncurry x‖ ≤ J⁻¹ := by
    rw [← Ground.uncurry_j1, ← Ground.uncurry_j1]
    exact e _ _
  have dv (x : V 4) : ‖L.uncurry x - L₀.uncurry x‖ ≤ J⁻¹ :=
    (le_max_left ..).trans (dj x)
  have reach : Reach J 1 (canyonA L₀) 1 J⁻¹ :=
    ⟨le_rfl, fun _ => one_pos, fun _ => le_rfl, fun _ => Or.inl fun y _ => by simp⟩
  refine ⟨le_rfl, h, ⟨continuous_const, fun _ => one_pos, fun _ _ _ _ => rfl, fun _ => rfl⟩, ?_⟩
  rw [Real.rpow_neg_one]
  refine ⟨⟨⟨?_, slide pos ?_⟩, slide pos ?_⟩, slide pos ?_⟩
  · exact ⟨_, reach, contDiff_iff_contDiffAt.mpr (fun x => (h₀.once x).fst), fun _ => h₀.good _ _,
      fun x => ⟨by rw [sub_self, norm_zero]; exact pos, (le_max_left ..).trans (dv x)⟩⟩
  · intro x
    refine (pi_norm_le_iff_of_nonneg pos).mpr fun i => ?_
    rw [Pi.sub_apply, h.pd, h₀.pd]
    have dg : ‖grad L.uncurry x - grad L₀.uncurry x‖ ≤ J⁻¹ :=
      (le_max_right ..).trans (dj x)
    exact (le_max_left ..).trans ((norm_le_pi_norm (_ - _) i).trans dg)
  · exact fun x => (le_max_left ..).trans ((le_max_right ..).trans (dv x))
  · exact fun x => (le_max_right ..).trans ((le_max_right ..).trans (dv x))

open Ha.Machine

public theorem shelterAPI [GeometryAPI] [PanelAPI] [CliffAPI] [StabilityAPI] [GridAPI]
    [FloorAPI] [LowStabilityAPI] : ShelterAPI where
  shelter h :=
    { coast := actual h
      bolt := lifted h
      bulk := bulk h
      grid := by
        intro _ d₀ d α w s lo hi z
        obtain ⟨J, sj, j, g⟩ := persist h w s (by
          filter_upwards [h.raw, w.raw, lo, hi, z] with _ c f l h z using ⟨c, f, l, h, z⟩)
        exact ⟨g.left, α - J⁻¹, J, by ustd [s, sj], sj,
          j.mono (fun hj => sub_lt_self _ (inv_pos.mpr hj)), j, g.right⟩ }
  safe h f lo hi z := by
    obtain ⟨J, hj, a⟩ := secure_tail ⟨h, f, lo, hi, z⟩ 1 one_pos
    exact ⟨J⁻¹, inv_pos.mpr hj, fun g w e c =>
      (a _ _ _ _ (tail_small hj h.toSea g.toSea e) w c).1⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Storm.shelterAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm
