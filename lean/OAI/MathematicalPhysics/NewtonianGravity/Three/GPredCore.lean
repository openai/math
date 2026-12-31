module

public import OAI.MathematicalPhysics.NewtonianGravity.GPredDefs
public import OAI.MathematicalPhysics.NewtonianGravity.NC.Bridges
public import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
import OAI.MathematicalPhysics.NewtonianGravity.Analytic
import OAI.MathematicalPhysics.NewtonianGravity.Three.Estimates
import OAI.MathematicalPhysics.NewtonianGravity.NC.Calc

public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three
open NC Filter Topology
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Coord F]

namespace GPred

variable {ι δ : Type} {C : Ctx ι} {D : Ctx δ} {r p : ℝ} {S : Set E}
  {f : LGerm C.l S F}

theorem mono (h : GPred C r p f) {r' p'} (hr : r ≤ r') (hp : p' ≤ p) :
    GPred C r' p' f :=
  fun t => ((h t).rate_mono hr).mono hp

/-- The size match in the test can be eventual rather than definitional. -/
theorem test (h : GPred C r p f) {i : δ → ι} {x : δ → E}
    (hi : Tendsto i D.l C.l) (hx : Lands x D.l S)
    (hn : (fun b => C.n (i b)) =ᶠ[D.l] D.n)
    (hw : Runs .nc D (fun b => C.inp (i b)))
    (hc : RunsR .nc D x) :
    Approx (.rate r) D p (fun b => f.rep (i b) (x b)) := by
  let e : Extension C := ⟨δ, i, D.l, D.inp, (IsPoly.self.congr hn).trans D.small, hi,
    hw.reindex tendsto_id hn.symm (.of_forall fun _ => rfl) (.of_forall fun _ => rfl)⟩
  obtain ⟨z, hz, he⟩ := h ⟨e, x, hx, hc.reindex tendsto_id hn.symm (.of_forall fun _ => rfl)⟩
  have hn' : e.T.n =ᶠ[D.l] D.n := hn
  exact ⟨z, hz.reindex tendsto_id hn (.of_forall fun _ => rfl) (.of_forall fun _ => rfl),
    (he.and hn').mono fun _ h => h.2 ▸ h.1⟩

theorem reidx (h : GPred C r p f) {q} (e : Ext C D q) :
    GPred D r p (f.reidx e.tendsto) := by
  intro t
  have b := e.trans t.ext
  have hh := h.test b.tendsto t.lands (.of_forall b.n) b.inp t.arg
  exact hh.congr (((t.lands.tendsto_local t.tends).eventually (f.rep_ok.reidx e.tendsto).rep_eq).mono
    fun _ => Eq.symm)

end GPred

/-! ## Family bridge -/

variable {κ : Type} {o : Outer κ} {ι δ : κ → Type}
  {C : ∀ k, Ctx (ι k)} {D : ∀ k, Ctx (δ k)} {p : ∀ k, δ k → ι k}
  {A : Type} [Encode A]

variable {α β : Type} {T : Late κ β} {U : Late κ α} {j : β → (Σ k, ι k)}
  {S : κ → Set E} {f : ∀ k, LGerm (C k).l (S k) F}

section
variable {m : Mode} {C : Ctx α} {D : Ctx β} {w : α → A} {x : α → E} {r p : ℝ}

private theorem runs_bot (h : C.l = ⊥) : Runs m C w :=
  .of_encode ((Runs.const 0).congr (by rw [h]; exact eventually_bot))

private theorem approx_bot (h : C.l = ⊥) : Approx m C p x :=
  ⟨fun _ => [], Runs.const _, by rw [h]; exact eventually_bot⟩

variable {q : β → α}

/-- Split rate between supplying the operand and running the original computation. -/
private theorem feed_runs (hr : 0 < r) (hq : Tendsto q D.l C.l)
    (hn : ∀ᶠ b in D.l, C.n (q b) = D.n b)
    (hi : Runs (.rate (r / 2)) D (fun b => C.inp (q b)))
    (hw : Runs (.rate (r / 2)) C w) :
    Runs (.rate r) D (fun b => w (q b)) :=
  have ht := (half_pos hr).le
  (hw.rate_feed hq (.mono .self (hn.mono fun _ => Eq.le))
    (.congr .n (hn.mono fun _ => Eq.symm)) hi ht ht).rate_mono (by rw [mul_one, add_halves])

private theorem feed_approx (hr : 0 < r) (hq : Tendsto q D.l C.l)
    (hn : ∀ᶠ b in D.l, C.n (q b) = D.n b)
    (hi : Runs (.rate (r / 2)) D (fun b => C.inp (q b)))
    (hx : Approx (.rate (r / 2)) C p x) :
    Approx (.rate r) D p (fun b => x (q b)) := by
  obtain ⟨_, hw, he⟩ := hx
  exact ⟨_, feed_runs hr hq hn hi hw, ((hq.eventually he).and hn).mono
    fun _ h => h.2 ▸ h.1⟩

end

namespace Outer

theorem Valid.eventually (h : Valid o C T j)
    {P : ∀ k, ι k → Prop} (hp : ∀ᶠ k in o.l, ∀ᶠ i in (C k).l, P k i) :
    ∀ᶠ b in T.l, P (j b).1 (j b).2 := by
  apply T.eventually_l.mpr
  exact ((hp.filter_mono h.outer).and h.index).mono fun _ h =>
    h.2.eventually (p := fun z : Σ k, ι k => P z.1 z.2) (eventually_map.mpr h.1)

/-- Resolve a varying-parameter test fiberwise (for non-negligible fibers). -/
theorem Valid.select (h : Valid o C T j) :
    ∀ᶠ k in T.outer, (T.fiber k).NeBot → ∃ i : β → ι k,
      j =ᶠ[T.fiber k] (fun b => ⟨k, i b⟩) ∧ Tendsto i (T.fiber k) (C k).l := by
  classical
  filter_upwards [h.index] with k hk
  intro hne
  have hf : ∀ᶠ b in T.fiber k, j b ∈ Set.range (Sigma.mk k) :=
    hk.eventually (eventually_map.mpr (Eventually.of_forall fun i => ⟨i, rfl⟩))
  obtain ⟨_, a, _⟩ := hf.exists
  let i (b : β) := if h : j b ∈ Set.range (Sigma.mk k) then h.choose else a
  have he : j =ᶠ[T.fiber k] (fun b => ⟨k, i b⟩) := by
    filter_upwards [hf] with b hb
    rw [show i b = hb.choose from dite_eq_left hb]
    exact hb.choose_spec.symm
  refine ⟨i, he, ?_⟩
  rw [← comap_map (f := (C k).l) (sigma_mk_injective (β := ι)), tendsto_comap_iff]
  exact hk.congr' he

theorem Valid.lift (h : Valid o C T j) {q : α → β} (e : T.Ext U q) :
    Valid o C U (fun a => j (q a)) where
  outer := e.outer.trans h.outer
  rate := e.rate.symm.trans h.rate
  index := ((h.index.filter_mono e.outer).and e.fiber).mono fun _ z => z.1.comp z.2
  size := (e.tendsto.eventually h.size).mono fun _ hz => hz.trans (e.n _)
  inp := h.inp.lift e

private theorem Valid.select_run (h : Valid o C T j) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ k in T.outer, (T.fiber k).NeBot → ∃ i : β → ι k,
      j =ᶠ[T.fiber k] (fun b => ⟨k, i b⟩) ∧
      Tendsto i (T.fiber k) (C k).l ∧
      (∀ᶠ b in T.fiber k, (C k).n (i b) = T.n b) ∧
      Runs (.rate r) (T.ctx k) (fun b => (C k).inp (i b)) := by
  filter_upwards [h.select, T.eventually_l.mp h.size, h.inp r hr] with k hs hn hw
  rw [h.rate, Pi.one_apply, mul_one] at hw
  intro hne
  obtain ⟨i, he, hi⟩ := hs hne
  exact ⟨i, he, hi, (he.symm.fun_comp (fun z => (C z.1).n z.2)).trans hn,
    hw.congr (he.fun_comp fun z => (C z.1).inp z.2)⟩

theorem Moderate.compute {X : Type} [Norm X] {x : ∀ k, ι k → X}
    (hx : o.Moderate C x) (h : Valid o C T j) :
    T.Moderate (fun b => x (j b).1 (j b).2) := by
  obtain ⟨d, hd⟩ := hx
  have hd' := h.eventually hd
  refine ⟨d, ?_⟩
  filter_upwards [hd', h.size] with b hb hn
  simpa only [Late.L, hn] using hb

theorem Short.compute {w} (hw : o.Short C w) (h : Valid o C T j) :
    T.Short (fun b => w (j b).1 (j b).2) := by
  intro r hr
  filter_upwards [h.eventually (hw r hr), h.size] with b hb hn
  simpa only [Late.L, hn, h.rate, Pi.one_apply, mul_one] using hb

theorem Free.compute {w : ∀ k, ι k → A} (hw : o.Free C w) (h : Valid o C T j) :
    NC.Free T (fun b => w (j b).1 (j b).2) := by
  intro r hr
  filter_upwards [h.select_run (half_pos hr), (hw _ (half_pos hr)).filter_mono h.outer]
    with k hs hw
  rcases (T.fiber k).eq_or_neBot with hb | hne
  · exact runs_bot hb
  obtain ⟨i, he, hi, hn, hinp⟩ := hs hne
  rw [h.rate, Pi.one_apply, mul_one]
  exact (feed_runs hr hi hn hinp hw).congr (he.symm.fun_comp fun z => w z.1 z.2)

theorem Cheap.compute {x : ∀ k, ι k → E} (hx : o.Cheap C x) (h : Valid o C T j) :
    NC.Cheap T (fun b => x (j b).1 (j b).2) where
  moderate := hx.moderate.compute h
  approx r hr q := by
    have ha := hx.approx _ (half_pos hr) q
    filter_upwards [h.select_run (half_pos hr), ha.filter_mono h.outer] with k hs ha
    rcases (T.fiber k).eq_or_neBot with hb | hne
    · exact approx_bot hb
    obtain ⟨i, he, hi, hn, hinp⟩ := hs hne
    rw [h.rate, Pi.one_apply, mul_one]
    exact (feed_approx hr hi hn hinp ha).congr (he.symm.fun_comp fun z => x z.1 z.2)

/-- Combine a family as a single test, ignoring fibers without the growth condition. -/
private def total (o : Outer κ) (C : ∀ k, Ctx (ι k)) : Late κ (Σ k, ι k) where
  outer := o.l
  n z := (C z.1).n z.2
  inp z := (C z.1).inp z.2
  fiber k := (C k).l.map (Sigma.mk k) ⊓ 𝓟 { _z | Tendsto (C k).n (C k).l atTop }
  proj := Sigma.fst
  small k := IsPoly.filter_mono (by exact (C k).small) inf_le_left
  big k := by
    by_cases hk : Tendsto (C k).n (C k).l atTop
    · exact Tendsto.mono_left (tendsto_map'_iff.mpr (by exact hk)) inf_le_left
    · simp only [hk, Set.ofPred_false, principal_empty, inf_bot_eq]
      exact tendsto_bot
  proj_ok k := Eventually.filter_mono inf_le_left
    (eventually_map.mpr (Eventually.of_forall fun _ => rfl))
  diag := o.diag

private theorem total_valid : Valid o C (total o C) id where
  outer := le_rfl
  rate := rfl
  index := Eventually.of_forall fun _ => tendsto_id.mono_left inf_le_left
  size := Eventually.of_forall fun _ => rfl
  inp := NC.Free.inp (S := total o C)

private theorem total_ext (big : o.Big C) :
    ∀ᶠ k in o.l, NC.Ext ((total o C).ctx k) (C k) (Sigma.mk k) := by
  filter_upwards [big] with k hk
  refine ⟨fun _ => rfl, ?_, Runs.inp (C := C k)⟩
  exact le_inf le_rfl (le_principal_iff.mpr (Eventually.of_forall fun _ => hk))

theorem Free.of_compute {w : ∀ k, ι k → A} (big : o.Big C)
    (h : ∀ {β : Type} {T : Late κ β} {j}, Valid o C T j →
      NC.Free T (fun b => w (j b).1 (j b).2)) :
    o.Free C w :=
  fun r hr => ((h total_valid r hr).and (total_ext big)).mono fun _ z =>
    (z.1.lift z.2).rate_mono (mul_one r).le

theorem Cheap.of_compute {x : ∀ k, ι k → E} (big : o.Big C)
    (h : ∀ {β : Type} {T : Late κ β} {j}, Valid o C T j →
      NC.Cheap T (fun b => x (j b).1 (j b).2)) :
    o.Cheap C x := by
  have hx := h total_valid
  obtain ⟨d, hd⟩ := hx.moderate
  exact ⟨⟨d, (((total o C).eventually_l.mp hd).and (total_ext big)).mono
      fun _ z => z.2.tendsto.eventually z.1⟩,
    fun r hr q => ((hx.approx r hr q).and (total_ext big)).mono
      fun _ z => (z.1.lift z.2).rate_mono (mul_one r).le⟩

theorem Cheap.of_runsR {x : ∀ k, ι k → E} (hm : o.Moderate C x)
    (h : ∀ᶠ k in o.l, RunsR .nc (C k) (x k)) : o.Cheap C x :=
  ⟨hm, fun _ _ q => h.mono fun _ hz => (hz.approx q).up⟩

theorem Moderate.of_bounded {X : Type} [Norm X] {x : ∀ k, ι k → X}
    (big : o.Big C)
    (h : ∀ᶠ k in o.l, ∃ M, ∀ᶠ i in (C k).l, ‖x k i‖ ≤ M) :
    o.Moderate C x := by
  refine ⟨1, ?_⟩
  filter_upwards [big, h] with k hk hk'
  obtain ⟨M, hM⟩ := hk'
  have ht := ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp hk).eventually
    (eventually_ge_atTop M)
  simp only [Real.rpow_one]
  exact (hM.and ht).mono fun _ z => z.1.trans z.2

/-! ## Context changes -/

namespace Ext

theorem eventually (e : o.Ext C D p) {P : ∀ k, ι k → Prop}
    (h : ∀ᶠ k in o.l, ∀ᶠ i in (C k).l, P k i) :
    ∀ᶠ k in o.l, ∀ᶠ i in (D k).l, P k (p k i) :=
  (e.tendsto.and h).mono (fun _ h => h.1.eventually h.2)

theorem of_ext (h : ∀ᶠ k in o.l, NC.Ext (C k) (D k) (p k)) :
    o.Ext C D p where
  tendsto := h.mono (fun _ e => e.tendsto)
  size := h.mono (fun _ e => Eventually.of_forall e.n)
  inp _ _ := h.mono (fun _ e => e.inp.up)

@[nc high]
theorem refl (o : Outer κ) (C : ∀ k, Ctx (ι k)) : o.Ext C C (fun _ i => i) :=
  of_ext (Eventually.of_forall fun _ => NC.Ext.refl _)

end Ext

@[nc_forward]
theorem Big.lift (h : o.Big C) (e : o.Ext C D p) : o.Big D := by
  filter_upwards [h, e.tendsto, e.size] with _ ht hp he
  exact (ht.comp hp).congr' he

@[nc_forward]
theorem Moderate.lift {X : Type} [Norm X] {x : ∀ k, ι k → X}
    (h : o.Moderate C x) (e : o.Ext C D p) :
    o.Moderate D (fun k i => x k (p k i)) := by
  obtain ⟨d, hd⟩ := h
  refine ⟨d, ?_⟩
  filter_upwards [e.eventually hd, e.size] with k hx he
  exact (hx.and he).mono (fun _ h => h.2 ▸ h.1)

@[nc_forward]
theorem Short.lift {w} (h : o.Short C w) (e : o.Ext C D p) :
    o.Short D (fun k i => w k (p k i)) := by
  intro r hr
  filter_upwards [e.eventually (h r hr), e.size] with k hw he
  exact (hw.and he).mono (fun _ h => h.2 ▸ h.1)

@[nc_forward]
theorem Free.lift {w : ∀ k, ι k → A} (h : o.Free C w) (e : o.Ext C D p) :
    o.Free D (fun k i => w k (p k i)) := by
  intro r hr
  have ht := half_pos hr
  filter_upwards [e.tendsto, e.size, e.inp _ ht, h _ ht] with k hp hn hi hw
  exact feed_runs hr hp hn hi hw

@[nc_forward]
theorem Cheap.lift {x : ∀ k, ι k → E} (h : o.Cheap C x) (e : o.Ext C D p) :
    o.Cheap D (fun k i => x k (p k i)) where
  moderate := h.moderate.lift e
  approx r hr q := by
    have ht := half_pos hr
    filter_upwards [e.tendsto, e.size, e.inp _ ht, h.approx _ ht q] with k hp hn hi ha
    exact feed_approx hr hp hn hi ha

@[nc_forward]
theorem Ext.trans {γ : κ → Type} {B : ∀ k, Ctx (γ k)} {q : ∀ k, γ k → δ k}
    (e : o.Ext C D p) (e' : o.Ext D B q) :
    o.Ext C B (fun k i => p k (q k i)) where
  tendsto := (e.tendsto.and e'.tendsto).mono (fun _ h => h.1.comp h.2)
  size := ((e'.eventually e.size).and e'.size).mono
    (fun _ h => (h.1.and h.2).mono (fun _ hh => hh.1.trans hh.2))
  inp := e.inp.lift e'

theorem Valid.reidx {j : β → (Σ k, δ k)} (h : Valid o D T j) (e : o.Ext C D p) :
    Valid o C T (fun b => ⟨(j b).1, p (j b).1 (j b).2⟩) where
  outer := h.outer
  rate := h.rate
  index := by
    filter_upwards [h.index, e.tendsto.filter_mono h.outer] with k hj hp
    intro s hs
    let m : (Σ k, δ k) → (Σ k, ι k) := fun z => ⟨z.1, p z.1 z.2⟩
    apply hj (U := m ⁻¹' s)
    exact hp hs
  size := ((h.eventually e.size).and h.size).mono (fun _ h => h.1.trans h.2)
  inp := e.inp.compute h

/-- Turn a family of evaluation points into an evaluation point in a test. -/
theorem Valid.arg (h : Valid o C T j)
    {x : ∀ k, ι k → E} (hx : o.Cheap C x)
    (hl : ∀ᶠ k in o.l, Lands (x k) (C k).l (S k)) :
    GCValid o C S T j (fun b => x (j b).1 (j b).2) := by
  refine ⟨h, ?_, hx.compute h⟩
  filter_upwards [h.index, hl.filter_mono h.outer] with k hj hl
  obtain ⟨K, hK, hKS, hx⟩ := Lands.iff_compact.mp hl
  let y := fun z : Σ k, ι k => x z.1 z.2
  have hy : Tendsto y ((C k).l.map (Sigma.mk k)) (𝓝ˢ K) := tendsto_map'_iff.mpr hx
  exact Lands.iff_compact.mpr ⟨K, hK, hKS, hy.comp hj⟩

end Outer

/-! ## Testing in a domain of germs -/

variable {x : β → E}

namespace GCValid

theorem lift (h : GCValid o C S T j x) {q : α → β} (e : T.Ext U q) :
    GCValid o C S U (fun a => j (q a)) (fun a => x (q a)) :=
  ⟨h.toValid.lift e,
    ((h.lands.filter_mono e.outer).and e.fiber).mono fun _ z => z.1.comp z.2,
    h.cheap.lift e⟩

theorem reidx {j : β → (Σ k, δ k)} (h : GCValid o D S T j x) (e : o.Ext C D p) :
    GCValid o C S T (fun b => ⟨(j b).1, p (j b).1 (j b).2⟩) x :=
  ⟨h.toValid.reidx e, h.lands, h.cheap⟩

theorem joint (h : GCValid o C S T j x) :
    ∀ᶠ k in T.outer, Tendsto (fun b => (j b, x b)) (T.fiber k)
      ((ADom.local (C k).l (S k)).filter.map (fun z => (⟨k, z.1⟩, z.2))) := by
  filter_upwards [h.toValid.select, h.lands] with k hs hl
  rcases (T.fiber k).eq_or_neBot with hb | hne
  · rw [hb]; exact tendsto_bot
  obtain ⟨i, he, hi⟩ := hs hne
  let m (z : ι k × E) : (Σ k, ι k) × E := (⟨k, z.1⟩, z.2)
  let hf : Tendsto m (ADom.local (C k).l (S k)).filter
      ((ADom.local (C k).l (S k)).filter.map m) := le_rfl
  refine (hf.comp (hl.tendsto_local hi)).congr' ?_
  exact he.mono fun _ he => Prod.ext he.symm rfl

/-- Transfer local properties of representatives, etc., to a test. -/
theorem eventually (h : GCValid o C S T j x) {P : ∀ k, ι k → E → Prop}
    (hp : ∀ᶠ k in o.l, ∀ᶠ z in (ADom.local (C k).l (S k)).filter, P k z.1 z.2) :
    ∀ᶠ b in T.l, P (j b).1 (j b).2 (x b) := by
  apply T.eventually_l.mpr
  filter_upwards [hp.filter_mono h.outer, h.joint] with k hp hj
  exact hj.eventually (p := fun z => P z.1.1 z.1.2 z.2) (eventually_map.mpr hp)

omit [Coord F] in
theorem rep_eq (h : GCValid o C S T j x) {g : ∀ k, ι k → E → F}
    (hg : ∀ᶠ k in o.l, (f k).Rep (g k)) :
    ∀ᶠ b in T.l, (f (j b).1).rep (j b).2 (x b) = g (j b).1 (j b).2 (x b) :=
  h.eventually (P := fun k i y => (f k).rep i y = g k i y)
    (hg.mono fun _ h => h.rep_eq)

/-- A polynomially small perturbation of the input keeps a valid test. -/
theorem changeArg (h : GCValid o C S T j x) {y} (hy : Cheap T y)
    {r : ℝ} (hr : 0 < r) (hxy : ∀ᶠ b in T.l, dist (x b) (y b) ≤ T.L b ^ (-r)) :
    GCValid o C S T j y := by
  refine ⟨h.toValid, ?_, hy⟩
  filter_upwards [h.lands, T.eventually_l.mp hxy] with k hx hxy
  exact hx.congr_dist (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) hxy
    ((tendsto_rpow_neg_atTop hr).comp (T.tendsto_L_fiber k)))

omit [Coord F] in
/-- Transfer estimates, shrinking radius and allowing slack. -/
theorem aEst (h : GCValid o C S T j x) {d : ℝ}
    (hf : ∀ᶠ k in o.l, GEst (fun i => (2 ^ (C k).n i : ℝ) ^ d) (f k))
    {r : ℝ} (hr : 0 < r) :
    AEst T.l x (fun b => T.L b ^ (-r))
      (fun b => (f (j b).1).rep (j b).2) (fun b => T.L b ^ (d + r)) := by
  refine Late.aEst_of_fiber_pow ?_ (neg_neg_iff_pos.mpr hr) (lt_add_of_pos_right d hr)
  simp only [Real.rpow_zero]
  filter_upwards [h.toValid.select, h.lands, T.eventually_l.mp h.size,
      hf.filter_mono h.outer] with k hs hl hn hf
  refine ⟨Eventually.of_forall fun _ => zero_lt_one, ?_⟩
  rcases (T.fiber k).eq_or_neBot with hb | hne
  · rw [hb]
    exact ⟨1, zero_lt_one, 1, zero_lt_one, eventually_bot⟩
  obtain ⟨i, he, hi⟩ := hs hne
  obtain ⟨a, ha, B, hB, hd⟩ := (LocEst.move hf hi hl).bound
  refine ⟨a, ha, B, hB, ?_⟩
  filter_upwards [hd, hn, he] with b hd hn he
  rw [Late.L, ← hn, he]
  exact hd

end GCValid

/-! ## Elimination -/

omit [Coord F] in
theorem GCModerate.compute (hf : GCModerate o C f) (h : GCValid o C S T j x) :
    T.Moderate (fun b => (f (j b).1).rep (j b).2 (x b)) := by
  obtain ⟨_, hd⟩ := hf
  exact .of_isBigO (.rpow _) (h.aEst hd zero_lt_one).isBigO

/-- Supply a discrete numerical input by a low rate computation. -/
private theorem GCheap.compute_word (hf : GCheap o C f)
    {w : β → RWord} (hw : Free T w)
    (h : GCValid o C S T j (fun b => unword E (w b))) :
    Cheap T (fun b => (f (j b).1).rep (j b).2 (unword E (w b))) := by
  refine ⟨hf.moderate.compute h, fun r hr q => ?_⟩
  have ht := half_pos hr
  filter_upwards [h.toValid.select_run ht, hw _ ht, h.lands,
      (hf.pred _ ht q).filter_mono h.outer]
    with k hs hw hl hf
  rcases (T.fiber k).eq_or_neBot with hb | hne
  · exact approx_bot hb
  obtain ⟨i, he, hi, hn, hinp⟩ := hs hne
  rw [h.rate, Pi.one_apply, mul_one] at hw ⊢
  have ha := hinp.pair hw
  have hruns := Runs.extra (m := .nc) (hx := ha.small)
  have hy := hf.test hi hl (by exact hn) hruns.fst (.unword hruns.snd)
  have hy' := (Approx.rate_supply ha hy ht.le ht.le).rate_mono (add_halves r).le
  exact hy'.congr (he.mono fun b he =>
    congrArg (fun z : Σ k, ι k => (f z.1).rep z.2 (unword E (w b))) he.symm)

/-- Prediction can be applied with cheap access to the inputs. -/
theorem GCheap.compute (hf : GCheap o C f) (h : GCValid o C S T j x) :
    Cheap T (fun b => (f (j b).1).rep (j b).2 (x b)) := by
  -- Round the argument to a rational vector at super-high accuracy.
  obtain ⟨w, hw, he⟩ := h.cheap.word
  have h' := h.changeArg (h.cheap.near he) zero_lt_one (he 1)
  -- The change to the function value is tiny by the analytic estimates.
  obtain ⟨_, hd⟩ := hf.moderate
  have he' := he.aEst (h.aEst hd zero_lt_one) (.rpow _) (.rpow _)
  exact (hf.compute_word hw h').near he'.symm

theorem GCheap.eval (hf : GCheap o C f)
    {x : ∀ k, ι k → E} (hx : o.Cheap C x)
    (hl : ∀ᶠ k in o.l, Lands (x k) (C k).l (S k)) (big : o.Big C) :
    o.Cheap C (fun k i => (f k).rep i (x k i)) :=
  .of_compute big fun h => hf.compute (h.arg hx hl)

/-! ## Introduction

We will assemble tests for `GPred`, picked for each outer parameter by
choice (as in `NC.eventually_predictExact`). -/

local instance {ι : Type} (C : Ctx ι) (S : Set E) : Nonempty (GermTrial C S) :=
  ⟨⟨⟨Empty, Empty.elim, ⊥, fun _ => 0, IsPoly.const _, tendsto_bot, runs_bot rfl⟩,
    Empty.elim, fun v hv => (v.neBot.ne (le_bot_iff.mp hv)).elim,
    fun _ => ⟨_, Runs.const [], eventually_bot⟩⟩⟩

/-- Introduction via testing on compatible families. -/
theorem GCheap.of_eval (big : o.Big C) (hm : GCModerate o C f)
    (h : ∀ {δ : κ → Type} {D : ∀ k, Ctx (δ k)} {p} {x}, o.Ext C D p →
      o.Cheap D x → (∀ᶠ k in o.l, Lands (x k) (D k).l (S k)) →
      o.Cheap D (fun k i => (f k).rep (p k i) (x k i))) :
    GCheap o C f := by
  refine ⟨hm, fun r hr q => ?_⟩
  unfold GPred
  refine Late.eventually_all_of_choice (fun t => ?_)
  have e := Outer.Ext.of_ext (o := o) (.of_forall fun k => (t k).ext)
  have hl : ∀ᶠ k in o.l, Lands (t k).x (t k).T.l (S k) :=
    Eventually.of_forall fun k => (t k).lands
  have hx : o.Cheap (fun k => (t k).T) (fun k => (t k).x) :=
    .of_runsR (.of_bounded (big.lift e) (hl.mono fun _ hk => hk.bounded))
      (Eventually.of_forall fun k => (t k).arg)
  exact (h e hx hl).approx r hr q

/-- To construct a predictor at arbitrary small rate eventually in the
outer parameters, suffice analytic moderation and preservation of cheap computations. -/
theorem GCheap.of_compute (big : o.Big C) (hm : GCModerate o C f)
    (h : ∀ {β : Type} {T : Late κ β} {j} {x}, GCValid o C S T j x →
      Cheap T (fun b => (f (j b).1).rep (j b).2 (x b))) :
    GCheap o C f :=
  of_eval big hm fun e hx hl =>
    .of_compute (big.lift e) fun hj => h ((hj.arg hx hl).reidx e)

/-- Variant using any representatives. -/
theorem GCheap.of_compute_rep (big : o.Big C) (hm : GCModerate o C f)
    {v : ∀ k, ι k → E → F}
    (hv : ∀ᶠ k in o.l, (f k).Rep (v k))
    (h : ∀ {β : Type} {T : Late κ β} {j} {x}, GCValid o C S T j x →
      Cheap T (fun b => v (j b).1 (j b).2 (x b))) :
    GCheap o C f :=
  of_compute big hm fun hj => (h hj).congr ((hj.rep_eq hv).mono fun _ => Eq.symm)

/-! ## Context change -/

theorem GCheap.congr (hf : GCheap o C f) {g : ∀ k, LGerm (C k).l (S k) F}
    (h : ∀ᶠ k in o.l, f k = g k) : GCheap o C g where
  moderate := by
    obtain ⟨d, hd⟩ := hf.moderate
    exact ⟨d, (hd.and h).mono (fun _ h => h.2 ▸ h.1)⟩
  pred r hr q := ((hf.pred r hr q).and h).mono (fun _ h => h.2 ▸ h.1)

theorem GCheap.reidx' (hf : GCheap o C f) (big : o.Big D) (e : o.Ext C D p)
    {g : ∀ k, LGerm (D k).l (S k) F}
    (he : ∀ᶠ k in o.l, ∀ h : Tendsto (p k) (D k).l (C k).l, g k = (f k).reidx h) :
    GCheap o D g := by
  refine of_compute_rep big ?_ (v := fun k i => (f k).rep (p k i)) ?_
    (fun h => hf.compute (h.reidx e))
  · obtain ⟨d, hd⟩ := hf.moderate
    refine ⟨d, ?_⟩
    filter_upwards [hd, e.tendsto, he, e.size] with k hd hp he hn
    rw [he hp]
    exact (hd.reidx hp).mono (EventuallyEq.isBigO
      (hn.mono fun _ => congrArg (fun n : ℕ => (2 ^ n : ℝ) ^ d)))
  · filter_upwards [e.tendsto, he] with k hp he
    rw [he hp]
    exact (f k).rep_ok.reidx hp

theorem GCheap.reidx (hf : GCheap o C f) (big : o.Big D) (e : o.Ext C D p)
    (h : ∀ k, Tendsto (p k) (D k).l (C k).l) :
    GCheap o D (fun k => (f k).reidx (h k)) :=
  hf.reidx' big e (Eventually.of_forall (fun _ _ => rfl))

end OAI.MathematicalPhysics.NewtonianGravity.Three
