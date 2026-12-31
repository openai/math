module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.FinOrder.Spec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Approx
import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.FinOrder.Visit
import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.FinOrder.Smooth
import OAI.MathematicalPhysics.NewtonianGravity.Two.Calculus
import OAI.MathematicalPhysics.NewtonianGravity.Chart
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import OAI.MathematicalPhysics.NewtonianGravity.Compactness
import OAI.MathematicalPhysics.NewtonianGravity.Bound

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.FinOrder

set_option maxSynthPendingDepth 3

open Filter Function Metric Set Symp
open scoped Topology ContDiff

variable {d : ℕ} {m : Machine d} {s : Scheme m} {p : Problem d} {a : Door d}
  {M θ η C : ℝ} {k D : ℕ}

public theorem FCompared.mono {T U : Table m} {δ ε : ℝ}
    (h : FCompared s a M T U k δ) (hle : δ ≤ ε) :
    FCompared s a M T U k ε :=
  ⟨h.factor.trans hle, fun hf _ hx => (h.bound hf _ hx).mono hle⟩

public theorem Varies.mono {T : ℝ → Table m} {S c δ ε entries}
    (h : Varies s a M T S c k δ entries) (hle : δ ≤ ε) :
    Varies s a M T S c k ε entries := by
  obtain ⟨x, hx, hx'⟩ := h.factor
  refine ⟨⟨x, hx.trans hle, hx'⟩, fun hf run => ?_⟩
  obtain ⟨t, g, hg, hb⟩ := h.variation hf run
  exact ⟨t, g, hg, fun y hy => (hb y hy).mono hle⟩

/-- Relax thresholds/costs (e.g., to take a minimum/maximum over doors). -/
public theorem Through.mono {τ B : ℝ} (h : Through s a M θ k D η C)
    (hm : 0 ≤ M) (ht : τ ≤ η) (hb : C ≤ B) :
    Through s a M θ k D τ B := by
  have le {δ : ℝ} (hδ : 0 ≤ δ) (i : ℕ) :
      C * δ * (M⁻¹ ^ i)^D ≤ B * δ * (M⁻¹ ^ i)^D :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb hδ) (by positivity)
  exact
    { safe := fun hT => h.safe (hT.mono le_rfl ht)
      smooth := fun hT => h.smooth (hT.mono le_rfl ht)
      error := fun hT hδ he i => (h.error hT hδ (he.trans ht) i).mono (le hδ i)
      varies := fun hS hc hn hδ hT hv i => (h.varies hS hc hn hδ
        (fun t ht' => (hT t ht').mono le_rfl ht) hv i).mono (le hδ i) }

section

open scoped FastNormed

variable {ι : Type} {δ ε μ : ℝ} {T U : Table m}

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {l : Filter ι} {x : E} {f : ι → E → F} {g : E → F}

theorem upper (h : CConv k l x f g) (hg : CBound k g x δ) (he : δ < ε) :
    ∀ᶠ z in l ×ˢ 𝓝 x, CBound k (f z.1) z.2 ε := by
  obtain ⟨r, hr, hr'⟩ := exists_between he
  filter_upwards [h.eventually_sub k le_rfl (sub_pos.mpr hr'),
    tendsto_snd.eventually (hg.eventually hr)] with z h hg
  simpa only [Pi.sub_apply, sub_add_cancel] using h.add hg

theorem lower [l.NeBot] (h : CConv k l x f g)
    (hf : ∀ᶠ i in l, CBound k (f i) x δ) : CBound k g x δ := by
  refine ⟨h.contDiffAt, fun j hj => ?_⟩
  have ht := (h.tendsto_iteratedFDeriv j (by exact_mod_cast hj)).comp
    (tendsto_id.prodMk (tendsto_const_nhds (x := x)))
  exact le_of_tendsto ht.norm (hf.mono fun i hi => hi.bound j hj)
end

theorem tight {r x : ℝ} (h : ∀ δ' > δ, x ≤ C * δ' * r) :
    x ≤ C * δ * r := by
  have t : Tendsto id (𝓝[>] δ) (𝓝 δ) := tendsto_id.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto ((t.const_mul C).mul_const r)
    ((show ∀ᶠ δ' in 𝓝[>] δ, δ < δ' from self_mem_nhdsWithin).mono h)

theorem tight_bound {r : ℝ} {g : PC d → PC d} {x}
    (h : ∀ δ' > δ, CBound k g x (C * δ' * r)) :
    CBound k g x (C * δ * r) := by
  obtain ⟨_, he⟩ := exists_gt δ
  exact ⟨(h _ he).contDiffAt, fun j hj => tight fun _ e => (h _ e).bound j hj⟩

theorem tight_compared {r : ℝ} (h : ∀ δ' > δ, FCompared s a M T U k (C * δ' * r)) :
    FCompared s a M T U k (C * δ * r) :=
  ⟨tight fun _ e => (h _ e).factor, fun hf x hx => tight_bound fun _ e => (h _ e).bound hf x hx⟩

/-! ## Seeds -/

def Directed (k : ℕ) (T : Table m) (t : ℕ → Table m) : Prop :=
  ∀ (e : m.Edge) b, CConvOn k atTop e.K (fun n => orient b (t n e)) (orient b (T e))

/-- An orbit starter: a regular table that can be approximated (in both directions)
by analytic roots within tolerance `μ`. -/
structure Starts (k : ℕ) (μ : ℝ) (T : Table m) (t : ℕ → Table m) : Prop where
  regular : FRegular T k
  roots : ∀ᶠ n in atTop, Root (t n) k μ
  conv : Directed k T t

def Seed (k : ℕ) (μ : ℝ) (T : Table m) : Prop := ∃ t, Starts k μ T t

section
variable {K : Set (PC d)}

theorem enlarge (hK : IsPatch K) {V : Set (PC d)} (hV : V ∈ 𝓝ˢ K) :
    ∃ L, IsPatch L ∧ K ⊆ interior L ∧ L ⊆ V := by
  obtain ⟨D, f, hf, rfl⟩ := hK
  have he := (hf.eventually_cthickening (isSymp_std d)).and
    (eventually_cthickening_subset hf.compact (hf.tendsto hV))
  obtain ⟨r, hr, hf', hs⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and
    (he.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨_, ⟨_, _, hf', rfl⟩, subset_interior_iff_mem_nhdsSet.mpr ?_,
    image_subset_iff.mpr hs⟩
  exact (eventually_image (by simp) (fun _ hx => hf.regularAt (isSymp_std d) hx)).mpr
    (mem_of_superset (cthickening_mem_nhdsSet D hr) (fun _ hx => mem_image_of_mem _ hx))

theorem kick (ha : KickApprox) (hd : 2 ≤ d) (hK : IsPatch K)
    {g : PC d → PC d} (hg : ContDiff ℝ ∞ g) (hi : Injective g)
    (hp : ∀ᶠ y in 𝓝ˢ K, Preserves (std d) (std d) (fderiv ℝ g y)) :
    ∃ w : ℕ → Word d, CConvOn ∞ atTop K (fun n => (w n).equiv) g := by
  obtain ⟨D, f, hf, rfl⟩ := hK
  have mono {p} (h : PatchEmb (std d) D p) :
      Patches (std d) (fun _ : Unit => D) (fun _ => p) :=
    ⟨fun _ => h, fun _ _ ne => (ne (Subsingleton.elim ..)).elim⟩
  obtain ⟨w, -, hw⟩ := ha.approx hd (mono hf)
    (mono (hf.post (Eventually.of_forall fun _ => hg.contDiffAt) hi.injOn hp))
  obtain ⟨b, hleft, hright, hb, -⟩ := hf.exists_inverse (isSymp_std d)
  refine ⟨w, fun y hy => ?_⟩
  have hby : b y ∈ D := by
    obtain ⟨x, hx, rfl⟩ := hy
    rwa [(hleft.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds]
  have h := (hw () _ hby).comp (cConv_fixed (hb.filter_mono (nhds_le_nhdsSet hy)))
  have e := hright.filter_mono (nhds_le_nhdsSet hy)
  exact h.congr ((tendsto_snd.eventually e).mono fun z ez => congrArg (w z.1).act ez.symm)
    (e.mono fun _ e => congrArg g e.symm)

/-- Qualitative approximation by kick words (analytic maps) in the regime
of a trial converging to identity. -/
theorem approximate (ha : KickApprox) (hd : 2 ≤ d) (hk : 1 ≤ k) (hK : IsPatch K)
    {l : Filter ι} {f : ι → Map d}
    (hf : CConvOn k l K (fun i => f i) id)
    (hi : CConvOn k l K (fun i => (f i).symm) id)
    (hp : ∀ᶠ z in l ×ˢ 𝓝ˢ K, Preserves (std d) (std d) (fderiv ℝ (f z.1) z.2)) :
    ∀ᶠ i in l, ∃ w : ℕ → Word d, ∀ b,
      CConvOn k atTop K (fun n => orient b (w n).equiv) (orient b (f i)) := by
  -- Enlarge the test patch, and approximate by smooth maps on that patch.
  obtain ⟨U, hU, V, hV, hp⟩ := mem_prod_iff.mp hp
  have h : ∀ᶠ x in 𝓝ˢ K, CConv k l x (fun i => f i) id :=
    eventually_nhdsSet_iff_forall.mpr fun x hx => (hf x hx).eventually
  have hV' : interior V ∈ 𝓝ˢ K := by
    rwa [← subset_interior_iff_mem_nhdsSet, interior_interior, subset_interior_iff_mem_nhdsSet]
  obtain ⟨L, hL, hKL, hs⟩ := enlarge hK (inter_mem h hV')
  have hf' : CConvOn k l L (fun i => f i) id := fun _ hx => (hs hx).1
  have sm := Smooth.smooth_local (std d) hk hL.compact hf'
  have inside : ∀ᶠ i in l, ∀ x ∈ K, (f i).symm x ∈ interior L :=
    IsCompact.ng_eventually_forall hK.compact fun x hx => (hi x hx).tendsto.eventually
      (isOpen_interior.mem_nhds (hKL hx))
  filter_upwards [hU, sm, inside] with i hi sm inside
  have pres : ∀ᶠ y in 𝓝ˢ L, Preserves (std d) (std d) (fderiv ℝ (f i) y) := by
    have v : V ∈ 𝓝ˢ L := subset_interior_iff_mem_nhdsSet.mp (fun _ hx => (hs hx).2)
    exact mem_of_superset v fun y hy => hp (a := (i, y)) ⟨hi, hy⟩
  obtain ⟨g, hg, cg⟩ := sm pres
  -- Diagonal approximation on the open interior, now by analytic maps.
  choose w hw using fun n => kick ha hd hL (hg n).1 (hg n).2.1 (hg n).2.2
  obtain ⟨a, -, h⟩ := (cg.mono interior_subset).diagonal isOpen_interior
    (fun n => ((hw n).mono interior_subset).of_le (WithTop.coe_le_coe.mpr le_top))
    (fun _ => Eventually.of_forall fun _ => trivial)
  -- Includes the inverses by continuity of inversion.
  refine ⟨fun n => w n (a n), Bool.forall_bool.mpr ⟨h.mono hKL, fun x hx => ?_⟩⟩
  have hy := inside x hx
  have p := (pres.filter_mono (nhds_le_nhdsSet (interior_subset hy))).self_of_nhds
  rw [← (f i).apply_symm_apply x]
  exact inv_cConv (h _ hy) hk (p.isInvertible (isSymp_std d))

end

theorem close_eventually (hp : Plan s p a M) {t u : ℕ → Table m} {j : ℕ}
    (ht : Directed k T t) (hu : Directed k U u) (hj : j ≤ k)
    (hd : T.Close U j δ) (he : δ < ε) :
    ∀ᶠ n in atTop, (t n).Close (u n) j ε := by
  have := hp.enlarges.finite_edge
  refine eventually_all.mpr fun e => eventually_all.mpr fun b =>
    IsCompact.ng_eventually_forall (hp.patch e).compact fun x hx => ?_
  exact upper (((ht e b x hx).sub (hu e b x hx)).of_le (by exact_mod_cast hj))
    (hd e b x hx) he

theorem directed_nominal :
    Directed (m := m) k nominal (fun _ => nominal) := by
  intro e b x hx
  simp only [orient_nominal]
  exact cConv_id

theorem words_regular (w : m.Edge → Word d) :
    Table.Regular (fun e => (w e).equiv) := by
  intro e b
  have h : Ratio (orient b (w e).equiv) 1 := by
    cases b
    · exact (w e).isChart
    · exact (w e).isChart.symm_one (isSymp_std d)
  exact ⟨fun _ _ => h.analytic.contDiffAt.analyticAt, fun _ _ => Eventually.of_forall h.preserves⟩

/-- A sufficiently accurate root seeds the passage to the analytic theorem
**after one substitution step**. This step is crucial because we need
approximation (smallness, convergence) on both sides of patch boundaries,
but want to assume only smallness up to the boundary initially. -/
theorem seeds (ha : KickApprox) (hd : 2 ≤ d)
    (hp : Plan s p a M) (hs : Secure s a M θ nominal k)
    (hk : 1 ≤ k) (hμ : 0 < μ) :
    ∃ τ > 0, ∀ T, FRoot T k τ → Seed k μ (s.step T) := by
  have := hp.enlarges.finite_edge
  refine tolerance fun {t} ht => ?_
  let q : Trial ℕ := ⟨k, hk, atTop, fun _ => 0, True⟩
  let f i := s.step (t i)
  have shots := hp.step_oriented hs (check_repeated (q := q) ht)
  have conv : Directed k nominal f := by
    intro e b x hx
    rw [← hp.step_nominal]
    exact (shots e b x hx).conv true
  have reg : ∀ᶠ i in atTop, FRegular (f i) k :=
    eventually_all.mpr fun e =>
      ((total_iff q).mp ((shots e false).regular (hp.patch e).compact)).2 true
  have approx (e : m.Edge) : ∀ᶠ i in atTop, ∃ w : ℕ → Word d, ∀ b,
      CConvOn k atTop e.K (fun n => orient b (w n).equiv) (orient b (f i e)) := by
    refine approximate ha hd hk (hp.patch e) (conv e false) (conv e true)
      ((hp.patch e).compact.mem_prod_nhdsSet_of_forall fun x hx => ?_)
    have h := (total_prod q).mp (shots e false x hx).sound
    exact (h.2 true).mono fun _ h => by simpa only [one_smul] using! h.2
  have close := close_eventually hp conv directed_nominal le_rfl (.refl le_rfl) (half_pos hμ)
  filter_upwards [reg, eventually_all.mpr approx, close] with i reg h close
  choose w hw using h
  let u (n : ℕ) : Table m := fun e => (w e n).equiv
  have conv' : Directed k (f i) u := hw
  refine ⟨u, reg, ?_, conv'⟩
  filter_upwards [close_eventually hp conv' directed_nominal le_rfl close
    (half_lt_self hμ)] with n hn
  exact ⟨words_regular (fun e => w e n), hn⟩

/-! ## Transfer down the tail -/

section

/-- A trial, optionally tested up to the boundary. -/
structure Tested (q : Trial ι) (t : Node ι → Table m) (full : Prop) : Prop where
  checks : Checks q t
  entry : full → ∀ (e : m.Edge), ∀ x ∈ e.K, Fits q x (fun n => ⇑(t n e))

variable {q : Trial ι} {t : Node ι → Table m} {full : Prop}

theorem tested_of (hr : ∀ᶠ n in q.total, FRegular (t n) q.k)
    (he : ∀ (e : m.Edge), ∀ x ∈ e.K, Fits q x (fun n => ⇑(t n e))) :
    Tested q t True :=
  ⟨checks_of hr (fun _ _ hx => he _ _ (interior_subset hx)), fun _ => he⟩

theorem Tested.step (h : Tested q t full) (hp : Plan s p a M)
    (hs : Secure s a M θ (t none) k) {P : Prop} :
    Tested q (fun n => s.step (t n)) P :=
  ⟨hp.check_step hs h.checks, fun _ e x hx => (hp.step hs h.checks e x hx).toFits⟩

theorem Tested.observe (h : Tested q t full) (hp : Plan s p a M)
    (hs : Secure s a M θ (t none) k)
    {f K flag} (hf : Obs s a M f K flag) (run : flag → full) (x) (hx : x ∈ K) :
    Fits q x (fun n => ⇑(f (t n))) := by
  rcases hp.observe hs h.checks hf with ⟨hflag, e, rfl, rfl⟩ | shots
  · exact h.entry (run hflag) e x hx
  · exact (shots x hx).toFits

end

/-- Pick the seed threshold `μ` with margin: small enough both to
apply the analytic theorem and that the resulting estimates keep
the orbit in a region (`ε`) of one-step security. -/
structure Margin (s : Scheme m) (p : Problem d) (a : Door d)
    (M θ : ℝ) (k D : ℕ) (η C ε μ : ℝ) : Prop where
  plan : Plan s p a M
  high : 1 ≤ k
  ready : s.Ready p.q M θ k D η C p.patch p.holes (a.model M) (a.band M)
  nominal_ok : Secure s a M θ nominal k
  radius : 0 < ε
  security {T : Table m} : FRegular T k → FClose T nominal (k-1) ε →
    Secure s a M θ T k
  pos : 0 < μ
  le : μ ≤ η
  bias : C * μ ≤ ε

theorem of_conformal {g : Map d} {K} {r} (h : Conformal g K r) : CSym k g K r :=
  ⟨fun _ hx => (h.analytic _ hx).contDiffAt, h.preserves⟩

theorem of_regular (h : T.Regular) : FRegular T k :=
  fun e => of_conformal (h e false)

theorem of_safe (h : s.Safe p.q M θ T (a.band M)) : Safe s a M θ T k where
  regular := of_regular h.regular
  actual_in := h.actual_in
  factor := h.factor
  emb i := of_conformal (h.emb i)
  emb_in := h.emb_in
  emb_contracts := h.emb_contracts
  separated := h.separated
  link b := of_conformal (h.link b)
  link_in := h.link_in
  through e u g hu :=
    let t := h.through e u g hu
    ⟨t.1, of_conformal t.2.1, t.2.2⟩
  link_read b u g hu :=
    let t := h.link_read b u g hu
    ⟨t.1, of_conformal t.2.2⟩
  correct i u r hu :=
    let t := h.correct i u r false hu
    ⟨t.1, fun x hx => (t.2.1 x hx).contDiffAt, t.2.2⟩

theorem margin (hv : p.Valid) (haD : a ∈ p.doors) (hk : 2 ≤ k)
    (hr : s.Ready p.q M θ k D η C p.patch p.holes (a.model M) (a.band M)) :
    ∃ ε μ, Margin s p a M θ k D η C ε μ := by
  have hp : Plan s p a M := ⟨hr.toPlanned, hv, haD⟩
  have hn : Secure s a M θ nominal k := by
    refine ⟨of_safe (p := p) hr.safe_nominal, ?_⟩
    rw [hp.step_nominal]
    exact hr.safe_nominal.actual_in
  have hk1 : 1 ≤ k := by omega
  obtain ⟨ε, he, sec⟩ := hp.security hn
  refine ⟨ε, min η (ε / C), hp, hk1, hr, hn, he, ?_,
    lt_min hr.tolerance (div_pos he hr.cost), min_le_left .., ?_⟩
  · intro T hT h
    have r : FRoot T 1 ε :=
      ⟨fun e => ⟨fun x hx => ((hT e).smooth x hx).of_le (by exact_mod_cast hk1),
        (hT e).preserves⟩, fun e x hx => (h e x hx).of_le (by omega)⟩
    exact (hp.raise (sec T r) hk1 hT).1
  · rw [← le_div_iff₀' hr.cost]
    exact min_le_right ..

/-- Successful passage to the limit at a particular level. -/
structure Passage (s : Scheme m) (a : Door d) (M θ : ℝ) (k : ℕ)
    (T : Table m) (t : ℕ → Table m) : Prop where
  secure : Secure s a M θ T k
  factor : Tendsto (fun n => s.factor (t n)) atTop (𝓝 (s.factor T))
  conv {f K entry} : Obs s a M f K entry → CConvOn k atTop K (fun n => f (t n)) (f T)

namespace Margin

variable (h : Margin s p a M θ k D η C ε μ)
include h

theorem bias_level (i : ℕ) (hr : Root T k μ) :
    FClose (s.level T i) nominal (k-1) ε := by
  have he := h.ready.error hr h.pos h.le i
  have hi : (M⁻¹ ^ i)^D ≤ 1 := by
    have hm := h.plan.pos
    exact pow_le_one₀ (by positivity) (pow_le_one₀ (by positivity)
      (inv_le_one_of_one_le₀ (one_le_two.trans h.plan.radix)))
  exact fun e x hx => (he.table e false x hx).mono
    ((mul_le_of_le_one_right (mul_pos h.ready.cost h.pos).le hi).trans h.bias)

theorem pass {t} (ht : Starts k μ T t) (i : ℕ) :
    Passage s a M θ k (s.level T i) (fun n => s.level (t n) i) := by
  let q : Trial ℕ := ⟨k, h.high, atTop, fun _ => 0, True⟩
  let root := duo T t t
  have base : Tested q root True := by
    have reg := ht.roots.mono fun _ hr => of_regular (k := k) hr.regular
    refine tested_of ((total_iff q).mpr ⟨ht.regular, Bool.forall_bool.mpr ⟨reg, reg⟩⟩)
      (fun e x hx => ⟨fun b => ?_, 0, ?_, fun _ => rfl⟩)
    · cases b <;> exact ht.conv e false x hx
    · simp only [q, zero_smul]
      exact cConv_zero
  -- At any level, convergence and regularity imply security: pass the
  -- analytic bias estimate to the limit and use the chosen margin.
  have sec (j) (full : Tested q (fun n => s.level (root n) j) True)
      (reg : FRegular (s.level T j) k) :
      Secure s a M θ (s.level T j) k := by
    refine h.security reg (fun e x hx => ?_)
    have c : CConv k atTop x (fun n => s.level (t n) j e) (s.level T j e) :=
      (full.entry trivial e x hx).conv true
    refine lower ((c.sub cConv_id).of_le ?_) ?_
    · exact_mod_cast Nat.sub_le k 1
    · exact ht.roots.mono fun _ hr => h.bias_level j hr e x hx
  have all (j) : Tested q (fun n => s.level (root n) j) True ∧ FRegular (s.level T j) k := by
    induction j with
    | zero => exact ⟨base, ht.regular⟩
    | succ j ih =>
      have hs := sec j ih.1 ih.2
      simp only [Scheme.level_succ]
      exact ⟨ih.1.step h.plan hs, (h.plan.raise hs h.high ih.2).2⟩
  obtain ⟨full, reg⟩ := all i
  have hs := sec i full reg
  exact ⟨hs, ((h.plan.factor full.checks 0).conv true).tendsto_center,
    fun hf x hx => (full.observe h.plan hs hf (fun _ => trivial) x hx).conv true⟩

theorem seeded (hT : Seed k μ T) (i : ℕ) :
    Secure s a M θ (s.level T i) k := by
  obtain ⟨_, ht⟩ := hT
  exact (h.pass ht i).secure

omit h in
theorem of_compared (hc : s.Compared p.q M T U k δ (a.band M)) :
    FCompared s a M T U k δ := by
  refine ⟨hc.factor, fun hf => ?_⟩
  cases hf with
  | entry => exact hc.table _ false
  | emb => exact hc.emb _
  | link => exact hc.link _
  | place _ _ _ hu => exact hc.place _ _ _ hu
  | linkPlace _ _ _ hu => exact hc.linkPlace _ _ _ hu

theorem transfer (hT : Seed k μ T) (hU : Seed k μ U)
    (hδ : 0 ≤ δ) (hd : T.Close U (k-1) δ) (i : ℕ) :
    FCompared s a M (s.level T i) (s.level U i) (k-1) (C * δ * (M⁻¹ ^ i)^D) := by
  refine tight_compared fun δ' he => ?_
  obtain ⟨t, ht⟩ := hT
  obtain ⟨u, hu⟩ := hU
  have ht' := h.pass ht i
  have hu' := h.pass hu i
  have est : ∀ᶠ n in atTop, FCompared s a M (s.level (t n) i) (s.level (u n) i) (k-1)
      (C * δ' * (M⁻¹ ^ i)^D) := by
    filter_upwards [close_eventually h.plan ht.conv hu.conv (Nat.sub_le ..) hd he,
      ht.roots, hu.roots] with n hd ht hu
    exact of_compared (p := p)
      (h.ready.compare (ht.mono h.le) (hu.mono h.le) hd (hδ.trans_lt he) i)
  refine ⟨le_of_tendsto (ht'.factor.sub hu'.factor).abs (est.mono fun _ e => e.factor),
    fun hf x hx => ?_⟩
  exact lower (((ht'.conv hf x hx).sub (hu'.conv hf x hx)).of_le
    (by exact_mod_cast Nat.sub_le k 1)) (est.mono fun _ e => e.bound hf x hx)

end Margin

/-- The full forward orbit estimate (Lipschitz between any two realizations). -/
structure Orbit (s : Scheme m) (p : Problem d) (a : Door d)
    (M θ : ℝ) (k D : ℕ) (η C : ℝ) : Prop where
  plan : Plan s p a M
  high : 1 ≤ k
  tolerance : 0 < η
  cost : 0 < C
  secure {T : Table m} : FRoot T k η → ∀ i, Secure s a M θ (s.level T i) k
  compare {T U : Table m} {δ : ℝ} : FRoot T k η → FRoot U k η →
    0 ≤ δ → FClose T U (k-1) δ → ∀ i,
    FCompared s a M (s.level T i) (s.level U i) (k-1) (C * δ * (M⁻¹ ^ i)^D)

theorem level_step (s : Scheme m) (T : Table m) (i : ℕ) :
    s.level T (i+1) = s.level (s.step T) i := by
  induction i with
  | zero => rw [Scheme.level_succ, Scheme.level_zero, Scheme.level_zero]
  | succ i ih => rw [Scheme.level_succ, ih, ← Scheme.level_succ]

/-- Attach the first step to the transferred tail.
This only changes a prefactor, not the rate of decay. -/
theorem Margin.orbit (h : Margin s p a M θ k D η C ε μ)
    (ha : KickApprox) (hd : 2 ≤ d) :
    ∃ τ B, Orbit s p a M θ k D τ B := by
  obtain ⟨r, hr, seed⟩ := seeds ha hd h.plan h.nominal_ok h.high h.pos
  obtain ⟨t, ht, A, hA, lip⟩ := h.plan.lipschitz h.nominal_ok h.high
  let τ := min ε (min r t)
  let B := max A (C * A * M^D)
  have start {T} (hT : FRoot T k τ) : Seed k μ (s.step T) :=
    seed T (hT.mono le_rfl (min_le_of_right_le (min_le_left ..)))
  refine ⟨τ, B, h.plan, h.high, lt_min h.radius (lt_min hr ht),
    hA.trans_le (le_max_left ..), ?_, ?_⟩
  · intro T hT i
    cases i with
    | zero => exact h.security hT.regular (hT.mono (Nat.sub_le ..) (min_le_left ..)).small
    | succ i =>
      rw [level_step]
      exact h.seeded (start hT) i
  · intro T U δ hT hU hδ hd i
    refine tight_compared fun δ' he => ?_
    have hδ' := hδ.trans_lt he
    have le : τ ≤ t := min_le_of_right_le (min_le_right ..)
    obtain ⟨compared, close⟩ := lip T U (hT.mono le_rfl le) (hU.mono le_rfl le) δ' hδ'
      (fun e x hx => (hd e x hx).mono he.le)
    cases i with
    | zero =>
      rw [pow_zero, one_pow, mul_one]
      exact compared.mono (mul_le_mul_of_nonneg_right (le_max_left ..) hδ'.le)
    | succ i =>
      rw [level_step, level_step]
      refine (h.transfer (start hT) (start hU) (mul_pos hA hδ').le close i).mono ?_
      have hm := h.plan.pos
      calc
        _ = C * A * M^D * δ' * (M⁻¹ ^ (i+1))^D := by
          rw [pow_succ', mul_pow, inv_pow M D, mul_right_comm (C * A) (M ^ D),
            mul_assoc (C * A * δ'), mul_inv_cancel_left₀ (pow_ne_zero D hm.ne'),
            ← mul_assoc C]
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right ..) hδ'.le) (by positivity)

/-! ## Variations

We have uniform bounds for secants. For parameter derivatives we also
need to know the limits actually exist, and we need continuity in the top
order. We get both facts by sending another trial through the orbit.
-/

/-! ### Pointwise derivatives in parameters

For the input family assume only pointwise parameter derivatives
which, as fields in the space variables, have bounded derivatives.
No joint continuity conditions are needed.

The slope belongs to the closed convex hull of the derivatives, for
the topology of pointwise convergence. Spending a spare order, pass a
jet norm bound on all the derivatives to the slope (on patch interiors at first).
-/

section

theorem mean_slope {G : Type} [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [ContinuousSMul ℝ G] [LocallyConvexSpace ℝ G]
    {S : Set ℝ} {B : Set G} {p : ℝ → G}
    (hS : Convex ℝ S) (hB : Convex ℝ B)
    (hd : ∀ z ∈ S, ∃ v ∈ B, Tendsto (slope p z) (𝓝[S \ {z}] z) (𝓝 v))
    {a b} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    slope p a b ∈ closure B := by
  wlog h : a < b generalizing a b
  · rw [slope_comm]
    exact this hb ha hab.symm (lt_of_le_of_ne (le_of_not_gt h) hab.symm)
  by_contra bad
  obtain ⟨L, r, below, above⟩ := geometric_hahn_banach_closed_point
    hB.closure isClosed_closure bad
  choose! v hv ht using hd
  have e z t : slope (L ∘ p) z t = L (slope p z t) := by
    change _ = L ((t-z)⁻¹ • (p t - p z))
    rw [map_smul, map_sub]; rfl
  have der z (hz : z ∈ S) : HasDerivWithinAt (L ∘ p) (L (v z)) S z :=
    hasDerivWithinAt_iff_tendsto_slope.mpr
      (((L.continuous.tendsto _).comp (ht z hz)).congr'
        (Eventually.of_forall fun t => (e z t).symm))
  have hs := hS.ordConnected.out ha hb
  obtain ⟨z, hz, eq⟩ := exists_hasDerivAt_eq_slope (L ∘ p) (L ∘ v) h
    (fun z hz => (der z (hs hz)).continuousWithinAt.mono hs)
    (fun z hz => (der z (hs (Ioo_subset_Icc_self hz))).hasDerivAt
      (mem_of_superset (Icc_mem_nhds hz.1 hz.2) hs))
  rw [← slope_def_field, e, comp_apply] at eq
  exact (eq ▸ below _ (subset_closure (hv z (hs (Ioo_subset_Icc_self hz))))).not_gt above

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {K : Set E} {x : E}

theorem slope_bound [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {S : Set ℝ} {p : ℝ → E → F} (hS : Convex ℝ S)
    (hp : ∀ t ∈ S, ∃ v, ∀ y ∈ K, CBound (k+1) v y δ ∧
      HasDerivWithinAt (fun s => p s y) (v y) S t)
    {a b} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (hx : x ∈ interior K) :
    CBound k (slope p a b) x δ := by
  let r : (E → F) →ₗ[ℝ] (K → F) :=
    ⟨⟨fun g y => g y, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let B := {g : E → F | ∀ y ∈ K, CBound (k+1) g y δ}
  have hB : Convex ℝ B := by
    intro u hu v hv α β hα hβ e y hy
    have h := ((hu y hy).const_smul α).add ((hv y hy).const_smul β)
    rwa [abs_of_nonneg hα, abs_of_nonneg hβ, ← add_mul, e, one_mul] at h
  have h : slope (r ∘ p) a b ∈ closure (r '' B) := by
    refine mean_slope hS (hB.linear_image r) ?_ ha hb hab
    intro t ht
    obtain ⟨v, hv⟩ := hp t ht
    refine ⟨_, ⟨v, fun y hy => (hv y hy).1, rfl⟩, tendsto_pi_nhds.mpr fun y => ?_⟩
    exact hasDerivWithinAt_iff_tendsto_slope.mp (hv y y.property).2
  let l := comap r (𝓝 (r (slope p a b))) ⊓ 𝓟 B
  have : l.NeBot := by
    unfold l
    rw [neBot_inf_comap_iff_map', map_principal]
    exact mem_closure_iff_nhdsWithin_neBot.mp h
  have hf : ∀ᶠ g in l, ∀ y ∈ K, CBound (k+1) g y δ :=
    mem_inf_of_right (mem_principal_self B)
  have ht : Tendsto r l (𝓝 (r (slope p a b))) := tendsto_iff_comap.mpr inf_le_left
  have nx := mem_interior_iff_mem_nhds.mp hx
  exact lower (cConv_of_pointwise nx hf
    (mem_of_superset nx fun y hy => tendsto_pi_nhds.mp ht ⟨y, hy⟩))
    (hf.mono fun _ h => (h x (interior_subset hx)).of_le (Nat.le_succ _))

end

theorem dense_patch {K : Set (PC d)} (h : IsPatch K) (hne : (interior K).Nonempty) :
    K ⊆ closure (interior K) := by
  obtain ⟨D, f, hf, rfl⟩ := h
  have hD : (interior D).Nonempty := by
    obtain ⟨_, hy⟩ := hne
    obtain ⟨x, hx, rfl⟩ := interior_subset hy
    obtain ⟨g, left, -⟩ := hf.exists_inverse (isSymp_std d)
    refine ⟨x, mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [left.filter_mono (nhds_le_nhdsSet hx),
      (hf.continuousAt hx).eventually (mem_interior_iff_mem_nhds.mp hy)] with y he hy
    obtain ⟨z, hz, e⟩ := hy
    rwa [← he, ← e, left.self_of_nhdsSet z hz]
  have sub : f '' (interior D) ⊆ interior (f '' D) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_interior_iff_mem_nhds,
      ← (hf.regularAt (isSymp_std d) (interior_subset hx)).map_nhds (by simp)]
    exact image_mem_map (mem_interior_iff_mem_nhds.mp hx)
  rintro _ ⟨x, hx, rfl⟩
  refine closure_mono sub (mem_closure_image (hf.continuousAt hx) ?_)
  rw [hf.convex.closure_interior_eq_closure_of_nonempty_interior hD]
  exact subset_closure hx

variable {S : Set ℝ} {c : ℝ}

/-- The parameter hypothesis implies Lipschitz dependence, and
on patch interiors gives local strong differentiability. -/
theorem Velocity.secant {f : ℝ → PC d → PC d} {K : Set (PC d)}
    [(𝓝[S \ {c}] c).NeBot] (h : Velocity f S K (k+1) δ)
    (hk : 1 ≤ k) (hS : Convex ℝ S) (hc : c ∈ S)
    (reg : ∀ t ∈ S, ∀ x ∈ K, ContDiffAt ℝ k (f t) x)
    (den : K ⊆ closure (interior K)) :
    (∀ t ∈ S \ {c}, ∀ x ∈ K, CBound k (f t - f c) x (|t-c| * δ)) ∧
    Variation f S c (interior K) k δ := by
  have hb t (ht : t ∈ S \ {c}) x (hx : x ∈ interior K) :=
    slope_bound hS h hc ht.1 (Ne.symm ht.2) hx
  have sec t (ht : t ∈ S \ {c}) x (hx : x ∈ K) :
      CBound k (f t - f c) x (|t-c| * δ) := by
    have r := (reg t ht.1 x hx).sub (reg c hc x hx)
    refine ⟨r, fun j hj => le_of_tendsto_of_frequently
      (r.continuousAt_iteratedFDeriv (by exact_mod_cast hj)).tendsto.norm
      ((mem_closure_iff_frequently.mp (den hx)).mono fun y hy => ?_)⟩
    have b : CBound _ ((t-c) • slope f c t) _ _ := (hb t ht y hy).const_smul (t-c)
    rw [sub_smul_slope] at b
    exact b.bound j hj
  have mem : ∀ᶠ t in 𝓝[S \ {c}] c, t ∈ S \ {c} := self_mem_nhdsWithin
  obtain ⟨v, hv⟩ := h c hc
  refine ⟨sec, ?_, v, ?_, fun x hx => (hv x (interior_subset hx)).1.of_le (by omega)⟩
  · intro x hx
    refine cConv_nat.mpr ⟨reg c hc x (interior_subset hx), K,
      mem_interior_iff_mem_nhds.mp hx, fun ε hε => ?_⟩
    have lim : Tendsto (fun t => |t-c| * δ) (𝓝[S \ {c}] c) (𝓝 0) := by
      have lim : Tendsto id (𝓝[S \ {c}] c) (𝓝 c) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [id_eq, sub_self, abs_zero, zero_mul] using ((lim.sub_const c).abs.mul_const δ)
    filter_upwards [mem, lim.eventually (ge_mem_nhds hε)] with t ht he
    exact fun x hx => (sec t ht x hx).mono he
  · intro x hx
    have nx := isOpen_interior.eventually_mem hx
    refine cConv_of_pointwise nx (mem.mono fun t ht y hy =>
      (hb t ht y hy).of_le (by omega)) (nx.mono fun y hy => ?_)
    exact hasDerivWithinAt_iff_tendsto_slope.mp (hv y (interior_subset hy)).2

namespace Orbit

variable (h : Orbit s p a M θ k D η C)
include h

theorem varies {f : ℝ → Table m}
    (hS : Convex ℝ S) (hc : c ∈ S) (hn : (𝓝[S \ {c}] c).NeBot)
    (hd : 0 ≤ δ) (hr : ∀ t ∈ S, FRoot (f t) k η)
    (hv : ∀ e : m.Edge, Velocity (fun t => f t e) S e.K (k+1) δ) (i : ℕ) :
    Varies s a M (fun t => s.level (f t) i) S c k (C * δ * (M⁻¹ ^ i)^D) (i ≠ 0) := by
  have sec e := (hv e).secant h.high hS hc (fun t ht => ((hr t ht).regular e).smooth)
    (dense_patch (h.plan.patch e) (h.plan.enlarges.edge e).nonempty)
  have base := hr c hc
  have mem : ∀ᶠ t in 𝓝[S \ {c}] c, t ∈ S \ {c} := self_mem_nhdsWithin
  -- Send a trial through the steps at this root, proving in particular
  -- that the derivatives we want to estimate do exist.
  let q : Trial ℝ := ⟨k, h.high, 𝓝[S \ {c}] c, fun t => (t-c)⁻¹, False⟩
  let root := duo (f c) f (fun _ => f c)
  have test : Tested q (fun n => s.level (root n) i) (i ≠ 0) := by
    induction i with
    | zero =>
      simp only [Scheme.level_zero]
      refine ⟨checks_of ((total_iff q).mpr ⟨base.regular, Bool.forall_bool.mpr
        ⟨.of_forall (fun _ => base.regular), mem.mono fun t ht => (hr t ht.1).regular⟩⟩)
        (fun e x hx => ?_), fun ne => (ne rfl).elim⟩
      obtain ⟨g, hg, -⟩ := (sec e).2.velocity
      have c := (sec e).2.tends x hx
      exact ⟨Bool.forall_bool.mpr
        ⟨cConv_fixed (c.eventually.mono fun _ h => h.contDiffAt), c⟩, g, hg x hx, False.elim⟩
    | succ i ih =>
      simp only [Scheme.level_succ]
      exact ih.step h.plan (h.secure base i)
  -- The Lipschitz estimate bounds output difference quotients.
  -- Pass to the limit.
  have cmp t (ht : t ∈ S \ {c}) := h.compare (hr t ht.1) base
    (mul_nonneg (abs_nonneg (t-c)) hd)
    (fun e x hx => ((sec e).1 t ht x hx).of_le (Nat.sub_le ..)) i
  have scale t (ht : t ∈ S \ {c}) :
      |(t-c)⁻¹| * (C * (|t-c| * δ) * (M⁻¹ ^ i)^D) ≤ C * δ * (M⁻¹ ^ i)^D := by
    rw [abs_inv, mul_left_comm C, mul_assoc |t-c|,
      inv_mul_cancel_left₀ (abs_ne_zero.mpr (sub_ne_zero.mpr ht.2))]
  constructor
  · obtain ⟨g, hg, -⟩ := (h.plan.factor test.checks 0).slope
    have ht : Tendsto (slope (fun t => s.factor (s.level (f t) i)) c) (𝓝[S \ {c}] c) (𝓝 (g 0)) :=
      hg.tendsto_center
    refine ⟨_, le_of_tendsto ht.abs ?_, hasDerivWithinAt_iff_tendsto_slope.mpr ht⟩
    filter_upwards [mem] with t ht
    rw [slope_def_module, smul_eq_mul, abs_mul]
    exact (mul_le_mul_of_nonneg_left (cmp t ht).factor (abs_nonneg _)).trans (scale t ht)
  · intro G K entry hG run
    have fit := test.observe h.plan (h.secure base i) hG run
    let F t := ⇑(G (s.level (f t) i))
    let l := 𝓝[S \ {c}] c
    let v y := limUnder l (fun t => slope F c t y)
    have cv : CConvOn ↑(k-1 : ℕ) l K (slope F c) v := by
      intro x hx
      obtain ⟨g, hg, -⟩ := (fit x hx).slope
      change CConv _ l x (slope F c) g at hg
      exact hg.congr (.of_forall fun _ => rfl)
        (hg.eventually.mono fun _ h => h.tendsto_center.limUnder_eq)
    refine ⟨fun x hx => (fit x hx).conv true, v, cv, fun x hx => lower (cv x hx) ?_⟩
    filter_upwards [mem] with t ht
    exact (((cmp t ht).bound hG x hx).const_smul _).mono (scale t ht)

theorem through : Through s a M θ k D η C where
  safe ht i := (h.secure ht i).toSafe
  smooth {T} ht j hj hr i := by
    have raise (i) := h.plan.raise (h.secure ht i) (h.high.trans hj)
    have reg : FRegular (s.level T i) j := by
      induction i with
      | zero => exact hr
      | succ i ih => rw [Scheme.level_succ]; exact (raise i ih).2
    exact (raise i reg).1.toSafe
  error ht hd he i := by
    have hr : FRoot (m := m) nominal k η :=
      ⟨regular_nominal, fun e => (root_nominal h.tolerance.le).small e false⟩
    rw [← h.plan.level_nominal i]
    exact h.compare (ht.mono le_rfl he) hr hd (ht.mono (Nat.sub_le ..) le_rfl).small i
  varies := h.varies

end Orbit

end

/-- Finite-order through reproduction from analytic reproduction.
Only the threshold and cost constants need to change. -/
public theorem through (ha : KickApprox) (hd : 2 ≤ d) (hv : p.Valid) (haD : a ∈ p.doors)
    (hk : 2 ≤ k)
    (hready : s.Ready p.q M θ k D η C p.patch p.holes (a.model M) (a.band M)) :
    ∃ τ > 0, ∃ B > 0, Through s a M θ k D τ B := by
  obtain ⟨_, _, h⟩ := margin hv haD hk hready
  obtain ⟨_, _, o⟩ := h.orbit ha hd
  exact ⟨_, o.tolerance, _, o.cost, o.through⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.FinOrder
