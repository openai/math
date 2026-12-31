module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Drift
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CF.Rig
public import OAI.MathematicalPhysics.NewtonianGravity.Estimate

/-!
# The argument to a slot after a nominal prefix

§CF: for analysis of one slot's generating function (or for checking
a passage port), we use the exterior placement resulting from the prefix,
as well as the level position in the crossing. Beyond the normalized input,
this requires a small amount of information: a readout (the "key") from
the reduced comparison lift.

This description of the slot argument is used even for prediction and
locality. In the latter case the key is varied analytically *without*
needing to vary the underlying lift.

* The setup and estimates under local analytic tests. A test carries an
  auxiliary space X, a fixed center and an index filter; we speak of
  `Est` for an AEst at fixed scale, and `tube` for the corresponding
  near filter. In a test, the slot realization laws apply to `Query`
  arguments. To give one, we need an in-bounds normalized-base input
  (`Based`), a key which changes little (`Stays`), and a tiny field
  (`Based.probe_query`). This allows testing even at nonphysical fields
  as used in harmonic analysis.
* Slot Hamiltonians and prefix estimates. Actual nominal keys vary little
  in this sense (`Focus.stays`).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CF
open Filter Topology Asymptotics Two Final CE

variable {D : Dim} {A : CB.Alphabet D.d} {E : CB.Engine A} {k : Knobs}

open scoped FastCore

/-- Position in the level coordinates, K (contact data) and yaw. -/
abbrev Key (d : ℕ) := PC d × ℝ × ℝ

section
variable (b : NBScale D) (p : D.NB)

/-- Inputs for arbitrary field; energy set to give the prescribed normalized
coordinates. -/
def pre (ξ : D.Field) : D.Inputs :=
  (b.cf p).inputs b.idx ξ p.spin

def clock (w : Key D.d) : ℝ :=
  w.2.1 + b.j p * w.2.2

/-- Slot argument for arbitrary field. -/
def probe (ξ : D.Field) (w : Key D.d) : D.Args :=
  let θ := pre b p ξ
  (θ,
   θ.advance b.idx (b.base p) (clock b p w) w.2.2,
   (pairsPC _).symm w.1)

theorem pre_alpha (hp : b.Good p) (ξ : D.Field) :
    (pre b p ξ).α b.idx (b.base p) = b.raw p.alpha :=
  Prod.ext (hp.cf.j_inputs b.idx ξ hp.spin) rfl

theorem loc_probe (hp : b.Good p) {ξ : D.Field} {w : Key D.d}
    (h : (pre b p ξ).AdvanceOK b.idx (b.base p) (clock b p w)) :
    (probe b p ξ w).loc b.idx = (b.raw p.alpha, w.1) :=
  Prod.ext ((h.α_advance _).trans (pre_alpha b p hp ξ))
    ((pairsPC _).apply_symm_apply _)

/-- Actual field with δ interpolated to zero. -/
def field (t : ℝ) : D.Field :=
  (b.lam p, b.lam p • 1, (1 - t) * b.lam p)

/-- Slot argument when turning off interaction. -/
def visit (t : ℝ) (w : Key D.d) : D.Args :=
  probe b p (field b p t) w

end

/-- Family of row indices with a fixed center for local analytic testing. -/
structure Test (I : Rig E k) (ι X : Type) where
  l : Filter ι
  x : X
  row : ι → Tick.Row D
  tends : Tendsto row l I.l

variable {I : Rig E k} {ι κ X : Type}

/-! ## Using the slot specification -/

namespace Rig

abbrev toll (_I : Rig E k) (n : ℕ) (t : Lab.Tag E) : ℝ :=
  scaleL n ^ Lab.cost k t

abbrev radius (_I : Rig E k) (n : ℕ) (t : Lab.Tag E) : ℝ :=
  scaleL n ^ (-Lab.cost k t)

/-- Uniform admission into the analysis domains of the slots. -/
structure Admits (I : Rig E k) (fwd : Bool) (l : Filter ι)
    (n : ι → ℕ) (tag : ι → Lab.Tag E) (a : ι → D.Args) : Prop where
  tends : Tendsto n l atTop
  valid : ∃ K, Dim.Bounded I.setup.idx K ∧
    ∀ᶠ i in l, Slot.Valid I.setup.idx K (I.radius (n i) (tag i))
      (I.lab.move fwd (tag i) (n i)) (a i)

theorem good_slots (I : Rig E k) (fwd : Bool)
    {K} (hK : Dim.Bounded I.setup.idx K) :
    ∀ᶠ n in atTop, ∀ t : Lab.Tag E, Slot.Good I.setup.idx K (I.radius n t) (I.toll n t)
      (I.phys.W n) (I.phys.W n) (I.lab.move fwd t n) (I.phys.realize fwd t n) :=
  eventually_all.mpr fun t => (I.installed.slot fwd t).good hK

namespace Admits

variable {fwd : Bool} {l : Filter ι} {n : ι → ℕ} {tag : ι → Lab.Tag E}
  {a b : ι → D.Args}

theorem reindex (h : I.Admits fwd l n tag a) {v : Filter κ} {ρ : κ → ι}
    (hρ : Tendsto ρ v l) : I.Admits fwd v (n ∘ ρ) (tag ∘ ρ) (a ∘ ρ) := by
  obtain ⟨K, hK, h'⟩ := h.valid
  exact ⟨h.tends.comp hρ, K, hK, hρ.eventually h'⟩

theorem point (h : I.Admits fwd l n tag a) :
    ∀ᶠ i in l, Slot.At I.setup.idx (I.toll (n i) (tag i))
      (I.phys.W (n i)) (I.phys.W (n i))
      (I.lab.move fwd (tag i) (n i))
      (I.phys.realize fwd (tag i) (n i)) (a i) := by
  obtain ⟨K, hK, h'⟩ := h.valid
  exact ((h.tends.eventually (I.good_slots fwd hK)).and h').mono
    fun _ h => (h.1 _).point h.2

theorem equivariant (ha : I.Admits fwd l n tag a) (hb : I.Admits fwd l n tag b) :
    ∀ᶠ i in l, ∀ g : D.Symmetry, g.vargs (a i) = b i →
      let r := I.phys.realize fwd (tag i) (n i)
      r.F (b i) = g.vbox (r.F (a i)) ∧ r.G (b i) = g.action * r.G (a i) := by
  obtain ⟨A', hA, ha'⟩ := ha.valid
  obtain ⟨B', hB, hb'⟩ := hb.valid
  have hu : Dim.Bounded I.setup.idx (A' ∪ B') :=
    ⟨hA.compact.union hB.compact, fun p hp => Or.elim hp (hA.good p) (hB.good p)⟩
  filter_upwards [ha', hb', ha.tends.eventually (I.good_slots fwd hu)] with i a' b' h g e
  rw [← e] at b' ⊢
  exact (h _).equivariant g { a' with env := Or.inl a'.env } { b' with env := Or.inr b'.env }

end Admits
end Rig

theorem little_vary {t : Type} [Finite t] {l : Filter ι}
    (f g : t → ι → ℝ) (a : ι → t)
    (h : ∀ j, f j =o[l] g j) :
    (fun i => f (a i) i) =o[l] (fun i => g (a i) i) :=
  isLittleO_iff.mpr fun _ hc =>
    (eventually_all.mpr fun j => (h j).bound hc).mono fun i h => h (a i)

theorem cost_eq (t : Lab.Tag E) :
    Lab.cost k t = if t = Lab.special E then k.lo 30500 else k.lo 40000 := by
  cases t with
  | inl a => rfl
  | inr c => simp [Lab.cost, Lab.special, Lab.loss, Lab.para, Lab.compact]

/-! ## Analytic tests -/

namespace Test

variable (T : Test I ι X)

abbrev n (i : ι) := (T.row i).1

abbrev b (i : ι) := I.nb (T.row i)

abbrev W (q : ℝ) (i : ι) := scaleL (T.n i) ^ q

abbrev w (q : ℝ) (i : ι) := k.X (T.n i) ^ q

abbrev room (tag : ι → Lab.Tag E) (i : ι) :=
  T.W (-2 * Lab.cost k (tag i)) i

theorem n_top : Tendsto T.n T.l atTop := I.n_top.comp T.tends

theorem large : Tendsto (fun i => scaleL (T.n i)) T.l atTop := I.large.comp T.tends

theorem room_lower (tag : ι → Lab.Tag E) :
    T.w (-0.003) =O[T.l] T.room tag := by
  have := I.strong
  refine (little_vary (fun _ => T.w _) (fun t => T.W (-2 * Lab.cost k t)) tag
    (fun t => ?_)).isBigO
  rw [cost_eq]
  split <;> rates T.large

abbrev radius (tag : ι → Lab.Tag E) (i : ι) := I.radius (T.n i) (tag i)

theorem room_little (tag : ι → Lab.Tag E) :
    T.room tag =o[T.l] T.radius tag := by
  have := I.strong
  refine little_vary (fun t => T.W (-2 * Lab.cost k t))
    (fun t => T.W (-Lab.cost k t)) tag (fun t => ?_)
  rw [cost_eq]; split <;> rates T.large

theorem room_upper (tag : ι → Lab.Tag E) :
    T.room tag =O[T.l] (1 : ι → ℝ) := by
  have := I.strong
  refine (little_vary (fun t => T.W (-2 * Lab.cost k t))
    (fun _ => 1) tag (fun t => ?_)).isBigO
  rw [cost_eq]; split <;> rates T.large

theorem radius_pos (tag : ι → Lab.Tag E) :
    ∀ᶠ i in T.l, 0 < T.radius tag i :=
  (T.large.eventually (eventually_gt_atTop _)).mono fun _ h => Real.rpow_pos_of_pos h _

variable [NormedAddCommGroup X]

abbrev tube := near T.l (fun _ => T.x) 1

theorem fst : Tendsto Prod.fst T.tube T.l := tendsto_fst_near

theorem center : Tendsto (fun i => (i, T.x)) T.l T.tube :=
  tendsto_center_near (.of_forall fun _ => zero_lt_one)

variable [NormedSpace ℝ X]

abbrev Est {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (q : ι → ℝ) (f : ι → X → Y) :=
  AEst T.l (fun _ => T.x) 1 f q

section
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {q q' : ι → ℝ} {f : ι → X → Y}

theorem est_const (c : Y) : T.Est 1 (fun _ _ => c) :=
  AEst.const (.of_forall fun _ => zero_lt_one) (tendsto_const_nhds.isBigO_one ℝ)

theorem small (h : T.Est q f) (hq : Tendsto q T.l (𝓝 0)) :
    Tendsto (fun z => f z.1 z.2) T.tube (𝓝 0) :=
  h.near.isBigO.trans_tendsto (hq.comp T.fst)

theorem lt (h : T.Est q f) (hq : q =o[T.l] q') (hp : ∀ᶠ i in T.l, 0 < q' i) :
    ∀ᶠ z in T.tube, ‖f z.1 z.2‖ < q' z.1 := by
  have hh := (h.near.isBigO.trans_isLittleO (hq.comp_tendsto T.fst)).bound
    (show (0 : ℝ) < 1 / 2 by norm_num)
  filter_upwards [hh, T.fst.eventually hp] with z hz hp
  exact hz.trans_lt (by rw [Function.comp_apply, Real.norm_of_nonneg hp.le]
                        exact mul_lt_of_lt_one_left hp (by norm_num))

theorem on_lands {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {g : Y → Z} {s : Set Y} (hf : T.Est 1 f)
    (hl : Lands (fun z => f z.1 z.2) T.tube s) (hg : ∀ y ∈ s, AnalyticAt ℝ g y) :
    T.Est 1 (fun i x => g (f i x)) := by
  exact ((hl.comp T.center).aEst hg).comp_mov hf.mov

end

/-- Normalized-base input. Remains near a compact set of centers. -/
structure Based (p : ι → X → D.NB) : Prop where
  est : T.Est 1 p
  lands : Lands (fun i => p i T.x) T.l D.nbDom

/-- Key changes little from the specified value, which itself may grow slowly. -/
structure Slim (q : ι → ℝ) (v : ι → X → Key D.d) (v₀ : ι → Key D.d) : Prop where
  base : v₀ =O[T.l] T.w 0.0001
  delta : T.Est q (fun i x => v i x - v₀ i)

/-- Variation within available room about a key for the slot domain. -/
def Stays (fwd : Bool) (tag : ι → Lab.Tag E) (v : ι → X → Key D.d) : Prop :=
  ∃ v₀, T.Slim (T.room tag) v v₀ ∧
    ∀ᶠ i in T.l, ((T.b i).center, (v₀ i).1) ∈ I.lab.domain fwd (T.n i) (tag i)

/-- Test within the available slot estimate widths. -/
structure Query (fwd : Bool) (tag : ι → Lab.Tag E) (a : ι → X → D.Args) : Prop where
  admits : I.Admits fwd T.tube (T.n ∘ Prod.fst) (tag ∘ Prod.fst) (Function.uncurry a)
  env : T.Est 1 (fun i x => ((a i x).1, (a i x).2.1))
  field : T.Est (fun i => I.radius (T.n i) (tag i)) (fun i x => (a i x).1.1)
  loc : AMov T.l (fun _ => T.x) 1 (fun i x => (a i x).loc I.setup.idx)
    (fun i => I.radius (T.n i) (tag i))

variable {T} {fwd : Bool} {tag : ι → Lab.Tag E} {a : ι → X → D.Args}

private theorem Query.applies (h : T.Query fwd tag a)
    (u : Ultrafilter ι) (hu : (u : Filter ι) ≤ T.l) :
    ∃ K, Dim.Bounded I.setup.idx K ∧ ∃ t : Lab.Tag E,
      (∀ᶠ i in (u : Filter ι), tag i = t) ∧
      Slot.Test (Lab.cost k t) I.setup.idx K (I.lab.move fwd t)
        u T.n (fun _ => T.x) 1 a := by
  obtain ⟨K, hK, hv⟩ := h.admits.valid
  obtain ⟨t, ht⟩ := (Ultrafilter.eventually_exists_iff
    (f := u) (P := fun t i => tag i = t)).mp (.of_forall fun _ => ⟨_, rfl⟩)
  have hw : T.radius tag =ᶠ[(u : Filter ι)] T.W (-Lab.cost k t) :=
    ht.mono fun i he => by change I.radius _ (tag i) = _; rw [he]
  refine ⟨K, hK, t, ht, T.n_top.mono_left hu, ?_, h.env.filter_mono hu,
    (h.field.filter_mono hu).mono hw.isBigO, (h.loc.filter_mono hu).mono hw.isBigO⟩
  filter_upwards [ht, (T.center.mono_left hu).eventually hv] with i he hi
  subst t
  exact hi

theorem Query.G_est [CompleteSpace X] (h : T.Query fwd tag a) :
    T.Est (T.w 0.0001) (fun i x => (I.phys.realize fwd (tag i) (T.n i)).G (a i x)) := by
  refine AEst.ultra fun u hu => ?_
  obtain ⟨K, hK, t, ht, hq⟩ := h.applies u hu
  refine (((I.installed.slot fwd t).est hK hq).2.mono ?_).congr ?_
  · have := I.strong
    rw [cost_eq]
    split <;> rates (T.large.mono_left hu)
  · filter_upwards [tendsto_fst_near.eventually ht] with z hz
    rw [hz]

theorem Query.emb [CompleteSpace X] (h : T.Query fwd tag a)
    (hp : ∀ᶠ i in T.l, ∀ x, (a i x).1 =
      D.physical (T.n i) (a i x).1.w (a i x).1.e) :
    T.Est (T.W 2) (fun i x => (I.phys.W (T.n i)).emb (a i x)) := by
  refine AEst.ultra fun u hu => ?_
  obtain ⟨K, hK, t, _, hq⟩ := h.applies u hu
  refine ((I.installed.slot fwd t).emb hK hq (hp.filter_mono hu)).mono ?_
  have := I.strong
  rw [cost_eq]
  split <;> rates (T.large.mono_left hu)

/-! ## Raw parameter estimates -/

section
variable (T) {d : ι → X → Alpha}

theorem raw_delta (h : T.Est 1 d) :
    T.Est (T.w (-1.001)) (fun i x => (T.b i).raw (d i x) - (T.b i).center) := by
  have := I.strong
  simp only [NBScale.raw, add_sub_cancel_left]
  exact AEst.prodMk
    (((est_index (T.w (-1.001))).mul h.fst).mono (by rates T.large))
    (((est_index (T.w (-1.00101))).smul h.snd).mono (by rates T.large))

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem center_limit :
    Tendsto (fun i => (T.b i).center) T.l (𝓝 I.lab.ref) :=
  I.center_tendsto.comp T.tends

theorem raw_est (h : T.Est 1 d) :
    T.Est 1 (fun i x => (T.b i).raw (d i x)) := by
  have := I.strong
  exact (AEst.const (.of_forall fun _ => zero_lt_one) (T.center_limit.isBigO_one ℝ)).sub_in
    ((T.raw_delta h).mono (by rates T.large))

theorem raw_limit (h : T.Est 1 d) :
    Tendsto (fun z => (T.b z.1).raw (d z.1 z.2)) T.tube (𝓝 I.lab.ref) := by
  have := I.strong
  simpa only [Function.comp_def, sub_add_cancel, zero_add] using
    (T.small (T.raw_delta h) (by rates T.large)).add (T.center_limit.comp T.fst)

end

variable {p : ι → X → D.NB} {ξ : ι → X → D.Field} {t : ι → X → ℝ}
  {v : ι → X → Key D.d} {v₀ : ι → Key D.d}

theorem Based.alpha (hp : T.Based p) :
    T.Est 1 (fun i x => (p i x).alpha) := hp.est.fst.snd.fst

theorem Based.tube (hp : T.Based p) :
    Lands (fun z => p z.1 z.2) T.tube D.nbDom := by
  refine (hp.lands.comp T.fst).congr_dist ?_
  simp only [dist_eq_norm_sub']
  simpa only [norm_zero] using!
    (hp.est.littleO.tendsto_zero_of_tendsto tendsto_const_nhds).norm

theorem Based.spin_lands (hp : T.Based p) :
    Lands (fun z => (p z.1 z.2).spin) T.tube {s | s ≠ 0} :=
  hp.tube.map (fun _ _ => continuous_snd.continuousAt)
    (fun _ h => Dim.NB.Mem.spin h)

theorem Based.cf_lands (hp : T.Based p) :
    Lands (fun z => (T.b z.1).cf (p z.1 z.2)) T.tube {c | c.Good} := by
  intro u hu
  obtain ⟨p₀, (h₀ : p₀.Mem), ht⟩ := hp.tube u hu
  have h := T.raw_limit hp.alpha
  refine ⟨(I.lab.ref, p₀.data.2), ?_,
    (h.mono_left hu).prodMk_nhds ht.fst_nhds.snd_nhds.snd_nhds⟩
  refine ⟨h₀.data, I.good.j_pos, ?_⟩
  change Dim.Weights.mu (D := D) (I.lab.ref.2, p₀.beta) |>.Pos
  rw [I.installed.mass]
  exact I.setup.pos.mu

theorem Based.good (hp : T.Based p) :
    ∀ᶠ z in T.tube, (T.b z.1).Good (p z.1 z.2) := by
  filter_upwards [hp.cf_lands.eventually (fun _ => (Dim.CF.isOpen_good D).eventually_mem),
    hp.spin_lands.eventually (fun _ => isOpen_ne.eventually_mem)] with _ hc hs using ⟨hc, hs⟩

theorem Based.cf_est (hp : T.Based p) :
    T.Est 1 (fun i x => (T.b i).cf (p i x)) :=
  (T.raw_est hp.alpha).prodMk hp.est.fst.snd.snd

theorem Based.lam (hp : T.Based p) :
    T.Est (T.w (-10)) (fun i x => (T.b i).lam (p i x)) := by
  have := I.strong
  exact ((est_index (T.w (-10))).mul hp.est.fst.fst).mono (by rates T.large)

theorem Based.field_est (hp : T.Based p) (ht : T.Est (T.w 0.001) t) :
    T.Est (T.w (-9)) (fun i x => field (T.b i) (p i x) (t i x)) := by
  have := I.strong
  exact AEst.prodMk (hp.lam.mono (by rates T.large)) <|
    ((hp.lam.smul (T.est_const (1 : V D.d →L[ℝ] V D.d))).mono
      (by rates T.large)).prodMk
    (((((T.est_const (1 : ℝ)).mono (by rates T.large)).sub ht).mul hp.lam).mono
      (by rates T.large))

theorem Slim.est (hv : T.Slim 1 v v₀) :
    T.Est (T.w 0.0001) v := by
  have := I.strong
  exact (AEst.const (.of_forall fun _ => zero_lt_one) hv.base).sub_in
    (hv.delta.mono (by rates T.large))

theorem Slim.mono {q q' : ι → ℝ} (hv : T.Slim q v v₀)
    (h : q =O[T.l] q') : T.Slim q' v v₀ := ⟨hv.base, hv.delta.mono h⟩

theorem Slim.mov {q : ι → ℝ} (hv : T.Slim q v v₀) :
    AMov T.l (fun _ => T.x) 1 v q := by
  exact (AMov.const (.of_forall fun _ => zero_lt_one) v₀).sub_in hv.delta

/-! ## Getting a valid query -/

/-- Analytic base and input data remaining in a compact environment. -/
abbrev Ambient (T : Test I ι X) (θ : ι → X → D.Inputs)
    (f : ι → X → D.Base) : Prop :=
  Dim.Ambient I.setup.idx T.l (fun _ => T.x) 1 (fun i x => (θ i x, f i x))

theorem Based.ambient (hp : T.Based p) (hξ : T.Est (T.w (-0.005)) ξ) :
    T.Ambient (fun i x => pre (T.b i) (p i x) (ξ i x))
      (fun i x => (T.b i).base (p i x)) := by
  have := I.strong
  let S := {c : D.CF | c.Good} ×ˢ (Set.univ : Set D.Field) ×ˢ {s : Spinor D.d | s ≠ 0}
  let f (x : D.CF × D.Field × Spinor D.d) :=
    (x.1.inputs I.setup.idx x.2.1 x.2.2, x.1.base I.setup.idx x.2.2)
  have hf (x) (hx : x ∈ S) : AnalyticAt ℝ f x := by
    have hc : x.1.Good := hx.1
    have hp : AnalyticAt ℝ (fun z : D.CF × D.Field × Spinor D.d => (z.1, z.2.2)) x :=
      (analyticAt_fst.prod (analyticAt_snd.comp (analyticAt_snd (p := x) (𝕜 := ℝ))) :)
    obtain ⟨ha, _⟩ := hc.ncAt_inputs I.setup.idx x.2.1 hx.2.2
    obtain ⟨hb, _⟩ := hc.ncAt_base I.setup.idx hx.2.2
    exact (ha.prod
      (hb.comp
        (f := fun z : D.CF × D.Field × Spinor D.d => (z.1, z.2.2)) (x := x) hp) :)
  have hl := hp.cf_lands.prodMk <|
    (Lands.of_tendsto (T.small hξ (by rates T.large)) (Set.mem_univ _)).prodMk hp.spin_lands
  refine ⟨(T.on_lands (hp.cf_est.prodMk ((hξ.mono (by rates T.large)).prodMk hp.est.snd))
    hl hf :), ?_⟩
  have hm : Set.MapsTo f S {p | p.1.Good I.setup.idx p.2} :=
    fun _ h => Dim.CF.Good.good_inputs h.1 _ _ h.2.2
  exact ((hl.comp T.center).map (fun x hx => (hf x hx).continuousAt) hm :)

theorem Based.probe_ambient (hp : T.Based p) (hξ : T.Est (T.w (-0.005)) ξ)
    (hv : T.Slim 1 v v₀) :
    (∀ᶠ z in T.tube,
      let b := T.b z.1
      let y := p z.1 z.2
      (pre b y (ξ z.1 z.2)).AdvanceOK I.setup.idx (b.base y)
        (clock b y (v z.1 z.2))) ∧
    T.Ambient (fun i x => pre (T.b i) (p i x) (ξ i x))
      (fun i x => (probe (T.b i) (p i x) (ξ i x) (v i x)).2.1) := by
  have := I.strong
  have hc : T.Est (T.w 0.0001) (fun i x => clock (T.b i) (p i x) (v i x)) :=
    hv.est.snd.fst.add ((hp.cf_est.fst.fst.mul hv.est.snd.snd).mono (by rates T.large))
  exact ⟨(hp.ambient hξ).ok (hξ.fst.mul hc) (by rates T.large),
    (hp.ambient hξ).advance (hξ.fst.mul hc) (by rates T.large) hv.mov.snd.snd⟩

theorem Based.advance (hp : T.Based p) (hξ : T.Est (T.w (-0.005)) ξ)
    (hv : T.Slim 1 v v₀) :
    ∀ᶠ z in T.tube,
      let b := T.b z.1
      let y := p z.1 z.2
      (pre b y (ξ z.1 z.2)).AdvanceOK I.setup.idx (b.base y)
        (clock b y (v z.1 z.2)) := (hp.probe_ambient hξ hv).1

private theorem make_query {z : ι → Loc D.d}
    (ha : T.Ambient (fun i x => (a i x).1) (fun i x => (a i x).2.1))
    (hf : T.Est (T.room tag) (fun i x => (a i x).1.1))
    (hz : ∀ᶠ i in T.l, z i ∈ I.lab.domain fwd (T.n i) (tag i))
    (hl : T.Est (T.room tag) (fun i x => (a i x).loc I.setup.idx - z i)) :
    T.Query fwd tag a := by
  have r := T.room_little tag
  have p := T.radius_pos tag
  refine ⟨⟨T.n_top.comp T.fst, ?_⟩, ha.est, hf.mono r.isBigO, ?_⟩
  · obtain ⟨K, hK, hv⟩ := ha.stays
    refine ⟨K, hK, ?_⟩
    filter_upwards [hv, T.lt hf r p, T.fst.eventually hz, T.lt hl r p] with x hv hf hz hl
    exact ⟨hv, hf.le, Metric.mem_thickening_iff.mpr ⟨_, hz, by rw [dist_eq_norm_sub]; exact hl⟩⟩
  · exact (AMov.const (.of_forall fun _ => zero_lt_one) z).sub_in (hl.mono r.isBigO)

theorem Based.probe_query (hp : T.Based p) (hξ : T.Est (T.w (-0.005)) ξ)
    (hv : T.Stays fwd tag v) :
    T.Query fwd tag (fun i x => probe (T.b i) (p i x) (ξ i x) (v i x)) := by
  have := I.strong
  obtain ⟨v₀, hv, hd⟩ := hv
  obtain ⟨had, ha⟩ := hp.probe_ambient hξ (hv.mono (T.room_upper _))
  have r := T.room_lower tag
  refine make_query ha (hξ.mono (IsBigO.trans (by rates T.large) r)) hd ?_
  refine (((T.raw_delta hp.alpha).mono (IsBigO.trans (by rates T.large) r)).prodMk
    hv.delta.fst).congr ?_
  filter_upwards [hp.good, had] with z hp had
  change (probe ..).loc (T.b z.1).idx - _ = _
  rw [loc_probe _ _ hp had]
  rfl

theorem Based.visit_query (hp : T.Based p) (ht : T.Est (T.w 0.001) t)
    (hv : T.Stays fwd tag v) :
    T.Query fwd tag (fun i x => visit (T.b i) (p i x) (t i x) (v i x)) := by
  have := I.strong
  exact hp.probe_query ((hp.field_est ht).mono (by rates T.large)) hv

end Test
end OAI.MathematicalPhysics.NewtonianGravity.Three.CF

/-!
## Slot Hamiltonians and prefix estimates

§CF. The Hamiltonian turning off interaction at a slot, pulled back
over the nominal prefix. We evaluate this pullback via a "key",
the reduced readout of the prefix, which varies little over the normalized
placements. We check this under general local tests.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CF
open Filter Mask NC Two Final Cal

variable {D : Dim} {A : CB.Alphabet D.d} {E : CB.Engine A} {k : Knobs}

open Topology Asymptotics CE
open scoped FastCore

namespace Rig

variable (I : Rig E k)

/-- Reference reduced input in level units. -/
def origin (i : Tick.Row D) : Loc D.d :=
  ((I.nb i).center, 0)

/-- Reduced input. -/
def level (i : Tick.Row D) (a : Alpha) (z : D.Z) : Loc D.d :=
  ((I.nb i).raw a, k.h i.1 • pairsPC _ z)

/-- Correction from changing primitives. -/
def fixKey (i : Tick.Row D) (x : Loc D.d) : Key D.d :=
  (0, I.lab.s i.1 x.1 * pau x.2, -fderiv ℝ (I.lab.s i.1) x.1 ej * pau x.2)

/-- Key as a function on level coordinates. -/
def readKey (i : Tick.Row D) (m : Arr D.d) (x : Loc D.d) : Key D.d :=
  I.fixKey i x + readout (I.lab.g i.1) m x

/-- Key in normalized coordinates. -/
def key (i : Tick.Row D) (m : Arr D.d) (a : Alpha) (z : D.Z) : Key D.d :=
  I.readKey i m (I.level i a z)

/-- Reference readout. -/
def seat (i : Tick.Row D) (m : Arr D.d) : Key D.d :=
  readout (I.lab.g i.1) m (I.origin i)

/-! ### Slot Hamiltonians -/

/-- Time-dependent Hamiltonian at a given key and tag, not in slow time. -/
def body (i : Tick.Row D) (tag : Lab.Tag E) (p : D.NB) (t : ℝ) (v : Key D.d) : ℝ :=
  (I.nb i).lam p * (I.realized i tag).G (visit (I.nb i) p t v)

def len (x : Call D) : ℕ :=
  max 1 (I.book x.1).len

/-- Calls augmented by a slot index, with zero the last in time. -/
abbrev Step := (x : Call D) × Fin (I.len x)

abbrev steps := widenFin I.calls I.len

abbrev Ms : Model D I.steps :=
  I.Mc.reindex tendsto_widen_fst

/-- Forward index. -/
def index (s : I.Step) : ℕ :=
  I.len s.1 - (s.2.val + 1)

def tag (s : I.Step) : Lab.Tag E :=
  (I.trail s.1).tag (I.index s)

def before (s : I.Step) : Arr D.d :=
  (I.trail s.1).loc (I.index s)

/-- Slot drives, pulled back through the supplied nominal prefixes. -/
def slot : Drive D I.Step where
  h s y :=
    I.body s.1.1 (I.tag s) y.2.1 (y.1 / τ I.Ms s)
      (I.key s.1.1 (I.before s) y.2.1.alpha y.2.2)

/-- Total number of drives (slot drives and the comparison). -/
def count (s : I.Step) : ℝ :=
  I.N s.1.1

def extreme (s : I.Step) : ℝ :=
  if I.index s = (I.book s.1.1).long then I.count s else 0

abbrev SlotGood : Prop :=
  I.slot.Good I.Ms I.count 0 I.extreme

/-! ### Nominal prefixes -/

def Controls (i : Tick.Row D) (m : Arr D.d) : Prop :=
  Controlled (I.lab.g i.1) m id (I.origin i) (Tick.radius k i.1) (scaleL i.1 ^ k.tiny)

def Carries (i : Tick.Row D) (fwd : Bool) (t : Lab.Tag E) (m : Arr D.d) : Prop :=
  I.Controls i m ∧ ((I.nb i).center, (I.seat i m).1) ∈ I.lab.domain fwd i.1 t

abbrev cmd (x : Call D) := (I.code x.1).emit x.2

abbrev startArr (x : Call D) := (I.ticks x.1).start x.2

abbrev endArr (x : Call D) := (I.ticks x.1).arrival ((I.code x.1).step x.2)

abbrev TrailGood (x : Call D) :=
  Tick.One (I.book x.1) k (scaleL x.1.1) (I.lab.track true x.1.1)
    (I.nb x.1).center (k.h x.1.1) (Lab.special E) (I.trail x) ((I.ticks x.1).value x.2)
    (Tick.command I.lab k x.1.1 (I.cmd x)) (I.startArr x) (I.endArr x)

theorem calls_row : Tendsto Prod.fst I.calls I.l := calls_fst

theorem trail_good : ∀ᶠ x in I.calls, I.TrailGood x :=
  ((I.calls_row.eventually I.sound).and calls_valid).mono fun x h => h.1.tick x.2 h.2

theorem readKey_origin (i) (m : Arr D.d) :
    I.readKey i m (I.origin i) = I.seat i m := by
  simp [readKey, fixKey, origin, seat, pau_zero]

theorem len_eq : ∀ᶠ x in I.calls, I.len x = (I.book x.1).len :=
  (I.calls_row.eventually I.sound).mono fun _ h =>
    max_eq_right (Nat.zero_le _ |>.trans_lt h.book.long_lt)

theorem index_lt (s : I.Step) : I.index s < I.len s.1 :=
  Nat.sub_lt (Nat.zero_le _ |>.trans_lt s.2.isLt) (Nat.succ_pos _)

theorem steps_fst : Tendsto Sigma.fst I.steps I.calls := tendsto_widen_fst

theorem steps_row : Tendsto (fun s => s.1.1) I.steps I.l := I.calls_row.comp I.steps_fst

theorem step_good : ∀ᶠ s in I.steps, I.TrailGood s.1 ∧ I.index s < (I.trail s.1).len :=
  (I.steps_fst.eventually (I.trail_good.and I.len_eq)).mono fun s h =>
    ⟨h.1, by rw [h.1.length, ← h.2]; exact I.index_lt s⟩

theorem carries : ∀ᶠ s in I.steps, I.Carries s.1.1 true (I.tag s) (I.before s) := by
  filter_upwards [I.step_good] with s h
  exact ⟨h.1.on.control _ h.2.le, (h.1.on.step _ h.2).reaches (I.origin s.1.1)
    (Metric.mem_ball_self (Real.rpow_pos_of_pos (scaleL.pos _) _))⟩

theorem special : ∀ᶠ s in I.steps,
    I.tag s = Lab.special E ↔ I.index s = (I.book s.1.1).long :=
  I.step_good.mono fun _ h => h.1.long_tag _ h.2

theorem long_close : ∀ᶠ s in I.steps, I.tag s = Lab.special E →
    dist (I.seat s.1.1 (I.before s)) (I.book s.1.1).longRead ≤
      scaleL s.1.1.1 ^ (-0.0005 * k.A) := by
  filter_upwards [I.step_good, I.special] with s h e h'
  unfold before
  rw [e.mp h']
  exact h.1.long_close

theorem count_big :
    I.count =O[I.steps] (fun s => scaleL s.1.1.1 ^ k.lo 31400) := by
  let w := fun s : I.Step => scaleL s.1.1.1 ^ k.lo 31400
  have : I.count =O[I.steps] (fun s => w s + w s) := by
    refine big_of_le ((I.steps_row.eventually I.sound).mono fun s h => ?_)
    rw [count, Rig.N, Nat.cast_add, Nat.cast_one]
    exact ⟨by positivity, add_le_add h.book.short
      (Real.one_le_rpow (one_le_pow₀ one_le_two) (k.lo_pos _).le)⟩
  exact this.trans ((isBigO_refl ..).add (isBigO_refl ..))

end Rig

namespace Test

variable {I : Rig E k} {ι X : Type} (T : Test I ι X)

/-! ### Estimates in level coordinates -/

abbrev origin (i : ι) := I.origin (T.row i)

abbrev range (i : ι) := Tick.radius k (T.n i)

theorem range_pos : ∀ᶠ i in T.l, 0 < T.range i :=
  .of_forall fun _ => Real.rpow_pos_of_pos (scaleL.pos _) _

abbrev Lev {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (q : ι → ℝ) (f : ι → Loc D.d → Y) :=
  AEst T.l T.origin T.range f q

theorem from_bound {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {q : ι → ℝ} {f : ι → Loc D.d → Y}
    (h : ∀ᶠ i in T.l, ABound (T.range i) (f i) (T.origin i) (q i)) :
    T.Lev q f :=
  .of_bound T.range_pos one_pos (isBigO_refl ..)
    (h.mono fun _ h => by rw [one_mul]; exact h)

theorem fixKey_lev : T.Lev (T.w (-1)) (fun i => I.fixKey (T.row i)) := by
  have := I.strong
  have hm := (AMov.id (x := T.origin) T.range_pos).fst.mono
    (show T.range =O[T.l] (1 : ι → ℝ) from by rates T.large)
  have hs : AEst T.l (fun i => (T.origin i).1) 1 (fun i => I.lab.s (T.n i)) 1 :=
    (((I.scale_est I.center_tendsto).mono (v := 1)
      (by rates I.large [I.depth_wt])).reindex T.tends :)
  have hs₁ := hs.comp_mov (f := fun _ => Prod.fst) hm
  have hs₂ := hs.fderiv.comp_mov (f := fun _ => Prod.fst) hm
  have hj : T.Lev 1 (fun _ _ => ej) :=
    AEst.const T.range_pos (tendsto_const_nhds.isBigO_one ℝ)
  have hf : T.Lev T.range (fun _ x => x.2) := by
    simpa only [origin, Rig.origin, Prod.snd_sub, sub_zero] using!
      (AEst.sub_center (x := T.origin) T.range_pos).snd
  have hu : T.Lev 1 (fun _ _ => (1 / 2 : ℝ)) :=
    AEst.const T.range_pos (tendsto_const_nhds.isBigO_one ℝ)
  have hp : T.Lev (T.w (-1)) (fun _ x => pau x.2) :=
    (hu.mul (AEst.bilin (Prim.bil 0) hf hf)).mono (by rates T.large)
  exact (AEst.zero T.range_pos).prodMk
    (((hs₁.mul hp).mono (by rates T.large)).prodMk
      (((hs₂.clm_apply hj).neg.mul hp).mono (by rates T.large)))

theorem read_lev {m : ι → Arr D.d}
    (hc : ∀ᶠ i in T.l, I.Controls (T.row i) (m i)) :
    T.Lev (T.W k.tiny) (fun i => readout (I.lab.g (T.n i)) (m i)) :=
  T.from_bound (hc.mono fun _ h => h.bound)

theorem readKey_lev {m : ι → Arr D.d}
    (hc : ∀ᶠ i in T.l, I.Controls (T.row i) (m i)) :
    T.Lev (T.W k.tiny) (fun i => I.readKey (T.row i) (m i)) := by
  have := I.strong
  exact (T.fixKey_lev.mono (by rates T.large)).add (T.read_lev hc)

variable [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Within even the enlarged range of offsets. -/
structure Focus (a : ι → X → Alpha) (z : ι → X → D.Z) : Prop where
  alpha : T.Est 1 a
  offset : T.Est (T.w 0.04) z

abbrev level (a : ι → X → Alpha) (z : ι → X → D.Z) (i : ι) (x : X) :=
  I.level (T.row i) (a i x) (z i x)

abbrev slack := T.W (-0.96 * k.A)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem slack_little : T.slack =o[T.l] T.range := by
  have := I.strong
  rates T.large

variable {T}
  {fwd : Bool} {tag : ι → Lab.Tag E} {m : ι → Arr D.d}
  {a : ι → X → Alpha} {z : ι → X → D.Z}

theorem Focus.delta (h : T.Focus a z) :
    T.Est (T.W (-0.96 * k.A))
      (fun i x => I.level (T.row i) (a i x) (z i x) - I.origin (T.row i)) := by
  have := I.strong
  simp only [Rig.level, Rig.origin, Prod.mk_sub_mk, sub_zero]
  have hw : T.Est (T.w 0.04) (fun i x => pairsPC _ (z i x)) :=
    (h.offset.clm (pairsPC D.d).toContinuousLinearEquiv.toContinuousLinearMap :)
  exact ((T.raw_delta h.alpha).mono (by rates T.large)).prodMk
    (((est_index (fun i => k.h (T.n i))).smul hw).mono (by rates T.large))

theorem Focus.mem (h : T.Focus a z) :
    ∀ᶠ y in T.tube, I.level (T.row y.1) (a y.1 y.2) (z y.1 y.2) ∈
      Metric.ball (I.origin (T.row y.1)) (Tick.radius k (T.n y.1)) := by
  simpa only [Metric.mem_ball, dist_eq_norm_sub] using!
    T.lt h.delta T.slack_little T.range_pos

theorem Focus.center (h : T.Focus a z) :
    (fun i => T.level a z i T.x - T.origin i) =o[T.l] T.range :=
  h.delta.isBigO.trans_isLittleO T.slack_little

theorem Focus.mov (h : T.Focus a z) :
    AMov T.l (fun _ => T.x) 1 (T.level a z) T.range := by
  exact (AMov.const (.of_forall fun _ => zero_lt_one) T.origin).sub_in
    (h.delta.mono T.slack_little.isBigO)

theorem Focus.comp {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {q : ι → ℝ} {f : ι → Loc D.d → Y} (h : T.Focus a z) (hf : T.Lev q f) :
    T.Est q (fun i x => f i (T.level a z i x)) :=
  (hf.move h.center).comp_mov h.mov

theorem Focus.correction (h : T.Focus a z) :
    T.Est (T.w (-1)) (fun i x =>
      I.fixKey (T.row i) (I.level (T.row i) (a i x) (z i x))) := h.comp T.fixKey_lev

theorem Focus.slim (h : T.Focus a z)
    (hc : ∀ᶠ i in T.l, I.Controls (T.row i) (m i)) :
    T.Slim (T.w (-0.003))
      (fun i x => I.key (T.row i) (m i) (a i x) (z i x))
      (fun i => I.seat (T.row i) (m i)) := by
  have := I.strong
  refine ⟨(T.read_lev hc).isBigO.trans (by rates T.large), ?_⟩
  simpa only [origin, Rig.readKey_origin] using!
    (((T.readKey_lev hc).mov.comp_sub (a := T.level a z) (b := fun i _ => T.origin i)
      (AMov.const (.of_forall fun _ => zero_lt_one) T.origin) h.delta T.slack_little).mono
      (v := T.w (-0.003)) (by rates T.large))

theorem Focus.stays (h : T.Focus a z)
    (hc : ∀ᶠ i in T.l, I.Carries (T.row i) fwd (tag i) (m i)) :
    T.Stays fwd tag (fun i x => I.key (T.row i) (m i) (a i x) (z i x)) :=
  ⟨_, (h.slim (hc.mono fun _ h => h.1)).mono (T.room_lower tag),
    hc.mono fun _ h => h.2⟩

theorem Based.body [CompleteSpace X] {p : ι → X → D.NB} {t : ι → X → ℝ} {v : ι → X → Key D.d}
    (hp : T.Based p) (ht : T.Est (T.w 0.001) t) (hv : T.Stays true tag v) :
    T.Est (T.w (-9)) (fun i x => I.body (T.row i) (tag i) (p i x) (t i x) (v i x)) := by
  have := I.strong
  exact (hp.lam.mul (hp.visit_query ht hv).G_est).mono (by rates T.large)

end Test
end OAI.MathematicalPhysics.NewtonianGravity.Three.CF
