module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Hidden.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future.Lin.WaveLinRealize
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.API
import all OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future.Beacons
import all OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future.Jet.Frame

/-!
# Single-patch readings

Proofs of `SamplingAPI` and `RecordsAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Hidden

set_option autoImplicit false

noncomputable section

/-!
## Thin out the simultaneous family

The finite repeated-sampling strengthening in VI §21. Fix a tile for
the crossing panel. As in `Future`, the cube of controls can both
distinguish spacetimes by beacons and allow an extra residual condition
on the coefficients parameterizing its diagonal line. We impose such a
condition tailored to our eventual restriction to continuum many labels:

* The active comparison for a pair of controls depends on only eight
  real parameters (two if the observer is fixed), using explicit
  coordinates here on the crossing phase.
* The nine (resp. three) reading differences are submersive by the
  sample attainment result; apply control avoidance.
* Apply the resultant residual pair condition on a **Cantor subset**
  of the line segment. Instead of fixing a dimension-zero Cantor set in
  advance we thin to a Cantor set after the controls are chosen, in the spirit
  of Mycielski's theorem.
-/

open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

section

open SmoothBranching.Lor SmoothBranching.Future SmoothBranching.Future.Zone _root_.Set _root_.Filter Topology
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

/-! ### Finding good pairs on a generic segment

Suppose `G` is residual in the square of a topological vector space.
Think of labels for a line segment as the Cantor space sitting inside
the unit interval. For generic line segments all distinct finite-bit
pairs land in the good set, since we can vary the two values independently.
Taking the good set Gδ, we can pass from finite-bit to a whole sub-Cantor
set: use the slots indicated by a generic mask — the required condition
on masks is Gδ (by compactness) and holds on the dense finite-bit masks.
-/

open Cardinal

abbrev Bits := ℕ → Bool

def stops (b : Bool) : Set Bits := {x | ∀ᶠ n in atTop, x n = b}

lemma stops_countable : (stops false).Countable := by
  let f (n) (x : Fin n → Bool) : Bits := fun k => if h : k < n then x ⟨k, h⟩ else false
  refine (countable_iUnion (fun n => countable_range (f n))).mono (fun x hx => ?_)
  obtain ⟨n, hn⟩ := eventually_atTop.mp hx
  refine mem_iUnion.mpr ⟨n, (fun i => x i), funext (fun k => ?_)⟩
  unfold f
  split
  · rfl
  · next h => exact (hn k (le_of_not_gt h)).symm

lemma stops_dense (b) : Dense (stops b) := by
  intro x
  let f (n : ℕ) : Bits := fun k => if k < n then x k else b
  have h : Tendsto f atTop (𝓝 x) := tendsto_pi_nhds.mpr fun k =>
    tendsto_const_nhds.congr' ((eventually_gt_atTop k).mono fun n hn => (ite_eq_left hn).symm)
  exact mem_closure_of_tendsto h (.of_forall fun n =>
    (eventually_ge_atTop n).mono fun k hk => ite_eq_right hk.not_gt)

def mask (x y : Bits) : Bits := fun i => x i && y i

lemma thin {G : Set (Bits × Bits)} (hg : IsGδ G) (sub : stops false ×ˢ stops false ⊆ G) :
    ∃ e : Bits ↪ Bits, ∀ x y, (e x, e y) ∈ G := by
  have c : Continuous (Function.uncurry mask) := continuous_pi fun n =>
    (continuous_of_discreteTopology (f := Function.uncurry Bool.and)).comp
      (f := fun x : Bits × Bits => (x.1 n, x.2 n))
      (((continuous_apply n).comp continuous_fst).prodMk
        ((continuous_apply n).comp continuous_snd))
  have good : ∀ᶠ m in residual Bits, ∀ x : Bits × Bits, (mask m x.1, mask m x.2) ∈ G := by
    refine mem_residual.mpr ⟨_, subset_rfl, Candidate.gδ_forall (hg.preimage
      ((c.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
        (c.comp (continuous_fst.prodMk continuous_snd.snd)))), (stops_dense false).mono ?_⟩
    intro m hm x
    have h (v) : mask m v ∈ stops false :=
      (show ∀ᶠ n in atTop, m n = false from hm).mono fun n h => by simp [mask, h]
    exact sub ⟨h _, h _⟩
  have many : ∀ᶠ m in residual Bits, ∀ n, ∃ k, m k = true ∧ n < k := by
    refine eventually_countable_forall.mpr fun n => mem_residual.mpr
      ⟨_, subset_rfl, (isOpen_iff_mem_nhds.mpr ?_).isGδ, (stops_dense true).mono ?_⟩
    · rintro m ⟨k, h, l⟩
      filter_upwards [((continuous_apply k).tendsto m)
        (show {true} ∈ 𝓝 (m k) by simp [nhds_discrete, h])] using
        fun _ hx => ⟨k, hx, l⟩
    · intro m hm
      exact ((show ∀ᶠ k in atTop, m k = true from hm).and (eventually_gt_atTop n)).exists
  obtain ⟨_, s, -, d⟩ := mem_residual.mp (good.and many)
  obtain ⟨m, hm, many⟩ := d.nonempty.mono s
  let f := Set.Infinite.natEmbedding {k | m k = true} (infinite_of_forall_exists_gt many)
  let p (x : Bits) := Function.extend (fun n => (f n).val) x (fun _ => false)
  have ep x n : mask m (p x) (f n).val = x n := by
    have h : m (f n).val = true := (f n).property
    rw [mask, h, Bool.true_and]
    exact (Subtype.val_injective.comp f.injective).extend_apply ..
  refine ⟨⟨fun x => mask m (p x), fun x y h => funext fun n => ?_⟩, fun x y => hm (p x, p y)⟩
  rw [← ep x, ← ep y]
  exact congrFun h _

section

variable {E : Type} [AddCommGroup E] [Module ℝ E]

def line (c : E × E) (a : ℝ) : E := c.1 + a • c.2

variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

def evalPair {s t : ℝ} (ne : t ≠ s) : (E × E) ≃ₜ E × E where
  toFun c := (line c s, line c t)
  invFun v :=
    let q := (t - s)⁻¹ • (v.2 - v.1)
    (v.1 - s • q, q)
  left_inv c := by
    simp only [line, add_sub_add_left_eq_sub, ← sub_smul, inv_smul_smul₀ (sub_ne_zero.mpr ne)]
    simp
  right_inv v := by
    apply Prod.ext
    · exact sub_add_cancel ..
    · dsimp [line]
      rw [sub_add_eq_add_sub, add_sub_assoc, ← sub_smul,
        smul_inv_smul₀ (sub_ne_zero.mpr ne), add_sub_cancel]
  continuous_toFun := by unfold line; fun_prop
  continuous_invFun := by fun_prop

def segment (G : Set (E × E)) : Set (E × E) :=
  {c | ∃ e : ℝ ↪ unitInterval, Pairwise fun x y => (line c (e x), line c (e y)) ∈ G}

lemma segment_mem [BaireSpace (E × E)] {G : Set (E × E)} (hG : G ∈ residual _) :
    segment G ∈ residual _ := by
  obtain ⟨p, mem, cp, inj⟩ := isClosed_Icc.exists_nat_bool_injection_of_not_countable
    (fun h => aleph0_lt_continuum.not_ge ((mk_Icc_real zero_lt_one).ge.trans
      (mk_le_aleph0_iff.mpr h.to_subtype)))
  let D := stops false
  have : Countable D := stops_countable.to_subtype
  obtain ⟨H, sub, g, d⟩ := mem_residual.mp hG
  have h : ∀ᶠ c in residual (E × E), ∀ s t : D,
      s.val ≠ t.val → (line c (p s), line c (p t)) ∈ H := by
    refine eventually_countable_forall.mpr fun s => eventually_countable_forall.mpr fun t => ?_
    by_cases ne : s.val ≠ t.val
    · let f := evalPair (E := E) (inj.ne ne.symm)
      exact mem_residual.mpr ⟨_, fun _ h _ => h, g.preimage f.continuous, d.preimage f.isOpenMap⟩
    · simp [ne]
  filter_upwards [h] with c hc
  have cf : Continuous (fun z : Bits × Bits => (line c (p z.1), line c (p z.2))) := by
    unfold line; fun_prop
  obtain ⟨e, he⟩ := thin (isClosed_diagonal.isGδ.union (g.preimage cf))
    (fun _ hx => or_iff_not_imp_left.mpr (hc ⟨_, hx.1⟩ ⟨_, hx.2⟩))
  obtain ⟨i⟩ := show #ℝ ≤ #Bits by simp [Bits, mk_real]
  exact ⟨⟨fun x => ⟨p (e (i x)), mem (mem_range_self _)⟩,
    fun _ _ h => i.injective (e.injective (inj (congrArg Subtype.val h)))⟩,
    fun {x y} ne => sub ((he (i x) (i y)).resolve_left ((i.trans e).injective.ne ne))⟩

end

/-! ### Submersion avoidance on a phase chart -/

variable {S : Scene} {R : TrialSet}

section

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

lemma stable {f : P → JPhase} {x} (hf : ContDiffAt ℝ 1 f x) : StableAt f x :=
  ⟨hf.continuousAt, fun h g _ _ e => by simpa using hf.tendsCAt.tendsto_smul_sub h g e⟩

variable (t : Tile R S)

def collision (c : t.s.E × t.s.E) (x : JPhase) (s : ℝ) : Prop :=
  t.Active s (c.1, x) ∧ t.Active s (c.2, x) ∧
  t.sample s (c.1, x) = t.sample s (c.2, x)

def separates (Z : Set ℝ) (n : ℕ) (c : t.s.E × t.s.E) (x : JPhase) : Prop :=
  {s ∈ Z | collision t c x s}.encard ≤ n

variable [FiniteDimensional ℝ P] [GeoAPI] [ConnectAPI] [ParallelAPI] [Lin.Realize]

lemma avoid_tuple (f : P → JPhase) {n : ℕ} (hn : Module.finrank ℝ P < n)
    {σ : Fin n → ℝ} (hσ : Function.Injective σ) :
    ∀ᶠ c in residual (t.s.E × t.s.E), ∀ x, ContDiffAt ℝ 1 f x →
      ¬ ∀ i, collision t c (f x) (σ i) := by
  let g z i := t.sample (σ i) z
  let L (z : (t.s.E × t.s.E) × P) := (z.1.1, f z.2)
  let R (z : (t.s.E × t.s.E) × P) := (z.1.2, f z.2)
  let F z := g (L z) - g (R z)
  let D := {z | ContDiffAt ℝ 1 f z.2 ∧ (∀ i, t.Active (σ i) (L z)) ∧ (∀ i, t.Active (σ i) (R z))}
  have l (z) (hz : z ∈ D) : StableAt L z :=
    Moves.id.fst.fst.prod ((stable hz.1).comp Moves.id.snd)
  have r (z) (hz : z ∈ D) : StableAt R z :=
    Moves.id.fst.snd.prod ((stable hz.1).comp Moves.id.snd)
  have ho : IsOpen D := isOpen_iff_mem_nhds.mpr fun z hz =>
    ((continuous_snd.tendsto z).eventually (hz.1.eventually (by decide))).and
      ((eventually_all.mpr fun i => (l z hz).continuousAt.eventually (hz.2.1 i).eventually).and
       (eventually_all.mpr fun i => (r z hz).continuousAt.eventually (hz.2.2 i).eventually))
  have s (z) (hz : z ∈ D) : StableAt F z :=
    ((Tile.sample_stable hz.2.1).comp (l z hz)).sub ((Tile.sample_stable hz.2.2).comp (r z hz))
  have a (z) (hz : z ∈ D) (y) : Attain (vertical _ _) F z y := by
    intro U hU
    obtain ⟨⟨b, v⟩, (rfl : v = 0), e⟩ := Tile.sample_attain hσ hz.2.1 y U hU
    refine ⟨((b, 0), 0), rfl, ?_⟩
    filter_upwards [((l z hz).continuousAt.tendsto.prodMap tendsto_id).eventually e]
    rintro ⟨w, s⟩ (hw : s⁻¹ • (g (L w + s • (b, 0)) - g (L w)) ∈ U)
    simpa [F, L, R] using hw
  have hm := isMeagre_hits (by simpa) ho s a
  exact mem_of_superset hm fun _ h x cd bad => h ⟨x, ⟨cd, fun i => (bad i).1,
    fun i => (bad i).2.1⟩, sub_eq_zero.mpr (funext fun i => (bad i).2.2)⟩

omit [GeoAPI] [ConnectAPI] [ParallelAPI] [Lin.Realize] in
lemma tuple {α : Type} {s : Set α} {n : ℕ} (h : n < s.encard) : #(Fin (n + 1)) ≤ #s := by
  rw [mk_fin, Nat.cast_succ, ← succ_natCast]
  exact Order.succ_le_of_lt (Cardinal.natCast_lt_toENat.mp h)

lemma avoid_phase {Z : Set ℝ} (hz : Z.Countable) (f : P → JPhase)
    {n : ℕ} (hn : Module.finrank ℝ P ≤ n) :
    ∀ᶠ c in residual (t.s.E × t.s.E), ∀ x, ContDiffAt ℝ 1 f x → separates t Z n c (f x) := by
  have := hz.to_subtype
  have : Countable (Fin (n + 1) ↪ Z) := DFunLike.coe_injective.countable
  have h := eventually_countable_forall.mpr fun σ : Fin (n + 1) ↪ Z =>
    avoid_tuple t f (hn.trans_lt (Nat.lt_succ_self n)) (Subtype.val_injective.comp σ.injective)
  filter_upwards [h] with c hc x cd
  refine le_of_not_gt fun b => ?_
  obtain ⟨e⟩ := tuple b
  let σ := e.trans (Set.embeddingOfSubset _ Z fun _ h => h.1)
  exact hc σ x cd (fun i => (e i).property.2)

end

/-! ### Charts on crossing phases

Direct smooth parameterization of the crossing phase space needed
for counting:
* position of depth 0;
* velocity, represented at depth 1 then rescaled to unit;
* rest axis, represented modulo velocity by a depth-0 vector, then
  projected and normalized. To parameterize positive rays only, use
  six charts setting some spatial component to ±1.
-/

namespace Chart

abbrev State := V 3 × V 3
abbrev Params := State × V 2
abbrev Side := Fin 3 × Bool

def lift (d : ℝ) (z : V 3) : V 4 := tx (d - z 0) z

lemma lift_eq {x d} (h : depth x = d) : lift d (sp x) = x := by
  subst d
  exact (congrArg (fun t => tx t (sp x)) (add_sub_cancel_right (x 0) (x 1))).trans (tx_sp x)

lemma lift_cd (d) : ContDiff ℝ 1 (lift d) :=
  (contDiff_const.sub (contDiff_apply ℝ ℝ 0)).tx contDiff_id

lemma depth_smul (a : ℝ) (x) : depth (a • x) = a * depth x := (mul_add ..).symm

def axes (i : Side) (u : V 2) : V 4 :=
  lift 0 (i.1.insertNth (if i.2 then 1 else -1) u)

lemma axes_cd (i : Side) : ContDiff ℝ 1 (axes i) := by
  refine (lift_cd 0).comp (contDiff_pi.mpr ?_)
  refine Fin.succAboveCases i.1 ?_ (fun j => ?_)
  · simp; exact contDiff_const
  · simp; exact contDiff_apply ..

lemma axes_cover {x} (hd : depth x = 0) (ne : x ≠ 0) :
    ∃ i u, ∃ a : ℝ, 0 < a ∧ axes i u = a • x := by
  obtain ⟨i, hi⟩ : ∃ i, sp x i ≠ 0 := by
    by_contra! h
    apply ne
    rw [← lift_eq hd, show sp x = 0 from funext h]
    simp [lift]
  obtain ⟨a, ha, b, e⟩ : ∃ a : ℝ, 0 < a ∧ ∃ b : Bool, a * sp x i = if b then 1 else -1 := by
    rcases hi.lt_or_gt with h | h
    · exact ⟨-_, neg_pos.mpr (inv_neg''.mpr h), false, by simp [hi]⟩
    · exact ⟨_, inv_pos.mpr h, true, inv_mul_cancel₀ hi⟩
  refine ⟨(i, b), i.removeNth (sp (a • x)), a, ha, ?_⟩
  change sp (a • x) i = _ at e
  dsimp only [axes]
  rw [← e, Fin.insertNth_removeNth, Function.update_eq_self]
  exact lift_eq (by rw [depth_smul, hd, mul_zero])

def proj (G : Mat 4 4) (v x : V 4) : V 4 :=
  x + bil G v x • v

lemma proj_cover {G v e} (hv : bil G v v = -1) (vd : 0 < depth v)
    (ve : bil G v e = 0) (he : bil G e e = 1) :
    ∃ i u, ∃ a : ℝ, 0 < a ∧ proj G v (axes i u) = a • e := by
  let x := e - (depth e / depth v) • v
  have hd : depth x = 0 := by
    have sub y z : depth (y - z) = depth y - depth z := by
      simp only [depth, Pi.sub_apply]; ring
    rw [sub, depth_smul, div_mul_cancel₀ _ vd.ne', sub_self]
  have eq : proj G v x = e := by simp [proj, x, bil_sub_right, bil_smul_right, hv, ve]
  have ne : x ≠ 0 := by
    intro h; rw [← eq, h] at he; simp [proj, bil_zero_right] at he
  obtain ⟨i, u, a, ha, h⟩ := axes_cover hd ne
  refine ⟨i, u, a, ha, ?_⟩
  rw [h, ← eq, proj, bil_smul_right, mul_smul, ← smul_add]
  rfl

def unitize (s : ℝ) (G : Mat 4 4) (v : V 4) :=
  (Real.sqrt (s * bil G v v))⁻¹ • v

lemma unitize_cd {s a : ℝ} {g : Params → Mat 4 4} {v : Params → V 4} {p w}
    (cg : ContDiffAt ℝ 1 g p) (cv : ContDiffAt ℝ 1 v p) (ha : 0 < a)
    (eq : v p = a • w) (hw : s * bil (g p) w w = 1) :
    ContDiffAt ℝ 1 (fun y => unitize s (g y) (v y)) p ∧ unitize s (g p) (v p) = w := by
  have h : s * bil (g p) (v p) (v p) = a ^ 2 := by
    rw [eq, bil_smul_left, bil_smul_right]
    linear_combination a ^ 2 * hw
  have pos := h.symm ▸ pow_pos ha 2
  constructor
  · exact (((contDiffAt_const.mul (cg.bil cv cv)).sqrt pos.ne').inv
      (Real.sqrt_pos.mpr pos).ne').smul cv
  · rw [unitize, h, Real.sqrt_sq ha.le, eq, inv_smul_smul₀ ha.ne']

def base (p : Params) := lift 0 p.1.1

variable (t : Tile R S)

def G (p : Params) := (t.s.localG 0).mat (base p)
def vel (p : Params) := unitize (-1) (G t p) (lift 1 p.1.2)
def arm (i : Side) (p : Params) := unitize 1 (G t p) (proj (G t p) (vel t p) (axes i p.2))
def read (i : Side) (p : Params) : JPhase := (base p, vel t p, t.s.r • arm t i p)

variable {t}

def state (k : t.Ticket) : State :=
  (sp k.port.base, sp ((depth k.port.vec)⁻¹ • k.port.vec))

lemma covers [GeoAPI] [ConnectAPI] [ParallelAPI] (k : t.Ticket) {v} (hv : Rest S.g k.p v) :
    ∃ i u, ContDiffAt ℝ 1 (read t i) (state k, u) ∧ read t i (state k, u) = k.start v := by
  have velUnit := (k.port_unit t.s.zero_mem).2
  unfold normSq at velUnit
  have rest := k.rest t.s.zero_mem hv
  have forward := k.port_forward
  obtain ⟨i, u, _, ha, h⟩ := proj_cover velUnit forward rest.1 rest.2
  let p := (state k, u)
  have eb : base p = k.port.base := lift_eq k.depth_zero
  have cb : ContDiffAt ℝ 1 base p :=
    ((lift_cd 0).comp contDiff_fst.fst).contDiffAt
  have eg : G t p = (t.s.localG 0).mat k.port.base := congrArg _ eb
  have cg : ContDiffAt ℝ 1 (G t) p :=
    (((Tile.tends t.s.zero_mem) _ (eb.symm ▸ k.port_mem)).contDiffAt.of_le
      (by decide)).comp p cb
  obtain ⟨cv, ev⟩ : ContDiffAt ℝ 1 (vel t) p ∧ vel t p = k.port.vec :=
    unitize_cd cg ((lift_cd 1).comp contDiff_fst.snd).contDiffAt (inv_pos.mpr forward)
      (lift_eq (by rw [depth_smul, inv_mul_cancel₀ forward.ne']))
      (by rw [eg, velUnit]; norm_num)
  have ca : ContDiffAt ℝ 1 (fun y : Params => axes i y.2) p :=
    ((axes_cd i).comp contDiff_snd).contDiffAt
  have cp : ContDiffAt ℝ 1 (fun y => proj (G t y) (vel t y) (axes i y.2)) p :=
    ca.add ((cg.bil cv ca).smul cv)
  obtain ⟨ce, ee⟩ : ContDiffAt ℝ 1 (arm t i) p ∧ arm t i p = k.stamp *ᵥ v :=
    unitize_cd cg cp ha (by rw [eg, ev]; exact h) (by rw [eg, rest.2, one_mul])
  exact ⟨i, u, cb.prodMk (cv.prodMk ((contDiffAt_const (c := t.s.r)).smul ce)), by
    change read t i p = _
    rw [read, eb, ev, ee]; rfl⟩

end Chart

open Chart

def goodPair (t : Tile R S) (Z : Set ℝ) (C : Set (Tangent S.N)) : Set (t.s.E × t.s.E) :=
  {c | ∀ (k : t.Ticket) v, Rest S.g k.p v →
    separates t Z (sensitivity C k.p) c (k.start v)}

lemma ticket_inj [GeoAPI] (t : Tile R S) : Function.Injective (fun k : t.Ticket => k.p) := by
  rintro ⟨p, s, g, -⟩ ⟨q, u, h, -⟩ (rfl : p = q)
  obtain rfl := (g.sup t.scene).symm.trans (h.sup t.scene)
  rfl

attribute [local irreducible] state Lor.flow Lor.Lives Lor.haul

lemma segment_good [GeoAPI] [ConnectAPI] [ParallelAPI] [Lin.Realize]
    (t : Tile R S) {Z : Set ℝ} (hz : Z.Countable) {C : Set (Tangent S.N)} (hc : C.Countable) :
    segment (goodPair t Z C) ∈ residual _ := by
  let D := {k : t.Ticket | k.p ∈ C}
  have : Countable D := (hc.preimage (ticket_inj t)).to_subtype
  have full := eventually_countable_forall.mpr fun i => avoid_phase t hz (read t i) (n := 8)
    (by simp [Params, State, V, Module.finrank_prod])
  have focus := eventually_countable_forall.mpr fun k : D => eventually_countable_forall.mpr
    fun i => avoid_phase t hz (fun y => read t i (state k.val, y)) (n := 2) (by simp [V])
  apply segment_mem
  filter_upwards [full, focus] with c all fixed k v hv
  obtain ⟨i, u, cd, h⟩ := covers k hv
  rw [← h, sensitivity]
  split
  · next e => exact fixed ⟨k, e⟩ i u (cd.comp u (contDiffAt_const.prodMk contDiffAt_id))
  · exact all i _ cd

/-! ### Constructing the family -/

variable [GeoAPI] [ConnectAPI] [ParallelAPI] [CurvatureAPI]

lemma cross_match {α : Type} {F : Family S α} (hs : S.Basic) (hf : F.Good)
    {p T δ} (h : Window F p T δ) (v : V 4) :
    SmoothMatch T (fun i => tide (F.region i) p v) := by
  intro i j n
  have l (i) : (F.g i).Lives F.D p T :=
    (h.crossing i).lives ⟨h.cross.pos.le, (lt_add_of_pos_right _ h.pos).le⟩
  have lim (i) : Tendsto (fun s => S.g.wave S.M p v s n) (𝓝[<] T)
      (𝓝 (iteratedDeriv n (tide (F.region i) p v) T)) := by
    have reg := hf.regular i
    unfold Family.region
    rw [show _ = (F.g i).wave F.D p v T n from congrFun ((l i).wave_eq reg v) n]
    refine (((l i).deriv_wave reg v n).continuousAt.continuousWithinAt).congr' ?_
    filter_upwards [Ico_mem_nhdsLT h.cross.pos] with t ht
    have eq := (hf.inc hs i).toLocalIso.wave_map
      (hs.einstein.toRegular.mono hs.isOpen hs.subset) reg (h.cross.life hs ht) v
    simp [SmoothBranching.tangentMap, jac_id] at eq
    exact congrFun eq n
  exact tendsto_nhds_unique (lim i) (lim j)

omit [GeoAPI] [ConnectAPI] [ParallelAPI] [CurvatureAPI] in
lemma sparse [CountAPI] {α : Type} {Λ} {X : α → Region} (h : Separated Λ X) : Sparse X := by
  choose p m sep using h.local_sep
  exact CountAPI.einstein _ X h.einstein (fun i => (h.connected i).isPreconnected) h.witness
    _ p (fun i => (h.einstein i).isOpen) (fun _ => subset_rfl) m sep

variable [JetAPI]

lemma detect {Z : Set ℝ} {C : Set (Tangent S.N)} {ι : Type}
    {q : Quilt R S ι} {a : Cube → q.Settings} {i : ι} {e : ℝ ↪ Cube}
    (lit : q.Lit a i) (good : (q.family a).Good) (good' : (q.family (a ∘ e)).Good)
    (cont : Continuous fun z => (a z i).val) (aff : CubeAffine fun z => (a z i).val)
    (sep : Pairwise fun x y => ((a (e x) i).val, (a (e y) i).val) ∈ goodPair (q.t i) Z C)
    (k : (q.t i).Ticket) :
    ∃ δ, Window (q.family (a ∘ e)) k.p k.T δ ∧ ∀ v, Rest S.g k.p v →
      Detectable Z (sensitivity C k.p) k.T δ
        (fun x => tide ((q.family (a ∘ e)).region x) k.p v) := by
  obtain ⟨d, h, -⟩ := lit.detects good cont aff (Z := ∅) (by simp [Tile.SparseSamples]) k
  obtain ⟨b, hb, s⟩ := k.stay_compact (isCompact_range cont) (by
    rintro _ ⟨z, rfl⟩; exact (a z i).property)
  have stay (x) : k.Stay (a (e x) i) (min d b) := by
    have s := s _ (mem_range_self (e x))
    have m : Icc 0 (min d b) ⊆ Icc 0 b := Icc_subset_Icc_right (min_le_right ..)
    exact ⟨fun t ht => s.lives t (m ht), s.mono.mono m⟩
  have win := q.window good' (lt_min h.pos hb) stay
  refine ⟨_, win, fun v hv => ⟨cross_match q.scene good' win v, fun x y ne t ht =>
    h.finite _ _ (e.injective.ne ne) _ _ hv hv t
      ⟨ht.1, ht.2.trans_le (by gcongr; apply min_le_left)⟩,
    fun x y ne => (encard_mono ?_).trans (sep ne k v hv)⟩⟩
  rintro u ⟨⟨hz, hu⟩, eq⟩
  have r x := (q.pass (a (e x)) i).tide_sample
    ((stay x).hit (a (e x) i).property (Ioo_subset_Ioc_self hu)) hv
  exact ⟨hz, (r x).1, (r y).1, (r x).2.symm.trans (eq.trans (r y).2)⟩

public theorem makeSamplingAPI [TrialAPI] [PDE.Ein.Evolution] [TubeAPI] [TubePlusAPI]
    [PathTheory] [LimitAPI] [Lin.Realize] [CountAPI] : SamplingAPI where
  sample S hs x hx := by
    obtain ⟨R, hr⟩ := TrialAPI.get
    obtain ⟨q, trap, hit, -⟩ := (equipped hr hs.toBasic).two hs hx
    let i := false
    refine ⟨_, (q.t i).isOpen, hit, fun Z hz C hc => ?_⟩
    have face : q.face.Nonempty := ⟨_, (q.at_face hit).mpr hx⟩
    obtain ⟨v, cont, aff, small, seg, pre, pair⟩ :=
      Tile.beacons q.t q.scene.catalogue (fun _ => 0) (fun _ => BoxLab.zero_mem _)
        (fun _ => univ_mem) (fun _ => segment_good _ hz hc)
    let a (z) : q.Settings := fun j => ⟨v j z, (small j z).1⟩
    have lit : q.Lit a i := q.lit (pre i) (fun _ _ ne j => pair _ _ j _ ne)
    have good := q.good hs trap face a
    have sep := sparse (lit.separated hs good hit hx)
    specialize seg i
    rw [sub_zero] at seg
    obtain ⟨p, hp⟩ := seg
    let e : ℝ ↪ Cube := ⟨fun x _ => p x, fun _ _ h => p.injective (congrFun h 0)⟩
    have good' := q.good hs trap face (a ∘ e)
    refine ⟨_, good', fun N g V => (sep N g V).preimage e.injective, fun p' T h h' =>
      detect lit good good' (cont i) (aff i) ?_ ⟨p', T, h, h'⟩⟩
    have eq x : (a (e x) i).val = line (v i 0, v i 1 - v i 0) (p x) := by
      refine (aff i 1 0 (fun _ => p x) (p x) (by simp)).trans ?_
      dsimp [line]
      module
    simpa only [eq] using hp

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Joint] attribute [instance] BlackHoleFormation.Joint.Hidden.makeSamplingAPI

/-!
## Records and gap readings

Prescribe the order-two record at the gaps so that **each** scalar
test of order 0, 1 or 2 distinguishes all labels, with at most two
exceptions. Also, this bound is sharp. See `RecordsAPI` in `API`.

We first relate the repeated scalar tidal observation of `Future`
to the curvature record: see `tide_nth`.
-/

namespace Tapes

open SmoothBranching.Future SmoothBranching.Future.Jet SmoothBranching.Lor _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

/-! ### Reading scalar proper-time derivatives from the record -/

@[expose] public section

abbrev STF := ↥(stf 0)

/-- Electric component, derivative order `q` purely temporal. -/
def electric {m : ℕ} (q : Fin (m + 1)) (r : Readings m) : STF :=
  decode m r ⟨q, 0, false⟩

def mat (s : STF) : Mat 3 3 :=
  Matrix.of fun i j => s.val (slots i j Fin.elim0)

def form (s : STF) (v : V 3) : ℝ := bil (mat s) v v

end

def test (v : V 3) : STF →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun s => form s v
    map_add' := fun s t => add_bil (mat s) (mat t) v v
    map_smul' := fun a s => smul_bil a (mat s) v v }

section
open scoped SmoothBranching.TensorRing.Gen

open SmoothBranching.Future.Jet.Frame SmoothBranching.Coord

def pureRaw (g : Fld) (q : ℕ) (p : Jet.Phase) : Tensor 0 :=
  raw (fun w => weylD g w p) q 0 false

variable (x : Pt 0) (v : V 3)

lemma tan_raw (q : ℕ) :
    HasTan x.p (hor x.g 0 x.p) (pureRaw x.g q) (pureRaw x.g (q + 1) x.p) := by
  let f k (s : Slots 0) z := pureRaw x.g k z s
  have h (s) : HasTan x.p (hor x.g 0 x.p) (f q s) (f (q + 1) s x.p) := by
    refine ⟨?_, rfl⟩
    let w := word q (fun i : Fin 0 => s i.succ.succ)
    let b := W 0 (s 0).succ 0 (s 1).succ
    exact (Frame.diff (L w b) x.good).congr_of_eventuallyEq
      (x.good.eventually.mono fun _ hz => (L_apply w b hz).symm)
  exact (HasTan.pi h).clm (EuclideanSpace.equiv _ ℝ).symm.toContinuousLinearMap

def toJ (v : V 3) : Jet.Phase →L[ℝ] JPhase :=
  LinearMap.toContinuousLinearMap {
    toFun := fun p => (p.1, p.2.col 0, p.2 *ᵥ tx 0 v)
    map_add' := fun p q => Prod.ext rfl (Prod.ext rfl (Matrix.add_mulVec p.2 q.2 _))
    map_smul' := fun a p => Prod.ext rfl (Prod.ext rfl (Matrix.smul_mulVec a p.2 _)) }

lemma tan_j (q : ℕ) : HasTan x.p (hor x.g 0 x.p) (fun p => Jq x.g q (toJ v p))
    (Jq x.g (q + 1) (toJ v x.p)) := by
  have met := x.good.metric
  have cd := J_smooth (g := x.g) (n := q) (p := toJ v x.p) met.contDiffAt met.det_ne
  have eq : toJ v (hor x.g 0 x.p) = jSpray x.g (toJ v x.p) := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change (hor x.g 0 x.p).2 *ᵥ tx 0 v = -christApply x.g x.p.1 (x.p.2.col 0)
      (x.p.2 *ᵥ tx 0 v)
    ext
    simp only [hor, christApply, Pi.neg_apply, Matrix.mulVec, Matrix.of_apply,
      dotProduct, Matrix.col_apply]
    tensor_ring!
  refine ((HasTan.id _ _).clm (toJ v)).comp (g := Jq x.g q) ⟨?_, ?_⟩
  · exact (contDiffAt_pi.mp cd (Fin.last q)).differentiableAt (by decide)
  · rw [Jq_succ, eq]

/-- Two coordinate recurrences: the shaft (position, velocity,
measuring axis) and the full frame. Differentiate on the space of
orthonormal frames, using horizontal lift, the raw Weyl readout in
that frame and the fact that its STF projection is constant-linear. -/
lemma static [CurvatureAPI] (q : ℕ) :
    Jq x.g q (toJ v x.p) = form (project 0 (pureRaw x.g q x.p)) v := by
  induction q generalizing x with
  | zero =>
    let b := x.p.2
    let s := project 0 (pureRaw x.g 0 x.p)
    let T := pull4 (riemann x.g x.p.1) b
    have m := x.good.metric.of_le (show 2 ≤ (∞ : ℕ∞ω) by decide)
    have e := x.ein.self_of_nhds
    have eq (i j) : mat s i j = T 0 i.succ 0 j.succ := by
      have h := entry_eq (rawW x) (algebraic m e x.ortho) (frame_weyl m e x.ortho)
        false i j
      simp at h; exact h
    rw [Jq_zero]
    change riemannApply x.g x.p.1 (b.col 0) (b *ᵥ tx 0 v) (b.col 0) (b *ᵥ tx 0 v) = form s v
    rw [riemannApply, show b.col 0 = b *ᵥ Pi.single 0 1 by simp, ← eval4_pull4]
    change eval4 T _ _ _ _ = _
    conv_lhs => simp [eval4, Fin.sum_univ_succ (n := 3)]
    simp only [form, bil, Matrix.mulVec, dotProduct, eq]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  | succ q ih =>
    have l := tan_j x v q
    have r := ((tan_raw x q).clm (project 0)).clm (test v)
    refine l.eq.symm.trans ((D_eq x.good x.ortho 0 l.diff r.diff ?_).trans r.eq)
    filter_upwards [x.good.eventually, eventually_eventually_nhds.mpr x.ein] with z hz he ho
    exact ih ⟨_, _, hz, he, ho⟩

end

attribute [local irreducible] Lor.flow Lor.Lives Lor.haul

/-- The electric component purely temporal block, contracted with the
spatial axis, gives the proper-time derivative of scalar tide. Axis
components are in the initial tetrad; no unit norm needed. -/
public theorem tide_nth [GeoAPI] [ConnectAPI] [ParallelAPI] [CurvatureAPI]
    {X : Region} (h : X.Einstein 0 ∞) {p b t}
    (hb : Tetrad X.g p b) (ht : X.g.Lives X.U p t) (v : V 3)
    {m : ℕ} (q : Fin (m + 1)) :
    iteratedDeriv q.val (Future.tide X p (b *ᵥ tx 0 v)) t =
      form (electric q (observe m X p b t)) v := by
  have now := ht.tetrad h.toRegular hb
  refine (congrFun (ht.wave_eq h.toRegular _) q.val).trans ?_
  rw [wave, ← now.2, Matrix.mulVec_mulVec]
  exact static (Frame.chart h ht.pos_mem now.1) v q.val

section

variable {M : Mfd 4} {g : Lor M} {p b}

lemma rest_mulVec (hb : Tetrad g p b) (v : V 4) :
    Rest g p (b *ᵥ v) ↔ v 0 = 0 ∧ sp v ⬝ᵥ sp v = 1 := by
  rw [Rest, ← hb.2, show b.col 0 = b *ᵥ Pi.single 0 1 by simp, ← bil_pull, ← bil_pull, hb.1,
    bil_eta_single_zero, bil_eta, neg_eq_zero]
  exact and_congr_right fun h => by simp [h]

lemma rest_of_unit (hb : Tetrad g p b) {v : V 3} (hv : v ⬝ᵥ v = 1) :
    Rest g p (b *ᵥ tx 0 v) := by simp [rest_mulVec hb, hv]

lemma exists_unit (hb : Tetrad g p b) {u} (hu : Rest g p u) :
    ∃ v : V 3, v ⬝ᵥ v = 1 ∧ b *ᵥ tx 0 v = u := by
  obtain ⟨w, rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (det_ne_of_pull_eta hb.1))) u
  obtain ⟨h0, h1⟩ := (rest_mulVec hb _).mp hu
  exact ⟨_, h1, by rw [← h0, tx_sp]⟩

end

/-! ### Why two tests are insufficient

Any two trace-free quadratic forms in three variables share a nonzero
null vector. As in VI, use connectedness of the projective null locus of
one form to control the sign of the other there. We avoid diagonalization:
take combinations so the first vanishes on the first axis. Turn the
remaining axes to make all three null. By trace, the second form can't be
strictly positive on all of these.
-/

section

def polar (s : STF) (x : V 3) : V 3 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun y => bil (mat s) x y + bil (mat s) y x
    map_add' := fun _ _ => by rw [bil_add_right, bil_add_left]; ring
    map_smul' := fun _ _ => by
      rw [bil_smul_right, bil_smul_left, RingHom.id_apply, smul_eq_mul, mul_add] }

lemma cont (s : STF) : Continuous (form s) :=
  continuous_const.bil continuous_id continuous_id

lemma homogeneous (s : STF) (a : ℝ) (x) : form s (a • x) = a ^ 2 * form s x := by
  rw [form, bil_smul_left, bil_smul_right, sq, ← mul_assoc]; rfl

lemma combine (s : STF) (a b : ℝ) (x y) :
    form s (a • x + b • y) =
      a ^ 2 * form s x + b ^ 2 * form s y + a * b * polar s x y := by
  rw [show polar s x y = bil (mat s) x y + bil (mat s) y x from rfl]
  simp only [form, bil_add_left, bil_add_right, bil_smul_left, bil_smul_right]
  ring

variable {s r : STF} (h : ∀ z, form s z = 0 → form r z = 0 → z = 0)
include h

lemma vanishes {p : ℝ → V 3} (cp : Continuous p) (hs : ∀ t, form s (p t) = 0)
    (a : 0 < form r (p 0)) (b : form r (p 1) < 0) : ∃ t ∈ Ioo 0 1, p t = 0 := by
  obtain ⟨t, ht, e⟩ := intermediate_value_Ioo' zero_le_one
    ((cont r).comp cp).continuousOn ⟨b, a⟩
  exact ⟨t, ht, h _ (hs t) e⟩

lemma through_line {x y} (sx : form s x = 0) (sy : form s y = 0)
    (rx : 0 < form r x) (xy : polar s x y = 0) : 0 ≤ form r y := by
  by_contra! ry
  obtain ⟨t, ht, e⟩ := vanishes h (p := fun t => (1 - t) • x + t • y) (by fun_prop)
    (fun _ => by simp [combine, sx, sy, xy]) (by simpa) (by simpa)
  have e' : (1 - t) • x = -t • y := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left e
  have ee := congrArg (form r) e'
  rw [homogeneous, homogeneous] at ee
  exact (mul_nonneg (sq_nonneg _) rx.le).not_gt
    (ee.trans_lt (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (neg_ne_zero.mpr ht.1.ne')) ry))

/-- Propagate positivity from x to y provided there are no nonzero common zeros. -/
lemma through {x y} (sx : form s x = 0) (sy : form s y = 0)
    (rx : 0 < form r x) : 0 ≤ form r y := by
  by_cases xy : polar s x y = 0
  · exact through_line h sx sy rx xy
  let L := (polar s x).toLinearMap.prod (polar s y).toLinearMap
  obtain ⟨z, hz, ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := L) (by simp [V, Module.finrank_prod]))
  have xz : polar s x z = 0 := congrArg Prod.fst (show L z = 0 from hz)
  by_cases sz : form s z = 0
  · have rz := (through_line h sx sz rx xz).lt_of_ne (fun e => ne (h _ sz e.symm))
    have yz : polar s y z = 0 := congrArg Prod.snd (show L z = 0 from hz)
    exact through_line h sz sy rz (Eq.trans (add_comm _ _) yz)
  by_contra! ry
  -- Conic projection from x. f ∘ p below joins x to y projectively.
  let f w := -form s w • x + polar s x w • w
  let p (t : ℝ) := (1 - t) • z + t • y
  have cf : Continuous f :=
    ((cont s).neg.smul continuous_const).add ((polar s x).continuous.smul continuous_id)
  obtain ⟨t, ht, e⟩ := vanishes h (cf.comp (show Continuous p by unfold p; fun_prop))
    (fun _ => by simp only [Function.comp_apply, f, combine, sx]; ring)
    (by simpa [p, f, xz, homogeneous, -neg_smul] using mul_pos (sq_pos_of_ne_zero sz) rx)
    (by simpa [p, f, sy, homogeneous] using mul_neg_of_pos_of_neg (sq_pos_of_ne_zero xy) ry)
  have xx : polar s x x = 0 := by change form s x + form s x = 0; rw [sx, add_zero]
  have d := congrArg (polar s x) e
  simp [f, p, xz, xx, xy, ht.1.ne'] at d

def basis (i : Fin 3) : V 3 := Pi.single i 1

omit h in
lemma trace (s : STF) :
    form s (basis 0) + form s (basis 1) + form s (basis 2) = 0 := by
  simp only [form, basis, bil_single]
  have e := s.property.2 Fin.elim0
  rw [Fin.sum_univ_three] at e
  exact e

omit h in
lemma turn (s : STF) (a b : ℝ) :
    form s (a • basis 1 + b • basis 2) + form s (-b • basis 1 + a • basis 2) =
    -((a ^ 2 + b ^ 2) * form s (basis 0)) := by
  rw [combine, combine]
  linear_combination (a ^ 2 + b ^ 2) * trace s

lemma impossible (sx : form s (basis 0) = 0) (rx : 0 < form r (basis 0)) : False := by
  let F (t : ℝ) := form s ((1 - t) • basis 1 + t • basis 2)
  have c : Continuous F := (cont s).comp (by fun_prop)
  have z : F 0 + F 1 = 0 := by
    simpa [F, sx] using trace s
  have mem : 0 ∈ uIcc (F 0) (F 1) := by
    rw [mem_uIcc]
    rcases le_total (F 0) 0 with e|e
    · exact .inl ⟨e, by linarith only [e, z]⟩
    · exact .inr ⟨by linarith only [e, z], e⟩
  obtain ⟨t, -, sy⟩ := intermediate_value_uIcc c.continuousOn mem
  unfold F at sy
  have sz := turn s (1 - t) t
  rw [sy, sx, mul_zero, neg_zero, zero_add] at sz
  have a := add_nonneg (through h sx sy rx) (through h sx sz rx)
  rw [turn] at a
  exact a.not_gt (neg_neg_of_pos (mul_pos (by nlinarith only [sq_nonneg (2 * t - 1)]) rx))

lemma must_vanish : form r (basis 0) = 0 := by
  by_contra hr
  let p := test (basis 0)
  change p r ≠ 0 at hr
  refine impossible (s := p r • s - p s • r) (r := p r • r) ?_ ?_ ?_
  · intro z
    let t := test z
    change t _ = 0 → t _ = 0 → _
    simp only [map_sub, map_smul, smul_eq_mul]
    intro e e'
    have v := (mul_eq_zero.mp e').resolve_left hr
    rw [v, mul_zero, sub_zero] at e
    exact h z ((mul_eq_zero.mp e).resolve_left hr) v
  · change p _ = 0
    rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
  · change 0 < p _
    rw [map_smul, smul_eq_mul, ← sq]
    exact sq_pos_of_ne_zero hr

end

lemma common (s r : STF) : ∃ x, x ⬝ᵥ x = 1 ∧ form s x = 0 ∧ form r x = 0 := by
  obtain ⟨x, sx, rx, ne⟩ : ∃ x, form s x = 0 ∧ form r x = 0 ∧ x ≠ 0 := by
    by_contra! h
    have e := h _ (must_vanish (fun z v w => h z w v)) (must_vanish h)
    simp [basis] at e
  have pos : 0 < x ⬝ᵥ x := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    (Ne.symm (dotProduct_self_eq_zero.not.mpr ne))
  refine ⟨(Real.sqrt (x ⬝ᵥ x))⁻¹ • x, ?_, by rw [homogeneous, sx, mul_zero],
    by rw [homogeneous, rx, mul_zero]⟩
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, inv_pow,
    Real.sq_sqrt pos.le, inv_mul_cancel₀ pos.ne']

lemma sharpness [GeoAPI] [ConnectAPI] [ParallelAPI] [CurvatureAPI] : Sharpness := by
  intro X Y hx hy p q b c hb hc t m lx ly
  let d i := electric (Fin.last (m i)) (observe _ X p b (t i)) -
    electric (Fin.last (m i)) (observe _ Y q c (t i))
  obtain ⟨v, hv, e, f⟩ := common (d 0) (d 1)
  refine ⟨v, hv, rest_of_unit hb hv, rest_of_unit hc hv, fun i => ?_⟩
  refine (tide_nth hx hb (lx i) v (Fin.last (m i))).trans
    (Eq.trans ?_ (tide_nth hy hc (ly i) v (Fin.last (m i))).symm)
  change test v _ = test v _
  rw [← sub_eq_zero, ← map_sub]
  fin_cases i
  · exact e
  · exact f

/-! ### Encoding at the gaps -/

def code (x : ℝ) : STF :=
  ⟨WithLp.toLp 2 (fun s => gapCode x (s 0) (s 1)), by
    refine mem_stf ?_ ?_ (fun _ _ _ i => Fin.elim0 i)
    · intro i j _
      change gapCode x j i = gapCode x i j
      fin_cases i <;> fin_cases j <;> rfl
    · intro _
      change ∑ i, gapCode x i i = 0
      simp [Fin.sum_univ_three, gapCode]; ring⟩

lemma code_form (x : ℝ) (v) :
    form (code x) v =
    (v 0 ^ 2 + v 1 ^ 2 - 2 * v 2 ^ 2) * x ^ 2 +
      (2 * v 0 * v 1) * x + (v 0 ^ 2 - v 1 ^ 2) := by
  change bil (gapCode x) v v = _
  simp [bil, Matrix.mulVec, dotProduct, Fin.sum_univ_three, gapCode]
  ring

lemma gapIndex_inj : Function.Injective gapIndex := by
  intro p q e
  have h := Nat.cast_inj.mp e
  exact Prod.ext (by omega) (Fin.ext (by omega))

lemma quadratic {a b c : ℝ} {x : Fin 3 → ℝ} (hx : Function.Injective x)
    (h : ∀ i, a * x i ^ 2 + b * x i + c = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have d i (ne : 0 ≠ i) : a * (x 0 + x i) + b = 0 := by
    apply (mul_eq_zero.mp (show (x 0 - x i) * _ = 0 from ?_)).resolve_left
      (sub_ne_zero.mpr (hx.ne ne))
    linear_combination h 0 - h i
  have u := d 1 (by decide)
  have v := d 2 (by decide)
  have w : a * (x 1 - x 2) = 0 := by linear_combination u - v
  obtain rfl := (mul_eq_zero.mp w).resolve_right (sub_ne_zero.mpr (hx.ne (by decide)))
  simp at u
  subst b
  simpa using h 0

lemma exceptions {v : V 3} (hv : v ⬝ᵥ v = 1) :
    {p | form (code (gapIndex p)) v = 0}.encard ≤ 2 := by
  refine le_of_not_gt fun h => ?_
  obtain ⟨e⟩ := tuple (n := 2) h
  obtain ⟨a, b, c⟩ := quadratic (gapIndex_inj.comp (Subtype.val_injective.comp e.injective))
    (fun i => (code_form (gapIndex (e i)) v).symm.trans (e i).property)
  simp only [dotProduct, Fin.sum_univ_three] at hv
  simp at b
  rcases b with b | b <;> rw [b] at hv a c <;> linarith only [hv, a, c]

def delta (j : ℕ) : Readings 2 :=
  (decode 2).symm (WithLp.toLp 2 fun i =>
    if i.2.2 then 0 else
      Fin.cases (motive := fun k => ↥(stf k.val))
        (code (gapIndex (j, i.1))) (fun _ => 0) i.2.1)

lemma decoded (j : ℕ) (q : Fin 3) : electric q (delta j) = code (gapIndex (j, q)) := rfl

open Metric Cardinal

lemma modulation (j : ℕ) (y : Readings 2) {r : ℝ} (hr : 0 < r) :
    ∃ z : unitInterval → closedBall y r, ∀ q v i k, i ≠ k →
      (form (electric q (z i)) v = form (electric q (z k)) v ↔
        form (code (gapIndex (j, q))) v = 0) := by
  have ev : ∀ᶠ c in 𝓝[>] (0 : ℝ), c * ‖delta j‖ < r :=
    (continuousWithinAt_id.mul continuousWithinAt_const).tendsto.eventually
      (eventually_lt_nhds (by simpa))
  obtain ⟨c, (hc : 0 < c), h⟩ := (eventually_mem_nhdsWithin.and ev).exists
  have mem (i : unitInterval) : y + (i.val * c) • delta j ∈ closedBall y r := by
    rw [mem_closedBall, dist_eq_norm_sub, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (mul_nonneg i.2.1 hc.le), mul_assoc]
    exact (mul_le_of_le_one_left (by positivity) i.2.2).trans h.le
  refine ⟨fun i => ⟨_, mem i⟩, fun q v i k ne => ?_⟩
  let L := (test v).comp (block (m := 2) ⟨q, 0, false⟩)
  rw [← decoded]
  change L (y + (i.val * c) • delta j) = L (y + (k.val * c) • delta j) ↔ L (delta j) = 0
  simp only [map_add, map_smul, smul_eq_mul, add_right_inj]
  constructor
  · intro h
    by_contra nz
    exact ne (Subtype.ext (mul_right_cancel₀ hc.ne' (mul_right_cancel₀ nz h)))
  · intro h; rw [h, mul_zero, mul_zero]

lemma script {c : Plan} {T δ} (hc : c.Good T δ) :
    Script T δ (Sum.elim c.t c.gap) := by
  have t : StrictAnti c.t := strictAnti_nat_of_succ_lt
    (fun i => (hc.between i).1.trans (hc.between i).2)
  have g : StrictAnti c.gap := strictAnti_nat_of_succ_lt
    (fun i => (hc.between (i + 1)).2.trans (hc.between i).1)
  have ne i j : c.t i ≠ c.gap j := by
    rcases le_or_gt i j with e|e
    · exact ((hc.between j).2.trans_le (t.antitone e)).ne'
    · exact ((t.antitone e).trans_lt (hc.between j).1).ne
  refine ⟨fun | .inl i => hc.mem i | .inr i => hc.gap_mem i, ?_, ?_⟩
  · rintro (i|i) (j|j) e
    · exact congrArg _ (t.injective e)
    · exact (ne _ _ e).elim
    · exact (ne _ _ e.symm).elim
    · exact congrArg _ (g.injective e)
  · have lim : Tendsto c.gap atTop (𝓝 T) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc.limit
        (fun i => (hc.gap_mem i).1.le) (fun i => (hc.between i).2.le)
    have a := hc.limit
    rw [← Nat.cofinite_eq_atTop] at lim a
    intro U hU
    refine (((mem_cofinite.mp (a hU)).image Sum.inl).union
      ((mem_cofinite.mp (lim hU)).image Sum.inr)).subset ?_
    rintro (i|i) h
    · exact .inl ⟨i, h, rfl⟩
    · exact .inr ⟨i, h, rfl⟩

end Tapes

open SmoothBranching.Future SmoothBranching.Future.Zone SmoothBranching.Lor Cardinal _root_.Set Tapes
open scoped _root_.Matrix _root_.ContDiff

public theorem makeRecordsAPI [GeoAPI] [ConnectAPI] [ParallelAPI] [CurvatureAPI] [JetAPI]
    [TrialAPI] [PDE.Ein.Evolution] [TubeAPI] [TubePlusAPI]
    [PathTheory] [LimitAPI] [Lin.Realize] [CountAPI] : RecordsAPI where
  sharpness := Tapes.sharpness
  records S hs hz p T b h hb := by
    obtain ⟨R, hr⟩ := TrialAPI.get
    obtain ⟨q, trap, hit, meet⟩ := (equipped hr hs.toBasic).two hs h.atH
    let k : (q.t false).Ticket := ⟨p, T, h, hit⟩
    obtain ⟨δ, rg⟩ := k.exists_range
    refine ⟨δ, rg.1, (q.t false).pass_zero.lives (k := k)
      (rg.center (right_mem_Ioc.mpr rg.1)).lives, fun c hc => ?_⟩
    let t := Sum.elim c.t c.gap
    let m := Sum.elim c.m (fun _ : ℕ => 2)
    obtain ⟨r, play⟩ : ∃ r, Play R S p T δ b t m r :=
      q.play hs trap meet rg hb (script hc) m
    refine ⟨_, fun j => play.pos (.inl j), fun α size y => ?_⟩
    obtain ⟨e⟩ : #α ≤ #unitInterval := size.trans (mk_Icc_real zero_lt_one).ge
    choose z inj using fun j =>
      modulation j (observe 2 S.ref p b (c.gap j)) (play.pos (.inr j))
    let f (i : α) : Tape S p b t m r
      | .inl j => y i j
      | .inr j => z j (e i)
    let : TopologicalSpace α := ⊥
    have : DiscreteTopology α := ⟨rfl⟩
    obtain ⟨F, good, sep, win, reads, -⟩ := play.play size f continuous_of_discreteTopology
    refine ⟨F, good, sparse sep, win, fun i j => reads i (.inl j), fun u hu => ?_⟩
    obtain ⟨v, hv, rfl⟩ := exists_unit hb hu
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
      (isUnit_iff_ne_zero.mpr (det_ne_of_pull_eta hb.1)), Matrix.one_mulVec]
    refine ⟨cross_match hs.toBasic good win _, exceptions hv, ?_⟩
    rintro ⟨j, o⟩ i i' ne
    have eq (i) : iteratedDeriv o.val (tide (F.region i) p (b *ᵥ tx 0 v)) (c.gap j) =
        form (electric o (z j (e i))) v := by
      have vac : (F.region i).Einstein 0 ∞ := hz ▸ good.einstein i
      have tet : Tetrad (F.g i) p b :=
        ⟨by rw [show (F.g i).mat _ = _ from congrArg Cone.g (good.pre i h.base_mem)]; exact hb.1,
          hb.2⟩
      have mem := hc.gap_mem j
      refine (tide_nth vac tet
        ((win.crossing i).lives ⟨(h.pos.trans mem.1).le, mem.2.le⟩) v o).trans ?_
      exact congrArg (fun y => form (electric o y) v) (reads i (.inr j))
    dsimp only
    rw [eq, eq]
    exact inj j o v _ _ (e.injective.ne ne)

scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Joint] attribute [instance] BlackHoleFormation.Joint.Hidden.makeRecordsAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Hidden
