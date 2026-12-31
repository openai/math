module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage.Shadow
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage.Dawn
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonCompare
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeLagAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Exits
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.SixthHorizonLinear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.ZoomAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Landing tests for ruling rays

The aim is to find ruling rays as in `Tube`. Here we give criteria.
The main reduction is `Travels.aimed`:

* travel with a good sky plane (rank and patch tests);
* at roots (on a horizon), check a nonparallel condition (`Cross`).

The latter works like this (`Tour.transverse`). Imagine moving the
launch point following a corridor velocity, holding comoving Y label
fixed. Discount the motion in time: this gives a spatial input at
launch (velocity discrepancy, `cable`). Lift to a phase variation
holding label fixed — thus in `fiber`, the fast space; not necessarily
contact. The spatial response at the root must not be parallel to
the velocity discrepancy there between ruling and generator (`knot`).
This prevents the crossing from just sliding along a generator.

We prove persistence of this root test for soft perturbations and
nearby launches. See `Scope.cross`, `Scope.outer`; the key is
`cv_response` at nonfocal launches.

Later:

* Strike builds examples launching from the marked generator, satisfying
  a test for **outer** crossings (see `Shot` at file end), as the basis
  for widening.
* AimEnd opens up around these launches and handles the inner test.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage

set_option autoImplicit false

open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open Set

open Extensions
open Cyl

open Ray Wedge _root_.Filter Topology

/-! ### Restricting patches -/

lemma Patches.restrict {p : ℝ → ℝ → Prop} (hp : ∀ a b, p a b → ∀ x y, a ≤ x → y ≤ b → p x y)
    {n : ℕ} {a b : ℝ} (h : Patches p n a b)
    {x y : ℝ} (hx : a ≤ x) (hy : y ≤ b) :
    Patches p n x y := by
  induction n generalizing a b x y with
  | zero => exact hp a b h x y hx hy
  | succ n ih =>
    rcases h with h | ⟨c, hc, ha, hb⟩
    · exact Or.inl (hp a b h x y hx hy)
    rcases le_total y c with hyc | hyc
    · exact Or.inl (hp a c ha x y hx hyc)
    rcases le_total c x with hcx | hcx
    · exact (ih hb hcx hy).up
    · exact Or.inr ⟨c, ⟨hcx, hyc⟩, hp a c ha x c hx le_rfl, ih hb le_rfl hy⟩

section
variable {g : Pair} {h : Side → Horizon} {u : ℝ} {z : Phase 3}
  {s : Side} {a b : ℝ} {n : ℕ}

lemma Clear.restrict (hp : Clear g h u z s a b)
    (x y) (hx : a ≤ x) (hy : y ≤ b) : Clear g h u z s x y := by
  rcases hp with hp | ⟨v, hv, hp⟩
  · exact .inl fun t ht => hp t (Icc_subset_Icc hx hy ht)
  · exact .inr ⟨v, hv, fun t ht => hp t (Icc_subset_Icc hx hy ht)⟩

lemma Tour.patches (p : Tour g h u z) (hp : Patches (Clear g h u z s) n a b)
    (ha : Window g s u a z) (hb : Window g s u b z)
    {x y : ℝ} (hx : a ≤ x) (hy : y ≤ b) (hxy : x ≤ y) :
    Patches (ClearLag (g s) (fun t => through g s u t z)) n x y := by
  apply (Patches.restrict (fun _ _ h => h.restrict) hp hx hy).map hxy
  intro i j hi hij hj hc
  have hw t (ht : t ∈ Icc i j) := window_between ha hb
    (Icc_subset_Icc (hx.trans hi) (hj.trans hy) ht)
  have wi := hw i (left_mem_Icc.mpr hij)
  rcases hc with hc | ⟨v, hv, hc⟩
  · refine ⟨_, p.lag wi, fun t ht => ?_⟩
    unfold fastAt
    rw [relay_change p.good p.exits wi (hw t ht)]
    exact hc t ht
  have f := (p.exits.change p.good hv wi).flows
  have e := p.exits.flow_change p.good hv wi
  unfold ClearLag
  dsimp only
  refine ⟨prop (g s) v i (through g s u v z) vertPlane, ?_, fun t ht => ?_⟩
  · rw [← e]
    exact (isLag_vertPlane _).transport f
  · rw [← e, prop_change f (p.exits.change p.good hv (hw _ ht)).flows]
    exact hc t ht

variable {v e : ℝ} {L : Plane} (p : Travels g h u z n v e L) (w : World g h)
include p w

lemma Travels.tour : Tour g h u z := ⟨w, p.exits⟩

lemma Travels.patches_inner (hab : a ≤ b) (hb : b ≤ endTime g u z) :
    Patches (ClearLag (g .inner) (fun t => through g .inner u t z)) (n + 1) a b := by
  have hp := p.innerPatches.prepend (min_le_left v a) p.early.le (.inl fun t ht => p.tail t ht.2)
  exact (p.tour w).patches hp ((min_le_left v a).trans p.early.le) le_rfl (min_le_right v a) hb hab

lemma Travels.patches_outer (hab : a ≤ b) (ha : birth g u z ≤ a) (hb : b ≤ e) :
    Patches (ClearLag (g .outer) (fun t => through g .outer u t z)) (n + 1) a b :=
  (p.tour w).patches p.outerPatches.up le_rfl p.after.le ha hb hab

end

namespace Travels

variable {g : Pair} {h : Side → Horizon} {u : ℝ} {z : Phase 3} {n : ℕ} {a e : ℝ}

lemma proj {L : Plane} (p : Travels g h u z n a e L) (ha : u ≤ a) :
    Projects 2 (fastI g h u z) :=
  Tour.self_fast ▸ p.tail u ha

variable (p : Travels g h u z n a e vertPlane) (w : World g h) (ha : u ≤ a) {t : ℝ}
include p w ha

lemma high (ht : t ≤ a) (hne : t ≠ u) : Projects 2 (prop (g .inner) u t z vertPlane) := by
  have q := p.tour w
  have seg := q.seg (ht.trans p.early.le)
  have lag := (w.attractor .inner).isLag_fast u q.inside.le q.ne
  exact lag.disconjugate seg.flows hne.symm fun v hv =>
    p.tail _ (hv.2.trans (max_le ha ht))

lemma low (ht : t ≤ endTime g u z) (hne : t ≠ u) : Projects 1 (prop (g .inner) u t z vertPlane) :=
  (le_total t a).elim (fun ht => (p.high w ha ht hne).mono (by decide)) fun hat =>
    p.inner _ ⟨hat, ht⟩

end Travels

/-! ### Crossing test

Inputs are the spatial variation, in the original launch slice, and a time
in either passage. If gap is zero there, test a nonparallel condition.
-/

def cable (g : GField) (u : ℝ) (z : Phase 3) (p : X 3) :=
  heading g u (z.1, p) - heading g u z

section
variable (g : Pair) (h : Side → Horizon) (s : Side) (u t : ℝ) (z : Phase 3)

/-- Velocity discrepancy generator minus ray, used when gap is zero. -/
def knot :=
  let w := through g s u t z
  cable (g s) t w (X.tail (normal s (h s) (event t w)))

def Rooted := gap (h s) (event t (through g s u t z)) = 0

abbrev relayD := fderiv ℝ (through g s u t) z

abbrev fiber := fast .inner (g .inner) (h .inner) u z

def Parallel (x y : X 3) := ∃ r : ℝ, x = r • y

def Cross (x : X 3) : Prop :=
  Rooted g h s u t z →
    ∀ v ∈ fiber g h u z, v.1 = x →
      ¬ Parallel (relayD g s u t z v).1 (knot g h s u t z)

def InnerCheck (p : X 3) : Prop :=
  ∀ t ≤ endTime g u z, Cross g h .inner u t z (cable (g .inner) u z p)

def OuterCheck (e : ℝ) (p : X 3) : Prop :=
  ∀ t ∈ Icc (birth g u z) e, Cross g h .outer u t z (cable (g .inner) u z p)

end

lemma Parallel.smul {x y : X 3} (p : Parallel x y) (a : ℝ) : Parallel (a • x) y := by
  obtain ⟨r, rfl⟩ := p
  exact ⟨a * r, (mul_smul a r y).symm⟩

lemma Parallel.limit {x y : ℋ (X 3)} {x₀ y₀ : X 3} (p : Ev (Parallel x y))
    (cx : Cv x x₀) (cy : Cv y y₀) (hy : y₀ ≠ 0) : Parallel x₀ y₀ := by
  obtain ⟨i, hi⟩ : ∃ i, y₀ i ≠ 0 := by
    by_contra! h
    exact hy (funext h)
  refine ⟨_, cx.eqC (((cx.coordC i).divC (cy.coordC i) hi).smulC cy) ?_⟩
  evt [p, (cy.coordC i).neC hi] with p h
  obtain ⟨a, e⟩ := p
  rw [e, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ h]

lemma Parallel.zero {x y p : X 3} (h : Parallel x y)
    (hx : p ⬝ᵥ x = 0) (hy : p ⬝ᵥ y ≠ 0) : x = 0 := by
  obtain ⟨r, rfl⟩ := h
  rw [dotProduct_smul, smul_eq_mul] at hx
  rw [(mul_eq_zero.mp hx).resolve_right hy, zero_smul]

section
variable {g : Pair} {h : Side → Horizon} {s : Side} {u t : ℝ} {z : Phase 3}

lemma World.gen_gap (w : World g h) (r : gap (h s) (event t z) = 0) :
    Gen g h s t (z.1, X.tail (normal s (h s) (event t z))) := by
  have H := w.hor2 s
  have hz := (H.rad_mem (mem_univ _) r).1
  simp only [rad, event, X.tail_cons] at hz
  have hn : z.1 ≠ 0 := len_pos.mp ((by norm_num : (0 : ℝ) < 0.24).trans hz)
  have e : horPos (h s) t z.1 = z.1 := by simpa [event] using H.pos_eq (mem_univ _) r
  have m := H.lift_mem t hn
  simp only [horLift, e] at m
  exact ⟨w, m⟩

namespace Tour

variable (q : Tour g h u z)
include q

lemma not_gen (hw : Window g s u t z) : ¬ Gen g h s t (through g s u t z) := by
  obtain ⟨a, ha, hr⟩ : ∃ a, Window g s u a z ∧ len (through g s u a z).1 = 1 := by
    cases s
    · exact ⟨_, le_rfl, q.exits.rim⟩
    · exact ⟨_, le_rfl, (q.exits.birth_iff q.good le_rfl).mpr rfl⟩
  intro m
  have p := m.along a
  rw [q.exits.flow_change q.good hw ha] at p
  exact p.lt.ne hr

lemma initial : ¬ Gen g h .inner u z := by
  have n := q.not_gen (s := .inner) q.exits.lt.le
  change ¬ Gen _ _ _ _ (flow _ _ _ _ _) at n
  rwa [flow_self] at n

end Tour

lemma cable_signs (hn : z.2 ≠ 0)
    (n : ¬ Gen g h s t z) {p : X 3} (m : Gen g h s t (z.1, p)) :
    ang z.2 ≠ ang p ∧ 0 < p ⬝ᵥ cable (g s) t z p ∧ z.2 ⬝ᵥ cable (g s) t z p < 0 := by
  have ne : ang z.2 ≠ ang p := by
    intro e
    apply n
    refine ⟨m.world, ?_⟩
    rw [show dir z = dir (z.1, p) from Prod.ext rfl e]
    exact m.on
  have hz : X.cons t z.1 ∈ tube 1 := by
    simpa [tube, rad] using m.lt.le
  have hg := (m.world.side2 s).good _ hz
  refine ⟨ne, heading_strict hg m.snd hn ne.symm, ?_⟩
  apply neg_pos.mp
  unfold cable
  rw [← dotProduct_neg, neg_sub]
  exact heading_strict hg hn m.snd ne

lemma Tour.knot_sign (q : Tour g h u z) (hw : Window g s u t z)
    (r : Rooted g h s u t z) :
    (through g s u t z).2 ⬝ᵥ knot g h s u t z < 0 :=
  (cable_signs (q.ne_through hw) (q.not_gen hw) (q.world.gen_gap r)).2.2

lemma Tour.knot_ne (q : Tour g h u z) (hw : Window g s u t z)
    (r : Rooted g h s u t z) :
    knot g h s u t z ≠ 0 := fun e => (q.knot_sign hw r).ne (by rw [e, dotProduct_zero])

/-- A fast *contact* variation with nonzero spatial component automatically
passes the knot test if the transported fast contact plane projects with
full rank. Indeed parallelism would force zero spatial output by taut;
then the variation would be radial by the rank. -/
lemma Tour.independent {v : Phase 3}
    (q : Tour g h u z) (hw : Window g s u t z) (hp : Projects 2 (fastAt g h u z s t))
    (r : Rooted g h s u t z)
    (hv : v ∈ fastI g h u z) (hx : v.1 ≠ 0) :
    ¬ Parallel (relayD g s u t z v).1 (knot g h s u t z) := by
  intro p
  have he := (q.exits.taut_through q.good hw v).trans hv.2
  have hn := ((q.lag hw).nonfocal_iff (q.ne_through hw)).mpr hp
  have zero := p.zero he (q.knot_sign hw r).ne
  obtain ⟨a, ha⟩ := hn _ ⟨_, hv, rfl⟩ zero
  have e : v = a • (0, z.2) := by
    apply (q.exits.bijective q.good hw).injective
    rw [map_smul, q.exits.radial q.good hw]
    exact Prod.ext (zero.trans (smul_zero a).symm) ha
  exact hx (by rw [e, Prod.smul_fst, smul_zero])

end

/-! ### The sheet criterion -/

variable {c : Source.Config} {S : Station c}

private lemma diff_tail {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Phase 3} {x : E} (d : DifferentiableAt ℝ f x) (v : E) :
    fderiv ℝ (fun a => (f a).1.tail) x v = (fderiv ℝ f x v).1.tail :=
  ((X.tailL 2).hasFDerivAt.comp _ d.hasFDerivAt.fst).fderiv_apply v

namespace Calm

variable {u : ℝ} {z : Phase 3} (h : Calm S)
  (hb : S.zoom.Basin u z) (hx : len z.1 ≤ 1)
include h hb hx

lemma label_fiber (r : ℝ) (v : Phase 3) :
    (fderiv ℝ (S.zoom.label r u) z v).1.tail = 0 ↔ v ∈ fiber S.G S.H u z := by
  have dy := diff_tail ((h.decodes.label_reg hb r).diff le_rfl) v
  rw [← dy]
  exact h.y_kernel r hb hx v

lemma y_pin (r : ℝ) (v : Phase 3)
    (hy : fderiv ℝ (fun a => yLabel S.zoom r a.1 a.2) (u, z) (1, v) = 0) :
    v - rhs (S.G .inner) 0 u z ∈ fiber S.G S.H u z := by
  have d := (h.decodes.aim r hb).right.diff le_rfl
  have dy := diff_tail d (1, v)
  apply (h.label_fiber hb hx r _).mp
  have e := h.decodes.label_time hb r 1 v
  rw [one_smul] at e
  change _ = fderiv ℝ _ _ (v - rhs (S.G .inner) 0 u z) at e
  rw [← e]
  exact dy.symm.trans hy

end Calm

-- derivative middle input fixed

private lemma slot {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → ℝ → E → F) {u t : ℝ} {z : E}
    (d : DifferentiableAt ℝ (fun p => f p.1 p.2.1 p.2.2) (u, t, z)) (v : E) :
    fderiv ℝ (fun p => f p.1 t p.2) (u, z) (1, v) =
      fderiv ℝ (fun p => f p.1 p.2.1 p.2.2) (u, t, z) (1, 0, v) := by
  have i := (hasFDerivAt_fst (𝕜 := ℝ) (p := (u, z))).prodMk
    ((hasFDerivAt_const (𝕜 := ℝ) t (u, z)).prodMk hasFDerivAt_snd)
  exact (d.hasFDerivAt.comp (u, z) i).fderiv_apply (1, v)

lemma Tour.transverse (h : Calm S) {s : Side} {u t : ℝ} {z : Phase 3}
    (q : Tour S.G S.H u z) (hb : S.zoom.Basin u z)
    (hw : Window S.G s u t z)
    {d : Design} (hc : ∀ p, len p = 1 → d.Guide (event u z) p →
      Cross S.G S.H s u t z (cable (S.G .inner) u z p)) :
    Transverse S.G S.H S.zoom d s u t z := by
  intro r _ _ _ p hp hpg b v hy k he
  refine hc p hp hpg r _ (h.y_pin hb q.inside.le _ _ hy) rfl ⟨k, ?_⟩
  rw [slot (through S.G s) ((q.exits.reg q.good hw).diff (by decide)),
    q.exits.fderiv_all q.good hw, zero_smul, zero_add, one_smul] at he
  exact he

lemma Travels.aimed {u a e : ℝ} {z : Phase 3} {n : ℕ} {d : Design}
    (b : Travels S.G S.H u z n a e vertPlane) (later : u ≤ a)
    (h : Calm S) (hb : S.zoom.Basin u z)
    (hs : gapOut S.G S.H u z e < -d.δ)
    (ha : d.τ ≤ a - u)
    (hm : ∀ t ∈ Icc (birth S.G u z) e, |t + u| ≤ d.B)
    (hc : ∀ p, len p = 1 → d.Guide (event u z) p →
      InnerCheck S.G S.H u z p ∧ OuterCheck S.G S.H u z e p) :
    Aimed n S.G S.H S.zoom d u z e := by
  have q := b.tour h.world
  refine ⟨b.after, hs, ?_, ?_,
    fun _ _ => b.patches_inner h.world,
    fun _ _ => b.patches_outer h.world⟩
  · intro t ht
    obtain ⟨away, l, f⟩ := b.outer t ht
    exact ⟨hm t ht, away, l, f,
      q.transverse (s := .outer) (t := t) (d := d) h hb ht.1 fun p hp g => (hc p hp g).2 t ht⟩
  · intro t ht
    exact ⟨b.low h.world later ht, fun ne hl =>
      b.high h.world later (sub_le_sub_iff_right u |>.mp ((le_abs_self _).trans (hl.trans ha))) ne,
      q.transverse (s := .inner) (t := t) (d := d) h hb ht fun p hp g => (hc p hp g).1 t ht⟩

/-! ### Position response

For horizontal (label-pinned; not necessarily contact) variations, spatial
output varies continuously with spatial input at a nonfocal launch.
-/

lemma turn_id {z : Phase 3} (hn : z.2 ≠ 0) (u : ℝ) (v : Phase 3) :
    turn Corr.id u z v = fderiv ℝ dir z v := by
  have e : Corr.act Corr.id = dir ∘ (@Prod.snd ℝ (Phase 3)) :=
    funext fun q => Corr.act_id q.1 q.2
  unfold turn
  rw [e]
  exact (((dir_reg hn).diff (by simp)).hasFDerivAt.comp
    (f := Prod.snd) (u, z) hasFDerivAt_snd).fderiv_apply _

section
variable {g : Pair} {h : Side → Horizon} {s : Side} {u t : ℝ} {z v : Phase 3}
  (q : Tour g h u z) (hw : Window g s u t z)
include q hw

lemma Tour.relayD_same {v' : Phase 3} (he : fderiv ℝ dir z v = fderiv ℝ dir z v') :
    (relayD g s u t z v).1 = (relayD g s u t z v').1 := by
  have es := q.through_linear hw v
  rw [he, q.through_linear hw v'] at es
  have e := congrArg Prod.fst es.symm
  rwa [fderiv_dir_fst (q.ne_through hw), fderiv_dir_fst (q.ne_through hw)] at e

lemma Tour.relayD_hoist (p : Helm (g .inner) (h .inner) u z) (hv : v ∈ fiber g h u z) :
    (relayD g s u t z v).1 =
      (relayD g s u t z (hoist (g .inner) (h .inner) u z v.1)).1 := by
  apply q.relayD_same hw
  obtain ⟨hx, m, _⟩ := p.hoist_spec v.1
  rw [p.d_fast hv, p.d_fast m, hx]

end

/-- Through shadow under soft perturbations (including trivial ones).
We don't assume launch momentum is normalized; this will allow us
to transition from raw to unit-frequency launches when widening. -/
structure Scope (S : Station c) (T : ℋ (Station c)) (B : ℋ ℝ)
    (u₀ : ℝ) (z₀ : Phase 3) (u : ℋ ℝ) (z : ℋ (Phase 3)) : Prop where
  drifts : Drifts S T B
  shadow : Shadow S.G S.H T.G T.H (fun _ => Corr.id) B univ u₀ z₀ u z

namespace Scope

variable {T : ℋ (Station c)} {B : ℋ ℝ}
  {u₀ : ℝ} {z₀ : Phase 3} {u : ℋ ℝ} {z : ℋ (Phase 3)}
  (f : Scope S T B u₀ z₀ u z)

lemma mk' (d : Drifts S T B) (he : Exits S.G u₀ z₀) (hp : Projects 2 (fastI S.G S.H u₀ z₀))
    (cu : Cv (u - B) u₀) (cz : Cv (dir z) (dir z₀)) (hn : Ev (z.2 ≠ 0)) :
    Scope S T B u₀ z₀ u z :=
  ⟨d, ⟨d.base.world, d.worlds, d.freezes, Ev.all ⟨1, one_pos, Corr.periodic_id _⟩,
    d.weak .inner, d.neg.weak .outer⟩, he, hp, fun _ _ => mem_univ _, cu, cz, hn⟩

private lemma cv_heading (d : Drifts S T B) (s : Side)
    (ct : Cv (u - B) u₀) (cz : Cv (dir z) (dir z₀)) (hx : Ev (len z.1 ≤ 1)) (hn : z₀.2 ≠ 0) :
    Cv (heading (T.G s) u z) (heading (S.G s) u₀ z₀) := by
  rw [← heading_dir hn]
  refine (d.velocity s ct cz hx (dir_ne hn)).val.congr_ev ?_
  evt [cz.sndC.neC (dir_ne hn)] with h
  apply heading_dir
  intro e
  apply h
  change ang _ = _
  rw [e, ang_zero]

include f

lemma helm₀ : Helm (S.G .inner) (S.H .inner) u₀ z₀ := f.shadow.sight.ref.toHelm

lemma helm : Ev (Helm (T.G .inner) (T.H .inner) u z) := f.shadow.sight.helm

lemma cv_hoist (hz : Ev (freq z = 1)) {x : ℋ (X 3)} {x₀ : X 3} (cx : Cv x x₀) :
    Cv (hoist (T.G .inner) (T.H .inner) u z x)
      (hoist (S.G .inner) (S.H .inner) u₀ (dir z₀) x₀) := by
  have h := f.shadow.sight.turn_limit (f.helm.mono fun p => (p.hoist_spec x).2.1)
    (cx.congr_ev (f.helm.mono fun p => (p.hoist_spec x).1.symm))
  apply h.congr_ev
  evt [f.helm, hz] with p hz
  rw [turn_id p.ne, fderiv_dir_of_tangent hz (p.hoist_spec x).2.2]

lemma cv_cable {p : ℋ (X 3)} {p₀ : X 3} (cp : Cv p p₀) (hp : p₀ ≠ 0) :
    Cv (cable (T.G .inner) u z p) (cable (S.G .inner) u₀ z₀ p₀) := by
  unfold cable
  have hx := f.helm.mono fun p => p.ball
  apply Cv.subC
  · exact (f.drifts.velocity .inner f.shadow.time (f.shadow.phase.fstC.pairC cp) hx hp).val
  · exact cv_heading f.drifts .inner f.shadow.time f.shadow.phase hx f.helm₀.ne

section
variable (s : Side) {t : ℋ ℝ} {t₀ : ℝ} (ct : Cv (t - center s B) t₀)
  (hw : Ev (Window T.G s u t z))
include ct hw

lemma cv_response {v : ℋ (Phase 3)} {v₀ : Phase 3}
    (hv : Ev (v ∈ fiber T.G T.H u z)) (hv₀ : v₀ ∈ fiber S.G S.H u₀ z₀)
    (cx : Cv v.1 v₀.1) :
    Cv (relayD T.G s u t z v).1 (relayD S.G s u₀ t₀ z₀ v₀).1 := by
  have h := f.shadow.sight.turn_limit hv cx
  rw [← f.helm₀.d_fast hv₀] at h
  have k := (f.shadow.cv_turn s ct hw h).fstC
  rw [fderiv_dir_fst (f.shadow.ref.ne_through (f.shadow.window s ct hw))] at k
  apply k.congr_ev
  evt [f.shadow.ne_through s hw] with hn
  rw [turn_id hn, fderiv_dir_fst hn]

lemma root (r : Ev (Rooted T.G T.H s u t z)) :
    Rooted S.G S.H s u₀ t₀ z₀ :=
  let cx := f.shadow.cv_pos s ct hw
  LE.le.antisymm
    (f.shadow.frost.gap_nonpos s ct cx cv_const (r.mono fun h => Eq.le h))
    (f.shadow.frost.gap_nonneg s ct cx cv_const (r.mono fun h => Eq.ge h))

lemma cv_knot (r : Ev (Rooted T.G T.H s u t z)) :
    Cv (knot T.G T.H s u t z) (knot S.G S.H s u₀ t₀ z₀) := by
  have r₀ := f.root s ct hw r
  have g₀ := f.shadow.ref.world.gen_gap r₀
  have hw₀ := f.shadow.window s ct hw
  have d := f.drifts.centered s
  have hx := f.shadow.ball_through s hw
  unfold knot cable
  dsimp only
  apply Cv.subC
  · have l := f.shadow.frost.cv_lift s ct (f.shadow.cv_pos s ct hw) g₀.fst
    rw [g₀.lift] at l
    refine cv_heading d s ct (l.congr_ev ?_) hx g₀.snd
    evt [r, f.drifts.worlds] with r w
    exact (w.gen_gap r).lift
  · exact cv_heading d s ct (f.shadow.cv s ct hw) hx (f.shadow.ref.ne_through hw₀)

lemma cross {x : ℋ (X 3)} {x₀ : X 3} (cx : Cv x x₀)
    (hc : Cross S.G S.H s u₀ t₀ z₀ x₀) :
    Ev (Cross T.G T.H s u t z x) := by
  refine Ev.imp_iff.mpr fun r => Ev.forall_iff.mpr fun v => Ev.imp_iff.mpr fun hv =>
    Ev.imp_iff.mpr fun hx => Ev.not_iff.mpr fun hp => ?_
  have r₀ := f.root s ct hw r
  obtain ⟨ex, m, _⟩ := f.helm₀.hoist_spec x₀
  apply hc r₀ _ m ex
  refine Parallel.limit hp (f.cv_response s ct hw hv m ?_) (f.cv_knot s ct hw r)
    (f.shadow.ref.knot_ne (f.shadow.window s ct hw) r₀)
  rw [ex]
  exact cx.congr_ev (hx.mono fun e => e.symm)

end

lemma outer {e : ℋ ℝ} {e₀ : ℝ} (ce : Cv (e - center .outer B) e₀)
    {p : ℋ (X 3)} {p₀ : X 3} (cp : Cv p p₀) (hp : p₀ ≠ 0)
    (hc : OuterCheck S.G S.H u₀ z₀ e₀ p₀) :
    Ev (OuterCheck T.G T.H u z e p) :=
  ev_Icc f.shadow.cv_birth ce fun _ ht _ ht₀ ct =>
    f.cross .outer ct (ht.mono fun h => h.1) (f.cv_cable cp hp) (hc _ ht₀)

end Scope

/-! ### Shots from the marked generator -/

abbrev markP (S : Station c) (u : ℝ) := (pole S u).2

/-- Prototype ruling launching from position on Γ at time u, with
a later reference time a on the inner leg, and post-crossing stop e
on the outer leg. In addition to the travel tests we require an outer
crossing test, with the mark itself playing the guide role. -/
structure Shot (S : Station c) (u : ℝ) (z : Phase 3) (a e : ℝ) : Prop where
  bow : Travels S.G S.H u z c.count a e vertPlane
  later : u < a
  base : z.1 = (pole S u).1
  basin : S.zoom.Basin u z
  outer : OuterCheck S.G S.H u z e (markP S u)

lemma Tour.signs {u : ℝ} {z : Phase 3}
    (q : Tour S.G S.H u z) (h : Calm S) (hb : z.1 = (pole S u).1) :
    ang z.2 ≠ markP S u ∧
      0 < markP S u ⬝ᵥ cable (S.G .inner) u z (markP S u) ∧
      z.2 ⬝ᵥ cable (S.G .inner) u z (markP S u) < 0 := by
  have m : Gen S.G S.H .inner u (z.1, markP S u) := by rw [hb]; exact h.genPole u
  have t := cable_signs q.ne q.initial m
  rw [show ang (markP S u) = _ from ang_ang _] at t
  exact t

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage
