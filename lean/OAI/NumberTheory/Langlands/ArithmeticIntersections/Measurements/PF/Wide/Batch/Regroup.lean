module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Batch.Menu
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.TestAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.TestBasics
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Reading.ReadingBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Pi
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Listen
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Samples.Pack

/-!
# Adaptive payment after regrouping

An entry point to the statistical budget criterion. Supply the initial
sensors in singleton groups, so that Plausible means exactly
(measurements:N:stat) for the individual sensors (and the probability
and sensitivity bounds). We may offer grouped fees after seeing d.
The sensors have to keep their symbols, geometric profiles etc., but
we can still choose a new presentation by clauses.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Batch

set_option autoImplicit false
variable {N L : Type} (b a : Batch N L) [∀ g, Unique (b.r g).I]

/-- How a single sensor in a new group corresponds to a
single original sensor. Comparison of full profiles f, not
their clause presentations. The new alphabet may be a restriction. -/
structure SameMember (r s : Cluster N L) [Unique r.I] (i : s.I) where
  sub : s.X ↪ r.X
  symbol : r.symbol = sub ∘ s.symbol
  y : includeY s.F s.y i = includeY r.F r.y default ∘ sub
  apt : r.apt = s.apt
  center : r.c = s.c
  sites : Set.range r.m.w = Set.range s.m.w
  profile : r.m.f default = s.m.f i

/-- Regroup and possibly re-present all sensors. -/
structure Regroup where
  nonempty : ∀ k, Nonempty (a.r k).I
  e : ((k : a.G) × (a.r k).I) ≃ b.G
  member : ∀ k i, SameMember (b.r (e ⟨k,i⟩)) (a.r k) i
  scores : ∀ k x, (a.r k).s x = ∑ i, (b.r (e ⟨k,i⟩)).s ((member k i).sub x)

namespace Regroup

variable {b a} (R : Regroup b a)

def pool : b.Param →ₗ[ℝ] a.Param where
  toFun z k :=
    (fun x => ∑ i, (z (R.e ⟨k,i⟩)).1 ((R.member k i).sub x),
      fun i => (z (R.e ⟨k,i⟩)).2 default)
  map_add' _ _ := by ext <;> simp [Finset.sum_add_distrib]
  map_smul' _ _ := by ext <;> simp [Finset.mul_sum]

lemma pool_onto : Function.Surjective R.pool := by
  classical
  intro w
  let i₀ k := (R.nonempty k).some
  let f : ∀ j, (b.r (R.e j)).Param := fun ⟨k,i⟩ =>
    (fun x => if i = i₀ k then (w k).1 (Function.invFun (R.member k i).sub x) else 0,
      fun _ => (w k).2 i)
  refine ⟨R.e.piCongrLeft _ f, ?_⟩
  have h k i x :
      Function.invFun (R.member k i).sub ((R.member k i).sub x) = x :=
    Function.leftInverse_invFun (R.member k i).sub.injective x
  ext <;> simp [pool, f, h]

/-- Upon regrouping, sensitivities and probabilities still match.
Original probabilities zero outside new alphabet if restricted. -/
structure Match (d : b.Param) (w : a.Param) : Prop where
  sensitivity : ∀ k i, (w k).2 i = (d (R.e ⟨k,i⟩)).2 default
  probability : ∀ k i x, (w k).1 x = (d (R.e ⟨k,i⟩)).1 ((R.member k i).sub x)
  outside : ∀ k i x, x ∉ Set.range (R.member k i).sub → (d (R.e ⟨k,i⟩)).1 x = 0

lemma match_of_pair {d : b.Param} {w : a.Param}
    (h : ∀ z, a.pair w (R.pool z) = b.pair d z) :
    R.Match d w := by
  let f : ∀ j, (b.r (R.e j)).Param := fun ⟨k,i⟩ =>
    (Function.extend (R.member k i).sub (w k).1 0, fun _ => (w k).2 i)
  let d' : b.Param := R.e.piCongrLeft _ f
  have k : R.Match d' w := by
    constructor
    · simp [d', f]
    · intro k i x
      simp [d', f, (R.member k i).sub.injective.extend_apply]
    · intro k i x hx
      simp [d', f, Function.extend_apply' _ _ _ hx]
  suffices d = d' from this.symm ▸ k
  apply b.eq_of_pair
  intro z
  rw [← h]
  unfold pair
  conv_rhs => rw [← R.e.sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold Cluster.pair
  simp [pool, Finset.mul_sum, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ =>
      Fintype.sum_of_injective _ (R.member j i).sub.injective _ _ ?_ ?_
    · intro x hx; rw [k.outside _ _ x hx, zero_mul]
    · intro x; rw [k.probability j i x]
  · simp_rw [k.sensitivity]

end Regroup

variable [VerticalSystem] [Nontrivial N] [Finite L] (B : Samples N)

private def bit (r : Cluster N L) (i : r.I) (t d : ℝ)
    (p : Nat.Primes) (ω : B.sample p) : State (B.loc p ω).D.data r.X :=
  (⨆ j, (B.loc p ω).D.record (r.apt.site (t • r.m.w j)) id) ⊔
    (B.loc p ω).test r.apt 0
      (Reading.physical (fun x => letter (B.emb p ω (includeY r.F r.y i x))))
      (fun q => t * r.m.f i q + d)

private def atom (r : Cluster N L) (i : r.I) (t d : ℝ) : B.Pack L :=
  B.pull r.symbol fun p ω => (bit B r i t d p ω).val

private lemma SameMember.atom_eq [TestAPI] {r s : Cluster N L} [Unique r.I] {i : s.I}
    (m : SameMember r s i) (t d : ℝ) :
    atom B r default t d = atom B s i t d := by
  funext p ω
  let c := B.loc p ω
  unfold atom Samples.pull
  rw [m.symbol, Probe.pull_comp, ← State.val_pull m.sub]
  suffices State.pull m.sub (bit B r default t d p ω) = bit B s i t d p ω by rw [this]
  have he x : c.D.record x m.sub = c.D.record x id :=
    c.D.record_eq _ fun _ _ => m.sub.injective.eq_iff
  unfold bit
  rw [State.pull_sup, State.pull_iSup, m.apt]
  congr 1
  · simp only [Scene.pull_record, id_eq]
    refine (iSup_congr fun j => he _).trans ?_
    let f w := c.D.record (s.apt.site (t • w)) (id : s.X → _)
    change (⨆ j, f (r.m.w j)) = ⨆ j, f (s.m.w j)
    rw [← iSup_range, ← iSup_range, m.sites]
  · rw [m.profile, m.y]
    let y x := letter (B.emb p ω (includeY r.F r.y default x))
    change _ = c.test _ _ (Reading.physical (y ∘ m.sub)) _
    rw [← Reading.pull_physical, c.test_pull _ _ _ (Reading.valid_physical _)
      (s.m.isDepth t d i), ← he]
    exact (sup_eq_right.mpr (c.record_le_test_pull ..)).symm

private def rate (r : Cluster N L) (t : ℝ) (z : r.Param) :=
  B.score 0 r.symbol (t • r.s + z.1)

private lemma parts (r : Cluster N L) [Nonempty r.I] (t : ℝ) (z : r.Param) :
    r.shiftAt B t z =
      B.vert (t * r.c) ((∏ i, atom B r i t (z.2 i)) * rate B r t z) := by
  unfold Cluster.shiftAt Cluster.readAt
  rw [← B.vert_pull, B.pull_mul, B.pull_score]
  congr 2
  funext p ω
  simp only [atom, Finset.prod_apply, Samples.pull, listen,
    ← Probe.pull_prod, ← State.val_iSup_prod]
  unfold sense bit
  rw [sup_iSup]
  rfl

omit [VerticalSystem] [Nontrivial N] in
private lemma product {I : Type} [Fintype I] (x : I → B.Pack L) (t : ℝ) :
    (∏ i, B.vert t (x i)) = B.vert t (∏ i, x i) := by
  let f : B.Pack L →* B.Pack L :=
    ⟨⟨B.vert t, B.vert_one t⟩, B.vert_mul t⟩
  exact (map_prod f x Finset.univ).symm

namespace Regroup

variable {b a} (R : Regroup b a)

omit [VerticalSystem] [Nontrivial N] in
private lemma rates (t : ℝ) (z : b.Param) (k : a.G) :
    (∏ i, rate B (b.r (R.e ⟨k,i⟩)) t (z _)) = rate B (a.r k) t (R.pool z k) := by
  have := R.nonempty k
  funext p ω
  simp only [rate, Samples.score, Finset.prod_apply]
  rw [← Scene.score_pi]
  apply Scene.score_eq
  · intro x y
    simp [fun i => (R.member k i).symbol, funext_iff]
  · intro x
    simp [pool, R.scores, fun i => (R.member k i).symbol,
      Finset.sum_add_distrib, Finset.mul_sum]

lemma pooled [TestAPI] : b.Pooled B a R.pool := by
  refine ⟨R.pool_onto, fun t _ bg z => ?_⟩
  unfold shiftAt
  rw [← R.e.prod_comp, Fintype.prod_sigma]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  have := R.nonempty k
  simp_rw [parts, fun i => (R.member k i).center]
  rw [product, Finset.prod_mul_distrib, R.rates]
  congr 2
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.prod_unique]
  exact (R.member k i).atom_eq B _ _

end Regroup

/-- Sufficient for the packet comparison's statistical budget:
for each plausible d choose some regrouping of sensors, and
pay whenever probabilities & sensitivities match. -/
theorem Menu.of_regroup [TestAPI] {enhanced : B.Pack L} {err : ℝ}
    {E : Finset Nat.Primes} {fee : ℝ}
    (h : ∀ d, b.Plausible B enhanced err d →
      ∀ ε : ℝ, 0 < ε →
      ∃ (a : Batch N L) (R : Regroup b a), a.Valid ∧
        ∀ w, a.Weights w → R.Match d w → a.PaysTotal E w (fee + ε)) :
    b.Menu B enhanced E err fee := by
  intro _ d hd ε hε
  obtain ⟨a,R,v,k⟩ := h d hd ε hε
  exact ⟨a,v,R.pool,R.pooled B,fun _ hw h' => k _ hw (R.match_of_pair h')⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Batch
